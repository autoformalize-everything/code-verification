/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import HybS0, hybS0CapBudget, hybAmbEnv_adv
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import TopPrologue, SubSkel, closeAdvSubProg
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import CapMode, clsPredTwoSum
public import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard -- proof-setup: allow-public-import GuardKind, GuardClass0Spec, guardStepCost, abortOnceCost
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.SessChainGuardBridge
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch

/-!
# Hybrid `HybS0 → MPrimGA` Lockstep Dispatch, Master Upgrade & `AdvSub` Closer (`HybGuardClose`)

**Not trusted.** Proves `hybGuardProg_upgrade` and `hybGuardCloseAdvSub` for the flat-linked
Session prologue chains (`FlatSessionPrologueChain1`, `FlatSessionPrologueChain3`).
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle mprimAnsBudget sessionWireMin
  simMPrimAdv simMPrimCoin)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt TargetRAMWithin
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase natFieldBits packBits ramInstrBits ramInstrPreCost ramLoad
  ramProgramBits ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  specAnsAt stepFuel supportAnsAt unpackWords wordBits wordsFor writeWords)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz hrChain hubBuf1Addr
  hubBuf2Addr immCapC rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (SubMatchesSkel SubSkel TopPrologue
  abortHaltCode abortHaltCode_length abortHaltCode_progAllowed bootPreBody bootPreBody_length
  bootPreBody_progAllowed canonBoolHaltCode canonBoolHaltCode_length canonBoolHaltCode_progAllowed
  capInrChal closeAdvSubProg closeAdvSub_prog_at15 dropPrefixPackCode dropPrefixPackCode_length
  dropPrefixPackCode_progAllowed isQueryBoundP_mono_pred topBoolSlot topChalStepCost topChalUpCode
  topChalUpCode_length topChalUpCode_progAllowed topSlot28 topSlot30)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapCfgB CapCfgInv CapMode ConstBootInv
  ModeSpec RAMDataFits ShortAnsNonemptyAt ValidCapTarget WellFormedCapProg WellFormedDispatchProg
  bootPrefixOK_const capLeafCode capReg capReg_ne_sys clsPredTwoSum constBootHeader
  constBootHeader_length isProtectedCapReg linkRegs modeNumClasses modeSpec_twoSum packBits_length
  queryDispatchCode queryDispatchCode_length queryDispatchLen ramDataFits_empty ramDataFits_ramLoad
  ramDataFits_ramStep regALen regAPtr regCur regOne regOutLen regTmp1 regTmp2 regTmp3 regZero
  supportAnsAt_subset_support sysReg sysReg_ne unpackWords_getElem unpackWords_length
  wellFormedCapProg_cfgQueryBudget wordsFor_mono writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt
  isQueryBoundP_evalOracleRAM_of_cfgBudget liftPred ramExec ramExec_step ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.TransducerCompose (hubLiftInrRawEntryPC primHubTailCode
  primHubTailCode_length primHubTailCode_progAllowed wellFormedDispatchProg_singleHub)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed
  np_ramRunHaltsAt_iff progAllowed_append)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (ProgAt.head ProgAt.tail
  straightCfgRun straightCfgRun_mem straightCfgRun_pc straightCfgRun_queries
  straightCfgRun_reg_frame straightCfgRun_time straightCfgStep)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybAmbEnv_adv hybS0CapBudget
  packBits_replicate_false_append wordsFor_add_w)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAllCapBudget)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (DetSteps GuardClass0Spec
  GuardKind GuardMemInv abortOnceCost card_le_two_pow_of_lt castReg16 castReg16_injective
  castReg16_ne_gReg castReg16_val class0JumpPC gReg gReg_ne_gReg guardStepCost guardTailCode
  guardTailCode_detSteps mapInstr modeAfterDPC rGW rGWord)
open Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase (HybCompGuardBudget HybTargetMap
  hybCompGuardBudget_map_iff hybGuardProg hybGuardProg_ramProgramBits_le hybGuardTailCode
  hybGuard_isQueryBoundP_twoSum_inl hybGuard_isQueryBoundP_twoSum_inr hybPostCheckCode
  hybPostCheckCode_length hybPostCheckLen hybPreCheckCode hybPreCheckCode_length hybTargetMap_adv
  hybToMPrimAdv rHybFlag rHybSaveLen rHybSaveOut rHybSavePtr restrictImpl_hybToMPrimAdv)

namespace Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardClose

/-! ## §1. Deterministic Straight-Line `DetSteps` Engine & Guard Gadgets -/

section Helpers

private def decodeBoolOpt_s {r : ℕ} : Option (List Bool × RAMCfg r) → Bool
  | some (out, _) => decodeOrDefault false out
  | none => false

private def evalCond {r : ℕ} (regs : Fin r → ℕ) : RAMCond r → Bool
  | .eq i j => decide (regs i = regs j)
  | .lt i j => decide (regs i < regs j)

private def detStepOK {r : ℕ} (w : ℕ) : RAMInstr r → RAMCfg r → Prop
  | .const _ v, _ => Fits w v
  | .copy _ _, _ => True
  | .bin op _ i j, c => Fits w (op.eval (c.data.regs i) (c.data.regs j))
  | .load _ a, c => Fits w (c.data.regs a)
  | .store a _, c => Fits w (c.data.regs a)
  | .branch cnd _, c => evalCond c.data.regs cnd = false
  | _, _ => False

private def detRunOK {r : ℕ} (w : ℕ) : List (RAMInstr r) → RAMCfg r → Prop
  | [], _ => True
  | ins :: rest, c => detStepOK w ins c ∧ detRunOK w rest (straightCfgStep ins c)

private theorem detStep_straight_one {r w maxTime : ℕ} {p : RAMProgram r}
    (ins : RAMInstr r) (c : RAMCfg r) (hp : p[c.pc]? = some ins)
    (hOK : detStepOK w ins c) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c (straightCfgStep ins c) ∧
    (straightCfgStep ins c).pc = c.pc + 1 ∧ (straightCfgStep ins c).time = c.time + 1 := by
  have hNoQ : ∀ a b c' d, p[c.pc]? ≠ some (.query a b c' d) := fun _ _ _ _ h => by
    rw [hp] at h; cases h; exact hOK
  have mkStep :
      (∀ a ∈ (straightCfgStep ins c).touched, a < 2 ^ w ∨ a ∈ c.touched) →
      (∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
        [BitCodec (Σ q : spec.Domain, spec.Range q)],
        ramStepWithin (spec := spec) w RAMMacros.none maxTime p c =
          pure (.next (straightCfgStep ins c))) →
      DetSteps w maxTime p 1 c (straightCfgStep ins c) ∧
      (straightCfgStep ins c).pc = c.pc + 1 ∧ (straightCfgStep ins c).time = c.time + 1 :=
    fun hTc hSt => ⟨DetSteps.step (c₁ := straightCfgStep ins c) (by omega)
      (by cases ins <;> first | exact False.elim hOK | rfl) hTc hNoQ hSt (.refl _),
      by cases ins <;> first | exact False.elim hOK | rfl,
      by cases ins <;> first | exact False.elim hOK | rfl⟩
  cases ins with
  | const d v =>
      dsimp only [detStepOK] at hOK
      exact mkStep (fun _ ha => Or.inr ha) (fun {_} {_} _ _ => by
        unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hOK, hT, straightCfgStep])
  | copy d s =>
      exact mkStep (fun _ ha => Or.inr ha) (fun {_} {_} _ _ => by
        unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hT, straightCfgStep])
  | bin op d i j =>
      dsimp only [detStepOK] at hOK
      exact mkStep (fun _ ha => Or.inr ha) (fun {_} {_} _ _ => by
        unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hOK, hT, straightCfgStep])
  | load d a | store a d =>
      refine mkStep (fun x hx => ?_) (fun {_} {_} _ _ => by
        unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hT, straightCfgStep])
      dsimp only [straightCfgStep] at hx
      exact (Finset.mem_insert.1 hx).elim (fun h => Or.inl (h ▸ hOK)) Or.inr
  | branch cnd t =>
      cases cnd with
      | eq i j | lt i j =>
          simp only [detStepOK, evalCond, decide_eq_false_iff_not] at hOK
          exact mkStep (fun _ ha => Or.inr ha) (fun {_} {_} _ _ => by
            unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hOK, hT, straightCfgStep])
  | jump _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ => exact False.elim hOK

private theorem detSteps_straight {r w maxTime basePC : ℕ} {p : RAMProgram r}
    (code : List (RAMInstr r)) (c : RAMCfg r)
    (hProg : ProgAt p basePC code) (hpc : c.pc = basePC)
    (hTime : c.time + code.length ≤ maxTime) (hOK : detRunOK w code c) :
    DetSteps w maxTime p code.length c (straightCfgRun code c) ∧
    (straightCfgRun code c).pc = basePC + code.length ∧
    (straightCfgRun code c).time = c.time + code.length := by
  induction code generalizing basePC c with
  | nil => exact ⟨.refl c, by simpa [straightCfgRun] using hpc, by simp [straightCfgRun]⟩
  | cons ins rest ih =>
      obtain ⟨h1, h2⟩ := hOK
      have hp : p[c.pc]? = some ins := by rw [hpc]; exact ProgAt.head hProg
      obtain ⟨s1, hpc1, ht1⟩ := detStep_straight_one (maxTime := maxTime) ins c hp h1
        (by simp at hTime; omega)
      obtain ⟨s2, hpc2, ht2⟩ := ih (basePC := basePC + 1) (straightCfgStep ins c)
        (ProgAt.tail hProg) (by rw [hpc1, hpc]) (by rw [ht1]; simp at hTime; omega) h2
      have hLen : 1 + rest.length = (ins :: rest).length := by simp; omega
      exact ⟨hLen ▸ s1.trans s2, by rw [straightCfgRun, hpc2]; simp; omega,
        by rw [straightCfgRun, ht2, ht1]; simp; omega⟩

private theorem detStep_jump {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r} {tgt : ℕ}
    (hp : p[c.pc]? = some (.jump tgt)) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c { c with pc := tgt, time := c.time + 1 } :=
  DetSteps.step (c₁ := { c with pc := tgt, time := c.time + 1 }) (by omega) rfl (fun _ ha => Or.inr ha)
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {_} {_} _ _ => by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hT]) (.refl _)

private theorem detStep_branch {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {cnd : RAMCond r} {tgt : ℕ} (hp : p[c.pc]? = some (.branch cnd tgt))
    (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := if evalCond c.data.regs cnd then tgt else c.pc + 1, time := c.time + 1 } :=
  let c₁ := { c with pc := if evalCond c.data.regs cnd then tgt else c.pc + 1, time := c.time + 1 }
  DetSteps.step (c₁ := c₁) (by omega) rfl (fun _ ha => Or.inr ha)
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (fun {_} {_} _ _ => by
      cases cnd <;> (unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hT, evalCond, c₁]))
    (.refl _)

private theorem detSteps_capDec {r : ℕ} {w T' pc abortPC : ℕ} {p : RAMProgram (linkRegs rChain r)}
    (k : Fin 4) {c : RAMCfg (linkRegs rChain r)}
    (hp0 : p[pc]? = some (.branch (.eq (capReg k) regZero) abortPC))
    (hp1 : p[pc + 1]? = some (.bin .sub (capReg k) (capReg k) regOne))
    (hpc : c.pc = pc) (hT : c.time + 2 ≤ T')
    (hPos : c.data.regs (capReg k) ≠ 0) (hZ : c.data.regs regZero = 0)
    (hO : c.data.regs regOne = 1) (hFitSub : Fits w (c.data.regs (capReg k) - 1)) :
    DetSteps w T' p 2 c
      { c with pc := pc + 2,
               data := c.data.set (capReg k) (c.data.regs (capReg k) - 1),
               time := c.time + 2 } := by
  have hP2 : ProgAt p pc [.branch (.eq (capReg k) regZero) abortPC,
      .bin .sub (capReg k) (capReg k) regOne] := fun i hi => by
    rcases i with _ | _ | _
    · simpa using hp0
    · simpa using hp1
    · simp at hi
  have hOK2 : detRunOK w [.branch (.eq (capReg k) regZero) abortPC,
      .bin .sub (capReg k) (capReg k) regOne] c :=
    ⟨by simp [detStepOK, evalCond, hPos, hZ], by
      simpa [detStepOK, straightCfgStep, MainSecurity.RAMBinOp.eval, hO] using hFitSub, trivial⟩
  obtain ⟨s2, _, _⟩ := detSteps_straight (maxTime := T') _ c hP2 hpc (by simp; omega) hOK2
  simpa [straightCfgRun, straightCfgStep, MainSecurity.RAMBinOp.eval, hO, hpc, Nat.add_assoc] using s2

private theorem update_castReg16_apply {r_R r_A : ℕ}
    (regs : Fin (linkRegs r_R (r_A + 16)) → ℕ)
    (dst rg : Fin (linkRegs r_R r_A)) (v : ℕ) :
    Function.update regs (castReg16 dst) v (castReg16 rg) =
      if rg = dst then v else regs (castReg16 rg) := by
  by_cases h : rg = dst
  · subst h; simp
  · simp [h, Function.update_of_ne (fun heq => h (castReg16_injective heq))]

private theorem set_castReg16_regs {r_R r_A : ℕ}
    (d₁ : RAMData (linkRegs r_R (r_A + 16))) (d₀ : RAMData (linkRegs r_R r_A))
    (dst rg : Fin (linkRegs r_R r_A)) (v : ℕ)
    (hRegs : ∀ r', d₁.regs (castReg16 r') = d₀.regs r') :
    (d₁.set (castReg16 dst) v).regs (castReg16 rg) = (d₀.set dst v).regs rg := by
  dsimp only [RAMData.set]; rw [update_castReg16_apply, Function.update_apply]; split_ifs <;> simp [hRegs]

private theorem evalOracleRAM_eq_map_ramRunWithin {ι : Type} {spec : OracleSpec ι}
    {In : Type} [BitCodec In] [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {x : In} {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀) :
    evalOracleRAM (spec := spec) w RAMMacros.none p false T x =
      decodeBoolOpt_s <$> ramRunWithin (spec := spec) w RAMMacros.none p T T c₀ := by
  unfold evalOracleRAM ramRunPhase; rw [hLoad, map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_
  cases o with
  | none => simp [decodeBoolOpt_s]
  | some oc =>
      dsimp only [Function.comp, decodeBoolOpt_s, decodeOrDefault]
      cases BitCodec.decode (α := Bool) oc.1 <;> simp

private theorem ramDataFits_of_stepWithin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hF : RAMDataFits w c.data)
    (hMem : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    RAMDataFits w c'.data := by
  unfold ramStepWithin at hMem
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hMem
  · rw [hp] at hMem; dsimp only at hMem
    split_ifs at hMem with hPre
    · obtain ⟨st, hSt, hPost⟩ := (mem_support_bind_iff _ _ _).1 hMem
      cases st with
      | fault => simp at hPost
      | halt _ _ => dsimp only at hPost; split_ifs at hPost <;> simp at hPost
      | next cn =>
          dsimp only at hPost; split_ifs at hPost with hLt
          · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hPost
            subst hPost; exact (ramDataFits_ramStep hF hSt).1 _ rfl
          · simp at hPost
    · simp at hMem

private theorem pc_lt_of_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S fuel : ℕ} {bCap : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {p : RAMProgram r} {c : RAMCfg r}
    (hH : ramRunHaltsAt spec w p T Q S bCap memOK post (fuel + 1) c) :
    c.pc < p.length ∧ RAMStep.fault ∉ supportAnsAt (spec := spec) bCap
      (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
  have hNF : RAMStep.fault ∉ supportAnsAt (spec := spec) bCap
      (ramStepWithin (spec := spec) w RAMMacros.none T p c) := fun hF => hH.2.2.2.2.2 .fault hF
  refine ⟨?_, hNF⟩
  by_contra hGe
  have hNone : p[c.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
  exact hNF (by dsimp [supportAnsAt]; unfold ramStepWithin; simp [hNone])

private theorem preTime_of_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S fuel : ℕ} {bCap : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {p : RAMProgram r} {c : RAMCfg r}
    {ins : RAMInstr r} (hp : p[c.pc]? = some ins)
    (hH : ramRunHaltsAt spec w p T Q S bCap memOK post (fuel + 1) c) :
    c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T := by
  by_contra h1
  exact (pc_lt_of_halts hH).2 (by dsimp [supportAnsAt]; unfold ramStepWithin; simp [hp, h1])

private theorem gReg_ne_sysReg {r_A u k : ℕ} (hu : u < 16) (hk : k < 22) :
    gReg (r_A := r_A) u hu ≠ sysReg (r_R := rChain) (r_A := r_A + 16) k hk :=
  (castReg16_ne_gReg (sysReg (r_R := rChain) (r_A := r_A) k hk) hu).symm

private theorem capReg_ne_gReg {r_A u : ℕ} (c : Fin 4) (hu : u < 16) :
    capReg (r_R := rChain) (r_A := r_A + 16) c ≠ gReg (r_A := r_A) u hu := by
  intro h; have hv := congrArg Fin.val h; rcases c with ⟨c, hc⟩
  match c, hc with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp [capReg, sysReg, gReg, Link.NativePhaseReloc.fA, linkRegs, rChain] at hv; omega

private theorem capNeS {r : ℕ} (cls : Fin 4) {k : ℕ} (hk : k < 22)
    (h : k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 := by decide) :
    capReg (r_R := rChain) (r_A := r) cls ≠ sysReg k hk :=
  capReg_ne_sys cls h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem writeWords_zero_cons (m : ℕ → ℕ) (o : ℕ) (ws : List ℕ) :
    Function.update (writeWords m (o + 1) ws) o 0 = writeWords m o (0 :: ws) := by
  funext x
  by_cases hxo : x = o
  · subst hxo; simp [writeWords]
  · rw [Function.update_of_ne hxo]
    by_cases hIn : o + 1 ≤ x ∧ x < o + 1 + ws.length
    · conv_lhs => rw [show x = (o + 1) + (x - (o + 1)) by omega,
        writeWords_in m (o + 1) ws (x - (o + 1)) (by omega)]
      conv_rhs => rw [show x = o + (x - o) by omega,
        writeWords_in m o (0 :: ws) (x - o) (by simp; omega)]
      simp [show x - o = (x - (o + 1)) + 1 by omega]
    · rw [writeWords_out m (o + 1) ws x (by omega),
        writeWords_out m o (0 :: ws) x (by simp; omega)]

private theorem next_pc_data_of_nonquery {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr) (hNonQ : ∀ a b o n, instr ≠ .query a b o n)
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    c'.pc = c.pc + 1 ∨ (∃ t, instr = .jump t ∧ c'.pc = t) ∨
      (∃ cnd t, instr = .branch cnd t ∧ (c'.pc = t ∨ c'.pc = c.pc + 1)) := by
  unfold ramStepWithin at hst; rw [hp] at hst; dsimp only at hst
  split_ifs at hst with hPre
  · obtain ⟨st, hstStep, hstPost⟩ := (mem_support_bind_iff _ _ _).1 hst
    have hEqSt : st = .next c' := by
      cases st with
      | next d =>
          dsimp only at hstPost; split_ifs at hstPost <;>
            simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hstPost
          exact congrArg RAMStep.next hstPost.symm
      | halt _ _ =>
          dsimp only at hstPost; split_ifs at hstPost <;>
            simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hstPost
      | fault => simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hstPost
    subst hEqSt; unfold ramStep at hstStep; rw [hp] at hstStep
    cases instr with
    | query a b o n => exact False.elim (hNonQ a b o n rfl)
    | «macro» _ _ _ _ _ => simp [RAMMacros.none] at hstStep
    | halt _ _ =>
        dsimp only at hstStep; split_ifs at hstStep <;>
          simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hstStep
    | const _ _ | bin _ _ _ _ =>
        dsimp only at hstStep; split_ifs at hstStep <;>
          simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hstStep
        subst hstStep; exact Or.inl rfl
    | copy _ _ | load _ _ | store _ _ =>
        dsimp only at hstStep
        simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hstStep
        subst hstStep; exact Or.inl rfl
    | jump t =>
        dsimp only at hstStep
        simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hstStep
        subst hstStep; exact Or.inr (Or.inl ⟨t, rfl, rfl⟩)
    | branch cnd t =>
        dsimp only at hstStep
        simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hstStep
        subst hstStep; refine Or.inr (Or.inr ⟨cnd, t, rfl, ?_⟩); split_ifs <;> simp
    | rand _ _ =>
        dsimp only at hstStep; obtain ⟨_, _, hv⟩ := (mem_support_bind_iff _ _ _).1 hstStep
        split_ifs at hv <;>
          simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hv
        subst hv; exact Or.inl rfl
  · simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hst

private theorem detSteps_straight_of_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T₀ Q₀ S basePC : ℕ} {bCap : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {p : RAMProgram r}
    {Inv : RAMCfg r → Prop}
    (hInv : ∀ c c', Inv c →
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none T₀ p c) → Inv c')
    (code : List (RAMInstr r)) (c : RAMCfg r)
    (hProg : ProgAt p basePC code) (hpc : c.pc = basePC) (hOK : detRunOK w code c) :
    ∀ {fuel : ℕ}, Inv c → ramRunHaltsAt spec w p T₀ Q₀ S bCap memOK post fuel c →
      ∃ fuel', fuel = fuel' + code.length ∧
        (straightCfgRun code c).pc = basePC + code.length ∧
        (straightCfgRun code c).time = c.time + code.length ∧
        c.time + code.length ≤ T₀ ∧
        ramRunWithin (spec := spec) w RAMMacros.none p T₀ fuel c =
          ramRunWithin (spec := spec) w RAMMacros.none p T₀ fuel' (straightCfgRun code c) ∧
        Inv (straightCfgRun code c) ∧
        ramRunHaltsAt spec w p T₀ Q₀ S bCap memOK post fuel' (straightCfgRun code c) := by
  induction code generalizing basePC c with
  | nil =>
      intro fuel hI hH
      have ht : c.time ≤ T₀ := by cases fuel with | zero => exact False.elim hH | succ _ => exact hH.1
      exact ⟨fuel, rfl, by simpa [straightCfgRun] using hpc, by simp [straightCfgRun],
        by simpa using ht, rfl, hI, hH⟩
  | cons ins rest ih =>
      intro fuel hI hH
      cases fuel with
      | zero => exact False.elim hH
      | succ f =>
          obtain ⟨h1, h2⟩ := hOK
          have hp : p[c.pc]? = some ins := by rw [hpc]; exact ProgAt.head hProg
          have hPre1 : ramInstrPreCost w RAMMacros.none ins c.data.regs = 1 := by
            cases ins <;> first | exact False.elim h1 | rfl
          have ht1 : c.time + 1 ≤ T₀ := by simpa [hPre1] using preTime_of_halts hp hH
          obtain ⟨s1, hpc1, ht1Eq⟩ := detStep_straight_one (maxTime := T₀) ins c hp h1 ht1
          have hSt1 : ramStepWithin (spec := spec) w RAMMacros.none T₀ p c =
              pure (.next (straightCfgStep ins c)) := by
            cases s1 with | step _ _ _ _ hSt s' => cases s'; exact @hSt ι spec _ _
          have hI1 := hInv c (straightCfgStep ins c) hI (by rw [hSt1]; simp)
          have hH1 := hH.2.2.2.2.2 (.next (straightCfgStep ins c))
            (by dsimp [supportAnsAt]; rw [hSt1]; simp)
          obtain ⟨f', hf', hpc2, ht2, hTL, hRun2, hI2, hH2⟩ :=
            ih (straightCfgStep ins c) (ProgAt.tail hProg) (by rw [hpc1, hpc]) h2 hI1 hH1
          exact ⟨f', by simp; omega, by rw [straightCfgRun, hpc2]; simp; omega,
            by rw [straightCfgRun, ht2, ht1Eq]; simp; omega, by rw [ht1Eq] at hTL; simp; omega,
            by simp only [ramRunWithin, hSt1, pure_bind, hRun2, straightCfgRun], hI2, hH2⟩

/-- Shared 2-step setup + final `.halt` facts for `abortHaltCode`. -/
private theorem abortHaltCode_setup {r_A w slotWords abortPC maxTime : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords) (hAb : ProgAt p abortPC (abortHaltCode w slotWords))
    (d : RAMCfg (linkRegs rChain r_A)) (hpc : d.pc = abortPC)
    (hZ : d.data.regs regZero = 0) (hO : d.data.regs regOne = 1)
    (hT : d.time + 4 ≤ maxTime) :
    let pre2 : RAMProgram (linkRegs rChain r_A) :=
      [.const regAPtr (topBoolSlot w slotWords), .store regAPtr regZero]
    let d2 := straightCfgRun pre2 d
    DetSteps w maxTime p 2 d d2 ∧ d2.time = d.time + 2 ∧ d2.queries = d.queries ∧
    ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
      [BitCodec (Σ q : spec.Domain, spec.Range q)],
      ramStepWithin (spec := spec) w RAMMacros.none maxTime p d2 =
        pure (.halt [false]
          { d2 with time := d2.time + 1 + 1,
                    touched := d2.touched ∪
                      Finset.Ico (topBoolSlot w slotWords) (topBoolSlot w slotWords + 1) }) ∧
      Fits w (topBoolSlot w slotWords + 1) := by
  intro pre2 d2
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hSlotLo := G_geom.hSlot_lo
  have hBankPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFitSlot : Fits w (topBoolSlot w slotWords) := by unfold Fits topBoolSlot slotBase; omega
  have hFitS1 : Fits w (topBoolSlot w slotWords + 1) := by unfold Fits topBoolSlot slotBase; omega
  have hPre2 : ProgAt p abortPC pre2 := fun i hi => by
    rcases i with _ | _ | _
    · simpa [pre2, abortHaltCode] using hAb 0 (by simp)
    · simpa [pre2, abortHaltCode] using hAb 1 (by simp)
    · simp [pre2] at hi
  have hOK2 : detRunOK w pre2 d :=
    ⟨hFitSlot, by simpa [detStepOK, straightCfgStep, RAMData.set] using hFitSlot, trivial⟩
  obtain ⟨s2, hpc2, ht2⟩ :=
    detSteps_straight (maxTime := maxTime) pre2 d hPre2 hpc (by simp [pre2]; omega) hOK2
  have hp2 : p[d2.pc]? = some (.halt regAPtr regOne) := by
    rw [hpc2]; simpa [pre2, abortHaltCode] using hAb 2 (by simp)
  have hT1_2 : d2.data.regs regAPtr = topBoolSlot w slotWords := by
    simp [d2, pre2, straightCfgRun, straightCfgStep, RAMData.set]
  have hO_2 : d2.data.regs regOne = 1 := by
    simp [d2, pre2, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regAPtr), hO]
  have hM_2 : d2.data.mem (topBoolSlot w slotWords) = 0 := by
    simp [d2, pre2, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regAPtr), hZ]
  have hW1 : wordsFor w 1 = 1 := by
    unfold wordsFor; simp [show ¬ w = 0 by omega, Nat.div_self hw0]
  have hUnp : unpackWords w d2.data.mem (topBoolSlot w slotWords) 1 = [false] := by
    have hL := unpackWords_length hw0 d2.data.mem (topBoolSlot w slotWords) 1
    rcases hU : unpackWords w d2.data.mem (topBoolSlot w slotWords) 1 with _ | ⟨b, tl⟩
    · simp [hU] at hL
    · rw [hU] at hL; simp at hL; subst hL
      have h0 := unpackWords_getElem hw0 d2.data.mem (topBoolSlot w slotWords) 1 0 (by decide)
      simp only [hU, hM_2, List.getElem_cons_zero, Nat.zero_div, Nat.add_zero, Nat.zero_mod,
        Nat.testBit_zero] at h0
      simp [h0]
  refine ⟨s2, by simpa [pre2] using ht2, straightCfgRun_queries pre2 d, fun {_} {_} _ _ => ⟨?_, hFitS1⟩⟩
  unfold ramStepWithin ramStep
  simp only [hp2, ramInstrPreCost, hT1_2, hO_2, hW1, show d2.time + (1 + 1) ≤ maxTime by
    simpa [pre2] using ht2 ▸ hT, hFitS1, ↓reduceIte, pure_bind, hUnp]

/-- `abortHaltCode` executes to `some ([false], d_end)` in `4` steps with all touched `< 2 ^ w`. -/
private theorem abortHaltCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords abortPC maxTime : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords) (hAb : ProgAt p abortPC (abortHaltCode w slotWords))
    (d : RAMCfg (linkRegs rChain r_A)) (hpc : d.pc = abortPC)
    (hZ : d.data.regs regZero = 0) (hO : d.data.regs regOne = 1)
    (hTch : ∀ a ∈ d.touched, a < 2 ^ w) (hT : d.time + 4 ≤ maxTime) :
    ∃ d_end : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime d = pure (some ([false], d_end)) ∧
      d_end.time = d.time + 4 ∧ d_end.queries = d.queries ∧
      (∀ a ∈ d_end.touched, a < 2 ^ w) ∧ BitCodec.decode (α := Bool) [false] = some (false, []) := by
  obtain ⟨s2, ht2, hq2, hStep⟩ := abortHaltCode_setup G_geom hAb d hpc hZ hO hT
  obtain ⟨hHalt, hFitS1⟩ := hStep (spec := spec)
  let d2 := straightCfgRun [.const regAPtr (topBoolSlot w slotWords), .store regAPtr regZero] d
  refine ⟨{ d2 with time := d2.time + 1 + 1,
                    touched := d2.touched ∪ Finset.Ico (topBoolSlot w slotWords) (topBoolSlot w slotWords + 1) },
    ?_, by dsimp only [d2]; omega, hq2, fun x hx => ?_, rfl⟩
  · rw [DetSteps.ramExec_eq s2, ramExec_step w p maxTime d2 (by dsimp only [d2]; omega), hHalt]; rfl
  · rcases Finset.mem_union.1 hx with hx1 | hx2
    · exact DetSteps.touched_lt s2 hTch x hx1
    · exact lt_trans (Finset.mem_Ico.1 hx2).2 hFitS1

private theorem abortHaltCode_runWithin_false {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords abortPC T₀ Q₀ S fuel : ℕ} {bCap : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot (linkRegs rChain r_A) → Prop}
    {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords) (hAb : ProgAt p abortPC (abortHaltCode w slotWords))
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = abortPC)
    (hZ : c.data.regs regZero = 0) (hO : c.data.regs regOne = 1)
    (hH : ramRunHaltsAt spec w p T₀ Q₀ S bCap memOK post fuel c) :
    decodeBoolOpt_s <$> ramRunWithin (spec := spec) w RAMMacros.none p T₀ fuel c = pure false := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hSlotLo := G_geom.hSlot_lo
  have hBankPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFitSlot : Fits w (topBoolSlot w slotWords) := by unfold Fits topBoolSlot slotBase; omega
  let pre2 : RAMProgram (linkRegs rChain r_A) :=
    [.const regAPtr (topBoolSlot w slotWords), .store regAPtr regZero]
  have hPre2 : ProgAt p abortPC pre2 := fun i hi => by
    rcases i with _ | _ | _
    · simpa [pre2, abortHaltCode] using hAb 0 (by simp)
    · simpa [pre2, abortHaltCode] using hAb 1 (by simp)
    · simp [pre2] at hi
  have hOK2 : detRunOK w pre2 c :=
    ⟨hFitSlot, by simpa [detStepOK, straightCfgStep, RAMData.set] using hFitSlot, trivial⟩
  obtain ⟨f', _, hpc2, ht2, _, hEq2, _, hH2⟩ :=
    detSteps_straight_of_halts (Inv := fun _ => True) (fun _ _ _ _ => trivial) pre2 c hPre2 hpc hOK2 trivial hH
  cases f' with
  | zero => exact False.elim hH2
  | succ f'' =>
      have hp2 : p[(straightCfgRun pre2 c).pc]? = some (.halt regAPtr regOne) := by
        rw [hpc2]; simpa [pre2, abortHaltCode] using hAb 2 (by simp)
      have hO2 : (straightCfgRun pre2 c).data.regs regOne = 1 := by
        simp [pre2, straightCfgRun, straightCfgStep, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regAPtr), hO]
      have hW1 : wordsFor w 1 = 1 := by
        unfold wordsFor; simp [show ¬ w = 0 by omega, Nat.div_self hw0]
      have hT4 : c.time + 4 ≤ T₀ := by
        have htH := preTime_of_halts hp2 hH2
        simp only [ramInstrPreCost, hO2, hW1, ht2, pre2, List.length_cons, List.length_nil] at htH
        omega
      obtain ⟨_, _, _, hStep⟩ := abortHaltCode_setup G_geom hAb c hpc hZ hO hT4
      rw [hEq2, ramRunWithin, (hStep (spec := spec)).1]
      simp [decodeBoolOpt_s, decodeOrDefault]; rfl

/-- `hybPreCheck` prefix path (`9 → L → L+0..L+11 → 10`, `13` steps). -/
private theorem hybPreCheck_pref_detSteps {r_A w L abortPC maxTime : ℕ}
    {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (hw64 : 64 ≤ w) (hP9 : p'[9]? = some (.jump L))
    (hPre : ProgAt p' L (hybPreCheckCode (r_A := r_A) w L abortPC))
    (d : RAMCfg (linkRegs rChain (r_A + 16))) (hpc : d.pc = 9)
    (hZ : d.data.regs regZero = 0) (hO : d.data.regs regOne = 1)
    (hMemA : d.data.mem (d.data.regs regTmp1) = 0) (hCap0Pos : 0 < d.data.regs (capReg 0))
    (hFitA : Fits w (d.data.regs regTmp1)) (hFitA1 : Fits w (d.data.regs regTmp1 + 1))
    (hFitN : Fits w (d.data.regs regALen)) (hFitO1 : Fits w (d.data.regs regTmp2 + 1))
    (hTime : d.time + 13 ≤ maxTime) :
    let a := d.data.regs regTmp1; let n := d.data.regs regALen; let o := d.data.regs regTmp2
    ∃ d₁ : RAMCfg (linkRegs rChain (r_A + 16)),
      DetSteps w maxTime p' 13 d d₁ ∧
      d₁.pc = 10 ∧ d₁.time = d.time + 13 ∧ d₁.queries = d.queries ∧ d₁.data.mem = d.data.mem ∧
      d₁.data.regs rHybFlag = 1 ∧ d₁.data.regs rHybSavePtr = a ∧ d₁.data.regs rHybSaveLen = n ∧
      d₁.data.regs rHybSaveOut = o ∧ d₁.data.regs rGW = w ∧
      d₁.data.regs regTmp1 = a + 1 ∧ d₁.data.regs regALen = n - w ∧ d₁.data.regs regTmp2 = o + 1 ∧
      (∀ rg : Fin (linkRegs rChain r_A), rg ≠ regTmp1 → rg ≠ regALen → rg ≠ regTmp2 →
        d₁.data.regs (castReg16 rg) = d.data.regs (castReg16 rg)) := by
  intro a n o
  let body11 : RAMProgram (linkRegs rChain (r_A + 16)) :=
    [ .load rGWord regTmp1, .branch (.lt regZero rGWord) (L + 12),
      .branch (.eq (capReg 0) regZero) abortPC, .const rHybFlag 1,
      .copy rHybSavePtr regTmp1, .copy rHybSaveLen regALen, .copy rHybSaveOut regTmp2,
      .const rGW w, .bin .add regTmp1 regTmp1 regOne, .bin .sub regALen regALen rGW,
      .bin .add regTmp2 regTmp2 regOne ]
  have hBodyProg : ProgAt p' L body11 := fun i hi => by
    have hi11 : i < 11 := by simpa [body11] using hi
    have hAt := hPre i (by simp [hybPreCheckCode]; omega)
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | exact hAt
  have s0 := detStep_jump w maxTime (c := d) (by rw [hpc]; exact hP9) (by omega)
  let c1 := { d with pc := L, time := d.time + 1 }
  have hNeGS : ∀ (u : ℕ) (hu : u < 16) (k : ℕ) (hk : k < 22),
      gReg (r_A := r_A) u hu ≠ sysReg (r_R := rChain) (r_A := r_A + 16) k hk :=
    fun _ hu _ hk => gReg_ne_sysReg hu hk
  have hOK11 : detRunOK w body11 c1 := by
    have hFit1 : Fits w 1 :=
      lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
    refine ⟨hFitA, ?_, ?_, hFit1, trivial, trivial, trivial, Nat.lt_two_pow_self, ?_, ?_, ?_, trivial⟩
    · simp [detStepOK, evalCond, c1, straightCfgStep, RAMData.set, regZero, rGWord,
        (hNeGS _ _ _ _).symm, hZ, hMemA]
    · simp [detStepOK, evalCond, c1, straightCfgStep, RAMData.set, regZero, rGWord,
        (hNeGS _ _ _ _).symm, capReg_ne_gReg, hZ]; omega
    · simp [detStepOK, c1, straightCfgStep, RAMData.set, MainSecurity.RAMBinOp.eval,
        rHybFlag, rHybSavePtr, rHybSaveLen, rHybSaveOut, rGW, rGWord, regTmp1, regOne,
        (hNeGS _ _ _ _).symm, hO]; exact hFitA1
    · simp [detStepOK, c1, straightCfgStep, RAMData.set, MainSecurity.RAMBinOp.eval,
        rHybFlag, rHybSavePtr, rHybSaveLen, rHybSaveOut, rGW, rGWord, regALen, regTmp1,
        hNeGS, (hNeGS _ _ _ _).symm, sysReg_ne]; exact lt_of_le_of_lt (Nat.sub_le n w) hFitN
    · simp [detStepOK, c1, straightCfgStep, RAMData.set, MainSecurity.RAMBinOp.eval,
        rHybFlag, rHybSavePtr, rHybSaveLen, rHybSaveOut, rGW, rGWord, regTmp2, regOne, regALen,
        regTmp1, hNeGS, (hNeGS _ _ _ _).symm, sysReg_ne, hO]; exact hFitO1
  obtain ⟨s11, hpc11, ht11⟩ :=
    detSteps_straight (maxTime := maxTime) body11 c1 hBodyProg rfl (by dsimp [c1, body11]; omega) hOK11
  let c12 := straightCfgRun body11 c1
  have s12 := detStep_jump w maxTime (c := c12)
    (by rw [hpc11]; simpa [body11, hybPreCheckCode] using hPre 11 (by simp))
    (by rw [ht11]; dsimp [c1, body11]; omega)
  refine ⟨{ c12 with pc := 10, time := c12.time + 1 }, s0.trans (s11.trans s12), rfl,
    by dsimp; rw [ht11]; dsimp [c1, body11],
    by dsimp [c12]; exact straightCfgRun_queries _ c1,
    by dsimp [c12]; exact straightCfgRun_mem body11 c1 (by simp [body11, AutoFlatlinkStep.instrNoStore]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try (dsimp [c12, c1, body11, straightCfgRun, straightCfgStep, RAMData.set,
          MainSecurity.RAMBinOp.eval, rHybFlag, rHybSavePtr, rHybSaveLen, rHybSaveOut, rGW, rGWord,
          regTmp1, regALen, regTmp2, regOne, a, n, o]
         simp [gReg_ne_sysReg, (gReg_ne_sysReg _ _).symm, gReg_ne_gReg, sysReg_ne, hO]; done)
  intro rg h1 h2 h3
  refine straightCfgRun_reg_frame body11 c1 (castReg16 rg) ?_
  simp only [body11, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, List.append_nil,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨castReg16_ne_gReg _ _, castReg16_ne_gReg _ _, castReg16_ne_gReg _ _, castReg16_ne_gReg _ _,
    castReg16_ne_gReg _ _, castReg16_ne_gReg _ _,
    fun h => h1 (castReg16_injective h), fun h => h2 (castReg16_injective h),
    fun h => h3 (castReg16_injective h)⟩

/-- `hybPreCheck` non-prefix path (`9 → L → L+1 → L+12 → L+13 → 10`, `5` steps). -/
private theorem hybPreCheck_nonpref_detSteps {r_A w L abortPC maxTime : ℕ}
    {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (hP9 : p'[9]? = some (.jump L)) (hPre : ProgAt p' L (hybPreCheckCode (r_A := r_A) w L abortPC))
    (d : RAMCfg (linkRegs rChain (r_A + 16))) (hpc : d.pc = 9) (hZ : d.data.regs regZero = 0)
    (hMemPos : 0 < d.data.mem (d.data.regs regTmp1)) (hFitA : Fits w (d.data.regs regTmp1))
    (hTime : d.time + 5 ≤ maxTime) :
    ∃ d₁ : RAMCfg (linkRegs rChain (r_A + 16)),
      DetSteps w maxTime p' 5 d d₁ ∧
      d₁.pc = 10 ∧ d₁.time = d.time + 5 ∧ d₁.queries = d.queries ∧ d₁.data.mem = d.data.mem ∧
      d₁.data.regs rHybFlag = 0 ∧
      (∀ rg : Fin (linkRegs rChain r_A), d₁.data.regs (castReg16 rg) = d.data.regs (castReg16 rg)) := by
  have s0 := detStep_jump w maxTime (c := d) (by rw [hpc]; exact hP9) (by omega)
  let c1 := { d with pc := L, time := d.time + 1 }
  obtain ⟨s1, hpc1, _⟩ := detStep_straight_one (maxTime := maxTime) (.load rGWord regTmp1) c1
    (by simpa [c1, hybPreCheckCode] using hPre 0 (by simp)) hFitA (by dsimp [c1]; omega)
  let c2 := straightCfgStep (.load rGWord regTmp1) c1
  have s2 := detStep_branch w maxTime (c := c2)
    (by rw [hpc1]; simpa [c1, hybPreCheckCode] using hPre 1 (by simp))
    (by dsimp [c2, c1, straightCfgStep]; omega)
  simp only [evalCond, c2, c1, straightCfgStep, RAMData.set,
    Function.update_of_ne (gReg_ne_sysReg _ _).symm, Function.update_self, hZ, hMemPos,
    decide_true, ↓reduceIte] at s2
  let c3 := { c2 with pc := L + 12, time := c2.time + 1 }
  obtain ⟨s3, hpc3, _⟩ := detStep_straight_one (maxTime := maxTime) (.const rHybFlag 0) c3
    (by simpa [c3, hybPreCheckCode] using hPre 12 (by simp)) (Nat.two_pow_pos w)
    (by dsimp [c3, c2, c1, straightCfgStep]; omega)
  let c4 := straightCfgStep (.const rHybFlag 0) c3
  have s4 := detStep_jump w maxTime (c := c4)
    (by rw [hpc3]; simpa [c3, hybPreCheckCode] using hPre 13 (by simp))
    (by dsimp [c4, c3, c2, c1, straightCfgStep]; omega)
  refine ⟨_, s0.trans (s1.trans (s2.trans (s3.trans s4))), rfl, rfl, rfl, rfl,
    by simp [c4, straightCfgStep, RAMData.set],
    fun rg => by simp [c4, c3, c2, c1, straightCfgStep, RAMData.set, rHybFlag, rGWord, castReg16_ne_gReg]⟩

/-- `hybPreCheck` abort path (`9 → L → L+1 → L+2 → abortPC`, `4` steps). -/
private theorem hybPreCheck_abort0_detSteps {r_A w L abortPC maxTime : ℕ}
    {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (hP9 : p'[9]? = some (.jump L)) (hPre : ProgAt p' L (hybPreCheckCode (r_A := r_A) w L abortPC))
    (d : RAMCfg (linkRegs rChain (r_A + 16))) (hpc : d.pc = 9) (hZ : d.data.regs regZero = 0)
    (hMemA : d.data.mem (d.data.regs regTmp1) = 0) (hCap0 : d.data.regs (capReg 0) = 0)
    (hFitA : Fits w (d.data.regs regTmp1)) (hTime : d.time + 4 ≤ maxTime) :
    ∃ d₁ : RAMCfg (linkRegs rChain (r_A + 16)),
      DetSteps w maxTime p' 4 d d₁ ∧ d₁.pc = abortPC ∧ d₁.time = d.time + 4 ∧ d₁.queries = d.queries ∧
      (∀ rg : Fin (linkRegs rChain r_A), d₁.data.regs (castReg16 rg) = d.data.regs (castReg16 rg)) := by
  have s0 := detStep_jump w maxTime (c := d) (by rw [hpc]; exact hP9) (by omega)
  let c1 := { d with pc := L, time := d.time + 1 }
  have hP2 : ProgAt p' L [.load rGWord regTmp1, .branch (.lt regZero rGWord) (L + 12)] := fun i hi => by
    rcases i with _ | _ | _
    · simpa [hybPreCheckCode] using hPre 0 (by simp)
    · simpa [hybPreCheckCode] using hPre 1 (by simp)
    · simp at hi
  have hOK2 : detRunOK w [.load rGWord regTmp1, .branch (.lt regZero rGWord) (L + 12)] c1 :=
    ⟨hFitA, by simp [detStepOK, evalCond, c1, straightCfgStep, RAMData.set, regZero, rGWord,
      (gReg_ne_sysReg _ _).symm, hZ, hMemA], trivial⟩
  obtain ⟨s2, hpc2, _⟩ := detSteps_straight (maxTime := maxTime) _ c1 hP2 rfl (by dsimp [c1]; omega) hOK2
  let c3 := straightCfgRun [.load rGWord regTmp1, .branch (.lt regZero rGWord) (L + 12)] c1
  have s3 := detStep_branch w maxTime (c := c3)
    (by rw [hpc2]; simpa [hybPreCheckCode] using hPre 2 (by simp))
    (by dsimp [c3, c1, straightCfgRun, straightCfgStep]; omega)
  simp only [evalCond, c3, c1, straightCfgRun, straightCfgStep, RAMData.set, rGWord,
    Function.update_of_ne (capReg_ne_gReg 0 _), Function.update_of_ne (gReg_ne_sysReg _ _).symm,
    hCap0, hZ, decide_true, ↓reduceIte] at s3
  refine ⟨_, s0.trans (s2.trans s3), rfl, rfl, rfl,
    fun rg => by dsimp [c3, c1, straightCfgRun, straightCfgStep, RAMData.set, rGWord]; simp [castReg16_ne_gReg]⟩

/-- `hybPostCheck` prefix restore path (`class0JumpPC mode → L+14 → ... → modeAfterDPC mode`). -/
private theorem hybPostCheck_pref_detSteps {r_A w L guardPC maxTime : ℕ}
    {mode : CapMode} {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (hMode : mode = .one ∨ mode = .twoSum)
    (hPCls : p'[class0JumpPC mode]? = some (.jump (L + 14)))
    (hPost : ProgAt p' (L + 14) (hybPostCheckCode (r_A := r_A) mode guardPC))
    (d : RAMCfg (linkRegs rChain (r_A + 16))) (hpc : d.pc = class0JumpPC mode)
    (hZ : d.data.regs regZero = 0) (hFlag : d.data.regs rHybFlag = 1) (hGW : d.data.regs rGW = w)
    (hFitO : Fits w (d.data.regs rHybSaveOut)) (hFitOutW : Fits w (d.data.regs regOutLen + w))
    (hTime : d.time + (1 + hybPostCheckLen mode) ≤ maxTime) :
    let a := d.data.regs rHybSavePtr; let n := d.data.regs rHybSaveLen
    let o := d.data.regs rHybSaveOut; let ol := d.data.regs regOutLen
    ∃ d₁ : RAMCfg (linkRegs rChain (r_A + 16)),
      DetSteps w maxTime p' (1 + hybPostCheckLen mode) d d₁ ∧
      d₁.pc = modeAfterDPC mode ∧ d₁.time = d.time + (1 + hybPostCheckLen mode) ∧
      d₁.queries = d.queries ∧ d₁.data.mem = Function.update d.data.mem o 0 ∧
      d₁.data.regs regTmp1 = a ∧ d₁.data.regs regALen = n ∧ d₁.data.regs regTmp2 = o ∧
      d₁.data.regs regOutLen = ol + w ∧ (mode = .twoSum → d₁.data.regs regCur = 0) ∧
      (∀ rg : Fin (linkRegs rChain r_A), rg ≠ regTmp1 → rg ≠ regALen → rg ≠ regTmp2 →
        rg ≠ regOutLen → (mode = .twoSum → rg ≠ regCur) →
          d₁.data.regs (castReg16 rg) = d.data.regs (castReg16 rg)) := by
  intro a n o ol
  have sJ := detStep_jump w maxTime (c := d) (by rw [hpc]; exact hPCls) (by omega)
  let c0 := { d with pc := L + 14, time := d.time + 1 }
  let body : RAMProgram (linkRegs rChain (r_A + 16)) :=
    [ .branch (.eq rHybFlag regZero) guardPC, .copy regTmp1 rHybSavePtr, .copy regALen rHybSaveLen,
      .copy regTmp2 rHybSaveOut ] ++
    (if mode = .twoSum then [.copy regCur regZero] else []) ++
    [ .store regTmp2 regZero, .bin .add regOutLen regOutLen rGW ]
  have hBodyEq : hybPostCheckCode (r_A := r_A) mode guardPC = body ++ [.jump (modeAfterDPC mode)] := by
    rcases hMode with rfl | rfl <;> rfl
  have hBodyLen : body.length + 1 = hybPostCheckLen mode := by rcases hMode with rfl | rfl <;> rfl
  have hPBody : ProgAt p' (L + 14) body := by rw [hBodyEq] at hPost; exact (ProgAt.split_append hPost).1
  have hPJmp : p'[L + 14 + body.length]? = some (.jump (modeAfterDPC mode)) := by
    rw [hBodyEq] at hPost; exact (ProgAt.split_append hPost).2 0 (by simp)
  have hOKBody : detRunOK w body c0 := by
    rcases hMode with rfl | rfl
    · refine ⟨by simp [detStepOK, evalCond, c0, hFlag, hZ], trivial, trivial, trivial, ?_, ?_, trivial⟩
      · simp [detStepOK, c0, straightCfgStep, RAMData.set, rHybSaveOut, regTmp1, regALen, gReg_ne_sysReg]
        exact hFitO
      · simp [detStepOK, c0, straightCfgStep, RAMData.set, MainSecurity.RAMBinOp.eval,
          rGW, regOutLen, regTmp1, regALen, regTmp2, gReg_ne_sysReg, sysReg_ne, hGW]
        exact hFitOutW
    · refine ⟨by simp [detStepOK, evalCond, c0, hFlag, hZ], trivial, trivial, trivial, trivial, ?_, ?_, trivial⟩
      · simp [detStepOK, c0, straightCfgStep, RAMData.set, rHybSaveOut, regTmp1, regALen, regTmp2,
          regCur, gReg_ne_sysReg, sysReg_ne]; exact hFitO
      · simp [detStepOK, c0, straightCfgStep, RAMData.set, MainSecurity.RAMBinOp.eval,
          rGW, regOutLen, regTmp1, regALen, regTmp2, regCur, gReg_ne_sysReg, sysReg_ne, hGW]
        exact hFitOutW
  obtain ⟨sB, hpcB, htB⟩ :=
    detSteps_straight (maxTime := maxTime) body c0 hPBody rfl (by dsimp [c0]; omega) hOKBody
  let cB := straightCfgRun body c0
  have sEnd := detStep_jump w maxTime (c := cB) (by rw [hpcB]; exact hPJmp) (by rw [htB]; dsimp [c0]; omega)
  have hSteps : DetSteps w maxTime p' (1 + hybPostCheckLen mode) d
      { cB with pc := modeAfterDPC mode, time := cB.time + 1 } :=
    (show 1 + (body.length + 1) = 1 + hybPostCheckLen mode by omega) ▸ sJ.trans (sB.trans sEnd)
  refine ⟨_, hSteps, rfl, by dsimp; rw [htB]; dsimp [c0]; omega,
    straightCfgRun_queries body c0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try (rcases hMode with rfl | rfl <;>
         simp [cB, c0, body, straightCfgRun, straightCfgStep, RAMData.set,
           MainSecurity.RAMBinOp.eval, rHybSaveOut, rHybSaveLen, rGW, regTmp1, regALen, regTmp2,
           regCur, regZero, gReg_ne_sysReg, sysReg_ne, hZ, hGW, a, n, o, ol]; done)
  · intro rg h1 h2 h3 h4 h5
    refine straightCfgRun_reg_frame body c0 (castReg16 rg) ?_
    rcases hMode with rfl | rfl <;>
      simp [body, AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs]
    · exact ⟨fun h => h1 (castReg16_injective h), fun h => h2 (castReg16_injective h),
        fun h => h3 (castReg16_injective h), fun h => h4 (castReg16_injective h)⟩
    · exact ⟨fun h => h1 (castReg16_injective h), fun h => h2 (castReg16_injective h),
        fun h => h3 (castReg16_injective h), fun h => h5 rfl (castReg16_injective h),
        fun h => h4 (castReg16_injective h)⟩

/-- `2`-step deterministic jump `class0JumpPC mode → L+14 → guardPC` on non-prefix Class-0 query. -/
private theorem hybPostCheck_chain_detSteps {r_A w L guardPC maxTime : ℕ}
    {mode : CapMode} {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (hPCls : p'[class0JumpPC mode]? = some (.jump (L + 14)))
    (hPost : ProgAt p' (L + 14) (hybPostCheckCode (r_A := r_A) mode guardPC))
    (d : RAMCfg (linkRegs rChain (r_A + 16))) (hpc : d.pc = class0JumpPC mode)
    (hZ : d.data.regs regZero = 0) (hFlag : d.data.regs rHybFlag = 0) (hT : d.time + 2 ≤ maxTime) :
    DetSteps w maxTime p' 2 d { d with pc := guardPC, time := d.time + 2 } := by
  have s0 := detStep_jump w maxTime (c := d) (by rw [hpc]; exact hPCls) (by omega)
  let c1 := { d with pc := L + 14, time := d.time + 1 }
  have hp1 : p'[c1.pc]? = some (.branch (.eq rHybFlag regZero) guardPC) := by
    have h0 := hPost 0 (by cases mode <;> simp [hybPostCheckLen])
    cases mode <;> simpa [c1, hybPostCheckCode] using h0
  have s1 := detStep_branch w maxTime (c := c1) hp1 (by dsimp [c1]; omega)
  simp only [evalCond, show c1.data.regs rHybFlag = 0 from hFlag,
    show c1.data.regs regZero = 0 from hZ, decide_true, ↓reduceIte] at s1
  simpa [c1, Nat.add_assoc] using s0.trans s1

end Helpers

/-! ## §2. Query-Step Lockstep & Unified `pc = 9` Dispatch -/

section Dispatch

private def hybQueryNextCfg {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}
    (w : ℕ) (cQ : RAMCfg (linkRegs rChain r)) (q : spec.Domain) (ans : spec.Range q) :
    RAMCfg (linkRegs rChain r) :=
  let a := cQ.data.regs regTmp1; let nw := wordsFor w (cQ.data.regs regALen)
  let o := cQ.data.regs regTmp2
  let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'); let ws := packBits w bits
  { pc := cQ.pc + 1
    data := ⟨Function.update cQ.data.regs regOutLen bits.length, writeWords cQ.data.mem o ws⟩
    time := cQ.time + 1 + nw + ws.length, queries := cQ.queries + 1
    touched := cQ.touched ∪ Finset.Ico a (a + nw) ∪ Finset.Ico o (o + ws.length) }

private theorem hybQueryNextCfg_touched_lt {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w : ℕ}
    {dQ : RAMCfg (linkRegs rChain r)} {q : spec.Domain} {ans : spec.Range q}
    (hTch : ∀ x ∈ dQ.touched, x < 2 ^ w)
    (hIn : Fits w (dQ.data.regs regTmp1 + wordsFor w (dQ.data.regs regALen)))
    (hOut : Fits w (dQ.data.regs regTmp2 +
      (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length)) :
    ∀ x ∈ (hybQueryNextCfg w dQ q ans).touched, x < 2 ^ w := by
  intro x hx; dsimp [hybQueryNextCfg] at hx
  rcases Finset.mem_union.1 hx with hx12 | hx3
  · rcases Finset.mem_union.1 hx12 with hx1 | hx2
    · exact hTch x hx1
    · exact lt_trans (Finset.mem_Ico.1 hx2).2 hIn
  · exact lt_trans (Finset.mem_Ico.1 hx3).2 hOut

/-- Bundled static context for the lockstep dispatch proofs of `hybGuardProg_upgrade`. -/
private structure HybUpgCtx {ι₀ ι₁ : Type}
    (spec₀ : OracleSpec.{0, 0} ι₀) (spec₁ : OracleSpec.{0, 0} ι₁)
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    (Pt : Type) [BitCodec Pt] where
  bCap₀ : spec₀.Domain → ℕ
  bCap₁ : spec₁.Domain → ℕ
  bHead₁ : spec₁.Domain → ℕ
  r_A : ℕ
  w : ℕ
  slotWords : ℕ
  cap0 : ℕ
  abortPC : ℕ
  T₀ : ℕ
  T' : ℕ
  Q₀ : ℕ
  ℓ : ℕ
  kPt : ℕ
  qLenMax : ℕ
  B₀ : ℕ
  kind : GuardKind
  mode : CapMode
  clsPred₁ : Fin 4 → spec₁.Domain → Bool
  isScanned : spec₁.Domain → Bool
  p₀ : RAMProgram (linkRegs rChain r_A)
  p' : RAMProgram (linkRegs rChain (r_A + 16))
  G_geom : BankGeom w slotWords
  hMode : mode = .one ∨ mode = .twoSum
  M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁
  hCls₁One : mode = .one → ∀ q₁, clsPred₁ 0 q₁ = true
  hSpec : GuardClass0Spec spec₁ bCap₁ bHead₁ kind ℓ Pt (clsPred₁ 0) isScanned
  hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt
  hkPt : kPt ≤ 512
  hNE_cap₀ : ShortAnsNonemptyAt spec₀ bCap₀
  hEllFit : 26 * ℓ + 20000 < 2 ^ w
  hAbortFit : ∀ o < 15 * bankSz w,
    Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
    Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8))
  P₀ : spec₀.Domain → Bool
  hB₀ : CfgQueryBudget spec₀ w p₀ T₀ P₀
    (CapCfgInv mode 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0))
    (CapCfgB mode 6 [(8, regALen, regOutLen, abortPC)] 0 cap0)
  hT' : T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16 ≤ T'
  hP0Disp : ProgAt p₀ 8 (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8)
  hP0Ab : ProgAt p₀ abortPC (abortHaltCode w slotWords)
  hP9 : p'[9]? = some (.jump p₀.length)
  hPCls : p'[class0JumpPC mode]? = some (.jump (p₀.length + 14))
  hPPrimeMap : ∀ pc, pc < p₀.length → pc ≠ 9 → pc ≠ class0JumpPC mode →
    p'[pc]? = Option.map (mapInstr castReg16) p₀[pc]?
  hPre : ProgAt p' p₀.length (hybPreCheckCode (r_A := r_A) w p₀.length abortPC)
  hPost : ProgAt p' (p₀.length + 14)
    (hybPostCheckCode (r_A := r_A) mode (p₀.length + 14 + hybPostCheckLen mode))
  hGuard : ProgAt p' (p₀.length + 14 + hybPostCheckLen mode)
    (guardTailCode (r_A := r_A) kind w ℓ kPt (p₀.length + 14 + hybPostCheckLen mode)
      (modeAfterDPC mode) abortPC)
  hP'Ab : ProgAt p' abortPC (abortHaltCode (r_A := r_A + 16) w slotWords)
  hPLenGe : 8 + queryDispatchLen mode ≤ p₀.length

variable {ι₀ ι₁ : Type}
  {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
  [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
  [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
  {Pt : Type} [BitCodec Pt] (K : HybUpgCtx spec₀ spec₁ Pt)

private abbrev CapInv (c : RAMCfg (linkRegs rChain K.r_A)) : Prop :=
  CapCfgInv K.mode 6 [(8, regALen, regOutLen, K.abortPC)] (ConstBootInv 0 K.cap0) c

private abbrev HybHalts (fuel : ℕ) (c : RAMCfg (linkRegs rChain K.r_A)) : Prop :=
  ramRunHaltsAt spec₀ K.w K.p₀ K.T₀ K.Q₀ (15 * bankSz K.w) K.bCap₀
    (fun s => ∀ a ∈ s, a < 15 * bankSz K.w)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c

private structure HybLockstepCfg (B_used : ℕ)
    (c : RAMCfg (linkRegs rChain K.r_A)) (d : RAMCfg (linkRegs rChain (K.r_A + 16))) : Prop where
  hpc_eq : d.pc = c.pc
  hNotDispBody : ¬ (10 ≤ c.pc ∧ c.pc < 8 + queryDispatchLen K.mode)
  hTmp3At9 : c.pc = 9 → c.data.regs regTmp3 = 2 ^ K.w - 1
  hDataFits : RAMDataFits K.w c.data
  hCapInv : CapInv K c
  hMem : d.data.mem = c.data.mem
  hRegs : ∀ rg : Fin (linkRegs rChain K.r_A), d.data.regs (castReg16 rg) = c.data.regs rg
  hQueries : d.queries = c.queries
  hTime : d.time ≤ c.time + B_used
  hTouched : ∀ a ∈ d.touched, a < 2 ^ K.w

private abbrev HybGoal (fuel : ℕ)
    (c : RAMCfg (linkRegs rChain K.r_A)) (d : RAMCfg (linkRegs rChain (K.r_A + 16))) : Prop :=
  (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) K.bHead₁)
      (ramExec (spec := spec₁) K.w K.p' K.T' d)),
    ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ K.T' ∧ d_end.queries ≤ K.Q₀ ∧
      d_end.touched.card ≤ 2 ^ K.w ∧ (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
  simulateQ (restrictAnsAt (spec := spec₁) K.bCap₁)
    (decodeBoolOpt_s <$> ramExec (spec := spec₁) K.w K.p' K.T' d) =
  simulateQ K.M.restrictImpl (simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
    (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ fuel c))

private abbrev HybCont (bound : ℕ) : Prop :=
  ∀ (fuel₂ B_u' B_r' : ℕ) (c₂ : RAMCfg (linkRegs rChain K.r_A))
    (d₂ : RAMCfg (linkRegs rChain (K.r_A + 16))),
    fuel₂ < bound → B_u' + B_r' ≤ K.B₀ → HybLockstepCfg K B_u' c₂ d₂ →
    HybHalts K fuel₂ c₂ →
    HybCompGuardBudget K.M K.isScanned K.qLenMax
      (simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
        (ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ fuel₂ c₂)) B_r' →
    HybGoal K fuel₂ c₂ d₂

private theorem stepC0_det {fuel : ℕ} {c c' : RAMCfg (linkRegs rChain K.r_A)}
    (hSt : ramStepWithin (spec := spec₀) K.w RAMMacros.none K.T₀ K.p₀ c = pure (.next c'))
    (hDF : RAMDataFits K.w c.data) (hCap : CapInv K c) (hHalts : HybHalts K (fuel + 1) c) :
    ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ (fuel + 1) c =
      ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ fuel c' ∧
    RAMDataFits K.w c'.data ∧ CapInv K c' ∧ HybHalts K fuel c' := by
  have hSupp : RAMStep.next c' ∈ support (ramStepWithin (spec := spec₀) K.w RAMMacros.none K.T₀ K.p₀ c) := by
    rw [hSt]; simp
  exact ⟨by simp [ramRunWithin, hSt], ramDataFits_of_stepWithin hDF hSupp, K.hB₀.inv_next hCap hSupp,
    hHalts.2.2.2.2.2 (.next c') (by dsimp [supportAnsAt]; rw [hSt]; simp)⟩

private theorem stepC0_straight_list {basePC fuel : ℕ}
    (code : List (RAMInstr (linkRegs rChain K.r_A))) (c : RAMCfg (linkRegs rChain K.r_A))
    (hProg : ProgAt K.p₀ basePC code) (hpc : c.pc = basePC) (hOK : detRunOK K.w code c)
    (hDF : RAMDataFits K.w c.data) (hCap : CapInv K c) (hH : HybHalts K fuel c) :
    let c' := straightCfgRun code c
    ∃ f', fuel = f' + code.length ∧ c'.pc = basePC + code.length ∧
      c'.time = c.time + code.length ∧ c.time + code.length ≤ K.T₀ ∧
      ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ fuel c =
        ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ f' c' ∧
      RAMDataFits K.w c'.data ∧ CapInv K c' ∧ HybHalts K f' c' := by
  obtain ⟨f', hf', hpc', ht', hTL, hRun, ⟨hDF', hCap'⟩, hH'⟩ :=
    detSteps_straight_of_halts (Inv := fun x => RAMDataFits K.w x.data ∧ CapInv K x)
      (fun _ _ h hS => ⟨ramDataFits_of_stepWithin h.1 hS, K.hB₀.inv_next h.2 hS⟩)
      code c hProg hpc hOK ⟨hDF, hCap⟩ hH
  exact ⟨f', hf', hpc', ht', hTL, hRun, hDF', hCap', hH'⟩

private theorem stepC0_jump {fuel tgt : ℕ} {c : RAMCfg (linkRegs rChain K.r_A)}
    (hp₀J : K.p₀[c.pc]? = some (.jump tgt))
    (hDF : RAMDataFits K.w c.data) (hCap : CapInv K c) (hHalts : HybHalts K fuel c) :
    ∃ fuel₂, fuel = fuel₂ + 1 ∧
      let c₂ := { c with pc := tgt, time := c.time + 1 }
      ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ fuel c =
        ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ fuel₂ c₂ ∧
      RAMDataFits K.w c₂.data ∧ CapInv K c₂ ∧ HybHalts K fuel₂ c₂ := by
  cases fuel with
  | zero => exact False.elim hHalts
  | succ fuel₂ =>
      have hTJ : c.time + 1 ≤ K.T₀ := preTime_of_halts hp₀J hHalts
      have hSt : ramStepWithin (spec := spec₀) K.w RAMMacros.none K.T₀ K.p₀ c =
          pure (.next { c with pc := tgt, time := c.time + 1 }) := by
        unfold ramStepWithin ramStep; simp [hp₀J, ramInstrPreCost, hTJ]
      exact ⟨fuel₂, rfl, stepC0_det K hSt hDF hCap hHalts⟩

private theorem stepC0_branch {fuel tgt : ℕ} {cnd : RAMCond (linkRegs rChain K.r_A)}
    {c : RAMCfg (linkRegs rChain K.r_A)} (hp₀B : K.p₀[c.pc]? = some (.branch cnd tgt))
    (hDF : RAMDataFits K.w c.data) (hCap : CapInv K c) (hHalts : HybHalts K fuel c) :
    ∃ fuel₂, fuel = fuel₂ + 1 ∧ c.time + 1 ≤ K.T₀ ∧
      let c₂ := { c with pc := if evalCond c.data.regs cnd then tgt else c.pc + 1, time := c.time + 1 }
      ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ fuel c =
        ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ fuel₂ c₂ ∧
      RAMDataFits K.w c₂.data ∧ CapInv K c₂ ∧ HybHalts K fuel₂ c₂ := by
  cases fuel with
  | zero => exact False.elim hHalts
  | succ fuel₂ =>
      have hTB : c.time + 1 ≤ K.T₀ := preTime_of_halts hp₀B hHalts
      have hSt : ramStepWithin (spec := spec₀) K.w RAMMacros.none K.T₀ K.p₀ c =
          pure (.next { c with pc := if evalCond c.data.regs cnd then tgt else c.pc + 1,
                               time := c.time + 1 }) := by
        cases cnd <;> (unfold ramStepWithin ramStep; simp [hp₀B, ramInstrPreCost, hTB, evalCond])
      exact ⟨fuel₂, rfl, hTB, stepC0_det K hSt hDF hCap hHalts⟩

private theorem query_pre_of_halts {fuel : ℕ} {cQ : RAMCfg (linkRegs rChain K.r_A)}
    (hp₀Q : K.p₀[cQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hH : HybHalts K (fuel + 1) cQ) :
    cQ.time + (1 + wordsFor K.w (cQ.data.regs regALen)) ≤ K.T₀ ∧
    Fits K.w (cQ.data.regs regTmp1 + wordsFor K.w (cQ.data.regs regALen)) ∧
    ∃ q rem, BitCodec.decode (α := spec₀.Domain)
      (unpackWords K.w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) = some (q, rem) := by
  obtain ⟨_, hNF⟩ := pc_lt_of_halts hH
  have hPreT : cQ.time + (1 + wordsFor K.w (cQ.data.regs regALen)) ≤ K.T₀ := preTime_of_halts hp₀Q hH
  have hFitIn : Fits K.w (cQ.data.regs regTmp1 + wordsFor K.w (cQ.data.regs regALen)) := by
    by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp₀Q]
    simp [ramInstrPreCost, hPreT, h1]
  refine ⟨hPreT, hFitIn, ?_⟩
  cases hDec : BitCodec.decode (α := spec₀.Domain)
      (unpackWords K.w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) with
  | none =>
      exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp₀Q]
      simp [ramInstrPreCost, hPreT, hFitIn, hDec]
  | some qr => exact ⟨qr.1, qr.2, rfl⟩

private theorem hybQueryStep0_facts {fuelQ : ℕ} {cQ : RAMCfg (linkRegs rChain K.r_A)}
    {q : spec₀.Domain} {rem : List Bool}
    (hp₀Q : K.p₀[cQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hDec₀ : BitCodec.decode (α := spec₀.Domain)
      (unpackWords K.w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) = some (q, rem))
    (hHaltsQ : HybHalts K (fuelQ + 1) cQ) :
    let a := cQ.data.regs regTmp1; let nw := wordsFor K.w (cQ.data.regs regALen)
    let o := cQ.data.regs regTmp2
    cQ.time + (1 + nw) ≤ K.T₀ ∧ Fits K.w (a + nw) ∧
    (∀ (ans : spec₀.Range q), ShortAnsAt spec₀ K.bCap₀ q ans →
      let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q'); let ws := packBits K.w bits
      Fits K.w bits.length ∧ Fits K.w (o + ws.length) ∧ cQ.time + 1 + nw + ws.length ≤ K.T₀ ∧
      RAMStep.next (hybQueryNextCfg K.w cQ q ans) ∈
        support (ramStepWithin (spec := spec₀) K.w RAMMacros.none K.T₀ K.p₀ cQ) ∧
      RAMStep.next (hybQueryNextCfg K.w cQ q ans) ∈
        supportAnsAt (spec := spec₀) K.bCap₀
          (ramStepWithin (spec := spec₀) K.w RAMMacros.none K.T₀ K.p₀ cQ)) ∧
    simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
        (ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ (fuelQ + 1) cQ) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec₀ K.bCap₀) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec₀ K.bCap₀) _) >>= fun u =>
        simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
          (ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ fuelQ
            (hybQueryNextCfg K.w cQ q u.1))) := by
  intro a nw o
  obtain ⟨_, hNF⟩ := pc_lt_of_halts hHaltsQ
  obtain ⟨hPreT, hFitIn, _⟩ := query_pre_of_halts K hp₀Q hHaltsQ
  have hRaw : ramStepWithin (spec := spec₀) K.w RAMMacros.none K.T₀ K.p₀ cQ =
      ((OracleSpec.query (spec := unifSpec + spec₀) (.inr q) : OracleComp (unifSpec + spec₀) _) >>=
        fun ans =>
          let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q')
          let ws := packBits K.w bits
          if Fits K.w bits.length ∧ Fits K.w (o + ws.length) ∧ cQ.time + 1 + nw + ws.length ≤ K.T₀ then
            pure (.next (hybQueryNextCfg K.w cQ q ans))
          else pure .fault) := by
    unfold ramStepWithin ramStep
    simp only [hp₀Q, ramInstrPreCost, hDec₀, hPreT, hFitIn, ↓reduceIte, bind_assoc]
    refine bind_congr fun ans => ?_
    by_cases h1 : Fits K.w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q')).length ∧
        Fits K.w (o + (packBits K.w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q'))).length)
    · by_cases h2 : cQ.time + 1 + nw +
          (packBits K.w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q'))).length ≤ K.T₀
      · simp [h1, h2, o, nw, hybQueryNextCfg, Finset.union_assoc]
      · simp [h1, h2, o, nw]
    · have h1' : ¬ (Fits K.w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q')).length ∧
          Fits K.w (o + (packBits K.w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q'))).length) ∧
          cQ.time + 1 + nw + (packBits K.w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q'))).length ≤ K.T₀) :=
        fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, h1', o, nw]
  have hPerCap : ∀ (ans : spec₀.Range q), ShortAnsAt spec₀ K.bCap₀ q ans →
      let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q'); let ws := packBits K.w bits
      Fits K.w bits.length ∧ Fits K.w (o + ws.length) ∧ cQ.time + 1 + nw + ws.length ≤ K.T₀ := by
    intro ans hSh bits ws; by_contra hBad; apply hNF; dsimp [supportAnsAt]
    rw [hRaw, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
    rw [map_eq_bind_pure_comp, bind_assoc, mem_support_bind_iff]
    exact ⟨⟨ans, hSh⟩, by simp, by simp [hBad, bits, ws]⟩
  refine ⟨hPreT, hFitIn, fun ans hSh => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hPerCap ans hSh
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rw [hRaw, mem_support_bind_iff]; exact ⟨ans, by simp, by simp [h1, h2, h3]⟩
    · dsimp [supportAnsAt]; rw [hRaw, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
      rw [map_eq_bind_pure_comp, bind_assoc, mem_support_bind_iff]
      exact ⟨⟨ans, hSh⟩, by simp, by simp [h1, h2, h3]⟩
  · simp only [ramRunWithin, hRaw, bind_assoc, simulateQ_bind, simulateQ_spec_query]
    dsimp only [restrictAnsAt]; rw [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun ⟨ans, hSh⟩ => ?_
    obtain ⟨h1, h2, h3⟩ := hPerCap ans hSh
    simp only [Function.comp_apply, pure_bind, simulateQ_pure, h1, h2, h3, and_self, ↓reduceIte]

private theorem hybExecQueryD_eq {dQ : RAMCfg (linkRegs rChain (K.r_A + 16))}
    {q₁ : spec₁.Domain} {rem : List Bool}
    (hp'Q : K.p'[dQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hLtT : dQ.time < K.T') (hPreT : dQ.time + (1 + wordsFor K.w (dQ.data.regs regALen)) ≤ K.T')
    (hFitIn : Fits K.w (dQ.data.regs regTmp1 + wordsFor K.w (dQ.data.regs regALen)))
    (hDec₁ : BitCodec.decode (α := spec₁.Domain)
      (unpackWords K.w dQ.data.mem (dQ.data.regs regTmp1) (dQ.data.regs regALen)) = some (q₁, rem)) :
    ramExec (spec := spec₁) K.w K.p' K.T' dQ =
      ((OracleSpec.query (spec := unifSpec + spec₁) (.inr q₁) : OracleComp (unifSpec + spec₁) _) >>=
        fun ans =>
          let bits := BitCodec.encode (⟨q₁, ans⟩ : Σ q', spec₁.Range q')
          let ws := packBits K.w bits
          let d' := hybQueryNextCfg K.w dQ q₁ ans
          if Fits K.w bits.length ∧ Fits K.w (dQ.data.regs regTmp2 + ws.length) ∧ d'.time ≤ K.T' then
            ramExec (spec := spec₁) K.w K.p' K.T' d'
          else pure none) := by
  rw [ramExec_step K.w K.p' K.T' dQ hLtT]; unfold ramStepWithin ramStep
  simp only [hp'Q, ramInstrPreCost, hPreT, hFitIn, hDec₁, ↓reduceIte, bind_assoc]
  refine bind_congr fun ans => ?_
  by_cases h1 : Fits K.w (BitCodec.encode (⟨q₁, ans⟩ : Σ q', spec₁.Range q')).length ∧
      Fits K.w (dQ.data.regs regTmp2 + (packBits K.w (BitCodec.encode (⟨q₁, ans⟩ : Σ q', spec₁.Range q'))).length)
  · by_cases h2 : (hybQueryNextCfg K.w dQ q₁ ans).time ≤ K.T'
    · have h2' : dQ.time + 1 + wordsFor K.w (dQ.data.regs regALen) +
          (packBits K.w (BitCodec.encode (⟨q₁, ans⟩ : Σ q', spec₁.Range q'))).length ≤ K.T' := h2
      simp only [h1, h2', and_self, ↓reduceIte, pure_bind, hybQueryNextCfg, Finset.union_assoc]
    · have h2' : ¬ (dQ.time + 1 + wordsFor K.w (dQ.data.regs regALen) +
          (packBits K.w (BitCodec.encode (⟨q₁, ans⟩ : Σ q', spec₁.Range q'))).length ≤ K.T') := h2
      simp [h1, h2, h2']
  · have h1' : ¬ (Fits K.w (BitCodec.encode (⟨q₁, ans⟩ : Σ q', spec₁.Range q')).length ∧
        Fits K.w (dQ.data.regs regTmp2 + (packBits K.w (BitCodec.encode (⟨q₁, ans⟩ : Σ q', spec₁.Range q'))).length) ∧
        (hybQueryNextCfg K.w dQ q₁ ans).time ≤ K.T') := fun h => h1 ⟨h.1, h.2.1⟩
    simp [h1, h1']

/-- Shared query-bind closing combinator for prefix, chain, and challenge query arms. -/
private theorem hybDispatch_query_close
    {fuelQ : ℕ} {cQ : RAMCfg (linkRegs rChain K.r_A)} {dQ : RAMCfg (linkRegs rChain (K.r_A + 16))}
    {q : spec₀.Domain}
    (hSimRun₀ : simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
        (ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ (fuelQ + 1) cQ) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec₀ K.bCap₀) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec₀ K.bCap₀) _) >>= fun u =>
        simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
          (ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ fuelQ
            (hybQueryNextCfg K.w cQ q u.1))))
    (hExecD : ramExec (spec := spec₁) K.w K.p' K.T' dQ =
      ((OracleSpec.query (spec := unifSpec + spec₁) (.inr (K.M.mapQ q)) :
        OracleComp (unifSpec + spec₁) _) >>= fun ans =>
        let bits := BitCodec.encode (⟨K.M.mapQ q, ans⟩ : Σ q', spec₁.Range q')
        let ws := packBits K.w bits
        let d' := hybQueryNextCfg K.w dQ (K.M.mapQ q) ans
        if Fits K.w bits.length ∧ Fits K.w (dQ.data.regs regTmp2 + ws.length) ∧ d'.time ≤ K.T' then
          ramExec (spec := spec₁) K.w K.p' K.T' d'
        else pure none))
    (hCapToHead : ∀ ans, ShortAnsAt spec₁ K.bCap₁ (K.M.mapQ q) ans →
      ShortAnsAt spec₁ K.bHead₁ (K.M.mapQ q) ans)
    (hPerHead : ∀ (ans : spec₁.Range (K.M.mapQ q)), ShortAnsAt spec₁ K.bHead₁ (K.M.mapQ q) ans →
      let bits := BitCodec.encode (⟨K.M.mapQ q, ans⟩ : Σ q', spec₁.Range q')
      let ws := packBits K.w bits
      Fits K.w bits.length ∧ Fits K.w (dQ.data.regs regTmp2 + ws.length) ∧
      (hybQueryNextCfg K.w dQ (K.M.mapQ q) ans).time ≤ K.T' ∧
      (∀ o' ∈ support (simulateQ (restrictAnsAt (spec := spec₁) K.bHead₁)
          (ramExec (spec := spec₁) K.w K.p' K.T' (hybQueryNextCfg K.w dQ (K.M.mapQ q) ans))),
        ∃ out d_end, o' = some (out, d_end) ∧ d_end.time ≤ K.T' ∧ d_end.queries ≤ K.Q₀ ∧
          d_end.touched.card ≤ 2 ^ K.w ∧
          (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
      (ShortAnsAt spec₁ K.bCap₁ (K.M.mapQ q) ans →
        simulateQ (restrictAnsAt (spec := spec₁) K.bCap₁)
          (decodeBoolOpt_s <$> ramExec (spec := spec₁) K.w K.p' K.T'
            (hybQueryNextCfg K.w dQ (K.M.mapQ q) ans)) =
        simulateQ K.M.restrictImpl
          (simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
            (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ fuelQ
              (hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ ans)))))) :
    HybGoal K (fuelQ + 1) cQ dQ := by
  refine ⟨fun o' ho' => ?_, ?_⟩
  · rw [hExecD, simulateQ_bind, simulateQ_spec_query] at ho'
    dsimp only [restrictAnsAt] at ho'
    rw [map_eq_bind_pure_comp, bind_assoc, mem_support_bind_iff] at ho'
    obtain ⟨⟨ans, hHead⟩, _, hC⟩ := ho'; simp only [Function.comp_apply, pure_bind] at hC
    obtain ⟨h1, h2, h3, hSupp, _⟩ := hPerHead ans hHead
    simp only [h1, h2, h3, and_self, ↓reduceIte] at hC; exact hSupp o' hC
  · have hMapR : simulateQ K.M.restrictImpl (simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
        (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ (fuelQ + 1) cQ)) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec₁ K.bCap₁) (.inr (K.M.mapQ q)) :
          OracleComp (unifSpec + specAnsAt spec₁ K.bCap₁) _) >>= fun u =>
          simulateQ K.M.restrictImpl (simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
            (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ fuelQ
              (hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ u.1))))) := by
      rw [simulateQ_map, hSimRun₀, map_bind, simulateQ_bind, simulateQ_spec_query]
      dsimp only [HybTargetMap.restrictImpl]; rw [map_eq_bind_pure_comp, bind_assoc]
      exact congrArg _ (funext fun u => by simp only [Function.comp_apply, pure_bind, simulateQ_map])
    rw [hMapR, hExecD, map_bind, simulateQ_bind, simulateQ_spec_query]
    dsimp only [restrictAnsAt]; rw [map_eq_bind_pure_comp, bind_assoc]
    refine congrArg _ (funext fun ⟨ans, hCap₁⟩ => ?_); simp only [Function.comp_apply, pure_bind]
    obtain ⟨h1, h2, h3, _, hEq⟩ := hPerHead ans (hCapToHead ans hCap₁)
    simp only [h1, h2, h3, and_self, ↓reduceIte]; exact hEq hCap₁

private theorem hybDispatch_prefix_query
    {B_used B_rem fuelQ : ℕ} (hBSum : B_used + B_rem ≤ K.B₀)
    {cQ : RAMCfg (linkRegs rChain K.r_A)} {dQ : RAMCfg (linkRegs rChain (K.r_A + 16))}
    {q : spec₀.Domain} {rem : List Bool}
    (hpcQ : dQ.pc = cQ.pc) (hpcJump : cQ.pc + 1 = class0JumpPC K.mode)
    (hp₀Q : K.p₀[cQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hp₀Jump : K.p₀[class0JumpPC K.mode]? = some (.jump (modeAfterDPC K.mode)))
    (hp'Q : K.p'[dQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hDFQ : RAMDataFits K.w cQ.data) (hCapInvQ : CapInv K cQ)
    (hZQ : cQ.data.regs regZero = 0) (hMemQ : dQ.data.mem = cQ.data.mem)
    (hQueriesQ : dQ.queries = cQ.queries) (hTimeQ : dQ.time ≤ cQ.time + B_used + 12)
    (hTchQ : ∀ x ∈ dQ.touched, x < 2 ^ K.w)
    (hFlQ : dQ.data.regs rHybFlag = 1) (hSPQ : dQ.data.regs rHybSavePtr = cQ.data.regs regTmp1)
    (hSLQ : dQ.data.regs rHybSaveLen = cQ.data.regs regALen)
    (hSOQ : dQ.data.regs rHybSaveOut = cQ.data.regs regTmp2) (hGWQ : dQ.data.regs rGW = K.w)
    (hT1Q : dQ.data.regs regTmp1 = cQ.data.regs regTmp1 + 1)
    (hALQ : dQ.data.regs regALen = cQ.data.regs regALen - K.w)
    (hT2Q : dQ.data.regs regTmp2 = cQ.data.regs regTmp2 + 1)
    (hCurZero : K.mode = .twoSum → cQ.data.regs regCur = 0)
    (hRegsOther : ∀ rg : Fin (linkRegs rChain K.r_A),
      rg ≠ regTmp1 → rg ≠ regALen → rg ≠ regTmp2 → (K.mode = .twoSum → rg ≠ regCur) →
        dQ.data.regs (castReg16 rg) = cQ.data.regs rg)
    (hDec₀ : BitCodec.decode (α := spec₀.Domain)
      (unpackWords K.w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) = some (q, rem))
    (hPref : K.M.isPref q = true) (hHaltsQ : HybHalts K (fuelQ + 1) cQ)
    (hCBQ : HybCompGuardBudget K.M K.isScanned K.qLenMax
      (simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
        (ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ (fuelQ + 1) cQ)) B_rem)
    (hCont : HybCont K (fuelQ + 1)) :
    HybGoal K (fuelQ + 1) cQ dQ := by
  have hw0 : 0 < K.w := by have := K.G_geom.hw_lo; omega
  let a := cQ.data.regs regTmp1; let n := cQ.data.regs regALen; let o := cQ.data.regs regTmp2
  let nw := wordsFor K.w n
  obtain ⟨hPreT₀, hFitIn, hCapAnsOK, hSimRun₀⟩ := hybQueryStep0_facts K hp₀Q hDec₀ hHaltsQ
  obtain ⟨_, hwn, hDec₁, _⟩ := K.M.pref_word0_zero q cQ.data.mem a n rem hPref hDFQ.2 hDec₀
  have hNwEq : wordsFor K.w (n - K.w) + 1 = nw := by
    have := wordsFor_add_w hw0 (n - K.w); rw [Nat.add_sub_cancel' (Nat.le_of_lt hwn)] at this
    dsimp only [nw]; omega
  have hFitIn' : Fits K.w (dQ.data.regs regTmp1 + wordsFor K.w (dQ.data.regs regALen)) := by
    rw [hT1Q, hALQ]; dsimp only [a, nw, n] at hFitIn hNwEq ⊢; unfold Fits at hFitIn ⊢; omega
  rw [hSimRun₀] at hCBQ
  simp only [HybCompGuardBudget, OracleComp.construct_query_bind, hPref, ↓reduceIte] at hCBQ
  obtain ⟨h18Le, hCBCont⟩ := hCBQ
  have hT' := K.hT'
  have hExecD := hybExecQueryD_eq K hp'Q (by unfold abortOnceCost at hT'; omega)
    (by rw [hALQ]; dsimp only [nw, n] at hNwEq hPreT₀ ⊢; unfold abortOnceCost at hT'; omega)
    hFitIn' (by rw [hMemQ, hT1Q, hALQ]; exact hDec₁)
  refine hybDispatch_query_close K hSimRun₀ hExecD
    (fun ans hC => by unfold ShortAnsAt at hC ⊢; have := K.hSpec.bCap_le_bHeadline (K.M.mapQ q); omega)
    (fun ans hHead => ?_)
  have hSh₀ : ShortAnsAt spec₀ K.bCap₀ q (K.M.rEq q ▸ ans) := K.M.budget_pref q ans hPref hHead
  obtain ⟨hF1, hF2, hT0_a, hSupp₀, hAns₀⟩ := hCapAnsOK (K.M.rEq q ▸ ans) hSh₀
  let bits₁ := BitCodec.encode (⟨K.M.mapQ q, ans⟩ : Σ q', spec₁.Range q'); let ws₁ := packBits K.w bits₁
  let bits₀ := BitCodec.encode (⟨q, K.M.rEq q ▸ ans⟩ : Σ q', spec₀.Range q'); let ws₀ := packBits K.w bits₀
  have hBitsEq : bits₀ = List.replicate K.w false ++ bits₁ := K.M.encode_ans_pref q ans hPref
  have hBitsLen : bits₀.length = K.w + bits₁.length := by rw [hBitsEq, List.length_append, List.length_replicate]
  have hWsEq : ws₀ = 0 :: ws₁ := by dsimp [ws₀]; rw [hBitsEq]; exact packBits_replicate_false_append hw0 bits₁
  have hWsLen : ws₀.length = ws₁.length + 1 := by rw [hWsEq]; simp
  have hF1' : Fits K.w bits₁.length := by unfold Fits at hF1 ⊢; dsimp [bits₀] at hBitsLen; omega
  have hF2' : Fits K.w (dQ.data.regs regTmp2 + ws₁.length) := by
    rw [hT2Q]; dsimp only [o, ws₀, bits₀] at hF2 hWsLen ⊢; unfold Fits at hF2 ⊢; omega
  have hPostLe : hybPostCheckLen K.mode ≤ 8 := by rcases K.hMode with hM | hM <;> (rw [hM]; decide)
  let dNext₁ := hybQueryNextCfg K.w dQ (K.M.mapQ q) ans
  have hTDPost : dNext₁.time + (1 + hybPostCheckLen K.mode) ≤ K.T' := by
    dsimp [dNext₁, hybQueryNextCfg, bits₁, ws₁] at *; rw [hALQ]
    have hT0_0 : cQ.time + 1 + nw + ws₀.length ≤ K.T₀ := hT0_a
    dsimp only [nw, n, ws₀, bits₀] at hNwEq hWsLen hT0_0 ⊢; unfold abortOnceCost at hT'; omega
  have hRegD1 : ∀ (rg : Fin (linkRegs rChain (K.r_A + 16))), rg ≠ regOutLen →
      dNext₁.data.regs rg = dQ.data.regs rg := fun rg hne => by
    dsimp [dNext₁, hybQueryNextCfg]; exact Function.update_of_ne hne _ _
  have hZ1 : dNext₁.data.regs regZero = 0 :=
    (hRegD1 regZero (sysReg_ne (by decide))).trans
      ((hRegsOther regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))
        (sysReg_ne (by decide)) (fun _ => sysReg_ne (by decide))).trans hZQ)
  obtain ⟨d₂, sPost, hpc2, ht2, hq2, hmem2, hT1_2, hAL_2, hT2_2, hOL_2, hCur_2, hOth_2⟩ :=
    hybPostCheck_pref_detSteps K.hMode K.hPCls K.hPost dNext₁
      (by dsimp [dNext₁, hybQueryNextCfg]; rw [hpcQ]; exact hpcJump)
      hZ1 ((hRegD1 rHybFlag (gReg_ne_sysReg _ _)).trans hFlQ)
      ((hRegD1 rGW (gReg_ne_sysReg _ _)).trans hGWQ)
      (by rw [hRegD1 rHybSaveOut (gReg_ne_sysReg _ _), hSOQ]; unfold Fits at hF2 ⊢; omega)
      (by dsimp [dNext₁, hybQueryNextCfg]; rw [Function.update_self]
          exact lt_of_le_of_lt (by dsimp [bits₀, bits₁] at hBitsLen ⊢; omega) hF1)
      hTDPost
  obtain ⟨fuel₂, hFuelEq, hRun₁Eq, hDF₂, hCap₂, hHalts₂⟩ :=
    stepC0_jump K (by dsimp [hybQueryNextCfg]; rwa [hpcJump])
      (ramDataFits_of_stepWithin hDFQ hSupp₀) (K.hB₀.inv_next hCapInvQ hSupp₀)
      (hHaltsQ.2.2.2.2.2 (.next (hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ ans))) hAns₀)
  have hCB₂ := hCBCont ⟨K.M.rEq q ▸ ans, hSh₀⟩; rw [hRun₁Eq] at hCB₂
  let c₂ := { hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ ans) with
    pc := modeAfterDPC K.mode, time := (hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ ans)).time + 1 }
  have hRes := hCont fuel₂ (B_used + 18) (B_rem - 18) c₂ d₂ (by omega) (by omega)
    { hpc_eq := hpc2
      hNotDispBody := by rcases K.hMode with hM | hM <;> (dsimp [c₂]; rw [hM]; dsimp [modeAfterDPC, queryDispatchLen]; omega)
      hTmp3At9 := by intro h9; rcases K.hMode with hM | hM <;> (dsimp [c₂] at h9; rw [hM] at h9; simp [modeAfterDPC, queryDispatchLen] at h9)
      hDataFits := hDF₂, hCapInv := hCap₂
      hMem := by
        rw [hmem2, hRegD1 rHybSaveOut (gReg_ne_sysReg _ _), hSOQ]
        dsimp only [dNext₁, c₂, hybQueryNextCfg]; rw [hMemQ, hT2Q, writeWords_zero_cons, ← hWsEq]
      hRegs := fun rg => by
        dsimp only [c₂, hybQueryNextCfg]
        by_cases h1 : rg = regTmp1
        · subst h1; change d₂.data.regs regTmp1 = _
          rw [Function.update_of_ne (sysReg_ne (by decide)), hT1_2, hRegD1 rHybSavePtr (gReg_ne_sysReg _ _), hSPQ]
        · by_cases h2 : rg = regALen
          · subst h2; change d₂.data.regs regALen = _
            rw [Function.update_of_ne (sysReg_ne (by decide)), hAL_2, hRegD1 rHybSaveLen (gReg_ne_sysReg _ _), hSLQ]
          · by_cases h3 : rg = regTmp2
            · subst h3; change d₂.data.regs regTmp2 = _
              rw [Function.update_of_ne (sysReg_ne (by decide)), hT2_2, hRegD1 rHybSaveOut (gReg_ne_sysReg _ _), hSOQ]
            · by_cases h4 : rg = regOutLen
              · subst h4; change d₂.data.regs regOutLen = _; rw [Function.update_self, hOL_2]
                dsimp [dNext₁, hybQueryNextCfg]; rw [Function.update_self]; dsimp [bits₀, bits₁] at hBitsLen ⊢; omega
              · by_cases h5 : K.mode = .twoSum ∧ rg = regCur
                · rcases h5 with ⟨hMT, rfl⟩; change d₂.data.regs regCur = _
                  rw [Function.update_of_ne (sysReg_ne (by decide)), hCur_2 hMT, hCurZero hMT]
                · have h5' : K.mode = .twoSum → rg ≠ regCur := fun hMT hEq => h5 ⟨hMT, hEq⟩
                  rw [Function.update_of_ne h4, hOth_2 rg h1 h2 h3 h4 h5',
                    hRegD1 (castReg16 rg) (fun h => h4 (castReg16_injective h))]
                  exact hRegsOther rg h1 h2 h3 h5'
      hQueries := by rw [hq2]; dsimp [dNext₁, c₂, hybQueryNextCfg]; rw [hQueriesQ]
      hTime := by
        rw [ht2]; dsimp [dNext₁, c₂, hybQueryNextCfg]; rw [hALQ]
        dsimp [nw, n, ws₀, ws₁, bits₀, bits₁] at hNwEq hWsLen ⊢; omega
      hTouched := DetSteps.touched_lt sPost (hybQueryNextCfg_touched_lt hTchQ hFitIn' hF2') }
    hHalts₂ hCB₂
  refine ⟨hF1', hF2', by dsimp [dNext₁] at hTDPost; omega, ?_, fun _ => ?_⟩
  · rw [DetSteps.ramExec_eq sPost]; exact hRes.1
  · rw [DetSteps.ramExec_eq sPost, hRun₁Eq]; exact hRes.2

private theorem hybDispatch_chain_query
    {B_used B_rem fuelQ : ℕ} (hBSum : B_used + B_rem ≤ K.B₀)
    {cQ : RAMCfg (linkRegs rChain K.r_A)} {dQ : RAMCfg (linkRegs rChain (K.r_A + 16))}
    {q : spec₀.Domain} {rem : List Bool}
    (hpcQ : dQ.pc = cQ.pc) (hpcJump : cQ.pc + 1 = class0JumpPC K.mode)
    (hp₀Q : K.p₀[cQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hp₀Jump : K.p₀[class0JumpPC K.mode]? = some (.jump (modeAfterDPC K.mode)))
    (hp'Q : K.p'[dQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hDFQ : RAMDataFits K.w cQ.data) (hCapInvQ : CapInv K cQ)
    (hZQ : cQ.data.regs regZero = 0) (hOQ : cQ.data.regs regOne = 1)
    (hMemQ : dQ.data.mem = cQ.data.mem)
    (hRegsQ : ∀ rg : Fin (linkRegs rChain K.r_A), dQ.data.regs (castReg16 rg) = cQ.data.regs rg)
    (hQueriesQ : dQ.queries = cQ.queries) (hTimeQ : dQ.time ≤ cQ.time + B_used + 4)
    (hTchQ : ∀ x ∈ dQ.touched, x < 2 ^ K.w) (hFlQ : dQ.data.regs rHybFlag = 0)
    (hDec₀ : BitCodec.decode (α := spec₀.Domain)
      (unpackWords K.w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) = some (q, rem))
    (hPref : K.M.isPref q = false) (hClsTrue : K.clsPred₁ 0 (K.M.mapQ q) = true)
    (hHaltsQ : HybHalts K (fuelQ + 1) cQ)
    (hCBQ : HybCompGuardBudget K.M K.isScanned K.qLenMax
      (simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
        (ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ (fuelQ + 1) cQ)) B_rem)
    (hCont : HybCont K (fuelQ + 1)) :
    HybGoal K (fuelQ + 1) cQ dQ := by
  have hw64 : 64 ≤ K.w := K.G_geom.hw_lo; have hw192 : K.w ≤ 192 := K.G_geom.hw_hi
  have hw0 : 0 < K.w := by omega
  let a := cQ.data.regs regTmp1; let n := cQ.data.regs regALen; let o := cQ.data.regs regTmp2
  let nw := wordsFor K.w n
  obtain ⟨hPreT₀, hFitIn, hCapAnsOK, hSimRun₀⟩ := hybQueryStep0_facts K hp₀Q hDec₀ hHaltsQ
  obtain ⟨_, hDec₁⟩ := K.M.nonpref_word0_pos q cQ.data.mem a n rem hPref hDFQ.2 hDec₀
  rw [hSimRun₀] at hCBQ
  simp only [HybCompGuardBudget, OracleComp.construct_query_bind, hPref, Bool.false_eq_true,
    ↓reduceIte, hClsTrue] at hCBQ
  obtain ⟨hQLenLe, hGCostLe, hCBCont⟩ := hCBQ
  obtain ⟨ans₀, hSh₀⟩ := K.hNE_cap₀ q
  obtain ⟨_, _, _, _, hAns₀⟩ := hCapAnsOK ans₀ hSh₀
  have hHalts₁_0 := hHaltsQ.2.2.2.2.2 (.next (hybQueryNextCfg K.w cQ q ans₀)) hAns₀
  have hQ1Le : cQ.queries + 1 ≤ K.Q₀ ∧ o < 15 * bankSz K.w := by
    cases fuelQ with
    | zero => exact False.elim hHalts₁_0
    | succ _ =>
        let ans₁ : spec₁.Range (K.M.mapQ q) := (K.M.rEq q).symm ▸ ans₀
        have hAnsEq0 : (K.M.rEq q) ▸ ans₁ = ans₀ :=
          (show ∀ {α β : Type} (h : α = β) (x : β), h ▸ (h.symm ▸ x) = x by rintro _ _ rfl _; rfl)
            (K.M.rEq q) ans₀
        have hBitsEq0 : BitCodec.encode (⟨q, ans₀⟩ : Σ q', spec₀.Range q') =
            BitCodec.encode (⟨K.M.mapQ q, ans₁⟩ : Σ q', spec₁.Range q') := by
          rw [← hAnsEq0]; exact K.M.encode_ans_nonpref q ans₁ hPref
        have hPos0 : 1 ≤ (packBits K.w (BitCodec.encode (⟨q, ans₀⟩ : Σ q', spec₀.Range q'))).length := by
          rw [packBits_length hw0, hBitsEq0]; unfold wordsFor
          simp only [show ¬ K.w = 0 by omega, ↓reduceIte]
          have := K.hSpec.nonempty_bits (K.M.mapQ q) ans₁ hClsTrue; exact Nat.div_pos (by omega) hw0
        exact ⟨hHalts₁_0.2.1,
          hHalts₁_0.2.2.2.1 o (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))⟩
  obtain ⟨hFitHeadMax, hFitOutMax⟩ := K.hAbortFit o hQ1Le.2
  have hDA : dQ.data.regs regTmp1 = a := hRegsQ regTmp1
  have hDN : dQ.data.regs regALen = n := hRegsQ regALen
  have hDO : dQ.data.regs regTmp2 = o := hRegsQ regTmp2
  have hT' := K.hT'
  have hExecD := hybExecQueryD_eq K hp'Q (by unfold abortOnceCost at hT'; omega)
    (by rw [hDN]; dsimp only [n] at *; unfold abortOnceCost at hT'; omega)
    (by rw [hDA, hDN]; exact hFitIn) (by rw [hMemQ, hDA, hDN]; exact hDec₁)
  refine hybDispatch_query_close K hSimRun₀ hExecD
    (fun ans hC => by unfold ShortAnsAt at hC ⊢; have := K.hSpec.bCap_le_bHeadline (K.M.mapQ q); omega)
    (fun ans hHead => ?_)
  let bits := BitCodec.encode (⟨K.M.mapQ q, ans⟩ : Σ q', spec₁.Range q'); let ws := packBits K.w bits
  have hPairLe := K.hSpec.headline_pair_len_le (K.M.mapQ q) ans hClsTrue hHead
  have hBitsMax : bits.length ≤ 3 * K.qLenMax + 9 * K.ℓ + 2 ^ 23 + 8 := by
    dsimp [bits]; clear * - hPairLe hQLenLe; omega
  have hWsMax : ws.length ≤ wordsFor K.w (3 * K.qLenMax + 9 * K.ℓ + 2 ^ 23 + 8) := by
    dsimp [ws]; rw [packBits_length hw0]; exact wordsFor_mono K.w hBitsMax
  have hFBits : Fits K.w bits.length := lt_of_le_of_lt hBitsMax hFitHeadMax
  have hFOut : Fits K.w (o + ws.length) := lt_of_le_of_lt (Nat.add_le_add_left hWsMax o) hFitOutMax
  have hGCostMax : guardStepCost K.isScanned K.w (K.M.mapQ q) ≤ 5 * wordsFor K.w K.qLenMax + 1600 := by
    unfold guardStepCost; split_ifs
    · have hWM := wordsFor_mono K.w hQLenLe; clear * - hWM; omega
    · omega
  have hTimeAll : (dQ.time + 1 + nw + ws.length) + 2 +
      guardStepCost K.isScanned K.w (K.M.mapQ q) + 4 ≤ K.T' := by
    dsimp only [nw, n] at hPreT₀ ⊢; unfold abortOnceCost at hT'
    clear * - hTimeQ hPreT₀ hBSum hWsMax hGCostMax hT'; omega
  let dNext₁ := hybQueryNextCfg K.w dQ (K.M.mapQ q) ans
  let guardPC := K.p₀.length + 14 + hybPostCheckLen K.mode
  let d₂ := { dNext₁ with pc := guardPC, time := dNext₁.time + 2 }
  have hZeroD1 : dNext₁.data.regs regZero = 0 := by
    dsimp [dNext₁, hybQueryNextCfg]; rw [Function.update_of_ne (sysReg_ne (by decide))]
    exact (hRegsQ regZero).trans hZQ
  have hFlagD1 : dNext₁.data.regs rHybFlag = 0 := by
    dsimp [dNext₁, hybQueryNextCfg, rHybFlag, regOutLen]
    rw [Function.update_of_ne (gReg_ne_sysReg (by decide) (by decide))]; exact hFlQ
  have sJump := hybPostCheck_chain_detSteps (w := K.w) (guardPC := guardPC) (maxTime := K.T')
    K.hPCls K.hPost dNext₁ (by dsimp [dNext₁, hybQueryNextCfg]; rw [hpcQ]; exact hpcJump)
    hZeroD1 hFlagD1 (by dsimp [dNext₁, hybQueryNextCfg, nw, n, ws, bits] at hTimeAll ⊢; rw [hDN]; dsimp only [n]; omega)
  have hTch₁ := hybQueryNextCfg_touched_lt (q := K.M.mapQ q) (ans := ans) hTchQ
    (by rw [hDA, hDN]; exact hFitIn) (by rw [hDO]; exact hFOut)
  have hInv₂ : GuardMemInv K.w o bits (writeWords dQ.data.mem o ws) dNext₁.touched d₂ :=
    { hZero := hZeroD1
      hOne := by
        dsimp [d₂, dNext₁, hybQueryNextCfg]
        rw [Function.update_of_ne (sysReg_ne (by decide))]; exact (hRegsQ regOne).trans hOQ
      hTmp2 := by
        dsimp [d₂, dNext₁, hybQueryNextCfg]
        rw [Function.update_of_ne (sysReg_ne (by decide))]; exact hRegsQ regTmp2
      hOutLen := by dsimp [d₂, dNext₁, hybQueryNextCfg, bits]; simp
      hMemEq := by dsimp [d₂, dNext₁, hybQueryNextCfg]; rw [hDO]
      hWords := fun wi hwi => writeWords_in dQ.data.mem o ws wi hwi
      hFitBits := hFBits, hFitOut := hFOut
      hIcoSub := by dsimp [dNext₁, hybQueryNextCfg]; rw [hDO]; exact Finset.subset_union_right
      hTouched := rfl }
  obtain ⟨_, d₃, _, sG, hpc₃, ht₃, hInv₃, hCast₃⟩ :=
    guardTailCode_detSteps K.hSpec K.hPtEq K.hkPt K.T' hw64 hw192 K.hEllFit
      K.hGuard (K.M.mapQ q) ans hClsTrue hHead d₂ hInv₂ rfl
      (by dsimp [d₂, dNext₁, hybQueryNextCfg, nw, n, ws, bits] at hTimeAll ⊢; rw [hDN]; dsimp only [n]; omega)
  have hBitsEq : BitCodec.encode (⟨q, K.M.rEq q ▸ ans⟩ : Σ q', spec₀.Range q') = bits :=
    K.M.encode_ans_nonpref q ans hPref
  have ht₃' : d₃.time ≤ dQ.time + 1 + nw + ws.length + 2 + guardStepCost K.isScanned K.w (K.M.mapQ q) := by
    dsimp [d₂, dNext₁, hybQueryNextCfg] at ht₃; rw [hDN] at ht₃; exact ht₃
  have hRegs₃ : ∀ rg : Fin (linkRegs rChain K.r_A),
      d₃.data.regs (castReg16 rg) = (hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ ans)).data.regs rg := fun rg =>
    (hCast₃ rg).trans (by
      dsimp [d₂, dNext₁, hybQueryNextCfg]; rw [hBitsEq]
      simpa [Function.update_apply, hRegsQ] using update_castReg16_apply dQ.data.regs regOutLen rg bits.length)
  have hTch₃ := DetSteps.touched_lt (sJump.trans sG) hTch₁
  have hq₃ : d₃.queries = dQ.queries + 1 := DetSteps.queries_eq (sJump.trans sG)
  have hOnCap : ShortAnsAt spec₁ K.bCap₁ (K.M.mapQ q) ans →
      HybGoal K fuelQ (hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ ans)) d₃ := by
    intro hSh₁
    have hpc₃' : d₃.pc = modeAfterDPC K.mode := by simpa [hSh₁] using hpc₃
    have hSh₀ : ShortAnsAt spec₀ K.bCap₀ q (K.M.rEq q ▸ ans) := K.M.budget_cap q ans hSh₁
    obtain ⟨_, _, _, hSupp₀, hAns₀_u⟩ := hCapAnsOK (K.M.rEq q ▸ ans) hSh₀
    obtain ⟨fuel₂, hFuelEq, hRun₁Eq, hDF₂, hCap₂, hHalts₂⟩ :=
      stepC0_jump K (by dsimp [hybQueryNextCfg]; rwa [hpcJump])
        (ramDataFits_of_stepWithin hDFQ hSupp₀) (K.hB₀.inv_next hCapInvQ hSupp₀)
        (hHaltsQ.2.2.2.2.2 (.next (hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ ans))) hAns₀_u)
    have hCB₂ := hCBCont ⟨K.M.rEq q ▸ ans, hSh₀⟩
    dsimp only [HybGoal]; rw [hRun₁Eq] at hCB₂ ⊢
    let c₂ := { hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ ans) with
      pc := modeAfterDPC K.mode, time := (hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ ans)).time + 1 }
    exact hCont fuel₂ (B_used + (5 + guardStepCost K.isScanned K.w (K.M.mapQ q)))
      (B_rem - (5 + guardStepCost K.isScanned K.w (K.M.mapQ q))) c₂ d₃ (by omega) (by omega)
      { hpc_eq := hpc₃'
        hNotDispBody := by rcases K.hMode with hM | hM <;> (dsimp [c₂]; rw [hM]; dsimp [modeAfterDPC, queryDispatchLen]; omega)
        hTmp3At9 := by intro h9; rcases K.hMode with hM | hM <;> (dsimp [c₂] at h9; rw [hM] at h9; simp [modeAfterDPC, queryDispatchLen] at h9)
        hDataFits := hDF₂, hCapInv := hCap₂
        hMem := by rw [hInv₃.hMemEq, hMemQ]; dsimp [c₂, hybQueryNextCfg]; rw [hBitsEq]
        hRegs := hRegs₃, hQueries := by dsimp [c₂, hybQueryNextCfg]; rw [hq₃, hQueriesQ]
        hTime := by dsimp [c₂, hybQueryNextCfg, nw, n, ws] at ht₃' ⊢; rw [hBitsEq]; clear * - ht₃' hTimeQ; omega
        hTouched := hTch₃ } hHalts₂ hCB₂
  refine ⟨hFBits, by rw [hDO]; exact hFOut,
    by dsimp [hybQueryNextCfg, nw, n, ws, bits] at hTimeAll ⊢; rw [hDN]; dsimp only [n]; omega, ?_, ?_⟩
  · rw [DetSteps.ramExec_eq (sJump.trans sG)]
    by_cases hSh : ShortAnsAt spec₁ K.bCap₁ (K.M.mapQ q) ans
    · exact (hOnCap hSh).1
    · intro o' ho'
      have hpcAb : d₃.pc = K.abortPC := by simpa [hSh] using hpc₃
      have hZ₃ : d₃.data.regs regZero = 0 := by
        change d₃.data.regs (castReg16 regZero) = 0; rw [hRegs₃ regZero]
        dsimp [hybQueryNextCfg]; rw [Function.update_of_ne (sysReg_ne (by decide))]; exact hZQ
      have hO₃ : d₃.data.regs regOne = 1 := by
        change d₃.data.regs (castReg16 regOne) = 1; rw [hRegs₃ regOne]
        dsimp [hybQueryNextCfg]; rw [Function.update_of_ne (sysReg_ne (by decide))]; exact hOQ
      obtain ⟨d_end, hAbEx, htEnd, hqEnd, hTcEnd, hDecEnd⟩ :=
        abortHaltCode_exec (spec := spec₁) (maxTime := K.T') K.G_geom K.hP'Ab d₃ hpcAb hZ₃ hO₃ hTch₃
          (by dsimp only [nw, n, ws, bits] at ht₃' hTimeAll; clear * - ht₃' hTimeAll; omega)
      rw [hAbEx, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'; subst ho'
      exact ⟨[false], d_end, rfl,
        by dsimp only [nw, n, ws, bits] at ht₃' hTimeAll; clear * - htEnd ht₃' hTimeAll; omega,
        by rw [hqEnd, hq₃, hQueriesQ]; exact hQ1Le.1, card_le_two_pow_of_lt hTcEnd, ⟨false, [], hDecEnd⟩⟩
  · intro hSh; rw [DetSteps.ramExec_eq (sJump.trans sG)]; exact (hOnCap hSh).2

private theorem hybDispatch_chal_query (hM : K.mode = .twoSum)
    {B_used B_rem fuelQ : ℕ} (hBSum : B_used + B_rem ≤ K.B₀)
    {cQ : RAMCfg (linkRegs rChain K.r_A)} {dQ : RAMCfg (linkRegs rChain (K.r_A + 16))}
    {q : spec₀.Domain} {rem : List Bool}
    (hpcC : cQ.pc = 15) (hpcD : dQ.pc = 15)
    (hp₀Q : K.p₀[15]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hp₀J : K.p₀[16]? = some (.jump 21))
    (hp'Q : K.p'[15]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hp'J : K.p'[16]? = some (.jump 21))
    (hDFQ : RAMDataFits K.w cQ.data) (hCapInvQ : CapInv K cQ)
    (hMemQ : dQ.data.mem = cQ.data.mem)
    (hRegsQ : ∀ rg : Fin (linkRegs rChain K.r_A), dQ.data.regs (castReg16 rg) = cQ.data.regs rg)
    (hQueriesQ : dQ.queries = cQ.queries) (hTimeQ : dQ.time ≤ cQ.time + B_used + 4)
    (hTchQ : ∀ x ∈ dQ.touched, x < 2 ^ K.w)
    (hDec₀ : BitCodec.decode (α := spec₀.Domain)
      (unpackWords K.w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) = some (q, rem))
    (hPref : K.M.isPref q = false) (hClsF : K.clsPred₁ 0 (K.M.mapQ q) = false)
    (hHaltsQ : HybHalts K (fuelQ + 1) cQ)
    (hCBQ : HybCompGuardBudget K.M K.isScanned K.qLenMax
      (simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
        (ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ (fuelQ + 1) cQ)) B_rem)
    (hCont : HybCont K (fuelQ + 1)) :
    HybGoal K (fuelQ + 1) cQ dQ := by
  let a := cQ.data.regs regTmp1; let n := cQ.data.regs regALen; let o := cQ.data.regs regTmp2
  obtain ⟨hPreT₀, hFitIn, hCapAnsOK, hSimRun₀⟩ := hybQueryStep0_facts K (hpcC ▸ hp₀Q) hDec₀ hHaltsQ
  obtain ⟨_, hDec₁⟩ := K.M.nonpref_word0_pos q cQ.data.mem a n rem hPref hDFQ.2 hDec₀
  rw [hSimRun₀] at hCBQ
  simp only [HybCompGuardBudget, OracleComp.construct_query_bind, hPref, hClsF,
    Bool.false_eq_true, ↓reduceIte] at hCBQ
  obtain ⟨h4Le, hCBCont⟩ := hCBQ
  have hBudEq : K.bHead₁ (K.M.mapQ q) = K.bCap₁ (K.M.mapQ q) :=
    K.hSpec.bHeadline_eq_of_not_cls0 (K.M.mapQ q) hClsF
  have hDA : dQ.data.regs regTmp1 = a := hRegsQ regTmp1
  have hDN : dQ.data.regs regALen = n := hRegsQ regALen
  have hDO : dQ.data.regs regTmp2 = o := hRegsQ regTmp2
  have hT' := K.hT'
  have hExecD := hybExecQueryD_eq K (hpcD ▸ hp'Q) (by unfold abortOnceCost at hT'; omega)
    (by rw [hDN]; dsimp only [n] at *; unfold abortOnceCost at hT'; omega)
    (by rw [hDA, hDN]; exact hFitIn) (by rw [hMemQ, hDA, hDN]; exact hDec₁)
  refine hybDispatch_query_close K hSimRun₀ hExecD
    (fun ans hC => by unfold ShortAnsAt at hC ⊢; rwa [hBudEq]) (fun ans hHead => ?_)
  have hSh₁ : ShortAnsAt spec₁ K.bCap₁ (K.M.mapQ q) ans := by unfold ShortAnsAt at hHead ⊢; rwa [← hBudEq]
  have hSh₀ : ShortAnsAt spec₀ K.bCap₀ q (K.M.rEq q ▸ ans) := K.M.budget_cap q ans hSh₁
  have hBitsEq := K.M.encode_ans_nonpref q ans hPref
  obtain ⟨hF1, hF2, hT0_a, hSupp₀, hAns₀⟩ := hCapAnsOK (K.M.rEq q ▸ ans) hSh₀
  rw [hBitsEq] at hF1 hF2
  obtain ⟨fuel₂, hFuelEq, hRun₁Eq, hDF₂, hCap₂, hHalts₂⟩ :=
    stepC0_jump K (by dsimp [hybQueryNextCfg]; rw [hpcC]; exact hp₀J)
      (ramDataFits_of_stepWithin hDFQ hSupp₀) (K.hB₀.inv_next hCapInvQ hSupp₀)
      (hHaltsQ.2.2.2.2.2 (.next (hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ ans))) hAns₀)
  have hCB₂ := hCBCont ⟨K.M.rEq q ▸ ans, hSh₀⟩; rw [hRun₁Eq] at hCB₂
  let dNext₁ := hybQueryNextCfg K.w dQ (K.M.mapQ q) ans
  have hTD1 : dNext₁.time + 1 ≤ K.T' := by
    dsimp [dNext₁, hybQueryNextCfg] at hT0_a ⊢; rw [hDN]; dsimp only [n]; rw [hBitsEq] at hT0_a
    unfold abortOnceCost at hT'; omega
  let d₂ := { dNext₁ with pc := 21, time := dNext₁.time + 1 }
  have sJ := detStep_jump K.w K.T' (c := dNext₁) (by dsimp [dNext₁, hybQueryNextCfg]; rw [hpcD]; exact hp'J) hTD1
  let c₂ := { hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ ans) with
    pc := 21, time := (hybQueryNextCfg K.w cQ q (K.M.rEq q ▸ ans)).time + 1 }
  have hRes := hCont fuel₂ (B_used + 4) (B_rem - 4) c₂ d₂ (by omega) (by omega)
    { hpc_eq := rfl, hNotDispBody := by dsimp [c₂]; rw [hM]; dsimp [queryDispatchLen]; omega
      hTmp3At9 := by intro h9; dsimp [c₂] at h9; omega
      hDataFits := hDF₂, hCapInv := hCap₂
      hMem := by dsimp [d₂, dNext₁, c₂, hybQueryNextCfg]; rw [hMemQ, hDO, hBitsEq]
      hRegs := fun rg => by
        dsimp [d₂, dNext₁, c₂, hybQueryNextCfg]; rw [hBitsEq]
        simpa [Function.update_apply, hRegsQ] using update_castReg16_apply dQ.data.regs regOutLen rg _
      hQueries := by dsimp [d₂, dNext₁, c₂, hybQueryNextCfg]; rw [hQueriesQ]
      hTime := by dsimp [d₂, dNext₁, c₂, hybQueryNextCfg]; rw [hDN, hBitsEq]; dsimp only [n]; omega
      hTouched := hybQueryNextCfg_touched_lt (q := K.M.mapQ q) (ans := ans) hTchQ
        (by rw [hDA, hDN]; exact hFitIn) (by rw [hDO]; exact hF2) } hHalts₂ hCB₂
  refine ⟨hF1, by rw [hDO]; exact hF2, by dsimp [dNext₁] at hTD1; omega, ?_, fun _ => ?_⟩
  · rw [DetSteps.ramExec_eq sJ]; exact hRes.1
  · rw [DetSteps.ramExec_eq sJ, hRun₁Eq]; exact hRes.2

private theorem fit_out_succ_of_pref_halts
    {fuel : ℕ} {cQ : RAMCfg (linkRegs rChain K.r_A)} {q : spec₀.Domain} {rem : List Bool}
    (hp₀Q : K.p₀[cQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hDec₀ : BitCodec.decode (α := spec₀.Domain)
      (unpackWords K.w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) = some (q, rem))
    (hPref : K.M.isPref q = true) (hHaltsQ : HybHalts K (fuel + 1) cQ) :
    Fits K.w (cQ.data.regs regTmp2 + 1) := by
  obtain ⟨_, _, hCapAnsOK, _⟩ := hybQueryStep0_facts K hp₀Q hDec₀ hHaltsQ
  obtain ⟨ans₀, hSh₀⟩ := K.hNE_cap₀ q
  obtain ⟨_, hF2, _, _, _⟩ := hCapAnsOK ans₀ hSh₀
  let ans₁ : spec₁.Range (K.M.mapQ q) := (K.M.rEq q).symm ▸ ans₀
  have hAnsEq : (K.M.rEq q) ▸ ans₁ = ans₀ :=
    (show ∀ {α β : Type} (h : α = β) (x : β), h ▸ (h.symm ▸ x) = x by rintro _ _ rfl _; rfl) (K.M.rEq q) ans₀
  have hBitsEq : BitCodec.encode (⟨q, ans₀⟩ : Σ q', spec₀.Range q') =
      List.replicate K.w false ++ BitCodec.encode (⟨K.M.mapQ q, ans₁⟩ : Σ q', spec₁.Range q') := by
    rw [← hAnsEq]; exact K.M.encode_ans_pref q ans₁ hPref
  have hWsPos : 1 ≤ (packBits K.w (BitCodec.encode (⟨q, ans₀⟩ : Σ q', spec₀.Range q'))).length := by
    have := K.G_geom.hw_lo; rw [hBitsEq, packBits_replicate_false_append (by omega)]; simp
  unfold Fits at hF2 ⊢; omega

/-- Close any `capReg = 0` abort branch when both `c` and `d` jump to `abortPC`. -/
private theorem hybAbort_both
    {fuel : ℕ} {c cAb : RAMCfg (linkRegs rChain K.r_A)} {d dAb : RAMCfg (linkRegs rChain (K.r_A + 16))}
    (hStC : ramStepWithin (spec := spec₀) K.w RAMMacros.none K.T₀ K.p₀ c = pure (.next cAb))
    (hpcCAb : cAb.pc = K.abortPC) (hZC : cAb.data.regs regZero = 0) (hOC : cAb.data.regs regOne = 1)
    (hHC : HybHalts K (fuel + 1) c)
    (hExD : ramExec (spec := spec₁) K.w K.p' K.T' d = ramExec (spec := spec₁) K.w K.p' K.T' dAb)
    (hpcDAb : dAb.pc = K.abortPC) (hTDAb : dAb.time + 4 ≤ K.T') (hQDAb : dAb.queries ≤ K.Q₀)
    (hZD : dAb.data.regs regZero = 0) (hOD : dAb.data.regs regOne = 1)
    (hTchD : ∀ x ∈ dAb.touched, x < 2 ^ K.w) :
    HybGoal K (fuel + 1) c d := by
  have hHAb := hHC.2.2.2.2.2 (.next cAb) (by dsimp [supportAnsAt]; rw [hStC]; simp)
  have hRunAb : decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ (fuel + 1) c =
      pure false := by
    simp only [ramRunWithin, hStC, pure_bind]
    exact abortHaltCode_runWithin_false K.G_geom K.hP0Ab cAb hpcCAb hZC hOC hHAb
  obtain ⟨d_end, hAbEnd, htEnd, hqEnd, hTcEnd, hDecEnd⟩ :=
    abortHaltCode_exec (spec := spec₁) K.G_geom K.hP'Ab dAb hpcDAb hZD hOD hTchD hTDAb
  dsimp only [HybGoal]; rw [hExD, hAbEnd, hRunAb]
  refine ⟨fun o ho => ?_, by simp [decodeBoolOpt_s, decodeOrDefault, hDecEnd]⟩
  rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho; subst ho
  exact ⟨[false], d_end, rfl, by omega, by omega, card_le_two_pow_of_lt hTcEnd, ⟨false, [], hDecEnd⟩⟩

/-- Unified Class-0 cap-check/decrement/query dispatcher shared by `.one` (`cls0PC = 10`) and
`.twoSum` Branch A (`cls0PC = 17`). -/
private theorem hybDispatch_cls0_at
    {B_used B_rem fuelC cls0PC : ℕ} (hBSum : B_used + B_rem ≤ K.B₀)
    (hCls0Jump : cls0PC + 3 = class0JumpPC K.mode)
    (hp0_0 : K.p₀[cls0PC]? = some (.branch (.eq (capReg 0) regZero) K.abortPC))
    (hp0_1 : K.p₀[cls0PC + 1]? = some (.bin .sub (capReg 0) (capReg 0) regOne))
    (hp0_2 : K.p₀[cls0PC + 2]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hp0_3 : K.p₀[class0JumpPC K.mode]? = some (.jump (modeAfterDPC K.mode)))
    (hp'_0 : K.p'[cls0PC]? = some (.branch (.eq (capReg 0) regZero) K.abortPC))
    (hp'_1 : K.p'[cls0PC + 1]? = some (.bin .sub (capReg 0) (capReg 0) regOne))
    (hp'_2 : K.p'[cls0PC + 2]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    {cC : RAMCfg (linkRegs rChain K.r_A)} {d : RAMCfg (linkRegs rChain (K.r_A + 16))}
    (hpcC : cC.pc = cls0PC) (hDFC : RAMDataFits K.w cC.data) (hCapC : CapInv K cC)
    (hZC : cC.data.regs regZero = 0) (hOC : cC.data.regs regOne = 1)
    (hHC : HybHalts K (fuelC + 1) cC)
    (hCBC : HybCompGuardBudget K.M K.isScanned K.qLenMax
      (simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
        (ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ (fuelC + 1) cC)) B_rem)
    (hAbortD : cC.data.regs (capReg 0) = 0 → cC.time + 1 ≤ K.T₀ →
      ∃ dAb : RAMCfg (linkRegs rChain (K.r_A + 16)),
        ramExec (spec := spec₁) K.w K.p' K.T' d = ramExec (spec := spec₁) K.w K.p' K.T' dAb ∧
        dAb.pc = K.abortPC ∧ dAb.time + 4 ≤ K.T' ∧ dAb.queries ≤ K.Q₀ ∧
        dAb.data.regs regZero = 0 ∧ dAb.data.regs regOne = 1 ∧ (∀ x ∈ dAb.touched, x < 2 ^ K.w))
    (hPrefD : ∀ (q : spec₀.Domain) (rem : List Bool),
      0 < cC.data.regs (capReg 0) → cC.time + 2 ≤ K.T₀ →
      BitCodec.decode (α := spec₀.Domain)
        (unpackWords K.w cC.data.mem (cC.data.regs regTmp1) (cC.data.regs regALen)) = some (q, rem) →
      K.M.isPref q = true →
      Fits K.w (cC.data.regs regTmp1 + wordsFor K.w (cC.data.regs regALen)) →
      Fits K.w (cC.data.regs regTmp2 + 1) →
      ∃ dC : RAMCfg (linkRegs rChain (K.r_A + 16)),
        ramExec (spec := spec₁) K.w K.p' K.T' d = ramExec (spec := spec₁) K.w K.p' K.T' dC ∧
        dC.pc = cls0PC ∧ dC.time ≤ cC.time + B_used + 12 ∧ dC.time + 2 ≤ K.T' ∧
        dC.queries = cC.queries ∧ dC.data.mem = cC.data.mem ∧ (∀ x ∈ dC.touched, x < 2 ^ K.w) ∧
        dC.data.regs rHybFlag = 1 ∧ dC.data.regs rHybSavePtr = cC.data.regs regTmp1 ∧
        dC.data.regs rHybSaveLen = cC.data.regs regALen ∧ dC.data.regs rHybSaveOut = cC.data.regs regTmp2 ∧
        dC.data.regs rGW = K.w ∧ dC.data.regs regTmp1 = cC.data.regs regTmp1 + 1 ∧
        dC.data.regs regALen = cC.data.regs regALen - K.w ∧ dC.data.regs regTmp2 = cC.data.regs regTmp2 + 1 ∧
        (K.mode = .twoSum → cC.data.regs regCur = 0) ∧
        (∀ rg : Fin (linkRegs rChain K.r_A), rg ≠ regTmp1 → rg ≠ regALen → rg ≠ regTmp2 →
          (K.mode = .twoSum → rg ≠ regCur) → dC.data.regs (castReg16 rg) = cC.data.regs rg))
    (hNonPrefD : ∀ (q : spec₀.Domain) (rem : List Bool),
      0 < cC.data.regs (capReg 0) → cC.time + 2 ≤ K.T₀ →
      BitCodec.decode (α := spec₀.Domain)
        (unpackWords K.w cC.data.mem (cC.data.regs regTmp1) (cC.data.regs regALen)) = some (q, rem) →
      K.M.isPref q = false →
      K.clsPred₁ 0 (K.M.mapQ q) = true ∧
      ∃ dC : RAMCfg (linkRegs rChain (K.r_A + 16)),
        ramExec (spec := spec₁) K.w K.p' K.T' d = ramExec (spec := spec₁) K.w K.p' K.T' dC ∧
        dC.pc = cls0PC ∧ dC.time ≤ cC.time + B_used + 4 ∧ dC.time + 2 ≤ K.T' ∧
        dC.queries = cC.queries ∧ dC.data.mem = cC.data.mem ∧ (∀ x ∈ dC.touched, x < 2 ^ K.w) ∧
        dC.data.regs rHybFlag = 0 ∧
        (∀ rg : Fin (linkRegs rChain K.r_A), dC.data.regs (castReg16 rg) = cC.data.regs rg))
    (hCont : HybCont K (fuelC + 1)) :
    HybGoal K (fuelC + 1) cC d := by
  have hTC : cC.time + 1 ≤ K.T₀ :=
    preTime_of_halts (show K.p₀[cC.pc]? = some (.branch (.eq (capReg 0) regZero) K.abortPC) from by rw [hpcC]; exact hp0_0) hHC
  by_cases hC0 : cC.data.regs (capReg 0) = 0
  · have hStC : ramStepWithin (spec := spec₀) K.w RAMMacros.none K.T₀ K.p₀ cC =
        pure (.next { cC with pc := K.abortPC, time := cC.time + 1 }) := by
      unfold ramStepWithin ramStep; simp [hpcC, hp0_0, ramInstrPreCost, hTC, hC0, hZC]
    obtain ⟨dAb, hExD, hpcAb, hTAb, hQAb, hZD, hOD, hTcD⟩ := hAbortD hC0 hTC
    exact hybAbort_both K hStC rfl hZC hOC hHC hExD hpcAb hTAb hQAb hZD hOD hTcD
  · have hFitSub : Fits K.w (cC.data.regs (capReg 0) - 1) :=
      lt_of_le_of_lt (Nat.sub_le _ 1) (hDFC.1 (capReg 0))
    let cap2 : RAMProgram (linkRegs rChain K.r_A) :=
      [.branch (.eq (capReg 0) regZero) K.abortPC, .bin .sub (capReg 0) (capReg 0) regOne]
    have hPCap2 : ProgAt K.p₀ cls0PC cap2 := fun i hi => by
      rcases i with _ | _ | _
      · simpa [cap2] using hp0_0
      · simpa [cap2] using hp0_1
      · simp [cap2] at hi
    have hOK2 : detRunOK K.w cap2 cC :=
      ⟨by simp [detStepOK, evalCond, hC0, hZC],
       by simpa [detStepOK, straightCfgStep, MainSecurity.RAMBinOp.eval, hOC] using hFitSub, trivial⟩
    obtain ⟨fQ0, hfQ0, hpcQ, htQ, hTQ2, hRunQ, hDFQ, hCapQ, hHQ0⟩ :=
      stepC0_straight_list K cap2 cC hPCap2 hpcC hOK2 hDFC hCapC hHC
    let cQ := straightCfgRun cap2 cC
    dsimp only [HybGoal]; rw [hRunQ] at hCBC ⊢
    cases fQ0 with
    | zero => exact False.elim hHQ0
    | succ fuelQ =>
        have hcQEq : straightCfgRun cap2 cC =
            { cC with pc := cls0PC + 2,
                      data := cC.data.set (capReg 0) (cC.data.regs (capReg 0) - 1),
                      time := cC.time + 2 } := by
          simp [cap2, straightCfgRun, straightCfgStep, MainSecurity.RAMBinOp.eval, hOC, hpcC, Nat.add_assoc]
        obtain ⟨_, hFitInQ, q, rem, hDec₀⟩ := query_pre_of_halts K (by rw [hpcQ]; exact hp0_2) hHQ0
        have hRegQ : ∀ k (hk : k < 22), k ≠ 6 →
            (straightCfgRun cap2 cC).data.regs (sysReg k hk) = cC.data.regs (sysReg k hk) := fun k hk h6 => by
          rw [hcQEq]; exact Function.update_of_ne (sysReg_ne (hb := by decide) h6 : sysReg k hk ≠ capReg 0) _ _
        have hA_eq : (straightCfgRun cap2 cC).data.regs regTmp1 = cC.data.regs regTmp1 := hRegQ _ _ (by decide)
        have hN_eq : (straightCfgRun cap2 cC).data.regs regALen = cC.data.regs regALen := hRegQ _ _ (by decide)
        have hO_eq : (straightCfgRun cap2 cC).data.regs regTmp2 = cC.data.regs regTmp2 := hRegQ _ _ (by decide)
        have hZ_eq : (straightCfgRun cap2 cC).data.regs regZero = 0 := (hRegQ _ _ (by decide)).trans hZC
        have h1_eq : (straightCfgRun cap2 cC).data.regs regOne = 1 := (hRegQ _ _ (by decide)).trans hOC
        have hMemQ0 : (straightCfgRun cap2 cC).data.mem = cC.data.mem := by rw [hcQEq]; rfl
        have hDecC : BitCodec.decode (α := spec₀.Domain)
            (unpackWords K.w cC.data.mem (cC.data.regs regTmp1) (cC.data.regs regALen)) = some (q, rem) := by
          rw [hMemQ0, hA_eq, hN_eq] at hDec₀; exact hDec₀
        cases hPref : K.M.isPref q with
        | true =>
            have hFitO1 := fit_out_succ_of_pref_halts K (by rw [hpcQ]; exact hp0_2) hDec₀ hPref hHQ0
            obtain ⟨dC, hExDC, hpcDC, hTDC, hTDC2, hQDC, hMemDC, hTchDC, hFlC, hSPC, hSLC, hSOC,
              hGWC, hT1C, hALC, hT2C, hCurC, hOthC⟩ :=
              hPrefD q rem (by omega) (by simpa [cap2] using hTQ2) hDecC hPref
                (by simpa [hA_eq, hN_eq] using hFitInQ) (by simpa [hO_eq] using hFitO1)
            have hC0D : dC.data.regs (capReg 0) = cC.data.regs (capReg 0) :=
              hOthC (capReg 0) (capNeS 0 _) (capNeS 0 _) (capNeS 0 _) (fun _ => capNeS 0 _)
            have hZD : dC.data.regs regZero = 0 :=
              (hOthC regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))
                (fun _ => sysReg_ne (by decide))).trans hZC
            have h1D : dC.data.regs regOne = 1 :=
              (hOthC regOne (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))
                (fun _ => sysReg_ne (by decide))).trans hOC
            have sCap := detSteps_capDec 0 hp'_0 hp'_1 hpcDC hTDC2 (hC0D.symm ▸ hC0) hZD h1D (hC0D.symm ▸ hFitSub)
            rw [hExDC, DetSteps.ramExec_eq sCap]
            refine hybDispatch_prefix_query K hBSum (by rw [hpcQ]; rfl) (by rw [hpcQ]; dsimp [cap2]; omega)
              (by rw [hpcQ]; exact hp0_2) hp0_3 (by simpa using hp'_2)
              hDFQ hCapQ hZ_eq (hMemDC.trans hMemQ0.symm) (by rw [hcQEq]; exact hQDC)
              (by rw [hcQEq]; dsimp; omega) (DetSteps.touched_lt sCap hTchDC)
              (by dsimp [RAMData.set, rHybFlag]; rw [Function.update_of_ne (capReg_ne_gReg 0 _).symm]; exact hFlC)
              (by dsimp [RAMData.set, rHybSavePtr]; rw [Function.update_of_ne (capReg_ne_gReg 0 _).symm]; exact hSPC.trans hA_eq.symm)
              (by dsimp [RAMData.set, rHybSaveLen]; rw [Function.update_of_ne (capReg_ne_gReg 0 _).symm]; exact hSLC.trans hN_eq.symm)
              (by dsimp [RAMData.set, rHybSaveOut]; rw [Function.update_of_ne (capReg_ne_gReg 0 _).symm]; exact hSOC.trans hO_eq.symm)
              (by dsimp [RAMData.set, rGW]; rw [Function.update_of_ne (capReg_ne_gReg 0 _).symm]; exact hGWC)
              (by simp [RAMData.set, Function.update_of_ne (capNeS 0 _ : capReg 0 ≠ regTmp1).symm, hT1C, hA_eq])
              (by simp [RAMData.set, Function.update_of_ne (capNeS 0 _ : capReg 0 ≠ regALen).symm, hALC, hN_eq])
              (by simp [RAMData.set, Function.update_of_ne (capNeS 0 _ : capReg 0 ≠ regTmp2).symm, hT2C, hO_eq])
              (fun hMT => (hRegQ _ _ (by decide)).trans (hCurC hMT))
              (fun rg h1 h2 h3 h4 => by
                rw [hcQEq]; dsimp [RAMData.set]
                change Function.update dC.data.regs (castReg16 (capReg 0)) _ (castReg16 rg) = _
                rw [update_castReg16_apply, Function.update_apply]; split_ifs
                · rw [hC0D]
                · exact hOthC rg h1 h2 h3 h4)
              hDec₀ hPref hHQ0 hCBC (fun f' bu' br' c₂ d₂ hLt => hCont f' bu' br' c₂ d₂ (by simp [cap2] at hfQ0; omega))
        | false =>
            obtain ⟨hClsT, dC, hExDC, hpcDC, hTDC, hTDC2, hQDC, hMemDC, hTchDC, hFlC, hRgC⟩ :=
              hNonPrefD q rem (by omega) (by simpa [cap2] using hTQ2) hDecC hPref
            have hC0D : dC.data.regs (capReg 0) = cC.data.regs (capReg 0) := hRgC (capReg 0)
            have sCap := detSteps_capDec 0 hp'_0 hp'_1 hpcDC hTDC2 (hC0D.symm ▸ hC0)
              ((hRgC regZero).trans hZC) ((hRgC regOne).trans hOC) (hC0D.symm ▸ hFitSub)
            rw [hExDC, DetSteps.ramExec_eq sCap]
            refine hybDispatch_chain_query K hBSum (by rw [hpcQ]; rfl) (by rw [hpcQ]; dsimp [cap2]; omega)
              (by rw [hpcQ]; exact hp0_2) hp0_3 (by simpa using hp'_2)
              hDFQ hCapQ hZ_eq h1_eq (hMemDC.trans hMemQ0.symm)
              (fun rg => by
                rw [hcQEq]; dsimp [RAMData.set]
                change Function.update dC.data.regs (castReg16 (capReg 0)) _ (castReg16 rg) = _
                rw [update_castReg16_apply, Function.update_apply]; split_ifs
                · rw [hC0D]
                · exact hRgC rg)
              (by rw [hcQEq]; exact hQDC) (by rw [hcQEq]; dsimp; omega) (DetSteps.touched_lt sCap hTchDC)
              (by dsimp [RAMData.set, rHybFlag]; rw [Function.update_of_ne (capReg_ne_gReg 0 _).symm]; exact hFlC)
              hDec₀ hPref hClsT hHQ0 hCBC (fun f' bu' br' c₂ d₂ hLt => hCont f' bu' br' c₂ d₂ (by simp [cap2] at hfQ0; omega))

/-- Atomic `c.pc = 9` dispatch step unified across `mode = .one` and `mode = .twoSum`. -/
private theorem hybDispatch_at9
    {B_used B_rem fuel₁ : ℕ} (hBSum : B_used + B_rem ≤ K.B₀)
    {c : RAMCfg (linkRegs rChain K.r_A)} {d : RAMCfg (linkRegs rChain (K.r_A + 16))}
    (hpc9 : c.pc = 9) (hLS : HybLockstepCfg K B_used c d)
    (hHalts : HybHalts K (fuel₁ + 1) c)
    (hCB : HybCompGuardBudget K.M K.isScanned K.qLenMax
      (simulateQ (restrictAnsAt (spec := spec₀) K.bCap₀)
        (ramRunWithin (spec := spec₀) K.w RAMMacros.none K.p₀ K.T₀ (fuel₁ + 1) c)) B_rem)
    (hCont : HybCont K (fuel₁ + 1)) :
    HybGoal K (fuel₁ + 1) c d := by
  have hw64 : 64 ≤ K.w := K.G_geom.hw_lo; have hw0 : 0 < K.w := by omega
  have hT' := K.hT'
  have hZeroOne : c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 := by
    have h := hLS.hCapInv
    simp only [CapInv, CapCfgInv, show ¬ (c.pc < 6) by omega, ↓reduceIte] at h
    exact ⟨h.1, h.2.1⟩
  have hDRegT1 : d.data.regs regTmp1 = c.data.regs regTmp1 := hLS.hRegs regTmp1
  have hDRegAL : d.data.regs regALen = c.data.regs regALen := hLS.hRegs regALen
  have hDRegT2 : d.data.regs regTmp2 = c.data.regs regTmp2 := hLS.hRegs regTmp2
  have hDRegC0 : d.data.regs (capReg 0) = c.data.regs (capReg 0) := hLS.hRegs (capReg 0)
  have hDRegC1 : d.data.regs (capReg 1) = c.data.regs (capReg 1) := hLS.hRegs (capReg 1)
  have hDRegZ : d.data.regs regZero = 0 := (hLS.hRegs regZero).trans hZeroOne.1
  have hDReg1 : d.data.regs regOne = 1 := (hLS.hRegs regOne).trans hZeroOne.2
  have hFitA : Fits K.w (c.data.regs regTmp1) := hLS.hDataFits.1 regTmp1
  have hNotLt : ¬ (c.data.regs regTmp3 < c.data.regs regALen) := by
    rw [hLS.hTmp3At9 hpc9]; have := hLS.hDataFits.1 regALen; omega
  have hp0_9 : K.p₀[9]? = some (.branch (.lt regTmp3 regALen) K.abortPC) := by
    have hD := K.hP0Disp
    rcases K.hMode with hM | hM <;>
      (rw [hM] at hD; simpa [queryDispatchCode, capLeafCode] using hD 1 (by simp [queryDispatchCode_length, queryDispatchLen]))
  obtain ⟨f10, hf10, _, hRun9, hDF10, hCap10, hH10⟩ :=
    stepC0_branch K (hpc9 ▸ hp0_9) hLS.hDataFits hLS.hCapInv hHalts
  have hc10Eq :
      { c with pc := if evalCond c.data.regs (.lt regTmp3 regALen) then K.abortPC else c.pc + 1,
               time := c.time + 1 } = { c with pc := 10, time := c.time + 1 } := by
    simp [evalCond, hNotLt, hpc9]
  rw [hc10Eq] at hRun9 hDF10 hCap10 hH10
  let c10 := { c with pc := 10, time := c.time + 1 }
  dsimp only [HybGoal]; rw [hRun9] at hCB ⊢
  cases f10 with
  | zero => exact False.elim hH10
  | succ f2 =>
      have hFitA1_of : ∀ (a' n' : ℕ), Fits K.w (a' + wordsFor K.w n') → K.w < n' → Fits K.w (a' + 1) := by
        intro a' n' hF hwn
        have hNwPos : 1 ≤ wordsFor K.w n' := by
          unfold wordsFor; simp [show ¬ K.w = 0 by omega]; exact Nat.div_pos (by omega) hw0
        unfold Fits at hF ⊢; omega
      rcases K.hMode with hM | hM
      · -- Mode `.one`
        have hDisp := K.hP0Disp; have hPL := K.hPLenGe; rw [hM] at hDisp hPL
        have hPLen14 : 14 ≤ K.p₀.length := by simpa [queryDispatchLen] using hPL
        have hDispAt : ∀ i (hi : i < 6), K.p₀[8 + i]? =
            some ((queryDispatchCode (r_A := K.r_A) K.w (2 ^ K.w - 1) .one regALen regOutLen K.abortPC 8)[i]'(by
              simpa [queryDispatchCode_length, queryDispatchLen] using hi)) := fun i hi => hDisp i (by
          simpa [queryDispatchCode_length, queryDispatchLen] using hi)
        have hp0_10 : K.p₀[10]? = some (.branch (.eq (capReg 0) regZero) K.abortPC) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 2 (by decide)
        have hp0_11 : K.p₀[11]? = some (.bin .sub (capReg 0) (capReg 0) regOne) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 3 (by decide)
        have hp0_12 : K.p₀[12]? = some (.query regTmp1 regALen regTmp2 regOutLen) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 4 (by decide)
        have hp0_13 : K.p₀[class0JumpPC K.mode]? = some (.jump (modeAfterDPC K.mode)) := by
          rw [hM]; simpa [queryDispatchCode, capLeafCode, class0JumpPC, modeAfterDPC, queryDispatchLen] using hDispAt 5 (by decide)
        have hp'_m : ∀ pc, 10 ≤ pc → pc ≤ 12 → K.p'[pc]? = Option.map (mapInstr castReg16) K.p₀[pc]? :=
          fun pc h1 h2 => K.hPPrimeMap pc (by omega) (by omega) (by rw [hM]; dsimp [class0JumpPC]; omega)
        have hp'_10 : K.p'[10]? = some (.branch (.eq (capReg 0) regZero) K.abortPC) := by
          rw [hp'_m 10 (by decide) (by decide), hp0_10]; rfl
        exact hybDispatch_cls0_at K hBSum (by rw [hM]; rfl) hp0_10 hp0_11 hp0_12 hp0_13
          (by rw [hp'_m 10 (by decide) (by decide), hp0_10]; rfl)
          (by rw [hp'_m 11 (by decide) (by decide), hp0_11]; rfl)
          (by rw [hp'_m 12 (by decide) (by decide), hp0_12]; rfl)
          rfl hDF10 hCap10 hZeroOne.1 hZeroOne.2 hH10 hCB
          (fun hC0 hT10 => by
            have hTD10 : d.time + 10 ≤ K.T' := by have := hLS.hTime; unfold abortOnceCost at hT'; dsimp [c10] at hT10; omega
            by_cases hM0 : d.data.mem (d.data.regs regTmp1) = 0
            · obtain ⟨dAb, sAb, hpcAb, htAb, hqAb, hRgAb⟩ :=
                hybPreCheck_abort0_detSteps (maxTime := K.T') K.hP9 K.hPre d (hLS.hpc_eq.trans hpc9)
                  hDRegZ hM0 (hDRegC0.trans hC0) (by rw [hDRegT1]; exact hFitA) (by omega)
              exact ⟨dAb, DetSteps.ramExec_eq sAb, hpcAb, by omega,
                by rw [hqAb, hLS.hQueries]; exact hHalts.2.1,
                (hRgAb regZero).trans hDRegZ, (hRgAb regOne).trans hDReg1, DetSteps.touched_lt sAb hLS.hTouched⟩
            · obtain ⟨d10, sPre, hpc10, ht10, hq10, _, _, hRg10⟩ :=
                hybPreCheck_nonpref_detSteps (maxTime := K.T') K.hP9 K.hPre d (hLS.hpc_eq.trans hpc9)
                  hDRegZ (by omega) (by rw [hDRegT1]; exact hFitA) (by omega)
              have hC0_10 : d10.data.regs (capReg 0) = 0 := (hRg10 (capReg 0)).trans (hDRegC0.trans hC0)
              have hZ_10 : d10.data.regs regZero = 0 := (hRg10 regZero).trans hDRegZ
              have s10 := detStep_branch K.w K.T' (c := d10) (by rw [hpc10]; exact hp'_10) (by omega)
              simp only [evalCond, hC0_10, hZ_10, decide_true, ↓reduceIte] at s10
              exact ⟨_, DetSteps.ramExec_eq (sPre.trans s10), rfl, by dsimp; omega,
                by dsimp; rw [hq10, hLS.hQueries]; exact hHalts.2.1, hZ_10, (hRg10 regOne).trans hDReg1,
                DetSteps.touched_lt (sPre.trans s10) hLS.hTouched⟩)
          (fun q rem hC0P hT12 hDec hPref hFitIn hFitO1 => by
            obtain ⟨hM0, hwn, _, _⟩ :=
              K.M.pref_word0_zero q c10.data.mem (c10.data.regs regTmp1) (c10.data.regs regALen) rem hPref hDF10.2 hDec
            have hTD15 : d.time + 15 ≤ K.T' := by have := hLS.hTime; unfold abortOnceCost at hT'; dsimp [c10] at hT12; omega
            obtain ⟨d10, sPre, hpc10, ht10, hq10, hmem10, hFl10, hSP10, hSL10, hSO10, hGW10,
              hT1_10, hAL_10, hT2_10, hOth10⟩ :=
              hybPreCheck_pref_detSteps (maxTime := K.T') hw64 K.hP9 K.hPre d (hLS.hpc_eq.trans hpc9)
                hDRegZ hDReg1 (by rw [hLS.hMem, hDRegT1]; exact hM0) (by rw [hDRegC0]; exact hC0P)
                (by rw [hDRegT1]; exact hFitA) (by rw [hDRegT1]; exact hFitA1_of _ _ hFitIn hwn)
                (by rw [hDRegAL]; exact hLS.hDataFits.1 regALen) (by rw [hDRegT2]; exact hFitO1) (by omega)
            exact ⟨d10, DetSteps.ramExec_eq sPre, hpc10, by have := hLS.hTime; dsimp [c10]; omega,
              by omega, hq10.trans hLS.hQueries, hmem10.trans hLS.hMem, DetSteps.touched_lt sPre hLS.hTouched,
              hFl10, hSP10.trans hDRegT1, hSL10.trans hDRegAL, hSO10.trans hDRegT2, hGW10,
              by rw [hT1_10, hDRegT1], by rw [hAL_10, hDRegAL], by rw [hT2_10, hDRegT2],
              (fun h => by rw [hM] at h; cases h), fun rg h1 h2 h3 _ => (hOth10 rg h1 h2 h3).trans (hLS.hRegs rg)⟩)
          (fun q rem _ hT12 hDec hPref => by
            obtain ⟨hMPos, _⟩ :=
              K.M.nonpref_word0_pos q c10.data.mem (c10.data.regs regTmp1) (c10.data.regs regALen) rem hPref hDF10.2 hDec
            have hTD10 : d.time + 10 ≤ K.T' := by have := hLS.hTime; unfold abortOnceCost at hT'; dsimp [c10] at hT12; omega
            obtain ⟨d10, sPre, hpc10, ht10, hq10, hmem10, hFl10, hRg10⟩ :=
              hybPreCheck_nonpref_detSteps (maxTime := K.T') K.hP9 K.hPre d (hLS.hpc_eq.trans hpc9)
                hDRegZ (by rw [hLS.hMem, hDRegT1]; exact hMPos) (by rw [hDRegT1]; exact hFitA) (by omega)
            exact ⟨K.hCls₁One hM (K.M.mapQ q), d10, DetSteps.ramExec_eq sPre, hpc10,
              by have := hLS.hTime; dsimp [c10]; omega, by omega, hq10.trans hLS.hQueries,
              hmem10.trans hLS.hMem, DetSteps.touched_lt sPre hLS.hTouched, hFl10,
              fun rg => (hRg10 rg).trans (hLS.hRegs rg)⟩)
          (fun f' bu' br' c₂ d₂ hLt => hCont f' bu' br' c₂ d₂ (by omega))
      · -- Mode `.twoSum`
        have hDisp := K.hP0Disp; have hPL := K.hPLenGe; rw [hM] at hDisp hPL
        have hPLen21 : 21 ≤ K.p₀.length := by simpa [queryDispatchLen] using hPL
        have hDispAt : ∀ i (hi : i < 13), K.p₀[8 + i]? =
            some ((queryDispatchCode (r_A := K.r_A) K.w (2 ^ K.w - 1) .twoSum regALen regOutLen K.abortPC 8)[i]'(by
              simpa [queryDispatchCode_length, queryDispatchLen] using hi)) := fun i hi => hDisp i (by
          simpa [queryDispatchCode_length, queryDispatchLen] using hi)
        have hp0_10 : K.p₀[10]? = some (.load regCur regTmp1) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 2 (by decide)
        have hp0_11 : K.p₀[11]? = some (.bin .and regTmp3 regCur regOne) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 3 (by decide)
        have hp0_12 : K.p₀[12]? = some (.branch (.eq regTmp3 regZero) 17) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 4 (by decide)
        have hp0_13 : K.p₀[13]? = some (.branch (.eq (capReg 1) regZero) K.abortPC) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 5 (by decide)
        have hp0_14 : K.p₀[14]? = some (.bin .sub (capReg 1) (capReg 1) regOne) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 6 (by decide)
        have hp0_15 : K.p₀[15]? = some (.query regTmp1 regALen regTmp2 regOutLen) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 7 (by decide)
        have hp0_16 : K.p₀[16]? = some (.jump 21) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 8 (by decide)
        have hp0_17 : K.p₀[17]? = some (.branch (.eq (capReg 0) regZero) K.abortPC) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 9 (by decide)
        have hp0_18 : K.p₀[18]? = some (.bin .sub (capReg 0) (capReg 0) regOne) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 10 (by decide)
        have hp0_19 : K.p₀[19]? = some (.query regTmp1 regALen regTmp2 regOutLen) := by simpa [queryDispatchCode, capLeafCode] using hDispAt 11 (by decide)
        have hp0_20 : K.p₀[class0JumpPC K.mode]? = some (.jump (modeAfterDPC K.mode)) := by
          rw [hM]; simpa [queryDispatchCode, capLeafCode, class0JumpPC, modeAfterDPC, queryDispatchLen] using hDispAt 12 (by decide)
        have hp'_m : ∀ pc, 10 ≤ pc → pc ≤ 19 → K.p'[pc]? = Option.map (mapInstr castReg16) K.p₀[pc]? :=
          fun pc h1 h2 => K.hPPrimeMap pc (by omega) (by omega) (by rw [hM]; dsimp [class0JumpPC]; omega)
        have hp'_12 : K.p'[12]? = some (.branch (.eq regTmp3 regZero) 17) := by rw [hp'_m 12 (by decide) (by decide), hp0_12]; rfl
        have hp'_13 : K.p'[13]? = some (.branch (.eq (capReg 1) regZero) K.abortPC) := by rw [hp'_m 13 (by decide) (by decide), hp0_13]; rfl
        have hp'_17 : K.p'[17]? = some (.branch (.eq (capReg 0) regZero) K.abortPC) := by rw [hp'_m 17 (by decide) (by decide), hp0_17]; rfl
        have hFitBit : ∀ v, Fits K.w (v &&& 1) := fun v => by
          rw [Nat.and_one_is_mod]; have := Nat.mod_lt v (by decide : 0 < 2)
          exact lt_of_lt_of_le (by omega : v % 2 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
        -- Step `c10` through `10 → 11 → 12` in one `stepC0_straight_list` call!
        let a := c.data.regs regTmp1; let w0 := c.data.mem a
        let tag2 : RAMProgram (linkRegs rChain K.r_A) := [.load regCur regTmp1, .bin .and regTmp3 regCur regOne]
        have hPTag2 : ProgAt K.p₀ 10 tag2 := fun i hi => by
          rcases i with _ | _ | _; exact hp0_10; exact hp0_11; simp [tag2] at hi
        have hOKTag2 : detRunOK K.w tag2 c10 :=
          ⟨hFitA, by
            simp [detStepOK, c10, straightCfgStep, RAMData.set, MainSecurity.RAMBinOp.eval,
              Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regCur), hZeroOne.2]
            rw [← Nat.and_one_is_mod]; exact hFitBit w0, trivial⟩
        obtain ⟨f4, hf4, hpc12, ht12, _, hRun1011, hDF12, hCap12, hH12⟩ :=
          stepC0_straight_list K tag2 c10 hPTag2 rfl hOKTag2 hDF10 hCap10 hH10
        let c12 := straightCfgRun tag2 c10
        rw [hRun1011] at hCB ⊢
        have hc12Mem : c12.data.mem = c.data.mem := rfl
        have hTmp3_12 : c12.data.regs regTmp3 = w0 % 2 := by
          simp [c12, c10, tag2, straightCfgRun, straightCfgStep, RAMData.set, MainSecurity.RAMBinOp.eval,
            Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regCur), hZeroOne.2, Nat.and_one_is_mod, a, w0]
        have hCur12 : c12.data.regs regCur = w0 := by
          simp [c12, c10, tag2, straightCfgRun, straightCfgStep, RAMData.set,
            Function.update_of_ne (sysReg_ne (by decide) : regCur ≠ regTmp3), a, w0]
        have hReg12Oth : ∀ rg : Fin (linkRegs rChain K.r_A), rg ≠ regCur → rg ≠ regTmp3 →
            c12.data.regs rg = c.data.regs rg := fun rg h1 h2 => by
          simp [c12, c10, tag2, straightCfgRun, straightCfgStep, RAMData.set,
            Function.update_of_ne h2, Function.update_of_ne h1]
        have hZ12 : c12.data.regs regZero = 0 :=
          (hReg12Oth regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZeroOne.1
        have hO12 : c12.data.regs regOne = 1 :=
          (hReg12Oth regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZeroOne.2
        have stepD10to12 : ∀ (d10 : RAMCfg (linkRegs rChain (K.r_A + 16))),
            d10.pc = 10 → d10.data.regs regZero = 0 → d10.data.regs regOne = 1 →
            Fits K.w (d10.data.regs regTmp1) → d10.time + 3 ≤ K.T' →
            let v := d10.data.mem (d10.data.regs regTmp1)
            ∃ d12 : RAMCfg (linkRegs rChain (K.r_A + 16)),
              DetSteps K.w K.T' K.p' 3 d10 d12 ∧ d12.pc = (if v % 2 = 0 then 17 else 13) ∧
              d12.time = d10.time + 3 ∧ d12.queries = d10.queries ∧ d12.data.mem = d10.data.mem ∧
              d12.data.regs regCur = v ∧ d12.data.regs regTmp3 = v % 2 ∧
              (∀ rg : Fin (linkRegs rChain (K.r_A + 16)), rg ≠ regCur → rg ≠ regTmp3 →
                d12.data.regs rg = d10.data.regs rg) := by
          intro d10 hpc10 hZ10 h110 hFA10 ht10 v
          have hP2 : ProgAt K.p' 10 [.load regCur regTmp1, .bin .and regTmp3 regCur regOne] := fun i hi => by
            rcases i with _ | _ | _
            · rw [hp'_m 10 (by decide) (by decide), hp0_10]; rfl
            · rw [hp'_m 11 (by decide) (by decide), hp0_11]; rfl
            · simp at hi
          have hOK2 : detRunOK K.w [.load regCur regTmp1, .bin .and regTmp3 regCur regOne] d10 :=
            ⟨hFA10, by
              simp [detStepOK, straightCfgStep, RAMData.set, MainSecurity.RAMBinOp.eval,
                Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regCur), h110]
              rw [← Nat.and_one_is_mod]; exact hFitBit v, trivial⟩
          obtain ⟨s2, hpc2, ht2⟩ := detSteps_straight (maxTime := K.T') _ d10 hP2 hpc10 (by simp; omega) hOK2
          let e2 := straightCfgRun [.load regCur regTmp1, .bin .and regTmp3 regCur regOne] d10
          have sBr := detStep_branch K.w K.T' (p := K.p') (c := e2) (by rw [hpc2]; exact hp'_12) (by rw [ht2]; simp; omega)
          have hT3e : e2.data.regs regTmp3 = v % 2 := by
            simp [e2, straightCfgRun, straightCfgStep, RAMData.set, MainSecurity.RAMBinOp.eval,
              Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regCur), h110, Nat.and_one_is_mod, v]
          have hZe : e2.data.regs regZero = 0 := by
            simp [e2, straightCfgRun, straightCfgStep, RAMData.set,
              Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp3),
              Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regCur), hZ10]
          simp only [evalCond, hT3e, hZe] at sBr
          refine ⟨_, s2.trans sBr, by by_cases hv : v % 2 = 0 <;> simp [hv]; exact hpc2,
            by dsimp; rw [ht2]; simp, by dsimp [e2]; exact straightCfgRun_queries _ d10,
            by dsimp [e2]; exact straightCfgRun_mem _ d10 (by simp [AutoFlatlinkStep.instrNoStore]),
            by simp [e2, straightCfgRun, straightCfgStep, RAMData.set,
                Function.update_of_ne (sysReg_ne (by decide) : regCur ≠ regTmp3), v],
            hT3e, fun rg h1 h2 => straightCfgRun_reg_frame _ d10 rg (by
              simp [AutoFlatlinkStep.writtenRegs, AutoFlatlinkStep.instrWrittenRegs, h1, h2])⟩
        obtain ⟨f5, hf5, _, hRun12, hDFBr, hCapBr, hHBr⟩ :=
          stepC0_branch K (by rw [hpc12]; exact hp0_12) hDF12 hCap12 hH12
        rw [hRun12] at hCB ⊢
        by_cases hEven : w0 % 2 = 0
        · -- Branch A: Class-0 (`12 → 17`), delegating to `hybDispatch_cls0_at`!
          have hc17Eq :
              { c12 with pc := if evalCond c12.data.regs (.eq regTmp3 regZero) then 17 else c12.pc + 1,
                         time := c12.time + 1 } = { c12 with pc := 17, time := c12.time + 1 } := by
            simp [evalCond, hTmp3_12, hZ12, hEven]
          rw [hc17Eq] at hCB hDFBr hCapBr hHBr ⊢
          let c17 := { c12 with pc := 17, time := c12.time + 1 }
          cases f5 with
          | zero => exact False.elim hHBr
          | succ f6 =>
              have hA17 : c17.data.regs regTmp1 = c.data.regs regTmp1 := hReg12Oth regTmp1 (sysReg_ne (by decide)) (sysReg_ne (by decide))
              have hN17 : c17.data.regs regALen = c.data.regs regALen := hReg12Oth regALen (sysReg_ne (by decide)) (sysReg_ne (by decide))
              have hO17 : c17.data.regs regTmp2 = c.data.regs regTmp2 := hReg12Oth regTmp2 (sysReg_ne (by decide)) (sysReg_ne (by decide))
              have hC017 : c17.data.regs (capReg 0) = c.data.regs (capReg 0) :=
                hReg12Oth (capReg 0) (capNeS 0 _) (capNeS 0 _)
              have ht17Eq : c17.time = c.time + 4 := by dsimp [c17]; rw [ht12]; dsimp [c10, tag2]
              exact hybDispatch_cls0_at K hBSum (by rw [hM]; rfl) hp0_17 hp0_18 hp0_19 hp0_20
                (by rw [hp'_m 17 (by decide) (by decide), hp0_17]; rfl)
                (by rw [hp'_m 18 (by decide) (by decide), hp0_18]; rfl)
                (by rw [hp'_m 19 (by decide) (by decide), hp0_19]; rfl)
                rfl hDFBr hCapBr hZ12 hO12 hHBr hCB
                (fun hC0 hT17 => by
                  have hTD15 : d.time + 15 ≤ K.T' := by have := hLS.hTime; unfold abortOnceCost at hT'; omega
                  by_cases hM0 : d.data.mem (d.data.regs regTmp1) = 0
                  · obtain ⟨dAb, sAb, hpcAb, htAb, hqAb, hRgAb⟩ :=
                      hybPreCheck_abort0_detSteps (maxTime := K.T') K.hP9 K.hPre d (hLS.hpc_eq.trans hpc9)
                        hDRegZ hM0 (hDRegC0.trans (hC017.symm.trans hC0)) (by rw [hDRegT1]; exact hFitA) (by omega)
                    exact ⟨dAb, DetSteps.ramExec_eq sAb, hpcAb, by omega,
                      by rw [hqAb, hLS.hQueries]; exact hHalts.2.1,
                      (hRgAb regZero).trans hDRegZ, (hRgAb regOne).trans hDReg1, DetSteps.touched_lt sAb hLS.hTouched⟩
                  · obtain ⟨d10, sPre, hpc10, ht10, hq10, hmem10, _, hRg10⟩ :=
                      hybPreCheck_nonpref_detSteps (maxTime := K.T') K.hP9 K.hPre d (hLS.hpc_eq.trans hpc9)
                        hDRegZ (by omega) (by rw [hDRegT1]; exact hFitA) (by omega)
                    have hT1_10 : d10.data.regs regTmp1 = d.data.regs regTmp1 := hRg10 regTmp1
                    obtain ⟨d17, s1012, hpc17, ht17, hq17, _, _, _, hRg17⟩ :=
                      stepD10to12 d10 hpc10 ((hRg10 regZero).trans hDRegZ) ((hRg10 regOne).trans hDReg1)
                        (by rw [hT1_10, hDRegT1]; exact hFitA) (by omega)
                    have hV10 : d10.data.mem (d10.data.regs regTmp1) = w0 := by rw [hmem10, hLS.hMem, hT1_10, hDRegT1]
                    simp only [hV10, hEven, ↓reduceIte] at hpc17
                    have hZd : d17.data.regs regZero = 0 :=
                      (hRg17 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans ((hRg10 regZero).trans hDRegZ)
                    have hC0d : d17.data.regs (capReg 0) = 0 :=
                      (hRg17 (capReg 0) (capNeS 0 _) (capNeS 0 _)).trans ((hRg10 (capReg 0)).trans (hDRegC0.trans (hC017.symm.trans hC0)))
                    have s17 := detStep_branch K.w K.T' (c := d17) (by rw [hpc17]; exact hp'_17) (by omega)
                    simp only [evalCond, hC0d, hZd, decide_true, ↓reduceIte] at s17
                    exact ⟨_, DetSteps.ramExec_eq (sPre.trans (s1012.trans s17)), rfl, by dsimp; omega,
                      by dsimp; rw [hq17, hq10, hLS.hQueries]; exact hHalts.2.1, hZd,
                      (hRg17 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans ((hRg10 regOne).trans hDReg1),
                      DetSteps.touched_lt (sPre.trans (s1012.trans s17)) hLS.hTouched⟩)
                (fun q rem hC0P hT19 hDec hPref hFitIn hFitO1 => by
                  obtain ⟨hM0, hwn, _, hNextEven⟩ :=
                    K.M.pref_word0_zero q c17.data.mem (c17.data.regs regTmp1) (c17.data.regs regALen) rem hPref hDFBr.2 hDec
                  have hTD20 : d.time + 20 ≤ K.T' := by have := hLS.hTime; unfold abortOnceCost at hT'; omega
                  have hFitA1 : Fits K.w (d.data.regs regTmp1 + 1) := by rw [hDRegT1, ← hA17]; exact hFitA1_of _ _ hFitIn hwn
                  obtain ⟨d10, sPre, hpc10, ht10, hq10, hmem10, hFl10, hSP10, hSL10, hSO10, hGW10,
                    hT1_10, hAL_10, hT2_10, hOth10⟩ :=
                    hybPreCheck_pref_detSteps (maxTime := K.T') hw64 K.hP9 K.hPre d (hLS.hpc_eq.trans hpc9)
                      hDRegZ hDReg1 (by rw [hLS.hMem, hDRegT1, ← hA17]; exact hM0)
                      (by rw [hDRegC0, ← hC017]; exact hC0P) (by rw [hDRegT1]; exact hFitA) hFitA1
                      (by rw [hDRegAL]; exact hLS.hDataFits.1 regALen) (by rw [hDRegT2, ← hO17]; exact hFitO1) (by omega)
                  have hZ10 : d10.data.regs regZero = 0 := (hOth10 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hDRegZ
                  have h110 : d10.data.regs regOne = 1 := (hOth10 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hDReg1
                  obtain ⟨d17, s1012, hpc17, ht17, hq17, hmem17, _, hT3D17, hRg17⟩ :=
                    stepD10to12 d10 hpc10 hZ10 h110 (by rw [hT1_10]; exact hFitA1) (by omega)
                  have hV10Even : d10.data.mem (d10.data.regs regTmp1) % 2 = 0 := by
                    rw [hmem10, hLS.hMem, hT1_10, hDRegT1, ← hA17]; exact hNextEven hM
                  simp only [hV10Even, ↓reduceIte] at hpc17
                  refine ⟨d17, DetSteps.ramExec_eq (sPre.trans s1012), hpc17,
                    by have := hLS.hTime; dsimp only [c17] at ht17Eq ⊢; omega, by omega,
                    (hq17.trans hq10).trans hLS.hQueries, (hmem17.trans hmem10).trans (hLS.hMem.trans hc12Mem.symm),
                    DetSteps.touched_lt (sPre.trans s1012) hLS.hTouched,
                    (hRg17 rHybFlag (gReg_ne_sysReg _ _) (gReg_ne_sysReg _ _)).trans hFl10,
                    ((hRg17 rHybSavePtr (gReg_ne_sysReg _ _) (gReg_ne_sysReg _ _)).trans hSP10).trans (hDRegT1.trans hA17.symm),
                    ((hRg17 rHybSaveLen (gReg_ne_sysReg _ _) (gReg_ne_sysReg _ _)).trans hSL10).trans (hDRegAL.trans hN17.symm),
                    ((hRg17 rHybSaveOut (gReg_ne_sysReg _ _) (gReg_ne_sysReg _ _)).trans hSO10).trans (hDRegT2.trans hO17.symm),
                    (hRg17 rGW (gReg_ne_sysReg _ _) (gReg_ne_sysReg _ _)).trans hGW10,
                    by rw [hRg17 regTmp1 (sysReg_ne (by decide)) (sysReg_ne (by decide)), hT1_10, hDRegT1, hA17],
                    by rw [hRg17 regALen (sysReg_ne (by decide)) (sysReg_ne (by decide)), hAL_10, hDRegAL, hN17],
                    by rw [hRg17 regTmp2 (sysReg_ne (by decide)) (sysReg_ne (by decide)), hT2_10, hDRegT2, hO17],
                    fun _ => by dsimp [c17]; rw [hCur12]; dsimp [w0, a]; rw [← hA17]; exact hM0,
                    fun rg h1 h2 h3 h4 => by
                      by_cases hrt3 : rg = regTmp3
                      · subst hrt3; change d17.data.regs regTmp3 = _; rw [hT3D17, hV10Even]; dsimp [c17]; rw [hTmp3_12, hEven]
                      · rw [hRg17 (castReg16 rg) (fun h => h4 hM (castReg16_injective h))
                            (fun h => hrt3 (castReg16_injective h)),
                          hOth10 rg h1 h2 h3, hLS.hRegs rg, hReg12Oth rg (h4 hM) hrt3]⟩)
                (fun q rem _ hT19 hDec hPref => by
                  obtain ⟨hMPos, _⟩ :=
                    K.M.nonpref_word0_pos q c17.data.mem (c17.data.regs regTmp1) (c17.data.regs regALen) rem hPref hDFBr.2 hDec
                  have hClsT : K.clsPred₁ 0 (K.M.mapQ q) = true :=
                    (K.M.nonpref_cls0_even q c17.data.mem (c17.data.regs regTmp1) (c17.data.regs regALen) rem hM hPref hDFBr.2 hDec).1
                      (by rw [hA17]; exact hEven)
                  have hTD15 : d.time + 15 ≤ K.T' := by have := hLS.hTime; unfold abortOnceCost at hT'; omega
                  obtain ⟨d10, sPre, hpc10, ht10, hq10, hmem10, hFl10, hRg10⟩ :=
                    hybPreCheck_nonpref_detSteps (maxTime := K.T') K.hP9 K.hPre d (hLS.hpc_eq.trans hpc9)
                      hDRegZ (by rw [hLS.hMem, hDRegT1, ← hA17]; exact hMPos) (by rw [hDRegT1]; exact hFitA) (by omega)
                  have hT1_10 : d10.data.regs regTmp1 = d.data.regs regTmp1 := hRg10 regTmp1
                  obtain ⟨d17, s1012, hpc17, ht17, hq17, hmem17, hCurD17, hT3D17, hRg17⟩ :=
                    stepD10to12 d10 hpc10 ((hRg10 regZero).trans hDRegZ) ((hRg10 regOne).trans hDReg1)
                      (by rw [hT1_10, hDRegT1]; exact hFitA) (by omega)
                  have hV10 : d10.data.mem (d10.data.regs regTmp1) = w0 := by rw [hmem10, hLS.hMem, hT1_10, hDRegT1]
                  simp only [hV10, hEven, ↓reduceIte] at hpc17
                  refine ⟨hClsT, d17, DetSteps.ramExec_eq (sPre.trans s1012), hpc17,
                    by have := hLS.hTime; dsimp only [c17] at ht17Eq ⊢; omega, by omega,
                    (hq17.trans hq10).trans hLS.hQueries, (hmem17.trans hmem10).trans (hLS.hMem.trans hc12Mem.symm),
                    DetSteps.touched_lt (sPre.trans s1012) hLS.hTouched,
                    (hRg17 rHybFlag (gReg_ne_sysReg _ _) (gReg_ne_sysReg _ _)).trans hFl10,
                    fun rg => by
                      by_cases hrc : rg = regCur
                      · subst hrc; change d17.data.regs regCur = _; rw [hCurD17, hV10]; exact hCur12.symm
                      · by_cases hrt3 : rg = regTmp3
                        · subst hrt3; change d17.data.regs regTmp3 = _; rw [hT3D17, hV10]; exact hTmp3_12.symm
                        · rw [hRg17 (castReg16 rg) (fun h => hrc (castReg16_injective h))
                              (fun h => hrt3 (castReg16_injective h)),
                            hRg10 rg, hLS.hRegs rg, hReg12Oth rg hrc hrt3]⟩)
                (fun f' bu' br' c₂ d₂ hLt => hCont f' bu' br' c₂ d₂ (by simp [tag2] at hf4; omega))
        · -- Branch B: Class-1 (`12 → 13`, `w0 % 2 ≠ 0`, so `0 < w0`)!
          have hW0Pos : 0 < w0 := by omega
          have hc13Eq :
              { c12 with pc := if evalCond c12.data.regs (.eq regTmp3 regZero) then 17 else c12.pc + 1,
                         time := c12.time + 1 } = { c12 with pc := 13, time := c12.time + 1 } := by
            simp [evalCond, hTmp3_12, hZ12, hEven]; rw [hpc12]; rfl
          rw [hc13Eq] at hCB hDFBr hCapBr hHBr ⊢
          let c13 := { c12 with pc := 13, time := c12.time + 1 }
          have ht13Eq : c13.time = c.time + 4 := by dsimp [c13]; rw [ht12]; dsimp [c10, tag2]
          cases f5 with
          | zero => exact False.elim hHBr
          | succ f6 =>
              have hT13 : c13.time + 1 ≤ K.T₀ := preTime_of_halts (show K.p₀[c13.pc]? = _ from hp0_13) hHBr
              have hC1_13 : c13.data.regs (capReg 1) = c.data.regs (capReg 1) :=
                hReg12Oth (capReg 1) (capNeS 1 _) (capNeS 1 _)
              have hTD16 : d.time + 16 ≤ K.T' := by have := hLS.hTime; unfold abortOnceCost at hT'; omega
              obtain ⟨d10, sPre, hpc10, ht10, hq10, hmem10, _, hRg10⟩ :=
                hybPreCheck_nonpref_detSteps (maxTime := K.T') K.hP9 K.hPre d (hLS.hpc_eq.trans hpc9)
                  hDRegZ (by rw [hLS.hMem, hDRegT1]; exact hW0Pos) (by rw [hDRegT1]; exact hFitA) (by omega)
              have hT1_10 : d10.data.regs regTmp1 = d.data.regs regTmp1 := hRg10 regTmp1
              obtain ⟨d13, s1012, hpc13, ht13, hq13, hmem13, hCurD13, hT3D13, hRg13⟩ :=
                stepD10to12 d10 hpc10 ((hRg10 regZero).trans hDRegZ) ((hRg10 regOne).trans hDReg1)
                  (by rw [hT1_10, hDRegT1]; exact hFitA) (by omega)
              have hV10 : d10.data.mem (d10.data.regs regTmp1) = w0 := by rw [hmem10, hLS.hMem, hT1_10, hDRegT1]
              simp only [hV10, hEven, ↓reduceIte] at hpc13
              have hC1d : d13.data.regs (capReg 1) = c.data.regs (capReg 1) :=
                (hRg13 (capReg 1) (capNeS 1 _) (capNeS 1 _)).trans ((hRg10 (capReg 1)).trans hDRegC1)
              have hZd : d13.data.regs regZero = 0 :=
                (hRg13 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans ((hRg10 regZero).trans hDRegZ)
              have h1d : d13.data.regs regOne = 1 :=
                (hRg13 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans ((hRg10 regOne).trans hDReg1)
              have hZ13 : c13.data.regs regZero = 0 := hZ12
              by_cases hC1 : c.data.regs (capReg 1) = 0
              · have hSt13 : ramStepWithin (spec := spec₀) K.w RAMMacros.none K.T₀ K.p₀ c13 =
                    pure (.next { c13 with pc := K.abortPC, time := c13.time + 1 }) := by
                  unfold ramStepWithin ramStep; rw [show c13.pc = 13 from rfl, hp0_13]
                  simp only [ramInstrPreCost, hT13, hC1_13, hC1, hZ13, ↓reduceIte, pure_bind]; rfl
                have s13 := detStep_branch K.w K.T' (c := d13) (by rw [hpc13]; exact hp'_13) (by omega)
                simp only [evalCond, hC1d, hC1, hZd, decide_true, ↓reduceIte] at s13
                exact hybAbort_both K hSt13 rfl hZ12 hO12 hHBr
                  (DetSteps.ramExec_eq (sPre.trans (s1012.trans s13))) rfl (by dsimp; omega)
                  (by dsimp; rw [hq13, hq10, hLS.hQueries]; exact hHalts.2.1) hZd h1d
                  (DetSteps.touched_lt (sPre.trans (s1012.trans s13)) hLS.hTouched)
              · have hFitSub : Fits K.w (c.data.regs (capReg 1) - 1) :=
                  lt_of_le_of_lt (Nat.sub_le _ 1) (hLS.hDataFits.1 (capReg 1))
                let cap1_2 : RAMProgram (linkRegs rChain K.r_A) :=
                  [.branch (.eq (capReg 1) regZero) K.abortPC, .bin .sub (capReg 1) (capReg 1) regOne]
                have hPC1 : ProgAt K.p₀ 13 cap1_2 := fun i hi => by
                  rcases i with _ | _ | _; exact hp0_13; exact hp0_14; simp [cap1_2] at hi
                have hOKC1 : detRunOK K.w cap1_2 c13 :=
                  ⟨by simp [detStepOK, evalCond, hC1_13, hC1, hZ13],
                   by have hC1_12 : c12.data.regs (capReg 1) = c.data.regs (capReg 1) := hC1_13
                      simpa [detStepOK, straightCfgStep, MainSecurity.RAMBinOp.eval, c13, hC1_12, hO12] using hFitSub,
                   trivial⟩
                obtain ⟨fQ0, hfQ0, hpc15, ht15, _, hRun1314, hDF15, hCap15, hH15⟩ :=
                  stepC0_straight_list K cap1_2 c13 hPC1 rfl hOKC1 hDFBr hCapBr hHBr
                rw [hRun1314] at hCB ⊢
                cases fQ0 with
                | zero => exact False.elim hH15
                | succ fuelQ =>
                    have hc15Eq : straightCfgRun cap1_2 c13 =
                        { c13 with pc := 15,
                                   data := c13.data.set (capReg 1) (c.data.regs (capReg 1) - 1),
                                   time := c13.time + 2 } := by
                      have hC1_12 : c12.data.regs (capReg 1) = c.data.regs (capReg 1) := hC1_13
                      simp [cap1_2, straightCfgRun, straightCfgStep, MainSecurity.RAMBinOp.eval,
                        hC1_12, hO12, c13]
                    obtain ⟨_, _, q, rem, hDec₀⟩ := query_pre_of_halts K (by rw [hpc15]; exact hp0_15) hH15
                    have hA15 : (straightCfgRun cap1_2 c13).data.regs regTmp1 = c.data.regs regTmp1 := by
                      rw [hc15Eq]; dsimp [c13, RAMData.set]
                      rw [Function.update_of_ne (capNeS 1 _ : capReg 1 ≠ regTmp1).symm]
                      exact hReg12Oth regTmp1 (sysReg_ne (by decide)) (sysReg_ne (by decide))
                    have hMem15 : (straightCfgRun cap1_2 c13).data.mem = c.data.mem := by rw [hc15Eq]; exact hc12Mem
                    have hPrefF : K.M.isPref q = false := by
                      cases hP : K.M.isPref q with
                      | false => rfl
                      | true =>
                          obtain ⟨hM0, -, -, -⟩ :=
                            K.M.pref_word0_zero q (straightCfgRun cap1_2 c13).data.mem ((straightCfgRun cap1_2 c13).data.regs regTmp1) ((straightCfgRun cap1_2 c13).data.regs regALen) rem hP hDF15.2 hDec₀
                          rw [hMem15, hA15] at hM0; dsimp [w0, a] at hW0Pos; omega
                    have hClsF : K.clsPred₁ 0 (K.M.mapQ q) = false := by
                      cases hC : K.clsPred₁ 0 (K.M.mapQ q) with
                      | false => rfl
                      | true =>
                          have hEv :=
                            (K.M.nonpref_cls0_even q (straightCfgRun cap1_2 c13).data.mem ((straightCfgRun cap1_2 c13).data.regs regTmp1) ((straightCfgRun cap1_2 c13).data.regs regALen) rem hM hPrefF hDF15.2 hDec₀).2 hC
                          rw [hMem15, hA15] at hEv; exact False.elim (hEven hEv)
                    let d15 := { d13 with pc := 15, data := d13.data.set (capReg 1) (d13.data.regs (capReg 1) - 1), time := d13.time + 2 }
                    have s1314 : DetSteps K.w K.T' K.p' 2 d13 d15 :=
                      detSteps_capDec (pc := 13) 1 hp'_13
                        (by rw [hp'_m 14 (by decide) (by decide), hp0_14]; rfl)
                        hpc13 (by omega) (hC1d.symm ▸ hC1) hZd h1d (hC1d.symm ▸ hFitSub)
                    rw [DetSteps.ramExec_eq (sPre.trans (s1012.trans s1314))]
                    exact hybDispatch_chal_query K hM hBSum hpc15 rfl hp0_15 hp0_16
                      (by rw [hp'_m 15 (by decide) (by decide), hp0_15]; rfl)
                      (by rw [hp'_m 16 (by decide) (by decide), hp0_16]; rfl)
                      hDF15 hCap15 ((hmem13.trans hmem10).trans (hLS.hMem.trans hMem15.symm))
                      (fun rg => by
                        rw [hc15Eq]; dsimp [d15, c13, RAMData.set]
                        change Function.update d13.data.regs (castReg16 (capReg 1)) _ (castReg16 rg) = _
                        rw [update_castReg16_apply, Function.update_apply]
                        split_ifs
                        · rw [hC1d]
                        · by_cases hrc : rg = regCur
                          · subst hrc; change d13.data.regs regCur = _; rw [hCurD13, hV10, hCur12]
                          · by_cases hrt3 : rg = regTmp3
                            · subst hrt3; change d13.data.regs regTmp3 = _; rw [hT3D13, hV10, hTmp3_12]
                            · rw [hRg13 (castReg16 rg) (fun h => hrc (castReg16_injective h))
                                  (fun h => hrt3 (castReg16_injective h)),
                                hRg10 rg, hLS.hRegs rg, hReg12Oth rg hrc hrt3])
                      (by rw [hc15Eq]; exact (hq13.trans hq10).trans hLS.hQueries)
                      (by have := hLS.hTime; dsimp only [d15]; rw [ht15, ht13Eq]; dsimp [cap1_2]; omega)
                      (DetSteps.touched_lt (sPre.trans (s1012.trans s1314)) hLS.hTouched)
                      hDec₀ hPrefF hClsF hH15 hCB
                      (fun f' bu' br' c₂ d₂ hLt => hCont f' bu' br' c₂ d₂ (by simp [tag2, cap1_2] at hf4 hfQ0; omega))

end Dispatch

public section

/-! ## §3. Master Hybrid Program Upgrade (`hybGuardProg_upgrade`) -/

section HybGuardUpgrade

private def isDetInstr {r : ℕ} : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .store _ _ | .jump _ | .branch _ _ => true
  | _ => false

/-- Unified single-step simulation of all 7 deterministic instructions mapped via `castReg16`. -/
private theorem hybDetStep_cast16 {ι₀ : Type} {spec₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {r_A w T₀ T' B_used : ℕ}
    {p₀ : RAMProgram (linkRegs rChain r_A)} {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    {c : RAMCfg (linkRegs rChain r_A)} {d : RAMCfg (linkRegs rChain (r_A + 16))}
    {instr : RAMInstr (linkRegs rChain r_A)}
    (hp₀ : p₀[c.pc]? = some instr) (hp' : p'[d.pc]? = some (mapInstr castReg16 instr))
    (hpcEq : d.pc = c.pc) (hDF : RAMDataFits w c.data)
    (hMem : d.data.mem = c.data.mem) (hRegs : ∀ rg, d.data.regs (castReg16 rg) = c.data.regs rg)
    (hTime : d.time ≤ c.time + B_used) (hT' : T₀ + B_used + 1 ≤ T')
    (hNoFault : RAMStep.fault ∉ supportAnsAt (spec := spec₀) bCap₀
      (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c))
    (hDet : isDetInstr instr = true) :
    ∃ (c' : RAMCfg (linkRegs rChain r_A)) (d' : RAMCfg (linkRegs rChain (r_A + 16))),
      ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c = pure (.next c') ∧
      DetSteps w T' p' 1 d d' ∧ d'.pc = c'.pc ∧ c'.queries = c.queries ∧
      d'.data.mem = c'.data.mem ∧ (∀ rg, d'.data.regs (castReg16 rg) = c'.data.regs rg) ∧
      d'.time ≤ c'.time + B_used := by
  have hT1 : ramInstrPreCost w RAMMacros.none instr c.data.regs = 1 → c.time + 1 ≤ T₀ := fun hC => by
    by_contra h1; exact hNoFault (by dsimp [supportAnsAt]; unfold ramStepWithin; simp [hp₀, hC, h1])
  cases instr with
  | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ | rand _ _ => cases hDet
  | const dst val =>
      have ht := hT1 rfl
      have hF : Fits w val := by
        by_contra hN; exact hNoFault (by dsimp [supportAnsAt]; unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, ht, hN])
      obtain ⟨s, _, _⟩ := detStep_straight_one (maxTime := T') (.const (castReg16 dst) val) d hp' hF (by omega)
      exact ⟨straightCfgStep (.const dst val) c, _,
        by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, ht, hF, straightCfgStep], s,
        by simp [straightCfgStep, hpcEq], rfl, hMem, fun rg => set_castReg16_regs d.data c.data dst rg val hRegs,
        by dsimp [straightCfgStep]; omega⟩
  | copy dst src =>
      have ht := hT1 rfl
      obtain ⟨s, _, _⟩ := detStep_straight_one (maxTime := T') (.copy (castReg16 dst) (castReg16 src)) d hp' trivial (by omega)
      exact ⟨straightCfgStep (.copy dst src) c, _,
        by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, ht, straightCfgStep], s,
        by simp [straightCfgStep, hpcEq], rfl, hMem,
        fun rg => by dsimp [straightCfgStep]; rw [hRegs src]; exact set_castReg16_regs d.data c.data dst rg _ hRegs,
        by dsimp [straightCfgStep]; omega⟩
  | bin op dst i j =>
      have ht := hT1 rfl; let res := op.eval (c.data.regs i) (c.data.regs j)
      have hF : Fits w res := by
        by_contra hN; exact hNoFault (by dsimp [supportAnsAt]; unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, ht, hN, res])
      have hResD : op.eval (d.data.regs (castReg16 i)) (d.data.regs (castReg16 j)) = res := by simp [res, hRegs]
      obtain ⟨s, _, _⟩ := detStep_straight_one (maxTime := T') (.bin op (castReg16 dst) (castReg16 i) (castReg16 j)) d hp'
        (by simpa [detStepOK, hResD] using hF) (by omega)
      exact ⟨straightCfgStep (.bin op dst i j) c, _,
        by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, ht, hF, res, straightCfgStep], s,
        by simp [straightCfgStep, hpcEq], rfl, hMem,
        fun rg => by dsimp [straightCfgStep]; rw [hResD]; exact set_castReg16_regs d.data c.data dst rg res hRegs,
        by dsimp [straightCfgStep]; omega⟩
  | load dst addr =>
      have ht := hT1 rfl
      obtain ⟨s, _, _⟩ := detStep_straight_one (maxTime := T') (.load (castReg16 dst) (castReg16 addr)) d hp'
        (by simpa [detStepOK, Fits, hRegs] using hDF.1 addr) (by omega)
      exact ⟨straightCfgStep (.load dst addr) c, _,
        by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, ht, straightCfgStep], s,
        by simp [straightCfgStep, hpcEq], rfl, hMem,
        fun rg => by dsimp [straightCfgStep]; rw [hRegs addr, hMem]; exact set_castReg16_regs d.data c.data dst rg _ hRegs,
        by dsimp [straightCfgStep]; omega⟩
  | store addr src =>
      have ht := hT1 rfl
      obtain ⟨s, _, _⟩ := detStep_straight_one (maxTime := T') (.store (castReg16 addr) (castReg16 src)) d hp'
        (by simpa [detStepOK, Fits, hRegs] using hDF.1 addr) (by omega)
      exact ⟨straightCfgStep (.store addr src) c, _,
        by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, ht, straightCfgStep], s,
        by simp [straightCfgStep, hpcEq], rfl, by simp [straightCfgStep, hMem, hRegs],
        fun rg => by simp [straightCfgStep, hRegs], by dsimp [straightCfgStep]; omega⟩
  | jump tgt =>
      have ht := hT1 rfl
      exact ⟨{ c with pc := tgt, time := c.time + 1 }, _,
        by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, ht],
        detStep_jump w T' hp' (by omega), rfl, rfl, hMem, hRegs, by dsimp; omega⟩
  | branch cnd tgt =>
      have ht := hT1 rfl
      cases cnd with
      | eq i j =>
          exact ⟨{ c with pc := if evalCond c.data.regs (.eq i j) then tgt else c.pc + 1, time := c.time + 1 }, _,
            by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, ht, evalCond],
            detStep_branch w T' hp' (by omega), by simp [evalCond, hpcEq, hRegs], rfl, hMem, hRegs, by dsimp; omega⟩
      | lt i j =>
          exact ⟨{ c with pc := if evalCond c.data.regs (.lt i j) then tgt else c.pc + 1, time := c.time + 1 }, _,
            by unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, ht, evalCond],
            detStep_branch w T' hp' (by omega), by simp [evalCond, hpcEq, hRegs], rfl, hMem, hRegs, by dsimp; omega⟩

/-- **Master Hybrid Post-Link Unwrap + Target-Guard Upgrade (`hybGuardProg_upgrade`):**
upgrades any single-hub linked program `p₀` over `spec₀` (e.g. `HybS0` or `HybS0 + W_leaf`) that
halts at `bCap₀` within `15 * bankSz w` and agrees at `bCap₀` with `f` into
`p' := hybGuardProg kind mode w ℓ kPt abortPC p₀` running directly over `spec₁` (`MPrimGA` or
`MPrimGA + W_leaf`), proving:
1. `TargetRAMWithin spec₁ w n_in bHead₁ T' Q₀ D' g'` at the **headline** answer budget `bHead₁`!
2. `simulateQ (restrictAnsAt bCap₁) (g' x) = simulateQ M.restrictImpl (simulateQ (restrictAnsAt bCap₀) (f x))`! -/
theorem hybGuardProg_upgrade {ι₀ ι₁ : Type}
    (spec₀ : OracleSpec.{0, 0} ι₀) (spec₁ : OracleSpec.{0, 0} ι₁)
    {In : Type} [BitCodec In]
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {r_A w slotWords cap0 cap1 abortPC n_in T₀ T' Q₀ D₀ D' ℓ kPt qLenMax B₀ : ℕ}
    {preBody postPrefix : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (mode : CapMode)
    {clsPred₀ : Fin 4 → spec₀.Domain → Bool}
    {clsPred₁ : Fin 4 → spec₁.Domain → Bool} {isScanned : spec₁.Domain → Bool}
    {Pt : Type} [BitCodec Pt]
    (G_geom : BankGeom w slotWords)
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁)
    (hCls₁One : mode = .one → ∀ q₁, clsPred₁ 0 q₁ = true)
    (hSpec : GuardClass0Spec spec₁ bCap₁ bHead₁ kind ℓ Pt (clsPred₁ 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    (hNE_cap₀ : ShortAnsNonemptyAt spec₀ bCap₀)
    (hNE_head₁ : ShortAnsNonemptyAt spec₁ bHead₁)
    (hMode : mode = .one ∨ mode = .twoSum)
    (hModeSpec₀ : ModeSpec mode spec₀ w clsPred₀)
    (hPreLen : preBody.length = 2)
    (hAbortEq : 8 + queryDispatchLen mode + postPrefix.length = abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length])
      (postPrefix ++ abortHaltCode w slotWords))
    (hrA : r_A + 4096 < immCapC)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hPLenSmall : abortPC + 555 < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (f : In → OracleComp (unifSpec + spec₀) Bool)
    (hBits₀ : ramProgramBits
      (constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++
        (postPrefix ++ abortHaltCode w slotWords)) +
      (BitCodec.encode false).length ≤ D₀)
    (hD' : D₀ + 1090000 ≤ D')
    (hT' : T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16 ≤ T')
    (hRun₀ : ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++
        (postPrefix ++ abortHaltCode w slotWords)
      RAMPhaseHaltsStepAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode x) ∧
      eqOnAnsAt (spec := spec₀) bCap₀
        (evalOracleRAM (spec := spec₀) w RAMMacros.none p₀ false T₀ x) (f x) ∧
      HybCompGuardBudget M isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀) (f x)) B₀) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords)
    let p' := hybGuardProg kind mode w ℓ kPt abortPC p₀
    let g' : In → OracleComp (unifSpec + spec₁) Bool :=
      fun x => evalOracleRAM (spec := spec₁) w RAMMacros.none p' false T' x
    TargetRAMWithin spec₁ w n_in bHead₁ T' Q₀ D' g' ∧
    ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁) (g' x) =
        simulateQ M.restrictImpl (simulateQ (restrictAnsAt (spec := spec₀) bCap₀) (f x)) := by
  intro p₀ p' g'
  have hw64 : 64 ≤ w := G_geom.hw_lo; have hw192 : w ≤ 192 := G_geom.hw_hi
  have hPowImm : 2 ^ w ≤ immCapC := by
    unfold immCapC; exact Nat.pow_le_pow_right (by decide) (le_trans hw192 (by decide))
  have hAbortGe : 8 + queryDispatchLen mode ≤ abortPC := by omega
  have h6Pre0 : 6 + preBody.length = 8 := by omega
  have hp₀Len : p₀.length = abortPC + 3 := by
    dsimp only [p₀]; simp only [List.length_append, constBootHeader_length, hPreLen,
      queryDispatchCode_length, abortHaltCode_length]; omega
  have h9Lt : 9 < p₀.length := by rcases hMode with rfl | rfl <;> (dsimp [queryDispatchLen] at hAbortGe hp₀Len; omega)
  have hClsJumpLt : class0JumpPC mode < p₀.length := by rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC, queryDispatchLen] at hAbortGe hp₀Len ⊢; omega)
  have hClsJumpNe9 : class0JumpPC mode ≠ 9 := by rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC]; decide)
  have hClsJumpLtAb : class0JumpPC mode < abortPC := by rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC, queryDispatchLen] at hAbortGe ⊢; omega)
  have hBits' : ramProgramBits p' + (BitCodec.encode false).length ≤ D' := by
    have hG := hybGuardProg_ramProgramBits_le (r_A := r_A) (w := w) (ℓ := ℓ) (kPt := kPt)
      (abortPC := abortPC) kind mode p₀ hw64 hw192 hrA
      (lt_of_lt_of_le hEllFit hPowImm) hkPt (lt_of_le_of_lt (by omega) hPLenSmall) (lt_of_le_of_lt (by omega) hPLenSmall)
    dsimp only [p', p₀] at hG ⊢; omega
  let dBlocks₀ : List (ℕ × Fin (linkRegs rChain r_A) × Fin (linkRegs rChain r_A) × ℕ) :=
    [(8, regALen, regOutLen, abortPC)]
  let caps : Fin 4 → ℕ := ![cap0, cap1, 0, 0]
  have hP0All : ProgAt p₀ 0 p₀ := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
  obtain ⟨hP0_012, hP0Post0⟩ := ProgAt.split_append hP0All
  obtain ⟨hP0_01, hP0Disp0⟩ := ProgAt.split_append hP0_012
  obtain ⟨hP0Boot, _⟩ := ProgAt.split_append hP0_01
  have hP0Disp : ProgAt p₀ 8 (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8) := by
    simpa [constBootHeader_length, hPreLen] using hP0Disp0
  have hP0_8 : p₀[8]? = some (.const regTmp3 (2 ^ w - 1)) := by
    rcases hMode with rfl | rfl <;> simpa [queryDispatchCode] using hP0Disp 0 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hWF₀ : WellFormedDispatchProg w (2 ^ w - 1) mode p₀ 6 dBlocks₀ := by
    simpa [p₀, dBlocks₀, h6Pre0] using
      wellFormedDispatchProg_singleHub (r_R := rChain) (r_A := r_A) w cap0 cap1 abortPC mode
        preBody (postPrefix ++ abortHaltCode w slotWords) (by rw [h6Pre0]; exact hAbortGe) hPreAllow hPostAllow
  obtain ⟨hB₀, hInitCap₀⟩ := wellFormedCapProg_cfgQueryBudget
    ({ wf_dispatch := hWF₀, boot_ok := bootPrefixOK_const spec₀ w T₀ p₀ caps 0 (by simpa [caps] using hP0Boot),
       mode_ok := hModeSpec₀, cls_lt := by rcases hMode with rfl | rfl <;> decide } :
      WellFormedCapProg spec₀ w (2 ^ w - 1) T₀ mode p₀ 6 dBlocks₀ clsPred₀ 0 (caps 0) (ConstBootInv 0 (caps 0)))
  have hP9 : p'[9]? = some (.jump p₀.length) := by
    dsimp only [p', hybGuardProg]
    rw [List.getElem?_append_left (by simp [h9Lt]), List.getElem?_set_ne hClsJumpNe9, List.getElem?_set_self (by simp [h9Lt])]
  have hPCls : p'[class0JumpPC mode]? = some (.jump (p₀.length + 14)) := by
    dsimp only [p', hybGuardProg]; rw [List.getElem?_append_left (by simp [hClsJumpLt]), List.getElem?_set_self (by simp [hClsJumpLt])]
  have hPPrimeMap : ∀ pc, pc < p₀.length → pc ≠ 9 → pc ≠ class0JumpPC mode →
      p'[pc]? = Option.map (mapInstr castReg16) p₀[pc]? := fun pc hlt h9 hcls => by
    dsimp only [p', hybGuardProg]; rw [List.getElem?_append_left (by simp [hlt]),
      List.getElem?_set_ne (Ne.symm hcls), List.getElem?_set_ne (Ne.symm h9), List.getElem?_map]
  have hPPrimeTail : ProgAt p' p₀.length (hybGuardTailCode (r_A := r_A) kind mode w ℓ kPt p₀.length abortPC) := fun i hi => by
    dsimp only [p', hybGuardProg]
    rw [List.getElem?_append_right (by simp),
      show p₀.length + i - (((p₀.map (mapInstr castReg16)).set 9 (.jump p₀.length)).set (class0JumpPC mode) (.jump (p₀.length + 14))).length = i by simp,
      List.getElem?_eq_getElem hi]
  dsimp only [hybGuardTailCode] at hPPrimeTail
  obtain ⟨hPPrePost, hPPrimeGuard0⟩ := ProgAt.split_append hPPrimeTail
  obtain ⟨hPPrimePre, hPPrimePost0⟩ := ProgAt.split_append hPPrePost
  have hPPrimePost : ProgAt p' (p₀.length + 14) (hybPostCheckCode (r_A := r_A) mode (p₀.length + 14 + hybPostCheckLen mode)) := by
    simpa [hybPreCheckCode_length] using hPPrimePost0
  have hPPrimeGuard : ProgAt p' (p₀.length + 14 + hybPostCheckLen mode)
      (guardTailCode (r_A := r_A) kind w ℓ kPt (p₀.length + 14 + hybPostCheckLen mode) (modeAfterDPC mode) abortPC) := by
    simpa [List.length_append, hybPreCheckCode_length, hybPostCheckCode_length, Nat.add_assoc] using hPPrimeGuard0
  have hP0Abort : ProgAt p₀ abortPC (abortHaltCode w slotWords) := by
    have hP0Post : ProgAt p₀ (8 + queryDispatchLen mode) (postPrefix ++ abortHaltCode w slotWords) := by
      have hOff : 0 + (constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
          queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8).length = 8 + queryDispatchLen mode := by
        simp [constBootHeader_length, hPreLen, queryDispatchCode_length]; omega
      exact hOff ▸ hP0Post0
    exact hAbortEq ▸ (ProgAt.split_append hP0Post).2
  have hPPrimeAbort : ProgAt p' abortPC (abortHaltCode (r_A := r_A + 16) w slotWords) := fun i hi => by
    have hi3 : i < 3 := by simpa using hi
    have hpcNe9 : abortPC + i ≠ 9 := by rcases hMode with rfl | rfl <;> (dsimp [queryDispatchLen] at hAbortGe; omega)
    rw [hPPrimeMap (abortPC + i) (by omega) hpcNe9 (by omega), hP0Abort i (by simp [hi3])]
    rcases i with _ | _ | _ | _ <;> first | omega | rfl
  let K : HybUpgCtx spec₀ spec₁ Pt :=
    ⟨bCap₀, bCap₁, bHead₁, r_A, w, slotWords, cap0, abortPC, T₀, T', Q₀, ℓ, kPt, qLenMax, B₀,
     kind, mode, clsPred₁, isScanned, p₀, p', G_geom, hMode, M, hCls₁One, hSpec, hPtEq, hkPt,
     hNE_cap₀, hEllFit, hAbortFit, clsPred₀ 0, hB₀, hT', hP0Disp, hP0Abort, hP9, hPCls, hPPrimeMap,
     hPPrimePre, hPPrimePost, hPPrimeGuard, hPPrimeAbort, by omega⟩
  have hOutsideMeta : ∀ {c : RAMCfg (linkRegs rChain r_A)} {instr : RAMInstr (linkRegs rChain r_A)},
      c.pc < p₀.length → c.pc ≠ 9 → ¬ (10 ≤ c.pc ∧ c.pc < 8 + queryDispatchLen mode) → p₀[c.pc]? = some instr →
      (∀ p l o n, instr ≠ .query p l o n) ∧
      (∀ c', RAMStep.next c' ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c) →
        ¬ (10 ≤ c'.pc ∧ c'.pc < 8 + queryDispatchLen mode) ∧ (c'.pc = 9 → c'.data.regs regTmp3 = 2 ^ w - 1)) := by
    intro c instr hpcLt hNe9 hNotBody hp
    by_cases hpc8 : c.pc = 8
    · rw [hpc8, hP0_8] at hp; injection hp with hI; subst hI
      refine ⟨by simp, fun c' hst => ?_⟩
      have hFitM : Fits w (2 ^ w - 1) := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
      unfold ramStepWithin ramStep at hst; rw [hpc8, hP0_8] at hst; dsimp only [ramInstrPreCost] at hst
      split_ifs at hst with h1
      · simp only [↓reduceIte, pure_bind, h1, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hst
        subst hst; exact ⟨by dsimp; omega, fun _ => by simp [RAMData.set]⟩
      · simp at hst
    · have hNotInD : ¬ (8 ≤ c.pc ∧ c.pc < 8 + queryDispatchLen mode) := by omega
      have hNonQ : ∀ p l o n, instr ≠ .query p l o n := by
        intro p l o n hEq; subst hEq
        by_cases hlt6 : c.pc < 6
        · exact hWF₀.no_boot_query c.pc hlt6 p l o n hp
        · have hIn := hWF₀.inert_outside c.pc hpcLt (by omega)
            (by simp only [dBlocks₀, List.map_cons, List.map_nil, List.mem_singleton]; rintro _ rfl; exact hNotInD)
          rw [List.getElem?_eq_getElem hpcLt] at hp; rw [Option.some.inj hp] at hIn; exact hIn
      refine ⟨hNonQ, fun c' hst => ?_⟩
      have hStepCases := next_pc_data_of_nonquery hp hNonQ hst
      by_cases hlt6 : c.pc < 6
      · have hBoot : ∀ k < 6, c.pc = k → ¬ (10 ≤ c'.pc ∧ c'.pc < 8 + queryDispatchLen mode) ∧
            (c'.pc = 9 → c'.data.regs regTmp3 = 2 ^ w - 1) := fun k hk hck => by
          have hAt := hP0Boot k (by rw [constBootHeader_length]; exact hk)
          rw [Nat.zero_add, show p₀[k]? = some instr by rwa [← hck]] at hAt
          rcases k with _ | _ | _ | _ | _ | _ | _
          any_goals omega
          all_goals
            simp only [constBootHeader, List.getElem_cons_succ, List.getElem_cons_zero, Option.some.injEq] at hAt
            subst hAt; rcases hStepCases with h1 | ⟨_, h2, _⟩ | ⟨_, _, h2, _⟩
            · exact ⟨by omega, fun h9 => by omega⟩
            · cases h2
            · cases h2
        exact hBoot c.pc hlt6 rfl
      · have hIn := hWF₀.inert_outside c.pc hpcLt (by omega)
          (by simp only [dBlocks₀, List.map_cons, List.map_nil, List.mem_singleton]; rintro _ rfl; exact hNotInD)
        rw [List.getElem?_eq_getElem hpcLt] at hp; rw [Option.some.inj hp] at hIn
        have hValidOut : ∀ t, ValidCapTarget 6 (queryDispatchLen mode) (dBlocks₀.map Prod.fst) t →
            ¬ (10 ≤ t ∧ t < 8 + queryDispatchLen mode) ∧ t ≠ 9 := fun t hv => by
          have hOut8 := hv.2 8 (by simp [dBlocks₀])
          exact ⟨by omega, by rcases hMode with rfl | rfl <;> (dsimp [queryDispatchLen] at hOut8; omega)⟩
        rcases hStepCases with h1 | ⟨t, rfl, hpc'⟩ | ⟨cnd, t, rfl, hpc' | hpc'⟩
        · rw [h1]; exact ⟨by omega, fun h9 => by omega⟩
        · rw [hpc']; have hv := hValidOut t hIn; exact ⟨hv.1, fun h9 => absurd h9 hv.2⟩
        · rw [hpc']; have hv := hValidOut t hIn; exact ⟨hv.1, fun h9 => absurd h9 hv.2⟩
        · rw [hpc']; exact ⟨by omega, fun h9 => by omega⟩
  -- Strong-fuel lockstep induction!
  have hLockstep : ∀ (fuel₀ : ℕ) (c : RAMCfg (linkRegs rChain r_A))
      (d : RAMCfg (linkRegs rChain (r_A + 16))) (B_used B_rem : ℕ),
      HybLockstepCfg K B_used c d → B_used + B_rem ≤ B₀ → HybHalts K fuel₀ c →
      HybCompGuardBudget M isScanned qLenMax (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
        (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₀ c)) B_rem →
      HybGoal K fuel₀ c d := by
    intro fuel₀; induction fuel₀ using Nat.strong_induction_on with
    | ind fuel₀ ih =>
    cases fuel₀ with
    | zero => intro _ _ _ _ _ _ hH _; exact False.elim hH
    | succ fuel₁ =>
        intro c d B_used B_rem hLS hBSum hHalts hCB
        by_cases hpc9 : c.pc = 9
        · exact hybDispatch_at9 K hBSum hpc9 hLS hHalts hCB
            (fun f' bu' br' c₂ d₂ hLt hSum hLS' => ih f' hLt c₂ d₂ bu' br' hLS' hSum)
        · obtain ⟨hpcLt, hNoFault₀⟩ := pc_lt_of_halts hHalts
          have hCTime : c.time ≤ T₀ := hHalts.1; have hCQ : c.queries ≤ Q₀ := hHalts.2.1
          obtain ⟨instr, hp₀⟩ : ∃ instr, p₀[c.pc]? = some instr := ⟨p₀[c.pc], List.getElem?_eq_getElem hpcLt⟩
          have hNeCls : c.pc ≠ class0JumpPC mode := fun h => hLS.hNotDispBody (by
            dsimp only [K]; rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC, queryDispatchLen] at h ⊢; omega))
          have hp' : p'[d.pc]? = some (mapInstr castReg16 instr) := by
            rw [hLS.hpc_eq, hPPrimeMap c.pc hpcLt hpc9 hNeCls, hp₀]; rfl
          obtain ⟨hNonQ, hMetaNext⟩ := hOutsideMeta hpcLt hpc9 hLS.hNotDispBody hp₀
          have stepDet : isDetInstr instr = true → HybGoal K (fuel₁ + 1) c d := fun hDet => by
            obtain ⟨c', d', hStep₀, hDetD, hpcEq', hQ', hMem', hRegs', hTime'⟩ :=
              hybDetStep_cast16 (bCap₀ := bCap₀) (T' := T') (B_used := B_used) hp₀ hp' hLS.hpc_eq hLS.hDataFits
                hLS.hMem hLS.hRegs hLS.hTime (by unfold abortOnceCost at hT'; dsimp only [K]; clear * - hT' hBSum; omega) hNoFault₀ hDet
            have hstSupp : RAMStep.next c' ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c) := by rw [hStep₀]; simp
            obtain ⟨hRunEq₀, hDF', hCap', hHalts'⟩ := stepC0_det K hStep₀ hLS.hDataFits hLS.hCapInv hHalts
            obtain ⟨hNotB', hT3'⟩ := hMetaNext c' hstSupp
            dsimp only [HybGoal]; rw [DetSteps.ramExec_eq hDetD, hRunEq₀]; rw [hRunEq₀] at hCB
            exact ih fuel₁ (Nat.lt_succ_self fuel₁) c' d' B_used B_rem
              { hpc_eq := hpcEq', hNotDispBody := hNotB', hTmp3At9 := hT3', hDataFits := hDF',
                hCapInv := hCap', hMem := hMem', hRegs := hRegs',
                hQueries := ((DetSteps.queries_eq hDetD).trans hLS.hQueries).trans hQ'.symm,
                hTime := hTime', hTouched := DetSteps.touched_lt hDetD hLS.hTouched }
              hBSum hHalts' hCB
          cases instr with
          | query p l o n => exact False.elim (hNonQ p l o n rfl)
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ => exact stepDet rfl
          | «macro» _ _ _ _ _ =>
              exfalso; apply hNoFault₀; dsimp only [supportAnsAt, ramStepWithin, ramStep]
              rw [hp₀]; dsimp only [ramInstrPreCost, RAMMacros.none]; split_ifs <;> simp
          | halt ptr len =>
              let a := c.data.regs ptr; let n := c.data.regs len; let nw := wordsFor w n
              have hT1 : c.time + 1 + nw ≤ T₀ ∧ Fits w (a + nw) := by
                have hPre := preTime_of_halts hp₀ hHalts
                dsimp only [ramInstrPreCost, K] at hPre
                refine ⟨by dsimp only [nw, n]; omega, ?_⟩
                by_contra hF; apply hNoFault₀; dsimp [supportAnsAt, K]; unfold ramStepWithin ramStep; rw [hp₀]
                simp [ramInstrPreCost, hPre, hF, a, n, nw]
              let out := unpackWords w c.data.mem a n
              let c_end := { c with time := c.time + 1 + nw, touched := c.touched ∪ Finset.Ico a (a + nw) }
              have hStep₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c = pure (.halt out c_end) := by
                unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, a, n, nw, out, c_end,
                  show c.time + (1 + nw) ≤ T₀ by omega, hT1.1, hT1.2]
              have hPost₀ : ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem) :=
                (hHalts.2.2.2.2.2 (.halt out c_end) (by dsimp [supportAnsAt]; rw [hStep₀]; simp)).2.2.2.2
              have hTD : d.time + 1 + nw ≤ T' := by have := hLS.hTime; unfold abortOnceCost at hT'; omega
              let d_end := { d with time := d.time + 1 + nw, touched := d.touched ∪ Finset.Ico a (a + nw) }
              have hExecD : ramExec (spec := spec₁) w p' T' d = pure (some (out, d_end)) := by
                rw [ramExec_step w p' T' d (by omega)]; unfold ramStepWithin ramStep
                simp only [hp', mapInstr, ramInstrPreCost, hLS.hRegs ptr, hLS.hRegs len, hLS.hMem,
                  show c.data.regs ptr = a from rfl, show c.data.regs len = n from rfl,
                  show wordsFor w n = nw from rfl, show d.time + (1 + nw) ≤ T' by omega, hT1.2, ↓reduceIte, pure_bind, hTD]
                rfl
              have hRun₀Eq : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c = pure (some (out, c_end)) := by
                simp [ramRunWithin, hStep₀]
              refine ⟨fun o ho => ?_, by dsimp only [K]; simp [hExecD, hRun₀Eq, decodeBoolOpt_s]⟩
              dsimp only [K] at ho ⊢
              rw [hExecD, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho; subst ho
              refine ⟨out, d_end, rfl, hTD, by dsimp [d_end]; rw [hLS.hQueries]; exact hCQ,
                card_le_two_pow_of_lt fun x hx => ?_, hPost₀⟩
              rcases Finset.mem_union.1 hx with hx1 | hx2
              · exact hLS.hTouched x hx1
              · have := (Finset.mem_Ico.1 hx2).2; unfold Fits at hT1; omega
          | rand dst src =>
              have hT1 : c.time + 1 ≤ T₀ := preTime_of_halts hp₀ hHalts
              let sVal := c.data.regs src
              let cNext (v : Fin (sVal + 1)) := { c with pc := c.pc + 1, data := c.data.set dst v.val, time := c.time + 1 }
              let dNext (v : Fin (sVal + 1)) := { d with pc := d.pc + 1, data := d.data.set (castReg16 dst) v.val, time := d.time + 1 }
              have hStepRaw : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c =
                  ((OracleSpec.query (spec := unifSpec + spec₀) (.inl sVal) : OracleComp (unifSpec + spec₀) (Fin (sVal + 1))) >>=
                    fun v => if Fits w v.val then pure (.next (cNext v)) else pure .fault) := by
                unfold ramStepWithin ramStep; simp only [hp₀, ramInstrPreCost, hT1, ↓reduceIte, bind_assoc, sVal]
                exact congrArg _ (funext fun v => by by_cases hFv : Fits w v.val <;> simp [hFv, hT1, cNext])
              have hFitRand : ∀ v : Fin (sVal + 1), Fits w v.val := fun v => by
                by_contra hNFv; apply hNoFault₀; dsimp [supportAnsAt]
                rw [hStepRaw, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
                rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp [hNFv]⟩
              have hStep₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c =
                  ((OracleSpec.query (spec := unifSpec + spec₀) (.inl sVal) : OracleComp (unifSpec + spec₀) _) >>= fun v => pure (.next (cNext v))) := by
                rw [hStepRaw]; exact congrArg _ (funext fun v => by simp [hFitRand v])
              have hTD : d.time + 1 ≤ T' := by have := hLS.hTime; unfold abortOnceCost at hT'; omega
              have hExecD : ramExec (spec := spec₁) w p' T' d =
                  ((OracleSpec.query (spec := unifSpec + spec₁) (.inl sVal) : OracleComp (unifSpec + spec₁) _) >>=
                    fun v => ramExec (spec := spec₁) w p' T' (dNext v)) := by
                rw [ramExec_step w p' T' d (by omega)]; unfold ramStepWithin ramStep
                rw [hp']; dsimp only [mapInstr]; rw [hLS.hRegs src]
                simp only [ramInstrPreCost, hTD, ↓reduceIte, bind_assoc, pure_bind, sVal]
                exact congrArg _ (funext fun v => by simp [hFitRand v, hTD, dNext])
              have hRun₀Eq : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c =
                  ((OracleSpec.query (spec := unifSpec + spec₀) (.inl sVal) : OracleComp (unifSpec + spec₀) _) >>=
                    fun v => ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₁ (cNext v)) := by
                simp only [ramRunWithin, hStep₀, bind_assoc, pure_bind]
              rw [hRun₀Eq, simulateQ_bind, simulateQ_spec_query] at hCB
              dsimp only [restrictAnsAt] at hCB; simp only [HybCompGuardBudget] at hCB
              have hIHAll : ∀ v : Fin (sVal + 1), _ := fun v => by
                have hstSupp : RAMStep.next (cNext v) ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c) := by
                  rw [hStep₀, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
                have hstAns : RAMStep.next (cNext v) ∈ supportAnsAt (spec := spec₀) bCap₀ (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c) := by
                  dsimp [supportAnsAt]; rw [hStep₀, simulateQ_bind, mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], by simp⟩
                obtain ⟨hNotB', hT3'⟩ := hMetaNext (cNext v) hstSupp
                exact ih fuel₁ (Nat.lt_succ_self fuel₁) (cNext v) (dNext v) B_used B_rem
                  { hpc_eq := by simp [cNext, dNext, hLS.hpc_eq], hNotDispBody := hNotB', hTmp3At9 := hT3',
                    hDataFits := ramDataFits_of_stepWithin hLS.hDataFits hstSupp, hCapInv := hB₀.inv_next hLS.hCapInv hstSupp,
                    hMem := by simp [cNext, dNext, hLS.hMem], hRegs := fun rg => set_castReg16_regs d.data c.data dst rg v.val hLS.hRegs,
                    hQueries := by simp [cNext, dNext, hLS.hQueries], hTime := by have := hLS.hTime; dsimp [cNext, dNext]; omega,
                    hTouched := hLS.hTouched }
                  hBSum (hHalts.2.2.2.2.2 (.next (cNext v)) hstAns) (hCB v)
              refine ⟨fun o ho => ?_, ?_⟩
              · rw [hExecD, simulateQ_bind, simulateQ_spec_query] at ho; dsimp only [restrictAnsAt] at ho
                obtain ⟨v, _, ho'⟩ := (mem_support_bind_iff _ _ _).1 ho; exact (hIHAll v).1 o ho'
              · rw [hExecD, hRun₀Eq, map_bind, map_bind, simulateQ_bind, simulateQ_bind,
                  simulateQ_spec_query, simulateQ_spec_query]; dsimp only [restrictAnsAt]; rw [simulateQ_bind]
                exact (congrArg (· >>= _) (simulateQ_spec_query M.restrictImpl (.inl sVal)).symm).trans
                  (bind_congr fun v => (hIHAll v).2)
  have hMainPerX : ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      RAMPhaseHaltsStepAt spec₁ w p' T' Q₀ (2 ^ w) bHead₁ (fun _ => True)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain (r_A + 16))) (BitCodec.encode x) ∧
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁) (g' x) =
        simulateQ M.restrictImpl (simulateQ (restrictAnsAt (spec := spec₀) bCap₀) (f x)) := by
    intro x hx
    obtain ⟨⟨c₀, hLoad₀, hHalts₀⟩, hEq₀, hCB_f⟩ := hRun₀ x hx
    let bs := BitCodec.encode x; let ws_in := packBits w bs
    have hFitLoad : Fits w bs.length ∧ Fits w (ws_in.length + 1) := by
      unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀ with hF; exact hF
    have hc₀Eq : c₀ = ⟨0, ⟨fun _ => 0, writeWords (fun _ => 0) 0 (bs.length :: ws_in)⟩,
        0, 0, ∅ ∪ Finset.range (ws_in.length + 1)⟩ := by
      unfold ramLoad at hLoad₀; dsimp only [bs, ws_in] at hFitLoad ⊢
      simp only [hFitLoad.1, hFitLoad.2, and_self, ↓reduceIte] at hLoad₀
      exact (Option.some.inj hLoad₀).symm
    let d₀ : RAMCfg (linkRegs rChain (r_A + 16)) :=
      ⟨0, ⟨fun _ => 0, writeWords (fun _ => 0) 0 (bs.length :: ws_in)⟩,
       0, 0, ∅ ∪ Finset.range (ws_in.length + 1)⟩
    have hLoad' : ramLoad w (RAMSnapshot.empty (linkRegs rChain (r_A + 16))) bs = some d₀ := by
      unfold ramLoad; dsimp only [bs, ws_in] at hFitLoad ⊢
      simp only [hFitLoad.1, hFitLoad.2, and_self, ↓reduceIte]; rfl
    have hLS₀ : HybLockstepCfg K 0 c₀ d₀ :=
      { hpc_eq := by simp [hc₀Eq, d₀], hNotDispBody := by rw [hc₀Eq]; dsimp; omega
        hTmp3At9 := by rw [hc₀Eq]; dsimp; omega, hDataFits := ramDataFits_ramLoad (ramDataFits_empty w _) hLoad₀
        hCapInv := (hInitCap₀ c₀ (by simp [hc₀Eq])).1, hMem := by simp [hc₀Eq, d₀]
        hRegs := fun _ => by simp [hc₀Eq, d₀], hQueries := by simp [hc₀Eq, d₀], hTime := by simp [hc₀Eq, d₀]
        hTouched := fun a ha => by
          dsimp [d₀, K] at ha ⊢; simp only [Finset.empty_union, Finset.mem_range] at ha; unfold Fits at hFitLoad; omega }
    have hCB_c₀ : HybCompGuardBudget M isScanned qLenMax (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
        (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ T₀ c₀)) B₀ := by
      have hEval₀ := evalOracleRAM_eq_map_ramRunWithin (spec := spec₀) (p := p₀) (T := T₀) hLoad₀
      unfold eqOnAnsAt at hEq₀; rw [← hEq₀, hEval₀, simulateQ_map] at hCB_f
      exact (hybCompGuardBudget_map_iff M isScanned qLenMax decodeBoolOpt_s _ B₀).1 hCB_f
    obtain ⟨hSuppHead, hSimEqCap⟩ := hLockstep T₀ c₀ d₀ 0 B₀ hLS₀ (by omega) hHalts₀ hCB_c₀
    refine ⟨⟨d₀, hLoad', ?_⟩, ?_⟩
    · rw [← np_ramRunHaltsAt_iff]
      refine Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt_of_supportAnsAt
        spec₁ hNE_head₁ (fun _ _ => trivial) fun o ho => ?_
      dsimp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt] at ho
      rw [ramRunWithin_eq_ramExec w p' T' T' d₀ (by simp [d₀])] at ho
      obtain ⟨out, d_end, rfl, ht, hq, hCard, hDec⟩ := hSuppHead o ho
      exact ⟨out, d_end, rfl, ht, hq, hCard, hDec, trivial⟩
    · dsimp only [g']
      rw [evalOracleRAM_eq_map_ramRunWithin (spec := spec₁) (p := p') (T := T') hLoad',
        ramRunWithin_eq_ramExec w p' T' T' d₀ (by simp [d₀]), hSimEqCap,
        ← evalOracleRAM_eq_map_ramRunWithin (spec := spec₀) (p := p₀) (T := T₀) hLoad₀]
      exact congrArg (simulateQ M.restrictImpl) hEq₀
  exact ⟨⟨2 ^ w, linkRegs rChain (r_A + 16), p', false, hBits', fun x hx => ⟨(hMainPerX x hx).1, rfl⟩⟩,
    fun x hx => (hMainPerX x hx).2⟩

end HybGuardUpgrade

/-! ## §4. Concrete Hybrid Guarded Closer Bridge (`hybGuardCloseAdvSub`) -/

section HybCloserBridges

/-- **Hybrid Guarded `closeAdvSub` (`hybGuardCloseAdvSub`):**
upgrades `BankedChainLinkers.closeAdvSub_prog_at15` on `hybAmbEnv_adv w ℓ Pt W_leaf bChal`
(over `HybS0 w ℓ Pt + W_leaf`) directly to a `TargetRAMWithin` program over `MPrimGA ℓ Pt + W_leaf`
at the headline budget `ansBudgetSum (mprimAnsBudget ℓ) bChal`, preserving syntactic `IsQueryBoundP`
on both `W_leaf` (`q_chal`) and `MPrimGA ℓ Pt` (`q_prim`) and exact `eqOnAnsAt` at
`ansBudgetSum (mprimAllCapBudget ℓ) bChal` against `simulateQ (hybToMPrimAdv w ℓ Pt W_leaf) (...)`. -/
theorem hybGuardCloseAdvSub {Pt : Type} [BitCodec Pt]
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (kind : GuardKind) {ℓ kPt qLenMax B₀ : ℕ}
    {isScanned : (MPrimGA ℓ Pt + W_leaf).Domain → Bool}
    (hSpec : GuardClass0Spec (MPrimGA ℓ Pt + W_leaf)
      (ansBudgetSum (mprimAllCapBudget ℓ) bChal)
      (ansBudgetSum (mprimAnsBudget ℓ) bChal)
      kind ℓ Pt (clsPredTwoSum 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    {Ctx : Type} {n_W nAns_W r_A w slotWords depth : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hLawW : LawfulBitCodec W_leaf.Domain)
    (hNE_cap₀ : ShortAnsNonemptyAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
    (hNE_head₁ : ShortAnsNonemptyAt (MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAnsBudget ℓ) bChal))
    (hSigmaW : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ ansBits : List Bool,
        BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsWLe : ∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W)
    (hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * slotWords)
    (hSlotAns : wordsFor w nAns_W ≤ slotWords)
    (hBufQA : wordsFor w (n_W + nAns_W + 1) ≤ bankSz w)
    (hFitQA : Fits w (n_W + nAns_W + 1))
    (prol : TopPrologue (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      .twoSum clsPredTwoSum Unit Ctx 0 r_A w slotWords depth initP0 false)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) → AdvSubWhere (G := W_leaf) (hybAmbEnv_adv w ℓ Pt W_leaf bChal) bChal n_W
      (fun _ => True) Unit r_A w slotWords (initP0 o) depth)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (q_prim q_chal : ℕ)
    (hFitQPrim : Fits w q_prim) (hFitQChal : Fits w q_chal)
    (hCallersFit : skel.numCallers + prol.numCallers + 1 < 2 ^ 64)
    (hrA : r_A + 4096 < immCapC) (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProgLenSmall : 1120 + 2 * (skel.numCallers + prol.numCallers) + prol.codeLen + skel.codeLen < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (hProlNoChal : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (prol.comp ()))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0)
    (hQBPrim : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => (sub o).comp ()))
      (fun q => liftPred (clsPredTwoSum 0) q = true) q_prim)
    (hGuardB : HybCompGuardBudget (hybTargetMap_adv W_leaf bChal w ℓ G_geom.hw_lo) isScanned qLenMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ()))) B₀) :
    let topCallerID := skel.numCallers + prol.numCallers
    let T_linked := 8 + prol.totalBudget +
      (q_chal * topChalStepCost w topCallerID n_W nAns_W + 10) + B₀ + abortOnceCost w ℓ qLenMax + 16
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      500 * (515 + 2 * topCallerID) + 800 + 1090000
    ∃ g' : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) Bool,
      IsQueryBoundP (g' ()) (fun q => q matches .inr (.inr _)) q_chal ∧
      IsQueryBoundP (g' ()) (fun q => q matches .inr (.inl _)) q_prim ∧
      TargetRAMWithin (MPrimGA ℓ Pt + W_leaf) w 0 (ansBudgetSum (mprimAnsBudget ℓ) bChal)
        T_linked (q_chal + q_prim) D_linked g' ∧
      eqOnAnsAt (spec := MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAllCapBudget ℓ) bChal)
        (g' ())
        (simulateQ (hybToMPrimAdv w ℓ Pt W_leaf)
          (prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ()))) := by
  intro topCallerID T_linked D_linked
  let AE := hybAmbEnv_adv w ℓ Pt W_leaf bChal
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  obtain ⟨_, _, hBits₀, hHalts₀, hEq₀⟩ :=
    closeAdvSub_prog_at15 AE rfl G_geom hd hLawW hNE_cap₀ hSigmaW hAnsWLe
      hSlotQA hSlotAns hBufQA hFitQA prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      q_prim q_chal hFitQPrim hFitQChal hCallersFit (by omega) hProlNoChal hQBPrim
  let hubTailLen := 448 + 2 * (topCallerID + 1)
  let prolPC := 21 + hubTailLen; let subBasePC := prolPC + prol.codeLen
  let topQUpPC := subBasePC + skel.codeLen; let topQRetPC := topQUpPC + 7
  let topHDonePC := topQRetPC + 26; let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++ [topQRetPC]
  let postPrefix :=
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 21 retTargets abortPC ++
    prol.mkCode prolPC (subBasePC + skel.entryOff) 21 abortPC ++
    skel.mkCode subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC ++
    topChalUpCode w slotWords topCallerID abortPC ++
    (dropPrefixPackCode (topSlot28 w slotWords) (topSlot30 w slotWords) topQRetPC ++
      [ .jump (subBasePC + skel.qRetOff) ]) ++
    canonBoolHaltCode w slotWords topHDonePC
  have hpEq : closeAdvSubProg AE.PE.midPrimHubPC prol skel q_prim q_chal =
      constBootHeader w q_prim q_chal 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords) := by
    dsimp only [closeAdvSubProg, postPrefix, topCallerID, hubTailLen, prolPC, subBasePC,
      topQUpPC, topQRetPC, topHDonePC, abortPC, retTargets]; simp only [List.append_assoc]
  have hAbortEq : 8 + queryDispatchLen .twoSum + postPrefix.length = abortPC := by
    have hRetLen : retTargets.length = topCallerID + 1 := by
      simp [retTargets, skel.hRetLen, prol.hRetLen, topCallerID]; omega
    dsimp only [postPrefix, queryDispatchLen]
    simp only [List.length_append, primHubTailCode_length, hRetLen, prol.hCodeLen, skel.hCodeLen,
      topChalUpCode_length, dropPrefixPackCode_length, canonBoolHaltCode_length, List.length_cons, List.length_nil]
    dsimp only [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen, topCallerID]; omega
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  have hTgtGe21 : ∀ t, 21 ≤ t → tgtOK t := fun t ht =>
    ⟨by omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; dsimp [queryDispatchLen]; omega⟩
  have hPCOrd : 21 ≤ prolPC ∧ prolPC ≤ subBasePC ∧ subBasePC ≤ topQUpPC ∧
      topQUpPC ≤ topQRetPC ∧ topQRetPC ≤ topHDonePC ∧ topHDonePC ≤ abortPC := by
    dsimp only [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen]; omega
  have hMidOff := AE.PE.hMidHubOff 21
  have hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (bootPreBody w prolPC) :=
    bootPreBody_progAllowed w prolPC (by dsimp [queryDispatchLen]; omega)
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (postPrefix ++ abortHaltCode w slotWords) :=
    progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      (progAllowed_append (progAllowed_append
        (primHubTailCode_progAllowed (r_A := r_A) hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 21 retTargets abortPC
          ⟨by omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; omega⟩
          (hTgtGe21 _ (by omega)) (fun t ht _ => hTgtGe21 t ht)
          (fun t ht => by
            dsimp [retTargets] at ht
            rcases List.mem_append.1 ht with ht12 | ht3
            · rcases List.mem_append.1 ht12 with ht1 | ht2
              · have := (skel.hRetBounds subBasePC t ht1).1; exact hTgtGe21 t (by omega)
              · have := (prol.hRetBounds prolPC t ht2).1; exact hTgtGe21 t (by omega)
            · simp only [List.mem_singleton] at ht3; subst ht3; exact hTgtGe21 _ (by omega)))
        (prol.hProgAllowed prolPC (subBasePC + skel.entryOff) 21 abortPC
          (hTgtGe21 _ (by omega)) (fun _ _ => hTgtGe21 _ (by omega))
          (hTgtGe21 _ (by omega)) (fun t ht _ => hTgtGe21 t (by omega))))
        (skel.hProgAllowed subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC
          (hTgtGe21 _ (by omega)) (hTgtGe21 _ (by omega)) (hTgtGe21 _ (by omega))
          (hTgtGe21 _ (by omega)) (fun t ht => hTgtGe21 t (by omega)) hTgtGe21))
        (topChalUpCode_progAllowed (r_A := r_A) w slotWords topCallerID abortPC
          (hTgtGe21 _ (by unfold hubLiftInrRawEntryPC; omega)) (hTgtGe21 _ (by omega))))
        (progAllowed_append
          (dropPrefixPackCode_progAllowed _ _ topQRetPC (fun t ht _ => hTgtGe21 t (by omega)))
          (by have hJ := hTgtGe21 (subBasePC + skel.qRetOff) (by omega); simp [ProgAllowed, InstrAllowed, hJ])))
        (canonBoolHaltCode_progAllowed (r_A := r_A) w slotWords topHDonePC (hTgtGe21 _ (by omega))))
        (abortHaltCode_progAllowed w slotWords)
  rw [hpEq] at hBits₀ hHalts₀ hEq₀
  have hUpg := hybGuardProg_upgrade (HybS0 w ℓ Pt + W_leaf) (MPrimGA ℓ Pt + W_leaf)
    (In := Unit) (n_in := 0) (cap0 := q_prim) (cap1 := q_chal) (abortPC := abortPC)
    (T₀ := 8 + prol.totalBudget + (q_chal * topChalStepCost w topCallerID n_W nAns_W + 10))
    (T' := T_linked) (Q₀ := q_chal + q_prim)
    (D₀ := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound + 500 * (515 + 2 * topCallerID) + 800)
    (D' := D_linked) (B₀ := B₀) (preBody := bootPreBody w prolPC) (postPrefix := postPrefix)
    kind .twoSum G_geom (hybTargetMap_adv W_leaf bChal w ℓ G_geom.hw_lo) (fun h => by cases h)
    hSpec hPtEq hkPt hNE_cap₀ hNE_head₁ (Or.inr rfl)
    (modeSpec_twoSum (HybS0 w ℓ Pt) W_leaf hw1) (bootPreBody_length w prolPC) hAbortEq hPreAllow hPostAllow
    hrA hEllFit
    (lt_of_le_of_lt (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen, topCallerID]; omega) hProgLenSmall)
    hAbortFit (fun () => prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ()))
    hBits₀ le_rfl le_rfl (fun () _ => ⟨hHalts₀, hEq₀, hGuardB⟩)
  have hQBInr := hybGuard_isQueryBoundP_twoSum_inr (MPrimGA ℓ Pt) W_leaf (cap0 := q_prim) (cap1 := q_chal)
    (abortPC := abortPC) (T := T_linked) (ℓ := ℓ) (kPt := kPt)
    (preBody := bootPreBody w prolPC) (postBody := postPrefix ++ abortHaltCode w slotWords)
    kind hw1 (bootPreBody_length w prolPC) (by omega) hPreAllow hPostAllow false ()
  have hQBInl := hybGuard_isQueryBoundP_twoSum_inl (MPrimGA ℓ Pt) W_leaf (cap0 := q_prim) (cap1 := q_chal)
    (abortPC := abortPC) (T := T_linked) (ℓ := ℓ) (kPt := kPt)
    (preBody := bootPreBody w prolPC) (postBody := postPrefix ++ abortHaltCode w slotWords)
    kind hw1 (bootPreBody_length w prolPC) (by omega) hPreAllow hPostAllow false ()
  dsimp only at hQBInr hQBInl
  exact ⟨_,
    isQueryBoundP_mono_pred hQBInr (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl,
    isQueryBoundP_mono_pred hQBInl (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl,
    hUpg.1,
    (hUpg.2 () (by simp [BitCodec.encode])).trans (restrictImpl_hybToMPrimAdv W_leaf bChal w ℓ G_geom.hw_lo _).symm⟩

end HybCloserBridges

end

end Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardClose
