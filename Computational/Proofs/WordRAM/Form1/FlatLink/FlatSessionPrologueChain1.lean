/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight, relocTransducer1BitsTight, relocTransducer2BitsTight appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, immCapC, rChain appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import TopPrologue, SubSkel, SubMatchesSkel, Coin1Spec, Coin2Spec, CoinPhaseQSpec, ambCoinEval1, ambCoinEval2 appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import StageInMode appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt, clsPredOne, linkRegs appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import liftPred appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import advQuerySitesAux, advHaltSitesAux appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import HybS0, hybCoinTopEnv, hybS0CapBudget appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile -- proof-setup: allow-public-import RefuseParams, refuseCorrB0Transducer appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard -- proof-setup: allow-public-import GuardKind, GuardClass0Spec, abortOnceCost appear in public signatures
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch
import Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardClose

/-! # Tight Site-Aware Coin-Closer & `refuseCorrB0` Relocation Bounds (`FlatSessionPrologueChain1`) -/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1
open OracleComp OracleSpec
open SessionPrim (sessPrimSpec)
open CryptoVerification.E2E.Abstract (MPrimGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (sessionWireMin)
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMInstr RAMMacros
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot TargetRAMWithin TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec eqOnAnsAt evalOracleRAM natFieldBits ramInstrBits
  ramProgramBits restrictAnsAt wordsFor)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InstrSmallC ProgSmallC bankSz
  constBootHeader_progSmallC embStage extractBoolBitCode_progSmallC hrChain hubBuf1Addr
  hubBuf2Addr immCapC primHubTailCode_progSmallC queryDispatchCode_progSmallC rChain
  ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain sBit sFuel1 sFuel2 sMode stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainLink (RegSmall regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec Coin2Spec CoinPhaseQSpec
  CoinTopEnv SubMatchesSkel SubSkel TopPrologue abortHaltCode abortHaltCode_length
  abortHaltCode_progAllowed abortHaltCode_progSmallC ambCoinEval1 ambCoinEval2 bootPreBody
  bootPreBody_length bootPreBody_progAllowed bootPreBody_progSmallC canonBoolHaltCode
  canonBoolHaltCode_length canonBoolHaltCode_progAllowed canonBoolHaltCode_progSmallC closeCoin1
  closeCoin1Prog closeCoin1ProgBody closeCoin1_prog_at15 closeCoin2 closeCoin2PostBody
  closeCoin2Prog closeCoin2ProgBody closeCoin2_prog_at15 coinPhaseCost coinQCallCode
  coinQCallCode_length coinQCallCode_progAllowed coinQCallCode_progSmallC
  natFieldBits_linkRegs_rChain_le)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere StageInSmall
  loadBoolForStageCode loadBoolForStageCode_length loadBoolForStageCode_progAllowed
  loadBoolForStageCode_progSmallC loadEmptyAtStageBankCode loadEmptyAtStageBankCode_length
  loadEmptyAtStageBankCode_progAllowed loadEmptyAtStageBankCode_progSmallC loadGQAtStageBankCode
  loadGQAtStageBankCode_length loadGQAtStageBankCode_progAllowed
  loadGQAtStageBankCode_progSmallC preExitCode preExitCode_length preExitCode_progAllowed
  preExitCode_progSmallC relocCallDispPC_bounds relocCallUnit_stage_length stageInCodeLen
  stageInCode_length stageUnitLen)
open Computational.Proofs.WordRAM.Link.BankedChainStep (StageInMode stageInCode
  stageInCode_progAllowed stageInCode_progSmallC stageInStepBound)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt ValidCapTarget
  clsPredOne constBootHeader constBootHeader_length fR isProtectedCapReg linkRegs modeSpec_one
  not_isProtectedCapReg_fR queryDispatchCode queryDispatchCode_length queryDispatchLen
  ramInstrBits_ge_six regALen regOne regOutLen regRetIdx regTmp1 regZero)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (binTreeAux liftPred
  natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerCompose (callDispLeaves callInstrLen callOff
  callOff_le_sum compileCallBodyAux compileCallBodyAux_length compileCallHStubsAux_length
  compileCallInstr compileCallQStubsAux_length extractBoolBitCode extractBoolBitCode_length
  extractBoolBitCode_progAllowed primHubTailCode primHubTailCode_length
  primHubTailCode_progAllowed relocCallDispPC relocCallUnit relocCallUnit_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispFuel
  advHaltSitesAux advQuerySitesAux mapCond progAllowed_append)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybCoinTopEnv
  hybS0CapBudget)
open Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase (HybCompGuardBudget
  hybGuard_isQueryBoundP_one hybTargetMap_coin hybToMPrimCoin restrictImpl_hybToMPrimCoin)
open Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardClose (hybGuardProg_upgrade)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (RefuseParams
  deliverLookupCode finProg finProg_length forwardAndExtractCode handleProg handleProg_length
  initProg initProg_length injectParseCode onAcceptSubCode onSendCode refuseCorrB0Transducer
  refuseCorrB0Transducer_descBits_lt)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAllCapBudget)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (GuardClass0Spec GuardKind
  abortOnceCost)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (advHaltSitesAux_len_shift
  advQuerySitesAux_len_shift binTreeAux_instrSum_le_param compileCallHStubsAux_instrSum_le
  compileCallQStubsAux_instrSum_le instrBits_append_le natFieldBits_of_regSmall
  relocPhaseBitsTight relocTransducer1BitsTight relocTransducer2BitsTight)

/-! ## §1. Tight Site-Aware Relocation Bounds for `relocCallUnit` -/

section RelocCallUnitCoinTight
/-- Tight site-aware relocated instruction-bit bound for a single `relocCallUnit` phase. -/
@[expose] def relocPhaseBitsCoinTight {r₀ : ℕ} (p : RAMProgram r₀) : ℕ :=
  ramProgramBits p + 560 * p.length +
    4929 * (advQuerySitesAux 0 p).length + 1409 * (advHaltSitesAux 0 p).length + 506
/-- Tight site-aware relocated bit bound for a 1-stage `OracleRAMTransducer` coin distinguisher. -/
@[expose] def relocTransducer1BitsCoinTight (R : OracleRAMTransducer) : ℕ :=
  relocPhaseBitsCoinTight R.initP + relocPhaseBitsCoinTight R.handleP +
    relocPhaseBitsCoinTight R.finishP
/-- Tight site-aware relocated bit bound for a 2-stage `TwoStageRAMTransducer` coin distinguisher. -/
@[expose] def relocTransducer2BitsCoinTight (R : TwoStageRAMTransducer) : ℕ :=
  relocPhaseBitsCoinTight R.initP + relocPhaseBitsCoinTight R.handlePreP +
    relocPhaseBitsCoinTight R.resumeP + relocPhaseBitsCoinTight R.handlePostP +
    relocPhaseBitsCoinTight R.chDoneP + relocPhaseBitsCoinTight R.finishP
private theorem relocCallUnit_instrSum_le_param {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize basePC qCallPC exitPC faultPC immB pcB endPC : ℕ) (p : RAMProgram r₀)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (hBank : natFieldBits bankBase ≤ immB) (hBankSz : natFieldBits bankSize ≤ immB)
    (hEnd : basePC + (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC
      exitPC faultPC p).length ≤ endPC)
    (hQC : natFieldBits qCallPC ≤ pcB) (hEx : natFieldBits exitPC ≤ pcB)
    (hFl : natFieldBits faultPC ≤ pcB) (hPC : ∀ t < endPC, natFieldBits t ≤ pcB) :
    ((relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤
      (p.map ramInstrBits).sum + max (168 + immB) (52 + pcB) * p.length +
        (617 + 3 * immB + 8 * pcB) * (advQuerySitesAux 0 p).length +
        (233 + immB + 2 * pcB) * (advHaltSitesAux 0 p).length + (114 + pcB) := by
  let qSites := advQuerySitesAux 0 p; let hSites := advHaltSitesAux 0 p
  let qStubsBase := basePC + (p.map callInstrLen).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  let leaves := callDispLeaves (r_A := r_A) emb basePC p qSites
  have hEndE : dispBase + (binTreeAux regRetIdx regTmp1 regOutLen
      (advDispFuel qSites.length) 0 dispBase leaves).length ≤ endPC := by
    simp only [relocCallUnit, List.length_append, compileCallBodyAux_length,
      compileCallQStubsAux_length, compileCallHStubsAux_length] at hEnd
    dsimp only [dispBase, hStubsBase, qStubsBase, qSites, hSites, leaves] at hEnd ⊢; omega
  have hT1 : natFieldBits (regTmp1 (r_R := r_R) (r_A := r_A)).val ≤ 26 :=
    natFieldBits_of_regSmall (regSmall_sys (by decide))
  have hRegB : ∀ i : Fin r₀, natFieldBits (fR (r_A := r_A) (emb i)).val ≤ 26 :=
    fun i => natFieldBits_of_regSmall (hReg i)
  have hSafeT : ∀ t, natFieldBits (if t < p.length then basePC + callOff p t else faultPC) ≤ pcB :=
    fun t => by
      split_ifs with ht
      · have := callOff_le_sum p t
        exact hPC _ (by dsimp only [dispBase, hStubsBase, qStubsBase] at hEndE; omega)
      · exact hFl
  have hIns : ∀ (qOrd hOrd : ℕ) (ins : RAMInstr r₀),
      (∀ a b c d, ins = .query a b c d → qOrd < qSites.length) →
      (∀ a b, ins = .halt a b → hOrd < hSites.length) →
      ((compileCallInstr (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase
        faultPC p qOrd hOrd ins).map ramInstrBits).sum ≤
        ramInstrBits ins + max (168 + immB) (52 + pcB) := fun qOrd hOrd ins hqL hhL => by
    have hGe6 := ramInstrBits_ge_six ins
    cases ins with
    | const d _ => have := hRegB d; simp [compileCallInstr, ramInstrBits] at hGe6 ⊢; omega
    | copy d s | load d s | store d s | rand d s =>
        have := hRegB d; have := hRegB s; simp [compileCallInstr, ramInstrBits] at hGe6 ⊢; omega
    | bin _ d j₁ j₂ =>
        have := hRegB d; have := hRegB j₁; have := hRegB j₂
        simp [compileCallInstr, ramInstrBits] at hGe6 ⊢; omega
    | jump t => have := hSafeT t; simp [compileCallInstr, ramInstrBits] at hGe6 ⊢; omega
    | branch cnd t =>
        have := hSafeT t
        cases cnd with | eq i j | lt i j =>
          have := hRegB i; have := hRegB j; simp [compileCallInstr, mapCond, ramInstrBits] at hGe6 ⊢; omega
    | «macro» => simp [compileCallInstr, ramInstrBits] at hGe6 ⊢; omega
    | query =>
        have := hqL _ _ _ _ rfl
        have := hPC (qStubsBase + 11 * qOrd) (by dsimp only [dispBase, hStubsBase] at hEndE; omega)
        simp [compileCallInstr, ramInstrBits] at hGe6 ⊢; omega
    | halt =>
        have := hhL _ _ rfl
        have := hPC (hStubsBase + 5 * hOrd) (by dsimp only [dispBase] at hEndE; omega)
        simp [compileCallInstr, ramInstrBits] at hGe6 ⊢; omega
  let rec hBody : ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r₀)),
      qOrd + (advQuerySitesAux 0 xs).length ≤ qSites.length →
      hOrd + (advHaltSitesAux 0 xs).length ≤ hSites.length →
      ((compileCallBodyAux (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p
        qOrd hOrd xs).map ramInstrBits).sum ≤
        (xs.map ramInstrBits).sum + max (168 + immB) (52 + pcB) * xs.length + (4 + pcB)
    | _, _, [], _, _ => by simp [compileCallBodyAux, ramInstrBits]; omega
    | qOrd, hOrd, ins :: rest, hqO, hhO => by
        have := advQuerySitesAux_len_shift 1 0 rest; have := advHaltSitesAux_len_shift 1 0 rest
        have hTail := hBody (match ins with | .query _ _ _ _ => qOrd + 1 | _ => qOrd)
          (match ins with | .halt _ _ => hOrd + 1 | _ => hOrd) rest
          (by cases ins <;> simp only [advQuerySitesAux, List.length_cons, Nat.zero_add] at hqO ⊢ <;> omega)
          (by cases ins <;> simp only [advHaltSitesAux, List.length_cons, Nat.zero_add] at hhO ⊢ <;> omega)
        have hI := hIns qOrd hOrd ins
          (fun _ _ _ _ h => by subst h; simp only [advQuerySitesAux, List.length_cons] at hqO; omega)
          (fun _ _ h => by subst h; simp only [advHaltSitesAux, List.length_cons] at hhO; omega)
        simp only [compileCallBodyAux, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.length_cons, Nat.mul_succ]
        cases ins <;> (dsimp only at hTail ⊢; omega)
  have hB := hBody 0 0 p (by simp [qSites]) (by simp [hSites])
  have hQ := compileCallQStubsAux_instrSum_le (r_A := r_A) emb hReg immB pcB bankBase bankSize
    qCallPC endPC hBank hBankSz hQC hPC qStubsBase 0 qSites
    (by dsimp only [dispBase, hStubsBase] at hEndE; omega)
    (by dsimp only [dispBase, hStubsBase] at hEndE; omega)
  have hH := compileCallHStubsAux_instrSum_le (r_A := r_A) emb hReg immB pcB bankBase exitPC
    endPC hBank hEx hPC hStubsBase hSites (by dsimp only [dispBase] at hEndE; omega)
  have hD := binTreeAux_instrSum_le_param regRetIdx regTmp1 regOutLen
    (regSmall_sys (by decide)) (regSmall_sys (by decide)) (regSmall_sys (by decide))
    pcB endPC hPC (advDispFuel qSites.length) 0 dispBase leaves
    (by simp only [leaves, callDispLeaves, List.length_map]; dsimp only [dispBase, hStubsBase, qStubsBase] at hEndE; omega)
    hEndE fun l hl => by
      simp only [leaves, callDispLeaves, List.mem_map] at hl
      rcases hl with ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩
      exact ⟨hReg outLen, hPC _ (by have := callOff_le_sum p (pc + 1); dsimp only [dispBase, hStubsBase, qStubsBase] at hEndE ⊢; omega)⟩
  simp only [relocCallUnit, leaves, callDispLeaves, List.length_map, List.map_append, List.sum_append] at hD ⊢
  have : (470 + 3 * immB + 5 * pcB) * qSites.length + (147 + 3 * pcB) * qSites.length =
      (617 + 3 * immB + 8 * pcB) * qSites.length := by ring
  dsimp only [qSites, hSites, dispBase, hStubsBase, qStubsBase] at hB hQ hH hD this ⊢; omega
private theorem relocCallUnit_instrSum_le_sites_immCapC {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀)
    (hReg : ∀ i : Fin r₀, RegSmall (fR (r_A := r_A) (emb i)) = true)
    (hBank : bankBase < immCapC) (hBankSz : bankSize < immCapC)
    (hEnd : basePC + (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC
      exitPC faultPC p).length < immCapC)
    (hQC : qCallPC < immCapC) (hEx : exitPC < immCapC) (hFl : faultPC < immCapC) :
    ((relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p).map
        ramInstrBits).sum ≤ relocPhaseBitsCoinTight p := by
  let nfb := fun {x : ℕ} (hx : x < immCapC) =>
    le_trans (natFieldBits_le_of_lt_pow hx) (by decide : 2 * 195 + 2 ≤ 392)
  have h1 := relocCallUnit_instrSum_le_param (r_A := r_A) emb bankBase bankSize basePC qCallPC
    exitPC faultPC 392 392 immCapC p hReg (nfb hBank) (nfb hBankSz) (Nat.le_of_lt hEnd)
    (nfb hQC) (nfb hEx) (nfb hFl) (fun _ ht => nfb ht)
  have hSumLe : (p.map ramInstrBits).sum ≤ ramProgramBits p := by unfold ramProgramBits; omega
  rw [show max (168 + 392) (52 + 392) = 560 by decide] at h1
  unfold relocPhaseBitsCoinTight; omega

/-! ## §2. Shared Coin-Closer Bit & Structure Helpers -/

private theorem hSm_500 {r : ℕ} {q : RAMProgram r} {n : ℕ}
    (hq : ProgSmallC q) (hn : q.length ≤ n) : (q.map ramInstrBits).sum ≤ 500 * n :=
  le_trans (ramInstrBits_sum_le_of_progSmallC hq) (Nat.mul_le_mul_left 500 hn)
private theorem coin_bank_immCapC {w slotWords : ℕ} (G_geom : BankGeom w slotWords) (j : Fin 8) :
    hubBuf1Addr w < immCapC ∧ hubBuf2Addr w < immCapC ∧
    stageBank w j < immCapC ∧ stageBank w j + bankSz w < immCapC ∧ bankSz w < immCapC := by
  have hj8 := j.isLt; have hB1 : hubBuf1Addr w < immCapC := G_geom.bank_lt_immCap (by decide)
  have hStgEnd : stageBank w j + bankSz w < immCapC := by
    unfold stageBank; have h1 := G_geom.bank_lt_immCap (by omega : 4 + j.val + 1 ≤ 15)
    rwa [Nat.add_mul, Nat.one_mul] at h1
  exact ⟨hB1, G_geom.bank_lt_immCap (by decide), G_geom.bank_lt_immCap (by omega), hStgEnd,
    lt_of_le_of_lt (by unfold hubBuf1Addr; omega) hB1⟩
private theorem coin_tgtGe14 {r_A w prolPC : ℕ} (t : ℕ) (ht : 14 ≤ t) :
    ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length] t :=
  ⟨by omega, fun s hs => by
    simp only [bootPreBody_length, List.mem_singleton] at hs; dsimp [queryDispatchLen]; omega⟩
private theorem coin_retTargets_prop {ι₀ : Type} {S₀ : OracleSpec ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ} {Ctx : Type} {r_A w slotWords d : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} (skel : SubSkel r_A)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256)
      Ctx 512 r_A w slotWords d initP0 true)
    (subBasePC prolPC : ℕ) (extra : List ℕ) (P : ℕ → Prop)
    (hSub : ∀ t, subBasePC ≤ t → t ≤ subBasePC + skel.codeLen → P t)
    (hProl : ∀ t, prolPC ≤ t → t ≤ prolPC + prol.codeLen → P t) (hEx : ∀ t ∈ extra, P t) :
    ∀ t ∈ skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++ extra, P t := by
  intro t ht
  rcases List.mem_append.1 ht with ht12 | ht3
  · rcases List.mem_append.1 ht12 with ht1 | ht2
    · exact hSub t (skel.hRetBounds subBasePC t ht1).1 (skel.hRetBounds subBasePC t ht1).2
    · exact hProl t (prol.hRetBounds prolPC t ht2).1 (prol.hRetBounds prolPC t ht2).2
  · exact hEx t ht3
set_option quotPrecheck false in
local notation "CoinTargetOut(" Pt ", " ℓ ", " w ", " q_prim ", " T ", " D ", " comp ")" =>
  ∃ g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bool,
    (∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim) ∧
    TargetRAMWithin (MPrimGA ℓ Pt) w sessionWireMin (mprimAnsBudget ℓ) T q_prim D g' ∧
    ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      eqOnAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (g' rc)
        (simulateQ (hybToMPrimCoin w ℓ Pt) (comp rc))

section CoinShared

variable {ιP ι₀ : Type} {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
  [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ} (CE : CoinTopEnv Prim bPrim S₀ bS₀)
  {Ctx : Type} {r_A w slotWords : ℕ} {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} (j : Fin 8)
  (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256)
    Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
  (skel : SubSkel r_A)

private abbrev CoinPA (r_A w p1 : ℕ) (q : RAMProgram (linkRegs rChain r_A)) : Prop :=
  ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
    (ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w p1).length]) q

private abbrev CoinOK (r_A w p1 : ℕ) (q : RAMProgram (linkRegs rChain r_A)) (b : ℕ) : Prop :=
  CoinPA r_A w p1 q ∧ (q.map ramInstrBits).sum ≤ b

private theorem CoinOK.app {p1 b₁ b₂ : ℕ} {q₁ q₂ : RAMProgram (linkRegs rChain r_A)}
    (h₁ : CoinOK r_A w p1 q₁ b₁) (h₂ : CoinOK r_A w p1 q₂ b₂) :
    CoinOK r_A w p1 (q₁ ++ q₂) (b₁ + b₂) :=
  ⟨progAllowed_append h₁.1 h₂.1, instrBits_append_le h₁.2 h₂.2⟩

private theorem CoinOK.mono {p1 b₁ b₂ : ℕ} {q : RAMProgram (linkRegs rChain r_A)}
    (h : CoinOK r_A w p1 q b₁) (hle : b₁ ≤ b₂) : CoinOK r_A w p1 q b₂ :=
  ⟨h.1, h.2.trans hle⟩

private theorem coin_small_ok (r_A w p1 : ℕ) (q : RAMProgram (linkRegs rChain r_A))
    (hA : CoinPA r_A w p1 q) (hS : ProgSmallC q) : CoinOK r_A w p1 q (500 * q.length) :=
  ⟨hA, hSm_500 hS le_rfl⟩

private theorem coin_stageUnit_ok {r₀ : ℕ} (G_geom : BankGeom w slotWords)
    (hr₀ : r₀ ≤ 256) (p1 uPC qPC ePC pMax : ℕ) (p₀ : RAMProgram r₀)
    (h14 : 14 ≤ p1) (hAll : pMax + 15 < immCapC)
    (hBnd : p1 ≤ uPC ∧ p1 ≤ qPC ∧ p1 ≤ ePC ∧ uPC + stageUnitLen r_A j hr₀ p₀ ≤ pMax ∧
      qPC ≤ pMax ∧ ePC ≤ pMax) :
    CoinOK r_A w p1
      (relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) uPC qPC ePC pMax p₀)
      (relocPhaseBitsCoinTight p₀) := by
  rcases hBnd with ⟨_, _, _, hUEnd, hQM, hEM⟩
  have hTgt := coin_tgtGe14 (r_A := r_A) (w := w) (prolPC := p1)
  have hLt : ∀ x, x ≤ pMax → x < immCapC := fun _ hx => lt_of_le_of_lt (by omega) hAll
  have ⟨_, _, hStg, _, hBSz⟩ := coin_bank_immCapC G_geom j
  exact ⟨relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      uPC qPC ePC pMax p₀ (hTgt _ (by omega)) (hTgt _ (by omega)) (hTgt _ (by omega))
      (fun _ ht => hTgt _ (by omega)),
    relocCallUnit_instrSum_le_sites_immCapC (embStage j hr₀) (stageBank w j) (bankSz w)
      uPC qPC ePC pMax p₀ (fun _ => regSmall_fR_chain _) hStg hBSz
      (by rw [relocCallUnit_stage_length]; exact hLt _ hUEnd)
      (hLt _ hQM) (hLt _ hEM) (hLt _ le_rfl)⟩

private theorem coin_qCall3_ok (p1 cBase k : ℕ) (hFit : cBase + k + 3 < 2 ^ 64) :
    CoinOK r_A w p1
      (coinQCallCode (cBase + k) (CE.rawPrimHubPC 14) ++
        coinQCallCode (cBase + (k + 1)) (CE.rawPrimHubPC 14) ++
        coinQCallCode (cBase + (k + 2)) (CE.rawPrimHubPC 14)) (500 * 6) := by
  have h2_64 : 2 ^ 64 ≤ immCapC := by unfold immCapC; decide
  have hRaw := CE.hRawHubOff 14
  have hRawSm : CE.rawPrimHubPC 14 < immCapC := lt_of_lt_of_le (by omega) h2_64
  have mk : ∀ i, i < 3 →
      CoinOK r_A w p1 (coinQCallCode (cBase + (k + i)) (CE.rawPrimHubPC 14)) (500 * 2) := fun i hi =>
    ⟨coinQCallCode_progAllowed _ _ (coin_tgtGe14 _ hRaw.1),
      hSm_500 (coinQCallCode_progSmallC (r_A := r_A) (callerID := cBase + (k + i))
        (lt_of_lt_of_le (by omega) h2_64) hRawSm) (by rw [coinQCallCode_length])⟩
  have h0 : CoinOK r_A w p1 (coinQCallCode (cBase + k) (CE.rawPrimHubPC 14)) (500 * 2) :=
    by simpa using mk 0 (by decide)
  exact (h0.app (mk 1 (by decide))).app (mk 2 (by decide))

private theorem coin_core_ok {q_prim nEx : ℕ} (G_geom : BankGeom w slotWords)
    (p1 p2 p4 p5 pExit pMax : ℕ) (extra : List ℕ)
    (hBnd : 14 ≤ p1 ∧ p1 ≤ p2 ∧ p2 ≤ pMax ∧ p1 ≤ p4 ∧ p1 ≤ p5 ∧ p5 ≤ pMax ∧
      p1 ≤ pExit ∧ pExit ≤ pMax ∧ p1 ≤ pMax ∧ p1 + prol.codeLen ≤ pMax ∧ p4 + skel.codeLen ≤ pMax)
    (hAll : pMax + 15 < immCapC) (hExLen : extra.length = nEx)
    (hCallersFit : skel.numCallers + prol.numCallers + nEx < 2 ^ 64)
    (hExBnd : ∀ t ∈ extra, 14 ≤ t ∧ t ≤ pMax) :
    let cBase := skel.numCallers + prol.numCallers
    let rt := skel.mkRetTargets p4 ++ prol.mkRetTargets p1 ++ extra
    ((constBootHeader (r_R := rChain) (r_A := r_A) w q_prim 0 0 0 ++ bootPreBody w p1 ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen pMax 8).map ramInstrBits).sum ≤
      500 * 14 ∧
    CoinOK r_A w p1 (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 rt pMax)
      (500 * (448 + 2 * (cBase + nEx))) ∧
    CoinOK r_A w p1 (prol.mkCode p1 p2 14 pMax) prol.instrBitsBound ∧
    CoinOK r_A w p1 (skel.mkCode p4 p5 pExit (CE.AE.PE.midPrimHubPC 14) pMax)
      skel.instrBitsBound := by
  intro cBase rt
  rcases hBnd with ⟨h14, h2, h2M, h4, h5, h5M, hExit, hExitM, hMax, h1Len, h4Len⟩
  have h2_64 : 2 ^ 64 ≤ immCapC := by unfold immCapC; decide
  have h14C : 14 + 460 < immCapC := by unfold immCapC; decide
  have ⟨hB1C, hB2C, _, _, _⟩ := coin_bank_immCapC G_geom j
  have hLt : ∀ x, x ≤ pMax → x < immCapC := fun _ hx => lt_of_le_of_lt (by omega) hAll
  have hMid := CE.AE.PE.hMidHubOff 14
  have hMidSm : CE.AE.PE.midPrimHubPC 14 < immCapC := lt_of_lt_of_le (by omega) h2_64
  have hTgt := coin_tgtGe14 (r_A := r_A) (w := w) (prolPC := p1)
  have hRtLen : rt.length = cBase + nEx := by simp [rt, skel.hRetLen, prol.hRetLen, hExLen, cBase]; omega
  have hQDL : queryDispatchLen .one = 6 := rfl
  refine ⟨le_trans (instrBits_append_le (instrBits_append_le
      (hSm_500 (constBootHeader_progSmallC (cap0 := q_prim) (cap1 := 0) (cap2 := 0) (cap3 := 0)
        G_geom.hw_hi) (by rw [constBootHeader_length]))
      (hSm_500 (bootPreBody_progSmallC G_geom.hw_hi (hLt _ (by omega))) (by rw [bootPreBody_length])))
      (hSm_500 (queryDispatchCode_progSmallC (r_R := rChain) (n_q := 2 ^ w - 1) .one
        (regALen (r_R := rChain)) (regOutLen (r_R := rChain)) pMax 8 G_geom.hw_hi
        (regSmall_sys _) (regSmall_sys _) (hLt _ le_rfl) (by unfold immCapC; decide))
        (by rw [queryDispatchCode_length]))) (by omega),
    ⟨primHubTailCode_progAllowed hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 rt pMax
        ⟨by decide, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; omega⟩
        (hTgt _ (by omega)) (fun t ht _ => hTgt t ht)
        (coin_retTargets_prop skel prol p4 p1 extra _ (fun t ht _ => hTgt t (by omega))
          (fun t ht _ => hTgt t (by omega)) fun t ht => hTgt t (hExBnd t ht).1),
      hSm_500 (primHubTailCode_progSmallC hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 rt pMax
        hB1C hB2C (by unfold immCapC; decide) (by unfold immCapC; decide) (hLt _ le_rfl)
        (by rw [hRtLen]; exact hCallersFit)
        (coin_retTargets_prop skel prol p4 p1 extra (· < immCapC)
          (fun _ _ ht => hLt _ (by omega)) (fun _ _ ht => hLt _ (by omega))
          fun t ht => hLt t (hExBnd t ht).2)) (by rw [primHubTailCode_length, hRtLen])⟩,
    ⟨prol.hProgAllowed _ _ 14 _ (hTgt _ (by omega)) (fun _ _ => hTgt _ (Nat.le_add_right 14 _))
        (hTgt _ (by omega)) (fun t ht _ => hTgt t (by omega)),
      prol.hInstrBits p1 p2 14 pMax (lt_of_le_of_lt (by omega) hAll) (hLt _ h2M) h14C (hLt _ le_rfl)⟩,
    ⟨skel.hProgAllowed _ _ _ _ _ (hTgt _ (by omega)) (hTgt _ (by omega))
        (hTgt _ hMid.1) (hTgt _ (by omega)) (fun t ht => hTgt t (by omega))
        (fun t ht => hTgt t (by omega)),
      skel.hInstrBits p4 p5 pExit (CE.AE.PE.midPrimHubPC 14) pMax (lt_of_le_of_lt (by omega) hAll)
        (hLt _ h5M) (hLt _ hExitM) hMidSm (hLt _ le_rfl)⟩⟩

private theorem coin_finish_bits {q_prim p1 pMax B : ℕ}
    {postPrefix : RAMProgram (linkRegs rChain r_A)}
    (hPostLen : 8 + queryDispatchLen .one + postPrefix.length = pMax)
    (hAll : pMax + 15 < immCapC)
    (hHdr : ((constBootHeader (r_R := rChain) (r_A := r_A) w q_prim 0 0 0 ++ bootPreBody w p1 ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen pMax 8).map ramInstrBits).sum ≤ 500 * 14)
    (hPost : CoinOK r_A w p1 (postPrefix ++ abortHaltCode w slotWords) B) :
    CoinPA r_A w p1 (postPrefix ++ abortHaltCode w slotWords) ∧
    ramProgramBits (constBootHeader (r_R := rChain) (r_A := r_A) w q_prim 0 0 0 ++
      bootPreBody w p1 ++ queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen pMax 8 ++
      (postPrefix ++ abortHaltCode w slotWords)) + (BitCodec.encode false).length ≤
      natFieldBits r_A + (500 * 14 + B) + 500 := by
  have hLen : (constBootHeader (r_R := rChain) (r_A := r_A) w q_prim 0 0 0 ++ bootPreBody w p1 ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen pMax 8 ++
      (postPrefix ++ abortHaltCode w slotWords)).length ≤ pMax + 15 := by
    simp only [List.length_append, constBootHeader_length, bootPreBody_length,
      queryDispatchCode_length, abortHaltCode_length]
    have : queryDispatchLen .one = 6 := rfl; omega
  have hNfbReg := natFieldBits_linkRegs_rChain_le r_A
  have hNfbLen : natFieldBits _ ≤ 392 :=
    le_trans (natFieldBits_le_of_lt_pow (k := 195) (lt_of_le_of_lt hLen hAll)) (by decide)
  have hSum := instrBits_append_le hHdr hPost.2
  refine ⟨hPost.1, ?_⟩
  unfold ramProgramBits; change _ + 1 ≤ _; exact Nat.add_le_add_right (by omega) 1

private theorem coin_gadgets_ok (G_geom : BankGeom w slotWords) (inMode : StageInMode)
    (p1 pIn pEnd pMax : ℕ) (h14 : 14 ≤ p1) (hAll : pMax + 15 < immCapC)
    (hIn1 : p1 ≤ pIn) (hInM : pIn + stageInCodeLen w inMode ≤ pMax) (hInSm : StageInSmall w slotWords inMode)
    (hE1 : p1 ≤ pEnd) (hEM : pEnd ≤ pMax) :
    CoinOK r_A w p1 (stageInCode w slotWords j.val (stageBank w j) pIn inMode) (500 * stageInCodeLen w inMode) ∧
    (∀ pc, p1 ≤ pc → pc + 28 ≤ pMax → CoinOK r_A w p1 (loadGQAtStageBankCode w j pc) (500 * 28)) ∧
    (∀ pc, p1 ≤ pc → pc ≤ pMax → CoinOK r_A w p1 (extractBoolBitCode (sBit j) pc) (500 * 5)) ∧
    CoinOK r_A w p1 (loadBoolForStageCode w j) (500 * 4) ∧
    CoinOK r_A w p1 (canonBoolHaltCode w slotWords pEnd) (500 * 8) ∧
    CoinOK r_A w p1 (abortHaltCode w slotWords) (500 * 3) := by
  have ⟨_, _, _, hStgEnd, _⟩ := coin_bank_immCapC G_geom j
  exact ⟨⟨stageInCode_progAllowed w slotWords j.val (stageBank w j) pIn inMode
      (fun _ ht _ => coin_tgtGe14 _ (by omega)),
      hSm_500 (stageInCode_progSmallC G_geom (le_of_lt j.isLt) inMode hStgEnd
        (by rw [stageInCode_length]; omega) (by cases inMode <;> exact hInSm)) (by rw [stageInCode_length])⟩,
    fun pc h1 h2 => ⟨loadGQAtStageBankCode_progAllowed w j pc (fun _ ht _ => coin_tgtGe14 _ (by omega)),
      hSm_500 (loadGQAtStageBankCode_progSmallC j pc G_geom (lt_of_le_of_lt (by omega) hAll))
        (by rw [loadGQAtStageBankCode_length])⟩,
    fun pc h1 h2 => ⟨extractBoolBitCode_progAllowed (sBit j) pc
        (by unfold sBit; rw [not_isProtectedCapReg_fR]; rfl) (coin_tgtGe14 _ (by omega)),
      hSm_500 (extractBoolBitCode_progSmallC (sBit j) pc (regSmall_fR_chain _)
        (lt_of_le_of_lt (by omega) hAll)) (by rw [extractBoolBitCode_length])⟩,
    ⟨loadBoolForStageCode_progAllowed w j,
      hSm_500 (loadBoolForStageCode_progSmallC j G_geom) (by rw [loadBoolForStageCode_length])⟩,
    ⟨canonBoolHaltCode_progAllowed w slotWords pEnd (coin_tgtGe14 _ (by omega)),
      hSm_500 (canonBoolHaltCode_progSmallC G_geom (lt_of_le_of_lt (by omega) hAll))
        (by rw [canonBoolHaltCode_length])⟩,
    ⟨abortHaltCode_progAllowed w slotWords,
      hSm_500 (abortHaltCode_progSmallC G_geom) (by rw [abortHaltCode_length])⟩⟩

private theorem coin_disp_bnds {r₀ : ℕ} (hr₀ : r₀ ≤ 256) {uPC pMax : ℕ} {p₀ : RAMProgram r₀}
    (h14 : 14 ≤ uPC) (hEnd : uPC + stageUnitLen r_A j hr₀ p₀ ≤ pMax) :
    14 ≤ relocCallDispPC uPC p₀ ∧ relocCallDispPC uPC p₀ ≤ pMax := by
  have hb := relocCallDispPC_bounds (r_A := r_A) j hr₀ uPC p₀; exact ⟨by omega, by omega⟩

private theorem coin_dec_gq_ok (G_geom : BankGeom w slotWords) (p1 pTgt pGQ pMax : ℕ)
    (rf : Fin (linkRegs rChain r_A)) (hP : isProtectedCapReg rf = false) (hSm : RegSmall rf = true)
    (h14 : 14 ≤ p1) (hAll : pMax + 15 < immCapC)
    (hT1 : p1 ≤ pTgt) (hTM : pTgt ≤ pMax) (hG1 : p1 ≤ pGQ) (hGM : pGQ + 28 ≤ pMax) :
    CoinOK r_A w p1
      ([.branch (.eq rf regZero) pTgt, .bin .sub rf rf regOne] ++
        loadGQAtStageBankCode w j pGQ) (500 * 30) := by
  have hL : ValidCapTarget 6 (queryDispatchLen .one) [8] pTgt := by
    simpa [bootPreBody_length] using coin_tgtGe14 (r_A := r_A) (w := w) (prolPC := p1) pTgt (by omega)
  have hLt : pTgt < immCapC := lt_of_le_of_lt (by omega) hAll
  have hGQ : CoinOK r_A w p1 (loadGQAtStageBankCode w j pGQ) (500 * 28) :=
    ⟨loadGQAtStageBankCode_progAllowed w j pGQ (fun _ ht _ => coin_tgtGe14 _ (by omega)),
     hSm_500 (loadGQAtStageBankCode_progSmallC j pGQ G_geom (lt_of_le_of_lt (by omega) hAll))
       (by rw [loadGQAtStageBankCode_length])⟩
  exact ((coin_small_ok r_A w p1 [.branch (.eq rf regZero) pTgt, .bin .sub rf rf regOne]
    (by simp [ProgAllowed, InstrAllowed, bootPreBody_length, hP, hL])
    (by simp [ProgSmallC, InstrSmallC, regSmall_sys, hSm, hLt])).app hGQ).mono (by simp)

private abbrev CoinAllowBitsOut (r_A w slotWords q_prim abSlack bitsBound : ℕ)
    (prog : RAMProgram (linkRegs rChain r_A)) : Prop :=
  ∃ (prolPC abortPC : ℕ) (postPrefix : RAMProgram (linkRegs rChain r_A)),
    14 ≤ prolPC ∧ 14 ≤ abortPC ∧ abortPC + abSlack < immCapC ∧
    prog = constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords) ∧
    8 + queryDispatchLen .one + postPrefix.length = abortPC ∧
    CoinPA r_A w prolPC (postPrefix ++ abortHaltCode w slotWords) ∧
    ramProgramBits prog + (BitCodec.encode false).length ≤ bitsBound

private theorem coin1_allow_and_bits (G_geom : BankGeom w slotWords)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256) (inMode : StageInMode)
    (qFuel q_prim margin : ℕ) (hMargin : 540 ≤ margin)
    (hQSm : qFuel < immCapC) (hInSm : StageInSmall w slotWords inMode)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hProgLenSmall : margin + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC) :
    let cBase := skel.numCallers + prol.numCallers
    CoinAllowBitsOut r_A w slotWords q_prim (margin - 525)
      (natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
        relocTransducer1BitsCoinTight R + 500 * stageInCodeLen w inMode +
        500 * (527 + 2 * cBase) + 500)
      (closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim) := by
  intro cBase
  set p1 := 14 + (448 + 2 * (cBase + 3)); set p2 := p1 + prol.codeLen
  set p3 := p2 + 1 + stageInCodeLen w inMode; set p4 := p3 + stageUnitLen r_A j hr₀ R.initP
  set p5 := p4 + skel.codeLen; set p6 := p5 + 30; set p7 := p6 + stageUnitLen r_A j hr₀ R.handleP
  set p8 := p7 + 6; set p9 := p7 + 7; set p10 := p9 + 4
  set p11 := p10 + stageUnitLen r_A j hr₀ R.finishP; set p12 := p11 + 2; set p13 := p12 + 2
  set p14 := p13 + 2; set p15 := p14 + 8
  let ex := [relocCallDispPC p3 R.initP, relocCallDispPC p6 R.handleP, relocCallDispPC p10 R.finishP]
  let rt := skel.mkRetTargets p4 ++ prol.mkRetTargets p1 ++ ex
  let postPrefix :=
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 rt p15 ++
    prol.mkCode p1 p2 14 p15 ++
    ([.const (sFuel1 j) qFuel] ++ stageInCode w slotWords j.val (stageBank w j) (p2 + 1) inMode) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) p3 p11 (p4 + skel.entryOff) p15 R.initP ++
    skel.mkCode p4 p5 p7 (CE.AE.PE.midPrimHubPC 14) p15 ++
    ([.branch (.eq (sFuel1 j) regZero) p8, .bin .sub (sFuel1 j) (sFuel1 j) regOne] ++
      loadGQAtStageBankCode w j (p5 + 2)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) p6 p12 (p4 + skel.qRetOff) p15 R.handleP ++
    (extractBoolBitCode (sBit j) p7 ++ [.jump p9, .const (sBit j) 0]) ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) p10 p13 p14 p15 R.finishP ++
    (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++ coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
      coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14)) ++
    canonBoolHaltCode w slotWords p14
  have hMrg : p15 + (margin - 525) < immCapC := by generalize immCapC = C at hProgLenSmall ⊢; omega
  have hAll : p15 + 15 < immCapC := lt_of_le_of_lt (by omega) hMrg
  have h14 : 14 ≤ p1 := Nat.le_add_right 14 _
  have hRetLen : rt.length = cBase + 3 := by simp [rt, ex, skel.hRetLen, prol.hRetLen, cBase]; omega
  have hpEq : closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim =
      constBootHeader w q_prim 0 0 0 ++ bootPreBody w p1 ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen p15 8 ++
      (postPrefix ++ abortHaltCode w slotWords) := by
    change closeCoin1ProgBody CE j prol skel R hr₀ inMode qFuel q_prim cBase
      p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 rt = _
    unfold closeCoin1ProgBody; dsimp only [postPrefix]; simp only [List.append_assoc]
  have hPostLen : 8 + queryDispatchLen .one + postPrefix.length = p15 := by
    dsimp only [postPrefix, queryDispatchLen]
    simp only [List.length_append, primHubTailCode_length, hRetLen, prol.hCodeLen, stageInCode_length,
      relocCallUnit_stage_length, skel.hCodeLen, loadGQAtStageBankCode_length, extractBoolBitCode_length,
      loadBoolForStageCode_length, coinQCallCode_length, canonBoolHaltCode_length, List.length_cons,
      List.length_nil]; omega
  have hEnt := skel.hEntryOff; have hQR := skel.hQRetOff
  obtain ⟨hHdrB, hHub, hProl, hSkel⟩ :=
    coin_core_ok (q_prim := q_prim) (nEx := 3) CE j prol skel G_geom p1 p2 p4 p5 p7 p15 ex
      (by omega) hAll rfl hCallersFit fun t ht => by
        simp only [ex, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> exact coin_disp_bnds (r_A := r_A) j hr₀ (by omega) (by omega)
  obtain ⟨hStIn, _, hExt, hBool, hCan, hAb⟩ :=
    coin_gadgets_ok j G_geom inMode p1 (p2 + 1) p14 p15 h14 hAll (by omega) (by omega) hInSm (by omega) (by omega)
  have hPost : CoinOK r_A w p1 (postPrefix ++ abortHaltCode w slotWords)
      (prol.instrBitsBound + skel.instrBitsBound + relocTransducer1BitsCoinTight R +
        500 * stageInCodeLen w inMode + 500 * (513 + 2 * cBase)) := by
    have hc1 := (coin_small_ok r_A w p1 [.const (sFuel1 j) qFuel]
      (by simp [ProgAllowed, InstrAllowed, sFuel1, not_isProtectedCapReg_fR])
      (by simp [ProgSmallC, InstrSmallC, sFuel1, regSmall_fR_chain, hQSm])).app hStIn
    have hc2 := coin_dec_gq_ok (r_A := r_A) j G_geom p1 p8 (p5 + 2) p15 (sFuel1 j)
      (not_isProtectedCapReg_fR _) (regSmall_fR_chain _) h14 hAll (by omega) (by omega) (by omega) (by omega)
    have hc3 := (hExt p7 (by omega) (by omega)).app (coin_small_ok r_A w p1 [.jump p9, .const (sBit j) 0]
      (by simp [ProgAllowed, InstrAllowed, bootPreBody_length, sBit, not_isProtectedCapReg_fR,
          show ValidCapTarget 6 (queryDispatchLen .one) [8] p9 by
            simpa [bootPreBody_length] using coin_tgtGe14 (r_A := r_A) (w := w) (prolPC := p1) p9 (by omega)])
      (by simp [ProgSmallC, InstrSmallC, sBit, regSmall_fR_chain, show 0 < immCapC by unfold immCapC; decide,
          lt_of_le_of_lt (show p9 ≤ p15 + 15 by omega) hAll]))
    have mkU := fun u q e p₀ hB => coin_stageUnit_ok (r_A := r_A) j G_geom hr₀ p1 u q e p15 p₀ h14 hAll hB
    exact ((((((((((((hHub.app hProl).app hc1).app
      (mkU p3 p11 (p4 + skel.entryOff) R.initP (by clear * - hEnt; omega))).app hSkel).app hc2).app
      (mkU p6 p12 (p4 + skel.qRetOff) R.handleP (by clear * - hQR; omega))).app hc3).app hBool).app
      (mkU p10 p13 p14 R.finishP (by clear * -; omega))).app
      (coin_qCall3_ok CE p1 cBase 0 (by omega))).app hCan).app hAb).mono
      (by clear * -; simp only [List.length_cons, List.length_nil]; unfold relocTransducer1BitsCoinTight; omega)
  have ⟨hPA, hBits⟩ := coin_finish_bits hPostLen hAll hHdrB hPost
  exact ⟨p1, p15, postPrefix, h14, by omega, hMrg, hpEq, hPostLen, hPA, hpEq ▸ hBits.trans (by omega)⟩

private theorem coin2_allow_and_bits (G_geom : BankGeom w slotWords)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256) (inMode : StageInMode)
    (qFuel₁ qFuel₂ q_prim : ℕ) (hQ1Sm : qFuel₁ < immCapC) (hQ2Sm : qFuel₂ < immCapC)
    (hInSm : StageInSmall w slotWords inMode)
    (hCallersFit : skel.numCallers + prol.numCallers + 6 < 2 ^ 64)
    (hProgLenSmall : 1220 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC) :
    let cBase := skel.numCallers + prol.numCallers
    CoinAllowBitsOut r_A w slotWords q_prim 555
      (natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
        relocTransducer2BitsCoinTight R + 500 * stageInCodeLen w inMode +
        500 * (616 + 2 * cBase) + 500)
      (closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim) := by
  intro cBase
  set p1 := 14 + (448 + 2 * (cBase + 6)); set p2 := p1 + prol.codeLen
  set p3 := p2 + 3 + stageInCodeLen w inMode; set p4 := p3 + stageUnitLen r_A j hr₀ R.initP
  set p5 := p4 + skel.codeLen; set p6 := p5 + 31; set p7 := p6 + stageUnitLen r_A j hr₀ R.handlePreP
  set p8 := p7 + 34; set p9 := p8 + 3; set p10 := p9 + stageUnitLen r_A j hr₀ R.resumeP
  set p11 := p10 + 30; set p12 := p11 + stageUnitLen r_A j hr₀ R.handlePostP
  set p13 := p12 + 7; set p14 := p12 + 9; set p15 := p12 + 10; set p16 := p15 + 4
  set p17 := p16 + stageUnitLen r_A j hr₀ R.chDoneP; set p18 := p17 + 4
  set p19 := p18 + stageUnitLen r_A j hr₀ R.finishP
  set p20 := p19 + 2; set p21 := p20 + 2; set p22 := p21 + 2; set p23 := p22 + 2
  set p24 := p23 + 2; set p25 := p24 + 2; set p26 := p25 + 8
  let ex := [relocCallDispPC p3 R.initP, relocCallDispPC p6 R.handlePreP,
    relocCallDispPC p9 R.resumeP, relocCallDispPC p11 R.handlePostP,
    relocCallDispPC p16 R.chDoneP, relocCallDispPC p18 R.finishP]
  let rt := skel.mkRetTargets p4 ++ prol.mkRetTargets p1 ++ ex
  let postPrefix :=
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 rt p26 ++
    prol.mkCode p1 p2 14 p26 ++
    ([.const (sFuel1 j) qFuel₁, .const (sFuel2 j) qFuel₂, .const (sMode j) 0] ++
      stageInCode w slotWords j.val (stageBank w j) (p2 + 3) inMode) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) p3 p19 (p4 + skel.entryOff) p26 R.initP ++
    skel.mkCode p4 p5 p12 (CE.AE.PE.midPrimHubPC 14) p26 ++
    ([.branch (.eq (sMode j) regOne) p10, .branch (.eq (sFuel1 j) regZero) p14,
      .bin .sub (sFuel1 j) (sFuel1 j) regOne] ++ loadGQAtStageBankCode w j (p5 + 3)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) p6 p20 p7 p26 R.handlePreP ++
    preExitCode w slotWords j p7 (p4 + skel.qRetOff) p8 ++
    ([.const (sMode j) 1] ++ loadEmptyAtStageBankCode w j) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) p9 p21 (p4 + skel.qRetOff) p26 R.resumeP ++
    ([.branch (.eq (sFuel2 j) regZero) p13, .bin .sub (sFuel2 j) (sFuel2 j) regOne] ++
      loadGQAtStageBankCode w j (p10 + 2)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) p11 p22 (p4 + skel.qRetOff) p26 R.handlePostP ++
    (extractBoolBitCode (sBit j) p12 ++
      [.branch (.eq (sMode j) regOne) p17, .jump p15, .const (sBit j) 0, .jump p17, .const (sBit j) 0]) ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) p16 p23 p17 p26 R.chDoneP ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w) p18 p24 p25 p26 R.finishP ++
    ((coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++ coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
      coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14)) ++
     (coinQCallCode (cBase + 3) (CE.rawPrimHubPC 14) ++ coinQCallCode (cBase + 4) (CE.rawPrimHubPC 14) ++
      coinQCallCode (cBase + 5) (CE.rawPrimHubPC 14))) ++
    canonBoolHaltCode w slotWords p25
  have hAbSm : p26 + 555 < immCapC := by generalize immCapC = C at hProgLenSmall ⊢; omega
  have hAll : p26 + 15 < immCapC := lt_of_le_of_lt (by omega) hAbSm
  have h0C : 0 < immCapC := by unfold immCapC; decide
  have h1C : 1 < immCapC := by unfold immCapC; decide
  have hLt : ∀ x, x ≤ p26 → x < immCapC := fun _ hx => lt_of_le_of_lt (by omega) hAll
  have h14 : 14 ≤ p1 := Nat.le_add_right 14 _
  have hRetLen : rt.length = cBase + 6 := by simp [rt, ex, skel.hRetLen, prol.hRetLen, cBase]; omega
  have hpEq : closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim =
      constBootHeader w q_prim 0 0 0 ++ bootPreBody w p1 ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen p26 8 ++
      (postPrefix ++ abortHaltCode w slotWords) := by
    change closeCoin2ProgBody CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim cBase
      p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 rt = _
    unfold closeCoin2ProgBody closeCoin2PostBody; dsimp only [postPrefix]; simp only [List.append_assoc]
  have hPostLen : 8 + queryDispatchLen .one + postPrefix.length = p26 := by
    dsimp only [postPrefix, queryDispatchLen]
    simp only [List.length_append, primHubTailCode_length, hRetLen, prol.hCodeLen, stageInCode_length,
      relocCallUnit_stage_length, skel.hCodeLen, loadGQAtStageBankCode_length, preExitCode_length,
      loadEmptyAtStageBankCode_length, extractBoolBitCode_length, loadBoolForStageCode_length,
      coinQCallCode_length, canonBoolHaltCode_length, List.length_cons, List.length_nil]; omega
  have hEnt := skel.hEntryOff; have hQR := skel.hQRetOff
  have hL : ∀ x, p1 ≤ x → ValidCapTarget 6 (queryDispatchLen .one) [8] x := fun x hx => by
    simpa [bootPreBody_length] using coin_tgtGe14 (r_A := r_A) (w := w) (prolPC := p1) x (by omega)
  obtain ⟨hHdrB, hHub, hProl, hSkel⟩ :=
    coin_core_ok (q_prim := q_prim) (nEx := 6) CE j prol skel G_geom p1 p2 p4 p5 p12 p26 ex
      (by omega) hAll rfl hCallersFit fun t ht => by
        simp only [ex, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact coin_disp_bnds (r_A := r_A) j hr₀ (by omega) (by omega)
  obtain ⟨hStIn, hGQ, hExt, hBool, hCan, hAb⟩ :=
    coin_gadgets_ok j G_geom inMode p1 (p2 + 3) p25 p26 h14 hAll (by omega) (by omega) hInSm (by omega) (by omega)
  have hPost : CoinOK r_A w p1 (postPrefix ++ abortHaltCode w slotWords)
      (prol.instrBitsBound + skel.instrBitsBound + relocTransducer2BitsCoinTight R +
        500 * stageInCodeLen w inMode + 500 * (602 + 2 * cBase)) := by
    have hc1 := (coin_small_ok r_A w p1 [.const (sFuel1 j) qFuel₁, .const (sFuel2 j) qFuel₂, .const (sMode j) 0]
      (by simp [ProgAllowed, InstrAllowed, sFuel1, sFuel2, sMode, not_isProtectedCapReg_fR])
      (by simp [ProgSmallC, InstrSmallC, sFuel1, sFuel2, sMode, regSmall_fR_chain, hQ1Sm, hQ2Sm, h0C])).app hStIn
    have hc2 := (coin_small_ok r_A w p1 [.branch (.eq (sMode j) regOne) p10,
        .branch (.eq (sFuel1 j) regZero) p14, .bin .sub (sFuel1 j) (sFuel1 j) regOne]
      (by simp [ProgAllowed, InstrAllowed, bootPreBody_length, sFuel1, not_isProtectedCapReg_fR,
          hL p10 (by omega), hL p14 (by omega)])
      (by simp [ProgSmallC, InstrSmallC, regSmall_sys, sFuel1, sMode, regSmall_fR_chain,
        hLt p10 (by omega), hLt p14 (by omega)])).app (hGQ (p5 + 3) (by omega) (by omega))
    have hc3 : CoinOK r_A w p1 (preExitCode w slotWords j p7 (p4 + skel.qRetOff) p8) _ :=
      ⟨preExitCode_progAllowed w slotWords j p7 (p4 + skel.qRetOff) p8
        (coin_tgtGe14 _ (by omega)) (coin_tgtGe14 _ (by omega)) (fun _ ht _ => coin_tgtGe14 _ (by omega)),
       hSm_500 (preExitCode_progSmallC j p7 (p4 + skel.qRetOff) p8 G_geom
        (hLt _ (by omega)) (hLt _ (by omega)) (hLt _ (by omega))) (by rw [preExitCode_length])⟩
    have hc4 := (coin_small_ok r_A w p1 [.const (sMode j) 1]
      (by simp [ProgAllowed, InstrAllowed, sMode, not_isProtectedCapReg_fR])
      (by simp [ProgSmallC, InstrSmallC, sMode, regSmall_fR_chain, h1C])).app
      (show CoinOK r_A w p1 (loadEmptyAtStageBankCode w j) (500 * 2) from
        ⟨loadEmptyAtStageBankCode_progAllowed w j,
          hSm_500 (loadEmptyAtStageBankCode_progSmallC j G_geom) (by rw [loadEmptyAtStageBankCode_length])⟩)
    have hc5 := coin_dec_gq_ok (r_A := r_A) j G_geom p1 p13 (p10 + 2) p26 (sFuel2 j)
      (not_isProtectedCapReg_fR _) (regSmall_fR_chain _) h14 hAll (by omega) (by omega) (by omega) (by omega)
    have hc6 := (hExt p12 (by omega) (by omega)).app (coin_small_ok r_A w p1
      [.branch (.eq (sMode j) regOne) p17, .jump p15, .const (sBit j) 0, .jump p17, .const (sBit j) 0]
      (by simp [ProgAllowed, InstrAllowed, bootPreBody_length, sBit, not_isProtectedCapReg_fR,
          hL p17 (by omega), hL p15 (by omega)])
      (by simp [ProgSmallC, InstrSmallC, regSmall_sys, sMode, sBit, regSmall_fR_chain, h0C,
        hLt p17 (by omega), hLt p15 (by omega)]))
    have mkU := fun u q e p₀ hB => coin_stageUnit_ok (r_A := r_A) j G_geom hr₀ p1 u q e p26 p₀ h14 hAll hB
    exact (((((((((((((((((((hHub.app hProl).app hc1).app
      (mkU p3 p19 (p4 + skel.entryOff) R.initP (by clear * - hEnt; omega))).app hSkel).app hc2).app
      (mkU p6 p20 p7 R.handlePreP (by clear * -; omega))).app hc3).app hc4).app
      (mkU p9 p21 (p4 + skel.qRetOff) R.resumeP (by clear * - hQR; omega))).app hc5).app
      (mkU p11 p22 (p4 + skel.qRetOff) R.handlePostP (by clear * - hQR; omega))).app hc6).app hBool).app
      (mkU p16 p23 p17 R.chDoneP (by clear * -; omega))).app hBool).app
      (mkU p18 p24 p25 R.finishP (by clear * -; omega))).app
      ((coin_qCall3_ok CE p1 cBase 0 (by omega)).app (coin_qCall3_ok CE p1 cBase 3 (by omega)))).app hCan).app hAb).mono
      (by clear * -; simp only [List.length_cons, List.length_nil]; unfold relocTransducer2BitsCoinTight; omega)
  have ⟨hPA, hBits⟩ := coin_finish_bits hPostLen hAll hHdrB hPost
  exact ⟨p1, p26, postPrefix, h14, by omega, hAbSm, hpEq, hPostLen, hPA, hpEq ▸ hBits.trans (by omega)⟩

end CoinShared

/-! ## §3. Tight `closeCoin1` & `closeCoin2` Closers -/

section CoinClosers

/-- Tight site-aware description-bit bound for `BankedChainLinkers.closeCoin1Prog`. -/
theorem closeCoin1Prog_bits_tight {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀}
    {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256)
      Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In) (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0)
      CE ansG_in n_in j G_geom R hr₀ ws toIn inMode qFuel
      Q_init Q_step Q_fin Inv)
    (q_prim : ℕ)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hProgLenSmall : 540 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC) :
    let cBase := skel.numCallers + prol.numCallers
    ramProgramBits (closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim) +
        (BitCodec.encode false).length ≤
      natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
        relocTransducer1BitsCoinTight R + 500 * stageInCodeLen w inMode +
        500 * (527 + 2 * cBase) + 500 :=
  (coin1_allow_and_bits CE j prol skel G_geom R hr₀ inMode qFuel q_prim 540 le_rfl
    S.hQFuelSmall S.hInSmall hCallersFit hProgLenSmall).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2

section HybGuardCoinSection

variable {Pt : Type} [BitCodec Pt]
  {ιG ιT : Type} {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  (kind : GuardKind) {ℓ kPt qLenMax B₀ : ℕ} {isScanned : (MPrimGA ℓ Pt).Domain → Bool}
  (hSpec : GuardClass0Spec (MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (mprimAnsBudget ℓ)
    kind ℓ Pt (clsPredOne 0) isScanned)
  (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {Ctx In : Type} {r_A w slotWords : ℕ} {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
  (j : Fin 8) (G_geom : BankGeom w slotWords)
  (hNE_cap₀ : ShortAnsNonemptyAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
  (hNE_head₁ : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
  (prol : TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne
    (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
  (skel : SubSkel r_A)
  (sub : ∀ o : Ctx, AdvSubWhere (G := G_in) (hybCoinTopEnv w ℓ Pt).AE
    ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
  (hProlCaller : prol.callerBase = skel.numCallers)
  (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
  (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
  (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)

include kind hSpec hPtEq hkPt hNE_cap₀ hNE_head₁ hProlCaller hSkelMatch hSubAIn0 hSubTime

set_option quotPrecheck false in
local notation "CoinQBP(" q_prim ", " comp ")" =>
  ∀ rc : BitVec 256 × BitVec 256,
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (comp rc))
      (fun q => liftPred (clsPredOne 0) q = true) q_prim

set_option quotPrecheck false in
local notation "CoinGuardH(" comp ")" =>
  ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
    HybCompGuardBudget (hybTargetMap_coin w ℓ G_geom.hw_lo) isScanned qLenMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (comp rc)) B₀

set_option quotPrecheck false in
local notation "CoinAbortFit" =>
  ∀ o < 15 * bankSz w, Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
    Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8))

omit hProlCaller hSkelMatch hSubAIn0 hSubTime in
private theorem coin_close_wrap {q_prim abSlack T₀ D₀ : ℕ}
    {prog : RAMProgram (linkRegs rChain r_A)}
    {comp : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + HybS0 w ℓ Pt) Bool}
    (hSl : 555 ≤ abSlack) (hrA : r_A + 4096 < immCapC) (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hAbortFit : CoinAbortFit)
    (hMain₀ : ∀ rc : BitVec 256 × BitVec 256,
      MainSecurity.RAMPhaseHaltsStepAt (HybS0 w ℓ Pt) w prog T₀ q_prim (15 * bankSz w)
        (hybS0CapBudget w ℓ) (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode rc) ∧
      eqOnAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)
        (evalOracleRAM (spec := HybS0 w ℓ Pt) w RAMMacros.none prog false T₀ rc) (comp rc))
    (hAllow : CoinAllowBitsOut r_A w slotWords q_prim abSlack D₀ prog)
    (hGuardB : CoinGuardH(comp)) :
    CoinTargetOut(Pt, ℓ, w, q_prim, T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16, D₀ + 1090000, comp) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  obtain ⟨prolPC, abortPC, postPrefix, hGeP, hGeAb, hAbSm, hpEq, hAbortEq, hPostAllow, hBits₀⟩ := hAllow
  have hPreA := bootPreBody_progAllowed (r_A := r_A) (dLen := 6) w prolPC hGeP
  rw [hpEq] at hBits₀
  have hUpg := hybGuardProg_upgrade (HybS0 w ℓ Pt) (MPrimGA ℓ Pt)
    (In := BitVec 256 × BitVec 256) (n_in := sessionWireMin) (cap0 := q_prim) (cap1 := 0)
    (abortPC := abortPC) (T₀ := T₀) (T' := T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16) (Q₀ := q_prim)
    (D₀ := D₀) (D' := D₀ + 1090000) (B₀ := B₀) (preBody := bootPreBody w prolPC)
    (postPrefix := postPrefix) kind .one G_geom (hybTargetMap_coin w ℓ G_geom.hw_lo)
    (fun _ _ => rfl) hSpec hPtEq hkPt hNE_cap₀ hNE_head₁ (Or.inl rfl)
    (modeSpec_one (HybS0 w ℓ Pt) hw1) (bootPreBody_length w prolPC)
    hAbortEq hPreA hPostAllow hrA hEllFit (lt_of_le_of_lt (by omega) hAbSm) hAbortFit comp hBits₀
    le_rfl le_rfl fun rc hrc => by
      have hM := hMain₀ rc; rw [hpEq] at hM; exact ⟨hM.1, hM.2, hGuardB rc hrc⟩
  exact ⟨_, fun rc => hybGuard_isQueryBoundP_one (MPrimGA ℓ Pt) (cap0 := q_prim) (abortPC := abortPC)
      (T := T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16) (ℓ := ℓ) (kPt := kPt)
      (preBody := bootPreBody w prolPC) (postBody := postPrefix ++ abortHaltCode w slotWords)
      kind hw1 (bootPreBody_length w prolPC) hGeAb hPreA hPostAllow false rc,
    hUpg.1, fun rc hrc => (hUpg.2 rc hrc).trans (restrictImpl_hybToMPrimCoin w ℓ G_geom.hw_lo _).symm⟩

/-- Tight Hybrid Guarded `closeCoin1` (`hybGuardCloseCoin1Tight`). -/
theorem hybGuardCloseCoin1Tight (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (sessPrimSpec ℓ Pt) T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In) (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0)
      (hybCoinTopEnv w ℓ Pt) ansG_in n_in j G_geom R hr₀ ws toIn inMode qFuel
      Q_init Q_step Q_fin Inv)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hrA : r_A + 4096 < immCapC) (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProgLenSmall : 1120 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hAbortFit : CoinAbortFit)
    (hQBPrim : CoinQBP(q_prim, fun rc => prol.comp rc >>= fun o =>
      ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
    (hGuardB : CoinGuardH(fun rc => prol.comp rc >>= fun o =>
      ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel)) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 2) R.tInit Q_init
    let cStep := coinPhaseCost w (cBase + 2) R.tStep Q_step
    let cFin := coinPhaseCost w (cBase + 2) R.tFin Q_fin
    let T_linked := 8 + prol.totalBudget +
      (1 + stageInStepBound w inMode + cInit +
        qFuel * (21 * n_in + cStep + 20) + cFin + 35) + B₀ + abortOnceCost w ℓ qLenMax + 16
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      relocTransducer1BitsCoinTight R + 500 * stageInCodeLen w inMode +
      500 * (527 + 2 * cBase) + 500 + 1090000
    CoinTargetOut(Pt, ℓ, w, q_prim, T_linked, D_linked, fun rc => prol.comp rc >>= fun o =>
      ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel) :=
  coin_close_wrap kind hSpec hPtEq hkPt G_geom hNE_cap₀ hNE_head₁ (by decide) hrA hEllFit hAbortFit
    (closeCoin1_prog_at15 (hybCoinTopEnv w ℓ Pt) j G_geom hNE_cap₀ prol skel sub hProlCaller
      hSkelMatch hSubAIn0 hSubTime R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin S q_prim
      hFitQPrim hCallersFit (lt_of_le_of_lt (by omega) hProgLenSmall) hQBPrim).2.2
    (coin1_allow_and_bits (hybCoinTopEnv w ℓ Pt) j prol skel G_geom R hr₀ inMode qFuel q_prim 1120
      (by decide) S.hQFuelSmall S.hInSmall hCallersFit hProgLenSmall) hGuardB

/-- Tight Hybrid Guarded `closeCoin2` (`hybGuardCloseCoin2Tight`). -/
theorem hybGuardCloseCoin2Tight {nAns_in : ℕ} (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (sessPrimSpec ℓ Pt) (sessPrimSpec ℓ Pt) T In Unit Unit Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In) (inMode : StageInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    {InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop} {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) (hybCoinTopEnv w ℓ Pt)
      ansG_in n_in nAns_in j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂
      Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 6 < 2 ^ 64)
    (hrA : r_A + 4096 < immCapC) (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProgLenSmall : 1220 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hAbortFit : CoinAbortFit)
    (hQBPrim : CoinQBP(q_prim, fun rc => prol.comp rc >>= fun o =>
      ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc)
        qFuel₁ qFuel₂))
    (hGuardB : CoinGuardH(fun rc => prol.comp rc >>= fun o =>
      ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc)
        qFuel₁ qFuel₂)) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 5) R.tInit Q_init
    let cPre := coinPhaseCost w (cBase + 5) R.tPre Q_pre
    let cRes := coinPhaseCost w (cBase + 5) R.tRes Q_res
    let cPost := coinPhaseCost w (cBase + 5) R.tPost Q_post
    let cCD := coinPhaseCost w (cBase + 5) R.tCD Q_cd
    let cFin := coinPhaseCost w (cBase + 5) R.tFin Q_fin
    let preStepBudget := 21 * n_in + cPre + 11 * nAns_in + 45
    let postStepBudget := 21 * n_in + cPost + 20
    let T_linked := 8 + prol.totalBudget +
      (3 + stageInStepBound w inMode + cInit + qFuel₁ * preStepBudget + (10 + cRes) +
        qFuel₂ * postStepBudget + 25 + cCD + cFin + 20) + B₀ + abortOnceCost w ℓ qLenMax + 16
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      relocTransducer2BitsCoinTight R + 500 * stageInCodeLen w inMode +
      500 * (616 + 2 * cBase) + 500 + 1090000
    CoinTargetOut(Pt, ℓ, w, q_prim, T_linked, D_linked, fun rc => prol.comp rc >>= fun o =>
      ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc)
        qFuel₁ qFuel₂) :=
  coin_close_wrap kind hSpec hPtEq hkPt G_geom hNE_cap₀ hNE_head₁ le_rfl hrA hEllFit hAbortFit
    (closeCoin2_prog_at15 (hybCoinTopEnv w ℓ Pt) j G_geom hNE_cap₀ prol skel sub hProlCaller
      hSkelMatch hSubAIn0 hSubTime R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post
      Q_cd Q_fin S q_prim hFitQPrim hCallersFit (lt_of_le_of_lt (by omega) hProgLenSmall) hQBPrim).2.2
    (coin2_allow_and_bits (hybCoinTopEnv w ℓ Pt) j prol skel G_geom R hr₀ inMode qFuel₁ qFuel₂ q_prim
      S.hQFuel1Small S.hQFuel2Small S.hInSmall hCallersFit hProgLenSmall) hGuardB

end HybGuardCoinSection

end CoinClosers

/-! ## §4. Tight `refuseCorrB0Transducer` Site-Aware Bound -/

private theorem advQH_append_len {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs ys : List (RAMInstr r₀)),
      (advQuerySitesAux pc (xs ++ ys)).length =
        (advQuerySitesAux pc xs).length + (advQuerySitesAux 0 ys).length ∧
      (advHaltSitesAux pc (xs ++ ys)).length =
        (advHaltSitesAux pc xs).length + (advHaltSitesAux 0 ys).length
  | pc, [], ys => by
      simp [advQuerySitesAux, advHaltSitesAux,
        advQuerySitesAux_len_shift pc 0 ys, advHaltSitesAux_len_shift pc 0 ys]
  | pc, x :: rest, ys => by
      have ⟨ihQ, ihH⟩ := advQH_append_len (pc + 1) rest ys
      cases x <;> simp only [List.cons_append, advQuerySitesAux, advHaltSitesAux, List.length_cons] <;>
        exact ⟨by omega, by omega⟩

/-- Tight relocated bit bound for `refuseCorrB0Transducer M` (`≤ 1,240,000` bits). -/
theorem refuseCorrB0Transducer_relocBitsTight_le {bankSize : ℕ} (M : RefuseParams)
    (hB : M.BoundsOK bankSize) :
    relocTransducer1BitsTight (refuseCorrB0Transducer M) ≤ 1240000 := by
  have hDesc : ramProgramBits (initProg M) + ramProgramBits (handleProg M) +
      ramProgramBits (finProg M) < 2 ^ 20 := by
    have h0 := refuseCorrB0Transducer_descBits_lt M hB
    unfold OracleRAMTransducer.descBits refuseCorrB0Transducer at h0; dsimp only at h0; omega
  have hAppQ := fun {r₀} (xs ys : List (RAMInstr r₀)) => (advQH_append_len 0 xs ys).1
  have hAppH := fun {r₀} (xs ys : List (RAMInstr r₀)) => (advQH_append_len 0 xs ys).2
  have hHdlQH : (advQuerySitesAux 0 (handleProg M)).length = 1 ∧
      (advHaltSitesAux 0 (handleProg M)).length = 1 := by
    unfold handleProg forwardAndExtractCode onSendCode deliverLookupCode injectParseCode
    simp only [hAppQ, hAppH,
      show ∀ pc, (advQuerySitesAux 0 (onAcceptSubCode M pc)).length = 0 from fun _ => rfl,
      show ∀ pc, (advHaltSitesAux 0 (onAcceptSubCode M pc)).length = 0 from fun _ => rfl]
    exact ⟨rfl, rfl⟩
  unfold relocTransducer1BitsTight relocPhaseBitsTight refuseCorrB0Transducer; dsimp only
  rw [initProg_length, handleProg_length, finProg_length, hHdlQH.1, hHdlQH.2,
    show (advQuerySitesAux 0 (initProg M)).length = 0 from rfl,
    show (advHaltSitesAux 0 (initProg M)).length = 1 from rfl,
    show (advQuerySitesAux 0 (finProg M)).length = 0 from rfl,
    show (advHaltSitesAux 0 (finProg M)).length = 1 from rfl]
  omega

end RelocCallUnitCoinTight

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1
