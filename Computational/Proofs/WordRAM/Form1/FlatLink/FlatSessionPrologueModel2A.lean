/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import flatR2QBufOK, flatR2PhaseOK, FlatR2PrimLayout, FlatStepGame0, FlatExitH0 appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import capInrChal appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AllGameQueriesShortWhere appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import HybS0, liftMPrimToHybS0 appear in public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-! # Flat Bank-`0..3` Model Stage-2 Coroutine (`AdvSubWhere`, `depth = 0`) & Semantics (`FlatSessionPrologueModel2`) -/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMData RAMMacros
  RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot ShortAnsAt TwoStageRAMTransducer
  ansBudgetSum decodeOrDefault evalRAMPhase packBits ramCanonQueriesWhere ramLoad
  ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt specAnsAt
  supportAnsAt unpackWords wordsFor)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode CoupPure ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg exec_const fA fR_ne_fA linkRegs packBits_length ramDataFits_ramLoad
  regALen regAOut regAPtr regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage
  regTmp1 regTmp2 regTmp3 regZero sysReg sysReg_ne unpackWords_congr unpackWords_length
  wordsFor_mono wordsFor_succ wordsFor_zero writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure advDispFuel advQuerySitesAux
  unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2_zero relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx isHubSavedReg_fA
  isHubSavedReg_otherCap)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv IsSavedAbove
  bankSz foldSub hrChain hubBuf1Addr hubBuf2Addr isHubSavedReg_of_isSavedAbove
  isSavedAbove_ne_sys_work isSavedMemAbove_not_hub rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB foldSub_bind foldSub_pure
  upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  allGameQueriesShortWhere_bind)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (capInrChal shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybS0CapBudget
  liftMPrimToHybS0 shortAnsAt_hybCoin_inl_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (flatEvalRAMPhase_eq_runWithin
  flatRamLoad_props fsp_abortSub_exec fsp_bank_outEnd_le fsp_bank_outGe fsp_bank_writeWords_mem
  fsp_bank_writeWords_mem_eq fsp_bit0Router_exec fsp_bit0_of_unpack_cons fsp_capDec_succ_exec
  fsp_capDec_zero_exec fsp_copyRetJumpIdx_exec fsp_isSavedAbove0_ne_fA_or_sys
  fsp_isSavedMemAbove0_not_lt4 fsp_isSavedMemAbove0_not_upGQ0 fsp_notMem5_abv fsp_notMem5_cap
  fsp_notMem5_fA fsp_ramRunHaltsFlat_with_qG_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  RAMPhaseHaltsFlat RelocQDispHyp embFlatR2 embFlatR2_injective embFlatR2_ne_sys fcBank2 fcBit2
  fcHybOwner fcHybSaveOut fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatLoadBoolPairCode
  flatLoadBoolPairCode_exec flatLoadBoolPairCode_length flatRShift flatSlot
  flatSlot_end_le_four_bank flatSlot_ge_three_bank isSavedAbove_ne_flatCtrl ramRunHaltsFlat
  ramRunHaltsFlat_counters_le relocCallUnit2A relocCallUnit2A_exec_foldQB relocQNextCfg)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatR2SessBridgeCode
  flatR2SessBridgeCode_exec_mprim flatR2SessBridgeCode_exec_sess flatR2SessRetCode
  flatR2SessRetCode_exec flatR2SessRetCode_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatCfg FlatExitH0
  FlatR2CoreInv FlatR2PrimLayout FlatStepGame0 ParentPres0 R2P2Frame embFlatR2_ne_ctrl
  embFlatR2_ne_hubCaller embFlatR2_ne_s fcSessCap flatCap_ne_ctrl flatCap_ne_hubCaller
  flatCap_ne_sys flatCtrl_ne flatCtrl_ne_s flatCtrl_ne_sys_all flatFA_ne_sys flatR2PhaseOK
  flatR2QBufOK flatSys_ne_tmp1 foldSub_congr_halt fsp_bank2_write2_ok
  ramRunHaltsFlat_with_dataFits)

/-! ## §1. Stage-2 Computation & `foldSub` / `capInrChal` / `liftMPrimToHybS0` Algebra -/

section Stage2CompAndAlgebra

section FoldSubAndShort
variable {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
  [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ}
local notation "resPG" =>
  simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG))
local notation "shortPG" => AllGameQueriesShortWhere Prim G bPrim ansG
/-- Exact `foldSub` bridge for `capInrChal rem X`: absorbs the hardware `SessGA` cap directly into
a state-augmented `stepGameCap` over `σ × ℕ`, returning `K_halt false s` when `rem = 0`. -/
theorem foldSub_capInrChal_eq {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {σ β : Type}
    (simPrim : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a })
    (stepGame : (gq : G.Domain) → σ →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (X : OracleComp (unifSpec + (Prim + G)) Bool) (st : σ) (rem : ℕ) :
    foldSub simPrim stepGame K_halt (resPG (capInrChal rem X)) st =
    foldSub simPrim
      (fun gq ⟨s, r⟩ K => match r with
        | 0 => K_halt false s
        | r' + 1 => stepGame gq s (fun ans s' => K ans (s', r')))
      (fun b ⟨s, _⟩ => K_halt b s)
      (resPG X) (st, rem) := by
  induction X using OracleComp.inductionOn generalizing st rem with
  | pure b => simp only [capInrChal, OracleComp.construct_pure, simulateQ_pure, foldSub_pure]
  | query_bind q mx ih =>
      rcases q with u | (pq | gq)
      · simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt]
        exact bind_congr fun r => ih r st rem
      · simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_apply]
        exact bind_congr fun a => ih a.1 st rem
      · dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind]
        cases rem with
        | zero =>
            simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, restrictAnsAt,
              map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]; rfl
        | succ rem' =>
            simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
              bind_assoc, pure_bind, Function.comp_apply]
            exact congrArg (stepGame gq st)
              (funext fun ans => funext fun st' => ih ans.1 st' rem')
/-- `AllGameQueriesShortWhere` is preserved by `capInrChal`. -/
theorem allGameQueriesShortWhere_capInrChal {n_G : ℕ} {qPred : G.Domain → Prop} {rem : ℕ}
    {X : OracleComp (unifSpec + (Prim + G)) Bool} (h : shortPG n_G qPred X) :
    shortPG n_G qPred (capInrChal rem X) := by
  induction X using OracleComp.inductionOn generalizing rem with
  | pure _ => trivial
  | query_bind q _ ih =>
      rcases q with u | (pq | gq)
      · exact fun r => ih r (h r)
      · exact fun a ha => ih a (h a ha)
      · cases rem with
        | zero => trivial
        | succ _ => exact ⟨h.1, h.2.1, fun a ha => ih a (h.2.2 a ha)⟩
/-- `AllGameQueriesShortWhere` closure under monadic `bind`. -/
theorem allGameQueriesShortWhere_bind {n_G : ℕ} {qPred : G.Domain → Prop} {α β : Type}
    {X : OracleComp (unifSpec + (Prim + G)) α} {K : α → OracleComp (unifSpec + (Prim + G)) β}
    (hX : shortPG n_G qPred X)
    (hK : ∀ a, a ∈ support (resPG X) → shortPG n_G qPred (K a)) :
    shortPG n_G qPred (X >>= K) := by
  induction X using OracleComp.inductionOn with
  | pure a => simp only [pure_bind]; exact hK a (by simp)
  | query_bind q _ ih =>
      dsimp only [AllGameQueriesShortWhere] at hX ⊢
      simp only [bind_assoc, OracleComp.construct_query_bind] at hX ⊢
      have hSupQ : ∀ {q' : (Prim + G).Domain} {a : (Prim + G).Range q'}
          {k : (Prim + G).Range q' → OracleComp (unifSpec + (Prim + G)) α} {x : α},
          ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG) q' a → x ∈ support (resPG (k a)) →
          x ∈ support (resPG (liftM (OracleSpec.query (spec := unifSpec + (Prim + G)) (.inr q')) >>= k)) := by
        intro q' a k x hSh hx; rw [simulateQ_bind, simulateQ_spec_query]
        refine (mem_support_bind_iff _ _ _).2 ⟨a, ?_, hx⟩
        simp only [restrictAnsAt, map_eq_bind_pure_comp]
        exact (mem_support_bind_iff _ _ _).2 ⟨⟨a, hSh⟩, by simp, by simp⟩
      rcases q with u | (pq | gq)
      · exact fun r => ih r (hX r) fun a ha => hK a (by
          rw [simulateQ_bind, simulateQ_spec_query]
          exact (mem_support_bind_iff _ _ _).2 ⟨r, by simp [restrictAnsAt], ha⟩)
      · exact fun a ha => ih a (hX a ha) fun x hx =>
          hK x (hSupQ ((shortAnsAt_sum_inl_iff bPrim ansG pq a).2 ha) hx)
      · exact ⟨hX.1, hX.2.1, fun a ha => ih a (hX.2.2 a ha) fun x hx =>
          hK x (hSupQ ((shortAnsAt_sum_inr_iff bPrim ansG gq a).2 ha) hx)⟩
/-- Extract postcondition of `RAMPhaseHaltsFlat` on any support element of
`simulateQ (restrictAnsAt ...) (evalRAMPhase ...)`. -/
theorem support_evalRAMPhase_of_haltsFlat {w r₀ T₀ Q₀ Sp₀ : ℕ} {p₀ : RAMProgram r₀}
    {memPred : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r₀ → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r₀} {inBits : List Bool}
    (hH : RAMPhaseHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
      memPred post snap inBits) :
    ∀ res, res ∈ support (resPG (evalRAMPhase (spec := Prim + G) w RAMMacros.none p₀ T₀ snap inBits)) →
      ∃ tU qP qG wP, post res.1 res.2 tU qP qG wP := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH
  let rec aux : ∀ (fuel qP0 qG0 wP0 : ℕ) (c : RAMCfg r₀),
      ramRunHaltsFlat (Prim + G) w p₀ T₀ Q₀ Sp₀ (ansBudgetSum bPrim ansG)
        memPred post fuel qP0 qG0 wP0 c →
      ∀ res, res ∈ support (resPG (ramRunWithin (spec := Prim + G) w RAMMacros.none p₀ T₀ fuel c)) →
        ∃ out c' tU qP qG wP, res = some (out, c') ∧ post out ⟨c'.data, c'.touched⟩ tU qP qG wP
    | 0, _, _, _, _, h, _, _ => False.elim h
    | fuel + 1, _, _, _, _, ⟨_, _, _, _, _, hst⟩, res, hMem => by
        unfold ramRunWithin at hMem; rw [simulateQ_bind] at hMem
        rcases (mem_support_bind_iff _ _ _).1 hMem with ⟨st, hSt, hPost⟩
        cases st with
        | fault => exact False.elim (hst .fault hSt)
        | halt out c' =>
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hPost
            exact ⟨out, c', _, _, _, _, hPost, (hst (.halt out c') hSt).2.2.2.2⟩
        | next c' => exact aux fuel _ _ _ c' (hst (.next c') hSt) res hPost
  intro res hMem; unfold evalRAMPhase ramRunPhase at hMem; rw [hLoad, simulateQ_bind] at hMem
  rcases (mem_support_bind_iff _ _ _).1 hMem with ⟨opt, hOpt, hPost⟩
  obtain ⟨out, c', tU, qP, qG, wP, rfl, hP⟩ := aux T₀ 0 0 0 c₀ hRun opt hOpt
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hPost; subst hPost
  exact ⟨tU, qP, qG, wP, hP⟩
end FoldSubAndShort

section SessShort
variable {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
local notation "spMS" => MPrimGA ℓ Pt + SessGA ℓ
local notation "shortMS" => AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ)
/-- Exact `foldSub` bridge for `liftMPrimToHybS0 w ℓ X` whenever `simAmb (.inl ⟨pq⟩)` agrees with
`simMPrim pq` under `shortAnsAt_hybCoin_inl_iff`. -/
theorem foldSub_liftMPrimToHybS0_eq {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {w : ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {ansOut : spec_out.Domain → ℕ} {α σ β : Type}
    (simAmb : (hq : (HybS0 w ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (HybS0 w ℓ Pt).Range hq // ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) hq a })
    (simMPrim : (pq : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a })
    (hSimEq : ∀ pq : (MPrimGA ℓ Pt).Domain,
      simAmb (.inl ⟨pq⟩) =
        (fun a : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } =>
          (⟨a.1, (shortAnsAt_hybCoin_inl_iff (w := w) pq a.1).2 a.2⟩ :
            { a : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) //
              ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) (.inl ⟨pq⟩) a })) <$>
          simMPrim pq)
    (stepGame : (sq : (SessGA ℓ).Domain) → σ →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : α → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (X : OracleComp (unifSpec + spMS) α) (st : σ) :
    foldSub simAmb stepGame K_halt
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansSess))
        (liftMPrimToHybS0 w ℓ X)) st =
    foldSub simMPrim stepGame K_halt
      (simulateQ (restrictAnsAt (spec := spMS) (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) st := by
  induction X using OracleComp.inductionOn generalizing st with
  | pure a => simp only [liftMPrimToHybS0, OracleComp.construct_pure, simulateQ_pure, foldSub_pure]
  | query_bind q mx ih =>
      rcases q with u | (pq | sq)
      · simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt]; exact bind_congr fun r => ih r st
      · simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_apply]
        change (simAmb (.inl ⟨pq⟩) >>= _) = (simMPrim pq >>= _)
        rw [hSimEq, map_eq_bind_pure_comp, bind_assoc]
        exact bind_congr fun a => by simp only [Function.comp_apply, pure_bind]; exact ih a.1 st
      · simp only [liftMPrimToHybS0, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_apply]
        exact congrArg (stepGame sq st) (funext fun ans => funext fun st' => ih ans.1 st')
/-- `AllGameQueriesShortWhere` transfers across `liftMPrimToHybS0`. -/
theorem allGameQueriesShortWhere_liftMPrimToHybS0 {w n_sess : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {α : Type} {X : OracleComp (unifSpec + spMS) α}
    (h : AllGameQueriesShortWhere (MPrimGA ℓ Pt) (SessGA ℓ) (mprimAnsBudget ℓ) ansSess n_sess qPredSess X) :
    AllGameQueriesShortWhere (HybS0 w ℓ Pt) (SessGA ℓ) (hybS0CapBudget (Pt := Pt) w ℓ) ansSess
      n_sess qPredSess (liftMPrimToHybS0 w ℓ X) := by
  induction X using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
      rcases q with u | (pq | sq)
      · exact fun r => ih r (h r)
      · exact fun a ha => ih a (h a ((shortAnsAt_hybCoin_inl_iff (w := w) pq a).1 ha))
      · exact ⟨h.1, h.2.1, fun a ha => ih a (h.2.2 a ha)⟩
/-- Decoding lemma for Stage-2 `flatR2QBufOK Pt ℓ n_sess qPredSess true`. -/
theorem decode_of_flatR2QBufOK_true {n_sess rawLen : ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {bs rem : List Bool} {q : (spMS).Domain}
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hQBuf : flatR2QBufOK Pt ℓ n_sess qPredSess true rawLen bs)
    (hDec : BitCodec.decode (α := (spMS).Domain) bs = some (q, rem)) :
    (∃ pq : (MPrimGA ℓ Pt).Domain, q = .inl pq ∧ bs = false :: BitCodec.encode pq ∧ rem = []) ∨
    (∃ sq : (SessGA ℓ).Domain, q = .inr sq ∧ qPredSess sq ∧ (BitCodec.encode sq).length ≤ n_sess ∧
      rawLen = (BitCodec.encode sq).length + 1 ∧ bs = true :: BitCodec.encode sq ∧ rem = []) := by
  rcases hQBuf with ⟨pq, rfl⟩ | ⟨_, sq, hP, hLen, hRaw, rfl⟩
  · left
    have hD : BitCodec.decode (α := (spMS).Domain) (false :: BitCodec.encode pq) = some (.inl pq, []) := by
      change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map _ = _
      rw [show BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq) = some (pq, []) by
        simpa using hLawMP pq []]; rfl
    rw [show BitCodec.encode (.inl pq : (spMS).Domain) = false :: BitCodec.encode pq from rfl, hD] at hDec
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hDec); exact ⟨pq, rfl, rfl, rfl⟩
  · right
    have hD : BitCodec.decode (α := (spMS).Domain) (true :: BitCodec.encode sq) = some (.inr sq, []) := by
      change (BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode sq)).map _ = _
      rw [show BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode sq) = some (sq, []) by
        simpa using hLawS sq []]; rfl
    rw [show BitCodec.encode (.inr sq : (spMS).Domain) = true :: BitCodec.encode sq from rfl, hD] at hDec
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hDec)
    exact ⟨sq, rfl, hP, hLen, hRaw, rfl, rfl⟩
/-- Unconditional `AllGameQueriesShortWhere` for any non-query step of `ramStepWithin`. -/
theorem allGameQueriesShortWhere_ramStepWithin_nonquery {r w T n_sess : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {p : RAMProgram r} {c : RAMCfg r}
    (hNoQ : ∀ ptr len outR outLen, p[c.pc]? ≠ some (.query ptr len outR outLen)) :
    shortMS ansSess n_sess qPredSess
      (ramStepWithin (spec := spMS) w RAMMacros.none T p c) := by
  unfold ramStepWithin
  cases hp : p[c.pc]? with
  | none => trivial
  | some instr =>
      dsimp only; split_ifs with hPre
      · refine allGameQueriesShortWhere_bind ?_ fun s _ => by
          cases s <;> (dsimp only; try split_ifs) <;> trivial
        unfold ramStep; rw [hp]
        cases instr with
        | query ptr len outR outLen => exact absurd hp (hNoQ ptr len outR outLen)
        | rand _ s =>
            exact allGameQueriesShortWhere_bind
              (show shortMS ansSess n_sess qPredSess
                  (OracleSpec.query (spec := unifSpec + spMS) (.inl (c.data.regs s)))
                from fun _ => trivial)
              (fun _ _ => trivial)
        | «macro» _ _ _ _ _ => simp [RAMMacros.none, AllGameQueriesShortWhere]
        | halt _ _ | const _ _ | bin _ _ _ _ => dsimp only; split_ifs <;> trivial
        | copy _ _ | load _ _ | store _ _ | jump _ => trivial
        | branch cnd _ => cases cnd <;> (dsimp only; split_ifs <;> trivial)
      · trivial
/-- Any `ramRunWithin` with `ramCanonQueriesWhere ... (flatR2QBufOK ... true)` satisfies
`AllGameQueriesShortWhere` for `MPrimGA ℓ Pt + SessGA ℓ`. -/
theorem allGameQueriesShortWhere_of_ramCanon_true {w r₀ T₀ n_sess : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop} {p₀ : RAMProgram r₀}
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain) :
    ∀ (fuel : ℕ) (c₀ : RAMCfg r₀),
      ramCanonQueriesWhere spMS w (flatR2QBufOK Pt ℓ n_sess qPredSess true) p₀ T₀
        (ansBudgetSum (mprimAnsBudget ℓ) ansSess) fuel c₀ →
      shortMS ansSess n_sess qPredSess
        (ramRunWithin (spec := spMS) w RAMMacros.none p₀ T₀ fuel c₀)
  | 0, _, _ => trivial
  | fuel + 1, c₀, hC => by
      have hStepShort : shortMS ansSess n_sess qPredSess
          (ramStepWithin (spec := spMS) w RAMMacros.none T₀ p₀ c₀) := by
        cases hp : p₀[c₀.pc]? with
        | none => unfold ramStepWithin; rw [hp]; trivial
        | some instr =>
            cases instr with
            | query ptr len outR outLen =>
                unfold ramStepWithin; rw [hp]; dsimp only
                split_ifs with hPre
                · refine allGameQueriesShortWhere_bind ?_ fun s _ => by
                    cases s <;> (dsimp only; try split_ifs) <;> trivial
                  unfold ramStep; rw [hp]; dsimp only; dsimp only [MainSecurity.ramInstrPreCost] at hPre
                  split_ifs with hFit
                  · cases hDec : BitCodec.decode (α := (spMS).Domain)
                        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with
                    | none => trivial
                    | some qr =>
                        rcases qr with ⟨q, rem⟩
                        have hQBuf := hC.1; rw [hp] at hQBuf
                        rcases decode_of_flatR2QBufOK_true hLawMP hLawS (hQBuf (by omega)) hDec with
                          ⟨pq, rfl, _, _⟩ | ⟨sq, rfl, hP, hLen, _, _, _⟩
                        · exact allGameQueriesShortWhere_bind
                            (show shortMS ansSess n_sess qPredSess (liftM (OracleSpec.query (spec := spMS) (.inl pq)))
                              from fun _ _ => trivial) (fun _ _ => by split_ifs <;> trivial)
                        · exact allGameQueriesShortWhere_bind
                            (show shortMS ansSess n_sess qPredSess (liftM (OracleSpec.query (spec := spMS) (.inr sq)))
                              from ⟨hP, hLen, fun _ _ => trivial⟩) (fun _ _ => by split_ifs <;> trivial)
                  · trivial
                · trivial
            | _ =>
                exact allGameQueriesShortWhere_ramStepWithin_nonquery
                  (fun _ _ _ _ h => by rw [hp] at h; cases h)
      exact allGameQueriesShortWhere_bind hStepShort fun st hSt => by
        cases st with
        | fault | halt _ _ => trivial
        | next c' => exact allGameQueriesShortWhere_of_ramCanon_true hLawMP hLawS fuel c' (hC.2 (.next c') hSt)
end SessShort

theorem ramStepWithin_nonquery_support {ι₁ ι₂ : Type}
    {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ans₁ : S₁.Domain → ℕ} {ans₂ : S₂.Domain → ℕ}
    (hNoQ : ∀ ptr len outR outLen, p[c.pc]? ≠ some (.query ptr len outR outLen)) :
    ∀ st, st ∈ support (simulateQ (restrictAnsAt (spec := S₂) ans₂) (ramStepWithin (spec := S₂) w RAMMacros.none T p c)) →
      st ∈ support (ramStepWithin (spec := S₁) w RAMMacros.none T p c) ∧
      st ∈ supportAnsAt (spec := S₁) ans₁ (ramStepWithin (spec := S₁) w RAMMacros.none T p c) := by
  intro st hSt; unfold ramStepWithin at hSt ⊢
  cases hp : p[c.pc]? with
  | none =>
      simp only [hp, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hSt
      subst hSt; exact ⟨by simp, by simp [supportAnsAt]⟩
  | some instr =>
      rw [hp] at hSt; dsimp only at hSt ⊢
      split_ifs at hSt ⊢ with hPre
      · rw [simulateQ_bind] at hSt
        rcases (mem_support_bind_iff _ _ _).1 hSt with ⟨st₀, hst₀, hPost⟩
        have hStepEq : st₀ ∈ support (ramStep (spec := S₁) w RAMMacros.none p c) ∧
            st₀ ∈ supportAnsAt (spec := S₁) ans₁ (ramStep (spec := S₁) w RAMMacros.none p c) := by
          unfold ramStep at hst₀ ⊢; unfold supportAnsAt; rw [hp] at hst₀ ⊢
          cases instr with
          | query ptr len outR outLen => exact absurd hp (hNoQ ptr len outR outLen)
          | rand _ _ =>
              rw [simulateQ_bind] at hst₀
              rcases (mem_support_bind_iff _ _ _).1 hst₀ with ⟨v, _, hv⟩
              simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
              refine ⟨(mem_support_bind_iff _ _ _).2 ⟨v, by simp, by simp [hv]⟩, ?_⟩
              rw [simulateQ_bind]
              exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp [restrictAnsAt], by simp [hv]⟩
          | _ =>
              dsimp only [RAMMacros.none] at hst₀ ⊢; try split_ifs at hst₀ ⊢
              all_goals
                (simp only [pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst₀ ⊢;
                 exact ⟨hst₀, hst₀⟩)
        refine ⟨(mem_support_bind_iff _ _ _).2 ⟨st₀, hStepEq.1, by
          cases st₀ <;> (dsimp only at hPost ⊢; try split_ifs at hPost ⊢) <;>
            (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hPost ⊢; exact hPost)⟩, ?_⟩
        unfold supportAnsAt at hStepEq ⊢; rw [simulateQ_bind]
        refine (mem_support_bind_iff _ _ _).2 ⟨st₀, hStepEq.2, ?_⟩
        cases st₀ <;> (dsimp only at hPost ⊢; try split_ifs at hPost ⊢) <;>
          (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hPost ⊢; exact hPost)
      · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hSt
        subst hSt; exact ⟨by simp, by simp [supportAnsAt]⟩

end Stage2CompAndAlgebra

/-! ## §3. Stage-2 Execution Engine (`FlatR2Stage2Env`, `flatR2Phase2_exec_gen`, `flatR2Finish_exec_gen`) -/

section ModelStage2Exec

private theorem notMem_sessBridge_cap {r_A : ℕ} (cls : Fin 4) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ∉
      ([fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, regOutPtr, regOutLen, regStage,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
  simp [List.mem_cons, fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, flatCap_ne_ctrl, flatCap_ne_sys]

private theorem notMem_sessBridge_fA {r_A : ℕ} (k : Fin (flatRShift + r_A))
    (h1 : fA (r_R := rChain) k ≠ fcR2SaveRet) (h2 : fA (r_R := rChain) k ≠ fcR2SaveOut)
    (h3 : fA (r_R := rChain) k ≠ fcR2SaveQLen) :
    fA (r_R := rChain) k ∉
      ([fcR2SaveRet, fcR2SaveOut, fcR2SaveQLen, regOutPtr, regOutLen, regStage,
        regSrcB, regPaused, regCur, regTmp1, regTmp2, regTmp3] : List _) := by
  simp [List.mem_cons, h1, h2, h3, flatFA_ne_sys]

private theorem notMem_sessRet_cap {r_A : ℕ} (cls : Fin 4) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ∉
      ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
        regCur, regTmp1, regTmp2, regTmp3] : List _) := by
  simp [List.mem_cons, flatCap_ne_sys]

private theorem notMem_sessRet_fA {r_A : ℕ} (k : Fin (flatRShift + r_A)) :
    fA (r_R := rChain) k ∉
      ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
        regCur, regTmp1, regTmp2, regTmp3] : List _) := by
  simp [List.mem_cons, flatFA_ne_sys]

private theorem r2s2_mem_bounds {w slotWords a : ℕ} (G_geom : BankGeom w slotWords)
    (ha : a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 1) ∨
      (flatSlot w slotWords 2 ≤ a ∧ a < 4 * bankSz w)) :
    (a < 2 * bankSz w ∨ 3 * bankSz w ≤ a) ∧ a < 4 * bankSz w := by
  have := flatSlot_ge_three_bank w slotWords 2
  have := flatSlot_end_le_four_bank G_geom (s := 1) (by decide)
  rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

/-- Shared environment for Stage-2 `R₂` execution (`resumeP`, `handlePostP`, `finishP`),
unifying Model (`PL.hasOwner = false`) and CLI (`PL.hasOwner = true`). -/
structure FlatR2Stage2Env
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
    {ℓ r_A w slotWords maxTime abortPC dPC faultPC qUpPC hDonePC Q_P_tot : ℕ}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {n_sess nAns_sess wPCap : ℕ} {extraRets : List ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (G_geom : BankGeom w slotWords)
    (R : TwoStageRAMTransducer) (hr₂ : R.r ≤ 256)
    (abortSubPC sessRouterPC sessBridgePC qRetPC : ℕ)
    (dispPCs : List ℕ)
    (dispBound primStepCost sessStepCost : ℕ)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop)
    (stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β) where
  hMode : ModeSpec mode spec_out w clsP
  hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain
  hLawSess : LawfulBitCodec (SessGA ℓ).Domain
  hShortNEMPrim : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
  hShortNESess : ShortAnsNonemptyAt (SessGA ℓ) ansSess
  hSlotSess : wordsFor w (n_sess + 1) ≤ slotWords
  hFitSess : Fits w (n_sess + nAns_sess + 1)
  hAnsSessLe : ∀ sq : (SessGA ℓ).Domain, qPredSess sq →
    (BitCodec.encode sq).length ≤ n_sess → ansSess sq ≤ nAns_sess
  hMPrimFit : ∀ (pq : (MPrimGA ℓ Pt).Domain),
    let qLen := (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length
    wordsFor w qLen ≤ wPCap →
    Fits w (w + qLen) ∧ 1 + wordsFor w qLen ≤ bankSz w ∧
    ∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w
  PL : FlatR2PrimLayout HE.isCoin w dPC mode 0 dispPCs faultPC p
  hBridgeEq : sessRouterPC + 5 = sessBridgePC
  hCallerFit : Fits w (1 + extraRets.length)
  H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
    ([PL.primCallPC + 1 + 34] ++ extraRets) faultPC p
  hProgAbort : ProgAt p abortSubPC [.const regAPtr (2 * bankSz w), .const regALen 0, .jump hDonePC]
  hProgRouter : ProgAt p sessRouterPC
    [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
     .branch (.eq regTmp1 regZero) sessBridgePC,
     .branch (.eq fcSessCap regZero) abortSubPC,
     .bin .sub fcSessCap fcSessCap regOne]
  hProgBridge : ProgAt p sessBridgePC (flatR2SessBridgeCode w slotWords sessBridgePC PL.entryPC qUpPC)
  hProgQRet : ProgAt p qRetPC
    (flatR2SessRetCode w slotWords qRetPC ++ [.copy regRetIdx fcR2SaveRet, .jump PL.r2DispIdxPC])
  hPrimCostGe : 102 + 2 * dispBound ≤ primStepCost
  hSessCostGe : 120 + 54 * n_sess + 21 * nAns_sess + 2 * dispBound ≤ sessStepCost
  hParentPres : ParentPres0 w slotWords parentInv
  hStepGame : FlatStepGame0 ansSess ansOut clsP n_sess qPredSess r_A w slotWords maxTime
    qRetPC qUpPC 0 Q_P_tot p Rel_final parentReserve parentInv stepGame
  hExitH : FlatExitH0 ansOut clsP r_A w maxTime hDonePC Q_P_tot p Rel_final parentReserve
    parentInv K_halt

section R2Stage2Runners

variable {ιOut : Type} {spec_out : OracleSpec ιOut}
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
  {ℓ r_A w slotWords maxTime abortPC dPC faultPC qUpPC hDonePC Q_P_tot : ℕ}
  {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
  {n_sess nAns_sess wPCap : ℕ} {extraRets : List ℕ}
  {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
  {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
  {G_geom : BankGeom w slotWords}
  {R : TwoStageRAMTransducer} {hr₂ : R.r ≤ 256}
  {abortSubPC sessRouterPC sessBridgePC qRetPC : ℕ}
  {dispPCs : List ℕ} {dispBound primStepCost sessStepCost : ℕ}
  {Rel_final : Option (List Bool × FlatCfg r_A) → β → Prop}
  {parentReserve : σ_ext → ℕ} {parentInv : σ_ext → FlatCfg r_A → Prop}
  {stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
    (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)}
  {K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β}

local notation "S2E" =>
  FlatR2Stage2Env (Q_P_tot := Q_P_tot) (ansSess := ansSess) (qPredSess := qPredSess)
    (n_sess := n_sess) (nAns_sess := nAns_sess) (wPCap := wPCap) (extraRets := extraRets)
    (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
    (maxTime := maxTime) (p := p) HE G_geom R hr₂ abortSubPC sessRouterPC sessBridgePC qRetPC
    dispPCs dispBound primStepCost sessStepCost Rel_final parentReserve parentInv stepGame K_halt
local notation "cQB" => CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final
local notation "execOut " c:max =>
  simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c)
local notation "spMS" => MPrimGA ℓ Pt + SessGA ℓ
local notation "bdMS" => ansBudgetSum (mprimAnsBudget ℓ) ansSess

/-- Shared 3-instruction `abortSubPC` exit helper. -/
theorem FlatR2Stage2Env.execAbort (E : S2E)
    {st : σ_ext} {cap0 cap1 : ℕ} {c : FlatCfg r_A}
    (hG : GlobalStateInv w c) (hPar : parentInv st c) (hpc : c.pc = abortSubPC)
    (hC0 : c.data.regs (capReg 0) = cap0) (hC1 : c.data.regs (capReg 1) = cap1)
    (hTime : c.time + parentReserve st + 3 ≤ maxTime) :
    cQB cap0 cap1 (execOut c) (K_halt false st) := by
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  obtain ⟨c_done, hsAb, hGDone, hpcDone, hAPD, hALD, hMemD, _, _, htD, hFrD⟩ :=
    fsp_abortSub_exec (spec := spec_out) (maxTime := maxTime) E.hProgAbort (by unfold Fits; omega)
      c hG hpc (by omega)
  rw [hsAb]
  have hParDone : parentInv st c_done := E.hParentPres hPar
    (fun rg hAbv => by obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrD rg hS.1 hS.2.1)
    (fun _ _ => by rw [hMemD])
  exact E.hExitH false st cap0 cap1 0 c_done hGDone hParDone
    ((hFrD (capReg 0) (flatCap_ne_sys 0 10) (flatCap_ne_sys 0 11)).trans hC0)
    ((hFrD (capReg 1) (flatCap_ne_sys 1 10) (flatCap_ne_sys 1 11)).trans hC1)
    hpcDone (by rw [hAPD, hALD, wordsFor_zero]; unfold Fits; omega)
    (fun x hx => by rw [hAPD, hALD, wordsFor_zero, Nat.add_zero] at hx; simp at hx)
    (by rw [hALD]; simp [unpackWords, wordsFor_zero]; rfl) (by omega) (Nat.zero_le _)

private abbrev R2S2Inv (phIdx tRem qPRem wPRem tReserve sessRem₀ : ℕ) (c_in : FlatCfg r_A) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (σ_ext × ℕ) → FlatCfg r_A → Prop :=
  fun tU qP _ wP cap0' cap1' ⟨st, sessRem⟩ c_L =>
    FlatR2CoreInv w r_A phIdx cap0' cap1' c_L ∧ parentInv st c_L ∧
    c_L.data.regs fcSessCap = sessRem ∧ sessRem ≤ sessRem₀ ∧ R2P2Frame hr₂ c_in c_L ∧
    (∀ a, (a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 1) ∨
        (flatSlot w slotWords 2 ≤ a ∧ a < 4 * bankSz w)) → c_L.data.mem a = c_in.data.mem a) ∧
    c_L.time + 2 * tRem + primStepCost * qPRem + sessStepCost * sessRem + 12 * wPRem +
      tReserve + parentReserve st + 25 ≤ maxTime + 2 * tU + primStepCost * qP + 12 * wP

local notation "S2Inv" =>
  R2S2Inv (w := w) (slotWords := slotWords) (R := R) (hr₂ := hr₂) (primStepCost := primStepCost)
    (sessStepCost := sessStepCost) (maxTime := maxTime) (parentReserve := parentReserve)
    (parentInv := parentInv)

private theorem r2s2_writeSlot1_out {w slotWords a : ℕ} {bs : List Bool}
    (G_geom : BankGeom w slotWords) (hW : wordsFor w bs.length ≤ slotWords)
    (ha : a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 1) ∨
      (flatSlot w slotWords 2 ≤ a ∧ a < 4 * bankSz w)) :
    a < flatSlot w slotWords 1 ∨ flatSlot w slotWords 1 + (packBits w bs).length ≤ a := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  rw [packBits_length hw0]
  have h12 : flatSlot w slotWords 1 + slotWords = flatSlot w slotWords 2 := by unfold flatSlot; omega
  rcases ha with h | ⟨_, h⟩ | ⟨h, _⟩
  · left; have := flatSlot_ge_three_bank w slotWords 1; omega
  · left; exact h
  · right; omega

private theorem FlatR2Stage2Env.exec_router_bit0 (E : S2E)
    {c_q : FlatCfg r_A} {b0 : Bool} {tail : List Bool}
    (hG : GlobalStateInv w c_q) (hpc : c_q.pc = sessRouterPC)
    (hAPEnd : c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ 2 * bankSz w + bankSz w)
    (hUnp : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = b0 :: tail)
    (hTime : c_q.time + 3 ≤ maxTime) :
    c_q.data.regs regAPtr < 15 * bankSz w ∧
    ∃ s3 : FlatCfg r_A,
      ramExec (spec := spec_out) w p maxTime c_q = ramExec w p maxTime s3 ∧
      GlobalStateInv w s3 ∧ s3.pc = (if b0 then sessRouterPC + 3 else sessBridgePC) ∧
      s3.time = c_q.time + 3 ∧ s3.data.mem = c_q.data.mem ∧
      ∀ rg, rg ≠ regTmp1 → s3.data.regs rg = c_q.data.regs rg := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have h1 : 1 ≤ wordsFor w (c_q.data.regs regALen) := by
    have hL := unpackWords_length hw0 c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)
    rw [hUnp, List.length_cons] at hL; rw [← hL, wordsFor_succ hw0]; exact Nat.succ_pos _
  have hAPtrLt : c_q.data.regs regAPtr < 15 * bankSz w := by omega
  obtain ⟨s3, eR, hGs3, hpcS3, htS3, hmemS3, _, _, hFrS3⟩ :=
    fsp_bit0Router_exec (spec := spec_out) (maxTime := maxTime) (by omega)
      (by simpa using E.hProgRouter 0 (by simp)) (E.hProgRouter 1 (by simp))
      (E.hProgRouter 2 (by simp)) c_q hG hpc b0 (fsp_bit0_of_unpack_cons hw0 hUnp) hAPtrLt hTime
  exact ⟨hAPtrLt, s3, eR, hGs3, hpcS3, htS3, hmemS3, hFrS3⟩

private theorem FlatR2Stage2Env.exec_queryGame (E : S2E)
    {phIdx unitPC T₀ tRem qPRem wPRem tReserve sessRem₀ : ℕ}
    {hPhLt : phIdx < dispPCs.length} (hPhLe3 : phIdx < 3) {p₀ : RAMProgram R.r}
    (hDispAt : dispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (hDispLe : advDispFuel (advQuerySitesAux 0 p₀).length ≤ dispBound)
    {post₀ : List Bool → RAMSnapshot R.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB4 : ∀ o sn tU qP' qG' wP', (post₀ o sn tU qP' qG' wP' ∧ RAMDataFits w sn.data) ∧
      qG' ≤ T₀ → tU ≤ tRem ∧ qP' ≤ qPRem ∧ qG' ≤ T₀ ∧ wP' ≤ wPRem)
    (hCapFit : Fits w sessRem₀) {c_in : FlatCfg r_A}
    (tU qP qG wP cap0' cap1' : ℕ) (stP : σ_ext) (sessRem : ℕ) (c₀ : RAMCfg R.r) (c_q : FlatCfg r_A)
    (ptr len outR outLen : Fin R.r) (k : ℕ) (sq : (SessGA ℓ).Domain) (rem : List Bool)
    (K_after : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → (σ_ext × ℕ) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hFitsC0 : RAMDataFits w c₀.data) (hC0t : c₀.time = tU)
    (hDec : BitCodec.decode (α := (spMS).Domain)
      (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (.inr sq, rem))
    (hQBuf : flatR2QBufOK Pt ℓ n_sess qPredSess true (c₀.data.regs len)
      (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)))
    (hAnsAll : ∀ ans : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a },
      have bits := BitCodec.encode (⟨.inr sq, ans.1⟩ : Σ q', (spMS).Range q')
      have ws := packBits w bits
      c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ ∧ Fits w bits.length ∧
      (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSz w) ∧
      ∃ f', ramRunHaltsFlat spMS w p₀ T₀ T₀ (bankSz w) bdMS (fun s => ∀ x ∈ s, x < bankSz w)
        (fun o sn t qP' qG' wP' => (post₀ o sn t qP' qG' wP' ∧ RAMDataFits w sn.data) ∧ qG' ≤ T₀)
        f' qP (qG + 1) wP (relocQNextCfg w c₀ ptr len outR outLen bits))
    (hpcQ : c_q.pc = sessRouterPC) (hALQ : c_q.data.regs regALen = c₀.data.regs len)
    (_hAPGe : 2 * bankSz w ≤ c_q.data.regs regAPtr)
    (hAPEnd : c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ 2 * bankSz w + bankSz w)
    (hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
      unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len))
    (hAOQ : c_q.data.regs regAOut =
      if c₀.data.regs outR < bankSz w then 2 * bankSz w + c₀.data.regs outR else 2 * bankSz w)
    (hRTQ : c_q.data.regs regRetIdx = k)
    (hRegsQ : ∀ i : Fin R.r, c_q.data.regs (embFlatR2 hr₂ i) = c₀.data.regs i)
    (hMemQ : ∀ u < bankSz w, c_q.data.mem (2 * bankSz w + u) = c₀.data.mem u)
    (hPre : ∃ c_pre : FlatCfg r_A,
      S2Inv phIdx tRem qPRem wPRem tReserve sessRem₀ c_in
        tU qP qG wP cap0' cap1' (stP, sessRem) c_pre ∧
      c_q.time ≤ c_pre.time + 11 ∧ c_q.queries = c_pre.queries ∧
      c_q.touched = c_pre.touched ∧ c_q.data.mem = c_pre.data.mem ∧
      ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
        c_q.data.regs rg = c_pre.data.regs rg)
    (hKAfter : ∀ (ans : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a })
      (st' : σ_ext × ℕ) (cap0'' cap1'' : ℕ) (c_d : FlatCfg r_A),
      have bits := BitCodec.encode (⟨.inr sq, ans.1⟩ : Σ q', (spMS).Range q')
      have dt := 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
      RelocQDispHyp (embFlatR2 hr₂) (2 * bankSz w) (bankSz w) unitPC w maxTime p₀ c₀ outR outLen
        k bits c_d (S2Inv phIdx tRem qPRem wPRem tReserve sessRem₀ c_in
          (tU + dt) qP (qG + 1) wP cap0'' cap1'' st')
        (cQB cap0'' cap1'' (execOut c_d) (K_after ans st'))) :
    cQB cap0' cap1' (execOut c_q)
      (match sessRem with
        | 0 => K_halt false stP
        | r' + 1 => stepGame sq stP (fun ans s' => K_after ans (s', r'))) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hNE := shortAnsNonemptyAt_sum E.hShortNEMPrim E.hShortNESess
  obtain ⟨hPQRetBody, hPQRetTail⟩ := ProgAt.split_append E.hProgQRet
  obtain ⟨c_pre, ⟨hCore, hPar, hSC, hSCLe, hFrFA, hMem0, hT⟩, htQ, _, htcQ, hmemQ, hFrQ⟩ := hPre
  obtain ⟨hPredSQ, hSQLenLe, hRawLenEq, hUnpSQ0⟩ :
      qPredSess sq ∧ (BitCodec.encode sq).length ≤ n_sess ∧
        c₀.data.regs len = (BitCodec.encode sq).length + 1 ∧
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) = true :: BitCodec.encode sq := by
    rcases decode_of_flatR2QBufOK_true E.hLawMPrim E.hLawSess hQBuf hDec with
      ⟨_, hEq, _, _⟩ | ⟨sq', hEq, hP, hL, hR, hBs, _⟩
    · cases hEq
    · cases hEq; exact ⟨hP, hL, hR, hBs⟩
  have hUnpSQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
      true :: BitCodec.encode sq := hUnpQ.trans hUnpSQ0
  have hG_q := hCore.mkGInvQ hMemQ hFitsC0 htcQ hmemQ hFrQ
  obtain ⟨a0, ha0⟩ := E.hShortNESess sq; obtain ⟨_, _, _, _, hH0⟩ := hAnsAll ⟨a0, ha0⟩
  obtain ⟨htLe0, hqPLe0, _, hwPLe0⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hH0
  dsimp only [relocQNextCfg] at htLe0 hwPLe0; rw [hC0t] at htLe0
  have hMulP0 := Nat.mul_le_mul_left primStepCost hqPLe0
  have hMulPEq0 : primStepCost * qP + primStepCost * (qPRem - qP) = primStepCost * qPRem := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hqPLe0]
  obtain ⟨_, s3, eR, hGs3, hpcS3, htS3, hmemS3, hFrS3⟩ :=
    E.exec_router_bit0 hG_q hpcQ hAPEnd hUnpSQ (by omega)
  simp only [↓reduceIte] at hpcS3
  have hSCS3 : s3.data.regs fcSessCap = sessRem :=
    (hFrS3 fcSessCap flatCtrl_ne_s).trans ((hFrQ fcSessCap (fsp_notMem5_fA _)).trans hSC)
  have hSessGe := E.hSessCostGe
  cases sessRem with
  | zero =>
      obtain ⟨s4, eR3, hGs4, hpcS4, hDataS4, _, _, htS4⟩ :=
        fsp_capDec_zero_exec (spec := spec_out) (maxTime := maxTime) (E.hProgRouter 3 (by simp))
          s3 hGs3 hpcS3 hSCS3 (by omega)
      rw [eR, eR3]
      refine E.execAbort hGs4 ?_ hpcS4 ?_ ?_ (by omega)
      · exact E.hParentPres hPar
          (fun rg hAbv => by
            obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
            rw [hDataS4, hFrS3 rg hS.2.2.2.2.2.2.2.1]; exact hFrQ rg (fsp_notMem5_abv hAbv))
          (fun _ _ => by rw [hDataS4, hmemS3, hmemQ])
      · rw [hDataS4, hFrS3 _ (flatCap_ne_sys 0 16), hFrQ _ (fsp_notMem5_cap 0), hCore.hC0]
      · rw [hDataS4, hFrS3 _ (flatCap_ne_sys 1 16), hFrQ _ (fsp_notMem5_cap 1), hCore.hC1]
  | succ sessRem' =>
      have hSessMul : sessStepCost * (sessRem' + 1) = sessStepCost * sessRem' + sessStepCost := Nat.mul_succ _ _
      obtain ⟨s5, eR34, hGs5, hpcS5, hSCS5, hmemS5, _, _, htS5, hFrS5'⟩ :=
        fsp_capDec_succ_exec (spec := spec_out) (maxTime := maxTime)
          (flatCtrl_ne_s).symm (flatCtrl_ne_s).symm (flatCtrl_ne_s).symm (fun cls => flatCap_ne_ctrl cls 21)
          (E.hProgRouter 3 (by simp)) (E.hProgRouter 4 (by simp)) (by have := E.hBridgeEq; omega)
          (by unfold Fits at hCapFit ⊢; omega) s3 hGs3 hpcS3 hSCS3 (by omega)
      have hFrS5 : ∀ rg, rg ≠ fcSessCap → rg ≠ regTmp1 → s5.data.regs rg = c_q.data.regs rg :=
        fun rg n1 n2 => (hFrS5' rg n1).trans (hFrS3 rg n2)
      have hSQDiv : (BitCodec.encode sq).length / w ≤ n_sess := le_trans (Nat.div_le_self _ _) hSQLenLe
      have hFitS := E.hFitSess
      have hAP5 : s5.data.regs regAPtr = c_q.data.regs regAPtr := hFrS5 _ (flatCtrl_ne_s).symm (flatSys_ne_tmp1 10)
      have hAL5 : s5.data.regs regALen = c_q.data.regs regALen := hFrS5 _ (flatCtrl_ne_s).symm (flatSys_ne_tmp1 11)
      obtain ⟨c_up, eBr, hGUp, hpcUp, hSRUp, hSOUp, hSLUp, hOPUp, hOLUp, hmemUp, _, htUp, hFrUp⟩ :=
        flatR2SessBridgeCode_exec_sess (spec := spec_out) (maxTime := maxTime) G_geom E.hProgBridge
          (BitCodec.encode sq) s5 hGs5 hpcS5
          (by rw [hmemS5, hmemS3, hAP5, hAL5]; exact hUnpSQ) (by rw [hAP5, hAL5]; omega)
          (by rw [hAL5, hALQ, hRawLenEq]; exact le_trans (wordsFor_mono w (by omega)) E.hSlotSess)
          (by rw [hAL5, hALQ, hRawLenEq]; unfold Fits at hFitS ⊢; omega)
          (by rw [hSessMul] at hT; omega)
      rw [eR, eR34, eBr]
      have hUpCap : ∀ cls : Fin 4, c_up.data.regs (capReg cls) = c_pre.data.regs (capReg cls) := fun cls =>
        (hFrUp _ (notMem_sessBridge_cap cls)).trans ((hFrS5 _ (flatCap_ne_ctrl cls 21) (flatCap_ne_sys cls 16)).trans
          (hFrQ _ (fsp_notMem5_cap cls)))
      have hParUp : parentInv stP c_up := E.hParentPres hPar
        (fun rg hAbv => by
          obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
          rw [hFrUp rg (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨isSavedAbove_ne_flatCtrl hAbv 18 (by decide), isSavedAbove_ne_flatCtrl hAbv 17 (by decide),
              isSavedAbove_ne_flatCtrl hAbv 19 (by decide), hS.2.2.2.2.1, hS.2.2.2.2.2.1,
              isSavedAbove_ne_sys_work hAbv (k := 5) (by decide) (by decide) (by decide), hS.2.2.2.2.2.2.1,
              isSavedAbove_ne_sys_work hAbv (k := 21) (by decide) (by decide) (by decide),
              isSavedAbove_ne_sys_work hAbv (k := 19) (by decide) (by decide) (by decide),
              hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1⟩),
            hFrS5 rg (hFA _) hS.2.2.2.2.2.2.2.1, hFrQ rg (fsp_notMem5_abv hAbv)])
        (fun a hAbv => by
          rw [hmemUp, writeWords_out _ (upGQSlot w slotWords 0) _ a (by
            rw [packBits_length hw0]
            have := le_trans (wordsFor_mono w (by omega : (BitCodec.encode sq).length ≤ n_sess + 1)) E.hSlotSess
            rcases fsp_isSavedMemAbove0_not_upGQ0 hAbv with h1 | h2 <;> [left; right] <;> omega),
            writeWords_out _ (flatSlot w slotWords 1) _ a (by
              right; rw [packBits_length hw0]
              have : wordsFor w (true :: BitCodec.encode sq).length ≤ slotWords := by
                simpa using le_trans (wordsFor_mono w (by omega)) E.hSlotSess
              have := flatSlot_end_le_four_bank G_geom (s := 1) (by decide)
              have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega),
            hmemS5, hmemS3, hmemQ])
      let bRem := (2 * (tRem - tU) + primStepCost * (qPRem - qP) + sessStepCost * sessRem' +
        12 * (wPRem - wP)) + tReserve + 25 +
        (21 * (n_sess + 1 + nAns_sess) + 11 + 2 + 6 + (2 * dispBound + 2))
      refine E.hStepGame sq stP cap0' cap1' bRem 0 c_up (fun ans s' => K_after ans (s', sessRem'))
        hPredSQ hSQLenLe hGUp hParUp ((hUpCap 0).trans hCore.hC0) ((hUpCap 1).trans hCore.hC1)
        hpcUp hOPUp hOLUp (by rw [hmemUp]; exact unpackWords_writeWords_packBits hw0 _ _ _)
        (by dsimp only [bRem] at htUp ⊢; rw [hSessMul] at hT; omega) (Nat.zero_le _)
        fun ans ansBits st' cap0'' cap1'' _ cRet hPairEnc hAnsLen hGRet hParRet hC0Ret hC1Ret
          hpcRet hALRet hUnpRet hAPGeRet hAPEndRet hSavedBRet hSavedMBRet hTimeRet _ => by
          have hAnsLeMax : ansBits.length ≤ nAns_sess := le_trans hAnsLen (E.hAnsSessLe sq hPredSQ hSQLenLe)
          have hFAEqRet : ∀ j : Fin (flatRShift + r_A), cRet.data.regs (fA j) = c_up.data.regs (fA j) :=
            fun j => hSavedBRet (fA j) (Or.inl ⟨j, rfl⟩)
          have hSLRet : cRet.data.regs fcR2SaveQLen = (BitCodec.encode sq).length + 1 := (hFAEqRet _).trans hSLUp
          have hSORet : cRet.data.regs fcR2SaveOut = c_q.data.regs regAOut :=
            (hFAEqRet _).trans (hSOUp.trans (hFrS5 _ (flatCtrl_ne_s).symm (flatSys_ne_tmp1 12)))
          have hPhRet : cRet.data.regs fcR2SavePh = phIdx :=
            (hFAEqRet _).trans ((hFrUp _ (notMem_sessBridge_fA _ flatCtrl_ne flatCtrl_ne flatCtrl_ne)).trans
              ((hFrS5 _ flatCtrl_ne flatCtrl_ne_s).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hCore.hPh)))
          let bits := BitCodec.encode (⟨.inr sq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + SessGA ℓ).Range q')
          let ws := packBits w bits
          have hBitsEq : bits = (true :: BitCodec.encode sq) ++ ansBits := by
            change true :: BitCodec.encode (⟨sq, ans.1⟩ : Σ q', (SessGA ℓ).Range q') = _; rw [hPairEnc]; rfl
          have hRawSlot1 : unpackWords w cRet.data.mem (flatSlot w slotWords 1) (cRet.data.regs fcR2SaveQLen) =
              true :: BitCodec.encode sq := by
            rw [hSLRet]
            have hWL := le_trans (wordsFor_mono w (by omega : (BitCodec.encode sq).length + 1 ≤ n_sess + 1)) E.hSlotSess
            have hS1 := flatSlot_end_le_four_bank G_geom (s := 1) (by decide)
            rw [unpackWords_congr w (flatSlot w slotWords 1) _ fun j hj => by
              rw [hSavedMBRet _ (Or.inl (by omega)), hmemUp,
                writeWords_out _ (upGQSlot w slotWords 0) _ _ (Or.inl (by unfold upGQSlot slotBase; omega))]]
            simpa using unpackWords_writeWords_packBits hw0 s5.data.mem (flatSlot w slotWords 1) (true :: BitCodec.encode sq)
          obtain ⟨_, _, hIcoAns, _, hHA⟩ := hAnsAll ans
          obtain ⟨htLeA, hqPLeA, _, hwPLeA⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hHA
          have hWsLenEq : ws.length = wordsFor w (cRet.data.regs fcR2SaveQLen + cRet.data.regs regALen) := by
            rw [packBits_length hw0, hBitsEq, hSLRet, hALRet]; simp only [List.length_append, List.length_cons]
          have hOutEndB : cRet.data.regs fcR2SaveOut +
              wordsFor w (cRet.data.regs fcR2SaveQLen + cRet.data.regs regALen) ≤ 3 * bankSz w := by
            rw [hSORet, hAOQ, ← hWsLenEq]; have := fsp_bank_outEnd_le (bankBase := 2 * bankSz w) hIcoAns; dsimp only [ws, bits]; omega
          have hOutGeB : 2 * bankSz w ≤ cRet.data.regs fcR2SaveOut := by rw [hSORet, hAOQ]; exact fsp_bank_outGe w _ _
          obtain ⟨c_r1, eRet, hGR1, hpcR1, hOLR1, hmemR1, _, htR1, hFrR1⟩ :=
            flatR2SessRetCode_exec (spec := spec_out) (maxTime := maxTime) G_geom hPQRetBody
              cRet hGRet hpcRet (by rw [hSLRet]; exact le_trans (wordsFor_mono w (by omega)) E.hSlotSess)
              hAPGeRet (by rw [hALRet]; rcases hAPEndRet with h1 | ⟨_, h2⟩ <;> omega)
              hOutEndB (by rw [hSLRet, hALRet]; unfold Fits at hFitS ⊢; omega)
              (by rw [hSLRet, hALRet]; dsimp only [bRem] at hTimeRet; omega)
          rw [hRawSlot1, hALRet, hUnpRet, ← hBitsEq] at hOLR1 hmemR1
          obtain ⟨c_d, eTailIdx, hpcD, hRetIdxD, hmemD, _, htcD, htD, hFrD⟩ :=
            fsp_copyRetJumpIdx_exec (spec := spec_out) (maxTime := maxTime) G_geom.hw_lo
              flatCtrl_ne_s flatCtrl_ne_s hPhLt hPhLe3
              (by simpa [flatR2SessRetCode_length] using hPQRetTail 0 (by simp))
              (by simpa [flatR2SessRetCode_length, Nat.add_assoc] using hPQRetTail 1 (by simp))
              E.PL.hProgIdx c_r1 hpcR1
              ((hFrR1 fcR2SaveRet (notMem_sessRet_fA _)).trans ((hFAEqRet _).trans
                (hSRUp.trans ((hFrS5 _ (flatCtrl_ne_s).symm (flatSys_ne_tmp1 13)).trans hRTQ))))
              ((hFrR1 fcR2SavePh (notMem_sessRet_fA _)).trans hPhRet)
              (by rw [hSLRet, hALRet] at htR1; dsimp only [bRem] at hTimeRet; omega)
          rw [eRet, eTailIdx]
          have hFrD_FA : ∀ j : Fin (flatRShift + r_A), c_d.data.regs (fA j) = cRet.data.regs (fA j) :=
            fun j => (hFrD (fA j) (flatFA_ne_sys j 13) (flatFA_ne_sys j 16)).trans (hFrR1 (fA j) (notMem_sessRet_fA j))
          have hFA_d : ∀ j : Fin (flatRShift + r_A), c_d.data.regs (fA j) = c_up.data.regs (fA j) :=
            fun j => (hFrD_FA j).trans (hFAEqRet j)
          refine hKAfter ans (st', sessRem') cap0'' cap1'' c_d (hpcD.trans hDispAt)
            ((hFrD _ (sysReg_ne (by decide)) (flatSys_ne_tmp1 15)).trans hOLR1) hRetIdxD
            (fun i => (hFA_d ⟨256 + i.val, by unfold flatRShift; omega⟩).trans
              ((hFrUp _ (notMem_sessBridge_fA _ (embFlatR2_ne_ctrl (hr₂ := hr₂) i)
                (embFlatR2_ne_ctrl (hr₂ := hr₂) i) (embFlatR2_ne_ctrl (hr₂ := hr₂) i))).trans
                ((hFrS5 _ (embFlatR2_ne_ctrl (hr₂ := hr₂) i) (embFlatR2_ne_s (hr₂ := hr₂) i)).trans (hRegsQ i))))
            (fun u hu => by
              rw [hmemD, hmemR1]
              exact fsp_bank_writeWords_mem_eq (bankBase := 2 * bankSz w) (hSORet.trans hAOQ) hIcoAns
                (fun u hu => by
                  rw [hSavedMBRet _ (Or.inl (by omega)), hmemUp,
                    writeWords_out _ (upGQSlot w slotWords 0) _ _ (Or.inl (by unfold upGQSlot slotBase; omega)),
                    writeWords_out _ (flatSlot w slotWords 1) _ _ (Or.inl (by have := flatSlot_ge_three_bank w slotWords 1; omega)),
                    hmemS5, hmemS3]; exact hMemQ u hu) u hu)
            (by rw [hSLRet, hALRet] at htR1; dsimp only [bRem] at hTimeRet htD ⊢; omega)
            fun c_after _ hmemA _ htcA htA _ hFrA => by
              have hMemOutEq : ∀ a, (a < 2 * bankSz w ∨ 3 * bankSz w ≤ a) → c_d.data.mem a = cRet.data.mem a :=
                fun a hB => by
                  rw [hmemD, hmemR1, writeWords_out _ _ ws a
                    (by rw [hWsLenEq]; rcases hB with h | h <;> [left; right] <;> omega)]
              refine ⟨FlatR2CoreInv.ofDisp hmemA htcA hFrA
                ((hFrD _ (sysReg_ne (by decide)) (flatSys_ne_tmp1 0)).trans hGR1.hZero)
                ((hFrD _ (sysReg_ne (by decide)) (flatSys_ne_tmp1 1)).trans hGR1.hOne)
                ((hFrD _ (sysReg_ne (by decide)) (flatSys_ne_tmp1 2)).trans hGR1.hW)
                (fun a => hmemD ▸ hGR1.hMemFits a) (fun a ha => hGR1.hTouched a (htcD ▸ ha))
                (fun cls => by rw [hFrD _ (flatCap_ne_sys cls 13) (flatCap_ne_sys cls 16)]; exact hGR1.hCapsFit cls)
                (by rw [hFrD _ (flatCap_ne_sys 0 13) (flatCap_ne_sys 0 16), hFrR1 _ (notMem_sessRet_cap 0), hC0Ret])
                (by rw [hFrD _ (flatCap_ne_sys 1 13) (flatCap_ne_sys 1 16), hFrR1 _ (notMem_sessRet_cap 1), hC1Ret])
                ((hFA_d ⟨512 + 6, by unfold flatRShift; omega⟩).trans
                  ((hFrUp _ (notMem_sessBridge_fA _ flatCtrl_ne flatCtrl_ne flatCtrl_ne)).trans
                    ((hFrS5 _ flatCtrl_ne flatCtrl_ne_s).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hCore.hBk))))
                ((hFrD_FA _).trans hPhRet),
                E.hParentPres hParRet (fun rg hAbv => by
                  obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
                  rw [hFrA rg hS.2.2.2.2.2.2.2.1 (hFA _), hFrD rg hS.2.2.2.1 hS.2.2.2.2.2.2.2.1,
                    hFrR1 rg (by simp [hS.2.1, hS.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
                      hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1,
                      show rg ≠ regStage from isSavedAbove_ne_sys_work hAbv (k := 5) (by decide) (by decide) (by decide),
                      show rg ≠ regCur from isSavedAbove_ne_sys_work hAbv (k := 19) (by decide) (by decide) (by decide)])])
                  fun a hAbv => (congrFun hmemA a).trans (hMemOutEq a (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))),
                (hFrA _ flatCtrl_ne_s (embFlatR2_ne_ctrl outLen).symm).trans
                  ((hFA_d ⟨512 + 21, by unfold flatRShift; omega⟩).trans
                    ((hFrUp _ (notMem_sessBridge_fA _ flatCtrl_ne flatCtrl_ne flatCtrl_ne)).trans hSCS5)),
                by omega,
                fun j h1 hOw h2 h3 h4 h5 h6 => (hFrA (fA j) (flatFA_ne_sys j 16) (h6 outLen)).trans
                  ((hFA_d j).trans ((hFrUp (fA j) (notMem_sessBridge_fA j h4 h3 h5)).trans
                    ((hFrS5 (fA j) h2 (flatFA_ne_sys j 16)).trans ((hFrQ (fA j) (fsp_notMem5_fA j)).trans (hFrFA j h1 hOw h2 h3 h4 h5 h6))))),
                fun a ha => by
                  obtain ⟨hB, hLt4⟩ := r2s2_mem_bounds G_geom ha
                  rw [congrFun hmemA a, hMemOutEq a hB, hSavedMBRet a (Or.inl hLt4), hmemUp,
                    writeWords_out _ (upGQSlot w slotWords 0) _ a (Or.inl (by unfold upGQSlot slotBase; omega)),
                    writeWords_out _ (flatSlot w slotWords 1) _ a
                      (r2s2_writeSlot1_out G_geom (by simpa using le_trans (wordsFor_mono w (by omega)) E.hSlotSess) ha),
                    hmemS5, hmemS3, hmemQ]; exact hMem0 a ha,
                by rw [hSLRet, hALRet] at htR1; dsimp only [bRem] at hTimeRet htD ⊢
                   have : primStepCost * qP + primStepCost * (qPRem - qP) = primStepCost * qPRem := by
                     rw [← Nat.mul_add, Nat.add_sub_cancel' hqPLeA]
                   omega⟩

/-- **Unified parametric Stage-2 `R₂` phase runner** (`resumeP`, `handlePostP`, `finishP`) in Bank `2`. -/
theorem flatR2Phase2_exec_gen (E : S2E)
    (phIdx : ℕ) (hPhLt : phIdx < dispPCs.length) (hPhLe3 : phIdx < 3)
    (unitPC exitPC : ℕ) (p₀ : RAMProgram R.r)
    (hDispAt : dispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
    (hSitesFit : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hDispLe : advDispFuel (advQuerySitesAux 0 p₀).length ≤ dispBound)
    (hProgUnit : ProgAt p unitPC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        unitPC sessRouterPC exitPC faultPC p₀))
    {T₀ tRem qPRem wPRem tReserve : ℕ}
    {post₀ : List Bool → RAMSnapshot R.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (K_cont : List Bool → RAMCfg R.r → (σ_ext × ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_none : (σ_ext × ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hPostBounds : ∀ out snap tU qP qG wP, post₀ out snap tU qP qG wP →
      tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem)
    (hwPRemLe : wPRem ≤ wPCap)
    (snap : RAMSnapshot R.r) (inBits : List Bool) (c₀ : RAMCfg R.r)
    (hLoad : ramLoad w snap inBits = some c₀) (hFitsSnap : RAMDataFits w snap.data)
    (hHalts : ramRunHaltsFlat spMS w p₀ T₀ T₀ (bankSz w) bdMS (fun s => ∀ x ∈ s, x < bankSz w)
      post₀ T₀ 0 0 0 c₀)
    (hCanon : ramCanonQueriesWhere spMS w (flatR2QBufOK Pt ℓ n_sess qPredSess true) p₀ T₀ bdMS T₀ c₀)
    (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ) (c_in : FlatCfg r_A)
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in) (hpcIn : c_in.pc = unitPC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w) (hPhIn : c_in.data.regs fcR2SavePh = phIdx)
    (hCapIn : c_in.data.regs fcSessCap = sessRem₀) (hCapFit : Fits w sessRem₀)
    (hR2In : ∀ i : Fin R.r, c_in.data.regs (embFlatR2 hr₂ i) = c₀.data.regs i)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = c₀.data.mem u)
    (hTimeIn : c_in.time +
      (2 * tRem + primStepCost * qPRem + sessStepCost * sessRem₀ + 12 * wPRem) +
      tReserve + parentReserve st₀ + 25 ≤ maxTime)
    (hExit : ∀ (outBits : List Bool) (c₀' : RAMCfg R.r) (tU qP qG wP : ℕ)
      (st' : σ_ext) (sessRem' cap0' cap1' : ℕ) (c_ex : FlatCfg r_A),
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ tU qP qG wP →
      RAMDataFits w c₀'.data → tU ≤ tRem → qP ≤ qPRem → wP ≤ wPRem → sessRem' ≤ sessRem₀ →
      GlobalStateInv w c_ex → parentInv st' c_ex → c_ex.pc = exitPC →
      c_ex.data.regs (capReg 0) = cap0' → c_ex.data.regs (capReg 1) = cap1' →
      c_ex.data.regs fcBank2 = 2 * bankSz w → c_ex.data.regs fcSessCap = sessRem' →
      c_ex.data.regs regALen = outBits.length →
      2 * bankSz w ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ 3 * bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin R.r, c_ex.data.regs (embFlatR2 hr₂ i) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (2 * bankSz w + u) = c₀'.data.mem u) →
      R2P2Frame hr₂ c_in c_ex →
      (∀ a, (a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 1) ∨
          (flatSlot w slotWords 2 ≤ a ∧ a < 4 * bankSz w)) →
        c_ex.data.mem a = c_in.data.mem a) →
      c_ex.time + (2 * (tRem - tU) + primStepCost * (qPRem - qP) +
        sessStepCost * sessRem' + 12 * (wPRem - wP)) +
        tReserve + parentReserve st' + 19 ≤ maxTime →
      cQB cap0' cap1' (execOut c_ex) (K_cont outBits c₀' (st', sessRem'))) :
    cQB cap0 cap1 (execOut c_in)
      (foldSub HE.simMPrim
        (fun sq ⟨s, r⟩ K => match r with
          | 0 => K_halt false s
          | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r')))
        (fun res st' => match res with | some (out, c₀') => K_cont out c₀' st' | none => K_none st')
        (simulateQ (restrictAnsAt (spec := spMS) bdMS)
          (ramRunWithin (spec := spMS) w RAMMacros.none p₀ T₀ T₀ c₀))
        (st₀, sessRem₀)) := by
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFits0 : RAMDataFits w c₀.data := ramDataFits_ramLoad hFitsSnap hLoad
  obtain ⟨hC0pc, hC0t, _, _, _⟩ := flatRamLoad_props hLoad
  have hHalts' := fsp_ramRunHaltsFlat_with_qG_le (ramRunHaltsFlat_with_dataFits hFits0 hHalts)
  have hNE := shortAnsNonemptyAt_sum E.hShortNEMPrim E.hShortNESess
  have hPostB4 : ∀ out snap tU qP qG wP,
      ((post₀ out snap tU qP qG wP ∧ RAMDataFits w snap.data) ∧ qG ≤ 0 + T₀) →
      tU ≤ tRem ∧ qP ≤ qPRem ∧ qG ≤ 0 + T₀ ∧ wP ≤ wPRem := fun out snap tU qP qG wP h =>
    let ⟨h1, h2, h3⟩ := hPostBounds out snap tU qP qG wP h.1.1; ⟨h1, h2, h.2, h3⟩
  have hMain := relocCallUnit2A_exec_foldQB (spec_out := spec_out) (Prim := MPrimGA ℓ Pt) (G := SessGA ℓ)
    (bPrim := mprimAnsBudget ℓ) (ansG := ansSess) (ansOut := ansOut) (clsP := clsP)
    (embFlatR2 hr₂) (embFlatR2_injective hr₂) (embFlatR2_ne_sys hr₂)
    fcBank2 (2 * bankSz w) (bankSz w) unitPC sessRouterPC exitPC faultPC p₀
    HE.simMPrim
    (fun sq ⟨s, r⟩ K => match r with | 0 => K_halt false s | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r')))
    (S2Inv phIdx tRem qPRem wPRem tReserve sessRem₀ c_in) Rel_final K_cont K_none
    hw1 (by omega) (by unfold Fits; omega) (by unfold Fits; omega) hSitesFit hProgUnit
    (fun {tU qP _ wP _ _ st c_L} ⟨hCore, _, _, _, _, _, hT⟩ ⟨_, _, hteq, hH'⟩ => by
      obtain ⟨htLe, hqPLe, _, hwPLe⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hH'
      rw [hteq] at htLe; have := Nat.mul_le_mul_left primStepCost hqPLe
      exact ⟨hCore.hZ, hCore.hBk, by omega⟩)
    (fun {tU qP _ wP cap0' cap1' st c_L c_L'} ⟨hCore, hPar, hSC, hSCLe, hFrFA, hMem0, hT⟩ ht2 _ htc hFrR hFrM =>
      ⟨hCore.step htc hFrR hFrM,
       E.hParentPres hPar (fun rg hAbv => by obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrR rg hS.2.2.2.2.2.2.2.1 (fun _ => hFA _))
         (fun addr hAbv => hFrM addr (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))),
       (hFrR _ flatCtrl_ne_s (fun i => (embFlatR2_ne_ctrl i).symm)).trans hSC, hSCLe,
       fun k h1 hOw h2 h3 h4 h5 h6 => (hFrR (fA k) (flatFA_ne_sys k 16) h6).trans (hFrFA k h1 hOw h2 h3 h4 h5 h6),
       fun a ha => (hFrM a ((r2s2_mem_bounds G_geom ha).1.imp id (by omega))).trans (hMem0 a ha), by omega⟩)
    (fun tU qP qG wP cap0' cap1' ⟨stP, sessRem⟩ c₀ c_q ptr len outR outLen k _ pq rem K_after
      hFitsC0 _ _ hC0t _ _ hDec hQBuf _ hAnsAll hpcQ _ hALQ _ hAPEnd hUnpQ hAOQ hRTQ
      hRegsQ hMemQ hPre hKAfter => by
      have hw0 : 0 < w := by omega
      have hCallerLt : 0 < ([E.PL.primCallPC + 1 + 34] ++ extraRets).length := by simp
      obtain ⟨c_pre, ⟨hCore, hPar, hSC, hSCLe, hFrFA, hMem0, hT⟩, htQ, _, htcQ, hmemQ, hFrQ⟩ := hPre
      intro hQB0 hQB1; obtain ⟨hCap0Pos, hQBNext⟩ := HE.hSimQB pq K_after cap0' cap1' hQB0 hQB1
      have hUnpPQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
          false :: BitCodec.encode pq := by
        rw [hUnpQ]
        rcases decode_of_flatR2QBufOK_true E.hLawMPrim E.hLawSess hQBuf hDec with
          ⟨pq', hEq, hBs, _⟩ | ⟨_, hEq, _, _, _, _, _⟩
        · cases hEq; exact hBs
        · cases hEq
      have hG_q := hCore.mkGInvQ hMemQ hFitsC0 htcQ hmemQ hFrQ
      obtain ⟨a0, ha0⟩ := E.hShortNEMPrim pq; obtain ⟨_, _, _, _, hH0⟩ := hAnsAll ⟨a0, ha0⟩
      obtain ⟨htLe0, hqPLe0, _, hwPLe0⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hH0
      dsimp only [relocQNextCfg] at htLe0 hwPLe0; rw [hC0t] at htLe0
      have hMulP0 := Nat.mul_le_mul_left primStepCost hqPLe0; rw [Nat.mul_succ] at hMulP0
      have hLenEqPQ : c₀.data.regs len = (BitCodec.encode (.inl pq : (spMS).Domain)).length := by
        have h1 := unpackWords_length hw0 c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)
        rw [hUnpPQ, hALQ] at h1; simpa using h1.symm
      have hM0 := E.hMPrimFit pq (by rw [← hLenEqPQ]; omega)
      have hPrimGe := E.hPrimCostGe
      obtain ⟨hAPtrLt, s3, eR, hGs3, hpcS3, htS3, hmemS3, hFrS3⟩ :=
        E.exec_router_bit0 hG_q hpcQ hAPEnd hUnpPQ (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at hpcS3
      obtain ⟨c_br, eBr, hGBr, hpcBr, _, _, hmemBr, _, htBr, hFrBr⟩ :=
        flatR2SessBridgeCode_exec_mprim (spec := spec_out) (maxTime := maxTime) G_geom E.hProgBridge
          (BitCodec.encode pq) s3 hGs3 hpcS3
          (by rw [hmemS3, hFrS3 _ (flatSys_ne_tmp1 10), hFrS3 _ (flatSys_ne_tmp1 11)]; exact hUnpPQ)
          (by rw [hFrS3 _ (flatSys_ne_tmp1 10)]; exact hAPtrLt) (by omega)
      have hFrBr_sys : ∀ j (hj : j < 22), j ≠ 16 → c_br.data.regs (sysReg j hj) = c_q.data.regs (sysReg j hj) :=
        fun j hj h16 => by
          rw [hFrBr _ (by simp [List.mem_cons, fcR2SaveRet, fcR2SaveOut,
            (flatCtrl_ne_sys_all _ _ j hj).symm, sysReg_ne h16]), hFrS3 _ (sysReg_ne h16)]
      have hFrBr_cap : ∀ cls : Fin 4, c_br.data.regs (capReg cls) = c_q.data.regs (capReg cls) :=
        fun cls => by
          rw [hFrBr _ (by simp [List.mem_cons, fcR2SaveRet, fcR2SaveOut, flatCap_ne_ctrl, flatCap_ne_sys]),
            hFrS3 _ (flatCap_ne_sys cls 16)]
      have hFrBr_fA : ∀ j : Fin (flatRShift + r_A), fA (r_R := rChain) j ≠ fcR2SaveRet →
          fA (r_R := rChain) j ≠ fcR2SaveOut → c_br.data.regs (fA j) = c_q.data.regs (fA j) :=
        fun j h1 h2 => by rw [hFrBr (fA j) (by simp [List.mem_cons, h1, h2, flatFA_ne_sys]), hFrS3 (fA j) (flatFA_ne_sys j 16)]
      have hC0Br : c_br.data.regs (capReg 0) = cap0' := (hFrBr_cap 0).trans ((hFrQ _ (fsp_notMem5_cap 0)).trans hCore.hC0)
      have hAPBr : c_br.data.regs regAPtr = c_q.data.regs regAPtr := hFrBr_sys 10 (by decide) (by decide)
      have hALBr : c_br.data.regs regALen = c_q.data.regs regALen := hFrBr_sys 11 (by decide) (by decide)
      have hAOBr : c_br.data.regs regAOut = c_q.data.regs regAOut := hFrBr_sys 12 (by decide) (by decide)
      have hRTBr : c_br.data.regs regRetIdx = k := (hFrBr_sys 13 (by decide) (by decide)).trans hRTQ
      have hMemBr : c_br.data.mem = c_q.data.mem := hmemBr.trans hmemS3
      have hPhBr : c_br.data.regs fcR2SavePh = phIdx :=
        (hFrBr_fA _ flatCtrl_ne flatCtrl_ne).trans ((hFrQ _ (fsp_notMem5_fA _)).trans hCore.hPh)
      obtain ⟨nextD, eHybD, hNextD⟩ := E.PL.exec_hyb_step G_geom E.hMode hCallerLt rfl
        (Nat.two_pow_pos w) E.H hPhLt hPhLe3 hGBr hpcBr (by rw [hC0Br]; exact hCap0Pos) hPhBr
        (by rw [hAPBr, hALBr]; omega) (by rw [hALBr, hALQ, hLenEqPQ]; exact hM0.1)
        (by rw [hALBr, hALQ, hLenEqPQ]; exact hM0.2.1) (by rw [hMemBr, hAPBr, hALBr, hUnpQ]; exact hDec)
        (fun a ha => by
          obtain ⟨hF1, hF2⟩ := hM0.2.2 a ha; obtain ⟨_, _, hIcoA, _, hHA⟩ := hAnsAll ⟨a, ha⟩
          obtain ⟨htLeA, hqPLeA, _, hwPLeA⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hHA
          dsimp only [relocQNextCfg] at htLeA hwPLeA; rw [hC0t] at htLeA
          have hMulPA := Nat.mul_le_mul_left primStepCost hqPLeA; rw [Nat.mul_succ] at hMulPA
          exact ⟨hF1, hF2, by rw [hAOBr, hAOQ]; have := fsp_bank_outEnd_le (bankBase := 2 * bankSz w) hIcoA; omega,
            by rw [hALBr, hALQ, htBr, htS3]; omega⟩)
        (by rw [hALBr, hALQ, htBr, htS3]; omega)
      rw [eR, eBr, eHybD]
      refine CoupPure.bind (CoupPure.refl (HE.simMPrim pq)) fun ans _ hEqAns => ?_
      subst hEqAns
      obtain ⟨hpcD, hOLD, hRTD, hZD, hOD, hWD, hMFD, hTcD, hCFD, hC0D, hPhD, hFrD, hMemInD, hMemOutD, _, htD⟩ := hNextD ans
      obtain ⟨_, _, hOutIco, _, hHA⟩ := hAnsAll ans
      obtain ⟨htLeA, hqPLeA, _, hwPLeA⟩ := ramRunHaltsFlat_counters_le hNE hPostB4 hHA
      dsimp only [relocQNextCfg] at htLeA; rw [hC0t] at htLeA
      have hMulPA := Nat.mul_le_mul_left primStepCost hqPLeA; rw [Nat.mul_succ] at hMulPA
      have hOutEndB : c_br.data.regs regAOut + (packBits w (BitCodec.encode (⟨.inl pq, ans.1⟩ :
          Σ q', (spMS).Range q'))).length ≤ 3 * bankSz w := by
        rw [hAOBr, hAOQ]; have := fsp_bank_outEnd_le (bankBase := 2 * bankSz w) hOutIco; omega
      have hOutGeB : 2 * bankSz w ≤ c_br.data.regs regAOut := by rw [hAOBr, hAOQ]; exact fsp_bank_outGe w _ _
      refine hKAfter ans (nextD ans) (hpcD.trans hDispAt) hOLD (hRTD.trans hRTBr)
        (fun i => (hFrD (embFlatR2 hr₂ i) (isHubSavedReg_fA hrChain 0 _) (embFlatR2_ne_ctrl i)
          (embFlatR2_ne_ctrl i) (embFlatR2_ne_hubCaller hr₂ i) (embFlatR2_ne_s i)).trans
          ((hFrBr_fA ⟨256 + i.val, by have := i.isLt; unfold flatRShift; omega⟩
            (embFlatR2_ne_ctrl (hr₂ := hr₂) i) (embFlatR2_ne_ctrl (hr₂ := hr₂) i)).trans (hRegsQ i)))
        (fun u hu => fsp_bank_writeWords_mem (bankBase := 2 * bankSz w) (mem₀ := c₀.data.mem)
          (hAOBr.trans hAOQ) hOutIco hMemInD
          (fun u' _ hOut => hMemOutD (2 * bankSz w + u') (Or.inl (by unfold hubBuf1Addr; omega)) hOut)
          (fun u' hu' => by rw [hMemBr]; exact hMemQ u' hu') u hu)
        (by rw [hALBr, hALQ, htBr, htS3] at htD; omega)
        (fun c_after _ hmemA _ htcA htA _ hFrA => ?_) (hQBNext ans).1 (hQBNext ans).2
      have hAbvEq : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
          IsSavedAbove 0 0 rg → c_after.data.regs rg = c_pre.data.regs rg := fun rg hAbv => by
        obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
        rw [hFrA rg hS.2.2.2.2.2.2.2.1 (hFA _),
          hFrD rg (isHubSavedReg_of_isSavedAbove hAbv) (hFA _) (hFA _) hS.2.2.2.2.2.2.2.2.2.2 hS.2.2.2.2.2.2.2.1,
          hFrBr rg (by simp [List.mem_cons, fcR2SaveRet, fcR2SaveOut,
            isSavedAbove_ne_flatCtrl hAbv 18, isSavedAbove_ne_flatCtrl hAbv 17, hS.2.2.2.2.2.2.2.1]),
          hFrS3 rg hS.2.2.2.2.2.2.2.1, hFrQ rg (fsp_notMem5_abv hAbv)]
      have hMemOutEq : ∀ a, (a < 2 * bankSz w ∨ 3 * bankSz w ≤ a) →
          (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) → (nextD ans).data.mem a = c_pre.data.mem a :=
        fun a hB hH => by rw [hMemOutD a hH (by rcases hB with h | h <;> [left; right] <;> omega), hMemBr, hmemQ]
      have hFA_d : ∀ j : Fin (flatRShift + r_A),
          fA (r_R := rChain) j ≠ fcHybSaveOut → fA (r_R := rChain) j ≠ fcHybOwner →
          fA (r_R := rChain) j ≠ fcR2SaveRet → fA (r_R := rChain) j ≠ fcR2SaveOut →
          (nextD ans).data.regs (fA j) = c_pre.data.regs (fA j) :=
        fun j hSO hOw hR hO =>
          (hFrD _ (isHubSavedReg_fA hrChain 0 j) hSO hOw (fR_ne_fA _ j).symm (flatFA_ne_sys j 16)).trans
            ((hFrBr_fA j hR hO).trans (hFrQ _ (fsp_notMem5_fA j)))
      refine ⟨FlatR2CoreInv.ofDisp hmemA htcA hFrA hZD hOD hWD hMFD hTcD hCFD
        (hC0D.trans (by rw [hC0Br]))
        ((hFrD _ (isHubSavedReg_otherCap hrChain (by decide)) (flatCap_ne_ctrl 1 0)
          (flatCap_ne_ctrl 1 1) (flatCap_ne_hubCaller 1) (flatCap_ne_sys 1 16)).trans
          ((hFrBr_cap 1).trans ((hFrQ _ (fsp_notMem5_cap 1)).trans hCore.hC1)))
        ((hFA_d _ flatCtrl_ne flatCtrl_ne flatCtrl_ne flatCtrl_ne).trans hCore.hBk) hPhD,
        E.hParentPres hPar hAbvEq fun a hAbv =>
          (congrFun hmemA a).trans (hMemOutEq a
            (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))
            (isSavedMemAbove_not_hub G_geom hAbv)),
        (hFrA _ flatCtrl_ne_s (embFlatR2_ne_ctrl outLen).symm).trans
          ((hFA_d _ flatCtrl_ne flatCtrl_ne flatCtrl_ne flatCtrl_ne).trans hSC),
        hSCLe,
        fun j h1 hOw h2 h3 h4 h5 h6 => (hFrA (fA j) (flatFA_ne_sys j 16) (h6 outLen)).trans
          ((hFA_d j h1 hOw h4 h3).trans (hFrFA j h1 hOw h2 h3 h4 h5 h6)),
        fun a ha => by
          obtain ⟨hB, hLt4⟩ := r2s2_mem_bounds G_geom ha
          exact (congrFun hmemA a).trans ((hMemOutEq a hB (Or.inl (by unfold hubBuf1Addr; omega))).trans (hMem0 a ha)),
        by rw [hALBr, hALQ, htBr, htS3] at htD
           have : primStepCost * (qP + 1) = primStepCost * qP + primStepCost := Nat.mul_succ _ _
           omega⟩)
    (fun tU qP qG wP cap0' cap1' ⟨stP, sessRem⟩ c₀ c_q ptr len outR outLen k _ sq rem K_after
      hFitsC0 _ _ hTimeEq _ _ hDec hQBuf _ hAnsAll hpcQ _ hALQ hAPGe hAPEnd hUnpQ hAOQ hRTQ
      hRegsQ hMemQ hPre hKAfter =>
      E.exec_queryGame hPhLe3 hDispAt hDispLe (by simpa using hPostB4) hCapFit
        tU qP qG wP cap0' cap1' stP sessRem c₀ c_q ptr len outR outLen k sq rem K_after
        hFitsC0 hTimeEq hDec hQBuf (by simpa using hAnsAll) hpcQ hALQ hAPGe hAPEnd hUnpQ hAOQ hRTQ
        hRegsQ hMemQ hPre hKAfter)
    (fun tU qP qG wP cap0' cap1' ⟨stP, sessRem⟩ outBits c₀' c_ex hPostH hpcE hALE hAPGe hAPEnd hUnpE
      hRegsE hMemE ⟨_, ⟨hCore, hPar, hSC, hSCLe, hFrFA, hMem0, hT⟩, htE, _, htcE, hmemE, hFrE⟩ => by
      obtain ⟨htLe, hqPLe, hwPLe⟩ := hPostBounds _ _ _ _ _ _ hPostH.1.1
      have hMulP : primStepCost * qP + primStepCost * (qPRem - qP) = primStepCost * qPRem := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hqPLe]
      have hG_ex := hCore.mkGInvHalt hMemE hPostH.1.2.2 htcE hmemE hFrE
      have hParEx : parentInv stP c_ex := E.hParentPres hPar
        (fun rg hAbv => by obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrE rg hS.1 hS.2.1)
        (fun _ _ => by rw [hmemE])
      exact hExit outBits c₀' (tU + 1 + wordsFor w outBits.length) qP qG wP stP sessRem cap0' cap1' c_ex
        hPostH.1.1 hPostH.1.2 htLe hqPLe hwPLe hSCLe hG_ex hParEx hpcE
        ((hFrE _ (flatCap_ne_sys 0 10) (flatCap_ne_sys 0 11)).trans hCore.hC0)
        ((hFrE _ (flatCap_ne_sys 1 10) (flatCap_ne_sys 1 11)).trans hCore.hC1)
        ((hFrE _ flatCtrl_ne_s flatCtrl_ne_s).trans hCore.hBk)
        ((hFrE _ flatCtrl_ne_s flatCtrl_ne_s).trans hSC)
        hALE hAPGe (by omega) hUnpE hRegsE hMemE
        (fun j h1 hOw h2 h3 h4 h5 h6 => (hFrE (fA j) (flatFA_ne_sys j 10) (flatFA_ne_sys j 11)).trans (hFrFA j h1 hOw h2 h3 h4 h5 h6))
        (fun a ha => by rw [hmemE]; exact hMem0 a ha) (by omega))
    T₀ 0 0 0 cap0 cap1 (st₀, sessRem₀) c₀ c_in hFits0 hHalts' hCanon
    (by rw [hpcIn, hC0pc, callOff2_zero, Nat.add_zero]) hR2In hMem2In
    ⟨FlatR2CoreInv.ofGlobal hGIn hC0In hC1In hBk2In hPhIn,
      hParIn, hCapIn, le_rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl, by simp [hC0t]; omega⟩
  convert hMain using 2; funext res st'; rcases res with _ | ⟨_, _⟩ <;> rfl

/-- **Unified parametric Stage-2 finish helper** (`doneEntryPC`). -/
theorem flatR2Finish_exec_gen (E : S2E) (flip : Bool)
    (hFinSitesFit : (advQuerySitesAux 0 R.finishP).length < 2 ^ w)
    (doneEntryPC uFinPC : ℕ) (hUFinEq : doneEntryPC + 8 = uFinPC)
    (hProgLoad : ProgAt p doneEntryPC (flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip ++ [.const fcR2SavePh 2]))
    (hProgFin : ProgAt p uFinPC
      (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
        uFinPC sessRouterPC hDonePC faultPC R.finishP))
    (hDisp2 : ∃ h2 : 2 < dispPCs.length, dispPCs[2]'h2 = relocCallDispPC2 uFinPC R.finishP)
    (hDispLe : advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ dispBound)
    (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot R.r) (b : Bool)
    (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ) (c_in : FlatCfg r_A) (hwPRemLe : wPRem ≤ wPCap)
    (hFinPhase : RAMPhaseHaltsFlat spMS w R.finishP R.tFin R.tFin (bankSz w) bdMS
        (fun s => ∀ x ∈ s, x < bankSz w)
        (fun _ _ tU qP _ wP => tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem) snap [b, flip] ∧
      RAMPhaseCanonQueriesWhere spMS w (flatR2QBufOK Pt ℓ n_sess qPredSess true)
        R.finishP R.tFin bdMS snap [b, flip])
    (hFitsSnap : RAMDataFits w snap.data)
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in) (hpcIn : c_in.pc = doneEntryPC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hBit2In : c_in.data.regs fcBit2 = if b then 1 else 0)
    (hCapIn : c_in.data.regs fcSessCap = sessRem₀) (hCapFit : Fits w sessRem₀)
    (hR2In : ∀ i : Fin R.r, c_in.data.regs (embFlatR2 hr₂ i) = snap.data.regs i)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = snap.data.mem u)
    (hTimeIn : c_in.time +
      (2 * tRem + primStepCost * qPRem + sessStepCost * sessRem₀ + 12 * wPRem) +
      parentReserve st₀ + 33 ≤ maxTime) :
    cQB cap0 cap1 (execOut c_in)
      (foldSub HE.simMPrim
        (fun sq ⟨s, r⟩ K => match r with
          | 0 => K_halt false s
          | r' + 1 => stepGame sq s (fun ans s' => K ans (s', r')))
        (fun res ⟨s, _⟩ => K_halt res s)
        (simulateQ (restrictAnsAt (spec := spMS) bdMS)
          (evalRAMPhase (spec := spMS) w RAMMacros.none R.finishP R.tFin snap [b, flip] >>=
            fun res => pure (decodeOrDefault false res.1)))
        (st₀, sessRem₀)) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw2 : 2 ≤ w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  obtain ⟨hPLoadPair, hPSetPh⟩ := ProgAt.split_append hProgLoad
  obtain ⟨⟨c₀, hLoad, hHFin⟩, hCFin⟩ := hFinPhase; have hCanonFin := hCFin c₀ hLoad
  obtain ⟨h2Lt, hDisp2Eq⟩ := hDisp2
  obtain ⟨c_lp, eLP, hpcLP, hmemLP, _, htcLP, htLP, hFrLP⟩ :=
    flatLoadBoolPairCode_exec (spec := spec_out) (maxTime := maxTime) fcBit2
      (flatCtrl_ne_sys_all 3 (by decide) 16) (flatCtrl_ne_sys_all 3 (by decide) 17)
      b flip hw2 hPLoadPair (by unfold Fits; omega) c_in hpcIn hGIn.hOne hBit2In (by omega)
  have hFit2 : Fits w 2 := by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) G_geom.hw_lo; omega
  let c_u : FlatCfg r_A := ⟨uFinPC, c_lp.data.set fcR2SavePh 2, c_lp.time + 1, c_lp.queries, c_lp.touched⟩
  have ePh : ramExec (spec := spec_out) w p maxTime c_lp = ramExec w p maxTime c_u := by
    simpa [c_u, hpcLP, hUFinEq] using exec_const (spec := spec_out) (maxTime := maxTime) c_lp
      (by rw [hpcLP]; simpa [flatLoadBoolPairCode_length] using hPSetPh 0 (by simp)) hFit2 (by rw [htLP]; omega)
  have hFrU : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      rg ≠ fcR2SavePh → rg ≠ regTmp1 → rg ≠ regTmp2 → c_u.data.regs rg = c_in.data.regs rg :=
    fun rg nPh n1 n2 => by dsimp only [c_u, RAMData.set]; rw [Function.update_of_ne nPh]; exact hFrLP rg n1 n2
  have hP1 : (packBits w [b, flip]).length = 1 := by
    rw [packBits_length hw0]; unfold wordsFor
    simp only [Nat.ne_of_gt hw0, ↓reduceIte, List.length_cons, List.length_nil]
    rw [show 2 + w - 1 = 1 + w by omega, Nat.add_div_right 1 hw0, Nat.div_eq_of_lt (by omega)]
  obtain ⟨_, _, _, hRegsC0, _⟩ := flatRamLoad_props hLoad
  obtain ⟨hGU, hParU, hMem2U, _⟩ := fsp_bank2_write2_ok G_geom hP1 hFit2 hLoad hGIn hParIn
    E.hParentPres hMem2In (by simpa [c_u] using hmemLP) (by simpa [c_u] using htcLP) hFrU
  rw [eLP, ePh, flatEvalRAMPhase_eq_runWithin hLoad, bind_assoc, simulateQ_bind, foldSub_bind]
  rw [foldSub_congr_halt (K₂ := fun res st' => match res with
      | some (out, _) => K_halt (decodeOrDefault false out) st'.1
      | none => K_halt false st'.1)
    fun res ⟨s, _⟩ => by cases res <;> simp [simulateQ_pure, foldSub_pure, decodeOrDefault, BitCodec.decode]]
  refine flatR2Phase2_exec_gen E 2 h2Lt (by decide) uFinPC hDonePC R.finishP hDisp2Eq hFinSitesFit
    hDispLe hProgFin (tReserve := 0) (fun out _ st' => K_halt (decodeOrDefault false out) st'.1)
    (fun st' => K_halt false st'.1) (fun _ _ _ _ _ _ h => h) hwPRemLe snap [b, flip] c₀ hLoad hFitsSnap
    hHFin hCanonFin st₀ sessRem₀ cap0 cap1 c_u hGU hParU rfl
    ((hFrU _ (flatCap_ne_ctrl 0 20) (flatCap_ne_sys 0 16) (flatCap_ne_sys 0 17)).trans hC0In)
    ((hFrU _ (flatCap_ne_ctrl 1 20) (flatCap_ne_sys 1 16) (flatCap_ne_sys 1 17)).trans hC1In)
    ((hFrU _ flatCtrl_ne flatCtrl_ne_s flatCtrl_ne_s).trans hBk2In) (by simp [c_u, RAMData.set])
    ((hFrU _ flatCtrl_ne flatCtrl_ne_s flatCtrl_ne_s).trans hCapIn) hCapFit
    (fun i => ((hFrU (embFlatR2 hr₂ i) (embFlatR2_ne_ctrl i) (embFlatR2_ne_s i) (embFlatR2_ne_s i)).trans
      (hR2In i)).trans (congrFun hRegsC0.symm i))
    hMem2U (by dsimp only [c_u]; rw [htLP]; omega)
    fun outBits _ _ _ _ _ st' _ cap0' cap1' c_ex _ _ _ _ _ _ hGEx hParEx hpcEx hC0Ex hC1Ex _ _
      hALEx hAPGeEx hAPEndEx hUnpEx _ _ _ _ hTimeEx =>
      E.hExitH (decodeOrDefault false outBits) st' cap0' cap1' 0 c_ex hGEx hParEx hC0Ex hC1Ex hpcEx
        (by rw [hALEx]; unfold Fits; omega)
        (fun x hx => by rw [hALEx] at hx; have := (Finset.mem_Ico.1 hx).2; omega)
        (by rw [hALEx, hUnpEx]) (by omega) (Nat.zero_le _)

end R2Stage2Runners

end ModelStage2Exec

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
