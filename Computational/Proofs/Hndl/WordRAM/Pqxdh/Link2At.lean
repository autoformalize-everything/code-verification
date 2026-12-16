/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink2Coupling  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Per-Query Answer-Budget Extension of `TransducerLink2` (`Link2At`)

Untrusted, proof-side only (`std3` axioms only). Extends `TransducerLink2Coupling` and
`PqxdhLink2Witness.shcr_exec_thm` (keeping `0 B` diff across all of
`Computational/Proofs/WordRAM/Link/**`) from a uniform scalar answer cap `fun _ => P.n` to an
arbitrary per-query answer-bit budget `ansA : G.Domain → ℕ` with `∀ t, ansA t ≤ P.n` and
`∀ t, P.dAnsBits.length ≤ ansA t`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.Link2At

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  RAMCfg RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMStep RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer
  TwoStageWireSpec capQ₀ decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase packBits
  ramCanonQueriesAt ramCanonQueriesWhere ramInstrPreCost ramKindIO ramLoad ramRunHaltsAt
  ramStep ramStepWithin ramWireMax restrictAnsAt runRAMHandleLoop
  runRAMStage1Loop specAnsAt stepFuel supportAnsAt unifBridge unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (Bytes CryptoWellFormedPrimitivesδ KemShCr KemShCrAdv PrimBaseSpec
  Primitives QueryBudget Setup isPrimQuery₀ kyberPkLen primBaseImpl
  primImpl primQueryBudget primSpec sampleKemKeyGen)
open _root_.SignalPqxdh.Security.RAM (shcrAdvOf shcrWire)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhAddrBudget pqxdhTimeH primAnsBudget
  ramWireMin)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_prod_len
  primImpl_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded PrimAnsHonest
  RAMPhaseHaltsAt RAMStage1ChainHaltsByKind RAMStage1LoopHaltsByKind RAMStage2DoneHaltsByKind
  RAMStage2PostLoopHaltsByKind ShcrIn₁Honest ShcrIn₂Honest isGameKind
  isQueryBoundP_mono_pred pqPrimAnsBudget supportHonest)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec ramExec_step ramRunPhase_eq_ramExec
  ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (IsRelocPreservedReg RAMDataFits capReg
  capReg_ne_fA capReg_ne_other_sys fR fR_ne_fA isRelocPreservedReg_fA isRelocPreservedReg_sys
  linkRegs packBits_length packBits_nil ramDataFits_empty ramRunHaltsAt_of_supportAnsAt regALen
  regAOut regAPtr regBank regBankSz regCap0 regCur regOne regOutLen regOutPtr regPaused regRetIdx
  regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR
  unpackWords_congr unpackWords_length wordsFor_le_self wordsFor_mono writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AnswersFitAt CoupPure Link2Params
  advQuerySitesAux adv_step_classify_at allQueriesShortUnderAt_of_answersFitAt compileAdvUnit copyMemRange
  coupPure_simulateQ_of_ansAt embA2 embA2_injective embA2_ne_abortLen embA2_ne_abortPtr
  eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left eqOnAnsAt_queryBind_inr_left linkProg1
  linkProg1_segments linkProg2 linkProg2_segments np_ramRunHaltsAt_iff ramCanonQueriesAt_at_query
  ramCanonQueriesAt_of_det ramCanonQueriesAt_of_rand regAbortLen regAbortPtr)
open Computational.Proofs.WordRAM.Link.TransducerLink2Exec (PrimLink2Layout PrimStepBudget
  advCompOfCfg bootAndPre2_done_exec bootAndPre2_paused_exec bootAndPreInit1_exec chDoneExit1_exec
  decodeAdvRes evalOracleRAM_eq_advCompOfCfg finExit2_exec mkPrimLink2Layout mkPrimStepBudget
  ramPhaseHaltsAt_to_ramRunHaltsAt segFinPrep2_exec segHAndFinPrep2_from_h_exec segHPre1_exec
  segPostInit1_exec segPostPost2_exec segPostPre1_cont_exec segPostPre1_pause_exec segPostRes2_exec
  segQPre1_pos_exec segQPre2_pos_exec stepFuel_le_unif)
open Computational.Proofs.WordRAM.Link.TransducerLink2Coupling (MidRelDone Stage2ExitRel
  TwoStageNativeWire eval12_isQueryBoundP_min nextAdvCfg relocPhase_coup_step
  shortAnsNonemptyAt_pqPrim simulateQ_unifBridge support_primBaseImpl_subset_honest)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (isQueryBoundP_of_bind_left
  isQueryBoundP_of_bind_right_mem_support kemShCr_eq_of_primBaseImpl_coup linkChooseW linkFindW
  mkPrimLink2Params mkShcrNat pqPrimAnsBudget_eq_primAnsBudget simulateQ_capQ_eq_of_restrictAnsAt)

local macro "tl2a_nmem" : tactic =>
  `(tactic| (
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
    try dsimp only [regZero, regOne, regW, regBank, regBankSz, regStage,
      regCap0, NativePhaseReloc.regCap1, NativePhaseReloc.regCap2, NativePhaseReloc.regCap3,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regPaused, regSrcB, regCur, regTmp1, regTmp2, regTmp3]
    repeat' (apply And.intro)
    all_goals (first
      | exact embA2_ne_abortPtr _
      | exact (embA2_ne_abortPtr _).symm
      | exact embA2_ne_abortLen _
      | exact (embA2_ne_abortLen _).symm
      | (try dsimp only [embA2, regAbortPtr, regAbortLen]
         first
          | (apply sysReg_ne; decide)
          | exact sysReg_ne_fA _ _ _
          | exact (sysReg_ne_fA _ _ _).symm
          | exact sysReg_ne_fR _ _ _
          | exact (sysReg_ne_fR _ _ _).symm
          | exact capReg_ne_fA _ _
          | exact (capReg_ne_fA _ _).symm
          | (apply capReg_ne_other_sys; decide)
          | (apply Ne.symm; apply capReg_ne_other_sys; decide)
          | exact fR_ne_fA _ _
          | exact (fR_ne_fA _ _).symm
          | assumption))))

private theorem queryBind_eq_liftM_bind {ιS : Type} {S : OracleSpec ιS} {α : Type}
    (i : S.Domain) (k : S.Range i → OracleComp S α) :
    OracleComp.queryBind i k = (liftM (S.query i) >>= k) := rfl

/-! ## §1. Monotonicity across Per-Query Answer Budgets (`ans₁ ≤ ans₂`) -/

private theorem shortAnsAt_mono {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ans₁ ans₂ : G.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    (q : G.Domain) (a : G.Range q) (h : ShortAnsAt G ans₁ q a) :
    ShortAnsAt G ans₂ q a := by
  unfold ShortAnsAt at h ⊢; have := hLe q; omega

theorem supportAnsAt_mono {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ans₁ ans₂ : G.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    {α : Type} (M : OracleComp (unifSpec + G) α) :
    supportAnsAt (spec := G) ans₁ M ⊆ supportAnsAt (spec := G) ans₂ M := by
  induction M using OracleComp.inductionOn with
  | pure _ => exact Set.Subset.rfl
  | query_bind i _ ih =>
      intro y hy; dsimp only [supportAnsAt] at hy ⊢
      rw [simulateQ_bind, mem_support_bind_iff] at hy ⊢
      obtain ⟨u, hu, hyu⟩ := hy
      refine ⟨u, ?_, ih u hyu⟩
      rcases i with _ | gq
      · simp [restrictAnsAt]
      · rw [simulateQ_spec_query] at hu ⊢; dsimp only [restrictAnsAt] at hu ⊢
        rw [support_map] at hu ⊢
        obtain ⟨⟨a, ha⟩, _, rfl⟩ := hu
        exact ⟨⟨a, shortAnsAt_mono hLe gq a ha⟩, by simp, rfl⟩

theorem ramRunHaltsAt_mono_ans {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r w maxT Q Sp : ℕ} {p : RAMProgram r} {ans₁ ans₂ : G.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hLe : ∀ q, ans₁ q ≤ ans₂ q) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt G w p maxT Q Sp ans₂ memOK post fuel c →
      ramRunHaltsAt G w p maxT Q Sp ans₁ memOK post fuel c
  | 0, _, h => h
  | fuel + 1, _, ⟨h1, h2, h3, h4, h5, hStep⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hst' := hStep st (supportAnsAt_mono hLe _ hst)
        cases st with
        | next c' => exact ramRunHaltsAt_mono_ans hLe fuel c' hst'
        | _ => exact hst'⟩

theorem ramCanonQueriesWhere_mono_ans {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r w maxT : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ans₁ ans₂ : G.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere G w qBufOK p maxT ans₂ fuel c →
      ramCanonQueriesWhere G w qBufOK p maxT ans₁ fuel c
  | 0, _, _ => trivial
  | fuel + 1, _, ⟨hQ, hStep⟩ =>
      ⟨hQ, fun st hst => by
        have hst' := hStep st (supportAnsAt_mono hLe _ hst)
        cases st with
        | next c' => exact ramCanonQueriesWhere_mono_ans hLe fuel c' hst'
        | _ => trivial⟩

theorem eqOnAnsAt_mono_ans {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ans₁ ans₂ : G.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) {α : Type} :
    ∀ {oa₁ oa₂ : OracleComp (unifSpec + G) α},
      eqOnAnsAt (spec := G) ans₂ oa₁ oa₂ →
      eqOnAnsAt (spec := G) ans₁ oa₁ oa₂
  | .pure _, _, hEq => by obtain rfl := (eqOnAnsAt_pure_left hEq).symm; rfl
  | .queryBind (.inl u) k₁, _, hEq => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      unfold eqOnAnsAt
      rw [queryBind_eq_liftM_bind, queryBind_eq_liftM_bind, simulateQ_bind, simulateQ_bind]
      exact bind_congr fun r => eqOnAnsAt_mono_ans hLe (hk r)
  | .queryBind (.inr t) k₁, _, hEq => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      unfold eqOnAnsAt
      rw [queryBind_eq_liftM_bind, queryBind_eq_liftM_bind, simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
      dsimp only [restrictAnsAt]
      rw [map_eq_bind_pure_comp, bind_assoc, bind_assoc]
      exact bind_congr fun ⟨a, ha₁⟩ => by
        simp only [Function.comp, pure_bind]
        exact eqOnAnsAt_mono_ans hLe (hk a (shortAnsAt_mono hLe t a ha₁))

private theorem ramRunHaltsAt_mono_post {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxT Q Sp : ℕ} {p : RAMProgram r} {ansBudget : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    (hImp : ∀ out snap, post₁ out snap → post₂ out snap) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt W w p maxT Q Sp ansBudget memOK post₁ fuel c →
      ramRunHaltsAt W w p maxT Q Sp ansBudget memOK post₂ fuel c
  | 0, _, h => h
  | fuel + 1, _, ⟨h1, h2, h3, h4, h5, hStep⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hst' := hStep st hst
        cases st with
        | fault => exact hst'
        | next c' => exact ramRunHaltsAt_mono_post hImp fuel c' hst'
        | halt out _ => exact ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1, hImp out _ hst'.2.2.2.2⟩⟩

/-! ## §2. Per-Query Two-Stage Certificates (`RAMStage*HaltsByKindAt` & `RAMStage*HonestRespAt`) -/

section Stage2Defs

variable {ιG ιW₁ ιW₂ ιT : Type}
  {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
  {In₁ Ch In₂ aIn aOut Out : Type}
  [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
  (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
  (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K : ℕ)

/-- Stage-2 post-resume worst-case halting certificate strengthened with `outBits.length ≤ ansA t`. -/
@[expose] def RAMStage2PostLoopHaltsByKindAt
    (qPostK : Fin K → ℕ) (qFin n S : ℕ) (ansA : G.Domain → ℕ) (ansW₂ : W_chal₂.Domain → ℕ)
    (x₂ : In₂) : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₂ wd M R.finishP R.tFin qFin S ansW₂
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ out tail, w.cOut.decode outBits = some (out, tail)))
          snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₂ wd M R.finishP R.tFin qFin S ansW₂
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ out tail, w.cOut.decode outBits = some (out, tail)))
          snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        RAMPhaseHaltsAt W_chal₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t)
          (qPostK k) S ansW₂
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            outBits = BitCodec.encode (w.game.decR t outBits) ∧
            outBits.length ≤ ansA t ∧
            RAMStage2PostLoopHaltsByKindAt qPostK qFin n S ansA ansW₂ x₂ fuel
              (Function.update rem k (rem k - 1)) snap')
          snap (w.game.encQ t))

/-- Stage-2 `resumeP` + post-loop halting certificate strengthened with `respBits.length ≤ ansA t`. -/
@[expose] def RAMStage2PausedHaltsByKindAt
    (qFuel₂ : ℕ) (rem : Fin K → ℕ) (qRes : ℕ) (qPostK : Fin K → ℕ) (qFin n nIO S : ℕ)
    (ansA : G.Domain → ℕ) (ansW₂ : W_chal₂.Domain → ℕ) (t : G.Domain)
    (snap : RAMSnapshot R.r) : Prop :=
  ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ nIO →
    RAMPhaseHaltsAt W_chal₂ wd M R.resumeP R.tRes qRes S ansW₂
      (fun respBits snap₁ =>
        (∀ a ∈ snap₁.touched, a < S) ∧
        respBits = BitCodec.encode (w.game.decR t respBits) ∧
        respBits.length ≤ ansA t ∧
        RAMStage2PostLoopHaltsByKindAt w R wd M K qPostK qFin n S ansA ansW₂ x₂ qFuel₂ rem snap₁)
      snap (w.cIn₂.encode x₂)

/-- Honest-challenger Stage-2 post-resume canonicality & `≤ ansA t` fit. -/
@[expose] def RAMStage2PostLoopHonestRespAt
    (n : ℕ) (ansA : G.Domain → ℕ)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop) :
    ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, _ => True
  | fuel + 1, rem, snap =>
      ∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        ∀ p ∈ supportHonest honestW₂
            (evalRAMPhase (spec := W_chal₂) wd M R.handlePostP
              (stepFuel wd R.tPost R.tPostK w.game t) snap (w.game.encQ t)),
          p.1 = BitCodec.encode (w.game.decR t p.1) ∧
          p.1.length ≤ ansA t ∧
          RAMStage2PostLoopHonestRespAt n ansA honestW₂ fuel
            (Function.update rem k (rem k - 1)) p.2

/-- Honest-challenger Stage-2 `resumeP` + post-loop canonicality & `≤ ansA t` fit. -/
@[expose] def RAMStage2PausedHonestRespAt
    (qFuel₂ : ℕ) (rem : Fin K → ℕ) (n : ℕ) (ansA : G.Domain → ℕ)
    (honestIn₂ : Ch → In₂ → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop)
    (ch : Ch) (t : G.Domain) (snap : RAMSnapshot R.r) : Prop :=
  ∀ x₂ : In₂, honestIn₂ ch x₂ →
    ∀ p₁ ∈ supportHonest honestW₂
        (evalRAMPhase (spec := W_chal₂) wd M R.resumeP R.tRes snap (w.cIn₂.encode x₂)),
      p₁.1 = BitCodec.encode (w.game.decR t p₁.1) ∧
      p₁.1.length ≤ ansA t ∧
      RAMStage2PostLoopHonestRespAt w R wd M K n ansA honestW₂ qFuel₂ rem p₁.2

end Stage2Defs

section Stage1Defs

variable {ιG ιW₁ ιW₂ ιT : Type}
  {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
  {In₁ Ch In₂ aIn aOut Out : Type}
  [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
  [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
  (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
  (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K : ℕ)

/-- Coupled Stage-1 + Stage-2 halting certificate strengthened with `respBits.length ≤ ansA t`. -/
@[expose] def RAMStage1LoopHaltsByKindAt
    (qFuel₂ qCD qRes qFin : ℕ) (qPreK qPostK : Fin K → ℕ) (n nIO S : ℕ)
    (ansA : G.Domain → ℕ) (ansW₁ : W_chal₁.Domain → ℕ) (ansW₂ : W_chal₂.Domain → ℕ)
    (chOK : Ch → Prop := fun _ => True) : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₁ wd M R.chDoneP R.tCD qCD S ansW₁
          (fun chBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
            RAMStage2DoneHaltsByKind w R wd M qFin nIO S ansW₂ b snap')
          snap (w.cAOut.encode b)
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsAt W_chal₁ wd M R.chDoneP R.tCD qCD S ansW₁
          (fun chBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
            RAMStage2DoneHaltsByKind w R wd M qFin nIO S ansW₂ b snap')
          snap (w.cAOut.encode b)) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        RAMPhaseHaltsAt W_chal₁ wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game t)
          (qPreK k) S ansW₁
          (fun outBits snap' =>
            (∀ a ∈ snap'.touched, a < S) ∧
            match outBits with
            | true :: chBits =>
                (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
                RAMStage2PausedHaltsByKindAt w R wd M K qFuel₂
                  (Function.update rem k (rem k - 1)) qRes qPostK qFin n nIO S ansA ansW₂ t snap'
            | false :: respBits =>
                respBits = BitCodec.encode (w.game.decR t respBits) ∧
                respBits.length ≤ ansA t ∧
                RAMStage1LoopHaltsByKindAt qFuel₂ qCD qRes qFin qPreK qPostK
                  n nIO S ansA ansW₁ ansW₂ chOK fuel (Function.update rem k (rem k - 1)) snap'
            | [] => False)
          snap (w.game.encQ t))

/-- End-to-end 2-stage worst-case per-kind halting certificate with per-query answer bound `ansA`. -/
@[expose] def RAMStage1ChainHaltsByKindAt
    (qFuel₁ qFuel₂ : ℕ) (counts : Fin K → ℕ) (qInit qCD qRes qFin : ℕ)
    (qPreK qPostK : Fin K → ℕ) (n nIO S : ℕ) (ansA : G.Domain → ℕ)
    (ansW₁ : W_chal₁.Domain → ℕ) (ansW₂ : W_chal₂.Domain → ℕ)
    (chOK : Ch → Prop := fun _ => True) : Prop :=
  ∀ x₁ : In₁, (w.cIn₁.encode x₁).length ≤ nIO →
    RAMPhaseHaltsAt W_chal₁ wd M R.initP R.tInit qInit S ansW₁
      (fun outBits snap₀ =>
        (∀ a ∈ snap₀.touched, a < S) ∧
        (∃ a tail, w.cAIn.decode outBits = some (a, tail)) ∧
        RAMStage1LoopHaltsByKindAt w R wd M K qFuel₂ qCD qRes qFin qPreK qPostK
          n nIO S ansA ansW₁ ansW₂ chOK qFuel₁ counts snap₀)
      (RAMSnapshot.empty R.r) (w.cIn₁.encode x₁)

/-- Honest-challenger Stage-1 + Stage-2 canonicality & `≤ ansA t` fit. -/
@[expose] def RAMStage1LoopHonestRespAt
    (qFuel₂ n : ℕ) (ansA : G.Domain → ℕ) (honestIn₂ : Ch → In₂ → Prop)
    (honestW₁ : (q : W_chal₁.Domain) → W_chal₁.Range q → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop)
    (chOK : Ch → Prop := fun _ => True) : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop
  | 0, _, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        ∀ p ∈ supportHonest honestW₁
            (evalRAMPhase (spec := W_chal₁) wd M R.chDoneP R.tCD snap (w.cAOut.encode b)),
          chOK (w.cCh.decodeOut p.1)
  | fuel + 1, rem, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        ∀ p ∈ supportHonest honestW₁
            (evalRAMPhase (spec := W_chal₁) wd M R.chDoneP R.tCD snap (w.cAOut.encode b)),
          chOK (w.cCh.decodeOut p.1)) ∧
      (∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        ∀ p ∈ supportHonest honestW₁
            (evalRAMPhase (spec := W_chal₁) wd M R.handlePreP
              (stepFuel wd R.tPre R.tPreK w.game t) snap (w.game.encQ t)),
          match p.1 with
          | true :: chBits =>
              chOK (w.cCh.decodeOut chBits) ∧
              RAMStage2PausedHonestRespAt w R wd M K qFuel₂ (Function.update rem k (rem k - 1))
                n ansA honestIn₂ honestW₂ (w.cCh.decodeOut chBits) t p.2
          | false :: respBits =>
              respBits = BitCodec.encode (w.game.decR t respBits) ∧
              respBits.length ≤ ansA t ∧
              RAMStage1LoopHonestRespAt qFuel₂ n ansA honestIn₂ honestW₁ honestW₂ chOK
                fuel (Function.update rem k (rem k - 1)) p.2
          | [] => False)

/-- End-to-end honest-challenger 2-stage game-response canonicality & `≤ ansA t` fit. -/
@[expose] def RAMStage1ChainHonestRespAt
    (qFuel₁ qFuel₂ : ℕ) (counts : Fin K → ℕ) (n : ℕ) (ansA : G.Domain → ℕ)
    (honestIn₁ : In₁ → Prop) (honestIn₂ : Ch → In₂ → Prop)
    (honestW₁ : (q : W_chal₁.Domain) → W_chal₁.Range q → Prop)
    (honestW₂ : (q : W_chal₂.Domain) → W_chal₂.Range q → Prop)
    (chOK : Ch → Prop := fun _ => True) : Prop :=
  ∀ x₁ : In₁, honestIn₁ x₁ →
    ∀ p₀ ∈ supportHonest honestW₁
        (evalRAMPhase (spec := W_chal₁) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
          (w.cIn₁.encode x₁)),
      RAMStage1LoopHonestRespAt w R wd M K qFuel₂ n ansA honestIn₂ honestW₁ honestW₂ chOK
        qFuel₁ counts p₀.2

end Stage1Defs

/-! ## §3. Internal Per-Query Clamping & Forgetting Helpers -/

private theorem ramPhaseHaltsAt_mono {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r wd' T' Q S' : ℕ} {M' : RAMMacros} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {post₁ post₂ : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hImp : ∀ out snap', post₁ out snap' → post₂ out snap')
    (h : RAMPhaseHaltsAt W wd' M' p T' Q S' ansW post₁ snap bs) :
    RAMPhaseHaltsAt W wd' M' p T' Q S' ansW post₂ snap bs := fun o ho =>
  let ⟨out, c, hEq, hT, hQ, hSp, hP⟩ := h o ho
  ⟨out, c, hEq, hT, hQ, hSp, hImp out ⟨c.data, c.touched⟩ hP⟩

section ToPlainPriv

variable {ιG : Type} {G : OracleSpec ιG} [∀ t : G.Domain, BitCodec (G.Range t)]
  {g : GameWireCodec G} {R : TwoStageRAMTransducer} {wd qFin n S : ℕ}
  {qPostK : Fin 2 → ℕ} {ansA : G.Domain → ℕ}

private theorem postLoopHaltsAt_toPlain {x₂ : Bytes × Bytes} :
    ∀ {fuel : ℕ} {rem : Fin 2 → ℕ} {snap : RAMSnapshot R.r},
      RAMStage2PostLoopHaltsByKindAt (shcrWire g) R wd RAMMacros.none 2 qPostK qFin n S ansA pqPrimAnsBudget x₂ fuel rem snap →
      RAMStage2PostLoopHaltsByKind (shcrWire g) R wd RAMMacros.none 2 qPostK qFin n S pqPrimAnsBudget x₂ fuel rem snap
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨hFin, hStep⟩ =>
      ⟨hFin, fun t k hk hPos hLen =>
        ramPhaseHaltsAt_mono (fun _ _ ⟨h1, h2, _, h4⟩ => ⟨h1, h2, postLoopHaltsAt_toPlain h4⟩)
          (hStep t k hk hPos hLen)⟩

private theorem stage1LoopHaltsAt_toPlain {qFuel₂ qCD qRes nIO : ℕ} {qPreK : Fin 2 → ℕ} :
    ∀ {fuel : ℕ} {rem : Fin 2 → ℕ} {snap : RAMSnapshot R.r},
      RAMStage1LoopHaltsByKindAt (shcrWire g) R wd RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK
        n nIO S ansA pqPrimAnsBudget pqPrimAnsBudget (fun _ => True) fuel rem snap →
      RAMStage1LoopHaltsByKind (shcrWire g) R wd RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK
        n nIO S pqPrimAnsBudget pqPrimAnsBudget (fun _ => True) fuel rem snap
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨hCD, hStep⟩ =>
      ⟨hCD, fun t k hk hPos hLen =>
        ramPhaseHaltsAt_mono (fun out _ ⟨h1, h2⟩ => ⟨h1, by
          cases out with
          | nil => exact h2
          | cons b _ => cases b with
            | false => exact ⟨h2.1, stage1LoopHaltsAt_toPlain h2.2.2⟩
            | true => exact ⟨h2.1, fun x₂ hx₂ =>
                ramPhaseHaltsAt_mono (fun _ _ ⟨a, b, _, d⟩ => ⟨a, b, postLoopHaltsAt_toPlain d⟩)
                  (h2.2 x₂ hx₂)⟩⟩)
          (hStep t k hk hPos hLen)⟩

private theorem stage1ChainHaltsAt_toPlain {qFuel₁ qFuel₂ qInit qCD qRes nIO : ℕ} {counts qPreK : Fin 2 → ℕ}
    (h : RAMStage1ChainHaltsByKindAt (shcrWire g) R wd RAMMacros.none 2 qFuel₁ qFuel₂ counts qInit qCD qRes qFin
      qPreK qPostK n nIO S ansA pqPrimAnsBudget pqPrimAnsBudget (fun _ => True)) :
    RAMStage1ChainHaltsByKind (shcrWire g) R wd RAMMacros.none 2 qFuel₁ qFuel₂ counts qInit qCD qRes qFin
      qPreK qPostK n nIO S pqPrimAnsBudget pqPrimAnsBudget (fun _ => True) :=
  fun x₁ hx₁ => ramPhaseHaltsAt_mono (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, stage1LoopHaltsAt_toPlain h3⟩) (h x₁ hx₁)

end ToPlainPriv

section ClampPriv

variable {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
  [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)]

private def clampGameAnsAt (ansA : G.Domain → ℕ) (ans₀ : (t : G.Domain) → G.Range t) {α : Type} :
    OracleComp (unifSpec + G) α → OracleComp (unifSpec + G) α
  | .pure x => .pure x
  | .queryBind (.inl u) k => .queryBind (.inl u) fun r => clampGameAnsAt ansA ans₀ (k r)
  | .queryBind (.inr t) k =>
      .queryBind (.inr t) fun (a : G.Range t) =>
        clampGameAnsAt ansA ans₀ (k (if (BitCodec.encode a).length ≤ ansA t then a else ans₀ t))

section ClampBounds

variable (hSig : ∀ (q : G.Domain) (a : G.Range q),
    BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
  {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t}
include hSig

private theorem clampGameAnsAt_eqOnAnsAt {α : Type} :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G) α),
      eqOnAnsAt (spec := G) ansA oa₁ oa₂ → eqOnAnsAt (spec := G) ansA (clampGameAnsAt ansA ans₀ oa₁) oa₂
  | .pure _, _, hEq => by obtain rfl := (eqOnAnsAt_pure_left hEq).symm; rfl
  | .queryBind (.inl _) k₁, _, hEq => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      unfold eqOnAnsAt; simp only [clampGameAnsAt, queryBind_eq_liftM_bind, simulateQ_bind]
      exact bind_congr fun r => clampGameAnsAt_eqOnAnsAt (k₁ r) (k₂ r) (hk r)
  | .queryBind (.inr t) k₁, _, hEq => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      unfold eqOnAnsAt; dsimp only [clampGameAnsAt]
      rw [queryBind_eq_liftM_bind, queryBind_eq_liftM_bind, simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
      dsimp only [restrictAnsAt]; rw [map_eq_bind_pure_comp, bind_assoc, bind_assoc]
      refine bind_congr fun ⟨(a : G.Range t), ha⟩ => ?_; simp only [Function.comp, pure_bind]
      have hle : (BitCodec.encode a).length ≤ ansA t := by
        unfold ShortAnsAt at ha; rw [hSig, List.length_append] at ha; omega
      simp only [hle, ↓reduceIte]; exact clampGameAnsAt_eqOnAnsAt (k₁ a) (k₂ a) (hk a ha)

section ClampBoundsFb

variable {dAnsBits : List Bool}
  (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
  (hFbAns : ∀ t : G.Domain, dAnsBits.length ≤ ansA t)
include hAns₀ hFbAns

private theorem clampGameAnsAt_shortAns (t : G.Domain) (a : G.Range t) :
    ShortAnsAt G ansA t (if (BitCodec.encode a).length ≤ ansA t then a else ans₀ t) := by
  unfold ShortAnsAt; rw [hSig, List.length_append]
  split_ifs with hle
  · omega
  · have : (BitCodec.encode (ans₀ t)).length ≤ ansA t := by rw [← hAns₀ t]; exact hFbAns t
    omega

private theorem clampGameAnsAt_isQueryBoundP (P : (unifSpec + G).Domain → Prop) [DecidablePred P] {α : Type} :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G) α) {m : ℕ},
      eqOnAnsAt (spec := G) ansA oa₁ oa₂ → IsQueryBoundP oa₂ P m → IsQueryBoundP (clampGameAnsAt ansA ans₀ oa₁) P m
  | .pure _, _, _, _, _ => isQueryBoundP_pure _ _ _
  | .queryBind (.inl _) k₁, _, _, hEq, hB => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      simp only [clampGameAnsAt, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hB ⊢
      exact ⟨hB.1, fun r => clampGameAnsAt_isQueryBoundP P (k₁ r) (k₂ r) (hk r) (hB.2 r)⟩
  | .queryBind (.inr t) k₁, _, _, hEq, hB => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      simp only [clampGameAnsAt, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hB ⊢
      exact ⟨hB.1, fun a => clampGameAnsAt_isQueryBoundP P _ _
        (hk _ (clampGameAnsAt_shortAns hSig hAns₀ hFbAns t a)) (hB.2 _)⟩

private theorem clampGameAnsAt_allGameQueriesFit {n : ℕ} {α : Type} :
    ∀ (oa₁ oa₂ : OracleComp (unifSpec + G) α),
      eqOnAnsAt (spec := G) ansA oa₁ oa₂ → AllGameQueriesFit n oa₂ → AllGameQueriesFit n (clampGameAnsAt ansA ans₀ oa₁)
  | .pure _, _, _, _ => trivial
  | .queryBind (.inl _) k₁, _, hEq, hFit => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inl_left hEq
      exact fun r => clampGameAnsAt_allGameQueriesFit (k₁ r) (k₂ r) (hk r) (hFit r)
  | .queryBind (.inr t) k₁, _, hEq, hFit => by
      obtain ⟨k₂, rfl, hk⟩ := eqOnAnsAt_queryBind_inr_left hEq
      exact ⟨hFit.1, fun a => clampGameAnsAt_allGameQueriesFit _ _
        (hk _ (clampGameAnsAt_shortAns hSig hAns₀ hFbAns t a)) (hFit.2 _)⟩

private theorem clampGameAnsAt_advGameBounded
    {g : GameWireCodec G} {qFuel : ℕ} {counts : Fin 2 → ℕ} {n : ℕ}
    {oa₁ oa₂ : OracleComp (unifSpec + G) Bool}
    (hEq : eqOnAnsAt (spec := G) ansA oa₁ oa₂) (hB : AdvGameBounded g qFuel counts n oa₂) :
    AdvGameBounded g qFuel counts n (clampGameAnsAt ansA ans₀ oa₁) :=
  ⟨clampGameAnsAt_isQueryBoundP hSig hAns₀ hFbAns _ oa₁ oa₂ hEq hB.1,
   fun k => clampGameAnsAt_isQueryBoundP hSig hAns₀ hFbAns _ oa₁ oa₂ hEq (hB.2.1 k),
   clampGameAnsAt_allGameQueriesFit hSig hAns₀ hFbAns oa₁ oa₂ hEq hB.2.2⟩

end ClampBoundsFb

end ClampBounds

section ClampAdv

variable {r_A w T_A : ℕ} {ansA : G.Domain → ℕ} {ans₀ : (t : G.Domain) → G.Range t}
  {p_A : RAMProgram r_A} {dAOut : Bool}

private abbrev clampAdv (ansA : G.Domain → ℕ) (ans₀ : (t : G.Domain) → G.Range t)
    (w : ℕ) (p_A : RAMProgram r_A) (dAOut : Bool) (T_A : ℕ) (c_A : RAMCfg r_A) : OracleComp (unifSpec + G) Bool :=
  clampGameAnsAt ansA ans₀ (advCompOfCfg w p_A dAOut T_A c_A)

private theorem clampAdvCompAt_detStep {c_A c_A' : RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A'))
    (htLt : c_A.time < T_A) :
    clampAdv ansA ans₀ w p_A dAOut T_A c_A = clampAdv ansA ans₀ w p_A dAOut T_A c_A' := by
  unfold clampAdv advCompOfCfg; rw [ramExec_step (spec := G) w p_A T_A c_A htLt, hSW, pure_bind]

private theorem clampAdvCompAt_randStep {c_A : RAMCfg r_A}
    {s : Fin r_A} {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) :
          OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
        fun v => pure (.next (c_A_next v))))
    (htLt : c_A.time < T_A) :
    clampAdv ansA ans₀ w p_A dAOut T_A c_A =
      OracleComp.queryBind (spec := unifSpec + G) (.inl (c_A.data.regs s))
        fun v => clampAdv ansA ans₀ w p_A dAOut T_A (c_A_next v) := by
  have hEx : advCompOfCfg (G := G) w p_A dAOut T_A c_A =
      OracleComp.queryBind (spec := unifSpec + G) (.inl (c_A.data.regs s))
        fun v => advCompOfCfg w p_A dAOut T_A (c_A_next v) := by
    unfold advCompOfCfg; rw [ramExec_step (spec := G) w p_A T_A c_A htLt, hSW, bind_assoc, map_bind]
    simp only [pure_bind]; rfl
  unfold clampAdv; rw [hEx]; rfl

private theorem clampAdvCompAt_haltSite {b : Bool} {rem outBits : List Bool} {c_A c_A' : RAMCfg r_A}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.halt outBits c_A'))
    (htLt : c_A.time < T_A) (hDec : BitCodec.decode (α := Bool) outBits = some (b, rem)) :
    clampAdv ansA ans₀ w p_A dAOut T_A c_A = .pure b := by
  have hEx : advCompOfCfg (G := G) w p_A dAOut T_A c_A = .pure b := by
    unfold advCompOfCfg
    rw [ramExec_step (spec := G) w p_A T_A c_A htLt, hSW, pure_bind, map_eq_bind_pure_comp, pure_bind]
    simp only [Function.comp, decodeAdvRes, hDec]; rfl
  unfold clampAdv; rw [hEx]; rfl

private theorem clampAdvCompAt_querySite
    (hSig : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    {dAnsBits : List Bool} (hAns₀ : ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hFbAns : ∀ t : G.Domain, dAnsBits.length ≤ ansA t)
    {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A} {gq : G.Domain} {rem : List Bool}
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A)
    (hFitQ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDec : BitCodec.decode (α := G.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem))
    (hShortStep : ∀ ans : G.Range gq, ShortAnsAt G ansA gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'); let ws := packBits w bits
      Fits w bits.length ∧ Fits w (c_A.data.regs outR + ws.length) ∧
        c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length ≤ T_A) :
    clampAdv ansA ans₀ w p_A dAOut T_A c_A =
      OracleComp.queryBind (spec := unifSpec + G) (.inr gq) fun (a : G.Range gq) =>
        clampAdv ansA ans₀ w p_A dAOut T_A
          (nextAdvCfg w c_A ptr len outR outLen gq
            (if (BitCodec.encode a).length ≤ ansA gq then a else ans₀ gq)) := by
  have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
  let rawCont : G.Range gq → OracleComp (unifSpec + G) Bool := fun a =>
    let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'); let wL := packBits w b
    if Fits w b.length ∧ Fits w (c_A.data.regs outR + wL.length) then
      if c_A.time + 1 + wordsFor w (c_A.data.regs len) + wL.length ≤ T_A then
        advCompOfCfg w p_A dAOut T_A (nextAdvCfg w c_A ptr len outR outLen gq a)
      else pure dAOut
    else pure dAOut
  have hAdvEq : advCompOfCfg w p_A dAOut T_A c_A =
      OracleComp.queryBind (spec := unifSpec + G) (.inr gq) rawCont := by
    unfold advCompOfCfg; rw [ramExec_step (spec := G) w p_A T_A c_A (by omega)]
    unfold ramStepWithin ramStep
    simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc, map_bind]
    rw [queryBind_eq_liftM_bind]; refine bind_congr fun a => ?_; dsimp only [rawCont, nextAdvCfg]
    by_cases h1 : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')).length ∧
        Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length)
    · by_cases h2 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
          (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length ≤ T_A <;>
        simp [h1, h2, advCompOfCfg, decodeAdvRes, Finset.union_assoc]
    · simp [h1, decodeAdvRes]
  unfold clampAdv; rw [hAdvEq]; dsimp only [clampGameAnsAt]; congr 1; funext a
  obtain ⟨hF1, hF2, hT⟩ := hShortStep _ (clampGameAnsAt_shortAns hSig hAns₀ hFbAns gq a)
  exact congrArg (clampGameAnsAt ansA ans₀) (by dsimp only [rawCont]; simp [hF1, hF2, hT])

end ClampAdv

end ClampPriv

/-! ## §4. Stage-1 & Stage-2 `CoupPure` Simulation at `ansA` -/

private theorem one_le_wordsFor {w len : ℕ} (hw : 0 < w) (hPos : 1 ≤ len) :
    1 ≤ wordsFor w len := by
  unfold wordsFor; rw [ite_eq_right_iff.2 fun h => by omega]
  exact (Nat.le_div_iff_mul_le hw).2 (by omega)

private theorem ptr_add_wordsFor_le_of_Ico {w ptr len B : ℕ} (hw : 0 < w) (hPos : 1 ≤ len)
    (hRange : ∀ x ∈ Finset.Ico ptr (ptr + wordsFor w len), x < B) :
    ptr + wordsFor w len ≤ B := by
  have := one_le_wordsFor hw hPos
  have := hRange (ptr + wordsFor w len - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega

private theorem writeWords_congr_at {m₁ m₂ : ℕ → ℕ} {outR a : ℕ} {ws : List ℕ}
    (hm : m₁ a = m₂ a) : writeWords m₁ outR ws a = writeWords m₂ outR ws a := by
  by_cases hIn : outR ≤ a ∧ a < outR + ws.length
  · obtain ⟨idx, hidx, rfl⟩ : ∃ idx < ws.length, a = outR + idx := ⟨a - outR, by omega, by omega⟩
    rw [writeWords_in _ _ _ idx hidx, writeWords_in _ _ _ idx hidx]
  · rw [writeWords_out _ _ _ a (by omega), writeWords_out _ _ _ a (by omega), hm]

private theorem cap_inl_query_unwrap {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {n : ℕ}
    {k : unifSpec.Range n → OracleComp (unifSpec + W) α} {b : ℕ}
    (h : IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
        (query (spec := unifSpec + W) (.inl n) >>= k)) (fun q => q.isRight = true) b)
    (v : unifSpec.Range n) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) (k v))
      (fun q => q.isRight = true) b := by
  rw [simulateQ_bind, simulateQ_HasQuery_query] at h; dsimp only [restrictAnsAt] at h
  change IsQueryBoundP (liftM ((unifSpec + specAnsAt W ansW).query (.inl n)) >>= _) _ _ at h
  rw [isQueryBoundP_query_bind_iff] at h
  simp only [Sum.isRight_inl, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
    true_and] at h
  exact h v

private theorem remUpd_of_querySite {ιG : Type} {G : OracleSpec ιG} {g : GameWireCodec G}
    {rem : Fin 2 → ℕ} {gq : G.Domain} {k_kind : Fin 2} (hkEq : k_kind.val = g.kind gq)
    {k_cont : G.Range gq → OracleComp (unifSpec + G) Bool} {oa : OracleComp (unifSpec + G) Bool}
    (hEq : oa = OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont)
    (hRem : ∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind g k.val q = true) (rem k)) :
    0 < rem k_kind ∧
      ∀ (a : G.Range gq) (k' : Fin 2),
        IsQueryBoundP (k_cont a) (fun q => isGameKind g k'.val q = true)
          (Function.update rem k_kind (rem k_kind - 1) k') := by
  have hkRem := hRem k_kind
  rw [hEq, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hkRem
  have hIsK : isGameKind g k_kind.val (.inr gq) = true := by simp [isGameKind, hkEq]
  simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
  refine ⟨hkRem.1, fun a k' => ?_⟩
  by_cases hkk : k' = k_kind
  · subst hkk; rw [Function.update_self]; exact hkRem.2 a
  · rw [Function.update_of_ne hkk]
    have hk' := hRem k'; rw [hEq, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hk'
    have hNotK : isGameKind g k'.val (.inr gq) = false := by
      simp only [isGameKind, decide_eq_false_iff_not]; intro heq; apply hkk; ext; omega
    simp only [hNotK, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hk'
    exact hk' a

private theorem remInl_of_querySite {ιG : Type} {G : OracleSpec ιG} {g : GameWireCodec G}
    {rem : Fin 2 → ℕ} {u : ℕ} {k_oa : unifSpec.Range u → OracleComp (unifSpec + G) Bool}
    {oa : OracleComp (unifSpec + G) Bool}
    (hEq : oa = OracleComp.queryBind (.inl u : (unifSpec + G).Domain) k_oa)
    (hRem : ∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind g k.val q = true) (rem k))
    (r : unifSpec.Range u) (k : Fin 2) :
    IsQueryBoundP (k_oa r) (fun q => isGameKind g k.val q = true) (rem k) := by
  have hk := hRem k; rw [hEq, queryBind_eq_liftM_bind, isQueryBoundP_query_bind_iff] at hk
  simpa [isGameKind] using hk.2 r

private theorem tc_sub_step {α : Type} [DecidableEq α] {s₁ s₂ b : Finset α}
    (h₁ : s₂ ⊆ s₁ ∪ b) (h₂ : s₁ ⊆ b) : s₂ ⊆ b := fun _ hx =>
  (Finset.mem_union.1 (h₁ hx)).elim (fun h => h₂ h) id

private theorem fin2_le_max (f : Fin 2 → ℕ) (k : Fin 2) : f k ≤ max (f 0) (f 1) := by
  fin_cases k <;> simp

private theorem rem_update_le {rem counts : Fin 2 → ℕ} (hLe : ∀ k : Fin 2, rem k ≤ counts k)
    (k₀ k' : Fin 2) : Function.update rem k₀ (rem k₀ - 1) k' ≤ counts k' := by
  by_cases h : k' = k₀
  · subst h; simp only [Function.update_self]; have := hLe k'; omega
  · rw [Function.update_of_ne h]; exact hLe k'

private theorem params_geom (P : Link2Params) :
    P.bankBase ≤ P.memTop ∧ P.bankBase + P.bankSize ≤ P.memTop ∧ P.saveWords ≤ P.memTop ∧
    P.bankBase ≤ P.x2SaveBase ∧ P.ioOutBase ≤ P.x2SaveBase ∧
    P.qSaveBase + P.saveWords ≤ P.x2SaveBase ∧ P.ioOutBase ≤ P.bSaveBase ∧
    P.ioOutBase ≤ P.qSaveBase := by
  dsimp [Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase,
    Link2Params.x2SaveBase, Link2Params.bSaveBase, Link2Params.qSaveBase, Link2Params.ioOutBase]
  omega

private theorem aPtr_lt_of_halt {w ptr len bankBase : ℕ} {mem : ℕ → ℕ} {outBits : List Bool}
    {b : Bool} {rem_b : List Bool} (hw : 0 < w)
    (hUnp : unpackWords w mem ptr len = outBits)
    (hDec : BitCodec.decode (α := Bool) outBits = some (b, rem_b))
    (hRange : ∀ x ∈ Finset.Ico ptr (ptr + wordsFor w len), x < bankBase) : ptr < bankBase := by
  have hUL := unpackWords_length hw mem ptr len; rw [hUnp] at hUL
  have hLenPos : 1 ≤ len := by cases outBits with | nil => simp [BitCodec.decode] at hDec | cons _ _ => simp at hUL; omega
  have := one_le_wordsFor hw hLenPos
  exact hRange ptr (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)

private theorem stepFuel_le_split {ιG : Type} {G : OracleSpec ιG}
    {w tStep n : ℕ} {tStepK : List ℕ} {g : GameWireCodec G} {t : G.Domain} {k : Fin 2}
    (hLen : tStepK.length = 2) (hKind : g.kind t = k.val) (hEnc : (g.encQ t).length ≤ n) :
    stepFuel w tStep tStepK g t ≤ tStepK.getD k.val 0 + ramKindIO w n := by
  unfold stepFuel ramKindIO
  cases hL : tStepK with
  | nil => simp [hL] at hLen
  | cons _ _ =>
      dsimp only; rw [← hL, hKind]
      have hGetD : tStepK.getD k.val tStep = tStepK.getD k.val 0 := by
        simp [List.getD, List.getElem?_eq_getElem (by rw [hLen]; exact k.isLt)]
      rw [hGetD]
      have := Nat.mul_le_mul_left MainSecurity.runnerIOK
        (Nat.add_le_add_right (Nat.div_le_div_right (c := w) hEnc) 1)
      exact le_trans (Nat.min_le_right _ _) (by omega)

private def tPot (R : TwoStageRAMTransducer) (w n : ℕ) (rem : Fin 2 → ℕ) : ℕ :=
  rem 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w n) +
    rem 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w n)

private def qPot (qPreK qPostK : Fin 2 → ℕ) (rem : Fin 2 → ℕ) : ℕ :=
  rem 0 * max (qPreK 0) (qPostK 0) + rem 1 * max (qPreK 1) (qPostK 1)

private theorem pot_step_le (c₀ c₁ : ℕ) (rem : Fin 2 → ℕ) (k : Fin 2)
    (hPos : 0 < rem k) (v : ℕ) (hv : v ≤ if k.val = 0 then c₀ else c₁) :
    v + (Function.update rem k (rem k - 1) 0 * c₀ + Function.update rem k (rem k - 1) 1 * c₁) ≤
      rem 0 * c₀ + rem 1 * c₁ := by
  fin_cases k
  · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte] at hPos hv ⊢
    have := Nat.sub_add_cancel hPos; nlinarith
  · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.one_ne_zero, ↓reduceIte] at hPos hv ⊢
    have := Nat.sub_add_cancel hPos; nlinarith

private theorem pot_step {ιG : Type} {G : OracleSpec ιG}
    {g : GameWireCodec G} {R : TwoStageRAMTransducer} {w n tStep : ℕ} {tStepK : List ℕ}
    {qK qPreK qPostK rem : Fin 2 → ℕ} {gq : G.Domain} {k : Fin 2}
    (hLen : tStepK.length = 2) (hKind : g.kind gq = k.val) (hEnc : (g.encQ gq).length ≤ n)
    (hPos : 0 < rem k)
    (htK : tStepK.getD k.val 0 ≤ max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0))
    (hqK : qK k ≤ max (qPreK k) (qPostK k)) :
    stepFuel w tStep tStepK g gq +
      tPot R w n (Function.update rem k (rem k - 1)) ≤ tPot R w n rem ∧
    qK k + qPot qPreK qPostK (Function.update rem k (rem k - 1)) ≤ qPot qPreK qPostK rem :=
  ⟨pot_step_le _ _ rem k hPos _ (by
      have hS := stepFuel_le_split (w := w) (tStep := tStep) (n := n) hLen hKind hEnc
      fin_cases k <;> exact le_trans hS (Nat.add_le_add_right htK _)),
   pot_step_le _ _ rem k hPos _ (by fin_cases k <;> exact hqK)⟩

private theorem ramLoad_some_of_le_nIO {P : Link2Params} {r_A r : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) (snap : RAMSnapshot r) {bs : List Bool}
    (hbs : bs.length ≤ P.nIO) (hTc : snap.touched ⊆ Finset.Ico 0 P.memTop) :
    ∃ c₀ : RAMCfg r, ramLoad P.w snap bs = some c₀ ∧
      c₀.time = 0 ∧ c₀.queries = 0 ∧ c₀.touched ⊆ Finset.Ico 0 P.memTop := by
  have hwPos : 0 < P.w := by have := hL.hw64; omega
  have hWS : (packBits P.w bs).length ≤ P.nIO := by
    rw [packBits_length hwPos]; exact le_trans (wordsFor_le_self P.w bs.length) hbs
  have hFit1 : Fits P.w bs.length := by have := hL.hNIO1Fits; unfold Fits at this ⊢; omega
  have hFit2 : Fits P.w ((packBits P.w bs).length + 1) := by have := hL.hNIO1Fits; unfold Fits at this ⊢; omega
  refine ⟨⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits P.w bs)⟩,
      0, 0, snap.touched ∪ Finset.range ((packBits P.w bs).length + 1)⟩,
    by unfold ramLoad; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd ⟨hFit1, hFit2⟩ h], rfl, rfl,
    fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with hxS | hxR
  · exact hTc hxS
  · have := Finset.mem_range.1 hxR
    have hWLe : (packBits P.w bs).length + 1 ≤ P.saveWords := by
      rw [packBits_length hwPos]; have := wordsFor_mono P.w hbs; dsimp [Link2Params.saveWords]; omega
    have := (params_geom P).2.2.1; exact Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩

private theorem embA2_nodup (r_R r_A : ℕ) :
    List.Nodup ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs r_R (r_A + 2)))) := by
  simp [regAPtr, regALen, regAOut, regRetIdx, sysReg, Fin.ext_iff]

private theorem embA2_disj_stubRegs {r_R r_A : ℕ} (j : Fin r_A) :
    embA2 (r_R := r_R) j ∉
      ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs r_R (r_A + 2)))) := by
  tl2a_nmem

private theorem randStep_mem_eq {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A : ℕ} {p_A : RAMProgram r_A} {c_A : RAMCfg r_A}
    {d s : Fin r_A} {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A}
    (hpA : p_A[c_A.pc]? = some (.rand d s)) (htA : c_A.time + 1 ≤ T_A)
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) :
          OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
        fun v => pure (.next (c_A_next v))))
    (v : Fin (c_A.data.regs s + 1)) : (c_A_next v).data.mem = c_A.data.mem := by
  have hMem : RAMStep.next (c_A_next v) ∈
      support (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) := by
    rw [hSW, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
  unfold ramStepWithin ramStep at hMem; rw [hpA] at hMem
  simp only [ramInstrPreCost, htA, ↓reduceIte] at hMem
  rcases (mem_support_bind_iff _ _ _).1 hMem with ⟨st, hst, hcont⟩
  rcases (mem_support_bind_iff _ _ _).1 hst with ⟨r, _, hr⟩
  simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
  split_ifs at hcont with hFit
  · simp only [htA, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hcont
    rw [hcont]; rfl
  · simp at hcont

private theorem advQuerySitesAux_length_le {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, instr :: rest => by
      have ih := advQuerySitesAux_length_le (pc + 1) rest
      cases instr <;> (simp only [advQuerySitesAux, List.length_cons]; omega)

private theorem nIO_pos_large {P : Link2Params} {r_A : ℕ} {p_A : RAMProgram r_A}
    (hL : PrimLink2Layout P p_A) :
    327680 ≤ P.nIO ∧ P.saveWords ≤ P.nIO + 3 ∧ P.w ≤ 192 ∧ P.n + 2 ^ 18 ≤ P.nIO := by
  have := hL.hnMin; unfold ramWireMin at this
  exact ⟨by have := hL.hnIO_ge; omega, hL.hSaveWordsLe, hL.hw192, hL.hnIO_ge⟩

private theorem linkOv_bound {m qFuel nIO a : ℕ} (hm : m ≤ qFuel) (ha : a ≤ 120) :
    m * (85 * nIO) + a * nIO ≤ 120 * ((qFuel + 1) * (nIO + 1)) := by nlinarith

section Link2Priv

variable {ιG : Type} {G : OracleSpec ιG}
  [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec (Σ q : G.Domain, G.Range q)]

/-- Bundled static environment for the Stage-1 / Stage-2 per-query `KemShCr` linking proofs. -/
private structure Link2Env (G : OracleSpec ιG) [BitCodec G.Domain]
    [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec (Σ q : G.Domain, G.Range q)] where
  P : Link2Params
  R : TwoStageRAMTransducer
  r_A : ℕ
  p_A : RAMProgram r_A
  T_A : ℕ
  Sp_A : ℕ
  T_H : ℕ
  counts : Fin 2 → ℕ
  g : GameWireCodec G
  ansA : G.Domain → ℕ
  ans₀ : (t : G.Domain) → G.Range t
  qInit : ℕ
  qCD : ℕ
  qRes : ℕ
  qFin : ℕ
  S_R : ℕ
  qPreK : Fin 2 → ℕ
  qPostK : Fin 2 → ℕ
  Rk2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2
  hL : PrimLink2Layout P p_A
  hW : TwoStageNativeWire P (shcrWire g) ([] : Bytes) ([] : Bytes) (([] : Bytes), ([] : Bytes)) ans₀
  hAnsLeN : ∀ t, ansA t ≤ P.n
  hFbAns : ∀ t, P.dAnsBits.length ≤ ansA t
  hSB : PrimStepBudget g R P.w P.n P.nIO T_A T_H P.bankSize P.qFuel₁ counts qInit qCD qRes qFin qPreK qPostK S_R
  hWT : P.w * T_H < 2 ^ P.w
  hHaltsA : RAMPhaseHaltsStepAt G P.w p_A T_A P.qFuel₁ Sp_A ansA
    (fun touched => ∀ a ∈ touched, a < P.bankBase)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
    (RAMSnapshot.empty r_A) (BitCodec.encode ())
  hCanonA : RAMPhaseCanonQueriesWhere G P.w
    (fun rawLen bs => rawLen ≤ P.n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
    p_A T_A ansA (RAMSnapshot.empty r_A) (BitCodec.encode ())
  hChain : RAMStage1ChainHaltsByKindAt (shcrWire g) R P.w RAMMacros.none 2 P.qFuel₁ P.qFuel₂ counts
    qInit qCD qRes qFin qPreK qPostK P.n P.nIO S_R ansA pqPrimAnsBudget pqPrimAnsBudget (fun _ => True)
  hB_oaC : AdvGameBounded g P.qFuel₁ counts P.n
    (clampGameAnsAt ansA ans₀ (evalOracleRAM P.w RAMMacros.none p_A P.dAOut T_A ()))

private abbrev isR {α β : Type} (q : α ⊕ β) : Prop := q.isRight = true
private abbrev simP {α : Type} (c : OracleComp (unifSpec + primSpec) α) :
    OracleComp (unifSpec + specAnsAt primSpec pqPrimAnsBudget) α :=
  simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) c
private abbrev evalP {r : ℕ} (w T : ℕ) (p : RAMProgram r) := evalRAMPhase (spec := primSpec) w RAMMacros.none p T
private abbrev simB (P : Primitives) {α : Type} := simulateQ (primBaseImpl P) (α := α)
private abbrev npRamRunHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ} :=
  Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt (spec := spec) (r := r)

private abbrev Link2Env.wire (E : Link2Env G) := shcrWire E.g
private abbrev Link2Env.Regs (E : Link2Env G) := linkRegs E.R.r (E.r_A + 2)
private abbrev Link2Env.Cfg (E : Link2Env G) := RAMCfg E.Regs
private abbrev Link2Env.Snap (E : Link2Env G) := RAMSnapshot E.Regs
private abbrev Link2Env.mTop (E : Link2Env G) := Finset.Ico 0 E.P.memTop
private abbrev Link2Env.tP (E : Link2Env G) := tPot E.R E.P.w E.P.n
private abbrev Link2Env.qP (E : Link2Env G) := qPot E.qPreK E.qPostK
private abbrev Link2Env.isK (E : Link2Env G) (k : Fin 2) := fun q => isGameKind E.g k.val q = true
private abbrev Link2Env.FitsIO (E : Link2Env G) (x : Bytes × Bytes) : Prop := (BitCodec.encode x).length ≤ E.P.nIO

private abbrev Link2Env.oaCfg (E : Link2Env G) (c_A : RAMCfg E.r_A) : OracleComp (unifSpec + G) Bool :=
  clampGameAnsAt E.ansA E.ans₀ (advCompOfCfg E.P.w E.p_A E.P.dAOut E.T_A c_A)

private abbrev Link2Env.eval1C (E : Link2Env G) (x₁ : Bytes × Bytes) :=
  E.R.eval1Kernel E.P.w RAMMacros.none E.wire
    (fun _ => clampGameAnsAt E.ansA E.ans₀ (evalOracleRAM E.P.w RAMMacros.none E.p_A E.P.dAOut E.T_A ())) x₁ E.P.qFuel₁

private abbrev Link2Env.eval2 (E : Link2Env G) (mid : RAMTransducerMid G Bool E.R.r) (x₂ : Bytes × Bytes) :=
  E.R.eval2Kernel E.P.w RAMMacros.none E.wire mid x₂ E.P.qFuel₂

private abbrev Link2Env.advHalts (E : Link2Env G) (fuel_A : ℕ) (c_A : RAMCfg E.r_A) : Prop :=
  ramRunHaltsAt G E.P.w E.p_A E.T_A E.P.qFuel₁ E.Sp_A E.ansA
    (fun s => ∀ x ∈ s, x < E.P.bankBase) (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel_A c_A

private abbrev Link2Env.advCanon (E : Link2Env G) (fuel_A : ℕ) (c_A : RAMCfg E.r_A) : Prop :=
  ramCanonQueriesAt G E.P.w E.P.n E.p_A E.T_A E.ansA fuel_A c_A

private abbrev Link2Env.exec (E : Link2Env G) (prog : RAMProgram E.Regs) := ramExec (spec := primSpec) E.P.w prog E.T_H

private abbrev Link2Env.s1Loop (E : Link2Env G) :=
  runRAMStage1Loop (W_chal₁ := primSpec) E.P.w RAMMacros.none E.R.handlePreP
    (stepFuel E.P.w E.R.tPre E.R.tPreK E.g) E.R.chDoneP E.R.tCD E.g E.wire.cCh E.wire.cAOut

private abbrev Link2Env.s2Loop (E : Link2Env G) :=
  runRAMHandleLoop (W_chal := primSpec) E.P.w RAMMacros.none E.R.handlePostP
    (stepFuel E.P.w E.R.tPost E.R.tPostK E.g) E.g E.wire.cAOut

private abbrev Link2Env.finPost (E : Link2Env G) (x₂ : Bytes × Bytes) :
    Bool × RAMSnapshot E.R.r → OracleComp (unifSpec + primSpec) Bytes := fun bs =>
  evalP E.P.w E.R.tFin E.R.finishP bs.2 (BitCodec.encode bs.1 ++ BitCodec.encode x₂) >>= fun p => pure (decodeOrDefault ([] : Bytes) p.1)

private abbrev Link2Env.kCont (E : Link2Env G) (c_A : RAMCfg E.r_A) (ptr len outR outLen : Fin E.r_A) (gq : G.Domain) :
    G.Range gq → OracleComp (unifSpec + G) Bool :=
  fun a => E.oaCfg (nextAdvCfg E.P.w c_A ptr len outR outLen gq (if (BitCodec.encode a).length ≤ E.ansA gq then a else E.ans₀ gq))

private abbrev Link2Env.stage1Rhs (E : Link2Env G) (c_A : RAMCfg E.r_A) (stg : ℕ) (snap_R : RAMSnapshot E.R.r) :
    OracleComp (unifSpec + primSpec) (Bytes × RAMTransducerMid G Bool E.R.r) :=
  E.s1Loop (E.oaCfg c_A) stg snap_R

private abbrev Link2Env.stage2Rhs (E : Link2Env G) (x₂ : Bytes × Bytes) (c_A : RAMCfg E.r_A) (stg : ℕ) (snap_R : RAMSnapshot E.R.r) :
    OracleComp (unifSpec + primSpec) Bytes :=
  E.s2Loop (E.oaCfg c_A) stg snap_R >>= E.finPost x₂

private theorem Link2Env.hwPos (E : Link2Env G) : 0 < E.P.w := by have := E.hL.hw64; omega
private theorem Link2Env.encQ (E : Link2Env G) : E.g.encQ = BitCodec.encode := E.hW.encQ_eq

private theorem Link2Env.cAOut_len_le_n (E : Link2Env G) (b : Bool) : (E.wire.cAOut.encode b).length ≤ E.P.n := by
  change 1 ≤ E.P.n; have := E.hL.hnMin; unfold ramWireMin at this; omega

private theorem Link2Env.fits_outLen (E : Link2Env G) {len : ℕ} (h : wordsFor E.P.w len ≤ E.T_H) : Fits E.P.w len := by
  unfold Fits
  have hWLe : len ≤ E.P.w * wordsFor E.P.w len := by
    have := E.hwPos; unfold wordsFor; rw [ite_eq_right (by omega)]
    have := Nat.div_add_mod (len + E.P.w - 1) E.P.w; have := Nat.mod_lt (len + E.P.w - 1) E.hwPos; omega
  have := Nat.mul_le_mul_left E.P.w h; have := E.hWT; omega

private theorem Link2Env.x2Pres (E : Link2Env G) {x₂ : Bytes × Bytes} {m₁ m₂ : ℕ → ℕ}
    (hEq : ∀ a, E.P.x2SaveBase ≤ a → m₂ a = m₁ a) (hLen : m₁ E.P.x2SaveBase = (BitCodec.encode x₂).length)
    (hUnp : unpackWords E.P.w m₁ (E.P.x2SaveBase + 1) (BitCodec.encode x₂).length = BitCodec.encode x₂) :
    m₂ E.P.x2SaveBase = (BitCodec.encode x₂).length ∧
      unpackWords E.P.w m₂ (E.P.x2SaveBase + 1) (BitCodec.encode x₂).length = BitCodec.encode x₂ :=
  ⟨(hEq E.P.x2SaveBase le_rfl).trans hLen, (unpackWords_congr E.P.w _ _ fun q _ => hEq (E.P.x2SaveBase + 1 + q) (by omega)).trans hUnp⟩

private theorem Link2Env.phaseToRun (E : Link2Env G) {p : RAMProgram E.R.r} {T Q : ℕ}
    {post : List Bool → RAMSnapshot E.R.r → Prop} {snap : RAMSnapshot E.R.r} {bs : List Bool}
    (h : RAMPhaseHaltsAt primSpec E.P.w RAMMacros.none p T Q E.S_R pqPrimAnsBudget
      (fun out snap' => (∀ a ∈ snap'.touched, a < E.S_R) ∧ post out snap') snap bs) :
    ∃ c₀ : RAMCfg E.R.r, ramLoad E.P.w snap bs = some c₀ ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      npRamRunHaltsAt primSpec E.P.w p T Q E.S_R pqPrimAnsBudget (fun s => ∀ a ∈ s, a < E.P.bankSize)
        (fun out snap' => ((∀ a ∈ snap'.touched, a < E.S_R) ∧ post out snap') ∧ 1 + wordsFor E.P.w out.length ≤ T) T c₀ :=
  ramPhaseHaltsAt_to_ramRunHaltsAt primSpec E.hwPos shortAnsNonemptyAt_pqPrim h
    (fun _ _ hp a ha => lt_trans (hp.1 a ha) E.hSB.hSpaceLtBank)

private theorem Link2Env.time_bound_apply (E : Link2Env G) {tUsed qUsed nw_pause : ℕ}
    (htU : tUsed ≤ E.R.tInit + E.R.tCD + E.R.tRes + E.R.tFin + E.P.qFuel₁ * max E.R.tPre E.R.tPost)
    (hqU : qUsed ≤ E.qInit + E.P.qFuel₁ * max (E.qPreK 0) (E.qPreK 1) + E.qCD +
      E.qRes + E.P.qFuel₁ * max (E.qPostK 0) (E.qPostK 1) + E.qFin)
    (hnwU : nw_pause ≤ E.R.tPre)
    (htS : tUsed ≤ E.R.tInit + E.R.tCD + E.R.tRes + E.R.tFin + E.tP E.counts)
    (hqS : qUsed ≤ E.qInit + E.qP E.counts + E.qCD + E.qRes + E.qFin)
    (hnwS : nw_pause ≤ E.R.tInit + E.R.tCD + E.R.tRes + E.R.tFin + E.tP E.counts) :
    E.T_A + 2 * tUsed + 16 * qUsed + (17 * (nw_pause / 2) - nw_pause) + 120 * ((E.P.qFuel₁ + 1) * (E.P.nIO + 1)) ≤ E.T_H := by
  have hSumEq : (∑ k : Fin 2, E.counts k * (max (E.R.tPreK.getD k.val 0) (E.R.tPostK.getD k.val 0) + ramKindIO E.P.w E.P.n)) =
      E.tP E.counts := by rw [Fin.sum_univ_two]; rfl
  exact E.hSB.stage_time_le tUsed qUsed nw_pause ⟨htU, hqU, hnwU⟩ fun _ _ h1 h2 => by
    rw [h1, h2, hSumEq]; dsimp [Link2Env.qP, qPot] at hqS; exact ⟨htS, by omega, hnwS⟩

private abbrev Link2Env.ShortStep (E : Link2Env G) (fuel_A : ℕ) (c_A : RAMCfg E.r_A)
    (ptr len outR outLen : Fin E.r_A) (gq : G.Domain) : Prop :=
  ∀ ans : G.Range gq, ShortAnsAt G E.ansA gq ans →
    let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'); let ws := packBits E.P.w bits
    let c_A' := nextAdvCfg E.P.w c_A ptr len outR outLen gq ans
    Fits E.P.w bits.length ∧ Fits E.P.w (c_A.data.regs outR + ws.length) ∧ c_A'.time ≤ E.T_A ∧
    (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < E.P.bankBase) ∧ E.advHalts fuel_A c_A'

private theorem Link2Env.effResp_step_at (E : Link2Env G) {fuel_A : ℕ} {c_A : RAMCfg E.r_A}
    {ptr len outR outLen : Fin E.r_A} {gq : G.Domain} {respBits : List Bool}
    (hRespEnc : respBits = BitCodec.encode (E.g.decR gq respBits)) (hRespLenAt : respBits.length ≤ E.ansA gq)
    (hShortStep : E.ShortStep fuel_A c_A ptr len outR outLen gq) :
    let effResp := if respBits.length ≤ E.P.n then respBits else E.P.dAnsBits
    let a_dec := E.g.decR gq respBits
    let a_eff := if (BitCodec.encode a_dec).length ≤ E.ansA gq then a_dec else E.ans₀ gq
    let bits := BitCodec.encode (⟨gq, a_eff⟩ : Σ q', G.Range q')
    let c_A' := nextAdvCfg E.P.w c_A ptr len outR outLen gq a_eff
    ShortAnsAt G E.ansA gq a_eff ∧ bits = BitCodec.encode gq ++ effResp ∧
    c_A.data.regs outR + wordsFor E.P.w ((BitCodec.encode gq).length + effResp.length) ≤ E.P.bankBase ∧
    Fits E.P.w bits.length ∧ Fits E.P.w (c_A.data.regs outR + (packBits E.P.w bits).length) ∧
    c_A'.time ≤ E.T_A ∧ E.advHalts fuel_A c_A' := by
  have hLeN : respBits.length ≤ E.P.n := le_trans hRespLenAt (E.hAnsLeN gq)
  let effResp := if respBits.length ≤ E.P.n then respBits else E.P.dAnsBits
  let a_dec := E.g.decR gq respBits
  let a_eff := if (BitCodec.encode a_dec).length ≤ E.ansA gq then a_dec else E.ans₀ gq
  have hEncLen : (BitCodec.encode a_dec).length ≤ E.ansA gq := by rw [← hRespEnc]; exact hRespLenAt
  have hEffEq : effResp = respBits := ite_eq_left_iff.2 fun h => absurd hLeN h
  have hAEffEq : a_eff = a_dec := ite_eq_left_iff.2 fun h => absurd hEncLen h
  have hShortEff : ShortAnsAt G E.ansA gq a_eff := by unfold ShortAnsAt; rw [E.hW.sigG, List.length_append, hAEffEq]; omega
  obtain ⟨hFitB, hFitO, htA, hRangeO, hHaltsA⟩ := hShortStep a_eff hShortEff
  have hBitsEq : BitCodec.encode (⟨gq, a_eff⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ effResp := by
    rw [E.hW.sigG, hAEffEq, hEffEq, ← hRespEnc]
  refine ⟨hShortEff, hBitsEq, ?_, hFitB, hFitO, htA, hHaltsA⟩
  rw [← List.length_append, ← hBitsEq]; have := E.hW.gq_enc_pos gq
  exact ptr_add_wordsFor_le_of_Ico E.hwPos (by rw [hBitsEq, List.length_append]; omega)
    (by simpa only [packBits_length E.hwPos] using hRangeO)

private structure MidRelPausedAt (E : Link2Env G) (snap₁ : E.Snap) (gq : G.Domain)
    (snap_R : RAMSnapshot E.R.r) (k_oa : G.Range gq → OracleComp (unifSpec + G) Bool) : Prop where
  tc_sub : snap₁.touched ⊆ E.mTop
  paused_one : snap₁.data.regs regPaused = 1
  cap0_le : snap₁.data.regs regCap0 ≤ min (E.P.caps₁ 0) (2 ^ E.P.w - 1)
  fits_R : RAMDataFits E.P.w snap_R.data
  regs_R : ∀ i : Fin E.R.r, snap₁.data.regs (fR i) = snap_R.data.regs i
  witness :
    ∃ (m_mid : ℕ → ℕ) (fuel_A siteIdx : ℕ) (c_A : RAMCfg E.r_A)
      (ptr len outR outLen : Fin E.r_A) (rem_k : Fin 2 → ℕ),
      snap₁.data.mem = copyMemRange m_mid 0 E.P.saveBase E.P.saveWords ∧
      (∀ a < E.P.bankSize, m_mid (E.P.bankBase + a) = snap_R.data.mem a) ∧
      (∀ j : Fin E.r_A, snap₁.data.regs (embA2 j) = c_A.data.regs j) ∧
      (∀ a < E.P.bankBase, m_mid a = c_A.data.mem a) ∧
      snap₁.data.regs regALen = (BitCodec.encode gq).length ∧ snap₁.data.regs regAOut = c_A.data.regs outR ∧
      snap₁.data.regs regRetIdx = siteIdx ∧
      unpackWords E.P.w m_mid E.P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq ∧
      (BitCodec.encode gq).length ≤ E.P.n ∧ siteIdx < (advQuerySitesAux 0 E.p_A).length ∧
      (advQuerySitesAux 0 E.p_A)[siteIdx]? = some (c_A.pc, ptr, len, outR, outLen) ∧
      c_A.queries + 1 ≤ E.P.qFuel₁ ∧ E.ShortStep fuel_A c_A ptr len outR outLen gq ∧
      (∀ ans : G.Range gq, ShortAnsAt G E.ansA gq ans → E.advCanon fuel_A (nextAdvCfg E.P.w c_A ptr len outR outLen gq ans)) ∧
      k_oa = E.kCont c_A ptr len outR outLen gq ∧ (∀ k : Fin 2, rem_k k ≤ E.counts k) ∧
      (∀ a : G.Range gq, (∀ k : Fin 2, IsQueryBoundP (k_oa a) (E.isK k) (rem_k k)) ∧ AllGameQueriesFit E.P.n (k_oa a)) ∧
      RAMStage2PausedHaltsByKindAt E.wire E.R E.P.w RAMMacros.none 2 E.P.qFuel₂ rem_k E.qRes E.qPostK E.qFin
        E.P.n E.P.nIO E.S_R E.ansA pqPrimAnsBudget gq snap_R
  eval2_cap : ∀ x₂ : Bytes × Bytes, E.FitsIO x₂ → IsQueryBoundP (simP (E.eval2 (.paused gq snap_R k_oa) x₂)) isR (snap₁.data.regs regCap0)

private def MidRelAt (E : Link2Env G) (snap₁ : E.Snap) : RAMTransducerMid G Bool E.R.r → Prop
  | .done b snap_R => MidRelDone E.P E.R E.r_A E.wire E.qFin E.S_R snap₁ b snap_R
  | .paused gq snap_R k_oa => MidRelPausedAt E snap₁ gq snap_R k_oa

private def Stage1ExitRelAt (E : Link2Env G) (res : Option (List Bool × E.Cfg))
    (cm : Bytes × RAMTransducerMid G Bool E.R.r) : Prop :=
  ∃ out_L c_end, res = some (out_L, c_end) ∧ c_end.time ≤ E.T_H ∧ c_end.queries ≤ E.P.caps₁ 0 ∧
    c_end.touched ⊆ E.mTop ∧ (∃ ch tail, BitCodec.decode (α := Bytes) out_L = some (ch, tail) ∧ ch = cm.1) ∧
    MidRelAt E ⟨c_end.data, c_end.touched⟩ cm.2

/-- Shared 20-field core invariant for both Stage-1 and Stage-2 execution loops. -/
private structure LoopBaseInvAt (E : Link2Env G) (advBase tBase qBase fuel_A : ℕ) (c_A : RAMCfg E.r_A)
    (c_L : E.Cfg) (snap_R : RAMSnapshot E.R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ) : Prop where
  pc_eq : c_L.pc = advBase + c_A.pc
  regs_A : ∀ j : Fin E.r_A, c_L.data.regs (embA2 j) = c_A.data.regs j
  mem_A : ∀ a < E.P.bankBase, c_L.data.mem a = c_A.data.mem a
  halts_A : E.advHalts fuel_A c_A
  canon_A : E.advCanon fuel_A c_A
  rem_le : ∀ k : Fin 2, rem k ≤ E.counts k
  rem_qb : ∀ k : Fin 2, IsQueryBoundP (E.oaCfg c_A) (E.isK k) (rem k)
  fit_oa : AllGameQueriesFit E.P.n (E.oaCfg c_A)
  fits_R : RAMDataFits E.P.w snap_R.data
  regs_R : ∀ u : Fin E.R.r, c_L.data.regs (fR u) = snap_R.data.regs u
  mem_R : ∀ a < E.P.bankSize, c_L.data.mem (E.P.bankBase + a) = snap_R.data.mem a
  zero_ok : c_L.data.regs regZero = 0
  one_ok : c_L.data.regs regOne = 1
  w_ok : c_L.data.regs regW = E.P.w
  bank_ok : c_L.data.regs regBank = E.P.bankBase
  banksz_ok : c_L.data.regs regBankSz = E.P.bankSize
  caps_fit : ∀ j : Fin 4, Fits E.P.w (c_L.data.regs (capReg j))
  tc_sub : c_L.touched ⊆ E.mTop
  t_split : tUsed + E.tP rem ≤ tBase + E.tP E.counts
  q_split : qUsed + E.qP rem ≤ qBase + E.qP E.counts

private theorem Link2Env.advHalts_time_lt (E : Link2Env G) {fuel_A : ℕ} {c_A c_A' : RAMCfg E.r_A}
    (hHalts' : E.advHalts fuel_A c_A') (htA' : c_A'.time = c_A.time + 1) : c_A.time < E.T_A := by
  cases fuel_A with | zero => exact False.elim hHalts' | succ _ => have := hHalts'.1; omega

private abbrev contExcl (r_R r_A : ℕ) : List (Fin (linkRegs r_R (r_A + 2))) :=
  [regStage, regPaused, regOutPtr, regOutLen, regSrcB, regCur, regTmp1, regTmp2, regTmp3]

local macro "tl2a_sub_cont" : tactic =>
  `(tactic| (
    intro rg h
    simp only [contExcl, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    repeat (rcases h with h | h; · simp [h])
    simp [h]))

private theorem LoopBaseInvAt.of_advStep {E : Link2Env G} {advBase tBase qBase fuel_A : ℕ}
    {c_A c_A' : RAMCfg E.r_A} {c_L c_L' : E.Cfg} {snap_R : RAMSnapshot E.R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hB : LoopBaseInvAt E advBase tBase qBase (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    (hpc : c_L'.pc = advBase + c_A'.pc)
    (hRegsA : ∀ j : Fin E.r_A, c_L'.data.regs (embA2 j) = c_A'.data.regs j)
    (hFrA : ∀ rg : Fin E.Regs, (∀ j : Fin E.r_A, rg ≠ embA2 j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMemA : ∀ a < E.P.bankBase, c_L'.data.mem a = c_A'.data.mem a)
    (hMemR : ∀ a < E.P.bankSize, c_L'.data.mem (E.P.bankBase + a) = snap_R.data.mem a)
    (hHalts : E.advHalts fuel_A c_A') (hCanon : E.advCanon fuel_A c_A')
    (hRemQB : ∀ k : Fin 2, IsQueryBoundP (E.oaCfg c_A') (E.isK k) (rem k))
    (hFit : AllGameQueriesFit E.P.n (E.oaCfg c_A')) (hTc : c_L'.touched ⊆ E.mTop) :
    LoopBaseInvAt E advBase tBase qBase fuel_A c_A' c_L' snap_R rem tUsed qUsed :=
  { pc_eq := hpc, regs_A := hRegsA, mem_A := hMemA, halts_A := hHalts, canon_A := hCanon,
    rem_le := hB.rem_le, rem_qb := hRemQB, fit_oa := hFit, fits_R := hB.fits_R,
    regs_R := fun u => (hFrA (fR u) fun j => fR_ne_fA u (Fin.castAdd 2 j)).trans (hB.regs_R u),
    mem_R := hMemR,
    zero_ok := (hFrA regZero fun j => sysReg_ne_fA 0 (by decide) (Fin.castAdd 2 j)).trans hB.zero_ok,
    one_ok := (hFrA regOne fun j => sysReg_ne_fA 1 (by decide) (Fin.castAdd 2 j)).trans hB.one_ok,
    w_ok := (hFrA regW fun j => sysReg_ne_fA 2 (by decide) (Fin.castAdd 2 j)).trans hB.w_ok,
    bank_ok := (hFrA regBank fun j => sysReg_ne_fA 3 (by decide) (Fin.castAdd 2 j)).trans hB.bank_ok,
    banksz_ok := (hFrA regBankSz fun j => sysReg_ne_fA 4 (by decide) (Fin.castAdd 2 j)).trans hB.banksz_ok,
    caps_fit := fun j => by rw [hFrA (capReg j) fun i => capReg_ne_fA j (Fin.castAdd 2 i)]; exact hB.caps_fit j,
    tc_sub := hTc, t_split := hB.t_split, q_split := hB.q_split }

private theorem LoopBaseInvAt.detStep {E : Link2Env G} {advBase tBase qBase fuel_A : ℕ}
    {c_A c_A' : RAMCfg E.r_A} {c_L c_L' : E.Cfg} {snap_R : RAMSnapshot E.R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hB : LoopBaseInvAt E advBase tBase qBase (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    (hSW : ramStepWithin (spec := G) E.P.w RAMMacros.none E.T_A E.p_A c_A = pure (.next c_A'))
    (hHalts' : E.advHalts fuel_A c_A') (htA' : c_A'.time = c_A.time + 1)
    (hpcL' : c_L'.pc = advBase + c_A'.pc)
    (hRegsA' : ∀ j : Fin E.r_A, c_L'.data.regs (embA2 j) = c_A'.data.regs j)
    (hFrA' : ∀ rg : Fin E.Regs, (∀ j : Fin E.r_A, rg ≠ embA2 j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMemA' : ∀ a < E.P.bankBase, c_L'.data.mem a = c_A'.data.mem a)
    (hMemHi' : ∀ a ≥ E.P.bankBase, c_L'.data.mem a = c_L.data.mem a)
    (htcL' : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 E.P.bankBase) :
    E.oaCfg c_A = E.oaCfg c_A' ∧ c_L'.data.regs regStage = c_L.data.regs regStage ∧
    c_L'.data.regs regCap0 = c_L.data.regs regCap0 ∧
    LoopBaseInvAt E advBase tBase qBase fuel_A c_A' c_L' snap_R rem tUsed qUsed := by
  have hEqOA : E.oaCfg c_A = E.oaCfg c_A' :=
    clampAdvCompAt_detStep (ansA := E.ansA) (ans₀ := E.ans₀) (dAOut := E.P.dAOut) hSW (E.advHalts_time_lt hHalts' htA')
  refine ⟨hEqOA, hFrA' regStage fun j => sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j),
    hFrA' regCap0 fun j => sysReg_ne_fA 6 (by decide) (Fin.castAdd 2 j),
    hB.of_advStep hpcL' hRegsA' hFrA' hMemA'
      (fun a ha => (hMemHi' (E.P.bankBase + a) (by omega)).trans (hB.mem_R a ha))
      hHalts' (ramCanonQueriesAt_of_det hB.canon_A hSW)
      (fun k => by rw [← hEqOA]; exact hB.rem_qb k) (by rw [← hEqOA]; exact hB.fit_oa)
      (fun x hx => (Finset.mem_union.1 (htcL' hx)).elim (fun h => hB.tc_sub h) fun h =>
        have := Finset.mem_Ico.1 h; have := (params_geom E.P).1; Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)⟩

private theorem LoopBaseInvAt.randStep {E : Link2Env G} {advBase tBase qBase fuel_A : ℕ}
    {c_A : RAMCfg E.r_A} {c_L : E.Cfg} {snap_R : RAMSnapshot E.R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    {d s : Fin E.r_A}
    {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg E.r_A} {c_L_next : Fin (c_A.data.regs s + 1) → E.Cfg}
    (hB : LoopBaseInvAt E advBase tBase qBase (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    (hpA : E.p_A[c_A.pc]? = some (.rand d s)) (htA1 : c_A.time + 1 ≤ E.T_A)
    (hSW : ramStepWithin (spec := G) E.P.w RAMMacros.none E.T_A E.p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) :
          OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>= fun v => pure (.next (c_A_next v))))
    (hEqOA : E.oaCfg c_A = OracleComp.queryBind (spec := unifSpec + G) (.inl (c_A.data.regs s)) fun v => E.oaCfg (c_A_next v))
    (v : Fin (c_A.data.regs s + 1)) (hHaltsV : E.advHalts fuel_A (c_A_next v))
    (hpcV : (c_L_next v).pc = advBase + (c_A_next v).pc)
    (hRegsAV : ∀ j : Fin E.r_A, (c_L_next v).data.regs (embA2 j) = (c_A_next v).data.regs j)
    (hFrAV : ∀ rg : Fin E.Regs, (∀ j : Fin E.r_A, rg ≠ embA2 j) → (c_L_next v).data.regs rg = c_L.data.regs rg)
    (hMemEqV : (c_L_next v).data.mem = c_L.data.mem) (htcLV : (c_L_next v).touched = c_L.touched) :
    (c_L_next v).data.regs regStage = c_L.data.regs regStage ∧ (c_L_next v).data.regs regCap0 = c_L.data.regs regCap0 ∧
    LoopBaseInvAt E advBase tBase qBase fuel_A (c_A_next v) (c_L_next v) snap_R rem tUsed qUsed :=
  ⟨hFrAV regStage fun j => sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j),
   hFrAV regCap0 fun j => sysReg_ne_fA 6 (by decide) (Fin.castAdd 2 j),
   hB.of_advStep hpcV hRegsAV hFrAV
     (fun a ha => by rw [hMemEqV, randStep_mem_eq hpA htA1 hSW v]; exact hB.mem_A a ha)
     (fun a ha => by rw [hMemEqV]; exact hB.mem_R a ha) hHaltsV (ramCanonQueriesAt_of_rand hB.canon_A hSW v)
     (remInl_of_querySite hEqOA hB.rem_qb v) (by have hf := hB.fit_oa; rw [hEqOA] at hf; exact hf v)
     (by rw [htcLV]; exact hB.tc_sub)⟩

private theorem LoopBaseInvAt.after_stub {E : Link2Env G} {advBase tBase qBase fuel_A : ℕ}
    {c_A : RAMCfg E.r_A} {c_L c_s : E.Cfg} {snap_R : RAMSnapshot E.R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hB : LoopBaseInvAt E advBase tBase qBase fuel_A c_A c_L snap_R rem tUsed qUsed)
    (hFr : ∀ rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin E.Regs)),
      c_s.data.regs rg = c_L.data.regs rg) (hMem : c_s.data.mem = c_L.data.mem) :
    c_s.data.regs regZero = 0 ∧ c_s.data.regs regOne = 1 ∧ c_s.data.regs regW = E.P.w ∧
    c_s.data.regs regBank = E.P.bankBase ∧ c_s.data.regs regBankSz = E.P.bankSize ∧
    (∀ j : Fin 4, Fits E.P.w (c_s.data.regs (capReg j))) ∧
    (∀ i : Fin E.R.r, c_s.data.regs (fR i) = snap_R.data.regs i) ∧
    (∀ a < E.P.bankSize, c_s.data.mem (E.P.bankBase + a) = snap_R.data.mem a) :=
  ⟨(hFr _ (by tl2a_nmem)).trans hB.zero_ok, (hFr _ (by tl2a_nmem)).trans hB.one_ok,
   (hFr _ (by tl2a_nmem)).trans hB.w_ok, (hFr _ (by tl2a_nmem)).trans hB.bank_ok,
   (hFr _ (by tl2a_nmem)).trans hB.banksz_ok,
   fun j => by rw [hFr (capReg j) (by tl2a_nmem)]; exact hB.caps_fit j,
   fun i => (hFr (fR i) (by tl2a_nmem)).trans (hB.regs_R i),
   fun a ha => by rw [hMem]; exact hB.mem_R a ha⟩

private theorem LoopBaseInvAt.after_cont {E : Link2Env G} {advBase tBase qBase fuel_A : ℕ}
    {c_A : RAMCfg E.r_A} {ptr len outR outLen : Fin E.r_A} {gq : G.Domain} {a_eff : G.Range gq}
    {effResp : List Bool} {c_exit c_cont : E.Cfg} {snap_R' : RAMSnapshot E.R.r}
    {rem' : Fin 2 → ℕ} {tUsed' qUsed' : ℕ} {xs : List (Fin E.Regs)}
    (hpcCont : c_cont.pc = advBase + (nextAdvCfg E.P.w c_A ptr len outR outLen gq a_eff).pc)
    (hBitsEq : BitCodec.encode (⟨gq, a_eff⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ effResp)
    (hOutLenCont : c_cont.data.regs (embA2 outLen) = (BitCodec.encode gq ++ effResp).length)
    (hFrCont : ∀ rg ∉ xs, c_cont.data.regs rg = c_exit.data.regs rg)
    (hSub : ∀ rg ∈ xs, rg ∈ embA2 outLen :: contExcl E.R.r E.r_A)
    (hExRegsA : ∀ j : Fin E.r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j)
    (hMemContLo : ∀ a < E.P.bankBase, c_cont.data.mem a =
      writeWords c_exit.data.mem (c_exit.data.regs regAOut) (packBits E.P.w (BitCodec.encode gq ++ effResp)) a)
    (hAOutEx : c_exit.data.regs regAOut = c_A.data.regs outR)
    (hExBank0 : ∀ a < E.P.bankBase, c_exit.data.mem a = c_A.data.mem a)
    (hHaltsNext : E.advHalts fuel_A (nextAdvCfg E.P.w c_A ptr len outR outLen gq a_eff))
    (hCanonNext : E.advCanon fuel_A (nextAdvCfg E.P.w c_A ptr len outR outLen gq a_eff))
    (hRemLe : ∀ k : Fin 2, rem' k ≤ E.counts k)
    (hRemQB : ∀ k : Fin 2, IsQueryBoundP (E.oaCfg (nextAdvCfg E.P.w c_A ptr len outR outLen gq a_eff)) (E.isK k) (rem' k))
    (hFit : AllGameQueriesFit E.P.n (E.oaCfg (nextAdvCfg E.P.w c_A ptr len outR outLen gq a_eff)))
    (hFitsEnd : RAMDataFits E.P.w snap_R'.data)
    (hRegsEnd : ∀ u : Fin E.R.r, c_exit.data.regs (fR u) = snap_R'.data.regs u)
    (hMemContBank : ∀ a, E.P.bankBase ≤ a → a < E.P.ioOutBase → c_cont.data.mem a = c_exit.data.mem a)
    (hMemEnd : ∀ a < E.P.bankSize, c_exit.data.mem (E.P.bankBase + a) = snap_R'.data.mem a)
    (hZeroEx : c_exit.data.regs regZero = 0) (hOneEx : c_exit.data.regs regOne = 1)
    (hWEx : c_exit.data.regs regW = E.P.w) (hBankEx : c_exit.data.regs regBank = E.P.bankBase)
    (hBankSzEx : c_exit.data.regs regBankSz = E.P.bankSize)
    (hCapsEx : ∀ j : Fin 4, Fits E.P.w (c_exit.data.regs (capReg j)))
    (hTcSub : c_cont.touched ⊆ E.mTop)
    (hTSplit : tUsed' + E.tP rem' ≤ tBase + E.tP E.counts)
    (hQSplit : qUsed' + E.qP rem' ≤ qBase + E.qP E.counts) :
    LoopBaseInvAt E advBase tBase qBase fuel_A
      (nextAdvCfg E.P.w c_A ptr len outR outLen gq a_eff) c_cont snap_R' rem' tUsed' qUsed' :=
  have hFr : ∀ rg ∉ embA2 outLen :: contExcl E.R.r E.r_A, c_cont.data.regs rg = c_exit.data.regs rg :=
    fun rg hrg => hFrCont rg fun hm => hrg (hSub rg hm)
  { pc_eq := hpcCont,
    regs_A := fun j => by
      by_cases hj : j = outLen
      · subst hj; rw [hOutLenCont]; dsimp [nextAdvCfg]; rw [Function.update_self, hBitsEq]
      · rw [hFr (embA2 j) (by simp only [List.mem_cons, not_or]; exact ⟨fun h => hj (embA2_injective h), by tl2a_nmem⟩),
          hExRegsA j]
        dsimp [nextAdvCfg]; rw [Function.update_of_ne hj],
    mem_A := fun a ha => by
      rw [hMemContLo a ha, hAOutEx]; dsimp [nextAdvCfg]; rw [hBitsEq]; exact writeWords_congr_at (hExBank0 a ha),
    halts_A := hHaltsNext, canon_A := hCanonNext, rem_le := hRemLe, rem_qb := hRemQB, fit_oa := hFit,
    fits_R := hFitsEnd, regs_R := fun u => (hFr (fR u) (by tl2a_nmem)).trans (hRegsEnd u),
    mem_R := fun a ha => (hMemContBank (E.P.bankBase + a) (by omega)
      (by dsimp [Link2Params.ioOutBase]; omega)).trans (hMemEnd a ha),
    zero_ok := (hFr regZero (by tl2a_nmem)).trans hZeroEx,
    one_ok := (hFr regOne (by tl2a_nmem)).trans hOneEx,
    w_ok := (hFr regW (by tl2a_nmem)).trans hWEx,
    bank_ok := (hFr regBank (by tl2a_nmem)).trans hBankEx,
    banksz_ok := (hFr regBankSz (by tl2a_nmem)).trans hBankSzEx,
    caps_fit := fun j => by rw [hFr (capReg j) (by tl2a_nmem)]; exact hCapsEx j,
    tc_sub := hTcSub, t_split := hTSplit, q_split := hQSplit }

private theorem Link2Env.querySitePrep (E : Link2Env G) {advBase tBase qBase fuel_A : ℕ} {c_A : RAMCfg E.r_A}
    {c_L : E.Cfg} {snap_R : RAMSnapshot E.R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    {ptr len outR outLen : Fin E.r_A} {siteIdx : ℕ} {gq : G.Domain} {rem_q : List Bool}
    (hB : LoopBaseInvAt E advBase tBase qBase (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    (hpA : E.p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hkLt : siteIdx < (advQuerySitesAux 0 E.p_A).length)
    (hPreT : c_A.time + 1 + wordsFor E.P.w (c_A.data.regs len) ≤ E.T_A)
    (hFitQ : Fits E.P.w (c_A.data.regs ptr + wordsFor E.P.w (c_A.data.regs len)))
    (hDecQ : BitCodec.decode (α := G.Domain)
      (unpackWords E.P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem_q))
    (hShortStep : E.ShortStep fuel_A c_A ptr len outR outLen gq) :
    let k_kind : Fin 2 := ⟨E.g.kind gq, E.hW.kind_lt gq⟩
    let k_cont := E.kCont c_A ptr len outR outLen gq
    E.oaCfg c_A = OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont ∧
    unpackWords E.P.w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = BitCodec.encode gq ∧
    c_A.data.regs len = (BitCodec.encode gq).length ∧ (BitCodec.encode gq).length ≤ E.P.n ∧
    Fits E.P.w siteIdx ∧ 0 < rem k_kind ∧
    (∀ (a : G.Range gq) (k' : Fin 2), IsQueryBoundP (k_cont a) (E.isK k') (Function.update rem k_kind (rem k_kind - 1) k')) ∧
    (∀ a : G.Range gq, AllGameQueriesFit E.P.n (k_cont a)) ∧
    (∀ ans : G.Range gq, ShortAnsAt G E.ansA gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'); let ws := packBits E.P.w bits
      let c_A' := nextAdvCfg E.P.w c_A ptr len outR outLen gq ans
      Fits E.P.w bits.length → Fits E.P.w (c_A.data.regs outR + ws.length) → c_A'.time ≤ E.T_A →
      E.advCanon fuel_A c_A') := by
  obtain ⟨hqLenN, hUnpEnc, rfl, hCanonNext⟩ :=
    ramCanonQueriesAt_at_query E.hW.lawfulG hB.canon_A hpA hPreT hFitQ hDecQ
  have hEqOA : E.oaCfg c_A = OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) (E.kCont c_A ptr len outR outLen gq) :=
    clampAdvCompAt_querySite (dAOut := E.P.dAOut) E.hW.sigG E.hW.ans₀_enc E.hFbAns
      hpA hPreT hFitQ hDecQ fun ans hS => let h := hShortStep ans hS; ⟨h.1, h.2.1, h.2.2.1⟩
  let k_kind : Fin 2 := ⟨E.g.kind gq, E.hW.kind_lt gq⟩
  obtain ⟨hkRemPos, hRemUpd⟩ := remUpd_of_querySite (g := E.g) (k_kind := k_kind) rfl hEqOA hB.rem_qb
  have hULen : c_A.data.regs len = (BitCodec.encode gq).length := by
    have := unpackWords_length E.hwPos c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
    rw [hUnpEnc] at this; exact this.symm
  refine ⟨hEqOA, hUnpEnc, hULen, by omega,
    by have := advQuerySitesAux_length_le 0 E.p_A; have := E.hL.hPLenFits; unfold Fits; omega,
    hkRemPos, hRemUpd, fun a => by have hf := hB.fit_oa; rw [hEqOA] at hf; exact hf.2 a, hCanonNext⟩

private theorem Link2Env.relocExitRegs (E : Link2Env G) {c_A : RAMCfg E.r_A} {c_prep c_exit : E.Cfg}
    {outR : Fin E.r_A} {siteIdx stg' : ℕ} {gq : G.Domain}
    (hPrEx : ∀ rg, IsRelocPreservedReg .one rg → c_exit.data.regs rg = c_prep.data.regs rg)
    (hMemOutEx : ∀ a, a < E.P.bankBase ∨ E.P.ioOutBase ≤ a → c_exit.data.mem a = c_prep.data.mem a)
    (hWPrep : c_prep.data.regs regW = E.P.w) (hStgPrep : c_prep.data.regs regStage = stg')
    (hALenPrep : c_prep.data.regs regALen = (BitCodec.encode gq).length)
    (hAOutPrep : c_prep.data.regs regAOut = c_A.data.regs outR)
    (hRetPrep : c_prep.data.regs regRetIdx = siteIdx)
    (hQSavePrep : unpackWords E.P.w c_prep.data.mem E.P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq)
    (hMemPrepLo : ∀ a < E.P.bankBase, c_prep.data.mem a = c_A.data.mem a)
    (hRegsAPrep : ∀ j : Fin E.r_A, c_prep.data.regs (embA2 j) = c_A.data.regs j) :
    c_exit.data.regs regW = E.P.w ∧ c_exit.data.regs regStage = stg' ∧
    c_exit.data.regs regALen = (BitCodec.encode gq).length ∧
    c_exit.data.regs regAOut = c_A.data.regs outR ∧ c_exit.data.regs regRetIdx = siteIdx ∧
    unpackWords E.P.w c_exit.data.mem E.P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq ∧
    (∀ a < E.P.bankBase, c_exit.data.mem a = c_A.data.mem a) ∧
    (∀ j : Fin E.r_A, c_exit.data.regs (embA2 j) = c_A.data.regs j) :=
  ⟨(hPrEx regW (isRelocPreservedReg_sys .one 2 (by decide) (by decide))).trans hWPrep,
   (hPrEx regStage (isRelocPreservedReg_sys .one 5 (by decide) (by decide))).trans hStgPrep,
   (hPrEx regALen (isRelocPreservedReg_sys .one 11 (by decide) (by decide))).trans hALenPrep,
   (hPrEx regAOut (isRelocPreservedReg_sys .one 12 (by decide) (by decide))).trans hAOutPrep,
   (hPrEx regRetIdx (isRelocPreservedReg_sys .one 13 (by decide) (by decide))).trans hRetPrep,
   (unpackWords_congr E.P.w _ _ fun q _ =>
     hMemOutEx (E.P.qSaveBase + q) (Or.inr (by have := (params_geom E.P).2.2.2.2.2.2.2; omega))).trans hQSavePrep,
   fun a ha => (hMemOutEx a (Or.inl ha)).trans (hMemPrepLo a ha),
   fun j => (hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j))).trans (hRegsAPrep j)⟩

private structure Stage1LoopInvAt (E : Link2Env G) (fuel_A : ℕ) (c_A : RAMCfg E.r_A) (c_L : E.Cfg)
    (snap_R : RAMSnapshot E.R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ) : Prop where
  base : LoopBaseInvAt E (E.P.advBasePC₁ E.R) E.R.tInit E.qInit fuel_A c_A c_L snap_R rem tUsed qUsed
  loop_R : RAMStage1LoopHaltsByKindAt E.wire E.R E.P.w RAMMacros.none 2 E.P.qFuel₂ E.qCD E.qRes E.qFin
    E.qPreK E.qPostK E.P.n E.P.nIO E.S_R E.ansA pqPrimAnsBudget pqPrimAnsBudget (fun _ => True)
    (c_L.data.regs regStage) rem snap_R
  stg_sum : c_A.queries + c_L.data.regs regStage = E.P.qFuel₁
  qcap_sum : c_L.queries + c_L.data.regs regCap0 = min (E.P.caps₁ 0) (2 ^ E.P.w - 1)
  t_unif : tUsed ≤ E.R.tInit + (E.P.qFuel₁ - c_L.data.regs regStage) * E.R.tPre
  q_unif : qUsed ≤ E.qInit + (E.P.qFuel₁ - c_L.data.regs regStage) * max (E.qPreK 0) (E.qPreK 1)
  time_L : c_L.time ≤ c_A.time + 2 * tUsed + 16 * qUsed +
    (E.P.qFuel₁ - c_L.data.regs regStage) * (85 * E.P.nIO) + 11 * E.P.nIO
  cap_all : ∀ x₂ : { x : Bytes × Bytes // E.FitsIO x },
    IsQueryBoundP (simP (E.stage1Rhs c_A (c_L.data.regs regStage) snap_R >>= fun cm => E.eval2 cm.2 x₂.1)) isR (c_L.data.regs regCap0)

private structure Stage2LoopInvAt (E : Link2Env G) (x₂ : Bytes × Bytes) (fuel_A : ℕ) (c_A : RAMCfg E.r_A) (c_L : E.Cfg)
    (snap_R : RAMSnapshot E.R.r) (rem : Fin 2 → ℕ) (tUsed qUsed : ℕ) : Prop where
  base : LoopBaseInvAt E (E.P.advBasePC₂ E.R) E.R.tRes E.qRes fuel_A c_A c_L snap_R rem tUsed qUsed
  loop_R : RAMStage2PostLoopHaltsByKindAt E.wire E.R E.P.w RAMMacros.none 2 E.qPostK E.qFin E.P.n E.S_R
    E.ansA pqPrimAnsBudget x₂ (c_L.data.regs regStage) rem snap_R
  x2Len_ok : c_L.data.mem E.P.x2SaveBase = (BitCodec.encode x₂).length
  x2Unp_ok : unpackWords E.P.w c_L.data.mem (E.P.x2SaveBase + 1) (BitCodec.encode x₂).length = BitCodec.encode x₂
  stg_le : c_L.data.regs regStage ≤ E.P.qFuel₂
  stg_qA : E.P.qFuel₂ - c_L.data.regs regStage ≤ c_A.queries
  qcap_le : c_L.queries + c_L.data.regs regCap0 ≤ min (E.P.caps₁ 0) (2 ^ E.P.w - 1)
  t_unif : tUsed ≤ E.R.tRes + (E.P.qFuel₂ - c_L.data.regs regStage) * E.R.tPost
  q_unif : qUsed ≤ E.qRes + (E.P.qFuel₂ - c_L.data.regs regStage) * max (E.qPostK 0) (E.qPostK 1)
  time_L : c_L.time ≤ c_A.time + 2 * tUsed + 16 * qUsed +
    (E.P.qFuel₂ - c_L.data.regs regStage) * (85 * E.P.nIO) + 77 * E.P.nIO
  cap_rem : IsQueryBoundP (simP (E.stage2Rhs x₂ c_A (c_L.data.regs regStage) snap_R)) isR (c_L.data.regs regCap0)

private theorem Stage1LoopInvAt.advStep {E : Link2Env G} {fuel_A : ℕ}
    {c_A c_A' : RAMCfg E.r_A} {c_L c_L' : E.Cfg} {snap_R : RAMSnapshot E.R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hI : Stage1LoopInvAt E (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    (hB : LoopBaseInvAt E (E.P.advBasePC₁ E.R) E.R.tInit E.qInit fuel_A c_A' c_L' snap_R rem tUsed qUsed)
    (hStg : c_L'.data.regs regStage = c_L.data.regs regStage) (hCap : c_L'.data.regs regCap0 = c_L.data.regs regCap0)
    (htA : c_A'.time = c_A.time + 1) (hqA : c_A'.queries = c_A.queries)
    (htL : c_L'.time = c_L.time + 1) (hqL : c_L'.queries = c_L.queries)
    (hCapAll : ∀ x₂ : { x : Bytes × Bytes // E.FitsIO x },
      IsQueryBoundP (simP (E.stage1Rhs c_A' (c_L'.data.regs regStage) snap_R >>= fun cm => E.eval2 cm.2 x₂.1)) isR (c_L'.data.regs regCap0)) :
    Stage1LoopInvAt E fuel_A c_A' c_L' snap_R rem tUsed qUsed :=
  ⟨hB, hStg.symm ▸ hI.loop_R, by rw [hqA, hStg]; exact hI.stg_sum, by rw [hqL, hCap]; exact hI.qcap_sum,
    hStg.symm ▸ hI.t_unif, hStg.symm ▸ hI.q_unif, by rw [htA, hStg]; have := hI.time_L; omega, hCapAll⟩

private theorem Stage2LoopInvAt.advStep {E : Link2Env G} {x₂ : Bytes × Bytes} {fuel_A : ℕ}
    {c_A c_A' : RAMCfg E.r_A} {c_L c_L' : E.Cfg} {snap_R : RAMSnapshot E.R.r} {rem : Fin 2 → ℕ} {tUsed qUsed : ℕ}
    (hI : Stage2LoopInvAt E x₂ (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed)
    (hB : LoopBaseInvAt E (E.P.advBasePC₂ E.R) E.R.tRes E.qRes fuel_A c_A' c_L' snap_R rem tUsed qUsed)
    (hStg : c_L'.data.regs regStage = c_L.data.regs regStage) (hCap : c_L'.data.regs regCap0 = c_L.data.regs regCap0)
    (htA : c_A'.time = c_A.time + 1) (hqA : c_A'.queries = c_A.queries)
    (htL : c_L'.time = c_L.time + 1) (hqL : c_L'.queries = c_L.queries)
    (hMemHi : ∀ a ≥ E.P.bankBase, c_L'.data.mem a = c_L.data.mem a)
    (hCapRem : IsQueryBoundP (simP (E.stage2Rhs x₂ c_A' (c_L'.data.regs regStage) snap_R)) isR (c_L'.data.regs regCap0)) :
    Stage2LoopInvAt E x₂ fuel_A c_A' c_L' snap_R rem tUsed qUsed :=
  have hX2 := E.x2Pres (fun a ha => hMemHi a (le_trans (params_geom E.P).2.2.2.1 ha)) hI.x2Len_ok hI.x2Unp_ok
  ⟨hB, hStg.symm ▸ hI.loop_R, hX2.1, hX2.2,
    hStg.symm ▸ hI.stg_le, by rw [hqA, hStg]; exact hI.stg_qA, by rw [hqL, hCap]; exact hI.qcap_le,
    hStg.symm ▸ hI.t_unif, hStg.symm ▸ hI.q_unif, by rw [htA, hStg]; have := hI.time_L; omega, hCapRem⟩

private theorem Link2Env.loopBudget0 (E : Link2Env G) {tBase qBase tStep qStep m tUsed qUsed dt dq : ℕ}
    {rem : Fin 2 → ℕ} (htU : tUsed ≤ tBase + m * tStep) (hqU : qUsed ≤ qBase + m * qStep)
    (htS : tUsed + E.tP rem ≤ tBase + E.tP E.counts) (hqS : qUsed + E.qP rem ≤ qBase + E.qP E.counts)
    (hm : m ≤ E.P.qFuel₁) (htStep : tStep ≤ max E.R.tPre E.R.tPost)
    (hqStep : qStep ≤ max (E.qPreK 0) (E.qPreK 1) + max (E.qPostK 0) (E.qPostK 1))
    (hTB : tBase + dt ≤ E.R.tInit + E.R.tCD + E.R.tRes + E.R.tFin)
    (hQB : qBase + dq ≤ E.qInit + E.qCD + E.qRes + E.qFin) :
    E.T_A + 2 * (tUsed + dt) + 16 * (qUsed + dq) + (17 * (0 / 2) - 0) +
      120 * ((E.P.qFuel₁ + 1) * (E.P.nIO + 1)) ≤ E.T_H :=
  E.time_bound_apply (by have := Nat.mul_le_mul hm htStep; omega)
    (by have := Nat.mul_le_mul hm hqStep; rw [Nat.mul_add] at this; omega)
    (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _)

private theorem Link2Env.loopBudgetStep (E : Link2Env G) {tBase qBase tStep qStep m tUsed qUsed sf qK dt dq nw : ℕ}
    {rem rem' : Fin 2 → ℕ} (htU : tUsed ≤ tBase + m * tStep) (hqU : qUsed ≤ qBase + m * qStep)
    (htS : tUsed + E.tP rem ≤ tBase + E.tP E.counts) (hqS : qUsed + E.qP rem ≤ qBase + E.qP E.counts)
    (hm1 : m + 1 ≤ E.P.qFuel₁) (htStep : tStep ≤ max E.R.tPre E.R.tPost)
    (hqStep : qStep ≤ max (E.qPreK 0) (E.qPreK 1) + max (E.qPostK 0) (E.qPostK 1))
    (hTB : tBase ≤ E.R.tInit + E.R.tCD + E.R.tRes + E.R.tFin)
    (hQB : qBase ≤ E.qInit + E.qCD + E.qRes + E.qFin)
    (hSF : sf ≤ tStep) (hQK : qK ≤ qStep)
    (htPot : sf + E.tP rem' ≤ E.tP rem) (hqPot : qK + E.qP rem' ≤ E.qP rem)
    (hdt : dt ≤ sf) (hdq : dq ≤ qK) (hnwU : nw ≤ E.R.tPre) (hnwS : nw ≤ sf) :
    E.T_A + 2 * (tUsed + dt) + 16 * (qUsed + dq) + (17 * (nw / 2) - nw) +
      120 * ((E.P.qFuel₁ + 1) * (E.P.nIO + 1)) ≤ E.T_H :=
  E.time_bound_apply
    (by have h := Nat.mul_le_mul hm1 htStep; rw [Nat.add_mul, Nat.one_mul] at h; omega)
    (by have h := Nat.mul_le_mul hm1 hqStep; rw [Nat.add_mul, Nat.one_mul, Nat.mul_add] at h; omega)
    hnwU (by omega) (by omega) (by omega)

private theorem Link2Env.finishStage2Done (E : Link2Env G) {snap_R : RAMSnapshot E.R.r} {c_R0 : RAMCfg E.R.r}
    {c_fin : E.Cfg} {b : Bool} {x₂ : Bytes × Bytes} (hFitsR : RAMDataFits E.P.w snap_R.data)
    (hLoadR0' : ramLoad E.P.w snap_R (BitCodec.encode b ++ BitCodec.encode x₂) = some c_R0)
    (hcR0_t : c_R0.time = 0) (hcR0_q : c_R0.queries = 0)
    (hRunFin : npRamRunHaltsAt primSpec E.P.w E.R.finishP E.R.tFin E.qFin E.S_R pqPrimAnsBudget (fun s => ∀ a ∈ s, a < E.P.bankSize)
      (fun out snap' => ((∀ a ∈ snap'.touched, a < E.S_R) ∧
        (∃ out_1 tail, BitCodec.decode (α := Bytes) out = some (out_1, tail))) ∧ 1 + wordsFor E.P.w out.length ≤ E.R.tFin)
      E.R.tFin c_R0)
    (hRelFin : Computational.Proofs.WordRAM.Link.NativePhaseReloc.PhaseRel E.P.w E.P.bankBase E.P.bankSize c_R0 c_fin)
    (hpcFin : c_fin.pc = E.P.finRelocPC₂ E.R) (hTimeFin : c_fin.time + 2 * E.R.tFin + 16 * E.qFin + 4 ≤ E.T_H)
    (hQCapLe : c_fin.queries + c_fin.data.regs regCap0 ≤ min (E.P.caps₁ 0) (2 ^ E.P.w - 1))
    (hTcFin : c_fin.touched ⊆ E.mTop)
    (hCapFin : IsQueryBoundP (simP (evalP E.P.w E.R.tFin E.R.finishP snap_R
        (BitCodec.encode b ++ BitCodec.encode x₂) >>= fun p => pure (decodeOrDefault ([] : Bytes) p.1)))
      isR (c_fin.data.regs regCap0)) :
    CoupPure (Stage2ExitRel E.P E.R E.r_A E.T_H)
      (simP (E.exec (linkProg2 E.P E.R E.p_A) c_fin))
      (simP (evalP E.P.w E.R.tFin E.R.finishP snap_R
        (BitCodec.encode b ++ BitCodec.encode x₂) >>= fun p => pure (decodeOrDefault ([] : Bytes) p.1))) := by
  obtain ⟨_, _, _, _, _, _, _, _, hProgFin, _⟩ := linkProg2_segments E.P E.R E.p_A
  refine relocPhase_coup_step (I := Unit) () (K := fun _ p => pure (decodeOrDefault ([] : Bytes) p.1))
    E.hL (by rw [E.hL.hMode2] at hProgFin; exact hProgFin) hFitsR hLoadR0' hcR0_t hcR0_q
    hRunFin hRelFin hpcFin (by omega) (fun _ => hCapFin)
    (fun out_R _ t_fin q_fin c_exit hpcEx htFin_le hqFin_le hPostFin _ _ _ _ _ _ _ _ _ _
      hOutUnp hOutRange hTEx _ hQCapEx hTcEx _ _ _ => ?_)
  obtain ⟨c_end, hExEnd, hqEnd, htEnd, htcEnd⟩ :=
    finExit2_exec (W := primSpec) (maxTime := E.T_H) E.hL c_exit hpcEx hOutUnp hOutRange (by omega)
  dsimp only [simP, Link2Env.exec]; rw [hExEnd, simulateQ_pure, simulateQ_pure]; refine CoupPure.pure ?_
  obtain ⟨_, out, tail, hDecOut⟩ := hPostFin
  refine ⟨out_R, c_end, rfl, by omega, by have := Nat.min_le_left (E.P.caps₁ 0) (2 ^ E.P.w - 1); omega,
    tc_sub_step htcEnd (tc_sub_step hTcEx hTcFin), out, tail, hDecOut, by simp [decodeOrDefault, hDecOut]⟩

private theorem link2_adv_loop (E : Link2Env G) {β : Type}
    {advBase tBase qBase qH hH fPC : ℕ} {prog : RAMProgram E.Regs}
    (hAdvUnit : ProgAt prog advBase (compileAdvUnit embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB advBase qH hH fPC E.p_A))
    (ExitRel : Option (List Bool × E.Cfg) → β → Prop)
    (RHS : RAMCfg E.r_A → ℕ → RAMSnapshot E.R.r → OracleComp (unifSpec + primSpec) β)
    (Extra : ℕ → RAMCfg E.r_A → E.Cfg → RAMSnapshot E.R.r → (Fin 2 → ℕ) → ℕ → ℕ → Prop)
    (hStepTime : ∀ {fuel_A c_A c_L snap_R rem tUsed qUsed},
      LoopBaseInvAt E advBase tBase qBase (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed →
      Extra (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed → c_L.time + 7 ≤ E.T_H)
    (hDetRhs : ∀ {c_A c_A' stg snap_R}, E.oaCfg c_A = E.oaCfg c_A' → RHS c_A stg snap_R = RHS c_A' stg snap_R)
    (hDetEx : ∀ {fuel_A c_A c_A' c_L c_L' snap_R rem tUsed qUsed},
      LoopBaseInvAt E advBase tBase qBase fuel_A c_A' c_L' snap_R rem tUsed qUsed →
      Extra (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed → E.oaCfg c_A = E.oaCfg c_A' →
      c_L'.data.regs regStage = c_L.data.regs regStage → c_L'.data.regs regCap0 = c_L.data.regs regCap0 →
      c_A'.time = c_A.time + 1 → c_A'.queries = c_A.queries → c_L'.time = c_L.time + 1 → c_L'.queries = c_L.queries →
      (∀ a ≥ E.P.bankBase, c_L'.data.mem a = c_L.data.mem a) → Extra fuel_A c_A' c_L' snap_R rem tUsed qUsed)
    (hRandRhs : ∀ {c_A : RAMCfg E.r_A} {stg snap_R} {s : Fin E.r_A}
      {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg E.r_A},
      E.oaCfg c_A = OracleComp.queryBind (spec := unifSpec + G) (.inl (c_A.data.regs s)) (fun v => E.oaCfg (c_A_next v)) →
      simP (RHS c_A stg snap_R) =
        ((query (spec := unifSpec + specAnsAt primSpec pqPrimAnsBudget) (.inl (c_A.data.regs s)) : OracleComp _ _) >>=
          fun v => simP (RHS (c_A_next v) stg snap_R)))
    (hRandEx : ∀ {fuel_A} {c_A : RAMCfg E.r_A} {c_L snap_R rem tUsed qUsed} {s : Fin E.r_A}
      {c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg E.r_A} {c_L_next : Fin (c_A.data.regs s + 1) → E.Cfg},
      Extra (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed →
      E.oaCfg c_A = OracleComp.queryBind (spec := unifSpec + G) (.inl (c_A.data.regs s)) (fun v => E.oaCfg (c_A_next v)) →
      ∀ v, LoopBaseInvAt E advBase tBase qBase fuel_A (c_A_next v) (c_L_next v) snap_R rem tUsed qUsed →
      (c_L_next v).data.regs regStage = c_L.data.regs regStage → (c_L_next v).data.regs regCap0 = c_L.data.regs regCap0 →
      (c_A_next v).time = c_A.time + 1 → (c_A_next v).queries = c_A.queries →
      (c_L_next v).time = c_L.time + 1 → (c_L_next v).queries = c_L.queries →
      (c_L_next v).data.mem = c_L.data.mem → Extra fuel_A (c_A_next v) (c_L_next v) snap_R rem tUsed qUsed)
    (onQuery : ∀ {fuel_A} {c_A : RAMCfg E.r_A} {c_L snap_R rem tUsed qUsed} {ptr len outR outLen : Fin E.r_A} {siteIdx gq c_q},
      let k_kind : Fin 2 := ⟨E.wire.game.kind gq, E.hW.kind_lt gq⟩; let k_cont := E.kCont c_A ptr len outR outLen gq
      LoopBaseInvAt E advBase tBase qBase (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed →
      Extra (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed →
      siteIdx < (advQuerySitesAux 0 E.p_A).length →
      (advQuerySitesAux 0 E.p_A)[siteIdx]? = some (c_A.pc, ptr, len, outR, outLen) →
      c_A.queries + 1 ≤ E.P.qFuel₁ → c_A.time ≤ E.T_A →
      E.oaCfg c_A = OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont →
      (BitCodec.encode gq).length ≤ E.P.n → 0 < rem k_kind →
      (∀ (a : G.Range gq) (k' : Fin 2), IsQueryBoundP (k_cont a) (E.isK k') (Function.update rem k_kind (rem k_kind - 1) k')) →
      (∀ a : G.Range gq, AllGameQueriesFit E.P.n (k_cont a)) →
      E.ShortStep fuel_A c_A ptr len outR outLen gq →
      (∀ ans : G.Range gq, ShortAnsAt G E.ansA gq ans →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'); let ws := packBits E.P.w bits
        let c_A' := nextAdvCfg E.P.w c_A ptr len outR outLen gq ans
        Fits E.P.w bits.length → Fits E.P.w (c_A.data.regs outR + ws.length) → c_A'.time ≤ E.T_A → E.advCanon fuel_A c_A') →
      E.exec prog c_L = E.exec prog c_q → c_q.pc = qH → c_q.data.mem = c_L.data.mem → c_q.queries = c_L.queries →
      c_q.touched = c_L.touched → c_q.time ≤ c_L.time + 6 →
      c_q.data.regs regAPtr + wordsFor E.P.w (c_q.data.regs regALen) ≤ E.P.bankBase →
      unpackWords E.P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = BitCodec.encode gq →
      c_q.data.regs regALen = (BitCodec.encode gq).length → c_q.data.regs regAOut = c_A.data.regs outR →
      c_q.data.regs regRetIdx = siteIdx →
      (∀ rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin E.Regs)), c_q.data.regs rg = c_L.data.regs rg) →
      (∀ c_A' c_L' snap_R' rem' tUsed' qUsed',
        LoopBaseInvAt E advBase tBase qBase fuel_A c_A' c_L' snap_R' rem' tUsed' qUsed' →
        Extra fuel_A c_A' c_L' snap_R' rem' tUsed' qUsed' →
        CoupPure ExitRel (simP (E.exec prog c_L')) (simP (RHS c_A' (c_L'.data.regs regStage) snap_R'))) →
      CoupPure ExitRel (simP (E.exec prog c_L)) (simP (RHS c_A (c_L.data.regs regStage) snap_R)))
    (onHalt : ∀ {fuel_A} {c_A : RAMCfg E.r_A} {c_L snap_R rem tUsed qUsed b rem_b c_h},
      LoopBaseInvAt E advBase tBase qBase (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed →
      Extra (fuel_A + 1) c_A c_L snap_R rem tUsed qUsed → c_A.time ≤ E.T_A → E.oaCfg c_A = .pure b →
      E.exec prog c_L = E.exec prog c_h → c_h.pc = hH → c_h.data.mem = c_L.data.mem → c_h.queries = c_L.queries →
      c_h.touched = c_L.touched → c_h.time ≤ c_L.time + 4 → c_h.data.regs regAPtr < E.P.bankBase →
      BitCodec.decode (α := Bool) (unpackWords E.P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen)) = some (b, rem_b) →
      (∀ rg ∉ ([regAPtr, regALen] : List (Fin E.Regs)), c_h.data.regs rg = c_L.data.regs rg) →
      CoupPure ExitRel (simP (E.exec prog c_L)) (simP (RHS c_A (c_L.data.regs regStage) snap_R))) :
    ∀ fuel_A c_A c_L snap_R rem tUsed qUsed,
      LoopBaseInvAt E advBase tBase qBase fuel_A c_A c_L snap_R rem tUsed qUsed →
      Extra fuel_A c_A c_L snap_R rem tUsed qUsed →
      CoupPure ExitRel (simP (E.exec prog c_L)) (simP (RHS c_A (c_L.data.regs regStage) snap_R)) := by
  intro fuel_A; induction fuel_A with
  | zero => intro _ _ _ _ _ _ hB _; exact False.elim hB.halts_A
  | succ fuel_A ih =>
      intro c_A c_L snap_R rem tUsed qUsed hB hEx
      have hT7 := hStepTime hB hEx
      rcases adv_step_classify_at G primSpec embA2 embA2_injective
          regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          (embA2_nodup E.R.r E.r_A) embA2_disj_stubRegs (addrBound := E.P.bankBase) (maxTime_L := E.T_H)
          hAdvUnit hB.halts_A hB.pc_eq hB.regs_A hB.mem_A with
        ⟨c_A', hSW, hHalts', htA', hqA', hStepL⟩ |
        ⟨d, s, c_A_next, hpA, htA1, hSW, hHaltsNext, hTimeQNext, hStepL⟩ |
        ⟨ptr, len, outR, outLen, siteIdx, gq, rem_q, hpA, ⟨hkLt, hSiteEq⟩, hqALt, hPreT,
          hFitQ, hRangeIn, hUnpEq, hDecQ, hShortStep, hStepL⟩ |
        ⟨ptr, len, outBits, c_A', _, hSW, _, hUnpL, hPreT, _, hRangeIn, hPostA, hStepL⟩
      · obtain ⟨c_L', hExL, hpcL', hRegsA', hFrA', hMemA', hMemHi', htL', hqL', htcL'⟩ := hStepL (by omega)
        obtain ⟨hEqOA, hStgEq, hCap0, hBase'⟩ := hB.detStep hSW hHalts' htA' hpcL' hRegsA' hFrA' hMemA' hMemHi' htcL'
        dsimp only [Link2Env.exec]; rw [hExL, hDetRhs hEqOA, ← hStgEq]
        exact ih c_A' c_L' snap_R rem tUsed qUsed hBase' (hDetEx hBase' hEx hEqOA hStgEq hCap0 htA' hqA' htL' hqL' hMemHi')
      · obtain ⟨c_L_next, hExL, hNextProps⟩ := hStepL (by omega)
        have hEqOA : E.oaCfg c_A = OracleComp.queryBind (spec := unifSpec + G) (.inl (c_A.data.regs s))
            fun v => E.oaCfg (c_A_next v) :=
          clampAdvCompAt_randStep (ansA := E.ansA) (ans₀ := E.ans₀) (dAOut := E.P.dAOut) hSW (by omega)
        dsimp only [Link2Env.exec]; rw [hExL, hRandRhs hEqOA]; dsimp only [simP]; rw [simulateQ_bind, simulateQ_spec_query]
        refine CoupPure.query_inl (c_A.data.regs s) _ _ fun v => ?_
        obtain ⟨hpcV, hRegsAV, hFrAV, hMemEqV, htLV, hqLV, htcLV⟩ := hNextProps v
        obtain ⟨htAV, hqAV⟩ := hTimeQNext v
        obtain ⟨hStgEq, hCap0, hBase'⟩ := hB.randStep hpA htA1 hSW hEqOA v (hHaltsNext v) hpcV hRegsAV hFrAV hMemEqV htcLV
        rw [← hStgEq]
        exact ih (c_A_next v) (c_L_next v) snap_R rem tUsed qUsed hBase'
          (hRandEx hEx hEqOA v hBase' hStgEq hCap0 htAV hqAV htLV hqLV hMemEqV)
      · obtain ⟨hEqOA, hUnpEnc, hULen, hQLenEnc, hFitSite, hkRemPos, hRemUpd, hFitUpd, hCanonNext⟩ :=
          E.querySitePrep hB hpA hkLt hPreT hFitQ hDecQ hShortStep
        obtain ⟨c_q, hExQ, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPtrQ, hALenQ, hAOutQ, hRetQ, hFrQ⟩ := hStepL hFitSite (by omega)
        exact onQuery hB hEx hkLt (by rw [List.getElem?_eq_getElem hkLt, hSiteEq]) hqALt (by omega) hEqOA hQLenEnc hkRemPos
          hRemUpd hFitUpd hShortStep hCanonNext hExQ hpcQ hmemQ hqQ htcQ htQ
          (by rw [hAPtrQ, hALenQ]; have := E.hW.gq_enc_pos gq; exact ptr_add_wordsFor_le_of_Ico E.hwPos (by omega) hRangeIn)
          (by rw [hmemQ, hAPtrQ, hALenQ, hUnpEq, hUnpEnc]) (by rw [hALenQ, hULen]) hAOutQ hRetQ hFrQ ih
      · obtain ⟨b, rem_b, hDecB⟩ := hPostA
        have hPureB : E.oaCfg c_A = .pure b :=
          clampAdvCompAt_haltSite (ansA := E.ansA) (ans₀ := E.ans₀) (dAOut := E.P.dAOut) hSW (by omega) hDecB
        obtain ⟨c_h, hExH, hpcH, hmemH, hqH, htcH, htH, hAPtrH, hALenH, hFrH⟩ := hStepL (by omega)
        exact onHalt hB hEx (by omega) hPureB hExH hpcH hmemH hqH htcH htH
          (hAPtrH.symm ▸ aPtr_lt_of_halt E.hwPos hUnpL hDecB hRangeIn)
          (by rw [hmemH, hAPtrH, hALenH, hUnpL]; exact hDecB) hFrH

private theorem stage1_loop_coup_at (E : Link2Env G) :
    ∀ fuel_A c_A c_L snap_R rem tUsed qUsed,
      Stage1LoopInvAt E fuel_A c_A c_L snap_R rem tUsed qUsed →
      CoupPure (Stage1ExitRelAt E) (simP (E.exec (linkProg1 E.P E.R E.p_A) c_L))
        (simP (E.stage1Rhs c_A (c_L.data.regs regStage) snap_R)) := by
  obtain ⟨hnIO_num, _, hw192, hnIO_ge⟩ := nIO_pos_large E.hL
  obtain ⟨_, _, _, _, _, hProgPre, _, _, hProgCD, _, _, hAdvUnit, _⟩ := linkProg1_segments E.P E.R E.p_A
  intro fuel_A c_A c_L snap_R rem tUsed qUsed hInv
  refine link2_adv_loop E hAdvUnit (Stage1ExitRelAt E) E.stage1Rhs (Stage1LoopInvAt E)
    (fun {fuel_A c_A c_L snap_R rem tUsed qUsed} hB hI => by
      have hcAT : c_A.time ≤ E.T_A := hB.halts_A.1
      have := E.loopBudget0 hI.t_unif hI.q_unif hB.t_split hB.q_split
        (Nat.sub_le _ _) (Nat.le_max_left _ _) (Nat.le_add_right _ _) (by omega) (by omega) (dt := 0) (dq := 0)
      have := linkOv_bound (Nat.sub_le E.P.qFuel₁ (c_L.data.regs regStage)) (nIO := E.P.nIO) (a := 12) (by decide)
      have := hI.time_L; omega)
    (fun hEq => by dsimp only [Link2Env.stage1Rhs]; rw [hEq])
    (fun hB hI hEq hStg hCap htA hqA htL hqL _ =>
      hI.advStep hB hStg hCap htA hqA htL hqL fun x₂ => by
        dsimp only [Link2Env.stage1Rhs]; rw [hStg, hCap, ← hEq]; exact hI.cap_all x₂)
    (fun hEq => by
      dsimp only [simP, Link2Env.stage1Rhs, Link2Env.s1Loop]; rw [hEq]
      change simP (query (spec := unifSpec + primSpec) (.inl _) >>= fun v => E.stage1Rhs _ _ _) = _
      dsimp only [simP]; rw [simulateQ_bind, simulateQ_HasQuery_query]; rfl)
    (fun hI hEq v hB hStg hCap htA hqA htL hqL _ =>
      hI.advStep hB hStg hCap htA hqA htL hqL fun x₂ => by
        rw [hStg, hCap]; have hCx := hI.cap_all x₂; dsimp only [Link2Env.stage1Rhs, Link2Env.s1Loop] at hCx; rw [hEq] at hCx
        change IsQueryBoundP (simP ((query (spec := unifSpec + primSpec) (.inl _) >>= _) >>= _)) _ _ at hCx
        rw [bind_assoc] at hCx; exact cap_inl_query_unwrap hCx v)
    (fun {fuel_A c_A c_L snap_R rem tUsed qUsed ptr len outR outLen siteIdx gq c_q}
        hB hI hkLt hSiteOpt hqALt hCAT hEqOA hQLenEnc hkRemPos hRemUpd hFitUpd hShortStep hCanonNext
        hExQ hpcQ hmemQ hqQ htcQ htQ hRangeQ hUnpQ hALenQ hAOutQ hRetQ hFrQ ih => by
      have hStgPos : 0 < c_L.data.regs regStage := by have := hI.stg_sum; omega
      obtain ⟨stg', hStgSucc⟩ : ∃ stg', c_L.data.regs regStage = stg' + 1 := ⟨c_L.data.regs regStage - 1, by omega⟩
      let k_kind : Fin 2 := ⟨E.g.kind gq, E.hW.kind_lt gq⟩
      let k_cont := E.kCont c_A ptr len outR outLen gq
      have hStepFuelU := stepFuel_le_unif E.P.w E.R.tPre E.R.tPreK E.g gq
      have hm1Le : E.P.qFuel₁ - c_L.data.regs regStage + 1 ≤ E.P.qFuel₁ := by have := hI.stg_sum; omega
      obtain ⟨htPotStep, hqPotStep⟩ := pot_step (R := E.R) (g := E.g) (w := E.P.w) (n := E.P.n)
        (tStep := E.R.tPre) (tStepK := E.R.tPreK) (qK := E.qPreK) (qPreK := E.qPreK) (qPostK := E.qPostK)
        (k := k_kind) E.Rk2.1 rfl (by rw [E.encQ]; exact hQLenEnc) hkRemPos (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hPreBudget := E.loopBudgetStep hI.t_unif hI.q_unif hB.t_split hB.q_split
        hm1Le (Nat.le_max_left _ _) (Nat.le_add_right _ _) (by omega) (by omega) hStepFuelU
        (fin2_le_max E.qPreK k_kind) htPotStep hqPotStep le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _)
      have hPreOv := linkOv_bound hm1Le (nIO := E.P.nIO) (a := 20) (by decide)
      have hPreExpand : (E.P.qFuel₁ - c_L.data.regs regStage + 1) * (85 * E.P.nIO) =
          (E.P.qFuel₁ - c_L.data.regs regStage) * (85 * E.P.nIO) + 85 * E.P.nIO := by ring
      have hLoopSucc := hI.loop_R; rw [hStgSucc] at hLoopSucc
      obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunPre⟩ :=
        E.phaseToRun (hLoopSucc.2 gq k_kind rfl hkRemPos (by rw [E.hW.encQ_eq]; exact hQLenEnc))
      have hLoadR0' : ramLoad E.P.w snap_R (BitCodec.encode gq) = some c_R0 := by rwa [← E.hW.encQ_eq]
      have hStgQ : c_q.data.regs regStage = stg' + 1 := (hFrQ regStage (by tl2a_nmem)).trans hStgSucc
      obtain ⟨hZQ, hOQ, hWQ, hBQ, hBSzQ, hCapsQ, hRegsRQ, hMemRQ⟩ := hB.after_stub hFrQ hmemQ
      obtain ⟨c_pre, hExPre, hpcPre, hqPre, htPre, htcPre, hRelPre, hStgPre, hQSavePre, hMemPreLo, _, hFrPre⟩ :=
        segQPre1_pos_exec (W := primSpec) (maxTime := E.T_H) E.hL hQLenEnc hLoadR0' c_q hpcQ
          hZQ hOQ hWQ hBQ hBSzQ hCapsQ hRegsRQ hMemRQ (by rw [hStgQ]; omega)
          (by rw [hStgQ]; have hQF := E.hL.hQFuelFits; have := hI.stg_sum; unfold Fits at hQF ⊢; omega)
          hUnpQ hRangeQ (by have := hI.time_L; omega)
      rw [hExQ]; dsimp only [Link2Env.exec, Link2Env.stage1Rhs]; rw [hExPre, hEqOA, hStgSucc]
      let branchPre : List Bool × RAMSnapshot E.R.r → OracleComp (unifSpec + primSpec) (Bytes × RAMTransducerMid G Bool E.R.r) :=
        fun p => match p.1 with
          | true :: chBits => pure (decodeOrDefault ([] : Bytes) chBits, .paused gq p.2 k_cont)
          | false :: respBits => E.s1Loop (k_cont (E.g.decR gq respBits)) stg' p.2
          | [] => E.s1Loop (k_cont (E.g.decR gq [])) stg' p.2
      have hLoopInr : E.s1Loop (OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont) (stg' + 1) snap_R =
          (evalP E.P.w (stepFuel E.P.w E.R.tPre E.R.tPreK E.g gq) E.R.handlePreP snap_R (BitCodec.encode gq) >>= branchPre) :=
        (bind_congr fun ⟨_, _⟩ => rfl).trans (congrArg (· >>= branchPre) (by rw [E.encQ]))
      rw [hLoopInr]
      have hCapPre : c_pre.data.regs regCap0 = c_L.data.regs regCap0 :=
        (hFrPre _ (by tl2a_nmem)).trans (hFrQ _ (by tl2a_nmem))
      refine relocPhase_coup_step (I := { x : Bytes × Bytes // E.FitsIO x })
        ⟨([], []), E.hW.dIn₂_len⟩ (K := fun x₂ p => branchPre p >>= fun cm => E.eval2 cm.2 x₂.1)
        E.hL (by rw [E.hL.hMode1] at hProgPre; exact hProgPre) hB.fits_R hLoadR0' hcR0_t hcR0_q
        hRunPre hRelPre hpcPre (by have := hI.time_L; omega)
        (fun x₂ => by
          have hCx := hI.cap_all x₂; dsimp only [Link2Env.stage1Rhs] at hCx
          rw [hEqOA, hStgSucc, hLoopInr, bind_assoc] at hCx; rwa [hCapPre])
        (fun out_R snap_R' t_pre q_pre c_exit hpcEx htPre_le hqPre_le hPostPre hWordsPre
          hFitsEnd hRegsEnd hMemEnd hZeroEx hOneEx hBankEx hBankSzEx hCapsEx hWordsFitEx
          hOutUnp hOutRange hTEx _ hQCapEx hTcEx hMemOutEx hPrEx hCapEx => ?_)
      obtain ⟨hWEx, hStgEx, hALenEx, hAOutEx, hRetEx, hQSaveEx, hExBank0, hExRegsA⟩ :=
        E.relocExitRegs hPrEx hMemOutEx ((hFrPre _ (by tl2a_nmem)).trans hWQ) (by rw [hStgPre, hStgQ])
          (by rw [hFrPre _ (by tl2a_nmem), hALenQ]) (by rw [hFrPre _ (by tl2a_nmem), hAOutQ])
          (by rw [hFrPre _ (by tl2a_nmem), hRetQ]) hQSavePre
          (fun a ha => (hMemPreLo a ha).trans (by rw [hmemQ]; exact hB.mem_A a ha))
          (fun j => (hFrPre (embA2 j) (by tl2a_nmem)).trans ((hFrQ (embA2 j) (embA2_disj_stubRegs j)).trans (hB.regs_A j)))
      rcases hOutCases : out_R with _ | ⟨tag, payload⟩
      · rw [hOutCases] at hPostPre; exact False.elim hPostPre.2
      · cases tag
        · rw [hOutCases] at hPostPre hOutUnp
          obtain ⟨_, hRespEnc, hRespLenAt, hLoopNext⟩ := hPostPre
          obtain ⟨hShortEff, hBitsEffEq, hAOutBank0', hFitBits, hFitOutR, htA_next, hHaltsA_next⟩ :=
            E.effResp_step_at hRespEnc hRespLenAt hShortStep
          let a_dec := E.g.decR gq payload
          let a_eff := if (BitCodec.encode a_dec).length ≤ E.ansA gq then a_dec else E.ans₀ gq
          obtain ⟨c_cont, hExCont, hpcCont, hqCont, htCont, htcCont, _, hOutLenCont,
              hMemContLo, hMemContBank, _, hFrCont⟩ :=
            segPostPre1_cont_exec (W := primSpec) (maxTime := E.T_H) E.hL hQLenEnc hkLt hSiteOpt
              c_exit hpcEx hZeroEx hOneEx hWEx hALenEx hRetEx hQSaveEx hOutUnp hOutRange
              (by have hUL := unpackWords_length E.hwPos c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen)
                  rw [hOutUnp] at hUL; simp at hUL; exact hWordsFitEx 0 (one_le_wordsFor E.hwPos (by omega)))
              (by rw [hAOutEx]; exact hAOutBank0') (by have := hI.time_L; omega)
          rw [hExCont]; dsimp only [branchPre]
          have hStgCont : c_cont.data.regs regStage = stg' := (hFrCont regStage (by tl2a_nmem)).trans hStgEx
          have hCapCont : c_cont.data.regs regCap0 = c_exit.data.regs regCap0 := hFrCont regCap0 (by tl2a_nmem)
          let c_A_cont := nextAdvCfg E.P.w c_A ptr len outR outLen gq a_eff
          change CoupPure _ _ (simP (E.stage1Rhs c_A_cont stg' snap_R')); rw [← hStgCont]
          have hSubEq : E.P.qFuel₁ - stg' = E.P.qFuel₁ - c_L.data.regs regStage + 1 := by have := hI.stg_sum; omega
          have hBase' := LoopBaseInvAt.after_cont (tBase := E.R.tInit) (qBase := E.qInit)
            (tUsed' := tUsed + t_pre) (qUsed' := qUsed + q_pre)
            hpcCont hBitsEffEq hOutLenCont hFrCont (by tl2a_sub_cont)
            hExRegsA hMemContLo hAOutEx hExBank0 hHaltsA_next (hCanonNext a_eff hShortEff hFitBits hFitOutR htA_next)
            (rem_update_le hB.rem_le k_kind) (hRemUpd a_dec) (hFitUpd a_dec) hFitsEnd hRegsEnd hMemContBank hMemEnd
            hZeroEx hOneEx hWEx hBankEx hBankSzEx hCapsEx
            (tc_sub_step htcCont (tc_sub_step hTcEx (tc_sub_step htcPre (htcQ ▸ hB.tc_sub))))
            (by have := hB.t_split; dsimp only [Link2Env.tP] at this ⊢; omega)
            (by have := hB.q_split; dsimp only [Link2Env.qP] at this ⊢; omega)
          exact ih c_A_cont c_cont snap_R' (Function.update rem k_kind (rem k_kind - 1)) (tUsed + t_pre) (qUsed + q_pre) hBase'
            ⟨hBase', hStgCont.symm ▸ hLoopNext, by dsimp [c_A_cont, nextAdvCfg]; rw [hStgCont]; have := hI.stg_sum; omega,
              by rw [hqCont, hCapCont, hQCapEx, hqPre, hqQ, hCapPre]; exact hI.qcap_sum,
              by rw [hStgCont, hSubEq, Nat.add_mul, Nat.one_mul]; have := hI.t_unif; omega,
              by rw [hStgCont, hSubEq, Nat.add_mul, Nat.one_mul]; have := fin2_le_max E.qPreK k_kind; have := hI.q_unif; omega,
              by rw [hStgCont, hSubEq, Nat.add_mul, Nat.one_mul]; dsimp [c_A_cont, nextAdvCfg]; have := hI.time_L; omega,
              fun x₂ => by
                have hExX := hCapEx x₂; rw [hOutCases] at hExX; dsimp only [branchPre] at hExX
                dsimp only [Link2Env.stage1Rhs]; rwa [← hStgCont, ← hCapCont] at hExX⟩
        · rw [hOutCases] at hPostPre hOutUnp hWordsPre
          obtain ⟨_, ⟨ch, tail, hDecCh, _⟩, hPaused2⟩ := hPostPre
          have hOutLenEq : c_exit.data.regs regOutLen = (true :: payload).length := by
            have := unpackWords_length E.hwPos c_exit.data.mem (c_exit.data.regs regOutPtr) (c_exit.data.regs regOutLen)
            rw [hOutUnp] at this; exact this.symm
          have hNwLe : wordsFor E.P.w (c_exit.data.regs regOutLen) ≤ stepFuel E.P.w E.R.tPre E.R.tPreK E.g gq := by
            rw [hOutLenEq]; omega
          have hPauseBudget := E.loopBudgetStep hI.t_unif hI.q_unif hB.t_split hB.q_split
            hm1Le (Nat.le_max_left _ _) (Nat.le_add_right _ _) (by omega) (by omega) hStepFuelU
            (fin2_le_max E.qPreK k_kind) htPotStep hqPotStep htPre_le hqPre_le (le_trans hNwLe hStepFuelU) hNwLe
          have hFitOutLen := E.fits_outLen (len := c_exit.data.regs regOutLen) (by have := hI.time_L; omega)
          obtain ⟨c_end, m_mid, hExPause, hqPause, htPause, htcPause, hPaused1, hMemPause, hMidLo, hMidHi, hFrPause⟩ :=
            segPostPre1_pause_exec (W := primSpec) (maxTime := E.T_H) E.hL c_exit hpcEx
              hZeroEx hOneEx hWEx hFitOutLen hOutUnp hOutRange hWordsFitEx (by have := hI.time_L; omega)
          rw [hExPause]; dsimp only [branchPre, simP]; rw [simulateQ_pure, simulateQ_pure]; refine CoupPure.pure ?_
          have hCapPause := hFrPause regCap0 (by tl2a_nmem)
          have hQSumPause : c_end.queries + c_end.data.regs regCap0 = min (E.P.caps₁ 0) (2 ^ E.P.w - 1) := by
            rw [hqPause, hCapPause, hQCapEx, hqPre, hqQ, hCapPre]; exact hI.qcap_sum
          have hTcPauseAll := tc_sub_step htcPause (tc_sub_step hTcEx (tc_sub_step htcPre (htcQ ▸ hB.tc_sub)))
          exact ⟨payload, c_end, rfl, by have := hI.time_L; omega,
            by have := Nat.min_le_left (E.P.caps₁ 0) (2 ^ E.P.w - 1); omega,
            hTcPauseAll, ⟨ch, tail, hDecCh, by change ch = decodeOrDefault ([] : Bytes) payload; simp only [decodeOrDefault]; rw [show BitCodec.decode payload = some (ch, tail) from hDecCh]⟩,
            ⟨hTcPauseAll, hPaused1, by dsimp only; omega, hFitsEnd,
              fun i => (hFrPause (fR i) (by tl2a_nmem)).trans (hRegsEnd i),
              ⟨m_mid, fuel_A, siteIdx, c_A, ptr, len, outR, outLen, Function.update rem k_kind (rem k_kind - 1), hMemPause,
                fun a ha => (hMidLo (E.P.bankBase + a) (by dsimp [Link2Params.ioOutBase]; omega)).trans (hMemEnd a ha),
                fun j => (hFrPause (embA2 j) (by tl2a_nmem)).trans (hExRegsA j),
                fun a ha => (hMidLo a (by dsimp [Link2Params.ioOutBase]; omega)).trans (hExBank0 a ha),
                (hFrPause regALen (by tl2a_nmem)).trans hALenEx, (hFrPause regAOut (by tl2a_nmem)).trans hAOutEx,
                (hFrPause regRetIdx (by tl2a_nmem)).trans hRetEx,
                (unpackWords_congr E.P.w _ _ fun q _ => hMidHi (E.P.qSaveBase + q) (by omega)).trans hQSaveEx,
                hQLenEnc, hkLt, hSiteOpt, hqALt, hShortStep,
                fun ans hShort => let ⟨h1, h2, h3, _, _⟩ := hShortStep ans hShort; hCanonNext ans hShort h1 h2 h3,
                rfl, rem_update_le hB.rem_le k_kind, fun a => ⟨hRemUpd a, hFitUpd a⟩, hPaused2⟩,
              fun x₂ hx₂ => by rw [hCapPause]; have hExX := hCapEx ⟨x₂, hx₂⟩; rw [hOutCases] at hExX; simpa [branchPre] using hExX⟩⟩)
    (fun {fuel_A c_A c_L snap_R rem tUsed qUsed b rem_b c_h} hB hI hCAT hPureB hExH hpcH hmemH hqH htcH htH hAPtrLt hDecH hFrH => by
      have hBudgetCD := E.loopBudget0 hI.t_unif hI.q_unif hB.t_split hB.q_split
        (Nat.sub_le _ _) (Nat.le_max_left _ _) (Nat.le_add_right _ _) (by omega) (by omega) (dt := E.R.tCD) (dq := E.qCD)
      have hIdleOv := linkOv_bound (Nat.sub_le E.P.qFuel₁ (c_L.data.regs regStage)) (nIO := E.P.nIO) (a := 12) (by decide)
      have hCDHalts := match c_L.data.regs regStage, hI.loop_R with
        | 0, hL0 => hL0 b (E.cAOut_len_le_n b) | _ + 1, hLS => hLS.1 b (E.cAOut_len_le_n b)
      obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunCD⟩ := E.phaseToRun hCDHalts
      obtain ⟨hZH, hOH, _, hBH, hBSzH, hCapsH, hRegsRH, hMemRH⟩ :=
        hB.after_stub (fun rg hrg => hFrH rg fun h => hrg (by simp_all)) hmemH
      obtain ⟨c_cd, hExCD, hpcCD, hqCD, htCD, htcCD, hRelCD, hBSaveCD, _, _, hFrCD⟩ :=
        segHPre1_exec (W := primSpec) (maxTime := E.T_H) E.hL hLoadR0 c_h hpcH
          hZH hOH hBH hBSzH hCapsH hRegsRH hMemRH hAPtrLt hDecH (by have := hI.time_L; omega)
      rw [hExH]; dsimp only [Link2Env.exec, Link2Env.stage1Rhs]; rw [hExCD, hPureB]
      have hCapCD : c_cd.data.regs regCap0 = c_L.data.regs regCap0 :=
        (hFrCD _ (by tl2a_nmem)).trans (hFrH _ (by tl2a_nmem))
      refine relocPhase_coup_step (I := { x : Bytes × Bytes // E.FitsIO x })
        ⟨([], []), E.hW.dIn₂_len⟩ (K := fun x₂ p => E.eval2 (.done b p.2) x₂.1)
        E.hL (by rw [E.hL.hMode1] at hProgCD; exact hProgCD) hB.fits_R hLoadR0 hcR0_t hcR0_q
        hRunCD hRelCD hpcCD (by have := hI.time_L; omega)
        (fun x₂ => by
          have hCx := hI.cap_all x₂; dsimp only [Link2Env.stage1Rhs] at hCx
          rw [hPureB] at hCx; change IsQueryBoundP (simP ((evalP _ _ _ _ _ >>= _) >>= _)) _ _ at hCx
          rw [bind_assoc] at hCx; simp only [pure_bind] at hCx; rwa [hCapCD])
        (fun out_R snap_R' _ _ c_exit hpcEx _ _ hPostCD _ hFitsEnd
          hRegsEnd hMemEnd _ _ _ _ _ _ hOutUnp hOutRange hTEx _ hQCapEx hTcEx hMemOutEx _ hCapEx => ?_)
      obtain ⟨c_end, hExEnd, hqEnd, htEnd, htcEnd, hPaused0, hmemEnd, hFrEnd⟩ :=
        chDoneExit1_exec (W := primSpec) (maxTime := E.T_H) E.hL c_exit hpcEx hOutUnp hOutRange (by have := hI.time_L; omega)
      dsimp only [simP]; rw [hExEnd, simulateQ_pure, simulateQ_pure]; refine CoupPure.pure ?_
      obtain ⟨_, ⟨ch, tail, hDecCh, _⟩, hDone2⟩ := hPostCD
      have hCapEnd : c_end.data.regs regCap0 = c_exit.data.regs regCap0 := hFrEnd _ (sysReg_ne (by decide))
      have hQSumEnd : c_end.queries + c_end.data.regs regCap0 = min (E.P.caps₁ 0) (2 ^ E.P.w - 1) := by
        rw [hqEnd, hCapEnd, hQCapEx, hqCD, hqH, hCapCD]; exact hI.qcap_sum
      have hTcAll := tc_sub_step htcEnd (tc_sub_step hTcEx (tc_sub_step htcCD (htcH ▸ hB.tc_sub)))
      exact ⟨out_R, c_end, rfl, by have := hI.time_L; omega,
        by have := Nat.min_le_left (E.P.caps₁ 0) (2 ^ E.P.w - 1); omega,
        hTcAll, ⟨ch, tail, hDecCh, by change ch = decodeOrDefault ([] : Bytes) out_R; simp only [decodeOrDefault]; rw [show BitCodec.decode out_R = some (ch, tail) from hDecCh]⟩,
        ⟨hTcAll, hPaused0, by dsimp only; omega,
          by rw [hmemEnd]; exact (unpackWords_congr E.P.w _ _ fun q _ =>
               hMemOutEx (E.P.bSaveBase + q) (Or.inr (by have := (params_geom E.P).2.2.2.2.2.2.1; omega))).trans hBSaveCD,
          hFitsEnd, fun i => (hFrEnd _ (sysReg_ne_fR 21 (by decide) i).symm).trans (hRegsEnd i),
          fun a ha => by rw [hmemEnd]; exact hMemEnd a ha, hDone2, fun x₂ hx₂ => by rw [hCapEnd]; exact hCapEx ⟨x₂, hx₂⟩⟩⟩)
    fuel_A c_A c_L snap_R rem tUsed qUsed hInv.base hInv

private theorem stage1_exec_coup_at (E : Link2Env G) {x₁ : Bytes × Bytes} (hx₁ : E.FitsIO x₁)
    (hQCapAll : ∀ x₂ : Bytes × Bytes, E.FitsIO x₂ → IsQueryBoundP (simP do let (_, mid) ← E.eval1C x₁; E.eval2 mid x₂) isR (E.P.caps₁ 0)) :
    ∃ c₀ : E.Cfg,
      ramLoad E.P.w (RAMSnapshot.empty E.Regs) (BitCodec.encode x₁) = some c₀ ∧
      CoupPure (Stage1ExitRelAt E) (simP (E.exec (linkProg1 E.P E.R E.p_A) c₀)) (simP (E.eval1C x₁)) := by
  obtain ⟨hnIO_num, hSaveLe, hw192, hnIO_ge⟩ := nIO_pos_large E.hL
  obtain ⟨c₀, hLoadL, _, _, _⟩ := ramLoad_some_of_le_nIO E.hL (RAMSnapshot.empty E.Regs) hx₁ (by simp [RAMSnapshot.empty])
  refine ⟨c₀, hLoadL, ?_⟩
  obtain ⟨c_A₀, hLoadA₀, hRunA₀⟩ := E.hHaltsA
  have hCanonA₀ : E.advCanon E.T_A c_A₀ := E.hCanonA c_A₀ hLoadA₀
  obtain ⟨hcA₀_pc, hcA₀_t, hcA₀_q, hcA₀_regs, hcA₀_mem⟩ : c_A₀.pc = 0 ∧ c_A₀.time = 0 ∧ c_A₀.queries = 0 ∧
      (∀ j : Fin E.r_A, c_A₀.data.regs j = 0) ∧ (∀ a < E.P.bankBase, c_A₀.data.mem a = 0) := by
    unfold ramLoad at hLoadA₀; dsimp only at hLoadA₀; split_ifs at hLoadA₀; cases hLoadA₀
    refine ⟨rfl, rfl, rfl, fun _ => rfl, fun a _ => ?_⟩
    change writeWords (fun _ => 0) 0 ((BitCodec.encode ()).length :: packBits E.P.w (BitCodec.encode ())) a = 0
    rw [show BitCodec.encode () = [] from rfl, List.length_nil, packBits_nil]
    cases a with | zero => exact writeWords_in _ 0 [0] 0 (by simp) | succ _ => exact writeWords_out _ 0 [0] _ (Or.inr (by simp))
  have hOAEq := evalOracleRAM_eq_advCompOfCfg (G := G) E.P.w E.p_A E.P.dAOut E.T_A hLoadA₀
  obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunInit⟩ := E.phaseToRun (E.hChain x₁ hx₁)
  have hInitBudget := E.time_bound_apply (tUsed := E.R.tInit) (qUsed := E.qInit) (nw_pause := 0)
    (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _)
  have hInitOv : 12 * E.P.nIO ≤ 120 * ((E.P.qFuel₁ + 1) * (E.P.nIO + 1)) := by nlinarith
  have hwChLe : E.P.wCh ≤ 1 := E.hL.hwChLe
  obtain ⟨c_boot, hExBoot, hpcBoot, hqBoot, htBoot, htcBoot, hRelBoot, hWBoot, _, _, _,
      hCapBoot, hRegsABoot, hMemABoot, _⟩ :=
    bootAndPreInit1_exec (W := primSpec) (maxTime := E.T_H) E.hL hx₁ hLoadL hLoadR0 (by omega)
  dsimp only [Link2Env.exec]; rw [hExBoot]
  obtain ⟨_, _, hProgInit, _⟩ := linkProg1_segments E.P E.R E.p_A
  have hEval1Unf : E.eval1C x₁ =
      (evalP E.P.w E.R.tInit E.R.initP (RAMSnapshot.empty E.R.r) (BitCodec.encode x₁) >>= fun p₀ => E.stage1Rhs c_A₀ E.P.qFuel₁ p₀.2) := by
    unfold Link2Env.eval1C TwoStageRAMTransducer.eval1Kernel; rw [hOAEq]; rfl
  rw [hEval1Unf]
  refine relocPhase_coup_step (I := { x : Bytes × Bytes // E.FitsIO x })
    ⟨([], []), E.hW.dIn₂_len⟩ (K := fun x₂ p₀ => E.stage1Rhs c_A₀ E.P.qFuel₁ p₀.2 >>= fun cm => E.eval2 cm.2 x₂.1)
    E.hL (by rw [E.hL.hMode1] at hProgInit; exact hProgInit) (ramDataFits_empty E.P.w E.R.r)
    hLoadR0 hcR0_t hcR0_q hRunInit hRelBoot hpcBoot (by omega)
    (fun x₂ => by
      rw [← bind_assoc, hCapBoot, ← hEval1Unf]; dsimp only [Link2Env.eval1C, Link2Env.eval2]; rw [E.hL.hQFuelEq]
      exact eval12_isQueryBoundP_min E.hwPos E.hSB E.hW.encQ_eq E.hW.kind_lt E.cAOut_len_le_n
        (by have h := stage1ChainHaltsAt_toPlain E.hChain; rwa [E.hL.hQFuelEq] at h) E.hB_oaC hx₁ x₂.2
        (by have h := hQCapAll x₂.1 x₂.2; dsimp only [Link2Env.eval1C, Link2Env.eval2] at h; rwa [E.hL.hQFuelEq] at h))
    (fun _ snap_R0 t_init q_init c_exit hpcEx htInit_le hqInit_le hPostInit _ hFitsR0
      hRegsR0 hMemR0 hZeroEx hOneEx hBankEx hBankSzEx hCapsEx _ _ _ hTEx _ hQCapEx hTcEx
      hMemOutEx hPrEx hCapEx => ?_)
  obtain ⟨c_loop, hExPostInit, hpcLoop, hmemLoop, hqLoop, htcLoop, htLoop, hStgLoop, hFrLoop⟩ :=
    segPostInit1_exec (W := primSpec) (maxTime := E.T_H) E.hL c_exit hpcEx (by omega)
  rw [hExPostInit, ← hStgLoop]
  have hCapLoop : c_loop.data.regs regCap0 = c_exit.data.regs regCap0 := hFrLoop regCap0 (sysReg_ne (by decide))
  exact stage1_loop_coup_at E E.T_A c_A₀ c_loop snap_R0 E.counts t_init q_init
    ⟨⟨by rw [hpcLoop, hcA₀_pc, Nat.add_zero],
      fun j => by rw [hFrLoop (embA2 j) (sysReg_ne_fA 5 (by decide) (Fin.castAdd 2 j)).symm,
        hPrEx (embA2 j) (isRelocPreservedReg_fA .one (Fin.castAdd 2 j)), hRegsABoot j, hcA₀_regs j],
      fun a ha => by rw [hmemLoop, hMemOutEx a (Or.inl ha), hMemABoot a ha, hcA₀_mem a ha],
      hRunA₀, hCanonA₀, fun _ => le_rfl,
      fun k => by dsimp only [Link2Env.oaCfg]; rw [← hOAEq]; exact E.hB_oaC.2.1 k,
      by dsimp only [Link2Env.oaCfg]; rw [← hOAEq]; exact E.hB_oaC.2.2,
      hFitsR0, fun u => (hFrLoop (fR u) (sysReg_ne_fR 5 (by decide) u).symm).trans (hRegsR0 u),
      fun a ha => by rw [hmemLoop]; exact hMemR0 a ha,
      (hFrLoop regZero (sysReg_ne (by decide))).trans hZeroEx,
      (hFrLoop regOne (sysReg_ne (by decide))).trans hOneEx,
      (hFrLoop regW (sysReg_ne (by decide))).trans
        ((hPrEx regW (isRelocPreservedReg_sys .one 2 (by decide) (by decide))).trans hWBoot),
      (hFrLoop regBank (sysReg_ne (by decide))).trans hBankEx,
      (hFrLoop regBankSz (sysReg_ne (by decide))).trans hBankSzEx,
      fun j => by rw [hFrLoop (capReg j) (capReg_ne_other_sys j 5 (by decide) (by decide))]; exact hCapsEx j,
      tc_sub_step (htcLoop ▸ hTcEx) htcBoot, by omega, by omega⟩,
     hStgLoop.symm ▸ hPostInit.2.2, by rw [hcA₀_q, hStgLoop, Nat.zero_add],
     by rw [hqLoop, hCapLoop, hQCapEx, hqBoot, hCapBoot, Nat.zero_add],
     by rw [hStgLoop]; omega, by rw [hStgLoop]; omega,
     by rw [hStgLoop, Nat.sub_self, Nat.zero_mul, hcA₀_t]; omega,
     fun x₂ => by rw [hStgLoop, hCapLoop]; exact hCapEx x₂⟩

private theorem stage2_loop_coup_at (E : Link2Env G) {x₂ : Bytes × Bytes} (hx₂ : E.FitsIO x₂) :
    ∀ fuel_A c_A c_L snap_R rem tUsed qUsed,
      Stage2LoopInvAt E x₂ fuel_A c_A c_L snap_R rem tUsed qUsed →
      CoupPure (Stage2ExitRel E.P E.R E.r_A E.T_H) (simP (E.exec (linkProg2 E.P E.R E.p_A) c_L))
        (simP (E.stage2Rhs x₂ c_A (c_L.data.regs regStage) snap_R)) := by
  obtain ⟨hnIO_num, _, hw192, hnIO_ge⟩ := nIO_pos_large E.hL
  obtain ⟨_, _, _, _, _, hProgPost, _, _, _, _, _, hAdvUnit, _⟩ := linkProg2_segments E.P E.R E.p_A
  have hX2Ge := (params_geom E.P).2.2.2.1
  intro fuel_A c_A c_L snap_R rem tUsed qUsed hInv
  refine link2_adv_loop E hAdvUnit (Stage2ExitRel E.P E.R E.r_A E.T_H) (E.stage2Rhs x₂) (Stage2LoopInvAt E x₂)
    (fun {fuel_A c_A c_L snap_R rem tUsed qUsed} hB hI => by
      have hcAT : c_A.time ≤ E.T_A := hB.halts_A.1
      have hmLe : E.P.qFuel₂ - c_L.data.regs regStage ≤ E.P.qFuel₁ := by rw [← E.hL.hQFuelEq]; exact Nat.sub_le _ _
      have := E.loopBudget0 hI.t_unif hI.q_unif hB.t_split hB.q_split
        hmLe (Nat.le_max_right _ _) (Nat.le_add_left _ _) (by omega) (by omega) (dt := 0) (dq := 0)
      have := linkOv_bound hmLe (nIO := E.P.nIO) (a := 78) (by decide)
      have := hI.time_L; omega)
    (fun hEq => by dsimp only [Link2Env.stage2Rhs]; rw [hEq])
    (fun hB hI hEq hStg hCap htA hqA htL hqL hMemHi =>
      hI.advStep hB hStg hCap htA hqA htL hqL hMemHi (by
        dsimp only [Link2Env.stage2Rhs]; rw [hStg, hCap, ← hEq]; exact hI.cap_rem))
    (fun hEq => by
      dsimp only [simP, Link2Env.stage2Rhs, Link2Env.s2Loop]; rw [hEq]
      change simP ((query (spec := unifSpec + primSpec) (.inl _) >>= fun v => E.s2Loop (E.oaCfg _) _ _) >>= _) = _
      dsimp only [simP]; rw [bind_assoc, simulateQ_bind, simulateQ_HasQuery_query]; rfl)
    (fun hI hEq v hB hStg hCap htA hqA htL hqL hMemEq =>
      hI.advStep hB hStg hCap htA hqA htL hqL (fun a _ => congrFun hMemEq a) (by
        rw [hStg, hCap]; have hCx := hI.cap_rem; dsimp only [Link2Env.stage2Rhs, Link2Env.s2Loop] at hCx; rw [hEq] at hCx
        change IsQueryBoundP (simP ((query (spec := unifSpec + primSpec) (.inl _) >>= _) >>= _)) _ _ at hCx
        rw [bind_assoc] at hCx; exact cap_inl_query_unwrap hCx v))
    (fun {fuel_A c_A c_L snap_R rem tUsed qUsed ptr len outR outLen siteIdx gq c_q}
        hB hI hkLt hSiteOpt _ hCAT hEqOA hQLenEnc hkRemPos hRemUpd hFitUpd hShortStep hCanonNext
        hExQ hpcQ hmemQ hqQ htcQ htQ hRangeQ hUnpQ hALenQ hAOutQ hRetQ hFrQ ih => by
      have hStgPos : 0 < c_L.data.regs regStage := by
        have := hI.stg_le; have := hI.stg_qA; have := E.hL.hQFuelEq; omega
      obtain ⟨stg', hStgSucc⟩ : ∃ stg', c_L.data.regs regStage = stg' + 1 := ⟨c_L.data.regs regStage - 1, by omega⟩
      let k_kind : Fin 2 := ⟨E.g.kind gq, E.hW.kind_lt gq⟩
      let k_cont := E.kCont c_A ptr len outR outLen gq
      have hStepFuelU := stepFuel_le_unif E.P.w E.R.tPost E.R.tPostK E.g gq
      have hm1Le : E.P.qFuel₂ - c_L.data.regs regStage + 1 ≤ E.P.qFuel₁ := by
        have := hI.stg_le; have := hI.stg_qA; have := E.hL.hQFuelEq; omega
      have hkMax := fin2_le_max E.qPostK k_kind
      obtain ⟨htPotStep, hqPotStep⟩ := pot_step (R := E.R) (g := E.g) (w := E.P.w) (n := E.P.n)
        (tStep := E.R.tPost) (tStepK := E.R.tPostK) (qK := E.qPostK) (qPreK := E.qPreK) (qPostK := E.qPostK)
        (k := k_kind) E.Rk2.2 rfl (by rw [E.encQ]; exact hQLenEnc) hkRemPos (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hPostBudget := E.loopBudgetStep hI.t_unif hI.q_unif hB.t_split hB.q_split
        hm1Le (Nat.le_max_right _ _) (Nat.le_add_left _ _) (by omega) (by omega) hStepFuelU
        hkMax htPotStep hqPotStep le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _)
      have hPostOv := linkOv_bound hm1Le (nIO := E.P.nIO) (a := 78) (by decide)
      have hPostExpand : (E.P.qFuel₂ - c_L.data.regs regStage + 1) * (85 * E.P.nIO) =
          (E.P.qFuel₂ - c_L.data.regs regStage) * (85 * E.P.nIO) + 85 * E.P.nIO := by ring
      have hLoopSucc := hI.loop_R; rw [hStgSucc] at hLoopSucc
      obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunPost⟩ :=
        E.phaseToRun (hLoopSucc.2 gq k_kind rfl hkRemPos (by rw [E.hW.encQ_eq]; exact hQLenEnc))
      have hLoadR0' : ramLoad E.P.w snap_R (BitCodec.encode gq) = some c_R0 := by rwa [← E.hW.encQ_eq]
      have hStgQ : c_q.data.regs regStage = stg' + 1 := (hFrQ regStage (by tl2a_nmem)).trans hStgSucc
      obtain ⟨hZQ, hOQ, hWQ, hBQ, hBSzQ, hCapsQ, hRegsRQ, hMemRQ⟩ := hB.after_stub hFrQ hmemQ
      obtain ⟨c_post, hExPost, hpcPost, hqPost, htPost, htcPost, hRelPost, hStgPost,
          hQSavePost, hMemPostLo, hMemPostHi, hFrPost⟩ :=
        segQPre2_pos_exec (W := primSpec) (maxTime := E.T_H) E.hL hQLenEnc hLoadR0' c_q hpcQ
          hZQ hOQ hWQ hBQ hBSzQ hCapsQ hRegsRQ hMemRQ (by rw [hStgQ]; omega)
          (by rw [hStgQ]; have hQF := E.hL.hQFuelFits; have := hI.stg_le; have := E.hL.hQFuelEq; unfold Fits at hQF ⊢; omega)
          hUnpQ hRangeQ (by have := hI.time_L; omega)
      rw [hExQ]; dsimp only [Link2Env.exec, Link2Env.stage2Rhs]; rw [hExPost, hEqOA, hStgSucc]
      let contPost : List Bool × RAMSnapshot E.R.r → OracleComp (unifSpec + primSpec) Bytes := fun p =>
        E.s2Loop (k_cont (E.g.decR gq p.1)) stg' p.2 >>= E.finPost x₂
      have hLoopInr : (E.s2Loop (OracleComp.queryBind (.inr gq : (unifSpec + G).Domain) k_cont) (stg' + 1) snap_R >>= E.finPost x₂) =
          (evalP E.P.w (stepFuel E.P.w E.R.tPost E.R.tPostK E.g gq) E.R.handlePostP snap_R (BitCodec.encode gq) >>= contPost) := by
        change (evalP E.P.w _ E.R.handlePostP snap_R (E.g.encQ gq) >>= _) >>= _ = _
        rw [bind_assoc]; congr 1; rw [E.encQ]
      rw [hLoopInr]
      have hCapPost : c_post.data.regs regCap0 = c_L.data.regs regCap0 :=
        (hFrPost _ (by tl2a_nmem)).trans (hFrQ _ (by tl2a_nmem))
      refine relocPhase_coup_step (I := Unit) () (K := fun _ => contPost)
        E.hL (by rw [E.hL.hMode2] at hProgPost; exact hProgPost) hB.fits_R hLoadR0' hcR0_t hcR0_q
        hRunPost hRelPost hpcPost (by have := hI.time_L; omega)
        (fun _ => by have hCx := hI.cap_rem; dsimp only [Link2Env.stage2Rhs] at hCx; rw [hEqOA, hStgSucc, hLoopInr] at hCx; rwa [hCapPost])
        (fun respBits snap_R' t_post q_post c_exit hpcEx htPost_le hqPost_le hPostResp _
          hFitsEnd hRegsEnd hMemEnd hZeroEx hOneEx hBankEx hBankSzEx hCapsEx _
          hOutUnp hOutRange hTEx _ hQCapEx hTcEx hMemOutEx hPrEx hCapEx => ?_)
      obtain ⟨_, hRespEnc, hRespLenAt, hLoopNext⟩ := hPostResp
      obtain ⟨hShortEff, hBitsEffEq, hAOutBank0', hFitBits, hFitOutR, htA_next, hHaltsA_next⟩ :=
        E.effResp_step_at hRespEnc hRespLenAt hShortStep
      let a_dec := E.g.decR gq respBits
      let a_eff := if (BitCodec.encode a_dec).length ≤ E.ansA gq then a_dec else E.ans₀ gq
      obtain ⟨hWEx, hStgEx, hALenEx, hAOutEx, hRetEx, hQSaveEx, hExBank0, hExRegsA⟩ :=
        E.relocExitRegs hPrEx hMemOutEx ((hFrPost _ (by tl2a_nmem)).trans hWQ) (by rw [hStgPost, hStgQ])
          (by rw [hFrPost _ (by tl2a_nmem), hALenQ]) (by rw [hFrPost _ (by tl2a_nmem), hAOutQ])
          (by rw [hFrPost _ (by tl2a_nmem), hRetQ]) hQSavePost
          (fun a ha => (hMemPostLo a ha).trans (by rw [hmemQ]; exact hB.mem_A a ha))
          (fun j => (hFrPost (embA2 j) (by tl2a_nmem)).trans ((hFrQ (embA2 j) (embA2_disj_stubRegs j)).trans (hB.regs_A j)))
      obtain ⟨c_cont, hExCont, hpcCont, hqCont, htCont, htcCont, hStgCont, hOutLenCont,
          hMemContLo, hMemContBank, hMemContHi, hFrCont⟩ :=
        segPostPost2_exec (W := primSpec) (maxTime := E.T_H) E.hL hQLenEnc hkLt hSiteOpt
          c_exit hpcEx hZeroEx hOneEx hWEx hALenEx hRetEx hQSaveEx hOutUnp hOutRange
          (by rw [hAOutEx]; exact hAOutBank0') (by have := hI.time_L; omega)
      rw [hExCont]; dsimp only [contPost]
      have hStgCont' : c_cont.data.regs regStage = stg' := hStgCont.trans hStgEx
      have hCapCont : c_cont.data.regs regCap0 = c_exit.data.regs regCap0 := hFrCont regCap0 (by tl2a_nmem)
      let c_A_cont := nextAdvCfg E.P.w c_A ptr len outR outLen gq a_eff
      change CoupPure _ _ (simP (E.stage2Rhs x₂ c_A_cont stg' snap_R')); rw [← hStgCont']
      have ⟨_, _, _, _, hX2Io, hX2QSave, _, _⟩ := params_geom E.P
      have hSubEq : E.P.qFuel₂ - stg' = E.P.qFuel₂ - c_L.data.regs regStage + 1 := by have := hI.stg_le; omega
      have hBase' := LoopBaseInvAt.after_cont (tBase := E.R.tRes) (qBase := E.qRes)
        (tUsed' := tUsed + t_post) (qUsed' := qUsed + q_post)
        hpcCont hBitsEffEq hOutLenCont hFrCont (by tl2a_sub_cont)
        hExRegsA hMemContLo hAOutEx hExBank0 hHaltsA_next (hCanonNext a_eff hShortEff hFitBits hFitOutR htA_next)
        (rem_update_le hB.rem_le k_kind) (hRemUpd a_dec) (hFitUpd a_dec) hFitsEnd hRegsEnd hMemContBank hMemEnd
        hZeroEx hOneEx hWEx hBankEx hBankSzEx hCapsEx
        (tc_sub_step htcCont (tc_sub_step hTcEx (tc_sub_step htcPost (htcQ ▸ hB.tc_sub))))
        (by have := hB.t_split; dsimp only [Link2Env.tP] at this ⊢; omega)
        (by have := hB.q_split; dsimp only [Link2Env.qP] at this ⊢; omega)
      have hX2 := E.x2Pres (m₂ := c_cont.data.mem) (fun a ha => by
        rw [hMemContHi a (by omega), hMemOutEx a (Or.inr (by omega)), hMemPostHi a (by omega), hmemQ]) hI.x2Len_ok hI.x2Unp_ok
      exact ih c_A_cont c_cont snap_R' (Function.update rem k_kind (rem k_kind - 1)) (tUsed + t_post) (qUsed + q_post) hBase'
        ⟨hBase', hStgCont'.symm ▸ hLoopNext, hX2.1, hX2.2,
          by rw [hStgCont']; have := hI.stg_le; omega,
          by dsimp [c_A_cont, nextAdvCfg]; rw [hStgCont']; have := hI.stg_le; have := hI.stg_qA; omega,
          by rw [hqCont, hCapCont, hQCapEx, hqPost, hqQ, hCapPost]; exact hI.qcap_le,
          by rw [hStgCont', hSubEq, Nat.add_mul, Nat.one_mul]; have := hI.t_unif; omega,
          by rw [hStgCont', hSubEq, Nat.add_mul, Nat.one_mul]; have := hI.q_unif; omega,
          by rw [hStgCont', hSubEq, Nat.add_mul, Nat.one_mul]; dsimp [c_A_cont, nextAdvCfg]; have := hI.time_L; omega,
          by have hExX := hCapEx (); dsimp only [contPost] at hExX
             dsimp only [Link2Env.stage2Rhs]; rwa [← hStgCont', ← hCapCont] at hExX⟩)
    (fun {fuel_A c_A c_L snap_R rem tUsed qUsed b rem_b c_h} hB hI hCAT hPureB hExH hpcH hmemH hqH htcH htH hAPtrLt hDecH hFrH => by
      have hmLe : E.P.qFuel₂ - c_L.data.regs regStage ≤ E.P.qFuel₁ := by rw [← E.hL.hQFuelEq]; exact Nat.sub_le _ _
      have hBudgetFin := E.loopBudget0 hI.t_unif hI.q_unif hB.t_split hB.q_split
        hmLe (Nat.le_max_right _ _) (Nat.le_add_left _ _) (by omega) (by omega) (dt := E.R.tFin) (dq := E.qFin)
      have hOvLe := linkOv_bound hmLe (nIO := E.P.nIO) (a := 100) (by decide)
      have hFinHalts := match c_L.data.regs regStage, hI.loop_R with
        | 0, hL0 => hL0 b (E.cAOut_len_le_n b) | _ + 1, hLS => hLS.1 b (E.cAOut_len_le_n b)
      obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunFin⟩ := E.phaseToRun hFinHalts
      obtain ⟨hZH, hOH, hWH, hBH, hBSzH, hCapsH, hRegsRH, hMemRH⟩ :=
        hB.after_stub (fun rg hrg => hFrH rg fun h => hrg (by simp_all)) hmemH
      obtain ⟨c_fin, hExFin, hpcFin, hqFin, htFin, htcFin, hRelFin, hFrFin⟩ :=
        segHAndFinPrep2_from_h_exec (W := primSpec) (maxTime := E.T_H) E.hL hx₂ hLoadR0 c_h hpcH
          hZH hOH hWH hBH hBSzH hCapsH hRegsRH hMemRH hAPtrLt hDecH
          (hmemH.symm ▸ hI.x2Len_ok) (hmemH.symm ▸ hI.x2Unp_ok) (by have := hI.time_L; omega)
      rw [hExH]; dsimp only [Link2Env.exec, Link2Env.stage2Rhs]; rw [hExFin, hPureB]
      have hCapFin : c_fin.data.regs regCap0 = c_L.data.regs regCap0 :=
        (hFrFin _ (by tl2a_nmem)).trans (hFrH _ (by tl2a_nmem))
      exact E.finishStage2Done hB.fits_R hLoadR0 hcR0_t hcR0_q hRunFin hRelFin hpcFin
        (by have := hI.time_L; omega) (by rw [hqFin, hqH, hCapFin]; exact hI.qcap_le)
        (tc_sub_step htcFin (htcH ▸ hB.tc_sub))
        (by have hCx := hI.cap_rem; dsimp only [Link2Env.stage2Rhs] at hCx; rw [hPureB] at hCx; rwa [hCapFin]))
    fuel_A c_A c_L snap_R rem tUsed qUsed hInv.base hInv

private theorem stage2_exec_coup_at (E : Link2Env G) {snap₁ : E.Snap} {mid : RAMTransducerMid G Bool E.R.r}
    (hMid : MidRelAt E snap₁ mid) {x₂ : Bytes × Bytes} (hx₂ : E.FitsIO x₂) :
    ∃ c₀ : E.Cfg,
      ramLoad E.P.w snap₁ (BitCodec.encode x₂) = some c₀ ∧
      CoupPure (Stage2ExitRel E.P E.R E.r_A E.T_H) (simP (E.exec (linkProg2 E.P E.R E.p_A) c₀)) (simP (E.eval2 mid x₂)) := by
  obtain ⟨hnIO_num, hSaveLe, hw192, hnIO_ge⟩ := nIO_pos_large E.hL
  have hwOutLe : E.P.wOut ≤ 1 := E.hL.hwOutLe
  cases mid with
  | done b snap_R =>
      obtain ⟨c₀, hLoadL, _, _, _⟩ := ramLoad_some_of_le_nIO E.hL snap₁ hx₂ hMid.tc_sub
      refine ⟨c₀, hLoadL, ?_⟩
      have hDoneBudget := E.time_bound_apply (tUsed := E.R.tFin) (qUsed := E.qFin) (nw_pause := 0)
        (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _)
      have hDoneOv : 30 * E.P.nIO ≤ 120 * ((E.P.qFuel₁ + 1) * (E.P.nIO + 1)) := by nlinarith
      obtain ⟨c_bp, hExBP, hpcBP, hqBP, htBP, htcBP, hZBP, hOBP, hWBP, hBankBP, hBSzBP,
          hCapBP, hCapsBP, hRegsRBP, hMemRBP, hBSaveBP, hX2LenBP, hX2UnpBP⟩ :=
        bootAndPre2_done_exec (W := primSpec) (maxTime := E.T_H) E.hL hx₂ hLoadL hMid.paused_zero
          hMid.bSave_ok hMid.regs_R hMid.mem_R hMid.tc_sub (by omega)
      obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunFin⟩ := E.phaseToRun (hMid.done_halts x₂ hx₂)
      obtain ⟨c_fin, hExFin, hpcFin, hqFin, htFin, htcFin, hRelFin, hFrFin⟩ :=
        segFinPrep2_exec (W := primSpec) (maxTime := E.T_H) E.hL hx₂ hLoadR0 c_bp hpcBP
          hZBP hOBP hWBP hBankBP hBSzBP hCapsBP hRegsRBP hMemRBP hBSaveBP hX2LenBP hX2UnpBP (by omega)
      dsimp only [Link2Env.exec]; rw [hExBP, hExFin]
      have hCapFin : c_fin.data.regs regCap0 = snap₁.data.regs regCap0 := by
        rw [hFrFin regCap0 (by tl2a_nmem), hCapBP, show E.P.caps₂ 0 = E.P.caps₁ 0 by rw [E.hL.hCapsEq]]
        exact Nat.min_eq_left hMid.cap0_le
      exact E.finishStage2Done hMid.fits_R hLoadR0 hcR0_t hcR0_q hRunFin hRelFin hpcFin (by omega)
        (by rw [hqFin, hqBP, hCapFin, Nat.zero_add]; exact hMid.cap0_le)
        (tc_sub_step htcFin htcBP) (by have hCx := hMid.eval2_cap x₂ hx₂; rwa [hCapFin])
  | paused gq snap_R k_oa =>
      obtain ⟨c₀, hLoadL, _, _, _⟩ := ramLoad_some_of_le_nIO E.hL snap₁ hx₂ hMid.tc_sub
      refine ⟨c₀, hLoadL, ?_⟩
      obtain ⟨m_mid, fuel_A, siteIdx, c_A, ptr, len, outR, outLen, rem_k,
        hMemSnap1, hMemMidR, hRegsSnapA, hMemMidA, hALenSnap, hAOutSnap, hRetSnap,
        hQSaveMid, hQLenEnc, hkLt, hSiteOpt, hqALt, hShortStep, hCanonStep, hk_oaEq, hRemLeCounts,
        hk_oaBounds, hPausedHalts⟩ := hMid.witness
      obtain ⟨c_R0, hLoadR0, hcR0_t, hcR0_q, hRunRes⟩ := E.phaseToRun (hPausedHalts x₂ hx₂)
      have hResBudget := E.time_bound_apply (tUsed := E.R.tRes) (qUsed := E.qRes) (nw_pause := 0)
        (by omega) (by omega) (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _)
      have hResOv : 80 * E.P.nIO ≤ 120 * ((E.P.qFuel₁ + 1) * (E.P.nIO + 1)) := by nlinarith
      obtain ⟨c_bp, hExBP, hpcBP, hqBP, htBP, htcBP, hRelBP, hWBP, hCapBP,
          hX2LenBP, hX2UnpBP, hMemBPLo, hMemBPQS, hFrBP⟩ :=
        bootAndPre2_paused_exec (W := primSpec) (maxTime := E.T_H) E.hL hx₂ hLoadL hLoadR0
          hMid.paused_one hMemSnap1 hMid.regs_R hMemMidR hMid.tc_sub (by omega)
      dsimp only [Link2Env.exec]; rw [hExBP]
      have hCapBP' : c_bp.data.regs regCap0 = snap₁.data.regs regCap0 := by
        rw [hCapBP, show E.P.caps₂ 0 = E.P.caps₁ 0 by rw [E.hL.hCapsEq]]; exact Nat.min_eq_left hMid.cap0_le
      let contRes : List Bool × RAMSnapshot E.R.r → OracleComp (unifSpec + primSpec) Bytes := fun p =>
        E.s2Loop (k_oa (E.g.decR gq p.1)) E.P.qFuel₂ p.2 >>= E.finPost x₂
      obtain ⟨_, _, hProgRes, _⟩ := linkProg2_segments E.P E.R E.p_A
      refine relocPhase_coup_step (I := Unit) () (K := fun _ => contRes)
        E.hL (by rw [E.hL.hMode2] at hProgRes; exact hProgRes) hMid.fits_R hLoadR0 hcR0_t hcR0_q
        hRunRes hRelBP hpcBP (by omega) (fun _ => by have hCx := hMid.eval2_cap x₂ hx₂; rwa [hCapBP'])
        (fun respBits snap_R1 t_res q_res c_exit hpcEx htRes_le hqRes_le hPostRes _
          hFitsR1 hRegsR1 hMemR1 hZeroEx hOneEx hBankEx hBankSzEx hCapsEx _
          hOutUnp hOutRange hTEx _ hQCapEx hTcEx hMemOutEx hPrEx hCapEx => ?_)
      obtain ⟨_, hRespEnc, hRespLenAt, hLoopPost⟩ := hPostRes
      obtain ⟨hShortEff, hBitsEffEq, hAOutBank0', _, _, htA_next, hHaltsA_next⟩ :=
        E.effResp_step_at hRespEnc hRespLenAt hShortStep
      let a_dec := E.g.decR gq respBits
      let a_eff := if (BitCodec.encode a_dec).length ≤ E.ansA gq then a_dec else E.ans₀ gq
      have ⟨_, _, _, _, hX2Io, hX2QSave, _, _⟩ := params_geom E.P
      have hQSaveBP : unpackWords E.P.w c_bp.data.mem E.P.qSaveBase (BitCodec.encode gq).length = BitCodec.encode gq := by
        have hWordsQ : wordsFor E.P.w (BitCodec.encode gq).length ≤ E.P.saveWords := by
          have := wordsFor_mono E.P.w (show (BitCodec.encode gq).length ≤ E.P.nIO by omega)
          dsimp [Link2Params.saveWords]; omega
        exact (unpackWords_congr E.P.w _ _ fun q hq => hMemBPQS (E.P.qSaveBase + q) (by omega) (by omega)).trans hQSaveMid
      obtain ⟨hWEx, _, hALenEx, hAOutEx, hRetEx, hQSaveEx, hExBank0, hExRegsA⟩ :=
        E.relocExitRegs (stg' := c_bp.data.regs regStage) hPrEx hMemOutEx hWBP rfl
          ((hFrBP regALen (by tl2a_nmem)).trans hALenSnap)
          ((hFrBP regAOut (by tl2a_nmem)).trans hAOutSnap)
          ((hFrBP regRetIdx (by tl2a_nmem)).trans hRetSnap) hQSaveBP
          (fun a ha => (hMemBPLo a ha).trans (hMemMidA a ha))
          (fun j => (hFrBP (embA2 j) (by tl2a_nmem)).trans (hRegsSnapA j))
      obtain ⟨c_loop, hExPostRes, hpcLoop, hqLoop, htLoop, htcLoop, hStgLoop, hOutLenLoop,
          hMemLoopLo, hMemLoopBank, hMemLoopHi, hFrLoop⟩ :=
        segPostRes2_exec (W := primSpec) (maxTime := E.T_H) E.hL hQLenEnc hkLt hSiteOpt
          c_exit hpcEx hZeroEx hOneEx hWEx hALenEx hRetEx hQSaveEx hOutUnp hOutRange
          (by rw [hAOutEx]; exact hAOutBank0') (by omega)
      rw [hExPostRes]; dsimp only [contRes]
      let c_A_res := nextAdvCfg E.P.w c_A ptr len outR outLen gq a_eff
      have hKOaEq : k_oa (E.g.decR gq respBits) = E.oaCfg c_A_res := by rw [hk_oaEq]
      dsimp only [Link2Env.wire, shcrWire]; rw [hKOaEq, ← hStgLoop]
      have hCapLoop : c_loop.data.regs regCap0 = c_exit.data.regs regCap0 := hFrLoop regCap0 (by tl2a_nmem)
      have hPotMonoT : tPot E.R E.P.w E.P.n rem_k ≤ tPot E.R E.P.w E.P.n E.counts :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (hRemLeCounts 0)) (Nat.mul_le_mul_right _ (hRemLeCounts 1))
      have hPotMonoQ : qPot E.qPreK E.qPostK rem_k ≤ qPot E.qPreK E.qPostK E.counts :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (hRemLeCounts 0)) (Nat.mul_le_mul_right _ (hRemLeCounts 1))
      have hX2 := E.x2Pres (m₂ := c_loop.data.mem) (fun a ha => by rw [hMemLoopHi a (by omega), hMemOutEx a (Or.inr (by omega))]) hX2LenBP hX2UnpBP
      exact stage2_loop_coup_at E hx₂ fuel_A c_A_res c_loop snap_R1 rem_k t_res q_res
        ⟨LoopBaseInvAt.after_cont hpcLoop hBitsEffEq hOutLenLoop hFrLoop (by tl2a_sub_cont)
            hExRegsA hMemLoopLo hAOutEx hExBank0 hHaltsA_next (hCanonStep a_eff hShortEff)
            hRemLeCounts (fun k => by rw [← hKOaEq]; exact (hk_oaBounds a_dec).1 k)
            (by rw [← hKOaEq]; exact (hk_oaBounds a_dec).2) hFitsR1 hRegsR1 hMemLoopBank hMemR1
            hZeroEx hOneEx hWEx hBankEx hBankSzEx hCapsEx
            (tc_sub_step htcLoop (tc_sub_step hTcEx htcBP))
            (by dsimp only [Link2Env.tP]; omega) (by dsimp only [Link2Env.qP]; omega),
          hStgLoop.symm ▸ hLoopPost, hX2.1, hX2.2,
          hStgLoop.le, by rw [hStgLoop, Nat.sub_self]; exact Nat.zero_le _,
          by rw [hqLoop, hCapLoop, hQCapEx, hqBP, hCapBP', Nat.zero_add]; exact hMid.cap0_le,
          by rw [hStgLoop]; omega, by rw [hStgLoop]; omega,
          by rw [hStgLoop, Nat.sub_self, Nat.zero_mul]; omega,
          by have hExX := hCapEx (); dsimp only [contRes] at hExX
             dsimp only [Link2Env.stage2Rhs]; rwa [hKOaEq, ← hStgLoop, ← hCapLoop] at hExX⟩

private theorem np_restrictAnsAt_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) :
    Computational.Proofs.WordRAM.Link.NativePhaseReloc.restrictAnsAt (spec := spec) ansBudget =
      restrictAnsAt (spec := spec) ansBudget := by
  funext t; cases t <;> rfl

private theorem ramPhaseHaltsStepAt_of_coup {r w T_H' Q Sp : ℕ}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    {post : List Bool → RAMSnapshot r → Prop} {c₀ : RAMCfg r} {β : Type}
    {RHS : OracleComp (unifSpec + specAnsAt primSpec pqPrimAnsBudget) β}
    {Rel : Option (List Bool × RAMCfg r) → β → Prop}
    (hLoad : ramLoad w snap bs = some c₀)
    (hCoup : CoupPure Rel (simP (ramExec (spec := primSpec) w p T_H' c₀)) RHS)
    (hRel : ∀ res y, Rel res y →
      ∃ out_L c_end, res = some (out_L, c_end) ∧ c_end.time ≤ T_H' ∧ c_end.queries ≤ Q ∧
        c_end.touched ⊆ Finset.Ico 0 Sp ∧ post out_L ⟨c_end.data, c_end.touched⟩) :
    RAMPhaseHaltsStepAt primSpec w p T_H' Q Sp primAnsBudget (fun _ => True) post snap bs := by
  rw [← pqPrimAnsBudget_eq_primAnsBudget]
  refine ⟨c₀, hLoad, (np_ramRunHaltsAt_iff _ _ _ _ _ _ _ _ _ _ _).1 ?_⟩
  refine ramRunHaltsAt_of_supportAnsAt primSpec shortAnsNonemptyAt_pqPrim (fun _ _ => trivial) fun res hres => ?_
  have hres' : res ∈ support (simP (ramExec (spec := primSpec) w p T_H' c₀)) := by
    dsimp only [simP]; rw [← ramRunWithin_eq_ramExec w p T_H' T_H' c₀ (by omega), ← np_restrictAnsAt_eq]; exact hres
  obtain ⟨J, hJ1, _, hJR⟩ := hCoup; rw [← hJ1, support_map, Set.mem_image] at hres'
  obtain ⟨⟨res₀, y₀⟩, hpJ, rfl⟩ := hres'
  obtain ⟨out_L, c_end, rfl, ht, hq, htc, hPost⟩ := hRel res₀ y₀ (hJR _ hpJ)
  exact ⟨out_L, c_end, rfl, ht, hq, le_trans (Finset.card_le_card htc) (by simp), hPost, trivial⟩

private theorem link12_haltsStepAt_at (E : Link2Env G) {x₁ : Bytes × Bytes} (hx₁ : E.FitsIO x₁)
    (hQCapAll : ∀ x₂ : Bytes × Bytes, E.FitsIO x₂ → IsQueryBoundP (simP do let (_, mid) ← E.eval1C x₁; E.eval2 mid x₂) isR (E.P.caps₁ 0)) :
    RAMPhaseHaltsStepAt primSpec E.P.w (linkProg1 E.P E.R E.p_A) E.T_H (E.P.caps₁ 0) E.P.memTop
      primAnsBudget (fun _ => True)
      (fun out σ =>
        (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
        ∀ x₂ : Bytes × Bytes, E.FitsIO x₂ →
          RAMPhaseHaltsStepAt primSpec E.P.w (linkProg2 E.P E.R E.p_A) E.T_H (E.P.caps₁ 0) E.P.memTop
            primAnsBudget (fun _ => True)
            (fun out' _ => ∃ y rem, BitCodec.decode (α := Bytes) out' = some (y, rem))
            σ (BitCodec.encode x₂))
      (RAMSnapshot.empty _) (BitCodec.encode x₁) := by
  obtain ⟨c₀, hLoad1, hCoup1⟩ := stage1_exec_coup_at E hx₁ hQCapAll
  refine ramPhaseHaltsStepAt_of_coup hLoad1 hCoup1 fun res cm hRel1 => ?_
  obtain ⟨out_L, c_end, rfl, ht1, hq1, htc1, ⟨ch, tail, hDecCh, _⟩, hMid⟩ := hRel1
  refine ⟨out_L, c_end, rfl, ht1, hq1, htc1, ⟨⟨ch, tail, hDecCh⟩, fun x₂ hx₂ => ?_⟩⟩
  obtain ⟨c₀₂, hLoad2, hCoup2⟩ := stage2_exec_coup_at E hMid hx₂
  refine ramPhaseHaltsStepAt_of_coup hLoad2 hCoup2 fun res₂ out₂ hRel2 => ?_
  obtain ⟨out_L2, c_end2, rfl, ht2, hq2, htc2, y, tail2, hDec2, _⟩ := hRel2
  exact ⟨out_L2, c_end2, rfl, ht2, hq2, htc2, ⟨y, tail2, hDec2⟩⟩

private theorem primBase_exec_coup {P_prim : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {r w T : ℕ} {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    {α γ : Type} {Rel₀ : Option (List Bool × RAMCfg r) → α → Prop} {Rel : α → γ → Prop}
    {rhs : OracleComp (unifSpec + primSpec) α}
    (g : List Bool × RAMSnapshot r → γ) (f : Option (List Bool × RAMCfg r) → γ)
    (hLoad : ramLoad w snap bs = some c₀)
    (hCoup : CoupPure Rel₀ (simP (ramExec (spec := primSpec) w p T c₀)) (simP rhs))
    (hFG : ∀ o : Option (List Bool × RAMCfg r),
      g (match o with | some (out, c') => (out, ⟨c'.data, c'.touched⟩) | none => ([], RAMSnapshot.empty r)) = f o)
    (hMap : ∀ a res, Rel₀ res a → Rel a (f res)) :
    CoupPure Rel (simB P_prim rhs) (simB P_prim (g <$> evalP w T p snap bs)) := by
  have hFit : AnswersFitAt pqPrimAnsBudget (primImpl P_prim) := by
    rw [pqPrimAnsBudget_eq_primAnsBudget]; exact primImpl_shortAnsAt hP hSpqr
  have hSim := coupPure_simulateQ_of_ansAt (primImpl P_prim) hCoup (allQueriesShortUnderAt_of_answersFitAt hFit _)
  have hEq : simB P_prim (g <$> evalP w T p snap bs) =
      f <$> simB P_prim (ramExec (spec := primSpec) w p T c₀) := by
    have hP1 : g <$> evalP w T p snap bs = f <$> ramExec (spec := primSpec) w p T c₀ := by
      unfold evalP evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only
      rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
      exact bind_congr fun o => by
        rcases o with _ | ⟨out, c'⟩
        · have h := hFG none; simp only [pure_bind, Function.comp_apply, h]
        · have h := hFG (some (out, c')); simp only [pure_bind, Function.comp_apply, h]
    dsimp only [simB]; rw [hP1, simulateQ_map]
  rw [hEq]; dsimp only [simB]; unfold primBaseImpl
  simpa only [id_map] using CoupPure.map id f hSim.symm hMap

private theorem linkChooseW_primBaseImpl_coup_at (E : Link2Env G)
    {P_prim : Primitives} (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {x₁ : Bytes × Bytes} (hx₁ : E.FitsIO x₁)
    (hQCapAll : ∀ x₂ : Bytes × Bytes, E.FitsIO x₂ → IsQueryBoundP (simP do let (_, mid) ← E.eval1C x₁; E.eval2 mid x₂) isR (E.P.caps₁ 0)) :
    CoupPure (fun (cm : Bytes × RAMTransducerMid G Bool E.R.r) (cs : Bytes × E.Snap) =>
        cm.1 = cs.1 ∧ MidRelAt E cs.2 cm.2)
      (simB P_prim (E.eval1C x₁))
      (simB P_prim (linkChooseW (W := primSpec) E.P E.R E.p_A ([] : Bytes) E.T_H x₁)) := by
  obtain ⟨c₀, hLoad1, hCoup1⟩ := stage1_exec_coup_at E hx₁ hQCapAll
  unfold linkChooseW
  exact primBase_exec_coup hP hSpqr (fun p => (decodeOrDefault ([] : Bytes) p.1, p.2))
    (fun o => match o with | some (out, c') => (decodeOrDefault ([] : Bytes) out, ⟨c'.data, c'.touched⟩) | none => (decodeOrDefault ([] : Bytes) [], RAMSnapshot.empty _))
    hLoad1 hCoup1 (fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl) fun cm res hRel => by
      obtain ⟨out_L, c_end, rfl, _, _, _, ⟨ch, _, hDecCh, hChEq⟩, hMid⟩ := hRel
      dsimp only; rw [show decodeOrDefault ([] : Bytes) out_L = ch by simp [decodeOrDefault, hDecCh], hChEq]
      exact ⟨rfl, hMid⟩

private theorem linkFindW_primBaseImpl_eq_at (E : Link2Env G)
    {P_prim : Primitives} (hP : CryptoWellFormedPrimitivesδ P_prim) (hSpqr : SpqrOutBounded P_prim)
    {snap₁ : E.Snap} {mid : RAMTransducerMid G Bool E.R.r} (hMid : MidRelAt E snap₁ mid) {x₂ : Bytes × Bytes} (hx₂ : E.FitsIO x₂) :
    simB P_prim (E.eval2 mid x₂) = simB P_prim (linkFindW (W := primSpec) E.P E.R E.p_A ([] : Bytes) E.T_H snap₁ x₂) := by
  obtain ⟨c₀, hLoad2, hCoup2⟩ := stage2_exec_coup_at E hMid hx₂
  unfold linkFindW
  exact CoupPure.eq (primBase_exec_coup hP hSpqr (fun p => decodeOrDefault ([] : Bytes) p.1)
    (fun o => match o with | some (out, _) => decodeOrDefault ([] : Bytes) out | none => decodeOrDefault ([] : Bytes) [])
    hLoad2 hCoup2 (fun o => by rcases o with _ | ⟨_, _⟩ <;> rfl) fun out res hRel => by
      obtain ⟨out_L, _, rfl, _, _, _, y, _, hDecOut, hyEq⟩ := hRel
      dsimp only; rw [show decodeOrDefault ([] : Bytes) out_L = y by simp [decodeOrDefault, hDecOut], hyEq])

end Link2Priv

/-! ## §5. Honest-`primBaseImpl` Coupling & `shcr_exec_thm_at` -/

section HonestSec

variable {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec (Σ q : G.Domain, G.Range q)] {R : TwoStageRAMTransducer} {g : GameWireCodec G} {ansA : G.Domain → ℕ}

private abbrev isGK {ιG : Type} {G : OracleSpec ιG} (g : GameWireCodec G) (k : Fin 2) :=
  fun q => isGameKind g k.val q = true

private def MidHonestRelAt (g : GameWireCodec G) (R : TwoStageRAMTransducer) (w qFuel₂ n : ℕ)
    (ansA : G.Domain → ℕ) (ch : Bytes) : RAMTransducerMid G Bool R.r → RAMTransducerMid G Bool R.r → Prop
  | .done b₁ s₁, .done b₂ s₂ => b₁ = b₂ ∧ s₁ = s₂
  | .paused t₁ s₁ k₁, .paused t₂ s₂ k₂ =>
      ∃ (ht : t₁ = t₂) (rem₂ : Fin 2 → ℕ), s₁ = s₂ ∧
        (∀ a : G.Range t₁, ShortAnsAt G ansA t₁ a → eqOnAnsAt (spec := G) ansA (k₁ a) (k₂ (ht ▸ a))) ∧
        (∀ a : G.Range t₂, (∀ k : Fin 2, IsQueryBoundP (k₂ a) (isGK g k) (rem₂ k)) ∧ AllGameQueriesFit n (k₂ a)) ∧
        RAMStage2PausedHonestRespAt (shcrWire g) R w RAMMacros.none 2 qFuel₂ rem₂ n ansA ShcrIn₂Honest PrimAnsHonest ch t₂ s₂
  | _, _ => False

private theorem shortAnsAt_of_resp_at {t : G.Domain} {respBits : List Bool}
    (hSigG : ∀ (q : G.Domain) (a : G.Range q), BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hRespEnc : respBits = BitCodec.encode (g.decR t respBits)) (hRespLen : respBits.length ≤ ansA t) :
    ShortAnsAt G ansA t (g.decR t respBits) := by
  dsimp only [ShortAnsAt]; rw [hSigG, List.length_append, ← hRespEnc]; omega

private abbrev s2PostSim (P : Primitives) (R : TwoStageRAMTransducer) (g : GameWireCodec G) (w : ℕ)
    (x₂ : Bytes × Bytes) (oa : OracleComp (unifSpec + G) Bool) (fuel : ℕ) (snap : RAMSnapshot R.r) : ProbComp Bytes :=
  simB P (do
    let (b, snap₂) ← runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none R.handlePostP
      (stepFuel w R.tPost R.tPostK g) g (shcrWire g).cAOut oa fuel snap
    let (outBits, _) ← evalP w R.tFin R.finishP snap₂ (BitCodec.encode b ++ BitCodec.encode x₂)
    pure (decodeOrDefault ([] : Bytes) outBits))

private abbrev s1LoopSim (P : Primitives) (R : TwoStageRAMTransducer) (g : GameWireCodec G) (w : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (fuel : ℕ) (snap : RAMSnapshot R.r) : ProbComp (Bytes × RAMTransducerMid G Bool R.r) :=
  simB P (runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
    (stepFuel w R.tPre R.tPreK g) R.chDoneP R.tCD g (shcrWire g).cCh (shcrWire g).cAOut oa fuel snap)

private theorem chDone_honest_coup_at {P : Primitives} {w qFuel₂ n : ℕ} (snap : RAMSnapshot R.r) (b : Bool) :
    CoupPure (fun x y => x.1 = y.1 ∧ MidHonestRelAt g R w qFuel₂ n ansA x.1 x.2 y.2)
      (simB P (evalP w R.tCD R.chDoneP snap (BitCodec.encode b) >>= fun ⟨chBits, snap'⟩ => pure (decodeOrDefault ([] : Bytes) chBits, .done b snap')))
      (simB P (evalP w R.tCD R.chDoneP snap (BitCodec.encode b) >>= fun ⟨chBits, snap'⟩ => pure (decodeOrDefault ([] : Bytes) chBits, .done b snap'))) := by
  refine CoupPure.mono (CoupPure.refl_mem _) fun ⟨_, _⟩ _ ⟨rfl, hMem⟩ => ?_
  dsimp only [simB] at hMem; rw [simulateQ_bind, mem_support_bind_iff] at hMem
  obtain ⟨⟨_, _⟩, _, hEqP⟩ := hMem; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hEqP
  rw [hEqP]; exact ⟨rfl, rfl, rfl⟩

section HonestSim

variable {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {w qFuel₂ n : ℕ}
  (hSigG : ∀ (q : G.Domain) (a : G.Range q), BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
  (hEncQ : g.encQ = BitCodec.encode) (hKindLt : ∀ t : G.Domain, g.kind t < 2)
include hP hSpqr hSigG hEncQ hKindLt

private theorem stage2PostLoop_honest_eq_at (x₂ : Bytes × Bytes) :
    ∀ fuel oa₁ oa₂ rem snap,
      eqOnAnsAt (spec := G) ansA oa₁ oa₂ → (∀ k : Fin 2, IsQueryBoundP oa₂ (isGK g k) (rem k)) →
      AllGameQueriesFit n oa₂ →
      RAMStage2PostLoopHonestRespAt (shcrWire g) R w RAMMacros.none 2 n ansA PrimAnsHonest fuel rem snap →
      s2PostSim P R g w x₂ oa₁ fuel snap = s2PostSim P R g w x₂ oa₂ fuel snap
  | _, .pure _, _, _, _, hEq, _, _, _ => by obtain rfl := (eqOnAnsAt_pure_left hEq).symm; rfl
  | fuel, .queryBind (.inl u) k₁, _, rem, snap, hEq, hRem, hFit, hHon => by
      obtain ⟨k₂, rfl, hK⟩ := eqOnAnsAt_queryBind_inl_left hEq
      have hL : ∀ k_oa, s2PostSim P R g w x₂ (.queryBind (.inl u) k_oa) fuel snap =
          ((query (spec := unifSpec) u : ProbComp _) >>= fun r => s2PostSim P R g w x₂ (k_oa r) fuel snap) := fun _ => by
        change simB P ((query (spec := unifSpec + primSpec) (.inl u) >>= _) >>= _) = _
        dsimp only [simB, primBaseImpl]; rw [bind_assoc, simulateQ_bind, simulateQ_HasQuery_query]; rfl
      rw [hL k₁, hL k₂]
      exact bind_congr fun r => stage2PostLoop_honest_eq_at x₂ fuel (k₁ r) (k₂ r) rem snap (hK r)
        (remInl_of_querySite rfl hRem r) (hFit r) hHon
  | 0, .queryBind (.inr _) _, _, _, _, hEq, _, _, _ => by obtain ⟨_, rfl, _⟩ := eqOnAnsAt_queryBind_inr_left hEq; rfl
  | fuel + 1, .queryBind (.inr t) k₁, _, rem, snap, hEq, hRem, hFit, hHon => by
      obtain ⟨k₂, rfl, hK⟩ := eqOnAnsAt_queryBind_inr_left hEq
      let k : Fin 2 := ⟨g.kind t, hKindLt t⟩
      obtain ⟨hkPos, hRemNext⟩ := remUpd_of_querySite (g := g) (k_kind := k) rfl rfl hRem
      have hU : ∀ k_oa, s2PostSim P R g w x₂ (.queryBind (.inr t) k_oa) (fuel + 1) snap =
          (simB P (evalP w (stepFuel w R.tPost R.tPostK g t) R.handlePostP snap (g.encQ t)) >>= fun p =>
            s2PostSim P R g w x₂ (k_oa (g.decR t p.1)) fuel p.2) := fun _ => by
        change simB P ((evalP w _ R.handlePostP snap _ >>= _) >>= _) = _
        dsimp only [simB]; rw [bind_assoc, simulateQ_bind]; exact bind_congr fun ⟨_, _⟩ => rfl
      rw [hU k₁, hU k₂]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun p hp => ?_
      obtain ⟨hRespEnc, hRespLen, hHonNext⟩ :=
        hHon t k rfl hkPos (by dsimp only [shcrWire]; rw [hEncQ]; exact hFit.1) p (support_primBaseImpl_subset_honest hP hSpqr _ hp)
      exact stage2PostLoop_honest_eq_at x₂ fuel (k₁ _) (k₂ _) _ p.2
        (hK _ (shortAnsAt_of_resp_at hSigG hRespEnc hRespLen)) (hRemNext _) (hFit.2 _) hHonNext

private theorem eval2Kernel_honest_eq_at {ch : Bytes} {x₂ : Bytes × Bytes} {mid₁ mid₂ : RAMTransducerMid G Bool R.r}
    (hIn₂ : ShcrIn₂Honest ch x₂) (hMid : MidHonestRelAt g R w qFuel₂ n ansA ch mid₁ mid₂) :
    simB P (R.eval2Kernel w RAMMacros.none (shcrWire g) mid₁ x₂ qFuel₂) =
      simB P (R.eval2Kernel w RAMMacros.none (shcrWire g) mid₂ x₂ qFuel₂) := by
  cases mid₁ with
  | done _ _ => cases mid₂ with | done _ _ => obtain ⟨rfl, rfl⟩ := hMid; rfl | paused _ _ _ => exact hMid.elim
  | paused t₁ _ k₁ =>
      cases mid₂ with
      | done _ _ => exact hMid.elim
      | paused _ _ k₂ =>
          obtain ⟨rfl, rem₂, rfl, hK, hBounds, hPaused⟩ := hMid
          dsimp only [TwoStageRAMTransducer.eval2Kernel, simB]; rw [simulateQ_bind, simulateQ_bind]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨respBits, snap₁⟩ hp => ?_
          obtain ⟨hRespEnc, hRespLen, hPostHon⟩ :=
            hPaused x₂ hIn₂ (respBits, snap₁) (support_primBaseImpl_subset_honest hP hSpqr _ hp)
          exact stage2PostLoop_honest_eq_at hP hSpqr hSigG hEncQ hKindLt x₂ qFuel₂ (k₁ _) (k₂ _) rem₂ snap₁
            (hK _ (shortAnsAt_of_resp_at hSigG hRespEnc hRespLen)) (hBounds _).1 (hBounds _).2 hPostHon

private theorem stage1Loop_honest_coup_at :
    ∀ fuel oa₁ oa₂ rem snap,
      eqOnAnsAt (spec := G) ansA oa₁ oa₂ → (∀ k : Fin 2, IsQueryBoundP oa₂ (isGK g k) (rem k)) →
      AllGameQueriesFit n oa₂ →
      RAMStage1LoopHonestRespAt (shcrWire g) R w RAMMacros.none 2 qFuel₂ n ansA ShcrIn₂Honest PrimAnsHonest PrimAnsHonest (fun _ => True) fuel rem snap →
      CoupPure (fun x y => x.1 = y.1 ∧ MidHonestRelAt g R w qFuel₂ n ansA x.1 x.2 y.2)
        (s1LoopSim P R g w oa₁ fuel snap) (s1LoopSim P R g w oa₂ fuel snap)
  | _, .pure b, _, _, snap, hEq, _, _, _ => by rw [eqOnAnsAt_pure_left hEq]; exact chDone_honest_coup_at snap b
  | fuel, .queryBind (.inl u) k₁, _, rem, snap, hEq, hRem, hFit, hHon => by
      obtain ⟨k₂, rfl, hK⟩ := eqOnAnsAt_queryBind_inl_left hEq
      have hL : ∀ k_oa, s1LoopSim P R g w (.queryBind (.inl u) k_oa) fuel snap =
          ((query (spec := unifSpec) u : ProbComp _) >>= fun r => s1LoopSim P R g w (k_oa r) fuel snap) := fun _ => by
        change simB P (query (spec := unifSpec + primSpec) (.inl u) >>= _) = _
        dsimp only [simB, primBaseImpl]; rw [simulateQ_bind, simulateQ_HasQuery_query]; rfl
      rw [hL k₁, hL k₂]
      exact CoupPure.bind (CoupPure.refl _) fun r₁ _ hr => hr ▸
        stage1Loop_honest_coup_at fuel (k₁ r₁) (k₂ r₁) rem snap (hK r₁) (remInl_of_querySite rfl hRem r₁) (hFit r₁) hHon
  | 0, .queryBind (.inr _) _, _, _, snap, hEq, _, _, _ => by
      obtain ⟨_, rfl, _⟩ := eqOnAnsAt_queryBind_inr_left hEq; exact chDone_honest_coup_at snap (shcrWire g).cAOut.defaultVal
  | fuel + 1, .queryBind (.inr t) k₁, _, rem, snap, hEq, hRem, hFit, hHon => by
      obtain ⟨k₂, rfl, hK⟩ := eqOnAnsAt_queryBind_inr_left hEq
      let k : Fin 2 := ⟨g.kind t, hKindLt t⟩
      obtain ⟨hkPos, hRemNext⟩ := remUpd_of_querySite (g := g) (k_kind := k) rfl rfl hRem
      have hU : ∀ k_oa, s1LoopSim P R g w (.queryBind (.inr t) k_oa) (fuel + 1) snap =
          (simB P (evalP w (stepFuel w R.tPre R.tPreK g t) R.handlePreP snap (g.encQ t)) >>= fun ⟨outBits, snap'⟩ =>
            match outBits with
            | true :: chBits => simB P (pure (decodeOrDefault ([] : Bytes) chBits, .paused t snap' k_oa))
            | false :: respBits => s1LoopSim P R g w (k_oa (g.decR t respBits)) fuel snap'
            | [] => s1LoopSim P R g w (k_oa (g.decR t [])) fuel snap') := fun _ => by
        change simB P (evalP w _ R.handlePreP snap _ >>= _) = _
        dsimp only [simB]; rw [simulateQ_bind]
        exact bind_congr fun ⟨outBits, _⟩ => by rcases outBits with _ | ⟨tag, _⟩ <;> [rfl; cases tag <;> rfl]
      rw [hU k₁, hU k₂]
      refine CoupPure.bind (CoupPure.refl_mem _) fun ⟨outBits, snap'⟩ _ ⟨rfl, hp⟩ => ?_
      have hStepHon := hHon.2 t k rfl hkPos (by dsimp only [shcrWire]; rw [hEncQ]; exact hFit.1)
        (outBits, snap') (support_primBaseImpl_subset_honest hP hSpqr _ hp)
      rcases outBits with _ | ⟨tag, payload⟩
      · exact hStepHon.elim
      · cases tag
        · obtain ⟨hRespEnc, hRespLen, hHonNext⟩ := hStepHon
          exact stage1Loop_honest_coup_at fuel (k₁ _) (k₂ _) _ snap'
            (hK _ (shortAnsAt_of_resp_at hSigG hRespEnc hRespLen)) (hRemNext _) (hFit.2 _) hHonNext
        · obtain ⟨_, hPausedHon⟩ := hStepHon; dsimp only [simB]; rw [simulateQ_pure, simulateQ_pure]
          exact CoupPure.pure ⟨rfl, rfl, _, rfl, hK, fun a => ⟨hRemNext a, hFit.2 a⟩, hPausedHon⟩

private theorem eval1Kernel_honest_coup_at {qFuel₁ : ℕ} {counts : Fin 2 → ℕ}
    {oa₁ oa₂ : OracleComp (unifSpec + G) Bool} {x₁ : Bytes × Bytes}
    (hEq : eqOnAnsAt (spec := G) ansA oa₁ oa₂) (hB : AdvGameBounded g qFuel₁ counts n oa₂)
    (hChainHon : RAMStage1ChainHonestRespAt (shcrWire g) R w RAMMacros.none 2 qFuel₁ qFuel₂ counts n ansA
      ShcrIn₁Honest ShcrIn₂Honest PrimAnsHonest PrimAnsHonest (fun _ => True)) (hIn₁ : ShcrIn₁Honest x₁) :
    CoupPure (fun x y => x.1 = y.1 ∧ MidHonestRelAt g R w qFuel₂ n ansA x.1 x.2 y.2)
      (simB P (R.eval1Kernel w RAMMacros.none (shcrWire g) (fun _ => oa₁) x₁ qFuel₁))
      (simB P (R.eval1Kernel w RAMMacros.none (shcrWire g) (fun _ => oa₂) x₁ qFuel₁)) := by
  dsimp only [TwoStageRAMTransducer.eval1Kernel, simB]; rw [simulateQ_bind, simulateQ_bind]
  refine CoupPure.bind (CoupPure.refl_mem _) fun ⟨aBits, snap₀⟩ _ ⟨rfl, hp₀⟩ => ?_
  exact stage1Loop_honest_coup_at hP hSpqr hSigG hEncQ hKindLt qFuel₁ oa₁ oa₂ counts snap₀
    hEq hB.2.1 hB.2.2 (hChainHon x₁ hIn₁ (aBits, snap₀) (support_primBaseImpl_subset_honest hP hSpqr _ hp₀))

end HonestSim

end HonestSec

private theorem w_mul_pqxdhTimeH_lt_pow {S : Setup} {b : QueryBudget} {w q_off T_A nIO : ℕ}
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) :
    w * pqxdhTimeH S b q_off T_A nIO < 2 ^ w := by
  have hW_lt : (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).1 (by unfold RAMWidthOK at hOK; omega)
  have hTimeLe := Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhTimeH_le_addrBudget
    S b hqOff T_A nIO
  have := Nat.mul_le_mul (Nat.le_add_right w 1)
    (show pqxdhTimeH S b q_off T_A nIO ≤ 16 * pqxdhAddrBudget S b T_A nIO + nIO + 1 by omega)
  rw [Nat.mul_comm] at hW_lt; omega

private theorem primImpl_shortAnsAt_pq {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P) (q : primSpec.Domain) (a : primSpec.Range q)
    (ha : a ∈ support (primImpl P q)) : ShortAnsAt primSpec pqPrimAnsBudget q a := by
  rw [pqPrimAnsBudget_eq_primAnsBudget]; exact primImpl_shortAnsAt hP hSpqr q a ha

private theorem support_primBaseImpl_subset_restrictAnsAt {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) {α : Type}
    (M : OracleComp (unifSpec + primSpec) α) :
    support (simB P M) ⊆ support (simP M) := by
  induction M using OracleComp.inductionOn with
  | pure _ => simp [simB, simP]
  | query_bind i _ ih =>
      intro y hy; dsimp only [simB, primBaseImpl, simP] at hy ⊢; rw [simulateQ_bind, mem_support_bind_iff] at hy ⊢
      obtain ⟨u, hu, hyu⟩ := hy; rcases i with _ | pq
      · exact ⟨u, by simp [restrictAnsAt], ih u hyu⟩
      · rw [show simulateQ (QueryImpl.ofLift unifSpec ProbComp + primImpl P)
            (liftM ((unifSpec + primSpec).query (.inr pq))) = primImpl P pq by simp] at hu
        exact ⟨u, by rw [simulateQ_spec_query]; dsimp only [restrictAnsAt]; rw [support_map]
                     exact ⟨⟨u, primImpl_shortAnsAt_pq hP hSpqr pq u hu⟩, by simp, rfl⟩, ih u hyu⟩

private theorem simQ_capQ0_bridge_eq {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P) {k : ℕ} {α : Type} (c : OracleComp (unifSpec + primSpec) α)
    (hB : IsQueryBoundP (simP c) (fun q => q.isRight = true) k) :
    simB P (capQ₀ ![isPrimQuery₀] ![k] (simulateQ (unifBridge primSpec).toQueryImpl c)) = simB P c := by
  dsimp only [simB]; rw [simulateQ_unifBridge]
  exact simulateQ_capQ_eq_of_restrictAnsAt ![isPrimQuery₀] ![k] (fun _ => default)
    (primImpl_shortAnsAt_pq hP hSpqr) c fun ⟨i, _⟩ => by
      cases i; exact isQueryBoundP_mono_pred _ (fun x hx => by cases x <;> exact hx) hB; omega

@[expose] def shcrUncapped {ι : Type} {G : OracleSpec ι} (w : ℕ) (R : TwoStageRAMTransducer)
    (g : GameWireCodec G) (oa : OracleComp (unifSpec + G) Bool) (q q_prim : ℕ) : KemShCrAdv where
  State := RAMTransducerMid G Bool R.r
  choosePk pk sk := R.eval1Kernel w RAMMacros.none (shcrWire g) (fun _ => oa) (pk, sk) q
  findCollision st ss ct := R.eval2Kernel w RAMMacros.none (shcrWire g) st (ss, ct) q
  q_prim := q_prim

theorem shcr_in1_honest_and_len {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk sk : Bytes} (hks : (pk, sk) ∈ support (sampleKemKeyGen P)) :
    ShcrIn₁Honest (pk, sk) ∧ (BitCodec.encode (pk, sk)).length ≤ ramWireMin := by
  unfold sampleKemKeyGen at hks; rcases (mem_support_bind_iff _ _ _).1 hks with ⟨seed, _, hEq⟩
  simp only [support_pure, Set.mem_singleton_iff] at hEq; have hk := hP.kemKeyGen_valid seed
  have hpk : pk.length = 1568 := by simpa [kyberPkLen] using (congrArg (List.length ∘ Prod.fst) hEq).trans hk.1
  have hsk : sk.length = 3168 := (congrArg (List.length ∘ Prod.snd) hEq).trans hk.2
  exact ⟨⟨hpk.le, hsk.le⟩, by rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hpk, hsk]; decide⟩

theorem shcr_in2_honest_and_len {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk' r ss ct : Bytes} (hEnc : P.kemEncaps pk' r = some (ss, ct)) :
    ShcrIn₂Honest pk' (ss, ct) ∧ (BitCodec.encode (ss, ct)).length ≤ ramWireMin := by
  have hk := hP.kemEncaps_len pk' r ss ct hEnc
  exact ⟨⟨hk.1, hk.2⟩, by rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hk.1, hk.2]; decide⟩

theorem shcrAdvOf_eq_uncapped {ι : Type} {G : OracleSpec ι} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {w nIO q q_prim : ℕ} (hnIO : ramWireMin ≤ nIO) (R : TwoStageRAMTransducer)
    (g : GameWireCodec G) (oa : OracleComp (unifSpec + G) Bool)
    (hQCap : ∀ x₁ x₂ : Bytes × Bytes, (BitCodec.encode x₁).length ≤ nIO → (BitCodec.encode x₂).length ≤ nIO →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel w RAMMacros.none (shcrWire g) (fun _ => oa) x₁ q
          R.eval2Kernel w RAMMacros.none (shcrWire g) mid x₂ q)
        (fun i => i.isRight = true) q_prim) :
    KemShCr P (shcrAdvOf w R g oa q q_prim) = KemShCr P (shcrUncapped w R g oa q q_prim) :=
  have hD2 : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ nIO :=
    le_trans (by decide : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ ramWireMin) hnIO
  kemShCr_eq_of_primBaseImpl_coup P _ _ (fun _ s₁ s₂ => s₁ = s₂)
    (fun pk sk hks => by
      have hCap12 := hQCap (pk, sk) ([], []) (le_trans (shcr_in1_honest_and_len hP hks).2 hnIO) hD2
      rw [simulateQ_bind] at hCap12
      exact (CoupPure.of_eq (simQ_capQ0_bridge_eq hP hSpqr _ (isQueryBoundP_of_bind_left _ _ _ hCap12))).mono
        fun _ _ h => by subst h; exact ⟨rfl, rfl⟩)
    (fun pk sk _ _ _ _ ss ct hks hMem₂ hStEq _ hEnc => by
      subst hStEq
      have hCap12 := hQCap (pk, sk) (ss, ct) (le_trans (shcr_in1_honest_and_len hP hks).2 hnIO)
        (le_trans (shcr_in2_honest_and_len hP hEnc).2 hnIO)
      rw [simulateQ_bind] at hCap12
      exact simQ_capQ0_bridge_eq hP hSpqr _ (isQueryBoundP_of_bind_right_mem_support _
        (fun p : Bytes × RAMTransducerMid G Bool R.r => simP (R.eval2Kernel w RAMMacros.none (shcrWire g) p.2 (ss, ct) q))
        _ (support_primBaseImpl_subset_restrictAnsAt hP hSpqr _ hMem₂) hCap12))

/-- **Per-query `KemShCr` 2-stage native execution theorem (`shcr_exec_thm_at`):**
links `(linkProg1, linkProg2)` for any `TwoStageRAMTransducer` `R` whose response-emitting phases
satisfy `respBits.length ≤ ansA t ≤ n` along `supportAnsAt pqPrimAnsBudget` and `supportHonest
PrimAnsHonest`, against an adversary `p_A` certified at per-query answer budget `ansA`. -/
theorem shcr_exec_thm_at (S : Setup)
    {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec (Σ q : G.Domain, G.Range q)] {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n nIO q_off T_A : ℕ} {counts : Fin 2 → ℕ}
    {g : GameWireCodec G} {oa : OracleComp (unifSpec + G) Bool}
    {advOK : OracleComp (unifSpec + G) Bool → Prop}
    {r_A : ℕ} {p_A : RAMProgram r_A} {dAOut : Bool} {Sp_A : ℕ}
    (dAnsBits : List Bool) (ansA : G.Domain → ℕ) {R : TwoStageRAMTransducer}
    (hLawG : LawfulBitCodec G.Domain) (hEncPos : ∀ t : G.Domain, 1 ≤ (BitCodec.encode t).length)
    (hSigG : ∀ (q : G.Domain) (a : G.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q', G.Range q') = BitCodec.encode q ++ BitCodec.encode a)
    (hEncQ : g.encQ = BitCodec.encode) (hKindLt : ∀ t : G.Domain, g.kind t < 2)
    (hAns0 : ∃ ans₀ : (t : G.Domain) → G.Range t, ∀ t : G.Domain, dAnsBits = BitCodec.encode (ans₀ t))
    (hAnsLeN : ∀ t : G.Domain, ansA t ≤ n) (hFbAns : ∀ t : G.Domain, dAnsBits.length ≤ ansA t)
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax) (hnIO : n + 2 ^ 18 ≤ nIO)
    (hqOff : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hPLen : p_A.length < 2 ^ w)
    (hdAns8 : dAnsBits.length ≤ 8)
    (hA : RAMPhaseHaltsStepAt G w p_A T_A b.q_total Sp_A ansA
        (fun touched => ∀ a ∈ touched, a < 2 ^ (w - 4))
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty r_A) (BitCodec.encode ()) ∧
      RAMPhaseCanonQueriesWhere G w
        (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ansA (RAMSnapshot.empty r_A) (BitCodec.encode ()) ∧
      eqOnAnsAt (spec := G) ansA (evalOracleRAM w RAMMacros.none p_A dAOut T_A ()) oa ∧
      AdvGameBounded g b.q_total counts n oa ∧ advOK oa ∧
      (∀ oa' : OracleComp (unifSpec + G) Bool,
        (∀ (p : (unifSpec + G).Domain → Prop) [DecidablePred p] (k : ℕ),
          oa.IsQueryBoundP p k → oa'.IsQueryBoundP p k) → advOK oa'))
    {T_unif T_split qInit qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (hUnifB : 2 * T_unif + 16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
      _root_.SignalPqxdh.Security.RAM.pqxdhRAMTime S b nIO)
    (hSplitB : 2 * T_split + 16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
        counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
      _root_.SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit S b q_off nIO)
    (htPreLe : R.tPre ≤ T_unif)
    (hTotUnif : R.tInit + R.tCD + R.tRes + R.tFin + b.q_total * max R.tPre R.tPost ≤ T_unif)
    (hKind2 : R.tPreK.length = 2 ∧ R.tPostK.length = 2 ∧
      R.tInit + R.tCD + R.tRes + R.tFin +
        ∑ k : Fin 2, counts k * (max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w n) ≤
        T_split)
    (hChainAt : RAMStage1ChainHaltsByKindAt (shcrWire g) R w RAMMacros.none 2 b.q_total b.q_total
      counts qInit qCD qRes qFin qPreK qPostK n nIO (min T_unif T_split + nIO + 2)
      ansA pqPrimAnsBudget pqPrimAnsBudget (fun _ => True))
    (hHonRespAt : RAMStage1ChainHonestRespAt (shcrWire g) R w RAMMacros.none 2 b.q_total b.q_total
      counts n ansA ShcrIn₁Honest ShcrIn₂Honest PrimAnsHonest PrimAnsHonest (fun _ => True))
    (hQCap : ∀ (x₁ : Bytes × Bytes) (x₂ : Bytes × Bytes),
      (BitCodec.encode x₁).length ≤ nIO → (BitCodec.encode x₂).length ≤ nIO →
      ∀ (oa' : OracleComp (unifSpec + G) Bool),
        AdvGameBounded (shcrWire g).game b.q_total counts n oa' → advOK oa' →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
            let (_, mid) ← R.eval1Kernel w RAMMacros.none (shcrWire g) (fun _ => oa') x₁ b.q_total
            R.eval2Kernel w RAMMacros.none (shcrWire g) mid x₂ b.q_total)
          (fun q => q.isRight = true) (primQueryBudget S b)) :
    let T_H := pqxdhTimeH S b q_off T_A nIO
    let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b) dAOut dAnsBits
      (BitCodec.encode ([] : Bytes)) (BitCodec.encode ([] : Bytes))
    (∃ Sp : ℕ, ∀ x₁ : Bytes × Bytes, (BitCodec.encode x₁).length ≤ ramWireMin →
      RAMPhaseHaltsStepAt primSpec w (linkProg1 P_lk R p_A) T_H (primQueryBudget S b) Sp
        primAnsBudget (fun _ => True)
        (fun out σ =>
          (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
          ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ ramWireMin →
            RAMPhaseHaltsStepAt primSpec w (linkProg2 P_lk R p_A) T_H (primQueryBudget S b) Sp
              primAnsBudget (fun _ => True)
              (fun out' _ => ∃ y rem, BitCodec.decode (α := Bytes) out' = some (y, rem))
              σ (BitCodec.encode x₂))
        (RAMSnapshot.empty _) (BitCodec.encode x₁)) ∧
    KemShCr P (shcrAdvOf w R g oa b.q_total (primQueryBudget S b)) ≤
      KemShCr P (mkShcrNat P_lk R p_A T_H (primQueryBudget S b)) := by
  obtain ⟨ans₀, hAns0'⟩ := hAns0
  obtain ⟨hHaltsA, hCanonA, hEqOA, hBoundedOA, hAdvOK_oa, hAdvOK_mono⟩ := hA
  intro T_H P_lk
  have hL : PrimLink2Layout P_lk p_A :=
    mkPrimLink2Layout p_A hw hnMin hnMax hnIO hOK hPLen hdAns8 (by decide) (by decide)
  have hdIn2 : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ P_lk.nIO :=
    le_trans (by decide : (BitCodec.encode (([] : Bytes), ([] : Bytes))).length ≤ ramWireMin)
      (by dsimp [P_lk, mkPrimLink2Params]; omega)
  let oa_C := clampGameAnsAt ansA ans₀ (evalOracleRAM w RAMMacros.none p_A dAOut T_A ())
  have hEqOAC := clampGameAnsAt_eqOnAnsAt hSigG (ans₀ := ans₀) _ oa hEqOA
  have hB_oaC : AdvGameBounded (shcrWire g).game b.q_total counts n oa_C :=
    clampGameAnsAt_advGameBounded hSigG hAns0' hFbAns hEqOA hBoundedOA
  have hOK_oaC : advOK oa_C := hAdvOK_mono oa_C fun p _ k h =>
    clampGameAnsAt_isQueryBoundP hSigG hAns0' hFbAns p _ _ hEqOA h
  have hHaltsA' : RAMPhaseHaltsStepAt G P_lk.w p_A T_A P_lk.qFuel₁ Sp_A ansA
      (fun touched => ∀ a ∈ touched, a < P_lk.bankBase)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()) := by rwa [hL.hBankBaseEq]
  let E : Link2Env G :=
    { P := P_lk, R := R, r_A := r_A, p_A := p_A, T_A := T_A, Sp_A := Sp_A, T_H := T_H,
      counts := counts, g := g, ansA := ansA, ans₀ := ans₀,
      qInit := qInit, qCD := qCD, qRes := qRes, qFin := qFin,
      S_R := min T_unif T_split + nIO + 2, qPreK := qPreK, qPostK := qPostK,
      Rk2 := ⟨hKind2.1, hKind2.2.1⟩, hL := hL,
      hW := ⟨hLawG, hEncPos, hSigG, hEncQ, hKindLt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdIn2, hAns0'⟩,
      hAnsLeN := hAnsLeN, hFbAns := hFbAns,
      hSB := mkPrimStepBudget (wire := shcrWire g) hw hnMin hnIO hqOff hOK hUnifB hSplitB htPreLe hTotUnif hKind2,
      hWT := w_mul_pqxdhTimeH_lt_pow hqOff hOK,
      hHaltsA := hHaltsA', hCanonA := hCanonA, hChain := hChainAt, hB_oaC := hB_oaC }
  have hWireLeNIO : ∀ {bs : List Bool}, bs.length ≤ ramWireMin → bs.length ≤ nIO := fun h => by omega
  refine ⟨⟨P_lk.memTop, fun x₁ hx₁ => ?_⟩, le_of_eq ?_⟩
  · obtain ⟨c₀, hLoad1, hRun1⟩ := link12_haltsStepAt_at E
      (hWireLeNIO hx₁) (fun x₂ hx₂ => hQCap x₁ x₂ (hWireLeNIO hx₁) hx₂ oa_C hB_oaC hOK_oaC)
    exact ⟨c₀, hLoad1, ramRunHaltsAt_mono_post
      (fun _ _ hp => ⟨hp.1, fun x₂ hx₂ => hp.2 x₂ (hWireLeNIO hx₂)⟩) T_H c₀ hRun1⟩
  · let qP := primQueryBudget S b
    let uAdv := fun oa' => shcrUncapped w R g oa' b.q_total qP
    have hEq1 : KemShCr P (shcrAdvOf w R g oa b.q_total qP) = KemShCr P (uAdv oa) :=
      shcrAdvOf_eq_uncapped hP hSpqr (by omega) R g oa fun x₁ x₂ hx₁ hx₂ => hQCap x₁ x₂ hx₁ hx₂ oa hBoundedOA hAdvOK_oa
    have hEq2 : KemShCr P (uAdv oa_C) = KemShCr P (uAdv oa) :=
      kemShCr_eq_of_primBaseImpl_coup P _ _ (MidHonestRelAt g R w b.q_total n ansA)
        (fun pk sk hks => eval1Kernel_honest_coup_at hP hSpqr hSigG hEncQ hKindLt hEqOAC hBoundedOA
          hHonRespAt (shcr_in1_honest_and_len hP hks).1)
        (fun _ _ _ _ _ _ _ _ _ _ hMid _ hEnc =>
          eval2Kernel_honest_eq_at hP hSpqr hSigG hEncQ hKindLt (shcr_in2_honest_and_len hP hEnc).1 hMid)
    have hEq3 : KemShCr P (uAdv oa_C) = KemShCr P (mkShcrNat P_lk R p_A T_H qP) :=
      kemShCr_eq_of_primBaseImpl_coup P _ _ (fun _ mid snap₁ => MidRelAt E snap₁ mid)
        (fun pk sk hks => linkChooseW_primBaseImpl_coup_at E hP hSpqr
          (hWireLeNIO (shcr_in1_honest_and_len hP hks).2)
          fun x₂ hx₂ => hQCap (pk, sk) x₂ (hWireLeNIO (shcr_in1_honest_and_len hP hks).2) hx₂ oa_C hB_oaC hOK_oaC)
        (fun _ _ _ _ _ _ _ _ _ _ hMid _ hEnc =>
          linkFindW_primBaseImpl_eq_at E hP hSpqr hMid (hWireLeNIO (shcr_in2_honest_and_len hP hEnc).2))
    exact hEq1.trans (hEq2.symm.trans hEq3)

end Computational.Proofs.Hndl.WordRAM.Pqxdh.Link2At
