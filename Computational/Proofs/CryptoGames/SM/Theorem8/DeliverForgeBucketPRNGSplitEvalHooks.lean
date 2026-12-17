/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGEvalHooks
import Computational.Proofs.ReductionDsl.SM.DeliverForgeBucketSimEval
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.ReductionDsl.Notation

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CryptoGames (CKAScheme FSAEADScheme PRFPRNG Party)
open CryptoGames.CKA (CKAOp CKASamp ckaPsEnc ckaSamplers)
open CryptoGames.PRFPRNG (prngIface prngOps prngSamplers prngSig)
open CryptoGames.SM (Config leN maxN orE orE_eval pair_eval some_eval)
open CryptoGames.SM.Construction
open CryptoGames.SM.Construction.DeliverForge
open CryptoGames.SM.Engine (Ctx EState Hooks HooksC HooksCAgrees HooksVRInv SMEngineInv SMVRInv TComp VP
  abortE cGsEnc cGsEpoch cGsInitE_eval cGsTy commitE deliverE esEnc esMk eval_bind eval_bind_ret
  eval_caseOpt eval_ite eval_ret injectE liftP_eq_liftM mkPartiesE mkPartiesE_eval realPartyE_eval
  run_liftH_bind vRecv_bounded vSend vSendStep1_bounded vSend_eq_bind vpRoot vpTcurNat vpVR vpVS vpΓ)
open ReductionDsl (Comp Env Expr Ty)

namespace Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGSplitEvalHooks

public section

open OracleSpec OracleComp
open scoped Computational.Proofs.ReductionDsl.Notation

local macro "run_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte] $(loc)?)
local macro "run_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, $xs,*] $(loc)?)
local macro "supp_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, mem_support_bind_iff] $(loc)?)
local macro "supp_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, mem_support_bind_iff, $xs,*] $(loc)?)

section HooksPRNGBucketEval

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
local notation "Sev" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
variable {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "OOev" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local notation "IIev" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

local notation "pbHsTyEv" => @prngBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbVpTyEv" => @prngVpTy KC Γ CCoins T I KR RSt K SS RS M E

local notation "splitPaperC" =>
  hooksPRNGBucketSplitPaperC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
    (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)

@[expose] def initPRNGBucketRaw [DecidableEq I] [SampleableType KC] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) (b : Bool) :
    PRFPRNG.AdversaryComp RSt I K
      (EState (VP Γ T (Option RSt) SS RS) M (Header T × E) (PRNGBucketState T RSt K I)) := do
  let kc ← sampleT KC
  let (step, h₀) ← (rootPRNGBucketHybrid prng Δbucket tL par t 0 false lam none).run {}
  match step with
  | none =>
    let (vA, vB) := abortedParties (T := T) (RSt := RSt) (SS := SS) (RS := RS)
      (cka.initA kc) (cka.initB kc)
    pure { g := { st := fun | .A => vA | .B => vB, b := b }, h := h₀, abort := true }
  | some (σv, k) =>
    let (vA, vB) := mkParties (T := T) (cka.initA kc) (cka.initB kc) σv
      (fs.initSender k) (fs.initReceiver k)
    pure { g := { st := fun | .A => vA | .B => vB, b := b }, h := h₀, abort := false }

theorem initPRNGBucketHybridEStateC_eval [DecidableEq I] [SampleableType KC] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hPrngUp : prngUp = prng.up) (heqI : eqI = (· == ·))
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hSampKC : sampKC = ($ᵗ KC : ProbComp KC)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (L Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) {Γ'} (bE : Expr OOev Γ' .bool) (ρ : Env Γ') :
    (initPRNGBucketHybridEStateC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L Δbucket tL par t bE).eval ρ =
      esEnc prngVpEnc prngBucketHsEnc <$>
        initPRNGBucketRaw cka prng fs lam Δbucket tL par t (bE.eval ρ) := by
  unfold initPRNGBucketHybridEStateC initPRNGBucketRaw
  rw [eval_bind_ret]
  set ρ₁ := Env.cons (t := (.bool : Ty Sev)) (bE.eval ρ) ρ
  rw [eval_bind, map_bind]
  have hKC : (@Comp.sample _ _ _ OOev IIev _ CKASamp.kc .unit).eval ρ₁ = sampleT KC := by
    simp only [Comp.eval, prngIface, prngSamplers, ckaSamplers, hSampKC, sampleT]
    exact liftP_eq_liftM IIev (fun _ => rfl) ($ᵗ KC)
  rw [hKC]
  refine bind_congr fun kc => ?_
  set ρ₂ := Env.cons (t := (.base .kc : Ty Sev)) kc ρ₁
  rw [eval_bind, map_bind]
  have ⟨hRoot, _⟩ := rootPRNGBucketHybridC_eval
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
    prng hPrngUp heqI hSampK L Δbucket tL par t
    prngBucketHsEmptyE (.nat 0) (.bool false) (Expr.op (O := OOev) CKAOp.lamI .unit) .none ρ₂
    ({} : PRNGBucketState T RSt K I) rfl (Nat.zero_le L)
  simp only [Expr.eval] at hRoot
  rw [hRoot, bind_map_left]
  refine bind_congr fun ⟨step, h₀⟩ => ?_
  dsimp only [Prod.map, id_eq]
  set ρ₂p := Env.cons (t := (.prod (.opt (.prod (.opt (.base .sig)) (.base .k))) pbHsTyEv : Ty Sev))
    (step, prngBucketHsEnc h₀) ρ₂
  rcases step with _ | ⟨σv, k⟩
  · simp only [eval_caseOpt, Expr.eval, Expr.v0, map_pure]
    change (Comp.ret _).eval ρ₂p = _; rw [eval_ret]
    set pAB := abortedParties (T := T) (RSt := RSt) (SS := SS) (RS := RS) (cka.initA kc) (cka.initB kc)
    have hAbP' : (abortedPartiesE (Expr.op (O := OOev) CKAOp.ckaInitA .v1)
        (Expr.op (O := OOev) CKAOp.ckaInitB .v1)).eval ρ₂p = (prngVpEnc pAB.1, prngVpEnc pAB.2) := by
      rw [abortedPartiesE_eval]
      simp [ρ₂p, ρ₂, ρ₁, hInitA, hInitB, pAB, Prod.map, Expr.eval, Expr.v1]
    have hGs := cGsInitE_eval prngVpEnc (O' := OOev)
      (.fst (abortedPartiesE (Expr.op (O := OOev) CKAOp.ckaInitA .v1) (Expr.op (O := OOev) CKAOp.ckaInitB .v1)))
      (.snd (abortedPartiesE (Expr.op (O := OOev) CKAOp.ckaInitA .v1) (Expr.op (O := OOev) CKAOp.ckaInitB .v1)))
      .v2 ρ₂p pAB.1 pAB.2 (by simp [Expr.eval, hAbP']) (by simp [Expr.eval, hAbP'])
    simp only [esMk, pair_eval, hGs]; rfl
  · simp only [eval_caseOpt, Expr.eval, Expr.v0, map_pure]
    set ρ₃ := Env.cons (t := (.prod (.opt (.base .sig)) (.base .k) : Ty Sev)) (σv, k) ρ₂p
    change (Comp.ret _).eval ρ₃ = _; rw [eval_ret]
    set pAB := mkParties (T := T) (cka.initA kc) (cka.initB kc) σv (fs.initSender k) (fs.initReceiver k)
    have hMkP' : (mkPartiesE (O' := OOev) (Expr.op (O := OOev) CKAOp.ckaInitA .v2)
        (Expr.op (O := OOev) CKAOp.ckaInitB .v2) (.fst .v0)
        (Expr.op (O := OOev) CKAOp.fsInitSender (.snd .v0))
        (Expr.op (O := OOev) CKAOp.fsInitReceiver (.snd .v0))).eval ρ₃ =
        (prngVpEnc pAB.1, prngVpEnc pAB.2) := by
      rw [mkPartiesE_eval]
      simp [ρ₃, ρ₂p, ρ₂, ρ₁, hInitA, hInitB, hFsInitS, hFsInitR, pAB, Prod.map, Expr.eval, Expr.v0, Expr.v2]
    have hGs := cGsInitE_eval prngVpEnc (O' := OOev)
      (.fst (mkPartiesE (Expr.op (O := OOev) CKAOp.ckaInitA .v2) (Expr.op (O := OOev) CKAOp.ckaInitB .v2)
        (.fst .v0) (Expr.op (O := OOev) CKAOp.fsInitSender (.snd .v0))
        (Expr.op (O := OOev) CKAOp.fsInitReceiver (.snd .v0))))
      (.snd (mkPartiesE (Expr.op (O := OOev) CKAOp.ckaInitA .v2) (Expr.op (O := OOev) CKAOp.ckaInitB .v2)
        (.fst .v0) (Expr.op (O := OOev) CKAOp.fsInitSender (.snd .v0))
        (Expr.op (O := OOev) CKAOp.fsInitReceiver (.snd .v0))))
      .v3 ρ₃ pAB.1 pAB.2 (by simp [Expr.eval, hMkP']) (by simp [Expr.eval, hMkP'])
    dsimp only [Expr.v0] at hGs
    simp only [esMk, pair_eval, hGs]; rfl

private theorem simulateQ_liftM_unif_bucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {St α : Type}
    (impl : QueryImpl tspec (StateT St ProbComp)) (mx : ProbComp α) :
    simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
      (liftM mx : TComp tspec α) = StateT.lift mx := by
  ext st
  change (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
    (liftM mx : TComp tspec α)).run st = (mx >>= fun a => pure (a, st))
  rw [← liftComp_eq_liftM]
  induction mx using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t r ih =>
    rw [liftComp_bind, liftComp_liftM_query]
    have hq : (liftM (OracleSpec.query t) : TComp tspec _) =
        (liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl t)) : TComp tspec _) := rfl
    have hrun : ((liftM ((QueryImpl.liftTarget (StateT St ProbComp)
        (QueryImpl.ofLift unifSpec ProbComp) + impl) (.inl t)) : StateT St ProbComp (unifSpec.Range t))).run st =
        ((liftM (OracleSpec.query t) : ProbComp _) >>= fun u => pure (u, st)) := rfl
    rw [hq, simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind]
    rw [hrun]; run_simp [ih]

theorem simulateQ_sampleT_run_bucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {St α : Type}
    [SampleableType α] (impl : QueryImpl tspec (StateT St ProbComp)) (st : St) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
      (sampleT α)).run st = (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) := by
  unfold sampleT; rw [simulateQ_liftM_unif_bucket]; rfl

theorem rootPRNGBucketHybrid_zero_support_some
    [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR RSt I K) (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) (lam : I)
    (kr : KR) (b_prng : Bool) (step : Option (Option RSt × K))
    (h₀ : PRNGBucketState T RSt K I) (sp : PRFPRNG.GameState RSt I K)
    (hmem : ((step, h₀), sp) ∈ support
      ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (PRFPRNG.GameState RSt I K) ProbComp) +
          PRFPRNG.oracleImpl prng)
        ((rootPRNGBucketHybrid (T := T) prng Δbucket tL par t 0 false lam none).run {})).run
        { σ := prng.init kr, b := b_prng })) :
    ∃ σv k, step = some (σv, k) := by
  unfold rootPRNGBucketHybrid liftPBucket lookupPRNGBucketF at hmem
  run_simp at hmem
  have h0_lt : ¬(t < 0) := by omega
  have h0_pl : (false || ({} : PRNGBucketState T RSt K I).corrRoot.isSome) = false := rfl
  simp only [h0_lt, h0_pl, Bool.false_eq_true, ↓reduceIte] at hmem
  by_cases hts : t = 0
  · subst hts
    have hnoTH : (tL.isSome && decide (0 = healEpoch tL)) = false := by cases tL <;> simp [healEpoch]
    simp only [↓reduceIte, hnoTH, Bool.false_eq_true] at hmem
    cases hIn : inStage2BucketGen Δbucket tL par 0
    · simp only [hIn, Bool.false_eq_true, ↓reduceIte] at hmem
      simp [PRFPRNG.processQuery, PRFPRNG.corrQuery, PRFPRNG.oracleImpl, PRFPRNG.processImpl,
        PRFPRNG.corrImpl, PRFPRNG.samIfNec, StateT.run_bind, StateT.run_pure, StateT.run_lift,
        StateT.run_get, StateT.run_set, simulateQ_bind, simulateQ_query, simulateQ_pure,
        map_eq_bind_pure_comp, bind_assoc] at hmem
      rcases hmem with ⟨⟨rfl, _⟩, _⟩; exact ⟨_, _, rfl⟩
    · simp only [hIn, ↓reduceIte] at hmem
      cases b_prng <;>
      · simp [PRFPRNG.challPrfQuery, PRFPRNG.oracleImpl, PRFPRNG.challPrfImpl, List.lookup,
          StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_set, StateT.run_lift,
          StateT.run_modify, StateT.run_monadLift, monadLift_self, simulateQ_bind,
          simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp, bind_assoc] at hmem
        try (rcases hmem with ⟨⟨rfl, _⟩, _⟩; exact ⟨_, _, rfl⟩)
        try (rcases hmem with ⟨_, ⟨rfl, _⟩, _⟩; exact ⟨_, _, rfl⟩)
  · simp only [Ne.symm hts, ↓reduceIte] at hmem
    rcases tL with _ | l
    · simp only [show ¬(0 < healEpoch none) from by simp [healEpoch],
        Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hmem
      cases hIn : inStage2BucketGen Δbucket none par 0 <;>
      · simp only [hIn, Bool.false_eq_true, ↓reduceIte] at hmem
        simp [PRFPRNG.processQuery, PRFPRNG.oracleImpl, PRFPRNG.processImpl, PRFPRNG.samIfNec,
          List.lookup, StateT.run_bind, StateT.run_pure, StateT.run_lift, StateT.run_get,
          StateT.run_set, StateT.run_modify, simulateQ_bind, simulateQ_query, simulateQ_pure,
          map_eq_bind_pure_comp, bind_assoc] at hmem
        try (rcases hmem with ⟨⟨rfl, _⟩, _⟩; exact ⟨_, _, rfl⟩)
        try (rcases hmem with ⟨_, ⟨rfl, _⟩, _⟩; exact ⟨_, _, rfl⟩)
    · simp only [show 0 < healEpoch (some l) from by simp [healEpoch]] at hmem
      simp [PRFPRNG.processQuery, PRFPRNG.corrQuery, PRFPRNG.oracleImpl, PRFPRNG.processImpl,
        PRFPRNG.corrImpl, PRFPRNG.samIfNec, StateT.run_bind, StateT.run_pure, StateT.run_lift,
        StateT.run_get, StateT.run_set, simulateQ_bind, simulateQ_query, simulateQ_pure,
        map_eq_bind_pure_comp, bind_assoc] at hmem
      rcases hmem with ⟨⟨rfl, _⟩, _⟩; exact ⟨_, _, rfl⟩

theorem initPRNGBucketRaw_inv [DecidableEq I] [SampleableType KC] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) (b : Bool)
    {L B qAdv : ℕ} (hqB : qAdv ≤ B) (hB1 : B + 1 ≤ L) (hBB : B * B ≤ L * L) :
    ∀ es₀ ∈ support (initPRNGBucketRaw cka prng fs lam Δbucket tL par t b),
      SMEngineInv L B qAdv es₀.g ∧ es₀.g.b = b ∧ (∀ τ, (es₀.h.fTable τ).length + qAdv ≤ L) := by
  intro es₀ hmem
  unfold initPRNGBucketRaw at hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨kc, _, hmem⟩ := hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨⟨step, h₀⟩, hroot, hmem⟩ := hmem
  dsimp only at hmem
  have hLen := (rootPRNGBucketHybrid_fTable_len (T := T) prng Δbucket tL par t 0 false lam none {}
    (step, h₀) hroot).1
  rcases step with _ | ⟨σv, k⟩ <;>
  · supp_simp at hmem; subst hmem
    refine ⟨?_, rfl, fun τ => by have h0 := hLen τ; simp at h0; dsimp only; omega⟩
    first | exact (SMEngineInv.aborted b hB1 hBB).mono hqB
          | exact (SMEngineInv.init _ b hB1 hBB).mono hqB

theorem initPRNGBucketRaw_vrInv [DecidableEq I] [SampleableType KC] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) (b : Bool)
    {VROkStep : ℕ → RS → Prop} {B qAdv : ℕ}
    (hInitR : ∀ k, VROkStep (B - qAdv) (fs.initReceiver k)) :
    ∀ es₀ ∈ support (initPRNGBucketRaw cka prng fs lam Δbucket tL par t b),
      SMVRInv VROkStep B qAdv es₀.g := by
  intro es₀ hmem P τ v hv
  unfold initPRNGBucketRaw at hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨kc, _, hmem⟩ := hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨⟨step, h₀⟩, _, hmem⟩ := hmem
  rcases step with _ | ⟨σv, k⟩
  · supp_simp at hmem; subst hmem
    cases P <;> simp [abortedParties] at hv
  · supp_simp at hmem; subst hmem
    cases P <;> simp only [mkParties] at hv
    · split_ifs at hv; cases hv; exact hInitR _
    · cases hv

@[expose] def prngBucketHBoundedStep (L m : ℕ) (h : PRNGBucketState T RSt K I) : Prop :=
  ∀ τ, (h.fTable τ).length + m ≤ L

theorem prngBucketHBoundedStep_mono {L m₁ m₂ : ℕ} {h : PRNGBucketState T RSt K I}
    (hm : m₁ ≤ m₂) (hHB : prngBucketHBoundedStep L m₂ h) : prngBucketHBoundedStep L m₁ h :=
  fun τ => Nat.le_trans (Nat.add_le_add_left hm _) (hHB τ)

@[expose] def hooksPRNGBucketSplitGen [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δbucket qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) :
    Hooks (PRFPRNG.spec RSt I K) (PRNGBucketState T RSt K I)
      Γ T RSt SS RS M E CCoins Γ (Option RSt) SS RS :=
  if gMain then hooksPRNGBucketMainGen cka prng fs Δbucket qep tL par t0
  else hooksPRNGBucketForgedHdrGen cka prng fs Δbucket qep tL par t0

theorem isHonestHdrPRNGBucketE_eval [DecidableEq T] (heqT : eqT = (· == ·))
    {Γ'} (hE : Expr OOev Γ' pbHsTyEv) (hdrE : Expr OOev Γ' (.prod .nat (.opt (.base .t))))
    (ρ : Env Γ') (h : PRNGBucketState T RSt K I) (hdr : Header T)
    (hh : hE.eval ρ = prngBucketHsEnc h) (hhdr : hdrE.eval ρ = hdr) :
    (isHonestHdrPRNGBucketE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) hE hdrE).eval ρ =
      isHonestHdrPRNGBucket h hdr := by
  unfold isHonestHdrPRNGBucketE isHonestHdrPRNGBucket
  simp only [Expr.eval, hh, prngBucketHsCache, prngBucketHsEnc, heqT,
    Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, BEq.beq]
  rw [hhdr]; rcases hdr with ⟨tHdr, _ | tn0⟩ <;> rcases h.cache tHdr with _ | ⟨Tc, σc, kVal⟩ <;> rfl

private theorem prngBucketStartRecvMainC_eval [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (hRecv : ckaReceive = cka.receive) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (heqT : eqT = (· == ·)) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {Γ'} (hE : Expr OOev Γ' pbHsTyEv) (ctxE : Expr OOev Γ' (cGsTy pbVpTyEv))
    (pE : Expr OOev Γ' .bool) (tE : Expr OOev Γ' .nat) (γE : Expr OOev Γ' (.base .γ))
    (σvE : Expr OOev Γ' (.opt (.base .sig))) (tnE : Expr OOev Γ' (.base .t)) (ρ : Env Γ')
    (h : PRNGBucketState T RSt K I) (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party)
    (hh : hE.eval ρ = prngBucketHsEnc h) :
    (prngBucketStartRecvMainC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) Δbucket qep tL par hE ctxE pE tE γE σvE tnE).eval ρ =
      Prod.map id prngBucketHsEnc <$>
        ((hooksPRNGBucketMainGen cka prng fs Δbucket qep tL par t).startRecv ctx P
          (tE.eval ρ) (γE.eval ρ) (σvE.eval ρ) (tnE.eval ρ)).run h := by
  set t0 := tE.eval ρ; set γ0 := γE.eval ρ; set tn0 := tnE.eval ρ
  unfold prngBucketStartRecvMainC hooksPRNGBucketMainGen; dsimp only
  run_simp; rw [eval_bind_ret]
  have h0 : (Expr.pair hE (.pair tE (.pair γE tnE))).eval ρ = (prngBucketHsEnc h, t0, γ0, tn0) := by
    simp [Expr.eval, hh, t0, γ0, tn0]
  rw [h0]; clear h0
  set ρ₁ := Env.cons (t := (.prod pbHsTyEv (.prod .nat (.prod (.base .γ) (.base .t))) : Ty Sev))
    (prngBucketHsEnc h, t0, γ0, tn0) ρ
  rw [eval_caseOpt]
  have hHonest : (Expr.caseOpt (.tget (prngBucketHsCache (.fst (Expr.v0 (O := OOev)))) (.fst (.snd .v0))) .none
      (.ite (Expr.op (O := OOev) CKAOp.eqT (.pair (.fst .v0) (.snd (.snd (.snd .v1)))))
        (.some (.snd .v0)) .none)).eval ρ₁ =
      (match h.cache t0 with
        | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none | none => none) := by
    simp only [ρ₁, prngBucketHsCache, prngBucketHsEnc, heqT, Expr.eval,
      Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, BEq.beq]
    rcases h.cache t0 with _ | ⟨tCached, σc, kVal⟩
    · rfl
    · by_cases hEq : tCached = tn0 <;> simp [hEq]
  rw [hHonest]; clear hHonest
  have hCond : (Expr.and (.and (.not (.lt (.nat (qep + 1)) (.fst (.snd (Expr.v0 (O := OOev))))))
      (validGuessBucketParPaperE Δbucket tL par (.fst (.snd .v0))))
      (.and (.bool tL.isSome) (.eqN (.fst (.snd .v0)) (.nat (healEpoch tL))))).eval ρ₁ =
      (!(decide (qep + 1 < t0)) && inStage2BucketGen Δbucket tL par t0 && (tL.isSome && decide (t0 = healEpoch tL))) := by
    simp [ρ₁, inStage2BucketGen, validGuessBucketParPaperE_eval, Expr.eval, Expr.v0]
  set cnd := !(decide (qep + 1 < t0)) && inStage2BucketGen Δbucket tL par t0 && (tL.isSome && decide (t0 = healEpoch tL))
  rcases hCache : h.cache t0 with _ | ⟨tCached, σc, kVal⟩
  · dsimp only; rw [eval_ite, hCond]; cases cnd <;> simp [ρ₁, Expr.eval, Expr.v0, StateT.run_pure]
  · by_cases hEq : tCached = tn0
    · simp only [hEq, ↓reduceIte]
      set ρ₂ := Env.cons (t := (.prod (.opt (.base .sig)) (.base .k) : Ty Sev)) (σc, kVal) ρ₁
      have hResC : (resolveCorrRootE (O := OOev) (.fst .v1) (.fst (.snd .v1)) (.fst .v0)).eval ρ₂ =
          resolveCorrRoot h t0 σc := resolveCorrRootE_eval _ _ _ ρ₂ h rfl
      change (Comp.ret _).eval ρ₂ = _
      rw [eval_ret, pair_eval, some_eval, some_eval, pair_eval, pair_eval, hResC]
      simp [ρ₂, ρ₁, hRecv, hFsInitR, Expr.eval, Expr.v0, Expr.v1, StateT.run_pure]
    · simp only [hEq, ↓reduceIte]; rw [eval_ite, hCond]
      cases cnd <;> simp [ρ₁, Expr.eval, Expr.v0, StateT.run_pure]

private theorem hooksPRNGBucketMainGen_startRecv_props [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {VROk : RS → Prop} (hInitR : ∀ k, VROk (fs.initReceiver k))
    (ctx : Ctx Γ T (Option RSt) SS RS M E) (P : Party)
    (t0 : ℕ) (γ0 : Γ) (σv0 : Option RSt) (tn0 : T) (h : PRNGBucketState T RSt K I) :
    ∀ res ∈ support (((hooksPRNGBucketMainGen cka prng fs Δbucket qep tL par t).startRecv
        ctx P t0 γ0 σv0 tn0).run h),
      (∀ τ, (res.2.fTable τ).length ≤ (h.fTable τ).length + 1) ∧
      (∀ γ' σ' rs, res.1 = some (some (γ', σ', rs)) → VROk rs) := by
  intro res hmem
  dsimp only [hooksPRNGBucketMainGen] at hmem
  run_simp at hmem
  rcases hCache : h.cache t0 with _ | ⟨tCached, σc, kVal⟩ <;> simp only [hCache] at hmem
  · split_ifs at hmem <;>
    · supp_simp at hmem
      subst hmem; exact ⟨fun _ => Nat.le_add_right _ _, fun _ _ _ hst => by simp at hst⟩
  · by_cases hEq : tCached = tn0 <;> simp only [hEq, ↓reduceIte] at hmem
    · supp_simp at hmem
      subst hmem; exact ⟨fun _ => Nat.le_add_right _ _, fun _ _ _ hst => by cases hst; exact hInitR _⟩
    · split_ifs at hmem <;>
      · supp_simp at hmem
        subst hmem; exact ⟨fun _ => Nat.le_add_right _ _, fun _ _ _ hst => by simp at hst⟩

private theorem prngBucketRevealForgedHdrC_eval [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {Γ'} (hE : Expr OOev Γ' pbHsTyEv) (ctxE : Expr OOev Γ' (cGsTy pbVpTyEv))
    (pE : Expr OOev Γ' .bool) (vpE : Expr OOev Γ' pbVpTyEv) (ρ : Env Γ')
    (h : PRNGBucketState T RSt K I) (ctx : Ctx Γ T (Option RSt) SS RS M E)
    (P : Party) (vp : VP Γ T (Option RSt) SS RS)
    (hh : hE.eval ρ = prngBucketHsEnc h) (hctx : ctxE.eval ρ = cGsEnc prngVpEnc ctx)
    (hvp : vpE.eval ρ = prngVpEnc vp) :
    (prngBucketRevealForgedHdrC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
        (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) tL hE ctxE pE vpE).eval ρ =
      Prod.map (Option.map ckaPsEnc) prngBucketHsEnc <$>
        ((hooksPRNGBucketForgedHdrGen cka prng fs Δbucket qep tL par t).reveal ctx P vp).run h := by
  unfold prngBucketRevealForgedHdrC hooksPRNGBucketForgedHdrGen; dsimp only
  rw [eval_bind_ret]
  have h0 : (Expr.pair hE (.pair ctxE vpE)).eval ρ =
      (prngBucketHsEnc h, cGsEnc prngVpEnc ctx, prngVpEnc vp) := by simp [Expr.eval, hh, hctx, hvp]
  rw [h0]; clear h0
  set ρ₁ := Env.cons (t := (.prod pbHsTyEv (.prod (cGsTy pbVpTyEv) pbVpTyEv) : Ty Sev))
    (prngBucketHsEnc h, cGsEnc prngVpEnc ctx, prngVpEnc vp) ρ
  have hMax : (maxN (O' := OOev) (.fst (cGsEpoch (.fst (.snd .v0))))
      (.snd (cGsEpoch (.fst (.snd .v0))))).eval ρ₁ = max (ctx.epoch .A) (ctx.epoch .B) := by
    rw [Nat.max_def]; simp only [ρ₁, maxN, leN, cGsEpoch, cGsEnc, Expr.eval, Expr.v0]
    by_cases hlt : ctx.epoch .B < ctx.epoch .A <;> simp [hlt]
  have hCond : (orE (O' := OOev) (.not (.lt (vpTcurNat (.snd (.snd .v0))) (.nat (healEpoch tL))))
      (.not (.lt (maxN (.fst (cGsEpoch (.fst (.snd .v0))))
        (.snd (cGsEpoch (.fst (.snd .v0))))) (.nat (healEpoch tL))))).eval ρ₁ =
      (!decide (vp.tcur < healEpoch tL) || !decide (max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL)) := by
    rw [orE_eval]; simp [Expr.eval, show (vpTcurNat (O' := OOev) (.snd (.snd .v0))).eval ρ₁ = vp.tcur from rfl, hMax]
  rw [eval_ite, hCond]
  set badB := !decide (vp.tcur < healEpoch tL) || !decide (max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL)
  change (if badB = true then _ else _) =
    Prod.map (Option.map ckaPsEnc) prngBucketHsEnc <$> StateT.run (if badB = true then _ else _) h
  cases badB
  · simp only [Bool.false_eq_true, ↓reduceIte, eval_caseOpt]
    rw [show (vpRoot (O' := OOev) (.snd (.snd .v0))).eval ρ₁ = vp.root from rfl]
    rcases vp.root with _ | σ
    · simp [eval_ret, StateT.run_pure, ρ₁, Expr.eval, Expr.v0]
    · set ρ₂ := Env.cons (t := (.base .sig : Ty Sev)) σ ρ₁
      change (Comp.ret _).eval ρ₂ = _
      have hReal := realPartyE_eval (O' := OOev) (.snd (.snd .v1)) (vpΓ (.snd (.snd .v1))) .v0
        (vpVS (.snd (.snd .v1))) (vpVR (.snd (.snd .v1))) ρ₂ vp rfl
      rw [eval_ret, pair_eval, some_eval, hReal,
        show (vpΓ (O' := OOev) (.snd (.snd .v1))).eval ρ₂ = vp.γ from rfl,
        show (vpVS (O' := OOev) (.snd (.snd .v1))).eval ρ₂ = vp.vS from rfl,
        show (vpVR (O' := OOev) (.snd (.snd .v1))).eval ρ₂ = vp.vR from rfl]
      simp [StateT.run_pure, ρ₂, ρ₁, Expr.eval, Expr.v0, Expr.v1]
  · simp [eval_ret, StateT.run_pure, ρ₁, Expr.eval, Expr.v0]

theorem hooksPRNGBucketSplitPaperC_agrees_vr [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B Δbucket qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
    {m : ℕ} {VROk : RS → Prop}
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hInitR : ∀ k, VROk (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m', VROk rs → fs.receive rs hdr e = some (rs', i, m') → i ≤ B) :
    HooksCAgrees (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      prngBucketHsEnc (prngBucketHBoundedStep L (m + 1))
      (HBoundedPost := prngBucketHBoundedStep L m) (VROk := VROk)
      (hooksPRNGBucketSplitPaperC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B Δbucket qep tL par gMain t0)
      (hooksPRNGBucketSplitGen cka prng fs Δbucket qep tL par gMain t0) := by
  have hBase := hooksPRNGBucketParPaperC_agrees_vr
    (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (prngInit := prngInit)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampI := sampI)
    cka prng fs L B Δbucket qep tL par t0 (m := m) (VROk := VROk)
    hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv heqT heqI hSampCCoins hSampK hInitR hFsB
  cases gMain
  · exact { hBase with
      reveal_eval := fun hE ctxE pE vpE ρ h ctx P vp _ hh hctx _ hvp =>
        prngBucketRevealForgedHdrC_eval cka prng fs Δbucket qep tL par t0
          hE ctxE pE vpE ρ h ctx P vp hh hctx hvp }
  · exact { hBase with
      startRecv_eval := fun hE ctxE pE tE γE σE tnE ρ h ctx P _ hh _ _ =>
        prngBucketStartRecvMainC_eval cka prng fs hRecv hFsInitR heqT
          Δbucket qep tL par t0 hE ctxE pE tE γE σE tnE ρ h ctx P hh
      startRecv_bounded := fun ctx P t1 γ1 σ1 tn1 h hHB res hmem τ => by
        have := (hooksPRNGBucketMainGen_startRecv_props cka prng fs Δbucket qep tL par t0 hInitR
          ctx P t1 γ1 σ1 tn1 h res hmem).1 τ
        have := hHB τ; omega
      startRecv_vrOk := fun ctx P t1 γ1 σ1 tn1 h _ res hmem =>
        (hooksPRNGBucketMainGen_startRecv_props cka prng fs Δbucket qep tL par t0 hInitR
          ctx P t1 γ1 σ1 tn1 h res hmem).2 }

theorem hooksPRNGBucketSplit_vrInv [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
    {VROkStep : ℕ → RS → Prop}
    (hVRHk : HooksVRInv VROkStep (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t0))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k)) :
    HooksVRInv VROkStep (hooksPRNGBucketSplitGen cka prng fs (3 + Δcka) qep tL par gMain t0) where
  mono := hVRHk.mono
  startRecv_step := by
    cases gMain
    · exact hVRHk.startRecv_step
    · intro ctx P t1 γ1 σ1 tn1 h res hmem
      exact (hooksPRNGBucketMainGen_startRecv_props cka prng fs (3 + Δcka) qep tL par t0
        hInitR ctx P t1 γ1 σ1 tn1 h res hmem).2
  fsRecv_step := by cases gMain <;> exact hVRHk.fsRecv_step
  commit_vR := by cases gMain <;> exact hVRHk.commit_vR

theorem implEDFBucketRawChoice_bounded_of_hooks (paper : Bool)
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (L Δ qep maxSkip : ℕ) (cfg : Config M) {m : ℕ} {VROk : RS → Prop}
    {hkC : HooksC OOev IIev (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) pbHsTyEv}
    {hk : Hooks (PRFPRNG.spec RSt I K) (PRNGBucketState T RSt K I)
      Γ T RSt SS RS M E CCoins Γ (Option RSt) SS RS}
    (hHk : HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep L (m + 1))
      (HBoundedPost := prngBucketHBoundedStep L m) (VROk := VROk) hkC hk)
    (hFsSend : ∀ ctx P t0 v hdr m0 pair h res, res ∈ support ((hk.fsSend ctx P t0 v hdr m0 pair).run h) → res.2 = h)
    (hCommit : ∀ s P old new pos es, (commitE hk s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hRevFT : ∀ g P h rev h₁, (rev, h₁) ∈ support ((hk.reveal g P (g.st P)).run h) → h₁.fTable = h.fTable)
    (q : (CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γ T (Option RSt) SS RS) M (Header T × E) (PRNGBucketState T RSt K I))
    (hHB : prngBucketHBoundedStep L (m + 1) es.h) :
    ∀ res ∈ support (((if paper then implEDFPaperBucketRaw hk Δ qep maxSkip cfg (.inr q)
        else implEDFBucketRaw hk Δ qep maxSkip cfg (.inr q))).run es),
      prngBucketHBoundedStep L m res.2.h := by
  have hMono := prngBucketHBoundedStep_mono (Nat.le_succ m) hHB
  intro res hmem
  rcases q with ((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · cases paper <;>
    · change res ∈ support ((transmitEBucket hk Δ qep (P, msg, r)).run es) at hmem
      unfold transmitEBucket abortE at hmem; run_simp at hmem
      split_ifs at hmem
      · supp_simp at hmem; subst hmem; exact hMono
      · rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
        · supp_simp [hep] at hmem; subst hmem; exact hMono
        · simp only [hep, run_liftH_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨vsRes, h₁⟩, hvs, hmem⟩ := hmem
          have hHB₁ : prngBucketHBoundedStep L m h₁ := by
            rw [vSend_eq_bind, StateT.run_bind, mem_support_bind_iff] at hvs
            obtain ⟨⟨s₁?, h0⟩, hstep1, hvs⟩ := hvs
            have h0B := vSendStep1_bounded prngBucketHsEnc _ _ _ hHk s₁ P (s₁.st P) r es.h hHB (s₁?, h0) hstep1
            rcases s₁? with _ | s₁'
            · supp_simp at hvs; cases hvs; exact h0B
            · cases hvs' : s₁'.vS with
              | none => supp_simp [hvs'] at hvs; cases hvs; exact h0B
              | some v =>
                supp_simp [hvs'] at hvs
                obtain ⟨⟨fsRes, h2⟩, hfs, hvs⟩ := hvs
                have hh2 := hFsSend s₁ P s₁'.tcur v ⟨s₁'.tcur, s₁'.curCkaMsg⟩ msg none h0 (fsRes, h2) hfs
                rcases fsRes with _ | ⟨v', e⟩ <;>
                · supp_simp at hvs
                  cases hvs; exact (show h₁ = h0 from hh2) ▸ h0B
          rcases vsRes with _ | ⟨st', ct⟩ <;>
          · supp_simp at hmem; subst hmem; exact hHB₁
  · cases paper <;>
    · change res ∈ support ((challEBucket (P, m₀, m₁, r)).run es) at hmem
      supp_simp [challEBucket] at hmem; subst hmem; exact hMono
  · cases paper <;>
    · change res ∈ support ((deliverE hk maxSkip cfg (P, c)).run es) at hmem
      unfold deliverE abortE at hmem; run_simp at hmem
      split_ifs at hmem
      · supp_simp at hmem; subst hmem; exact hMono
      · rcases hin : es.g.inTransit P.other c with _ | r
        · supp_simp [hin] at hmem; subst hmem; exact hMono
        · simp only [hin, run_liftH_bind, mem_support_bind_iff] at hmem
          obtain ⟨⟨vrRes, h₁⟩, hvr, hmem⟩ := hmem
          have hHB₁ := vRecv_bounded prngBucketHsEnc _ _ _ hHk es.g P (es.g.st P) c (some r) es.h hHB (vrRes, h₁) hvr
          rcases vrRes with _ | _ | ⟨st', t', i', m'⟩ <;> dsimp only at hmem
          · supp_simp at hmem; subst hmem; exact hHB₁
          · split_ifs at hmem <;>
            · supp_simp at hmem; subst hmem; exact hHB₁
          · supp_simp [hCommit] at hmem; subst hmem; exact hHB₁
  · cases paper <;>
    · change res ∈ support ((injectE hk Δ qep cfg (P, c)).run es) at hmem
      unfold injectE abortE at hmem; run_simp at hmem
      split_ifs at hmem
      · supp_simp at hmem; subst hmem; exact hMono
      · simp only [run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨vrRes, h₁⟩, hvr, hmem⟩ := hmem
        have hHB₁ := vRecv_bounded prngBucketHsEnc _ _ _ hHk es.g P (es.g.st P) c none es.h hHB (vrRes, h₁) hvr
        rcases vrRes with _ | _ | ⟨st', t', i', m'⟩ <;> dsimp only at hmem
        · supp_simp at hmem; subst hmem; exact hHB₁
        · supp_simp at hmem; subst hmem; exact hHB₁
        · split_ifs at hmem <;>
          · supp_simp [hCommit] at hmem; subst hmem; exact hHB₁
  · cases paper <;>
    · first
        | (change res ∈ support ((corrEBucket hk P).run es) at hmem; unfold corrEBucket abortE at hmem)
        | (change res ∈ support ((corrEPaperBucket hk P).run es) at hmem; unfold corrEPaperBucket abortE at hmem)
      run_simp at hmem
      split_ifs at hmem
      · supp_simp at hmem; subst hmem; exact hMono
      · simp only [run_liftH_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨revRes, h₁⟩, hrev, hmem⟩ := hmem
        have hMono1 : prngBucketHBoundedStep L m h₁ := fun τ => by
          simpa only [prngBucketHBoundedStep, hRevFT es.g P es.h revRes h₁ hrev] using hMono τ
        rcases revRes with _ | stOut <;>
        · supp_simp at hmem; subst hmem; exact hMono1
  · cases paper <;>
    · change res ∈ support ((deliverForgeE hk Δ qep cfg (P, c, c')).run es) at hmem
      unfold deliverForgeE abortE at hmem; run_simp at hmem
      split_ifs at hmem
      · supp_simp at hmem; subst hmem; exact hMono
      · rcases hin : es.g.inTransit P.other c with _ | r
        · supp_simp [hin] at hmem; subst hmem; exact hMono
        · simp only [hin] at hmem; split_ifs at hmem
          · supp_simp at hmem; subst hmem; exact hMono
          · simp only [run_liftH_bind, mem_support_bind_iff] at hmem
            obtain ⟨⟨vrRes, h₁⟩, hvr, hmem⟩ := hmem
            have hHB₁ := vRecv_bounded prngBucketHsEnc _ _ _ hHk es.g P (es.g.st P) c' none es.h hHB (vrRes, h₁) hvr
            rcases vrRes with _ | _ | ⟨st', t', i', m'⟩ <;> dsimp only at hmem
            · supp_simp at hmem; subst hmem; exact hHB₁
            · supp_simp at hmem; subst hmem; exact hHB₁
            · split_ifs at hmem <;>
              · supp_simp [hCommit] at hmem; subst hmem; exact hHB₁

theorem implEDFPaperBucketRaw_split_bounded
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B Δ Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) (cfg : Config M)
    {m : ℕ} {VROk : RS → Prop}
    (hHk : HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep L (m + 1))
      (HBoundedPost := prngBucketHBoundedStep L m) (VROk := VROk)
      (splitPaperC L B Δbucket qep tL par gMain t0)
      (hooksPRNGBucketSplitGen cka prng fs Δbucket qep tL par gMain t0))
    (q : (CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γ T (Option RSt) SS RS) M (Header T × E) (PRNGBucketState T RSt K I))
    (hHB : prngBucketHBoundedStep L (m + 1) es.h) :
    ∀ res ∈ support ((implEDFPaperBucketRaw
        (hooksPRNGBucketSplitGen cka prng fs Δbucket qep tL par gMain t0) Δ qep maxSkip cfg (.inr q)).run es),
      prngBucketHBoundedStep L m res.2.h :=
  implEDFBucketRawChoice_bounded_of_hooks true L Δ qep maxSkip cfg hHk
    (fun _ _ _ _ _ _ _ _ _ hmem => by
      cases gMain <;>
      · simp [hooksPRNGBucketSplitGen, hooksPRNGBucketMainGen, hooksPRNGBucketForgedHdrGen,
          hooksPRNGBucketHybridGen] at hmem
        exact congrArg Prod.snd hmem)
    (fun _ _ _ _ _ _ => by
      cases gMain <;> simp [hooksPRNGBucketSplitGen, commitE, hooksPRNGBucketMainGen,
        hooksPRNGBucketForgedHdrGen, hooksPRNGBucketHybridGen])
    (fun g P h rev h₁ hrev => by
      cases gMain
      · simp only [hooksPRNGBucketSplitGen, Bool.false_eq_true, ↓reduceIte,
          hooksPRNGBucketForgedHdrGen] at hrev
        split_ifs at hrev
        · supp_simp at hrev; cases hrev; rfl
        · rcases hrt : (g.st P).root with _ | σ <;>
            supp_simp [hrt] at hrev <;>
            cases hrev <;> rfl
      · exact hooksPRNGBucketHybridGen_reveal_fTable_eq cka prng fs Δbucket qep tL par t0 g P h hrev)
    q es hHB

end HooksPRNGBucketEval

end

end Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGSplitEvalHooks
