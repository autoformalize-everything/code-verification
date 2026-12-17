/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.OracleComp.EvalDist.Measure

/-!
# Shared Hop-2a / Hop-2 Base Coupling Engine (`t = healEpoch tL`)

Provides the `HSt`-parametric CKA-to-PRFPRNG base coupling (`BaseStOps`, `SyncBaseGen`,
`BaseHooksSpec`, `vRecv_base_gen`, `leComp_deliverE_base_gen`, `leComp_injectE_base_gen`,
`leComp_corrRaw_base_gen`, `leComp_transmitRaw_base_gen`, and initial sync lemmas) reused by both
`BucketPRNGAuthHop2aStep` (`cka_branch_true_redCKAAuthBucket_le_unsplit`) and
`DeliverForgeBucketPRNGHop2Base`.
-/

namespace Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2aStep

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.SM
  (Config GameState Pos Record RecvResult
   authLosingConditionsAvoided lastLeakGuessAdmissible spec)
open _root_.CryptoGames.SM.Engine
  (VP Ctx HM EState EM Hooks commitE abortE liftH vSend vRecv deliverE injectE)
open _root_.CryptoGames.SM.Construction
  (Header PartyState healEpoch realParty mkParties sampleT
   SchemeAdversary CKAState hooksCKA initCKA Mode liftC cacheC)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (postLeak hooksCKABucket bucketAuthCfg CKABucketEState implCKABucket runCKAAuthBucket
   redCKAAuthBucket PRNGBucketAuthState resolveCorrRoot liftPBucketAuth
   rootPRNGBucketAuthHybrid hooksPRNGBucketAuthHybrid initPRNGBucketAuthHybrid
   PRNGBucketAuthEState implPRNGBucketAuthGen implPRNGBucketAuth
   runPRNGAuthBucketHybridGen runPRNGAuthBucketHybrid)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
  (twoLayer_sync_le healEpoch_none_eq healEpoch_some_eq ltOpt_none_eq ltOpt_some_eq
   leak_tL_eq maxOpt_none_eq maxOpt_some_eq afterCorr_epoch_eq
   hooksPRNGBucketAuthHybrid_fsSend hooksPRNGBucketAuthHybrid_fsRecv
   hooksPRNGBucketAuthHybrid_commit postLeak_afterCorr_false_of_lt_tH
   epoch_accept_le_qep max_epoch_le_accept unsplitRedPRNGAuthBucketHybrid initES_PBucket
   postLeak_record postLeak_accept postLeak_epMgmtNew_false
   startSendPBucket_body startSendPBucket_some_eq startSendPBucket_none_eq
   initPRNGBucket_run_none_zero initPRNGBucket_run_some)

section SharedBaseEngine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

open _root_.CryptoGames.SM.Construction.AuthL10
  (Sync cImpl pImpl knownRoot localCKA localCKA_mono eraseSt
   eraseSt_win eraseSt_epoch eraseSt_idx eraseSt_inTransit eraseSt_safeInj
   eraseSt_trivial eraseSt_corrAllowed eraseSt_chall eraseSt_tL eraseSt_authOK
   estate_mk_abort_false trivial_false_of_safeInj party_eq_or_eq_other
   inTransit_some_props sendsIn_of_succ_false max_epoch_update_succ
   epMgmtNew epMgmt_eq_epMgmtNew eraseSt_epMgmtNew epMgmtNew_st epMgmtNew_epoch
   simulateQ_sampleT_run initES_C initSP initSP_zero)
open _root_.CryptoGames.SM.Construction.AuthL11 (LeComp run_liftH)

local macro "run_step" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [-Prod.mk.injEq, StateT.lift, StateT.run_bind, StateT.run_get, StateT.run_set,
    StateT.run_pure, StateT.run_modify, simulateQ_bind, simulateQ_query, simulateQ_pure,
    map_eq_bind_pure_comp, pure_bind, bind_assoc, Bool.false_eq_true, ↓reduceIte, $xs,*])

variable {KC Γ CCoins T I KR Sig K SS RS M E HSt : Type}

local notation "CKAGs" => _root_.CryptoGames.CKA.GameState Γ T
local notation "PRNGGs" => PRFPRNG.GameState Sig I K
local notation "EsC" => EState (VP (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)
local notation:max "EsPGen" hst:max =>
  EState (VP Γ T (Option Sig) SS RS) M (Header T × E) hst

/-! ### 1. Generic State Operations, `SyncBaseGen`, and `BaseHooksSpec` -/

structure BaseStOps (HSt T Sig K I : Type) where
  cache : HSt → ℕ → Option (T × Option Sig × K)
  corrRoot : HSt → Option (ℕ × Sig)
  updCache : HSt → ℕ → Option (T × Option Sig × K) → HSt
  extraInv : HSt → Prop
  cache_updCache : ∀ h e v, cache (updCache h e v) = Function.update (cache h) e v
  corrRoot_updCache : ∀ h e v, corrRoot (updCache h e v) = corrRoot h
  extraInv_updCache : ∀ h e v, extraInv h → extraInv (updCache h e v)

@[expose] def mo0 (tL : Option ℕ) : Mode := ⟨true, tL, healEpoch tL⟩

@[simp] theorem mo0_tL (tL : Option ℕ) : (mo0 tL).tL = tL := rfl
@[simp] theorem mo0_tStar (tL : Option ℕ) : (mo0 tL).tStar = healEpoch tL := rfl
@[simp] theorem mo0_tH (tL : Option ℕ) : (mo0 tL).tH = healEpoch tL := by
  simp [mo0, _root_.CryptoGames.SM.Construction.Mode.tH]

attribute [local simp] healEpoch_none_eq healEpoch_some_eq ltOpt_none_eq ltOpt_some_eq
  leak_tL_eq maxOpt_none_eq maxOpt_some_eq afterCorr_epoch_eq
  hooksPRNGBucketAuthHybrid_fsSend hooksPRNGBucketAuthHybrid_fsRecv
  hooksPRNGBucketAuthHybrid_commit postLeak_record postLeak_accept

theorem knownRoot_mo0 (tL : Option ℕ) (m : ℕ) : knownRoot (mo0 tL) m = true := by
  rcases le_or_gt (healEpoch tL) m with h | h
  · simp [knownRoot, mo0_tStar, h]
  · cases tL with
    | none => simp at h
    | some l =>
      rcases le_or_gt (l + 2) m with h2 | h2 <;> simp [knownRoot, mo0_tL, mo0_tH, h, h2]

theorem localCKA_tH_lt {tL : Option ℕ} {Δcka e : ℕ}
    (hloc : localCKA (mo0 tL) Δcka e = true) : healEpoch tL < e + 1 := by
  simp only [localCKA, mo0_tL, mo0_tH, Bool.or_eq_true, decide_eq_true_eq] at hloc
  rcases hloc with hnone | hge
  · cases tL <;> simp [healEpoch] at hnone ⊢
  · bound_solve

abbrev projPGen (ops : BaseStOps HSt T Sig K I) (esP : EsPGen HSt) :
    _root_.CryptoGames.SM.Construction.AuthL10.EStateP Γ T Sig SS RS M E K :=
  { g := esP.g, h := { cache := ops.cache esP.h }, abort := esP.abort }

theorem esPGen_mk_abort_false {esP : EsPGen HSt} (hab : esP.abort = false) :
    ({ g := esP.g, h := esP.h, abort := false } : EsPGen HSt) = esP := by
  cases esP; dsimp only at hab; subst hab; rfl

theorem accept_update_self {St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (g : GameState St Msg C) (P : Party) (st' : St) (pos : Pos) :
    { g.accept P st' pos with st := Function.update (g.accept P st' pos).st P st' } =
      g.accept P st' pos := by
  cases g; simp [GameState.accept, GameState.delete, Function.update_idem]

structure SyncBaseGen (ops : BaseStOps HSt T Sig K I) (prng : PRFPRNG KR Sig I K)
    (Δcka qep : ℕ) (tL : Option ℕ)
    (esC : EsC) (sc : CKAGs) (esP : EsPGen HSt) (sp : PRNGGs) : Prop where
  sync : Sync prng Δcka (mo0 tL) esC sc (projPGen ops esP) sp
  epoch_le_qep : ∀ P, esC.g.epoch P ≤ qep
  pre_tH : max (esC.g.epoch .A) (esC.g.epoch .B) < healEpoch tL →
    postLeak tL esC.g = false ∧ ops.corrRoot esP.h = none
  extra : ops.extraInv esP.h

abbrev StepRelBaseGen (ops : BaseStOps HSt T Sig K I) (prng : PRFPRNG KR Sig I K)
    (Δcka qep : ℕ) (tL : Option ℕ) {α : Type}
    (x : (α × EsC) × CKAGs) (y : (α × EsPGen HSt) × PRNGGs) : Prop :=
  x.1.2.abort = true ∨ (x.1.1 = y.1.1 ∧ SyncBaseGen ops prng Δcka qep tL x.1.2 x.2 y.1.2 y.2)

theorem SyncBaseGen.root_P_eq {ops : BaseStOps HSt T Sig K I} {prng : PRFPRNG KR Sig I K}
    {Δcka qep : ℕ} {tL : Option ℕ} {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp) (P : Party) :
    (esP.g.st P).root = some (esC.g.st P).root := by
  simpa [knownRoot_mo0] using hS.sync.root_P P

theorem SyncBaseGen.set_win [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType KR] [SampleableType I] [SampleableType K]
    {ops : BaseStOps HSt T Sig K I} {prng : PRFPRNG KR Sig I K}
    {Δcka qep : ℕ} {tL : Option ℕ} {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp) :
    SyncBaseGen ops prng Δcka qep tL
      { esC with g := { esC.g with win := true } } sc
      { esP with g := { esP.g with win := true } } sp := by
  refine ⟨?_, hS.epoch_le_qep, hS.pre_tH, hS.extra⟩
  have hsync' := hS.sync.set_win_prf true sp.prf (Or.inl rfl)
  have hsp_id : ({ sp with prf := sp.prf } : PRNGGs) = sp := by cases sp; rfl
  rwa [hsp_id] at hsync'

theorem SyncBaseGen.accept_old [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType KR] [SampleableType I] [SampleableType K]
    {ops : BaseStOps HSt T Sig K I} {prng : PRFPRNG KR Sig I K}
    {Δcka qep : ℕ} {tL : Option ℕ} {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp)
    (P : Party) (vR' : ℕ → Option RS) (pos : Pos) (hle : pos.epoch ≤ esC.g.epoch P) :
    SyncBaseGen ops prng Δcka qep tL
      { esC with g := esC.g.accept P { esC.g.st P with vR := vR' } pos } sc
      { esP with g := esP.g.accept P { esP.g.st P with vR := vR' } pos } sp :=
  ⟨hS.sync.accept_old P vR' pos hle,
   epoch_accept_le_qep hS.epoch_le_qep P _ pos (le_trans hle (hS.epoch_le_qep P)),
   fun hlt => hS.pre_tH (lt_of_le_of_lt (max_epoch_le_accept esC.g P _ pos) hlt), hS.extra⟩

theorem SyncBaseGen.accept_new_of_sync [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {ops : BaseStOps HSt T Sig K I} {prng : PRFPRNG KR Sig I K}
    {Δcka qep : ℕ} {tL : Option ℕ} {esC : EsC} {sc sc' : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp)
    {P : Party} {stC' : VP (Option Γ) T Sig SS RS} {stP' : VP Γ T (Option Sig) SS RS} {pos : Pos}
    (hpos : pos.epoch ≤ qep)
    (hS' : Sync prng Δcka (mo0 tL) { esC with g := esC.g.accept P stC' pos } sc'
      (projPGen ops { esP with g := esP.g.accept P stP' pos }) sp) :
    SyncBaseGen ops prng Δcka qep tL
      { esC with g := esC.g.accept P stC' pos } sc'
      { esP with g := esP.g.accept P stP' pos } sp :=
  ⟨hS', epoch_accept_le_qep hS.epoch_le_qep P stC' pos hpos,
   fun hlt => hS.pre_tH (lt_of_le_of_lt (max_epoch_le_accept esC.g P stC' pos) hlt), hS.extra⟩

@[expose] def hooksCKABucketGen [DecidableEq T] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (tL : Option ℕ) (inRecv : ℕ → Bool) :
    Hooks (_root_.CryptoGames.CKA.spec Γ CCoins T I) (CKAState T I) Γ T Sig SS RS M E CCoins
      (Option Γ) Sig SS RS :=
  { hooksCKA cka prng fs Δcka ⟨true, tL, 0⟩ with
    startRecv := fun _ _ t γv σ Tn => do
      let honest := match (← get).cache t with
        | some (Tc, Ik) => if Tc = Tn then some Ik else none
        | none => none
      match honest with
      | some Ik =>
        let p := prng.up σ Ik
        return some (some (γv.map fun γ => (cka.receive γ Tn).1, p.1, fs.initReceiver p.2))
      | none =>
        if inRecv t then
          match γv with
          | some γ =>
            let k := cka.receive γ Tn; let p := prng.up σ k.2
            return some (some (some k.1, p.1, fs.initReceiver p.2))
          | none => return none
        else return some none }

structure BaseHooksSpec [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (ops : BaseStOps HSt T Sig K I)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ)
    (inRecv : ℕ → Bool)
    (hkP : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS) where
  hkP_fsSend : ∀ ctx P t0 ss h m r, hkP.fsSend ctx P t0 ss h m r = pure (some (fs.send ss h m))
  hkP_fsRecv : ∀ ctx P t0 rs h e r, hkP.fsRecv ctx P t0 rs h e r = pure (some (fs.receive rs h e))
  hkP_commit : ∀ ctx P old new, hkP.commit ctx P old new = pure (some new)
  hkP_startRecv_honest : ∀ ctx P m γ0 σv0 Tm σc kVal h,
    ops.cache h m = some (Tm, σc, kVal) → (∃ σ, σc = some σ) →
    (hkP.startRecv ctx P m γ0 σv0 Tm).run h =
      pure (some (some ((cka.receive γ0 Tm).1, σc, fs.initReceiver kVal)), h)
  hkP_startRecv_miss_acc : ∀ ctx P ep γ0 σ Tn h,
    (∀ σc k, ops.cache h (ep + 1) ≠ some (Tn, σc, k)) → ep ≤ qep →
    inRecv (ep + 1) = true → localCKA (mo0 tL) Δcka ep = true →
    (hkP.startRecv ctx P (ep + 1) γ0 (some σ) Tn).run h =
      let kk := cka.receive γ0 Tn; let p := prng.up σ kk.2
      pure (some (some (kk.1, some p.1, fs.initReceiver p.2)), h)
  hkP_startRecv_miss_rej : ∀ ctx P ep γ0 σv0 Tn h,
    (∀ σc k, ops.cache h (ep + 1) ≠ some (Tn, σc, k)) → inRecv (ep + 1) = false →
    (hkP.startRecv ctx P (ep + 1) γ0 σv0 Tn).run h = pure (some none, h)
  hkP_reveal : ∀ ctx P vp σ h, vp.root = some σ → ops.extraInv h →
    ∃ h', (hkP.reveal ctx P vp).run h = pure (some (realParty vp vp.γ σ vp.vS vp.vR), h') ∧
      ops.cache h' = ops.cache h ∧ (vp.tcur < healEpoch tL → ops.corrRoot h' = ops.corrRoot h) ∧
      ops.extraInv h'
  preSend : ℕ → Bool → HSt → HSt
  preSend_props : ∀ m pl h, ops.extraInv h →
    ops.cache (preSend m pl h) = ops.cache h ∧
    ops.corrRoot (preSend m pl h) = ops.corrRoot h ∧
    ops.extraInv (preSend m pl h)
  startSendBody : ℕ → Bool → Γ → Option Sig → CCoins →
    HM (PRFPRNG.spec Sig I K) HSt (Option (Γ × T × Option Sig × SS))
  hkP_startSend_some : ∀ ctx P m γ σv coins h,
    (hkP.startSend ctx P m γ σv (some coins)).run h =
      (startSendBody m (postLeak tL ctx) γ σv coins).run (preSend m (postLeak tL ctx) h)
  hkP_startSend_none : ∀ ctx P m γ σv h sp,
    (simulateQ (pImpl prng) ((hkP.startSend ctx P m γ σv none).run h)).run sp =
      ($ᵗ CCoins : ProbComp CCoins) >>= fun coins =>
        (simulateQ (pImpl prng) ((startSendBody m (postLeak tL ctx) γ σv coins).run
          (preSend m (postLeak tL ctx) h))).run sp
  startSendBody_gt : ∀ m pl γ σ coins h sp, healEpoch tL < m →
    let c := cka.send γ coins; let p := prng.up σ c.2.2
    (simulateQ (pImpl prng) ((startSendBody m pl γ (some σ) coins).run h)).run sp =
      pure ((some (c.1, c.2.1, some p.1, fs.initSender p.2),
        ops.updCache h m (some (c.2.1, some p.1, p.2))), sp)
  startSendBody_lt : ∀ m pl γ σ coins h sp,
    m < healEpoch tL → pl = false → ops.corrRoot h = none →
    sp.σ = σ → sp.b = false → sp.corr = true → sp.prng = false → sp.prf = false →
    let c := cka.send γ coins; let p := prng.up σ c.2.2
    (simulateQ (pImpl prng) ((startSendBody m pl γ (some σ) coins).run h)).run sp =
      pure ((some (c.1, c.2.1, some p.1, fs.initSender p.2),
        ops.updCache h m (some (c.2.1, some p.1, p.2))), { sp with σ := p.1, corr := true })
  startSendBody_eq : ∀ m pl γ σ coins h sp,
    tL.isSome = true → m = healEpoch tL → pl = false → ops.corrRoot h = none →
    sp.σ = σ → sp.b = false → sp.corr = true → sp.prng = false → sp.prf = false →
    let c := cka.send γ coins
    (simulateQ (pImpl prng) ((startSendBody m pl γ (some σ) coins).run h)).run sp =
      ($ᵗ I : ProbComp I) >>= fun I₁ =>
        let p := prng.up σ I₁
        pure ((some (c.1, c.2.1, some p.1, fs.initSender p.2),
          ops.updCache h m (some (c.2.1, some p.1, p.2))),
          { sp with σ := p.1, corr := true, prng := true })

/-! ### 2. Unified Receive, Commit, Deliver, Inject, Corr, Transmit & Init -/

section GenericSteps

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]
  {ops : BaseStOps HSt T Sig K I}
  {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ}
  {inRecv : ℕ → Bool}
  {hkP : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS}

local notation "hkCG" => hooksCKABucketGen cka prng fs Δcka tL inRecv

@[local simp] private theorem hkCG_fsSend (ctx P t0 ss h m r) :
    (hkCG).fsSend ctx P t0 ss h m r = pure (some (fs.send ss h m)) := rfl
@[local simp] private theorem hkCG_fsRecv (ctx P t0 rs h e r) :
    (hkCG).fsRecv ctx P t0 rs h e r = pure (some (fs.receive rs h e)) := rfl
@[local simp] private theorem hkCG_commit (ctx P old new) :
    (hkCG).commit ctx P old new = (hooksCKA cka prng fs Δcka (mo0 tL)).commit ctx P old new := rfl
@[local simp] private theorem hkCG_startSend :
    (hkCG).startSend = (hooksCKA cka prng fs Δcka (mo0 tL)).startSend := rfl
@[local simp] private theorem hkCG_reveal :
    (hkCG).reveal = (hooksCKA cka prng fs Δcka (mo0 tL)).reveal := rfl

private theorem hkCG_startRecv_honest (ctx P m γv σ Tm Im) (h : CKAState T I)
    (hc : h.cache m = some (Tm, Im)) :
    ((hkCG).startRecv ctx P m γv σ Tm).run h =
      pure (some (some (γv.map fun γ => (cka.receive γ Tm).1,
        (prng.up σ Im).1, fs.initReceiver (prng.up σ Im).2)), h) := by
  simp [hooksCKABucketGen, hc, StateT.run_bind, StateT.run_get, StateT.run_pure]

private theorem hkCG_startRecv_miss (ctx P m γv σ Tn) (h : CKAState T I)
    (hc : ∀ Im, h.cache m ≠ some (Tn, Im)) :
    ((hkCG).startRecv ctx P m γv σ Tn).run h =
      pure (if inRecv m then
        match γv with
        | some γ => let k := cka.receive γ Tn; let p := prng.up σ k.2
            some (some (some k.1, p.1, fs.initReceiver p.2))
        | none => none
      else some none, h) := by
  rcases hcm : h.cache m with _ | ⟨Tc, Ik⟩
  · simp [hooksCKABucketGen, hcm, StateT.run_bind, StateT.run_get]; split <;> cases γv <;> rfl
  · have hne : Tc ≠ Tn := fun heq => hc Ik (heq ▸ hcm)
    simp [hooksCKABucketGen, hcm, hne, StateT.run_bind, StateT.run_get]; split <;> cases γv <;> rfl

theorem run_commitE_hkC_old
    (s : Ctx (Option Γ) T Sig SS RS M E) (P : Party) (vR' : ℕ → Option RS) (pos : Pos) (es : EsC) :
    (commitE hkCG s P (s.st P) { s.st P with vR := vR' } pos).run es =
      pure (some (s.accept P { s.st P with vR := vR' } pos), es) := by
  simp [commitE, hooksCKA, accept_update_self]

theorem run_commitE_hkP_gen
    (hSpec : BaseHooksSpec ops cka prng fs Δcka qep tL inRecv hkP)
    (s : Ctx Γ T (Option Sig) SS RS M E) (P : Party)
    (old new : VP Γ T (Option Sig) SS RS) (pos : Pos) (es : EsPGen HSt) :
    (commitE hkP s P old new pos).run es = pure (some (s.accept P new pos), es) := by
  simp [commitE, hSpec.hkP_commit, accept_update_self]

theorem run_commitE_CKABucket_new
    (cka : CKAScheme KC Γ CCoins T I) (fs : FSAEADScheme K SS RS (Header T) M E)
    (inRecv : ℕ → Bool)
    {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : Sync prng Δcka (mo0 tL) esC sc (projPGen ops esP) sp)
    (P : Party) (Tm : T) (vR' : ℕ → Option RS) (pos : Pos)
    (hr_ep : pos.epoch = esC.g.epoch P + 1) (hO_ep : esC.g.epoch P.other = esC.g.epoch P + 1)
    (hlast : localCKA (mo0 tL) Δcka (esC.g.epoch P) = false → sc.lastMsg = some Tm) :
    let m := esC.g.epoch P + 1; let γP' := (cka.receive (esP.g.st P).γ Tm).1
    let γC_in := (esC.g.st P).γ.map (fun γ => (cka.receive γ Tm).1)
    let γC_fin := if localCKA (mo0 tL) Δcka m then some γP' else none
    let stC_in : VP (Option Γ) T Sig SS RS :=
      { esC.g.st P with tcur := m, γ := γC_in, root := (esC.g.st P.other).root, vR := vR' }
    let stC_out : VP (Option Γ) T Sig SS RS :=
      { esC.g.st P with tcur := m, γ := γC_fin, root := (esC.g.st P.other).root, vR := vR' }
    let stP_out : VP Γ T (Option Sig) SS RS :=
      { esP.g.st P with tcur := m, γ := γP', root := (esP.g.st P.other).root, vR := vR' }
    ∃ sc',
      ((simulateQ (cImpl cka Δcka (healEpoch tL))
          ((commitE (hooksCKABucketGen cka prng fs Δcka tL inRecv) esC.g P (esC.g.st P) stC_in pos).run esC)).run sc) =
        pure ((some (esC.g.accept P stC_out pos), esC), sc') ∧
      Sync prng Δcka (mo0 tL) { esC with g := esC.g.accept P stC_out pos } sc'
        (projPGen ops { esP with g := esP.g.accept P stP_out pos }) sp := by
  intro m γP' γC_in γC_fin stC_in stC_out stP_out
  by_cases hloc : localCKA (mo0 tL) Δcka (esC.g.epoch P) = true
  · have hloc_m := localCKA_mono (mo0 tL) Δcka hloc (Nat.le_succ _)
    have hγC : (esC.g.st P).γ = some (esP.g.st P).γ := by rw [hS.γ_C P, hloc]; rfl
    refine ⟨sc,
      by run_step [commitE, hooksCKA, hS.tcur_C P, hγC, hloc_m, m, γP',
        γC_in, γC_fin, stC_in, stC_out],
      hS.accept_new P γP' vR' pos hr_ep hO_ep hS.b_C fun h => by simp [m, hloc_m] at h⟩
  · simp only [Bool.not_eq_true] at hloc
    have hγC : (esC.g.st P).γ = none := by rw [hS.γ_C P, hloc]; rfl
    obtain ⟨hsc_stP, hsc_epP⟩ := hS.cka_st P (Or.inl hloc)
    obtain ⟨hsc_stO, hsc_epO⟩ := hS.cka_st P.other (Or.inr (by simpa using hloc))
    have hcanR : sc.canReceive P = true := by
      simp [_root_.CryptoGames.CKA.GameState.canReceive, hsc_epO, hsc_epP, hO_ep]
    have hlast_eq := hlast hloc
    let sc' := sc.afterReceive P γP'
    have htL_none : (mo0 tL).tL.isNone = false := by cases tL <;> simp [localCKA] at hloc ⊢
    by_cases hfin : healEpoch tL + Δcka ≤ m
    · have hloc_m : localCKA (mo0 tL) Δcka m = true := by simp [localCKA, hfin]
      refine ⟨sc', ?_,
        hS.accept_new (sc' := sc') P γP' vR' pos hr_ep hO_ep hS.b_C fun h => by
          simp [m, hloc_m] at h⟩
      run_step [commitE, hooksCKA, liftC, accept_update_self,
        _root_.CryptoGames.SM.Construction.Mode.tH, _root_.CryptoGames.CKA.receiveQuery,
        _root_.CryptoGames.CKA.corrQuery, cImpl, _root_.CryptoGames.CKA.oracleImpl,
        _root_.CryptoGames.CKA.receiveImpl, _root_.CryptoGames.CKA.corrImpl,
        _root_.CryptoGames.CKA.GameState.afterReceive, _root_.CryptoGames.CKA.GameState.finished,
        hS.tcur_C P, hγC, hcanR, hlast_eq, hsc_stP, hfin, hloc_m, sc', hsc_epP, m, γP', γC_in,
        γC_fin, stC_in, stC_out]
    · have hloc_m : localCKA (mo0 tL) Δcka m = false := by
        cases tL with
        | none => simp [mo0_tL] at htL_none
        | some l => simp [localCKA, Nat.lt_of_not_ge (by simpa using hfin)]
      refine ⟨sc', ?_,
        hS.accept_new (sc' := sc') P γP' vR' pos hr_ep hO_ep hS.b_C fun _ => by
          simp [sc', _root_.CryptoGames.CKA.GameState.afterReceive, Party.other_ne,
            hsc_epP, hsc_stO, hsc_epO, hO_ep, m]⟩
      run_step [commitE, hooksCKA, liftC, accept_update_self,
        _root_.CryptoGames.SM.Construction.Mode.tH, _root_.CryptoGames.CKA.receiveQuery, cImpl,
        _root_.CryptoGames.CKA.oracleImpl, _root_.CryptoGames.CKA.receiveImpl,
        hS.tcur_C P, hγC, hcanR, hlast_eq, hsc_stP, hfin, hloc_m, sc', m, γP', γC_in, γC_fin,
        stC_in, stC_out]

abbrev VRecvBasePostGen (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (hkC : Hooks (_root_.CryptoGames.CKA.spec Γ CCoins T I) (CKAState T I)
      Γ T Sig SS RS M E CCoins (Option Γ) Sig SS RS)
    (hkP : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (esC : EsC) (esP : EsPGen HSt) (P : Party) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) : Prop :=
  ((vRecv hkC esC.g P (esC.g.st P) c rec).run esC.h = pure (some none, esC.h) ∧
   (vRecv hkP esP.g P (esP.g.st P) c rec).run esP.h = pure (some none, esP.h)) ∨
  ((vRecv hkC esC.g P (esC.g.st P) c rec).run esC.h = pure (none, esC.h)) ∨
  (∃ v' i' m', c.1.1 ≤ esC.g.epoch P ∧
    let vR' := Function.update (esC.g.st P).vR c.1.1 (some v')
    (vRecv hkC esC.g P (esC.g.st P) c rec).run esC.h =
      pure (some (some ({ esC.g.st P with vR := vR' }, c.1.1, i', m')), esC.h) ∧
    (vRecv hkP esP.g P (esP.g.st P) c rec).run esP.h =
      pure (some (some ({ esP.g.st P with vR := vR' }, c.1.1, i', m')), esP.h)) ∨
  (∃ Tn γC' σC' γP' σP' vR' i' m', c.1.1 = esC.g.epoch P + 1 ∧ c.1.2 = some Tn ∧
    (vRecv hkC esC.g P (esC.g.st P) c rec).run esC.h =
      pure (some (some ({ esC.g.st P with tcur := c.1.1, γ := γC', root := σC', vR := vR' },
        c.1.1, i', m')), esC.h) ∧
    (vRecv hkP esP.g P (esP.g.st P) c rec).run esP.h =
      pure (some (some ({ esP.g.st P with tcur := c.1.1, γ := γP', root := σP', vR := vR' },
        c.1.1, i', m')), esP.h) ∧
    (∀ Im, esC.h.cache (esC.g.epoch P + 1) = some (Tn, Im) →
      γC' = (esC.g.st P).γ.map (fun γ => (cka.receive γ Tn).1) ∧
      σC' = (prng.up (esC.g.st P).root Im).1 ∧
      γP' = (cka.receive (esP.g.st P).γ Tn).1 ∧
      σP' = (esP.g.st (Party.senderOf (esC.g.epoch P + 1))).root))

theorem vRecv_base_gen
    (hSpec : BaseHooksSpec ops cka prng fs Δcka qep tL inRecv hkP)
    {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp)
    (P : Party) (c : Header T × E) (rec : Option (Record M (Header T × E))) :
    VRecvBasePostGen cka prng hkCG hkP esC esP P c rec := by
  have hsync := hS.sync
  have hidC := hsync.id_C P; have hidP : (esP.g.st P).id = P := hsync.id_P P
  have htcurC := hsync.tcur_C P; have htcurP : (esP.g.st P).tcur = esC.g.epoch P := hsync.tcur_P P
  have hvRP_all : (esP.g.st P).vR = (esC.g.st P).vR := hsync.vR_eq P
  by_cases hbad : P.sendsIn c.1.1 || decide (esC.g.epoch P + 1 < c.1.1)
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    exact Or.inl ⟨by simp [vRecv, hidC, htcurC, hbad], by simp [vRecv, hidP, htcurP, hbad]⟩
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
    rcases hbad with ⟨hsend0, hle⟩
    by_cases hnew : c.1.1 = esC.g.epoch P + 1
    · have hsend0' : P.sendsIn (esC.g.epoch P + 1) = false := hnew ▸ hsend0
      rcases hTn : c.1.2 with _ | Tn
      · exact Or.inl ⟨by simp [vRecv, hidC, htcurC, hsend0', hnew, hTn],
          by simp [vRecv, hidP, htcurP, hsend0', hnew, hTn]⟩
      · have hafter : ∀ γC' σC' γP' σP' rs,
            ((hkCG).startRecv esC.g P (esC.g.epoch P + 1) (esC.g.st P).γ (esC.g.st P).root Tn).run esC.h =
              pure (some (some (γC', σC', rs)), esC.h) →
            (hkP.startRecv esP.g P (esC.g.epoch P + 1) (esP.g.st P).γ (esP.g.st P).root Tn).run esP.h =
              pure (some (some (γP', σP', rs)), esP.h) →
            (∀ Im, esC.h.cache (esC.g.epoch P + 1) = some (Tn, Im) →
              γC' = (esC.g.st P).γ.map (fun γ => (cka.receive γ Tn).1) ∧
              σC' = (prng.up (esC.g.st P).root Im).1 ∧
              γP' = (cka.receive (esP.g.st P).γ Tn).1 ∧
              σP' = (esP.g.st (Party.senderOf (esC.g.epoch P + 1))).root) →
            VRecvBasePostGen cka prng hkCG hkP esC esP P c rec := by
          intro γC' σC' γP' σP' rs hsC hsP hhon
          rcases hfs : fs.receive rs c.1 c.2 with _ | ⟨v', i', m'⟩
          · exact Or.inl
              ⟨by simp [vRecv, hidC, htcurC, hsend0', hnew, hTn, hsC, hfs, StateT.run_bind, StateT.run_pure],
               by simp [vRecv, hSpec.hkP_fsRecv, hidP, htcurP, hsend0', hnew, hTn, hsP, hfs, StateT.run_bind, StateT.run_pure]⟩
          · exact Or.inr (Or.inr (Or.inr ⟨Tn, γC', σC', γP', σP',
              Function.update (Function.update (esC.g.st P).vR (esC.g.epoch P + 1) (some rs))
                (esC.g.epoch P + 1) (some v'), i', m', hnew, hTn,
              by simp [vRecv, hidC, htcurC, hsend0', hnew, hTn, hsC, hfs, StateT.run_bind, StateT.run_pure],
              by simp [vRecv, hSpec.hkP_fsRecv, hidP, htcurP, hsend0', hnew, hTn, hsP, hfs,
                hvRP_all, StateT.run_bind, StateT.run_pure], hhon⟩))
        have hmiss : (∀ Im, esC.h.cache (esC.g.epoch P + 1) ≠ some (Tn, Im)) →
            (∀ σc k, ops.cache esP.h (esC.g.epoch P + 1) ≠ some (Tn, σc, k)) →
            VRecvBasePostGen cka prng hkCG hkP esC esP P c rec := by
          intro hcC_n hcP_n
          have hsC_un := hkCG_startRecv_miss (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka)
            (tL := tL) (inRecv := inRecv) esC.g P (esC.g.epoch P + 1)
            (esC.g.st P).γ (esC.g.st P).root Tn esC.h hcC_n
          by_cases hvg : inRecv (esC.g.epoch P + 1) = true
          · by_cases hloc : localCKA (mo0 tL) Δcka (esC.g.epoch P) = true
            · have hγC : (esC.g.st P).γ = some (esP.g.st P).γ := by rw [hsync.γ_C P, hloc]; rfl
              let kk := cka.receive (esP.g.st P).γ Tn; let p := prng.up (esC.g.st P).root kk.2
              have hsP_acc := hSpec.hkP_startRecv_miss_acc esP.g P (esC.g.epoch P)
                (esP.g.st P).γ (esC.g.st P).root Tn esP.h hcP_n (hS.epoch_le_qep P) hvg hloc
              exact hafter (some kk.1) p.1 kk.1 (some p.1) (fs.initReceiver p.2)
                (by rw [hsC_un]; simp [hvg, hγC, kk, p]) (by rw [hS.root_P_eq P]; exact hsP_acc)
                (fun Im h => (hcC_n Im h).elim)
            · simp only [Bool.not_eq_true] at hloc
              have hγC : (esC.g.st P).γ = none := by rw [hsync.γ_C P, hloc]; rfl
              have hsC_ab : ((hkCG).startRecv esC.g P (esC.g.epoch P + 1) (esC.g.st P).γ
                  (esC.g.st P).root Tn).run esC.h = pure (none, esC.h) := by
                rw [hsC_un]; simp [hvg, hγC]
              exact Or.inr (Or.inl (by
                simp [vRecv, hidC, htcurC, hsend0', hnew, hTn, hsC_ab, StateT.run_bind, StateT.run_pure]))
          · simp only [Bool.not_eq_true] at hvg
            have hsP_rej := hSpec.hkP_startRecv_miss_rej esP.g P (esC.g.epoch P)
              (esP.g.st P).γ (esP.g.st P).root Tn esP.h hcP_n hvg
            exact Or.inl
              ⟨by simp [vRecv, hidC, htcurC, hsend0', hnew, hTn, hsC_un, hvg, StateT.run_bind, StateT.run_pure],
               by simp [vRecv, hidP, htcurP, hsend0', hnew, hTn, hsP_rej, StateT.run_bind, StateT.run_pure]⟩
        rcases hsync.cache_at_succ P c.1.1 hnew with ⟨hcC, hcP⟩ | ⟨Tm, Im, hcC, hcP⟩
        · dsimp only [projPGen] at hcP; rw [hnew] at hcC hcP
          exact hmiss (by simp [hcC]) (by simp [hcP])
        · dsimp only [projPGen] at hcP; rw [hnew] at hcC hcP
          by_cases hTm : Tm = Tn
          · subst hTm; let p := prng.up (esC.g.st P).root Im
            exact hafter ((esC.g.st P).γ.map fun γ => (cka.receive γ Tm).1) p.1
              (cka.receive (esP.g.st P).γ Tm).1 (esP.g.st (Party.senderOf (esC.g.epoch P + 1))).root
              (fs.initReceiver p.2)
              (hkCG_startRecv_honest _ _ _ _ _ _ _ _ hcC)
              (hSpec.hkP_startRecv_honest _ _ _ _ _ _ _ _ _ hcP
                ⟨_, hS.root_P_eq (Party.senderOf (esC.g.epoch P + 1))⟩)
              (fun Im' h => by rw [hcC] at h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩)
          · exact hmiss (by simp [hcC, hTm]) (by simp [hcP, hTm])
    · have hle_ep : c.1.1 ≤ esC.g.epoch P := by bound_solve
      rcases hvR : (esC.g.st P).vR c.1.1 with _ | v
      · exact Or.inl ⟨by simp [vRecv, hidC, htcurC, hsend0, hle, hnew, hvR],
          by simp [vRecv, hidP, htcurP, hsend0, hle, hnew, hvRP_all, hvR]⟩
      · rcases hfs : fs.receive v c.1 c.2 with _ | ⟨v', i', m'⟩
        · exact Or.inl
            ⟨by simp [vRecv, hidC, htcurC, hsend0, hle, hnew, hvR, hfs],
             by simp [vRecv, hSpec.hkP_fsRecv, hidP, htcurP, hsend0, hle, hnew, hvRP_all, hvR, hfs]⟩
        · exact Or.inr (Or.inr (Or.inl ⟨v', i', m', hle_ep,
            by simp [vRecv, hidC, htcurC, hsend0, hle, hnew, hvR, hfs],
            by simp [vRecv, hSpec.hkP_fsRecv, hidP, htcurP, hsend0, hle, hnew, hvRP_all, hvR, hfs]⟩))

theorem leComp_deliverE_base_gen
    (hSpec : BaseHooksSpec ops cka prng fs Δcka qep tL inRecv hkP)
    (cfg : Config M) (hcfg_win : cfg.deliverWin = false) (arg : Party × (Header T × E))
    {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp) :
    LeComp (StepRelBaseGen ops prng Δcka qep tL)
      ((simulateQ (cImpl cka Δcka (healEpoch tL)) ((deliverE hkCG fs.maxSkip cfg arg).run esC)).run sc)
      ((simulateQ (pImpl prng) ((deliverE hkP fs.maxSkip cfg arg).run esP)).run sp) := by
  rcases arg with ⟨P, c⟩
  have hsync := hS.sync; have hg_eq : eraseSt esP.g = eraseSt esC.g := hsync.g_eq
  have habC := hsync.abort_C; have habP : esP.abort = false := hsync.abort_P
  have hwin := eraseSt_win hg_eq; have htrans := eraseSt_inTransit hg_eq P.other c
  have hchall := eraseSt_chall hg_eq
  have hesC := estate_mk_abort_false habC; have hesP := esPGen_mk_abort_false habP
  by_cases hwin0 : esC.g.win = true
  · run_step [deliverE, habC, habP, hwin, hwin0]; exact LeComp.pure (Or.inr ⟨rfl, hS⟩)
  · simp only [Bool.not_eq_true] at hwin0
    rcases hr : esC.g.inTransit P.other c with _ | r
    · run_step [deliverE, habC, habP, hwin, hwin0, htrans, hr]; exact LeComp.pure (Or.inr ⟨rfl, hS⟩)
    · obtain ⟨hmem, _, hct⟩ := inTransit_some_props hr
      obtain ⟨ht1, hsend_o, _, _⟩ := hsync.trans_inv r hmem
      have hr_ep_c : r.pos.epoch = c.1.1 := hct ▸ ht1.symm
      rcases vRecv_base_gen hSpec hS P c (some r) with
        ⟨hvrC, hvrP⟩ | hvrAb | ⟨v', i', m', hle_ep, hvrC, hvrP⟩ |
        ⟨Tn, γC', σC', γP', σP', vR', i', m', hnew, hTn, hvrC, hvrP, hhon⟩
      · run_step [deliverE, run_liftH, hcfg_win, habC, habP, hwin, hwin0, htrans, hr,
          hvrC, hvrP, hesC, hesP]
        exact LeComp.pure (Or.inr ⟨rfl, hS⟩)
      · run_step [deliverE, abortE, run_liftH, habC, hwin0, hr, hvrAb, hesC]
        exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      · run_step [deliverE, run_liftH, hcfg_win, habC, habP, hwin, hwin0, htrans, hr, hchall,
          hvrC, hvrP, run_commitE_hkC_old, run_commitE_hkP_gen hSpec, hesC, hesP]
        exact LeComp.pure (Or.inr ⟨rfl,
          by simpa only [habC, habP] using hS.accept_old P _ r.pos (hr_ep_c ▸ hle_ep)⟩)
      · obtain ⟨hr_ep, _, _, hO_ep, _, Tm, Im, hct2, hcC, _, hSroot, _, hlast⟩ :=
          hsync.deliver_new_info hr hnew
        rw [hTn] at hct2; cases hct2; obtain ⟨rfl, rfl, rfl, rfl⟩ := hhon Im hcC
        have hsend_other : Party.senderOf (esC.g.epoch P + 1) = P.other := by
          have hso : P.other.sendsIn (esC.g.epoch P + 1) = true := by
            rw [← hr_ep, ← (inTransit_some_props hr).2.1]; exact hsend_o
          cases P <;> simp [Party.sendsIn, Party.senderOf, Party.other] at hso ⊢ <;> bound_solve
        rw [hsend_other] at hvrP
        obtain ⟨sc', hcommitC, hS'⟩ :=
          run_commitE_CKABucket_new cka fs inRecv hsync P Tn vR' r.pos hr_ep hO_ep hlast
        have hpos_qep : r.pos.epoch ≤ qep := by rw [hr_ep, ← hO_ep]; exact hS.epoch_le_qep P.other
        run_step [deliverE, run_liftH, hcfg_win, habC, habP, hwin, hwin0, htrans, hr, hchall,
          hvrC, hvrP, run_commitE_hkP_gen hSpec, hesC, hesP]
        rw [hnew, ← hSroot, hcommitC]; run_step [hnew]
        exact LeComp.pure (Or.inr ⟨rfl,
          by simpa only [habC, habP] using hS.accept_new_of_sync hpos_qep hS'⟩)

theorem leComp_injectE_base_gen
    (hSpec : BaseHooksSpec ops cka prng fs Δcka qep tL inRecv hkP)
    (cfg : Config M) (arg : Party × (Header T × E))
    {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp) :
    LeComp (StepRelBaseGen ops prng Δcka qep tL)
      ((simulateQ (cImpl cka Δcka (healEpoch tL)) ((injectE hkCG (2 + Δcka) qep cfg arg).run esC)).run sc)
      ((simulateQ (pImpl prng) ((injectE hkP (2 + Δcka) qep cfg arg).run esP)).run sp) := by
  rcases arg with ⟨P, c⟩
  have hsync := hS.sync; have hg_eq : eraseSt esP.g = eraseSt esC.g := hsync.g_eq
  have habC := hsync.abort_C; have habP : esP.abort = false := hsync.abort_P
  have hwin := eraseSt_win hg_eq; have htrans := eraseSt_inTransit hg_eq P.other c
  have hsafe := eraseSt_safeInj hg_eq (2 + Δcka)
  have hesC := estate_mk_abort_false habC; have hesP := esPGen_mk_abort_false habP
  by_cases hguard : esC.g.win || (esC.g.inTransit P.other c).isSome || !esC.g.safeInj (2 + Δcka)
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hguard
    run_step [injectE, habC, habP, hwin, htrans, hsafe, hguard]
    exact LeComp.pure (Or.inr ⟨rfl, hS⟩)
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hguard
    rcases hguard with ⟨⟨hwin0, htrans0⟩, hsafe0⟩
    have hleP : esC.g.epoch P ≤ qep := hS.epoch_le_qep P
    rcases vRecv_base_gen hSpec hS P c none with
      ⟨hvrC, hvrP⟩ | hvrAb | ⟨v', i', m', hle_ep, hvrC, hvrP⟩ |
      ⟨Tn, γC', σC', γP', σP', vR', i', m', hnew, _, hvrC, hvrP, _⟩
    · run_step [injectE, run_liftH, habC, habP, hwin, htrans, hsafe, hwin0, htrans0, hsafe0,
        hvrC, hvrP, hesC, hesP]
      exact LeComp.pure (Or.inr ⟨rfl, hS⟩)
    · run_step [injectE, abortE, run_liftH, habC, hwin0, htrans0, hsafe0, hvrAb, hesC]
      exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · have hnq : ¬ (qep + 1 < c.1.1) := by bound_solve
      let pos : Pos := ⟨P.other, c.1.1, i'⟩
      have htriv_eq := eraseSt_trivial hg_eq (2 + Δcka) pos
      by_cases htriv : esC.g.trivial (2 + Δcka) pos
      · run_step [injectE, run_liftH, habC, habP, hwin, htrans, hsafe, hwin0, htrans0, hsafe0,
          hvrC, hvrP, hnq, pos, htriv_eq, htriv, run_commitE_hkC_old,
          run_commitE_hkP_gen hSpec, hesC, hesP]
        exact LeComp.pure (Or.inr ⟨rfl,
          by simpa only [habC, habP] using hS.accept_old P _ pos hle_ep⟩)
      · simp only [Bool.not_eq_true] at htriv
        run_step [injectE, run_liftH, habC, habP, hwin, htrans, hsafe, hwin0, htrans0, hsafe0,
          hvrC, hvrP, hnq, pos, htriv_eq, htriv, hesC, hesP]
        split_ifs
        · exact LeComp.pure (Or.inr ⟨rfl, by simpa only [habC, habP] using hS.set_win⟩)
        · exact LeComp.pure (Or.inr ⟨rfl, hS⟩)
    · have hnq : ¬ (qep + 1 < esC.g.epoch P + 1) := by bound_solve
      have htrivC := trivial_false_of_safeInj esC.g (2 + Δcka) P i' hsafe0 hsync.comp_inv
      have htrivP : esP.g.trivial (2 + Δcka) ⟨P.other, esC.g.epoch P + 1, i'⟩ = false := by
        rw [eraseSt_trivial hg_eq]; exact htrivC
      run_step [injectE, run_liftH, habC, habP, hwin, htrans, hsafe, hwin0, htrans0, hsafe0,
        hvrC, hvrP, hnew, hnq, htrivC, htrivP, hesC, hesP]
      split_ifs
      · exact LeComp.pure (Or.inr ⟨rfl, by simpa only [habC, habP] using hS.set_win⟩)
      · exact LeComp.pure (Or.inr ⟨rfl, hS⟩)

@[expose] def corrRawBase {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (corrG : Ctx Γv T Sv SSv RSv M E → Party → Bool) (P : Party) :
    EM tspec Γv T Sv SSv RSv M E HS (Option (PartyState Γ T Sig SS RS)) := do
  let es ← get
  if es.abort || es.g.win || !(corrG es.g P) then return none
  let s₁ := es.g.afterCorr P
  match ← liftH (hk.reveal es.g P (es.g.st P)) with
  | none => abortE; return none
  | some st => modify fun es => { es with g := s₁ }; return some st

theorem leComp_corrRaw_base_gen
    (hSpec : BaseHooksSpec ops cka prng fs Δcka qep tL inRecv hkP)
    (corrGC : Ctx (Option Γ) T Sig SS RS M E → Party → Bool)
    (corrGP : Ctx Γ T (Option Sig) SS RS M E → Party → Bool)
    (P : Party) {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp)
    (hca : corrGP esP.g P = corrGC esC.g P) :
    LeComp (StepRelBaseGen ops prng Δcka qep tL)
      ((simulateQ (cImpl cka Δcka (healEpoch tL)) ((corrRawBase hkCG corrGC P).run esC)).run sc)
      ((simulateQ (pImpl prng) ((corrRawBase hkP corrGP P).run esP)).run sp) := by
  have hsync := hS.sync; have hg_eq : eraseSt esP.g = eraseSt esC.g := hsync.g_eq
  have hwin := eraseSt_win hg_eq; have habC := hsync.abort_C; have habP : esP.abort = false := hsync.abort_P
  have hrealP : realParty (esP.g.st P) (esP.g.st P).γ (esC.g.st P).root (esP.g.st P).vS (esP.g.st P).vR =
      realParty (esC.g.st P) (esP.g.st P).γ (esC.g.st P).root (esC.g.st P).vS (esC.g.st P).vR :=
    (hsync.realParty_eq P (esP.g.st P).γ (esC.g.st P).root).symm
  by_cases hguard : esC.g.win || !(corrGC esC.g P)
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hguard
    run_step [corrRawBase, habC, habP, hwin, hca, hguard]
    exact LeComp.pure (Or.inr ⟨rfl, hS⟩)
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hguard
    obtain ⟨hP', hrevP, hcacheP', hcrP', hextraP'⟩ :=
      hSpec.hkP_reveal esP.g P (esP.g.st P) (esC.g.st P).root esP.h (hS.root_P_eq P) hS.extra
    have htcurP : (esP.g.st P).tcur = esC.g.epoch P := hsync.tcur_P P
    have hsync_after : ∀ {sc' : CKAGs},
        Sync prng Δcka (mo0 tL) { esC with g := esC.g.afterCorr P } sc'
          { projPGen ops esP with g := (projPGen ops esP).g.afterCorr P } sp →
        Sync prng Δcka (mo0 tL) { esC with g := esC.g.afterCorr P } sc'
          (projPGen ops { esP with g := esP.g.afterCorr P, h := hP' }) sp := fun hs => by
      simpa only [projPGen, hcacheP'] using hs
    have hP_step : (simulateQ (pImpl prng) ((corrRawBase hkP corrGP P).run esP)).run sp =
        pure ((some (realParty (esC.g.st P) (esP.g.st P).γ (esC.g.st P).root
          (esC.g.st P).vS (esC.g.st P).vR), { esP with g := esP.g.afterCorr P, h := hP' }), sp) := by
      run_step [corrRawBase, run_liftH, habP, hwin, hca, hguard.1, hguard.2, hrevP, hrealP]
    rw [hP_step]
    by_cases hloc : localCKA (mo0 tL) Δcka (esC.g.epoch P) = true
    · have hγC : (esC.g.st P).γ = some (esP.g.st P).γ := by rw [hsync.γ_C P, hloc]; rfl
      have hnot_pre : ¬ max ((esC.g.afterCorr P).epoch .A) ((esC.g.afterCorr P).epoch .B) < healEpoch tL := by
        have h1 := localCKA_tH_lt hloc
        have hep_le : esC.g.epoch P ≤ max (esC.g.epoch .A) (esC.g.epoch .B) := by cases P <;> simp
        dsimp only [GameState.afterCorr, GameState.leak]; bound_solve
      run_step [corrRawBase, run_liftH, hooksCKA, habC, hguard.1, hguard.2, hγC]
      exact LeComp.pure (Or.inr ⟨rfl, ⟨(by simpa only [habC] using hsync_after (hsync.afterCorr P)),
        hS.epoch_le_qep, fun hlt => (hnot_pre hlt).elim, hextraP'⟩⟩)
    · simp only [Bool.not_eq_true] at hloc
      have hγC : (esC.g.st P).γ = none := by rw [hsync.γ_C P, hloc]; rfl
      obtain ⟨hcka_stP, hcka_epP⟩ := hsync.cka_st P (Or.inl hloc)
      obtain ⟨_, hcka_epO⟩ := hsync.cka_st P.other (Or.inr (by simpa using hloc))
      by_cases hcorr : sc.allowCorr (healEpoch tL) || sc.finished Δcka (healEpoch tL) P
      · simp only [Bool.or_eq_true] at hcorr
        run_step [corrRawBase, run_liftH, hooksCKA, liftC,
          _root_.CryptoGames.CKA.corrQuery, cImpl, _root_.CryptoGames.CKA.oracleImpl,
          _root_.CryptoGames.CKA.corrImpl, habC, hguard.1, hguard.2, hγC, hcorr, hcka_stP]
        refine LeComp.pure (Or.inr ⟨rfl, ⟨(by simpa only [habC] using hsync_after (hsync.afterCorr P)),
          hS.epoch_le_qep, fun hlt => ?_, hextraP'⟩⟩)
        simp only [afterCorr_epoch_eq] at hlt
        obtain ⟨hpl0, hcr0⟩ := hS.pre_tH hlt
        have hep_le : esC.g.epoch P ≤ max (esC.g.epoch .A) (esC.g.epoch .B) := by cases P <;> simp
        have hmax_sc : max (sc.epoch .A) (sc.epoch .B) = max (esC.g.epoch .A) (esC.g.epoch .B) := by
          cases P <;> simp [Party.other] at hcka_epP hcka_epO <;> simp [hcka_epP, hcka_epO]
        have hfin_f : sc.finished Δcka (healEpoch tL) P = false := by
          simp [_root_.CryptoGames.CKA.GameState.finished, hcka_epP]; bound_solve
        have hallow := hcorr.resolve_right (by rw [hfin_f]; exact Bool.false_ne_true)
        have hmax_lt : max (esC.g.epoch .A) (esC.g.epoch .B) + 1 < healEpoch tL := by
          simp [_root_.CryptoGames.CKA.GameState.allowCorr, hmax_sc] at hallow; bound_solve
        exact ⟨postLeak_afterCorr_false_of_lt_tH P hpl0 hmax_lt,
          (hcrP' (by rw [htcurP]; bound_solve)).trans hcr0⟩
      · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hcorr
        run_step [corrRawBase, abortE, run_liftH, hooksCKA, liftC,
          _root_.CryptoGames.CKA.corrQuery, cImpl, _root_.CryptoGames.CKA.oracleImpl,
          _root_.CryptoGames.CKA.corrImpl, habC, hguard.1, hguard.2, hγC, hcorr]
        exact LeComp.pure (Or.inl rfl)

@[expose] def transmitRawBase {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (Δ qep : ℕ)
    (arg : Party × M × Option CCoins) :
    EM tspec Γv T Sv SSv RSv M E HS (Option (Header T × E)) := do
  let es ← get
  if es.abort || es.g.win then return none
  match es.g.epMgmt Δ qep arg.1 arg.2.2.isSome with
  | none => return none
  | some s₁ =>
    match ← liftH (vSend hk s₁ arg.1 (s₁.st arg.1) arg.2.1 none arg.2.2) with
    | none => abortE; return none
    | some (st', c) =>
      modify fun es =>
        { es with g := s₁.record Δ arg.1 st' ⟨⟨arg.1, s₁.epoch arg.1, s₁.idx arg.1 + 1⟩, arg.2.1, c⟩ false }
      return some c

private def postSendRawGen {Γv Sv HS : Type} (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ)
    (P : Party) (m_msg : M) (bad : Bool)
    (es : EState (VP Γv T Sv SS RS) M (Header T × E) HS)
    (res : Option (Γv × T × Sv × SS) × HS) :
    Option (Header T × E) × EState (VP Γv T Sv SS RS) M (Header T × E) HS :=
  match res.1 with
  | none => (none, { es with h := res.2, abort := true })
  | some (γ', Tm, σ', ss) =>
    let m := es.g.epoch P + 1; let h : Header T := (m, some Tm); let fe := fs.send ss h m_msg
    let st' : VP Γv T Sv SS RS :=
      { es.g.st P with tcur := m, γ := γ', curCkaMsg := some Tm, root := σ', vS := some fe.1 }
    let rcd : Record M (Header T × E) := ⟨⟨P, m, 1⟩, m_msg, (h, fe.2)⟩
    (some (h, fe.2), { es with g := (epMgmtNew es.g (2 + Δcka) P bad).record (2 + Δcka) P st' rcd false, h := res.2 })

private theorem step_transmitRaw_new {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γv Sv HS Gs : Type}
    (impl : QueryImpl (unifSpec + tspec) (StateT Gs ProbComp))
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SS RS)
    (hfsSend : ∀ ctx P t0 ss h m r, hk.fsSend ctx P t0 ss h m r = pure (some (fs.send ss h m)))
    (P : Party) (m_msg : M) (r : Option CCoins)
    (es : EState (VP Γv T Sv SS RS) M (Header T × E) HS) (gs : Gs)
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hid : (es.g.st P).id = P) (htcur : (es.g.st P).tcur = es.g.epoch P)
    (hsend : P.sendsIn (es.g.epoch P + 1) = true) (hqep : ¬ qep < es.g.epoch P + 1) :
    (simulateQ impl ((transmitRawBase hk (2 + Δcka) qep (P, m_msg, r)).run es)).run gs =
      (simulateQ impl
        ((hk.startSend (epMgmtNew es.g (2 + Δcka) P r.isSome)
          P (es.g.epoch P + 1) (es.g.st P).γ (es.g.st P).root r).run es.h)).run gs >>=
        fun out => pure (postSendRawGen fs Δcka P m_msg r.isSome es out.1, out.2) := by
  have hep := epMgmt_eq_epMgmtNew es.g (2 + Δcka) qep P r.isSome hsend hqep
  run_step [transmitRawBase, hab, hwin, hep, vSend, hfsSend, epMgmtNew_st, hid, htcur, hsend, run_liftH]
  congr 1; funext ⟨⟨ans, h'⟩, gs'⟩
  rcases ans with _ | ⟨γ', Tm, σ', ss⟩ <;>
    run_step [postSendRawGen, abortE, FSAEADScheme.send, hid, hab, epMgmtNew_st, htcur]

private theorem postSend_sync_new_gen (P : Party) (m_msg : M) (bad : Bool)
    {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp)
    (hP0 : HSt) (hP0_cache : ops.cache hP0 = ops.cache esP.h)
    (hP0_cr : ops.corrRoot hP0 = ops.corrRoot esP.h) (hP0_ext : ops.extraInv hP0)
    (γP' : Γ) (Tm : T) (Im : I) (sc' : CKAGs) (sp' : PRNGGs)
    (hsend : P.sendsIn (esC.g.epoch P + 1) = true) (hqep_m : esC.g.epoch P + 1 ≤ qep)
    (hb_sc' : sc'.b = true) (hb_sp' : sp'.b = false)
    (hcka' : localCKA (mo0 tL) Δcka (esC.g.epoch P) = false →
      sc'.st P = γP' ∧ sc'.epoch P = esC.g.epoch P + 1 ∧
      sc'.st P.other = (esP.g.st P.other).γ ∧ sc'.epoch P.other = esC.g.epoch P ∧
      sc'.lastMsg = some Tm)
    (hprng_before : esC.g.epoch P + 1 < healEpoch tL →
      sp'.σ = (prng.up (esC.g.st P).root Im).1 ∧ sp'.corr = true ∧ sp'.prng = false ∧ sp'.prf = false)
    (hpre' : esC.g.epoch P + 1 < healEpoch tL →
      postLeak tL (epMgmtNew esC.g (2 + Δcka) P bad) = false ∧ ops.corrRoot esP.h = none) :
    let m := esC.g.epoch P + 1; let p := prng.up (esC.g.st P).root Im
    let resC : Option (Option Γ × T × Sig × SS) × CKAState T I :=
      (some (if localCKA (mo0 tL) Δcka m then some γP' else none, Tm, p.1, fs.initSender p.2),
        { cache := Function.update esC.h.cache m (some (Tm, Im)) })
    let resP : Option (Γ × T × Option Sig × SS) × HSt :=
      (some (γP', Tm, some p.1, fs.initSender p.2), ops.updCache hP0 m (some (Tm, some p.1, p.2)))
    StepRelBaseGen ops prng Δcka qep tL
      (postSendRawGen fs Δcka P m_msg bad esC resC, sc')
      (postSendRawGen fs Δcka P m_msg bad esP resP, sp') := by
  intro m p resC resP
  have hsync := hS.sync
  have hepP : esP.g.epoch P = esC.g.epoch P := congrFun (eraseSt_epoch hsync.g_eq) P
  obtain ⟨hO_ep, _, _⟩ := hsync.ping_pong_synced P hsend
  let fe := fs.send (fs.initSender p.2) (m, some Tm) m_msg
  have hsync' := hsync.record_new_epoch P bad γP' Tm Im fe.1 m_msg fe.2 sc' sp' hsend
    hb_sc' hb_sp' hcka' (fun hlt _ => hprng_before (by simpa [mo0_tStar] using hlt))
    (fun hlt hfalse => by
      have hlt' : esC.g.epoch P + 1 < healEpoch tL := by simpa [mo0_tStar] using hlt
      cases tL with
      | none => simp [healEpoch] at hlt'
      | some l => simp [mo0_tL, mo0_tH, healEpoch] at hlt' hfalse; bound_solve)
    (fun heq hfalse => by
      have heq' : esC.g.epoch P + 1 = healEpoch tL := by simpa [mo0_tStar] using heq
      cases tL with
      | none => simp [healEpoch] at heq'
      | some l => simp [mo0_tL, mo0_tStar, mo0_tH] at hfalse)
  have hkr : (if knownRoot (mo0 tL) m then some p.1 else none) = some p.1 := by
    simp [knownRoot_mo0]
  dsimp only [StepRelBaseGen, resC, resP, postSendRawGen]; simp only [hepP, m]
  refine Or.inr ⟨trivial, ⟨?_, fun Q => ?_, fun hlt => ?_, ops.extraInv_updCache _ _ _ hP0_ext⟩⟩
  · simpa [projPGen, ops.cache_updCache, hP0_cache, hkr, m, p, fe] using hsync'
  · dsimp only [GameState.record]; rw [epMgmtNew_epoch]
    rcases party_eq_or_eq_other Q P with rfl | rfl
    · simp [m, hqep_m]
    · simp [Party.other_ne, hS.epoch_le_qep P.other]
  · dsimp only [GameState.record] at hlt; rw [epMgmtNew_epoch, max_epoch_update_succ hO_ep] at hlt
    obtain ⟨hpl', hcr'⟩ := hpre' hlt
    exact ⟨hpl', (ops.corrRoot_updCache _ _ _).trans (hP0_cr.trans hcr')⟩

private theorem pre_tH_prng_data_gen {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    {P : Party} {bad : Bool}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp)
    (hsend : P.sendsIn (esC.g.epoch P + 1) = true) (hle : esC.g.epoch P + 1 ≤ healEpoch tL)
    (hbad : bad = false ∨ esC.g.epoch P + 1 + 2 ≤ healEpoch tL) :
    postLeak tL (epMgmtNew esC.g (2 + Δcka) P bad) = false ∧
    postLeak tL (epMgmtNew esP.g (2 + Δcka) P bad) = false ∧
    ops.corrRoot esP.h = none ∧
    sp.σ = (esC.g.st P).root ∧ sp.corr = true ∧ sp.prng = false ∧ sp.prf = false := by
  have hsync := hS.sync
  obtain ⟨_, hmax0, hroot0⟩ := hsync.ping_pong_synced P hsend
  have hmax_lt : max (esC.g.epoch .A) (esC.g.epoch .B) < healEpoch tL := by bound_solve
  obtain ⟨hpl0, hcr0⟩ := hS.pre_tH hmax_lt
  have hplC := postLeak_epMgmtNew_false (2 + Δcka) P bad hpl0 hbad
  have hplP : postLeak tL (epMgmtNew esP.g (2 + Δcka) P bad) = false := by
    have htL_eq := eraseSt_tL (eraseSt_epMgmtNew (show eraseSt esP.g = eraseSt esC.g from hsync.g_eq) (2 + Δcka) P bad)
    simpa [postLeak, htL_eq] using hplC
  have htL_some : tL.isSome = true := by
    cases tL with | none => simp [healEpoch] at hmax_lt | some _ => rfl
  obtain ⟨hσ, hcorr, hprng, hprf⟩ := hsync.prng_before_tH (by simpa [mo0] using hmax_lt)
    (by simp [mo0_tL, mo0_tH, htL_some, hmax_lt])
  have hroot_max : (esC.g.st (Party.senderOf (max (esC.g.epoch .A) (esC.g.epoch .B)))).root =
      (esC.g.st P).root := by
    rcases party_eq_or_eq_other (Party.senderOf (max (esC.g.epoch .A) (esC.g.epoch .B))) P with h | h
    · rw [h]
    · rw [h, hroot0]
  rw [hroot_max] at hσ
  exact ⟨hplC, hplP, hcr0, hσ, hcorr, hprng, hprf⟩

private theorem leComp_startSend_coins_gen
    (hSpec : BaseHooksSpec ops cka prng fs Δcka qep tL inRecv hkP)
    (P : Party) (m_msg : M) (bad : Bool)
    {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp) (coins : CCoins) (sc' : CKAGs)
    (hsend : P.sendsIn (esC.g.epoch P + 1) = true) (hqep_m : esC.g.epoch P + 1 ≤ qep)
    (hnot_tH : (tL.isSome && decide (esC.g.epoch P + 1 = healEpoch tL)) = false)
    (hbad : esC.g.epoch P + 1 < healEpoch tL → bad = false ∨ esC.g.epoch P + 1 + 2 ≤ healEpoch tL)
    (hb_sc' : sc'.b = true)
    (hcka' : localCKA (mo0 tL) Δcka (esC.g.epoch P) = false →
      sc'.st P = (cka.send (esP.g.st P).γ coins).1 ∧ sc'.epoch P = esC.g.epoch P + 1 ∧
      sc'.st P.other = (esP.g.st P.other).γ ∧ sc'.epoch P.other = esC.g.epoch P ∧
      sc'.lastMsg = some (cka.send (esP.g.st P).γ coins).2.1) :
    let m := esC.g.epoch P + 1; let c_cka := cka.send (esP.g.st P).γ coins
    let p := prng.up (esC.g.st P).root c_cka.2.2
    let resC : Option (Option Γ × T × Sig × SS) × CKAState T I :=
      (some (if localCKA (mo0 tL) Δcka m then some c_cka.1 else none, c_cka.2.1, p.1, fs.initSender p.2),
        { cache := Function.update esC.h.cache m (some (c_cka.2.1, c_cka.2.2)) })
    let pl := postLeak tL (epMgmtNew esP.g (2 + Δcka) P bad)
    LeComp (StepRelBaseGen ops prng Δcka qep tL)
      (pure (postSendRawGen fs Δcka P m_msg bad esC resC, sc'))
      ((simulateQ (pImpl prng) ((hSpec.startSendBody m pl (esP.g.st P).γ (esP.g.st P).root coins).run
          (hSpec.preSend m pl esP.h))).run sp >>=
        fun out => pure (postSendRawGen fs Δcka P m_msg bad esP out.1, out.2)) := by
  intro m c_cka p resC pl
  let hP0 := hSpec.preSend m pl esP.h
  obtain ⟨hP0_cache, hP0_cr, hP0_ext⟩ := hSpec.preSend_props m pl esP.h hS.extra
  have hsync := hS.sync; have hrootP0 := hS.root_P_eq P
  by_cases hgt : healEpoch tL < m
  · rw [hrootP0, hSpec.startSendBody_gt m pl (esP.g.st P).γ (esC.g.st P).root coins hP0 sp hgt, pure_bind]
    exact LeComp.pure (postSend_sync_new_gen P m_msg bad hS hP0 hP0_cache hP0_cr hP0_ext
      c_cka.1 c_cka.2.1 c_cka.2.2 sc' sp hsend hqep_m hb_sc' hsync.b_P hcka'
      (fun _ => by bound_solve) (fun _ => by bound_solve))
  · have hne_tH : m ≠ healEpoch tL := fun heq => by
      cases htL : tL with
      | none => rw [htL, healEpoch_none_eq] at heq; bound_solve
      | some l => simp [htL, m, heq] at hnot_tH
    have hlt : m < healEpoch tL := by bound_solve
    obtain ⟨hplC, hpl_eq, hcr0, hσ, hcorr, hprng, hprf⟩ :=
      pre_tH_prng_data_gen hS hsend (Nat.le_of_lt hlt) (hbad hlt)
    rw [hrootP0, hSpec.startSendBody_lt m pl (esP.g.st P).γ (esC.g.st P).root coins hP0 sp
      hlt hpl_eq (hP0_cr.trans hcr0) hσ hsync.b_P hcorr hprng hprf, pure_bind]
    exact LeComp.pure (postSend_sync_new_gen P m_msg bad hS hP0 hP0_cache hP0_cr hP0_ext
      c_cka.1 c_cka.2.1 c_cka.2.2 sc' { sp with σ := p.1, corr := true }
      hsend hqep_m hb_sc' hsync.b_P hcka'
      (fun _ => ⟨rfl, rfl, hprng, hprf⟩) (fun _ => ⟨hplC, hcr0⟩))

private theorem leComp_transmit_new_base_gen
    (hSpec : BaseHooksSpec ops cka prng fs Δcka qep tL inRecv hkP)
    (P : Party) (m_msg : M) (r : Option CCoins)
    {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp)
    (hsend : P.sendsIn (esC.g.epoch P + 1) = true) (hqep_m : esC.g.epoch P + 1 ≤ qep) :
    LeComp (StepRelBaseGen ops prng Δcka qep tL)
      ((simulateQ (cImpl cka Δcka (mo0 tL).tH)
          (((hooksCKA cka prng fs Δcka (mo0 tL)).startSend (epMgmtNew esC.g (2 + Δcka) P r.isSome)
            P (esC.g.epoch P + 1) (esC.g.st P).γ (esC.g.st P).root r).run esC.h)).run sc >>=
        fun out => pure (postSendRawGen fs Δcka P m_msg r.isSome esC out.1, out.2))
      ((simulateQ (pImpl prng)
          ((hkP.startSend (epMgmtNew esP.g (2 + Δcka) P r.isSome)
            P (esP.g.epoch P + 1) (esP.g.st P).γ (esP.g.st P).root r).run esP.h)).run sp >>=
        fun out => pure (postSendRawGen fs Δcka P m_msg r.isSome esP out.1, out.2)) := by
  have hsync := hS.sync
  have hepP : esP.g.epoch P = esC.g.epoch P := congrFun (eraseSt_epoch hsync.g_eq) P
  let m := esC.g.epoch P + 1
  let mkResC : Γ → T → I → Option (Option Γ × T × Sig × SS) × CKAState T I := fun γ' Tm Im =>
    let p := prng.up (esC.g.st P).root Im
    (some (if localCKA (mo0 tL) Δcka m then some γ' else none, Tm, p.1, fs.initSender p.2),
      { cache := Function.update esC.h.cache m (some (Tm, Im)) })
  by_cases hloc : localCKA (mo0 tL) Δcka (esC.g.epoch P) = true
  · have hloc_m := localCKA_mono (mo0 tL) Δcka hloc (Nat.le_succ _)
    have htH_lt := localCKA_tH_lt hloc
    have hnot_tH : (tL.isSome && decide (esC.g.epoch P + 1 = healEpoch tL)) = false := by
      simp [show esC.g.epoch P + 1 ≠ healEpoch tL by bound_solve]
    have hγC : (esC.g.st P).γ = some (esP.g.st P).γ := by simp [hsync.γ_C P, hloc]
    rcases r with _ | coins
    · simp only [Option.isSome_none]
      have hC : (simulateQ (cImpl cka Δcka (mo0 tL).tH)
          (((hooksCKA cka prng fs Δcka (mo0 tL)).startSend (epMgmtNew esC.g (2 + Δcka) P false)
            P m (esC.g.st P).γ (esC.g.st P).root none).run esC.h)).run sc =
          ($ᵗ CCoins : ProbComp CCoins) >>= fun coins =>
            let c := cka.send (esP.g.st P).γ coins; pure (mkResC c.1 c.2.1 c.2.2, sc) := by
        run_step [hooksCKA, cacheC, hγC, hloc_m, m, mkResC]
      rw [hC, hepP, hSpec.hkP_startSend_none, bind_assoc, bind_assoc]
      exact LeComp.sample_bind ($ᵗ CCoins) fun coins _ => by
        rw [pure_bind]
        exact leComp_startSend_coins_gen hSpec P m_msg false hS coins sc
          hsend hqep_m hnot_tH (fun _ => Or.inl rfl) hsync.b_C (fun h => by simp [hloc] at h)
    · simp only [Option.isSome_some]
      let c := cka.send (esP.g.st P).γ coins
      have hC : (simulateQ (cImpl cka Δcka (mo0 tL).tH)
          (((hooksCKA cka prng fs Δcka (mo0 tL)).startSend (epMgmtNew esC.g (2 + Δcka) P true)
            P m (esC.g.st P).γ (esC.g.st P).root (some coins)).run esC.h)).run sc =
          pure (mkResC c.1 c.2.1 c.2.2, sc) := by
        run_step [hooksCKA, cacheC, hγC, hloc_m, m, c, mkResC]
      rw [hC, pure_bind, hepP, hSpec.hkP_startSend_some]
      exact leComp_startSend_coins_gen hSpec P m_msg true hS coins sc
        hsend hqep_m hnot_tH (fun _ => by bound_solve) hsync.b_C (fun h => by simp [hloc] at h)
  · simp only [Bool.not_eq_true] at hloc
    have hγC : (esC.g.st P).γ = none := by simp [hsync.γ_C P, hloc]
    have htL_none : (mo0 tL).tL.isNone = false := by cases tL <;> simp [localCKA] at hloc ⊢
    have htL_some : tL.isSome = true := by cases tL <;> simp_all [mo0]
    have htL_ne : tL ≠ none := Option.isSome_iff_ne_none.mp htL_some
    have htL_isNone : tL.isNone = false := by cases tL <;> simp_all
    obtain ⟨hsc_stP, hsc_epP⟩ := hsync.cka_st P (Or.inl hloc)
    obtain ⟨hsc_stO, hsc_epO⟩ := hsync.cka_st P.other (Or.inr (by simpa using hloc))
    obtain ⟨hO_ep, _, _⟩ := hsync.ping_pong_synced P hsend
    have hcanS : sc.canSend P = true := by
      simp [_root_.CryptoGames.CKA.GameState.canSend, hsc_epP, hsc_epO, hO_ep, hsend]
    have hafterS : ∀ coins,
        let c := cka.send (esP.g.st P).γ coins; let sc' := sc.afterSend P c.1 c.2.1
        sc'.st P = c.1 ∧ sc'.epoch P = esC.g.epoch P + 1 ∧
        sc'.st P.other = (esP.g.st P.other).γ ∧ sc'.epoch P.other = esC.g.epoch P ∧
        sc'.lastMsg = some c.2.1 := fun coins => by
      simp [_root_.CryptoGames.CKA.GameState.afterSend, Party.other_ne,
        hsc_epP, hsc_stO, hsc_epO, hO_ep]
    rcases r with _ | coins
    · simp only [Option.isSome_none]
      by_cases heq_tH : esC.g.epoch P + 1 = healEpoch tL
      · have hC : (simulateQ (cImpl cka Δcka (mo0 tL).tH)
            (((hooksCKA cka prng fs Δcka (mo0 tL)).startSend (epMgmtNew esC.g (2 + Δcka) P false)
              P m (esC.g.st P).γ (esC.g.st P).root none).run esC.h)).run sc =
            ($ᵗ CCoins : ProbComp CCoins) >>= fun coins => ($ᵗ I : ProbComp I) >>= fun I₁ =>
              let c := cka.send (esP.g.st P).γ coins
              pure (mkResC c.1 c.2.1 I₁, sc.afterSend P c.1 c.2.1) := by
          by_cases hΔ : Δcka = 0 <;>
            run_step [hooksCKA, cacheC, liftC, _root_.CryptoGames.CKA.challQuery,
              _root_.CryptoGames.CKA.corrQuery, cImpl, _root_.CryptoGames.CKA.oracleImpl,
              _root_.CryptoGames.CKA.challImpl, _root_.CryptoGames.CKA.corrImpl,
              _root_.CryptoGames.CKA.GameState.afterSend, _root_.CryptoGames.CKA.GameState.finished,
              localCKA, mo0_tL, mo0_tH, htL_ne, htL_none, hγC, heq_tH, hcanS, hsc_epP, hsc_stP,
              hsync.b_C, hΔ, m, mkResC]
        rw [hC, hepP, hSpec.hkP_startSend_none, bind_assoc, bind_assoc]
        obtain ⟨_, hpl_eq, hcr0, hσ, hcorr, hprng, hprf⟩ :=
          pre_tH_prng_data_gen hS hsend (by bound_solve) (Or.inl rfl)
        let pl := postLeak tL (epMgmtNew esP.g (2 + Δcka) P false)
        let hP0 := hSpec.preSend m pl esP.h
        obtain ⟨hP0_cache, hP0_cr, hP0_ext⟩ := hSpec.preSend_props m pl esP.h hS.extra
        refine LeComp.sample_bind ($ᵗ CCoins) fun coins _ => ?_
        let c := cka.send (esP.g.st P).γ coins
        rw [hS.root_P_eq P, hSpec.startSendBody_eq m pl (esP.g.st P).γ (esC.g.st P).root coins
          hP0 sp htL_some heq_tH hpl_eq (hP0_cr.trans hcr0) hσ hsync.b_P hcorr hprng hprf,
          bind_assoc, bind_assoc]
        exact LeComp.sample_bind ($ᵗ I) fun I₁ _ => by
          rw [pure_bind, pure_bind]
          exact LeComp.pure (postSend_sync_new_gen P m_msg false hS hP0 hP0_cache hP0_cr hP0_ext
            c.1 c.2.1 I₁ (sc.afterSend P c.1 c.2.1)
            { sp with σ := (prng.up (esC.g.st P).root I₁).1, corr := true, prng := true }
            hsend hqep_m hsync.b_C hsync.b_P (fun _ => hafterS coins)
            (fun _ => by bound_solve) (fun _ => by bound_solve))
      · have hC : (simulateQ (cImpl cka Δcka (mo0 tL).tH)
            (((hooksCKA cka prng fs Δcka (mo0 tL)).startSend (epMgmtNew esC.g (2 + Δcka) P false)
              P m (esC.g.st P).γ (esC.g.st P).root none).run esC.h)).run sc =
            ($ᵗ CCoins : ProbComp CCoins) >>= fun coins =>
              let c := cka.send (esP.g.st P).γ coins
              pure (mkResC c.1 c.2.1 c.2.2, sc.afterSend P c.1 c.2.1) := by
          by_cases hfin : healEpoch tL + Δcka ≤ m <;>
            run_step [hooksCKA, cacheC, liftC, _root_.CryptoGames.CKA.sendQuery,
              _root_.CryptoGames.CKA.corrQuery, cImpl, _root_.CryptoGames.CKA.oracleImpl,
              _root_.CryptoGames.CKA.sendImpl, _root_.CryptoGames.CKA.corrImpl,
              _root_.CryptoGames.CKA.GameState.afterSend, _root_.CryptoGames.CKA.GameState.finished,
              localCKA, mo0_tL, mo0_tH, htL_isNone, hγC, heq_tH, hcanS, hsc_epP, hsc_stP,
              hfin, m, mkResC]
        rw [hC, hepP, hSpec.hkP_startSend_none, bind_assoc, bind_assoc]
        exact LeComp.sample_bind ($ᵗ CCoins) fun coins _ => by
          rw [pure_bind]
          exact leComp_startSend_coins_gen hSpec P m_msg false hS coins _
            hsend hqep_m (by simp [heq_tH]) (fun _ => Or.inl rfl) hsync.b_C (fun _ => hafterS coins)
    · simp only [Option.isSome_some]
      by_cases hbad_ok : healEpoch tL < esC.g.epoch P + 1 + 2
      · have hC : (simulateQ (cImpl cka Δcka (mo0 tL).tH)
            (((hooksCKA cka prng fs Δcka (mo0 tL)).startSend (epMgmtNew esC.g (2 + Δcka) P true)
              P m (esC.g.st P).γ (esC.g.st P).root (some coins)).run esC.h)).run sc =
            pure ((none, esC.h), sc) := by
          run_step [hooksCKA, liftC, _root_.CryptoGames.CKA.sendWithAdversaryCoinsQuery, cImpl,
            _root_.CryptoGames.CKA.oracleImpl, _root_.CryptoGames.CKA.sendWithAdversaryCoinsImpl,
            mo0_tH, hγC, hcanS, hsc_epP, hbad_ok, m]
        rw [hC, pure_bind]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      · have hfin : ¬ (healEpoch tL + Δcka ≤ m) := by bound_solve
        let c := cka.send (esP.g.st P).γ coins; let sc' := sc.afterSend P c.1 c.2.1
        have hC : (simulateQ (cImpl cka Δcka (mo0 tL).tH)
            (((hooksCKA cka prng fs Δcka (mo0 tL)).startSend (epMgmtNew esC.g (2 + Δcka) P true)
              P m (esC.g.st P).γ (esC.g.st P).root (some coins)).run esC.h)).run sc =
            pure (mkResC c.1 c.2.1 c.2.2, sc') := by
          run_step [hooksCKA, cacheC, liftC, _root_.CryptoGames.CKA.sendWithAdversaryCoinsQuery,
            cImpl, _root_.CryptoGames.CKA.oracleImpl, _root_.CryptoGames.CKA.sendWithAdversaryCoinsImpl,
            localCKA, mo0_tL, mo0_tH, htL_isNone, hγC, hcanS, hsc_epP, hsc_stP,
            hbad_ok, hfin, m, c, sc', mkResC]
        rw [hC, pure_bind, hepP, hSpec.hkP_startSend_some]
        exact leComp_startSend_coins_gen hSpec P m_msg true hS coins sc'
          hsend hqep_m (by simp [show esC.g.epoch P + 1 ≠ healEpoch tL by bound_solve])
          (fun _ => Or.inr (by bound_solve)) hsync.b_C (fun _ => hafterS coins)

theorem leComp_transmitRaw_base_gen
    (hSpec : BaseHooksSpec ops cka prng fs Δcka qep tL inRecv hkP)
    (arg : Party × M × Option CCoins)
    {esC : EsC} {sc : CKAGs} {esP : EsPGen HSt} {sp : PRNGGs}
    (hS : SyncBaseGen ops prng Δcka qep tL esC sc esP sp) :
    LeComp (StepRelBaseGen ops prng Δcka qep tL)
      ((simulateQ (cImpl cka Δcka (healEpoch tL)) ((transmitRawBase hkCG (2 + Δcka) qep arg).run esC)).run sc)
      ((simulateQ (pImpl prng) ((transmitRawBase hkP (2 + Δcka) qep arg).run esP)).run sp) := by
  rcases arg with ⟨P, m_msg, r⟩
  have hsync := hS.sync; have hg_eq : eraseSt esP.g = eraseSt esC.g := hsync.g_eq
  have hwin := eraseSt_win hg_eq; have hepP := congrFun (eraseSt_epoch hg_eq) P
  have habC := hsync.abort_C; have habP : esP.abort = false := hsync.abort_P
  by_cases hwin0 : esC.g.win = true
  · run_step [transmitRawBase, habC, habP, hwin, hwin0]; exact LeComp.pure (Or.inr ⟨rfl, hS⟩)
  · simp only [Bool.not_eq_true] at hwin0
    by_cases hsend : P.sendsIn (esC.g.epoch P + 1) = true
    · by_cases hqep : qep < esC.g.epoch P + 1
      · have hqep_le : qep ≤ esC.g.epoch P := by bound_solve
        run_step [transmitRawBase, GameState.epMgmt, habC, habP, hwin, hwin0, hepP, hsend, hqep_le]
        exact LeComp.pure (Or.inr ⟨rfl, hS⟩)
      · rw [step_transmitRaw_new (cImpl cka Δcka (healEpoch tL)) hkCG hkCG_fsSend
              P m_msg r esC sc habC hwin0 (hsync.id_C P) (hsync.tcur_C P) hsend hqep,
            step_transmitRaw_new (pImpl prng) hkP hSpec.hkP_fsSend
              P m_msg r esP sp habP (hwin.trans hwin0) (hsync.id_P P)
              ((hsync.tcur_P P).trans hepP.symm) (hepP ▸ hsend) (hepP ▸ hqep),
            hkCG_startSend]
        simpa only [mo0_tH] using leComp_transmit_new_base_gen hSpec P m_msg r hS hsend (Nat.not_lt.mp hqep)
    · simp only [Bool.not_eq_true] at hsend
      have hidxP := congrFun (eraseSt_idx hg_eq) P
      have hidC := hsync.id_C P; have hidP : (esP.g.st P).id = P := hsync.id_P P
      have htcurC := hsync.tcur_C P
      have htcurP : (esP.g.st P).tcur = esP.g.epoch P := (hsync.tcur_P P).trans hepP.symm
      have hvSP : (esP.g.st P).vS = (esC.g.st P).vS := hsync.vS_eq P
      have hTcurP : (esP.g.st P).curCkaMsg = (esC.g.st P).curCkaMsg := hsync.Tcur_eq P
      have hsend0 := sendsIn_of_succ_false hsend
      have hqep : ¬ (qep < esC.g.epoch P) := Nat.not_lt.mpr (hS.epoch_le_qep P)
      rcases hvS : (esC.g.st P).vS with _ | v
      · have hst_eq : ∀ {Γv Sv} (st : VP Γv T Sv SS RS), st.vS = none → { st with vS := none } = st :=
          fun ⟨_, _, _, _, _, _, _⟩ h => by cases h; rfl
        have hstC := hst_eq (esC.g.st P) hvS
        have hstP := hst_eq (esP.g.st P) (hvSP.trans hvS)
        run_step [transmitRawBase, vSend, run_liftH, GameState.epMgmt, habC, habP, hwin, hwin0,
          hepP, hidxP, hsend, hqep, hidC, hidP, htcurC, htcurP, hvSP, hvS, hTcurP]
        have hRec := hsync.record_same_epoch P none m_msg default hsend0
        exact LeComp.pure (Or.inr ⟨rfl, ⟨by simpa [hstC, hstP, habC, habP] using hRec,
          hS.epoch_le_qep, fun hlt => hS.pre_tH (by simpa [GameState.record] using hlt), hS.extra⟩⟩)
      · let fe := fs.send v (esC.g.epoch P, (esC.g.st P).curCkaMsg) m_msg
        run_step [transmitRawBase, vSend, run_liftH, hSpec.hkP_fsSend,
          GameState.epMgmt, habC, habP, hwin, hwin0, hepP, hidxP, hsend, hqep, hidC, hidP,
          htcurC, htcurP, hvSP, hvS, hTcurP]
        have hRec := hsync.record_same_epoch P (some fe.1) m_msg fe.2 hsend0
        exact LeComp.pure (Or.inr ⟨rfl,
          ⟨by simpa [hidC, hidP, htcurC, htcurP, hepP, habC, habP, hTcurP, fe] using hRec,
            hS.epoch_le_qep, fun hlt => hS.pre_tH (by simpa [GameState.record] using hlt), hS.extra⟩⟩)

theorem base_branch_le_of_run (ops : BaseStOps HSt T Sig K I)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ) (tL : Option ℕ)
    (h0 : HSt) (hcache0 : ops.cache h0 = fun _ => none) (hcr0 : ops.corrRoot h0 = none)
    (hext0 : ops.extraInv h0)
    (spNone : KR → PRNGGs) (hbNone : ∀ kr, (spNone kr).b = false)
    (runC : EsC → CKAGs → ProbComp Bool) (runP : EsPGen HSt → PRNGGs → ProbComp Bool)
    (hRunLe : ∀ esC sc esP sp, SyncBaseGen ops prng Δcka qep tL esC sc esP sp →
      𝒟[runC esC sc] {true} ≤ 𝒟[runP esP sp] {true})
    (lhs rhs : ProbComp Bool)
    (hL_none : tL = none → lhs = ($ᵗ KC >>= fun kc_ext => $ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
      runC (initES_C cka prng fs lam none kr kc) (_root_.CryptoGames.CKA.initState cka kc_ext true)))
    (hL_some : ∀ l, tL = some l → lhs = ($ᵗ KC >>= fun kc => $ᵗ KR >>= fun kr =>
      runC (initES_C cka prng fs lam (some l) kr kc) (_root_.CryptoGames.CKA.initState cka kc true)))
    (hR_none : tL = none → rhs = ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
      let out := prng.up (prng.init kr) lam
      let vp := mkParties (T := T) (cka.initA kc) (cka.initB kc) (some out.1)
        (fs.initSender out.2) (fs.initReceiver out.2)
      runP { g := { st := fun P => match P with | .A => vp.1 | .B => vp.2, b := false }, h := h0 }
        (spNone kr)))
    (hR_some : ∀ l, tL = some l → rhs = ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
      let out := prng.up (prng.init kr) lam
      let vp := mkParties (T := T) (cka.initA kc) (cka.initB kc) (some out.1)
        (fs.initSender out.2) (fs.initReceiver out.2)
      runP { g := { st := fun P => match P with | .A => vp.1 | .B => vp.2, b := false }, h := h0 }
        (initSP prng lam (some l) kr))) :
    𝒟[lhs] {true} ≤ 𝒟[rhs] {true} := by
  have hP : ∀ {α : Type} {f g : Party → α}, f .A = g .A → f .B = g .B → ∀ P, f P = g P :=
    fun hA hB P => by cases P <;> assumption
  rcases tL with _ | l
  · have hR' := (congrArg (fun μ => μ {true}) (OracleComp.evalDist_bind_const ($ᵗ KC) rhs)).symm
    rw [hL_none rfl, hR', hR_none rfl]
    exact OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
      fun kc_ext _ => OracleComp.evalDist_bind_apply_mono_of_support _ _ _
        (MeasurableSet.singleton true) fun kr _ => OracleComp.evalDist_bind_apply_mono_of_support _
        _ _ (MeasurableSet.singleton true) fun kc _ =>
        hRunLe _ _ _ _ ⟨⟨rfl, rfl, rfl, hbNone kr, rfl, hP rfl rfl, hP rfl rfl, hP rfl rfl,
          hP rfl rfl, hP rfl rfl, hP rfl rfl, hP rfl rfl, hP rfl rfl,
          (fun P => by cases P <;> simp [initES_C, mkParties, knownRoot_mo0]),
          (fun _ h => by simp [localCKA, initES_C] at h),
          (fun _ hr => by simp [initES_C] at hr), (fun _ hp => by simp [initES_C] at hp), rfl,
          (fun _ _ => ⟨rfl, by simp [hcache0]⟩), Or.inl ⟨rfl, rfl⟩,
          (fun h => by simp [initES_C] at h), (fun h => by simp [initES_C] at h),
          (fun _ h => by change 0 + 1 = 0 at h; bound_solve)⟩,
          fun _ => Nat.zero_le qep, fun h => by simp [initES_C] at h, hext0⟩
  · rw [hL_some l rfl, hR_some l rfl, OracleComp.evalDist_bind_bind_swap ($ᵗ KR) ($ᵗ KC)]
    exact OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
      fun kc _ => OracleComp.evalDist_bind_apply_mono_of_support _ _ _
        (MeasurableSet.singleton true) fun kr _ =>
        hRunLe _ _ _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, hP rfl rfl, hP rfl rfl, hP rfl rfl, hP rfl rfl,
          hP rfl rfl, hP rfl rfl, hP rfl rfl,
          (fun P => by cases P <;> simp [initES_C, mkParties, localCKA]),
          (fun P => by cases P <;> simp [initES_C, mkParties, knownRoot_mo0]),
          (fun P _ => by cases P <;> exact ⟨rfl, rfl⟩),
          (fun _ hr => by simp [initES_C] at hr), (fun _ hp => by simp [initES_C] at hp), rfl,
          (fun _ _ => ⟨rfl, by simp [hcache0]⟩), Or.inl ⟨rfl, rfl⟩,
          (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩), (fun _ h => by simp [initES_C] at h),
          (fun h => by change 0 = l + 2 at h; bound_solve)⟩,
          fun _ => Nat.zero_le qep, fun _ => ⟨rfl, hcr0⟩, hext0⟩

end GenericSteps

end SharedBaseEngine

/-! ### 3. `BucketPRNGAuth` Instantiation & Public Bridge -/

section PublicBridge

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

open _root_.CryptoGames.SM.Construction.AuthL10
  (Sync cImpl pImpl localCKA eraseSt eraseSt_win eraseSt_corrAllowed eraseSt_authOK
   simulateQ_sampleT_run initES_C initSP initSP_zero)
open _root_.CryptoGames.SM.Construction.AuthL11 (LeComp run_liftH)

local macro "run_step" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [-Prod.mk.injEq, StateT.lift, StateT.run_bind, StateT.run_get, StateT.run_set,
    StateT.run_pure, StateT.run_modify, simulateQ_bind, simulateQ_query, simulateQ_pure,
    map_eq_bind_pure_comp, pure_bind, bind_assoc, Bool.false_eq_true, ↓reduceIte, $xs,*])

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}

private def authBaseOps : BaseStOps (PRNGBucketAuthState T Sig K I) T Sig K I where
  cache := PRNGBucketAuthState.cache
  corrRoot := PRNGBucketAuthState.corrRoot
  updCache h e v := { h with cache := Function.update h.cache e v }
  extraInv _ := True
  cache_updCache _ _ _ := rfl
  corrRoot_updCache _ _ _ := rfl
  extraInv_updCache _ _ _ _ := trivial

private def authBaseHooksSpec [DecidableEq T] [DecidableEq I]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) :
    BaseHooksSpec (M := M) (E := E) authBaseOps cka prng fs Δcka qep tL
      (lastLeakGuessAdmissible (2 + Δcka) tL)
      (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL (healEpoch tL)) where
  hkP_fsSend _ _ _ _ _ _ _ := rfl
  hkP_fsRecv _ _ _ _ _ _ _ := rfl
  hkP_commit _ _ _ _ := rfl
  hkP_startRecv_honest _ _ _ _ _ _ _ _ _ hc hσc := by
    dsimp only [authBaseOps] at hc; rcases hσc with ⟨σ, rfl⟩
    run_step [hooksPRNGBucketAuthHybrid, resolveCorrRoot, hc]
  hkP_startRecv_miss_acc _ _ ep _ _ Tn h hc hleP hvg hloc := by
    dsimp only [authBaseOps] at hc
    have hqep_ok : ¬ (qep + 1 < ep + 1) := by bound_solve
    have htH_lt := localCKA_tH_lt hloc; have hne_tH : ep + 1 ≠ healEpoch tL := by bound_solve
    rcases hcm : h.cache (ep + 1) with _ | ⟨Tc, σc, kVal⟩
    · run_step [hooksPRNGBucketAuthHybrid, resolveCorrRoot, hcm, hleP, hqep_ok, hvg, hne_tH, htH_lt]
    · have hne : Tc ≠ Tn := fun heq => hc σc kVal (heq ▸ hcm)
      run_step [hooksPRNGBucketAuthHybrid, resolveCorrRoot, hcm, hne, hleP, hqep_ok, hvg, hne_tH, htH_lt]
  hkP_startRecv_miss_rej _ _ ep _ _ Tn h hc hvg := by
    dsimp only [authBaseOps] at hc
    rcases hcm : h.cache (ep + 1) with _ | ⟨Tc, σc, kVal⟩
    · run_step [hooksPRNGBucketAuthHybrid, hcm, hvg]
    · have hne : Tc ≠ Tn := fun heq => hc σc kVal (heq ▸ hcm)
      run_step [hooksPRNGBucketAuthHybrid, hcm, hne, hvg]
  hkP_reveal _ _ vp σ h hroot _ := by
    refine ⟨if healEpoch tL ≤ vp.tcur ∧ h.corrRoot = none then
        { h with corrRoot := some (vp.tcur, σ) } else h, ?_, ?_, ?_, trivial⟩
    · dsimp only [hooksPRNGBucketAuthHybrid]; rw [hroot]; dsimp only [resolveCorrRoot]
      by_cases hc : healEpoch tL ≤ vp.tcur ∧ h.corrRoot = none <;>
        simp [hc, StateT.run_bind, StateT.run_modify, StateT.run_pure, Function.comp_apply]
    · split_ifs <;> rfl
    · intro hlt; have : ¬ (healEpoch tL ≤ vp.tcur ∧ h.corrRoot = none) := fun h' => by bound_solve
      simp [this]
  preSend _ _ h := h
  preSend_props _ _ _ _ := ⟨rfl, rfl, trivial⟩
  startSendBody := startSendPBucket_body cka prng fs tL (healEpoch tL)
  hkP_startSend_some _ _ _ _ _ _ _ := startSendPBucket_some_eq cka prng fs Δcka qep tL _ _ _ _ _ _ _ _
  hkP_startSend_none _ _ _ _ _ _ _ := startSendPBucket_none_eq cka prng fs Δcka qep tL _ _ _ _ _ _ _ _
  startSendBody_gt _ _ _ _ _ _ _ hgt := by
    run_step [startSendPBucket_body, rootPRNGBucketAuthHybrid, resolveCorrRoot, authBaseOps, hgt]
  startSendBody_lt m _ _ _ _ _ _ hlt hpl hcr hσ hb hcorr hprng hprf := by
    dsimp only [authBaseOps] at hcr
    have hgt : ¬ (healEpoch tL < m) := by bound_solve
    have hne : m ≠ healEpoch tL := by bound_solve
    run_step [startSendPBucket_body, rootPRNGBucketAuthHybrid, resolveCorrRoot, authBaseOps,
      hgt, hne, hlt, hpl, hcr, liftPBucketAuth, PRFPRNG.processQuery, PRFPRNG.corrQuery, pImpl,
      PRFPRNG.oracleImpl, PRFPRNG.processImpl, PRFPRNG.corrImpl, PRFPRNG.samIfNec,
      hb, hcorr, hprng, hprf, hσ]
  startSendBody_eq m _ _ _ _ _ _ htL heq hpl hcr hσ hb hcorr hprng hprf := by
    dsimp only [authBaseOps] at hcr
    have hgt : ¬ (healEpoch tL < m) := by bound_solve
    run_step [startSendPBucket_body, rootPRNGBucketAuthHybrid, resolveCorrRoot, authBaseOps,
      hgt, heq, htL, hpl, hcr, liftPBucketAuth, PRFPRNG.challPrngQuery, PRFPRNG.corrQuery, pImpl,
      PRFPRNG.oracleImpl, PRFPRNG.challPrngImpl, PRFPRNG.corrImpl, PRFPRNG.samIfNec, PRFPRNG.up,
      hb, hcorr, hprng, hprf, hσ]

private theorem deadStep_2a [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ)
    (q : (unifSpec + spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (esCw : CKABucketEState Γ T Sig SS RS M E I) (sc : _root_.CryptoGames.CKA.GameState Γ T)
    (hD : esCw.1.abort = true) :
    ∀ r ∈ support ((simulateQ (cImpl cka Δcka (healEpoch tL))
        (((implCKABucket cka prng fs Δcka qep tL) q).run esCw)).run sc),
      r.1.2.1.abort = true := by
  rcases esCw with ⟨esC, winEp⟩; dsimp only at hD
  rcases q with n | ((((⟨P, m, r0⟩ | ch) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · intro r hr
    simp [implCKABucket, cImpl, StateT.run_bind, StateT.run_pure,
      simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp] at hr
    rcases hr with ⟨_, rfl⟩; exact hD
  all_goals
    intro r hr
    simp [implCKABucket, deliverE, injectE, hD, StateT.run_bind, StateT.run_get,
      StateT.run_set, StateT.run_pure, simulateQ_pure, map_eq_bind_pure_comp] at hr
    rcases hr with rfl; exact hD

private theorem lift_corr_eq_raw {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (P : Party)
    (es0 : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (winEp0 : Option ℕ) :
    ((do
        let x ← get
        if (x.1.abort || x.1.g.win || !x.1.g.corrAllowed P) = true then pure none
        else do
          let y ← StateT.lift (StateT.run (hk.reveal x.1.g P (x.1.g.st P)) x.1.h)
          match y.1 with
          | none => do set (EState.mk x.1.g y.2 true, x.2); pure none
          | some stOut => do
            set (EState.mk (x.1.g.afterCorr P) y.2 x.1.abort, x.2)
            pure (some stOut)
      : StateT (EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × Option ℕ)
          (OracleComp (unifSpec + tspec)) (Option (PartyState Γ T Sig SS RS))).run (es0, winEp0)) =
      ((corrRawBase hk GameState.corrAllowed P).run es0 >>= fun r => pure (r.1, (r.2, winEp0))) := by
  simp only [corrRawBase, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp [StateT.run_pure]
  · simp only [StateT.run_bind, StateT.run_lift, run_liftH, map_eq_bind_pure_comp,
      Function.comp_apply, pure_bind, bind_assoc]
    congr 1; funext ⟨res, h'⟩
    rcases res with _ | stOut <;>
      simp [abortE, StateT.run_bind, StateT.run_set, StateT.run_modify, StateT.run_pure]

theorem cka_branch_true_redCKAAuthBucket_le_unsplit
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[_root_.CryptoGames.CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthBucket cka prng fs lam Δcka qep tL A)] {true} ≤
      𝒟[PRFPRNG.branch prng false
        (unsplitRedPRNGAuthBucketHybrid cka prng fs lam Δcka qep tL (healEpoch tL) A)] {true} := by
  let hSpec := authBaseHooksSpec (M := M) (E := E) cka prng fs Δcka qep tL
  let Sync2a : CKABucketEState Γ T Sig SS RS M E I → _root_.CryptoGames.CKA.GameState Γ T →
      PRNGBucketAuthEState Γ T Sig SS RS M E K I → PRFPRNG.GameState Sig I K → Prop :=
    fun esCw sc esPw sp =>
      esPw.2 = esCw.2 ∧ SyncBaseGen authBaseOps prng Δcka qep tL esCw.1 sc esPw.1 sp
  let postC : Bool → CKABucketEState Γ T Sig SS RS M E I →
      _root_.CryptoGames.CKA.GameState Γ T → ProbComp Bool := fun _ esCw _ =>
    match esCw.2 with
    | none => pure false
    | some tWin => pure (!esCw.1.abort && esCw.1.g.win &&
        authLosingConditionsAvoided (2 + Δcka) tL tWin esCw.1.g)
  let postP : Bool → PRNGBucketAuthEState Γ T Sig SS RS M E K I →
      PRFPRNG.GameState Sig I K → ProbComp Bool := fun _ esPw _ =>
    match esPw.2 with
    | none => pure false
    | some tWin => pure (!esPw.1.abort && esPw.1.g.win &&
        authLosingConditionsAvoided (2 + Δcka) tL tWin esPw.1.g)
  have hStep : ∀ q esCw sc esPw sp, Sync2a esCw sc esPw sp →
      LeComp (fun x y => x.1.2.1.abort = true ∨ (x.1.1 = y.1.1 ∧ Sync2a x.1.2 x.2 y.1.2 y.2))
        ((simulateQ (cImpl cka Δcka (healEpoch tL))
          (((implCKABucket cka prng fs Δcka qep tL) q).run esCw)).run sc)
        ((simulateQ (pImpl prng)
          (((implPRNGBucketAuth cka prng fs Δcka qep tL (healEpoch tL)) q).run esPw)).run sp) := by
    intro q ⟨esC, winEpC⟩ sc ⟨esP, winEpP⟩ sp ⟨hwinEp, hS⟩
    dsimp only at hwinEp hS; subst winEpP
    have liftConst : ∀ {α : Type}
        {pL : ProbComp ((α × EState (VP (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)) ×
            _root_.CryptoGames.CKA.GameState Γ T)}
        {pR : ProbComp ((α × EState (VP Γ T (Option Sig) SS RS) M (Header T × E)
            (PRNGBucketAuthState T Sig K I)) × PRFPRNG.GameState Sig I K)},
        LeComp (StepRelBaseGen authBaseOps prng Δcka qep tL) pL pR →
        LeComp (fun x y => x.1.2.1.abort = true ∨ (x.1.1 = y.1.1 ∧ Sync2a x.1.2 x.2 y.1.2 y.2))
          (pL >>= fun r => pure ((r.1.1, (r.1.2, winEpC)), r.2))
          (pR >>= fun r => pure ((r.1.1, (r.1.2, winEpC)), r.2)) := fun hL =>
      hL.bind fun a b hab => by
        rcases hab with hab | ⟨hu, hS'⟩
        · exact LeComp.pure (Or.inl hab)
        · exact LeComp.pure (Or.inr ⟨hu, rfl, hS'⟩)
    rcases q with n | ((((arg | ch) | arg) | arg) | P)
    · run_step [implCKABucket, implPRNGBucketAuth, implPRNGBucketAuthGen, cImpl, pImpl]
      exact LeComp.sample_bind (query (spec := unifSpec) n) fun _ _ =>
        LeComp.pure (Or.inr ⟨rfl, rfl, hS⟩)
    · rcases arg with ⟨P, m, r⟩
      have hL : ((implCKABucket cka prng fs Δcka qep tL (.inr (.inl (.inl (.inl (.inl (P, m, r))))))).run (esC, winEpC)) =
          ((transmitRawBase (hooksCKABucket cka prng fs Δcka tL) (2 + Δcka) qep (P, m, r)).run esC >>=
            fun r => pure (r.1, (r.2, winEpC))) := by
        simp only [implCKABucket, QueryImpl.add_apply, transmitRawBase, StateT.run_bind,
          StateT.run_get, pure_bind]
        split_ifs
        · simp [StateT.run_pure]
        · cases esC.g.epMgmt (2 + Δcka) qep P r.isSome
          · simp [StateT.run_pure]
          · simp only [StateT.run_bind, StateT.run_lift, run_liftH, map_eq_bind_pure_comp,
              Function.comp_apply, pure_bind, bind_assoc]
            congr 1; funext ⟨res, h'⟩
            rcases res with _ | ⟨st', ct⟩ <;>
              simp [abortE, StateT.run_bind, StateT.run_set, StateT.run_modify, StateT.run_pure]
      have hR : ((implPRNGBucketAuth cka prng fs Δcka qep tL (healEpoch tL)
            (.inr (.inl (.inl (.inl (.inl (P, m, r))))))).run (esP, winEpC)) =
          ((transmitRawBase (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL (healEpoch tL))
            (2 + Δcka) qep (P, m, r)).run esP >>= fun r => pure (r.1, (r.2, winEpC))) := by
        simp only [implPRNGBucketAuth, implPRNGBucketAuthGen, QueryImpl.add_apply, transmitRawBase,
          StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs
        · simp [StateT.run_pure]
        · cases esP.g.epMgmt (2 + Δcka) qep P r.isSome
          · simp [StateT.run_pure]
          · simp only [StateT.run_bind, StateT.run_lift, run_liftH, map_eq_bind_pure_comp,
              Function.comp_apply, pure_bind, bind_assoc]
            congr 1; funext ⟨res, h'⟩
            rcases res with _ | ⟨st', ct⟩ <;>
              simp [abortE, StateT.run_bind, StateT.run_set, StateT.run_modify, StateT.run_pure]
      rw [hL, hR]
      simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        map_eq_bind_pure_comp, bind_assoc]
      exact liftConst (leComp_transmitRaw_base_gen hSpec (P, m, r) hS)
    · run_step [implCKABucket, implPRNGBucketAuth, implPRNGBucketAuthGen]
      exact LeComp.pure (Or.inr ⟨rfl, rfl, hS⟩)
    · run_step [implCKABucket, implPRNGBucketAuth, implPRNGBucketAuthGen]
      exact liftConst (leComp_deliverE_base_gen hSpec (bucketAuthCfg Δcka tL) rfl arg hS)
    · run_step [implCKABucket, implPRNGBucketAuth, implPRNGBucketAuthGen]
      refine (leComp_injectE_base_gen hSpec (bucketAuthCfg Δcka tL) arg hS).bind ?_
      rintro ⟨⟨uC, esC'⟩, sc'⟩ ⟨⟨uP, esP'⟩, sp'⟩ (hab | ⟨hu, hS'⟩)
      · exact LeComp.pure (Or.inl hab)
      · dsimp only at hu hS' ⊢; subst hu; simp only [Function.comp_apply]
        rw [eraseSt_win (show eraseSt esP.g = eraseSt esC.g from hS.sync.g_eq),
            eraseSt_win (show eraseSt esP'.g = eraseSt esC'.g from hS'.sync.g_eq)]
        exact LeComp.pure (Or.inr ⟨rfl, rfl, hS'⟩)
    · have hL : ((implCKABucket cka prng fs Δcka qep tL (.inr (.inr P))).run (esC, winEpC)) =
          ((corrRawBase (hooksCKABucket cka prng fs Δcka tL) GameState.corrAllowed P).run esC >>=
            fun r => pure (r.1, (r.2, winEpC))) :=
        lift_corr_eq_raw (hooksCKABucket cka prng fs Δcka tL) P esC winEpC
      have hR : ((implPRNGBucketAuth cka prng fs Δcka qep tL (healEpoch tL) (.inr (.inr P))).run (esP, winEpC)) =
          ((corrRawBase (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL (healEpoch tL))
            GameState.corrAllowed P).run esP >>= fun r => pure (r.1, (r.2, winEpC))) :=
        lift_corr_eq_raw (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL (healEpoch tL)) P esP winEpC
      rw [hL, hR]
      simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        map_eq_bind_pure_comp, bind_assoc]
      exact liftConst (leComp_corrRaw_base_gen hSpec GameState.corrAllowed GameState.corrAllowed P hS
        (eraseSt_corrAllowed (show eraseSt esP.g = eraseSt esC.g from hS.sync.g_eq) P))
  have hRunLe : ∀ esCw sc esPw sp, Sync2a esCw sc esPw sp →
      𝒟[(simulateQ (cImpl cka Δcka (healEpoch tL))
          ((simulateQ (implCKABucket cka prng fs Δcka qep tL) A).run esCw)).run sc >>=
          fun r => postC r.1.1 r.1.2 r.2] {true} ≤
        𝒟[(simulateQ (pImpl prng)
          ((simulateQ (implPRNGBucketAuth cka prng fs Δcka qep tL (healEpoch tL)) A).run esPw)).run sp >>=
          fun r => postP r.1.1 r.1.2 r.2] {true} := fun esCw sc esPw sp hS =>
    twoLayer_sync_le (cImpl cka Δcka (healEpoch tL)) (implCKABucket cka prng fs Δcka qep tL)
      (pImpl prng) (implPRNGBucketAuth cka prng fs Δcka qep tL (healEpoch tL))
      (fun esCw _ => esCw.1.abort = true) Sync2a (deadStep_2a cka prng fs Δcka qep tL)
      (fun q esCw' sc' esPw' sp' cL cR hS' hDead ih =>
        hStep q esCw' sc' esPw' sp' hS'
          (fun r => cL r.1.1 r.1.2 r.2) (fun r => cR r.1.1 r.1.2 r.2) fun a b hab => by
            rcases hab with hab | ⟨heq, hS''⟩
            · rw [hDead _ _ _ hab]; simp
            · rw [heq]; exact ih _ _ _ _ _ hS'')
      A postC postP
      (fun _ ⟨esC', w⟩ _ hab => by dsimp only at hab; cases w <;> simp [postC, hab])
      (fun _ ⟨esC', wC⟩ _ ⟨esP', wP⟩ _ ⟨hw, hS'⟩ => by
        dsimp only at hw hS'; subst wP
        rcases wC with _ | tWin
        · exact le_rfl
        · have hs := hS'.sync; have hg_eq : eraseSt esP'.g = eraseSt esC'.g := hs.g_eq
          have habC : esC'.abort = false := hs.abort_C; have habP : esP'.abort = false := hs.abort_P
          simp [postC, postP, habC, habP, eraseSt_win hg_eq,
            eraseSt_authOK hg_eq (2 + Δcka) tL tWin]) hS
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (PRFPRNG.GameState Sig I K) ProbComp) + PRFPRNG.oracleImpl prng = pImpl prng := rfl
  have hR_gen : ∀ (sp0 : KR → PRFPRNG.GameState Sig I K)
      (hInitP : ∀ kr, (simulateQ (pImpl prng)
        ((initPRNGBucketAuthHybrid cka prng fs lam tL (healEpoch tL)).run {})).run
          { σ := prng.init kr, b := false } =
        ($ᵗ KC >>= fun kc =>
          let (vA, vB) := mkParties (cka.initA kc) (cka.initB kc)
            (some (prng.up (prng.init kr) lam).1)
            (fs.initSender (prng.up (prng.init kr) lam).2)
            (fs.initReceiver (prng.up (prng.init kr) lam).2)
          pure ((some (vA, vB), ({} : PRNGBucketAuthState T Sig K I)), sp0 kr))),
      PRFPRNG.branch prng false
        (unsplitRedPRNGAuthBucketHybrid cka prng fs lam Δcka qep tL (healEpoch tL) A) =
        ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
          (simulateQ (pImpl prng)
            ((simulateQ (implPRNGBucketAuth cka prng fs Δcka qep tL (healEpoch tL)) A).run
              (initES_PBucket cka prng fs lam (some (prng.up (prng.init kr) lam).1) kr kc, none))).run
            (sp0 kr) >>= fun r => postP r.1.1 r.1.2 r.2) := fun sp0 hInitP => by
    unfold PRFPRNG.branch unsplitRedPRNGAuthBucketHybrid runPRNGAuthBucketHybrid
      runPRNGAuthBucketHybridGen implPRNGBucketAuth initES_PBucket
    simp only [StateT.run'_eq, hpImpl, StateT.run_bind, simulateQ_bind, hInitP,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
    congr 1; funext kr; congr 1; funext kc; congr 1; funext ⟨⟨a, es, winEp⟩, sp'⟩
    cases winEp <;> simp [postP, simulateQ_pure, StateT.run_pure]
  refine base_branch_le_of_run authBaseOps cka prng fs lam Δcka qep tL {} rfl rfl trivial
    (initSP_zero prng) (fun _ => rfl)
    (fun esC sc => (simulateQ (cImpl cka Δcka (healEpoch tL))
      ((simulateQ (implCKABucket cka prng fs Δcka qep tL) A).run (esC, none))).run sc >>=
      fun r => postC r.1.1 r.1.2 r.2)
    (fun esP sp => (simulateQ (pImpl prng)
      ((simulateQ (implPRNGBucketAuth cka prng fs Δcka qep tL (healEpoch tL)) A).run (esP, none))).run sp >>=
      fun r => postP r.1.1 r.1.2 r.2)
    (fun esC sc esP sp hS => hRunLe (esC, none) sc (esP, none) sp ⟨rfl, hS⟩) _ _
    (fun htL => by
      subst htL
      unfold _root_.CryptoGames.CKA.branch redCKAAuthBucket runCKAAuthBucket initCKA initES_C
      simp only [healEpoch_none_eq, StateT.run'_eq, StateT.run_lift, StateT.run_bind,
        StateT.run_pure, simulateQ_bind, simulateQ_sampleT_run, map_eq_bind_pure_comp,
        bind_assoc, pure_bind, cImpl]
      congr 1; funext kc_ext; congr 1; funext kr; congr 1; funext kc; congr 1
      funext ⟨⟨a, es, winEp⟩, sc'⟩; cases winEp <;> simp [postC, simulateQ_pure, StateT.run_pure])
    (fun l htL => by
      subst htL
      unfold _root_.CryptoGames.CKA.branch redCKAAuthBucket runCKAAuthBucket initCKA initES_C
      simp only [healEpoch_some_eq, StateT.run'_eq, StateT.run_lift, StateT.run_bind,
        StateT.run_pure, simulateQ_bind, simulateQ_sampleT_run, map_eq_bind_pure_comp,
        bind_assoc, pure_bind, cImpl]
      congr 1; funext kc; congr 1; funext kr; congr 1; funext ⟨⟨a, es, winEp⟩, sc'⟩
      cases winEp <;> simp [postC, simulateQ_pure, StateT.run_pure])
    (fun htL => by
      subst htL; exact hR_gen (initSP_zero prng) (initPRNGBucket_run_none_zero cka prng fs lam))
    (fun l htL => by
      subst htL; exact hR_gen (initSP prng lam (some l)) (initPRNGBucket_run_some cka prng fs lam l))

end PublicBridge

end

end Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2aStep
