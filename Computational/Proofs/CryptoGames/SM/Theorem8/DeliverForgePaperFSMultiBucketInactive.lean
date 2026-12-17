/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthLazy -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthFS -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthQueries
import ProofLib.Solvers

/-!
# Stage-2 Multi-Session Paper `DeliverForge` Hop-3 (`FSMultiSpec`) Safe-Query Engine & Bucket Bounds

Provides the shared `GuardedSafePost` / `EngineSafeHooks` safety engine used by both zero-query
bounds (bucket + shifted) and guarded short-inject safety, together with the bucket generic
zero-query bounds and inactive-slot `0`-query bound
(`redFSAuthDFPaperMultiBucket_inactive_isQueryBoundP_zero`).-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.GuardedSafe (GuardedSafePost)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.SM (GameState Pos Record RecvResult Config specDF)
open _root_.CryptoGames.SM.Engine (Policy Hooks EState VP Ctx HM TComp liftH abortE coinsE vSend
  vRecv commitE transmitE challE deliverE injectE)
open _root_.CryptoGames.SM.Construction (Header PartyState sampleT mkParties healEpoch
  inStage2BucketGen bucketAuthCfgGen FSMultiSpec FSMultiDFBucketState liftFSMultiDFBucket
  lookupMultiDFBucketF regSessMultiDFBucket regSessOptMultiDFBucket rootFSMultiDFBucketPaper
  hooksFSMultiDFBucketPaper hooksFSMultiDFBucketPaperMode isHonestHdrFSMultiDFBucket
  initFSMultiDFBucketPaper redFSAuthDFPaperMultiBucket redFSAuthDFPaperMultiBucketGen
  redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeGen)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF SchemeAdversaryDF
  MakesAtMostQueriesDF engRunDFPaperBucket engRunDFPaperBucketMode transmitEBucket challEBucket
  corrEPaperBucket deliverForgeE implEDFPaperBucketRaw implEDFPaperBucket implEDFPaperBucketMode
  withWinEpDF withWinEpDFMode)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)

local macro "st_simp" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_set,
    StateT.run_modify, pure_bind, Bool.false_eq_true, ↓reduceIte])
local macro "st_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_set,
    StateT.run_modify, pure_bind, Bool.false_eq_true, ↓reduceIte, $xs,*])

/-! ## 1. Shared `GuardedSafePost` & Generic `SM.Engine` Safety Lemmas -/

theorem guardedSafePost_to_isQueryBoundP {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {Q : ι → Prop} [DecidablePred Q] {post : α → Prop} {oa : OracleComp spec α}
    (h : GuardedSafePost (fun _ _ => True) Q post oa) : oa.IsQueryBoundP Q 0 := by
  induction h with
  | pure _ => exact isQueryBoundP_pure _ _ 0
  | query_bind hQt _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl hQt, fun y => by simpa [hQt] using ih y trivial⟩

theorem lift_sampleT_safe {ι₀ : Type} {tspec : OracleSpec.{0, 0} ι₀} {HS : Type}
    {RespOk : (t : (unifSpec + tspec).Domain) → (unifSpec + tspec).Range t → Prop}
    {Q : (unifSpec + tspec).Domain → Prop} (hInl : ∀ u, ¬ Q (.inl u))
    (α : Type) [SampleableType α] (h : HS) :
    GuardedSafePost RespOk Q (fun z => z.2 = h)
      ((StateT.lift (sampleT (tspec := tspec) α)).run h) := by
  rw [StateT.run_lift]
  exact (GuardedSafePost.liftComp_unif hInl ($ᵗ α : ProbComp α)).bind fun _ _ => .pure rfl

theorem safe_simulateQ_run_fuel_bad {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂} {S α : Type}
    (Bad : (unifSpec + spec₁).Domain → Bool)
    (Q : (unifSpec + spec₂).Domain → Prop) (Inv : ℕ → S → Prop)
    (impl : QueryImpl (unifSpec + spec₁) (StateT S (OracleComp (unifSpec + spec₂))))
    (hInl : ∀ (u : unifSpec.Domain) (rem : ℕ) (st : S), Inv rem st →
      GuardedSafePost (fun _ _ => True) Q (fun z => Inv rem z.2) ((impl (.inl u)).run st))
    (hInr : ∀ (qr : spec₁.Domain) (rem : ℕ) (st : S), Bad (.inr qr) = false → Inv (rem + 1) st →
      GuardedSafePost (fun _ _ => True) Q (fun z => Inv rem z.2) ((impl (.inr qr)).run st)) :
    ∀ (rem : ℕ) (oa : OracleComp (unifSpec + spec₁) α),
      oa.IsQueryBoundP (fun x => x.isRight = true) rem →
      oa.IsQueryBoundP (fun x => Bad x = true) 0 →
      ∀ (st : S), Inv rem st →
        GuardedSafePost (fun _ _ => True) Q (fun _ => True) ((simulateQ impl oa).run st) := by
  intro rem oa
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => intro _ _ st _; exact .pure (x := (a, st)) trivial
  | query_bind t k ih =>
    intro hq hbad st hst; simp only [simulateQ_query_bind, StateT.run_bind]
    rw [isQueryBoundP_query_bind_iff] at hq hbad
    have hnb : ¬ (Bad t = true) := hbad.1.resolve_right (Nat.lt_irrefl 0)
    have hbc : ∀ u, (k u).IsQueryBoundP (fun x => Bad x = true) 0 := fun u => by simpa [hnb] using hbad.2 u
    rcases t with u | qr
    · exact (hInl u rem st hst).bind fun z hz => ih z.1 rem (by simpa using hq.2 z.1) (hbc z.1) z.2 hz
    · rcases rem with _ | rem'
      · simp at hq
      · exact (hInr qr rem' st (Bool.eq_false_iff.mpr hnb) hst).bind fun z hz =>
          ih z.1 rem' (by simpa using hq.2 z.1) (hbc z.1) z.2 hz

theorem lift_inr_query_eq {ι₁ ι₂ : Type}
    {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂} (q₀ : s₂.Domain) :
    (liftM (OracleSpec.query q₀) : OracleComp (s₁ + s₂) (s₂.Range q₀)) =
      liftM (OracleSpec.query (spec := s₁ + s₂) (Sum.inr q₀)) := rfl

private theorem liftH_safe {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γv T Sv SSv RSv M E α : Type}
    {RespOk : (t : (unifSpec + tspec).Domain) → (unifSpec + tspec).Range t → Prop}
    {Q : (unifSpec + tspec).Domain → Prop} {Post : α × HS → Prop}
    {x : HM tspec HS α} {es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS}
    (hx : GuardedSafePost RespOk Q Post (x.run es.h)) :
    GuardedSafePost RespOk Q (fun z => Post (z.1, z.2.h) ∧ z.2.g = es.g ∧ z.2.abort = es.abort)
      ((liftH x).run es) :=
  hx.bind fun ⟨_, _⟩ hpost => .pure ⟨hpost, rfl, rfl⟩

@[expose] def pairOk {M : Type} (okM : M → Bool) (m : M) : Option (M × M) → Prop
  | none => okM m = true
  | some (m₀, m₁) => okM m₀ = true ∧ okM m₁ = true

@[expose] def dfRespOk {St M Coins T E : Type} (eOut : E → Prop) :
    (t : (unifSpec + specDF St M Coins (Header T × E)).Domain) →
    (unifSpec + specDF St M Coins (Header T × E)).Range t → Prop
  | .inr (.inl (.inl (.inl (.inl (.inl _))))), r => ∀ c, r = some c → eOut c.2
  | .inr (.inl (.inl (.inl (.inl (.inr _))))), r => ∀ c, r = some c → eOut c.2
  | _, _ => True

@[expose] def dfQueryPre {St M Coins T E : Type} (okM : M → Bool) (eIn : E → Prop) :
    (specDF St M Coins (Header T × E)).Domain → Prop
  | .inl (.inl (.inl (.inl (.inl (_, m, _))))) => okM m = true
  | .inl (.inl (.inl (.inl (.inr _)))) => True
  | .inl (.inl (.inl (.inr (_, c)))) => eIn c.2
  | .inl (.inl (.inr (_, c))) => eIn c.2
  | .inl (.inr _) => True
  | .inr (_, _, c') => eIn c'.2

theorem sendsIn_succ_of_false (p : Party) (t' : ℕ) (hf : p.sendsIn t' = false) :
    p.sendsIn (t' + 1) = true := by
  cases p <;> simp [Party.sendsIn] at hf ⊢ <;> bound_solve

theorem epMgmt_st_eq {St M C : Type} {g s₁ : GameState St M C} {Δ qep : ℕ} {P : Party}
    {bad : Bool} (h : g.epMgmt Δ qep P bad = some s₁) : s₁.st = g.st := by
  unfold GameState.epMgmt at h; split at h <;> split at h
  · cases h
  · simp only [Option.some.injEq] at h; subst h; dsimp only; split <;> rfl
  · cases h
  · simp only [Option.some.injEq] at h; subst h; rfl

/-- Generic party-state slot invariant parameterized by a hook-state-indexed slot predicate. -/
@[expose] def SlotVPInv {HS Γ T RSt SS RS : Type} (SlotOK : HS → ℕ → ℕ → Prop)
    (h : HS) (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) : Prop :=
  (∀ sIdx, vp.vS = some (.inr sIdx) →
    (∃ t0, SlotOK h t0 sIdx) ∧ (vp.id.sendsIn (vp.tcur + 1) = false → SlotOK h vp.tcur sIdx)) ∧
  (∀ t' sIdx, vp.vR t' = some (.inr sIdx) → SlotOK h t' sIdx)

theorem SlotVPInv.mono {HS Γ T RSt SS RS : Type} {SlotOK : HS → ℕ → ℕ → Prop}
    {h₁ h₂ : HS} (hMono : ∀ t0 sIdx, SlotOK h₁ t0 sIdx → SlotOK h₂ t0 sIdx)
    {vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)} (hvp : SlotVPInv SlotOK h₁ vp) :
    SlotVPInv SlotOK h₂ vp :=
  ⟨fun sIdx hs => let ⟨⟨t0, ht0⟩, hns⟩ := hvp.1 sIdx hs
    ⟨⟨t0, hMono t0 sIdx ht0⟩, fun h => hMono vp.tcur sIdx (hns h)⟩,
   fun t' sIdx hr => hMono t' sIdx (hvp.2 t' sIdx hr)⟩

private theorem slotVPInv_update {HS Γ T RSt SS RS : Type} {SlotOK : HS → ℕ → ℕ → Prop}
    {h₁ h₂ : HS} (hMono : ∀ t0 sIdx, SlotOK h₁ t0 sIdx → SlotOK h₂ t0 sIdx)
    {st : Party → VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)} (hst : ∀ Q, SlotVPInv SlotOK h₁ (st Q))
    (P : Party) {vp' : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)} (hvp' : SlotVPInv SlotOK h₂ vp')
    (Q : Party) : SlotVPInv SlotOK h₂ (Function.update st P vp' Q) := by
  by_cases hQP : Q = P
  · subst hQP; simpa only [Function.update_self] using hvp'
  · simpa only [Function.update_of_ne hQP] using (hst Q).mono hMono

/-- Generic engine-state invariant combining party slot validity and fuel-indexed hook invariant. -/
@[expose] def SlotESInv {HS Γ T RSt SS RS M E : Type} (HInv : ℕ → HS → Prop)
    (SlotOK : HS → ℕ → ℕ → Prop) (rem : ℕ)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) HS) : Prop :=
  (∀ P, SlotVPInv SlotOK es.h (es.g.st P)) ∧ HInv rem es.h

/-- Unified hook safety contract shared by zero-query bounds (bucket + shifted) and guarded
short-inject safety over `FSMultiSpec`. -/
structure EngineSafeHooks {HS Γ T RSt SS RS M E CCoins : Type}
    (RespOk : (t : (unifSpec + FSMultiSpec SS RS T M E).Domain) →
      (unifSpec + FSMultiSpec SS RS T M E).Range t → Prop)
    (Q : (unifSpec + FSMultiSpec SS RS T M E).Domain → Prop)
    (HInv : ℕ → HS → Prop) (HLe : HS → HS → Prop) (SlotOK : HS → ℕ → ℕ → Prop)
    (mPre : M → Option (M × M) → Prop) (eIn eOut : E → Prop)
    (hk : Hooks (FSMultiSpec SS RS T M E) HS Γ T RSt SS RS M E CCoins
      Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) : Prop where
  hInv_mono : ∀ {r₁ r₂ h}, r₁ ≤ r₂ → HInv r₂ h → HInv r₁ h
  hLe_refl : ∀ h, HLe h h
  hLe_trans : ∀ {h₁ h₂ h₃}, HLe h₁ h₂ → HLe h₂ h₃ → HLe h₁ h₃
  slot_mono : ∀ {h₁ h₂ t0 sIdx}, HLe h₁ h₂ → SlotOK h₁ t0 sIdx → SlotOK h₂ t0 sIdx
  startSend_ok : ∀ {t0 rem : ℕ}, 1 ≤ t0 → ∀ ctx Pt γ0 σ0 r0 h, HInv (rem + 1) h →
    GuardedSafePost RespOk Q (fun z => HInv rem z.2 ∧ HLe h z.2 ∧
      ∀ out, z.1 = some out → ∀ sIdx, out.2.2.2 = .inr sIdx → SlotOK z.2 t0 sIdx)
      ((hk.startSend ctx Pt t0 γ0 σ0 r0).run h)
  startRecv_ok : ∀ {t0 rem : ℕ}, 1 ≤ t0 → ∀ ctx Pt γ0 σ0 tn0 h, HInv (rem + 1) h →
    GuardedSafePost RespOk Q (fun z => HInv rem z.2 ∧ HLe h z.2 ∧
      ∀ out, z.1 = some (some out) → ∀ sIdx, out.2.2 = .inr sIdx → SlotOK z.2 t0 sIdx)
      ((hk.startRecv ctx Pt t0 γ0 σ0 tn0).run h)
  fsSend_ok : ∀ {rem : ℕ} ctx Pt t' ssv hdr m pair h, HInv rem h →
    (∀ sIdx, ssv = .inr sIdx → SlotOK h hdr.1 sIdx) → mPre m pair →
    GuardedSafePost RespOk Q (fun z => HInv rem z.2 ∧ HLe h z.2 ∧
      ∀ v' e, z.1 = some (v', e) → eOut e ∧ ∀ sIdx, v' = .inr sIdx → ssv = .inr sIdx)
      ((hk.fsSend ctx Pt t' ssv hdr m pair).run h)
  fsRecv_ok : ∀ {rem : ℕ} ctx Pt t' rsv hdr e rec h, HInv rem h →
    (∀ sIdx, rsv = .inr sIdx → SlotOK h hdr.1 sIdx) → eIn e →
    GuardedSafePost RespOk Q (fun z => HInv rem z.2 ∧ HLe h z.2 ∧
      ∀ v' i m, z.1 = some (some (v', i, m)) → ∀ sIdx, v' = .inr sIdx → rsv = .inr sIdx)
      ((hk.fsRecv ctx Pt t' rsv hdr e rec).run h)
  reveal_ok : ∀ {rem : ℕ} ctx Pt vp h, HInv rem h → SlotVPInv SlotOK h vp →
    GuardedSafePost RespOk Q (fun z => HInv rem z.2 ∧ HLe h z.2) ((hk.reveal ctx Pt vp).run h)
  commit_ok : ∀ ctx Pt old new h,
    GuardedSafePost RespOk Q (fun z => z.1 = some new ∧ z.2 = h) ((hk.commit ctx Pt old new).run h)

section GenericEngineSafe

variable {HS Γ CCoins T RSt SS RS M E : Type}
  {RespOk : (t : (unifSpec + FSMultiSpec SS RS T M E).Domain) →
    (unifSpec + FSMultiSpec SS RS T M E).Range t → Prop}
  {Q : (unifSpec + FSMultiSpec SS RS T M E).Domain → Prop}
  {HInv : ℕ → HS → Prop} {HLe : HS → HS → Prop} {SlotOK : HS → ℕ → ℕ → Prop}
  {mPre : M → Option (M × M) → Prop} {eIn eOut : E → Prop}
  {hk : Hooks (FSMultiSpec SS RS T M E) HS Γ T RSt SS RS M E CCoins
    Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ)}

local notation "VPx" => VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)
local notation "Ctxx" => Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E
local notation "ESx" => EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) HS

theorem SlotESInv.mono_of (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk)
    {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {es : ESx} (hes : SlotESInv HInv SlotOK r₂ es) :
    SlotESInv HInv SlotOK r₁ es :=
  ⟨hes.1, hzh.hInv_mono hle hes.2⟩

private theorem vSend_safe [Inhabited E] (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk)
    (hdef : eOut default) {rem : ℕ} (ctx : Ctxx) (Pt : Party) (s : VPx) (m : M)
    (pair : Option (M × M)) (r : Option CCoins) (h : HS) (hs : SlotVPInv SlotOK h s)
    (hH : HInv (rem + 1) h) (hm : mPre m pair) :
    GuardedSafePost RespOk Q (fun z => HInv rem z.2 ∧ HLe h z.2 ∧
      ∀ sc, z.1 = some sc → eOut sc.2.2 ∧ SlotVPInv SlotOK z.2 sc.1)
      ((vSend hk ctx Pt s m pair r).run h) := by
  unfold vSend; dsimp only; split_ifs with hnsend0
  · simp only [StateT.run_bind, pure_bind]
    refine (hzh.startSend_ok (Nat.succ_pos _) ctx Pt s.γ s.root r h hH).bind
      fun ⟨o, h1⟩ ⟨hH1, hLe1, hss⟩ => ?_
    rcases o with _ | ⟨γ', T', σ', ss⟩
    · st_simp; exact .pure ⟨hH1, hLe1, fun _ hc => by cases hc⟩
    · simp only [StateT.run_bind]
      refine (hzh.fsSend_ok ctx Pt (s.tcur + 1) ss (s.tcur + 1, some T') m pair h1 hH1
        (fun sIdx hv_eq => hss _ rfl sIdx hv_eq) hm).bind fun ⟨res, h2⟩ ⟨hH2, hLe2, hv_eq⟩ => ?_
      have hLe12 := hzh.hLe_trans hLe1 hLe2
      rcases res with _ | ⟨v', e⟩
      · st_simp; exact .pure ⟨hH2, hLe12, fun _ hc => by cases hc⟩
      · st_simp; refine .pure ⟨hH2, hLe12, fun sc hc => ?_⟩
        obtain rfl := Option.some.inj hc
        obtain ⟨he, hv⟩ := hv_eq v' e rfl
        refine ⟨he, fun sIdx hv' => ?_, (hs.mono fun _ _ => hzh.slot_mono hLe12).2⟩
        have hS := hzh.slot_mono hLe2 (hss _ rfl sIdx (hv sIdx (Option.some.inj hv')))
        exact ⟨⟨s.tcur + 1, hS⟩, fun _ => hS⟩
  · simp only [pure_bind]
    have hnsend : s.id.sendsIn (s.tcur + 1) = false := Bool.eq_false_iff.mpr hnsend0
    have hH0 := hzh.hInv_mono (Nat.le_succ rem) hH
    rcases hv : s.vS with _ | v
    · exact .pure ⟨hH0, hzh.hLe_refl h, fun _ hc => Option.some.inj hc ▸ ⟨hdef, hs⟩⟩
    · simp only [StateT.run_bind]
      refine (hzh.fsSend_ok ctx Pt s.tcur v (s.tcur, s.curCkaMsg) m pair h hH0
        (fun sIdx hv_eq => (hs.1 sIdx (hv ▸ hv_eq ▸ rfl)).2 hnsend) hm).bind
        fun ⟨res, h2⟩ ⟨hH2, hLe2, hv_eq⟩ => ?_
      have hs2 := hs.mono fun _ _ => hzh.slot_mono hLe2
      rcases res with _ | ⟨v', e⟩
      · exact .pure ⟨hH2, hLe2, fun _ hc => by cases hc⟩
      · refine .pure ⟨hH2, hLe2, fun sc hc => ?_⟩
        obtain rfl := Option.some.inj hc
        obtain ⟨he, hv'⟩ := hv_eq v' e rfl
        exact ⟨he, fun sIdx hvi => hs2.1 sIdx (hv ▸ (hv' sIdx (Option.some.inj hvi)) ▸ rfl), hs2.2⟩

private theorem vRecv_safe [DecidableEq T] (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk)
    {rem : ℕ} (ctx : Ctxx) (Pt : Party) (s : VPx) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) (h : HS) (hs : SlotVPInv SlotOK h s)
    (hH : HInv (rem + 1) h) (he : eIn c.2) :
    GuardedSafePost RespOk Q (fun z => HInv rem z.2 ∧ HLe h z.2 ∧
      ∀ stim, z.1 = some (some stim) → SlotVPInv SlotOK z.2 stim.1)
      ((vRecv hk ctx Pt s c rec).run h) := by
  have hH0 := hzh.hInv_mono (Nat.le_succ rem) hH
  unfold vRecv; dsimp only; split
  · st_simp; exact .pure ⟨hH0, hzh.hLe_refl h, fun _ hc => by cases hc⟩
  · next hguard =>
    have hsf : s.id.sendsIn c.1.1 = false := by
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1
    split
    · next hEqEp =>
      cases c.1.2 with
      | none => st_simp; exact .pure ⟨hH0, hzh.hLe_refl h, fun _ hc => by cases hc⟩
      | some Tn =>
        simp only [StateT.run_bind, pure_bind]
        refine (hzh.startRecv_ok (by bound_solve) ctx Pt s.γ s.root Tn h hH).bind
          fun ⟨o, h1⟩ ⟨hH1, hLe1, hrs⟩ => ?_
        rcases o with _ | (_ | ⟨γ', σ', rs⟩)
        · st_simp; exact .pure ⟨hH1, hLe1, fun _ hc => by cases hc⟩
        · st_simp; exact .pure ⟨hH1, hLe1, fun _ hc => by cases hc⟩
        · simp only [Function.update_self]
          refine (hzh.fsRecv_ok ctx Pt c.1.1 rs c.1 c.2 rec h1 hH1 (hrs _ rfl) he).bind
            fun ⟨res, h2⟩ ⟨hH2, hLe2, hv_eq⟩ => ?_
          have hLe12 := hzh.hLe_trans hLe1 hLe2
          have hs2 := hs.mono fun _ _ => hzh.slot_mono hLe12
          rcases res with _ | (_ | ⟨v', i, m⟩)
          · exact .pure ⟨hH2, hLe12, fun _ hc => by cases hc⟩
          · exact .pure ⟨hH2, hLe12, fun _ hc => by cases hc⟩
          · refine .pure ⟨hH2, hLe12, fun stim hc => ?_⟩
            simp only [Option.some.injEq] at hc; subst hc
            refine ⟨fun sIdx hv => ⟨(hs2.1 sIdx hv).1, fun hns => by
              rw [sendsIn_succ_of_false s.id c.1.1 hsf] at hns; exact Bool.noConfusion hns⟩,
              fun t'' sIdx hr => ?_⟩
            by_cases ht'' : t'' = c.1.1
            · subst ht''; simp only [Function.update_self, Option.some.injEq] at hr
              exact hzh.slot_mono hLe2 (hrs _ rfl sIdx (hv_eq v' i m rfl sIdx hr))
            · simp only [Function.update_of_ne ht''] at hr; exact hs2.2 t'' sIdx hr
    · simp only [pure_bind]; rcases hv : s.vR c.1.1 with _ | v
      · exact .pure ⟨hH0, hzh.hLe_refl h, fun _ hc => by cases hc⟩
      · simp only [StateT.run_bind]
        refine (hzh.fsRecv_ok ctx Pt c.1.1 v c.1 c.2 rec h hH0
          (fun sIdx hv_eq => hs.2 c.1.1 sIdx (hv ▸ hv_eq ▸ rfl)) he).bind
          fun ⟨res, h2⟩ ⟨hH2, hLe2, hv_eq⟩ => ?_
        have hs2 := hs.mono fun _ _ => hzh.slot_mono hLe2
        rcases res with _ | (_ | ⟨v', i, m⟩)
        · exact .pure ⟨hH2, hLe2, fun _ hc => by cases hc⟩
        · exact .pure ⟨hH2, hLe2, fun _ hc => by cases hc⟩
        · refine .pure ⟨hH2, hLe2, fun stim hc => ?_⟩
          simp only [Option.some.injEq] at hc; subst hc
          refine ⟨hs2.1, fun t'' sIdx hr => ?_⟩
          by_cases ht'' : t'' = c.1.1
          · subst ht''; simp only [Function.update_self, Option.some.injEq] at hr
            exact hs2.2 c.1.1 sIdx (hv ▸ (hv_eq v' i m rfl sIdx hr) ▸ rfl)
          · simp only [Function.update_of_ne ht''] at hr; exact hs2.2 t'' sIdx hr

private theorem commitE_safe [DecidableEq T] [DecidableEq M]
    (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk) {rem : ℕ} (s : Ctxx) (Pt : Party)
    (old new : VPx) (pos : Pos) (es : ESx) (hs : ∀ P', SlotVPInv SlotOK es.h (s.st P'))
    (hnew : SlotVPInv SlotOK es.h new) (hes : SlotESInv HInv SlotOK rem es) :
    GuardedSafePost RespOk Q (fun z => SlotESInv HInv SlotOK rem z.2 ∧
      ∀ s1, z.1 = some s1 → ∀ P', SlotVPInv SlotOK z.2.h (s1.st P'))
      ((commitE hk s Pt old new pos).run es) := by
  unfold commitE; rw [StateT.run_bind]
  refine (liftH_safe (hzh.commit_ok (s.accept Pt new pos) Pt old new es.h)).bind
    fun ⟨o, es1⟩ ⟨⟨ho, hh1⟩, hg1, _⟩ => ?_
  dsimp only at ho hh1; subst ho; st_simp
  refine .pure ⟨⟨fun P' => hg1 ▸ hh1 ▸ hes.1 P', hh1 ▸ hes.2⟩, fun s1 hs1 P' => ?_⟩
  obtain rfl := Option.some.inj hs1
  exact hh1 ▸ slotVPInv_update (fun _ _ h => h)
    (slotVPInv_update (fun _ _ h => h) hs Pt hnew) Pt hnew P'

theorem coinsE_safe {ι₀ : Type} {tspec : OracleSpec.{0, 0} ι₀}
    {Γv T' Sv SSv RSv M' E' HS' : Type}
    {RespOk' : (t : (unifSpec + tspec).Domain) → (unifSpec + tspec).Range t → Prop}
    {Q' : (unifSpec + tspec).Domain → Prop}
    {Inv : EState (VP Γv T' Sv SSv RSv) M' (Header T' × E') HS' → Prop}
    (hInl : ∀ u, ¬ Q' (.inl u)) (u : unifSpec.Domain)
    (es : EState (VP Γv T' Sv SSv RSv) M' (Header T' × E') HS') (hes : Inv es) :
    GuardedSafePost RespOk' Q' (fun z => Inv z.2) ((coinsE u).run es) := by
  unfold coinsE; rw [StateT.run_lift]
  exact (GuardedSafePost.query (hInl u)).bind fun _ _ => .pure hes

private theorem vSend_step_safe [Inhabited E]
    (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk) (hdef : eOut default)
    {rem : ℕ} (Δ : ℕ) (isChall : Bool) (s1 : Ctxx) (Pt : Party) (m : M) (pair : Option (M × M))
    (r : Option CCoins) (es : ESx) (hst1 : s1.st = es.g.st) (hm : mPre m pair)
    (hes : SlotESInv HInv SlotOK (rem + 1) es)
    {k : Option (VPx × (Header T × E)) → StateT ESx (TComp (FSMultiSpec SS RS T M E)) (Option (Header T × E))}
    (hk_none : k none = (do abortE; pure none))
    (hk_some : ∀ st' c, k (some (st', c)) = (do
      modify fun es' =>
        { es' with g := s1.record Δ Pt st' ⟨⟨Pt, s1.epoch Pt, s1.idx Pt + 1⟩, m, c⟩ isChall }
      pure (some c))) :
    GuardedSafePost RespOk Q (fun z => (∀ c, z.1 = some c → eOut c.2) ∧ SlotESInv HInv SlotOK rem z.2)
      ((liftH (vSend hk s1 Pt (s1.st Pt) m pair r) >>= k).run es) := by
  rw [StateT.run_bind]
  refine (liftH_safe (vSend_safe hzh hdef s1 Pt (s1.st Pt) m pair r es.h
    (hst1 ▸ hes.1 Pt) hes.2 hm)).bind fun ⟨o, es1⟩ ⟨⟨hH1, hLe1, ho⟩, hg1, _⟩ => ?_
  cases o with
  | none =>
    rw [hk_none]; st_simp [abortE]
    exact .pure ⟨by rintro _ ⟨⟩, fun P' => hg1 ▸ (hes.1 P').mono fun _ _ => hzh.slot_mono hLe1, hH1⟩
  | some p =>
    obtain ⟨he, hvp⟩ := ho p rfl
    rw [hk_some p.1 p.2]; st_simp
    exact .pure ⟨fun _ hc => Option.some.inj hc ▸ he,
      fun P' => slotVPInv_update (fun _ _ => hzh.slot_mono hLe1)
        (fun P' => hst1 ▸ hes.1 P') Pt hvp P', hH1⟩

theorem transmitE_safe [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk) (hdef : eOut default) {rem : ℕ}
    (Δ qep : ℕ) (π : Policy) (q : Party × M × Option CCoins) (es : ESx)
    (hm : mPre q.2.1 none) (hes : SlotESInv HInv SlotOK (rem + 1) es) :
    GuardedSafePost RespOk Q (fun z => (∀ c, z.1 = some c → eOut c.2) ∧ SlotESInv HInv SlotOK rem z.2)
      ((transmitE hk Δ qep π q).run es) := by
  rcases q with ⟨Pt, m, r⟩; unfold transmitE; st_simp; split
  · st_simp; exact .pure ⟨by rintro _ ⟨⟩, hes.mono_of hzh (Nat.le_succ rem)⟩
  · cases hep : es.g.epMgmt Δ qep Pt r.isSome with
    | none => st_simp; exact .pure ⟨by rintro _ ⟨⟩, hes.mono_of hzh (Nat.le_succ rem)⟩
    | some s1 =>
      dsimp only; split
      · st_simp [abortE]; exact .pure ⟨by rintro _ ⟨⟩, hes.mono_of hzh (Nat.le_succ rem)⟩
      · exact vSend_step_safe hzh hdef Δ false s1 Pt m none r es (epMgmt_st_eq hep) hm hes
          rfl (fun _ _ => rfl)

theorem challE_safe [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk) (hdef : eOut default) {rem : ℕ}
    (Δ qep : ℕ) (cfg : Config M) (π : Policy) (q : Party × M × M × Option CCoins) (es : ESx)
    (hm : ∀ m, mPre m (some (q.2.1, q.2.2.1))) (hes : SlotESInv HInv SlotOK (rem + 1) es) :
    GuardedSafePost RespOk Q (fun z => (∀ c, z.1 = some c → eOut c.2) ∧ SlotESInv HInv SlotOK rem z.2)
      ((challE hk Δ qep cfg π q).run es) := by
  rcases q with ⟨Pt, m₀, m₁, r⟩; unfold challE; st_simp; split
  · st_simp; exact .pure ⟨by rintro _ ⟨⟩, hes.mono_of hzh (Nat.le_succ rem)⟩
  · cases hep : es.g.epMgmt Δ qep Pt r.isSome with
    | none => st_simp; exact .pure ⟨by rintro _ ⟨⟩, hes.mono_of hzh (Nat.le_succ rem)⟩
    | some s1 =>
      dsimp only; split
      · st_simp; exact .pure ⟨by rintro _ ⟨⟩, hes.mono_of hzh (Nat.le_succ rem)⟩
      · split
        · st_simp [abortE]; exact .pure ⟨by rintro _ ⟨⟩, hes.mono_of hzh (Nat.le_succ rem)⟩
        · exact vSend_step_safe hzh hdef Δ true s1 Pt _ (some (m₀, m₁)) r es (epMgmt_st_eq hep) (hm _) hes
            rfl (fun _ _ => rfl)

theorem deliverE_safe [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk) {rem : ℕ}
    (maxSkip : ℕ) (cfg : Config M) (q : Party × (Header T × E)) (es : ESx)
    (he : eIn q.2.2) (hes : SlotESInv HInv SlotOK (rem + 1) es) :
    GuardedSafePost RespOk Q (fun z => SlotESInv HInv SlotOK rem z.2)
      ((deliverE hk maxSkip cfg q).run es) := by
  rcases q with ⟨Pt, c⟩; unfold deliverE; st_simp; split
  · st_simp; exact .pure (hes.mono_of hzh (Nat.le_succ rem))
  · cases es.g.inTransit Pt.other c with
    | none => st_simp; exact .pure (hes.mono_of hzh (Nat.le_succ rem))
    | some r =>
      dsimp only; rw [StateT.run_bind]
      refine (liftH_safe (vRecv_safe hzh es.g Pt (es.g.st Pt) c (some r) es.h
        (hes.1 Pt) hes.2 he)).bind fun ⟨o, es1⟩ ⟨⟨hH1, hLe1, ho⟩, hg1, _⟩ => ?_
      have hs1 : ∀ P', SlotVPInv SlotOK es1.h (es.g.st P') := fun P' => (hes.1 P').mono fun _ _ => hzh.slot_mono hLe1
      rcases o with _ | (_ | ⟨st', t', i', m'⟩)
      · st_simp [abortE]; exact .pure ⟨fun P' => hg1 ▸ hs1 P', hH1⟩
      · dsimp only; split <;> st_simp <;> exact .pure ⟨fun P' => hg1 ▸ hs1 P', hH1⟩
      · dsimp only; rw [StateT.run_bind]
        refine (commitE_safe hzh es.g Pt (es.g.st Pt) st' r.pos es1 hs1
          (ho _ rfl) ⟨fun P' => hg1 ▸ hs1 P', hH1⟩).bind fun ⟨s1?, es2⟩ ⟨hes2, hs1?⟩ => ?_
        cases s1? with
        | none => st_simp; exact .pure hes2
        | some s1 => st_simp; exact .pure ⟨fun P' => by dsimp only; split <;> exact hs1? s1 rfl P', hes2.2⟩

/-- Shared post-`vRecv` handler for `injectE`, `deliverForgeE`, `injectEB1`, and `deliverForgeEB1`. -/
theorem vRecv_injForge_safe [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk) {rem : ℕ} (Pt : Party) (c : Header T × E)
    (es : ESx) (he : eIn c.2) (hes : SlotESInv HInv SlotOK (rem + 1) es)
    (badEp : ℕ → Prop) [DecidablePred badEp] (isTriv : Pos → Bool) (cfg : Config M)
    {k : Option (Option (VPx × ℕ × ℕ × M)) →
      StateT ESx (TComp (FSMultiSpec SS RS T M E)) (Option (RecvResult M))}
    {k2 : Option Ctxx → ℕ → ℕ → M →
      StateT ESx (TComp (FSMultiSpec SS RS T M E)) (Option (RecvResult M))}
    (hk_none : k none = (do abortE; pure none))
    (hk_rej : k (some none) = pure (some .rejected))
    (hk2_none : ∀ t' i' m', k2 none t' i' m' = pure none)
    (hk2_some : ∀ s₁ t' i' m', k2 (some s₁) t' i' m' =
      (do modify fun es => { es with g := s₁ }; pure (some (.accepted t' i' (some m')))))
    (hk_some : ∀ st' t' i' m', k (some (some (st', t', i', m'))) =
      if badEp t' then pure (some .rejected)
      else if isTriv ⟨Pt.other, t', i'⟩ then
        commitE hk es.g Pt (es.g.st Pt) st' ⟨Pt.other, t', i'⟩ >>= fun o => k2 o t' i' m'
      else if cfg.injectFull t' then do
          modify fun es => { es with g := { es.g with win := true } }; pure (some .rejected)
        else pure (some .rejected)) :
    GuardedSafePost RespOk Q (fun z => SlotESInv HInv SlotOK rem z.2)
      ((liftH (vRecv hk es.g Pt (es.g.st Pt) c none) >>= k).run es) := by
  rw [StateT.run_bind]
  refine (liftH_safe (vRecv_safe hzh es.g Pt (es.g.st Pt) c none es.h
    (hes.1 Pt) hes.2 he)).bind fun ⟨o, es1⟩ ⟨⟨hH1, hLe1, ho⟩, hg1, _⟩ => ?_
  have hs1 : ∀ P', SlotVPInv SlotOK es1.h (es.g.st P') := fun P' => (hes.1 P').mono fun _ _ => hzh.slot_mono hLe1
  rcases o with _ | (_ | ⟨st', t', i', m'⟩)
  · rw [hk_none]; st_simp [abortE]; exact .pure ⟨fun P' => hg1 ▸ hs1 P', hH1⟩
  · rw [hk_rej]; st_simp; exact .pure ⟨fun P' => hg1 ▸ hs1 P', hH1⟩
  · rw [hk_some]; dsimp only; split_ifs
    · st_simp; exact .pure ⟨fun P' => hg1 ▸ hs1 P', hH1⟩
    · rw [StateT.run_bind]
      refine (commitE_safe hzh es.g Pt (es.g.st Pt) st' ⟨Pt.other, t', i'⟩ es1 hs1
        (ho _ rfl) ⟨fun P' => hg1 ▸ hs1 P', hH1⟩).bind fun ⟨s1?, es2⟩ ⟨hes2, hs1?⟩ => ?_
      cases s1? with
      | none => rw [hk2_none]; st_simp; exact .pure hes2
      | some s1 => rw [hk2_some]; st_simp; exact .pure ⟨hs1? s1 rfl, hes2.2⟩
    · st_simp; exact .pure ⟨fun P' => hg1 ▸ hs1 P', hH1⟩
    · st_simp; exact .pure ⟨fun P' => hg1 ▸ hs1 P', hH1⟩

theorem injectE_safe [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk) {rem : ℕ}
    (Δ qep : ℕ) (cfg : Config M) (q : Party × (Header T × E)) (es : ESx)
    (he : eIn q.2.2) (hes : SlotESInv HInv SlotOK (rem + 1) es) :
    GuardedSafePost RespOk Q (fun z => SlotESInv HInv SlotOK rem z.2) ((injectE hk Δ qep cfg q).run es) := by
  rcases q with ⟨Pt, c⟩; unfold injectE; st_simp; split
  · st_simp; exact .pure (hes.mono_of hzh (Nat.le_succ rem))
  · exact vRecv_injForge_safe hzh Pt c es he hes (fun t' => qep + 1 < t')
      (fun pos => es.g.trivial Δ pos) cfg rfl rfl (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

theorem deliverForgeE_safe [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk) {rem : ℕ}
    (Δ qep : ℕ) (cfg : Config M) (q : Party × (Header T × E) × (Header T × E)) (es : ESx)
    (he' : eIn q.2.2.2) (hes : SlotESInv HInv SlotOK (rem + 1) es) :
    GuardedSafePost RespOk Q (fun z => SlotESInv HInv SlotOK rem z.2)
      ((deliverForgeE hk Δ qep cfg q).run es) := by
  rcases q with ⟨Pt, c, c'⟩; unfold deliverForgeE; st_simp; split
  · st_simp; exact .pure (hes.mono_of hzh (Nat.le_succ rem))
  · cases es.g.inTransit Pt.other c with
    | none => st_simp; exact .pure (hes.mono_of hzh (Nat.le_succ rem))
    | some r =>
      dsimp only; split
      · st_simp; exact .pure (hes.mono_of hzh (Nat.le_succ rem))
      · exact vRecv_injForge_safe hzh Pt c' es he' hes
          (fun t' => (decide (qep + 1 < t') || t' != r.pos.epoch) = true)
          (fun pos => es.g.trivial Δ pos) cfg rfl rfl (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- Shared `reveal`-and-update body for `corrEPaperBucket`, `corrEPaper`, and `corrEShiftedPaper`. -/
theorem corrE_reveal_safe (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk) {rem : ℕ}
    (Pt : Party) (updG : Ctxx → Ctxx) (hUpd : ∀ g, (updG g).st = g.st) (es : ESx)
    (hes : SlotESInv HInv SlotOK (rem + 1) es) :
    GuardedSafePost RespOk Q (fun z => SlotESInv HInv SlotOK rem z.2)
      ((do match ← liftH (hk.reveal es.g Pt (es.g.st Pt)) with
        | none => abortE; pure (none : Option (PartyState Γ T RSt SS RS))
        | some st => modify fun es' => { es' with g := updG es.g }; pure (some st) :
        StateT ESx (TComp (FSMultiSpec SS RS T M E)) _).run es) := by
  rw [StateT.run_bind]
  refine (liftH_safe (hzh.reveal_ok es.g Pt (es.g.st Pt) es.h
    (hzh.hInv_mono (Nat.le_succ rem) hes.2) (hes.1 Pt))).bind fun ⟨o, es1⟩ ⟨⟨hH1, hLe1⟩, hg1, _⟩ => ?_
  have hs1 : ∀ P', SlotVPInv SlotOK es1.h (es.g.st P') := fun P' => (hes.1 P').mono fun _ _ => hzh.slot_mono hLe1
  cases o with
  | none => st_simp [abortE]; exact .pure ⟨fun P' => hg1 ▸ hs1 P', hH1⟩
  | some _ => st_simp; exact .pure ⟨fun P' => (hUpd es.g) ▸ hs1 P', hH1⟩

theorem implEDFPaperBucketRaw_inr_safe [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {okM : M → Bool} (hzh : EngineSafeHooks RespOk Q HInv HLe SlotOK mPre eIn eOut hk)
    (hdef : eOut default) (hmPre : ∀ m, okM m = true → mPre m none) {rem : ℕ}
    (Δ qep maxSkip : ℕ) (cfg : Config M)
    (qr : (specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (es : ESx) (hpre : dfQueryPre okM eIn qr) (hes : SlotESInv HInv SlotOK (rem + 1) es) :
    GuardedSafePost RespOk Q (fun z => dfRespOk eOut (.inr qr) z.1 ∧ SlotESInv HInv SlotOK rem z.2)
      ((implEDFPaperBucketRaw hk Δ qep maxSkip cfg (.inr qr)).run es) := by
  rcases qr with ((((q1 | q2) | q3) | q4) | q5) | q6
  · rcases q1 with ⟨Pt, m, r⟩
    change GuardedSafePost _ _ _ ((transmitEBucket _ Δ qep (Pt, m, r)).run es)
    unfold transmitEBucket; st_simp; split
    · st_simp; exact .pure ⟨by rintro _ ⟨⟩, hes.mono_of hzh (Nat.le_succ rem)⟩
    · cases hep : es.g.epMgmt Δ qep Pt r.isSome with
      | none => st_simp; exact .pure ⟨by rintro _ ⟨⟩, hes.mono_of hzh (Nat.le_succ rem)⟩
      | some s1 =>
        dsimp only
        exact vSend_step_safe hzh hdef Δ false s1 Pt m none r es (epMgmt_st_eq hep) (hmPre m hpre) hes
          rfl (fun _ _ => rfl)
  · change GuardedSafePost _ _ _ ((challEBucket q2).run es); unfold challEBucket
    st_simp; exact .pure ⟨by rintro _ ⟨⟩, hes.mono_of hzh (Nat.le_succ rem)⟩
  · exact (deliverE_safe hzh maxSkip cfg q3 es hpre hes).mono fun _ h => ⟨trivial, h⟩
  · exact (injectE_safe hzh Δ qep cfg q4 es hpre hes).mono fun _ h => ⟨trivial, h⟩
  · change GuardedSafePost _ _ _ ((corrEPaperBucket _ q5).run es)
    unfold corrEPaperBucket; st_simp; split
    · st_simp; exact .pure ⟨trivial, hes.mono_of hzh (Nat.le_succ rem)⟩
    · exact (corrE_reveal_safe hzh q5 (fun g => g.afterCorr q5) (fun _ => rfl) es hes).mono
        fun _ h => ⟨trivial, h⟩
  · exact (deliverForgeE_safe hzh Δ qep cfg q6 es hpre hes).mono fun _ h => ⟨trivial, h⟩

end GenericEngineSafe

/-! ## 2. Bucket Hook-State Contract, Active-Slot Predicate & Unified Bucket Hooks -/

/-- Active bucket slot invariant: `sIdx` is in range, maps back to epoch `t0`, and `t0` lies in the
`(Δbucket, tL, par)` Stage-2 bucket. -/
@[expose] def BucketSlotAt (q Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t0 sIdx : ℕ) : Prop :=
  sIdx < ((qep + 2) - healEpoch tL) * q ∧
  healEpoch tL + sIdx / q = t0 ∧
  inStage2BucketGen Δbucket tL par t0 = true

/-- Abstract hook-state invariant contract for `hooksFSMultiDFBucketPaper{,Mode}` (instantiated by
both `BucketHInv` for zero-query bounds and `fun _ _ => True` for guarded short-inject safety). -/
structure BucketHSpec {T RSt K I E : Type} [DecidableEq I]
    (L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (HInv : ℕ → FSMultiDFBucketState T RSt K I E → Prop) (SlotOK : ℕ → ℕ → Prop) : Prop where
  mono : ∀ {r₁ r₂ h}, r₁ ≤ r₂ → HInv r₂ h → HInv r₁ h
  cache_slot : ∀ {r h t c sIdx}, HInv r h → h.cache t = some c → c.2.2.2 = some sIdx → SlotOK t sIdx
  set_table : ∀ {r h₁ h₂}, HInv r h₁ → h₂.sessions = h₁.sessions → h₂.cache = h₁.cache → HInv r h₂
  set_cache : ∀ {r h t0 c}, HInv r h → (∀ sIdx, c.2.2.2 = some sIdx → SlotOK t0 sIdx) →
    HInv r { h with cache := Function.update h.cache t0 (some c) }
  reg_step : ∀ {r t0 ik h}, 1 ≤ t0 → t0 ≤ qep + 1 → inStage2BucketGen Δbucket tL par t0 = true →
    HInv (r + 1) h →
    SlotOK t0 (regSessMultiDFBucket L tL t0 ik h).1 ∧ HInv r (regSessMultiDFBucket L tL t0 ik h).2

/-- Query/response safety contract for `hooksFSMultiDFBucketPaper{,Mode}` over `FSMultiSpec`. -/
structure BucketQuerySafe {SS RS T M E : Type}
    (SlotOK : ℕ → ℕ → Prop) (mPre : M → Option (M × M) → Prop) (eIn eOut : E → Prop)
    (RespOk : (t : (unifSpec + FSMultiSpec SS RS T M E).Domain) →
      (unifSpec + FSMultiSpec SS RS T M E).Range t → Prop)
    (Q : (unifSpec + FSMultiSpec SS RS T M E).Domain → Prop) : Prop where
  inl_ok : ∀ u, ¬ Q (.inl u)
  corrupt_ok : ∀ sIdx t0, SlotOK t0 sIdx → ¬ Q (.inr ⟨sIdx, .inl (.inl (.inl (.inr ())))⟩)
  transmit_ok : ∀ sIdx hdr m, SlotOK hdr.1 sIdx → mPre m none →
    ¬ Q (.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inl (hdr, m)))))⟩)
  transmit_resp : ∀ sIdx hdr m e,
    RespOk (.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inl (hdr, m)))))⟩) (some e) → eOut e
  challenge_ok : ∀ sIdx hdr m m₀ m₁, SlotOK hdr.1 sIdx → mPre m (some (m₀, m₁)) →
    ¬ Q (.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inr (hdr, m₀, m₁)))))⟩)
  challenge_resp : ∀ sIdx hdr m₀ m₁ e,
    RespOk (.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inr (hdr, m₀, m₁)))))⟩) (some e) → eOut e
  deliver_ok : ∀ sIdx hdr e, SlotOK hdr.1 sIdx → eIn e → ¬ Q (.inr ⟨sIdx, .inl (.inr (hdr, e))⟩)
  inject_ok : ∀ sIdx hdr e, SlotOK hdr.1 sIdx → eIn e → ¬ Q (.inr ⟨sIdx, .inr (hdr, e)⟩)

section BucketSafeInst

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {RespOk : (t : (unifSpec + FSMultiSpec SS RS T M E).Domain) →
    (unifSpec + FSMultiSpec SS RS T M E).Range t → Prop}
  {Q : (unifSpec + FSMultiSpec SS RS T M E).Domain → Prop}

local notation "BSt" => FSMultiDFBucketState T RSt K I E
local notation "BCtx" => Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E
local notation "BEs" => EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiDFBucketState T RSt K I E)

private def BucketHInv (q Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (rem : ℕ) (h : BSt) : Prop :=
  (∀ t, 1 ≤ t → (h.sessions t).length + rem ≤ q) ∧
  (∀ t c sIdx, h.cache t = some c → c.2.2.2 = some sIdx → BucketSlotAt q Δbucket qep tL par t sIdx)

private theorem liftBucket_query_safe (sIdx : ℕ)
    (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    (hq : ¬ Q (.inr ⟨sIdx, q₀⟩)) (h : BSt) :
    GuardedSafePost RespOk Q (fun z => RespOk (.inr ⟨sIdx, q₀⟩) z.1 ∧ z.2 = h)
      ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
        sIdx (liftM (OracleSpec.query q₀))).run h) := by
  have hstep :
      ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
        sIdx (liftM (OracleSpec.query q₀))).run h) =
        (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>= fun r => Pure.pure (r, h)) := by
    rw [lift_inr_query_eq]; simp [liftFSMultiDFBucket, StateT.run_lift]
  rw [hstep]; exact (GuardedSafePost.query hq).bind fun _ hr => .pure ⟨hr, rfl⟩

private theorem bucketSlotAt_of_bucket {q Δbucket qep t0 r : ℕ} {tL : Option ℕ} {par : Bool}
    (hqpos : 0 < q) (hΔb : 2 ≤ Δbucket) (ht_hi : t0 ≤ qep + 1)
    (hbuck : inStage2BucketGen Δbucket tL par t0 = true) (hr : r < q) :
    BucketSlotAt q Δbucket qep tL par t0 (q * (t0 - healEpoch tL) + r) := by
  have ht_lo : healEpoch tL ≤ t0 := by
    rcases tL with _ | l
    · exact Nat.zero_le _
    · unfold inStage2BucketGen at hbuck; rw [Bool.and_eq_true] at hbuck
      simp only [_root_.CryptoGames.SM.lastLeakGuessAdmissible, _root_.CryptoGames.SM.healedBy,
        healEpoch, decide_eq_true_eq] at hbuck ⊢; bound_solve
  set d := t0 - healEpoch tL
  have hlt : q * d + r < ((qep + 2) - healEpoch tL) * q := calc
    q * d + r < q * d + q := Nat.add_lt_add_left hr (q * d)
    _ = (d + 1) * q := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d q]
    _ ≤ ((qep + 2) - healEpoch tL) * q := Nat.mul_le_mul_right q (by bound_solve)
  have hdiv : (q * d + r) / q = d := by
    rw [Nat.add_comm (q * d) r, Nat.add_mul_div_left r d hqpos, Nat.div_eq_of_lt hr, Nat.zero_add]
  exact ⟨hlt, by rw [hdiv]; bound_solve, hbuck⟩

private theorem bucketHInv_spec [DecidableEq I] {q Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool}
    (hqpos : 0 < q) (hΔb : 2 ≤ Δbucket) :
    BucketHSpec (T := T) (RSt := RSt) (K := K) (I := I) (E := E) (q + 1) Δbucket qep tL par
      (BucketHInv q Δbucket qep tL par) (BucketSlotAt q Δbucket qep tL par) where
  mono hle hH := ⟨fun t ht => by have := hH.1 t ht; bound_solve, hH.2⟩
  cache_slot hH hc hEq := hH.2 _ _ _ hc hEq
  set_table hH hs hc := ⟨hs ▸ hH.1, hc ▸ hH.2⟩
  set_cache := fun {_ _ t0 _} hH hc => ⟨hH.1, fun t c sIdx hct hEq => by
    by_cases ht : t = t0
    · subst ht; simp only [Function.update_self, Option.some.injEq] at hct; subst hct; exact hc sIdx hEq
    · simp only [Function.update_of_ne ht] at hct; exact hH.2 t c sIdx hct hEq⟩
  reg_step := fun {_ t0 _ h} ht1 ht_hi hbuck hH => by
    have hlen : (h.sessions t0).length < q := by have := hH.1 t0 ht1; bound_solve
    unfold regSessMultiDFBucket; simp only [Nat.add_sub_cancel]; split_ifs with hmem
    · exact ⟨bucketSlotAt_of_bucket hqpos hΔb ht_hi hbuck
        (Nat.lt_trans (List.idxOf_lt_length_of_mem hmem) hlen),
        ⟨fun t ht => by have := hH.1 t ht; bound_solve, hH.2⟩⟩
    · refine ⟨bucketSlotAt_of_bucket hqpos hΔb ht_hi hbuck hlen, ⟨fun t ht => ?_, hH.2⟩⟩
      by_cases hEq : t = t0
      · subst hEq; have := hH.1 t ht1; simp only [Function.update_self]; list_solve
      · have := hH.1 t ht; simp only [Function.update_of_ne hEq]; bound_solve

private theorem lookupMultiDFBucketF_safe [DecidableEq I] [SampleableType K]
    (hInl : ∀ u, ¬ Q (.inl u)) (t0 : ℕ) (ik : I) (h : BSt) :
    GuardedSafePost RespOk Q (fun z => z.2.sessions = h.sessions ∧ z.2.cache = h.cache)
      ((lookupMultiDFBucketF (SS := SS) (RS := RS) (M := M) t0 ik).run h) := by
  unfold lookupMultiDFBucketF; st_simp
  cases (h.fTable t0).lookup ik with
  | some _ => st_simp; exact .pure ⟨rfl, rfl⟩
  | none =>
    simp only [StateT.run_bind]
    refine (lift_sampleT_safe hInl K h).bind fun ⟨_, h1⟩ hh1 => ?_
    dsimp only at hh1; st_simp; exact .pure ⟨by rw [hh1], by rw [hh1]⟩

private theorem rootFSMultiDFBucketPaper_safe [DecidableEq I] [SampleableType I] [SampleableType K]
    (hInl : ∀ u, ¬ Q (.inl u)) (prng : PRFPRNG KR RSt I K) (Δbucket qep : ℕ) (tL : Option ℕ)
    (par : Bool) (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : RSt) (h : BSt) :
    GuardedSafePost RespOk Q
      (fun z => z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧
        (∀ ik, z.1.2.2 = some ik → t0 ≤ qep + 1 ∧ inStage2BucketGen Δbucket tL par t0 = true))
      ((rootFSMultiDFBucketPaper (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
        prng Δbucket qep tL par t0 pl ik0 σ0).run h) := by
  unfold rootFSMultiDFBucketPaper; dsimp only; split
  · st_simp; exact .pure ⟨rfl, rfl, fun _ hs => by cases hs⟩
  · next h1 =>
    have ht_hi : t0 ≤ qep + 1 := by by_cases hlt : qep + 1 < t0 <;> [simp [hlt] at h1; bound_solve]
    split
    · next hbuck =>
      split
      · simp only [StateT.run_bind]
        refine (lift_sampleT_safe hInl I h).bind fun ⟨_, h1'⟩ hh1 =>
          (lift_sampleT_safe hInl K h1').bind fun ⟨_, h2'⟩ hh2 => ?_
        dsimp only at hh1 hh2; st_simp; exact .pure ⟨by rw [hh2, hh1], by rw [hh2, hh1], fun _ _ => ⟨ht_hi, hbuck⟩⟩
      · simp only [StateT.run_bind]
        exact (lookupMultiDFBucketF_safe hInl t0 ik0 h).bind fun ⟨_, _⟩ ⟨hs1, hc1⟩ => by
          st_simp; exact .pure ⟨hs1, hc1, fun _ _ => ⟨ht_hi, hbuck⟩⟩
    · split
      · simp only [StateT.run_bind]
        refine (lift_sampleT_safe hInl I h).bind fun ⟨_, h1'⟩ hh1 =>
          (lift_sampleT_safe hInl K h1').bind fun ⟨_, h2'⟩ hh2 => ?_
        dsimp only at hh1 hh2; st_simp; exact .pure ⟨by rw [hh2, hh1], by rw [hh2, hh1], fun _ hs => by cases hs⟩
      · st_simp; exact .pure ⟨rfl, rfl, fun _ hs => by cases hs⟩

theorem initFSMultiDFBucketPaper_safe_any [DecidableEq I] [SampleableType KR]
    [SampleableType KC] [SampleableType I] [SampleableType K]
    (hInl : ∀ u, ¬ Q (.inl u)) (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δbucket qep : ℕ)
    (tL : Option ℕ) (par : Bool) :
    GuardedSafePost RespOk Q (fun _ => True)
      ((initFSMultiDFBucketPaper L cka prng fs lam Δbucket qep tL par).run ({} : BSt)) := by
  unfold initFSMultiDFBucketPaper; simp only [StateT.run_bind]
  refine (lift_sampleT_safe hInl KR ({} : BSt)).bind fun ⟨kr, h1⟩ _ =>
    (lift_sampleT_safe hInl KC h1).bind fun ⟨_, h2⟩ _ =>
      (rootFSMultiDFBucketPaper_safe (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
        hInl prng Δbucket qep tL par 0 false lam (prng.init kr) h2).bind fun _ _ => ?_
  st_simp; exact .pure trivial

private theorem initFSMultiDFBucketPaper_safe [DecidableEq I] [SampleableType KR]
    [SampleableType KC] [SampleableType I] [SampleableType K]
    (hInl : ∀ u, ¬ Q (.inl u)) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    {q Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool} (hqpos : 0 < q) (hΔb : 2 ≤ Δbucket) :
    GuardedSafePost (fun _ _ => True) Q
      (fun z => BucketHInv q Δbucket qep tL par q z.2 ∧
        ∀ vAB, z.1 = some vAB →
          SlotVPInv (fun _ => BucketSlotAt q Δbucket qep tL par) z.2 vAB.1 ∧
          SlotVPInv (fun _ => BucketSlotAt q Δbucket qep tL par) z.2 vAB.2)
      ((initFSMultiDFBucketPaper (q + 1) cka prng fs lam Δbucket qep tL par).run ({} : BSt)) := by
  unfold initFSMultiDFBucketPaper; simp only [StateT.run_bind]
  refine (lift_sampleT_safe hInl KR ({} : BSt)).bind fun ⟨kr, h1⟩ hh1 =>
    (lift_sampleT_safe hInl KC h1).bind fun ⟨_, h2⟩ hh2 =>
      (rootFSMultiDFBucketPaper_safe (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
        hInl prng Δbucket qep tL par 0 false lam (prng.init kr) h2).bind
        fun ⟨⟨σ, kVal, sid⟩, h3⟩ ⟨hs3, hc3, hsid⟩ => ?_
  dsimp only at hh1 hh2; st_simp
  have hsess3 : h3.sessions = fun _ => [] := by rw [hs3, hh2, hh1]
  have hcache3 : h3.cache = fun _ => none := by rw [hc3, hh2, hh1]
  have hReg :
      (∀ sIdx, (regSessOptMultiDFBucket (q + 1) tL 0 sid h3).1 = some sIdx →
        BucketSlotAt q Δbucket qep tL par 0 sIdx) ∧
      BucketHInv q Δbucket qep tL par q (regSessOptMultiDFBucket (q + 1) tL 0 sid h3).2 := by
    cases sid with
    | none =>
      exact ⟨fun _ hs => by simp [regSessOptMultiDFBucket] at hs,
        ⟨fun _ _ => by simp [regSessOptMultiDFBucket, hsess3],
         fun _ _ _ hc => by simp [regSessOptMultiDFBucket, hcache3] at hc⟩⟩
    | some ik =>
      obtain ⟨ht_hi, hbuck⟩ := hsid ik rfl
      have hSlot0 := bucketSlotAt_of_bucket hqpos hΔb ht_hi hbuck hqpos
      dsimp only [regSessOptMultiDFBucket, regSessMultiDFBucket]
      simp only [congrFun hsess3 0, List.not_mem_nil, ↓reduceIte, List.length_nil,
        Nat.add_sub_cancel, List.nil_append, Option.some.injEq]
      exact ⟨fun _ hs => hs ▸ hSlot0,
        ⟨fun t ht => by simp [Function.update_of_ne (by bound_solve : t ≠ 0), hsess3],
         fun _ _ _ hc => by simp [hcache3] at hc⟩⟩
  refine .pure ⟨hReg.2, fun vAB hvAB => ?_⟩
  obtain rfl := Option.some.inj hvAB
  cases hopt : (regSessOptMultiDFBucket (q + 1) tL 0 sid h3).1 with
  | none =>
    exact ⟨⟨fun _ hs => by simp [mkParties] at hs, fun _ _ hr => by simp [mkParties] at hr⟩,
      ⟨fun _ hs => by simp [mkParties] at hs, fun _ _ hr => by simp [mkParties] at hr⟩⟩
  | some sIdx =>
    have hSlot0 := hReg.1 sIdx hopt
    refine ⟨⟨fun _ hs => by simp [mkParties] at hs, fun t' _ hr => ?_⟩,
      ⟨fun _ hs => ?_, fun _ _ hr => by simp [mkParties] at hr⟩⟩
    · simp only [mkParties] at hr; split_ifs at hr with ht'; subst ht'
      simp only [Option.some.injEq, Sum.inr.injEq] at hr; exact hr ▸ hSlot0
    · simp only [mkParties, Option.some.injEq, Sum.inr.injEq] at hs; subst hs
      exact ⟨⟨0, hSlot0⟩, fun _ => hSlot0⟩

theorem paper_safeHooks [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {L Δcka Δbucket qep : ℕ} {tL : Option ℕ} {par la : Bool}
    {HInv : ℕ → BSt → Prop} {SlotOK : ℕ → ℕ → Prop}
    {mPre : M → Option (M × M) → Prop} {eIn eOut : E → Prop}
    (mode : Option Bool) (hHSpec : BucketHSpec L Δbucket qep tL par HInv SlotOK)
    (hSafe : BucketQuerySafe SlotOK mPre eIn eOut RespOk Q)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (hfs : ∀ ss hdr m pair, mPre m pair → eOut (fs.send ss hdr m).2) :
    EngineSafeHooks RespOk Q HInv (fun _ _ => True) (fun _ => SlotOK) mPre eIn eOut
      (match mode with
        | none => hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la
        | some gMain => hooksFSMultiDFBucketPaperMode L cka prng fs Δcka Δbucket qep gMain tL par la) := by
  have hBase : EngineSafeHooks RespOk Q HInv (fun _ _ => True) (fun _ => SlotOK) mPre eIn eOut
      (hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la) :=
    { hInv_mono := fun hle hH => hHSpec.mono hle hH, hLe_refl := fun _ => trivial,
      hLe_trans := fun _ _ => trivial, slot_mono := fun _ h => h,
      startSend_ok := fun {t0 rem} ht1 ctx _ γ0 σ0 r0 h hH => by
        dsimp only [hooksFSMultiDFBucketPaper]; rcases r0 with _ | c
        on_goal 1 =>
          simp only [StateT.run_bind]
          refine (lift_sampleT_safe hSafe.inl_ok CCoins h).bind fun ⟨coins, h1⟩ hh1 => ?_
          dsimp only at hh1; subst h1
        on_goal 2 => simp only [StateT.run_bind, pure_bind]
        all_goals
          refine (rootFSMultiDFBucketPaper_safe (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
            hSafe.inl_ok prng Δbucket qep tL par t0 _ _ σ0 h).bind
            fun ⟨⟨σ', kVal, sid⟩, h2⟩ ⟨hs2, hc2, hsid⟩ => ?_
          st_simp
          have hH2 := hHSpec.set_table hH hs2 hc2
          have hOptStep :
              (∀ sIdx, (regSessOptMultiDFBucket L tL t0 sid h2).1 = some sIdx → SlotOK t0 sIdx) ∧
              HInv rem (regSessOptMultiDFBucket L tL t0 sid h2).2 := by
            cases sid with
            | none => exact ⟨fun _ hs => by simp [regSessOptMultiDFBucket] at hs, hHSpec.mono (Nat.le_succ rem) hH2⟩
            | some ik =>
              obtain ⟨ht_hi, hbuck⟩ := hsid ik rfl
              obtain ⟨hSlot, hH3⟩ := hHSpec.reg_step ht1 ht_hi hbuck hH2
              exact ⟨fun _ hs => by simp only [regSessOptMultiDFBucket, Option.some.injEq] at hs; exact hs ▸ hSlot,
                by simpa [regSessOptMultiDFBucket] using hH3⟩
          refine .pure ⟨hHSpec.set_cache hOptStep.2 hOptStep.1, trivial, fun out hout sIdx hssv => ?_⟩
          simp only [Option.some.injEq] at hout; subst hout
          cases hopt : (regSessOptMultiDFBucket L tL t0 sid h2).1 with
          | none => simp [hopt] at hssv
          | some idx' => simp only [hopt, Sum.inr.injEq] at hssv; exact hssv ▸ hOptStep.1 idx' hopt
      startRecv_ok := fun {t0 rem} ht1 ctx _ γ0 σ0 tn0 h hH => by
        dsimp only [hooksFSMultiDFBucketPaper]; st_simp
        rcases hc : h.cache t0 with _ | ⟨tCached, σc, kVal, optIdx⟩
        on_goal 2 =>
          by_cases ht : tCached = tn0
          · subst ht; st_simp
            refine .pure ⟨hHSpec.mono (Nat.le_succ rem) hH, trivial, fun out hout sIdx hrsv => ?_⟩
            simp only [Option.some.injEq] at hout; subst hout; rcases optIdx with _ | idx'
            · simp at hrsv
            · exact (Sum.inr.inj hrsv) ▸ hHSpec.cache_slot hH hc rfl
          simp only [ht, ↓reduceIte]
        all_goals
          try dsimp only
          split
          · next hcond =>
            rw [Bool.and_eq_true] at hcond
            have ht_hi : t0 ≤ qep + 1 := by by_cases hlt : qep + 1 < t0 <;> [simp [hlt] at hcond; bound_solve]
            split
            · st_simp; exact .pure ⟨hHSpec.mono (Nat.le_succ rem) hH, trivial, fun _ hout => by cases hout⟩
            · split
              · st_simp; exact .pure ⟨hHSpec.mono (Nat.le_succ rem) hH, trivial, fun out hout _ hrsv => by
                  simp only [Option.some.injEq] at hout; subst hout; simp at hrsv⟩
              · simp only [StateT.run_bind]
                refine (lookupMultiDFBucketF_safe hSafe.inl_ok t0 (cka.receive γ0 tn0).2 h).bind
                  fun ⟨_, h1⟩ ⟨hs1, hc1⟩ => ?_
                st_simp
                obtain ⟨hSlot, hH2⟩ := hHSpec.reg_step ht1 ht_hi hcond.2 (hHSpec.set_table hH hs1 hc1)
                exact .pure ⟨hH2, trivial, fun out hout sIdx hrsv => by
                  simp only [Option.some.injEq] at hout; subst hout; exact (Sum.inr.inj hrsv) ▸ hSlot⟩
          · st_simp; exact .pure ⟨hHSpec.mono (Nat.le_succ rem) hH, trivial, fun _ hout => by cases hout⟩
      fsSend_ok := fun ctx _ _ ssv hdr m pair h hH hssv hm => by
        dsimp only [hooksFSMultiDFBucketPaper]; cases ssv with
        | inl ss =>
          st_simp; exact .pure ⟨hH, trivial, fun _ _ hs => by
            simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
            exact ⟨hfs ss hdr m pair hm, fun _ hv => by cases hv⟩⟩
        | inr sIdx =>
          have hSlot := hssv sIdx rfl; st_simp; split
          on_goal 1 =>
            simp only [StateT.run_bind]
            refine (liftBucket_query_safe sIdx _ (hSafe.corrupt_ok sIdx hdr.1 hSlot) h).bind
              fun ⟨o, h1⟩ ⟨_, hh1⟩ => ?_
            dsimp only at hh1; subst hh1; rcases o with _ | _
            · st_simp [Bool.not_false]; exact .pure ⟨hH, trivial, fun _ _ hs => by cases hs⟩
            st_simp [Bool.not_true]
          on_goal 2 => st_simp [Bool.not_true]
          all_goals
            rcases pair with _ | ⟨m₀, m₁⟩ <;> simp only [StateT.run_bind] <;>
              (refine (liftBucket_query_safe sIdx _
                  (by first | exact hSafe.transmit_ok sIdx hdr m hSlot hm
                            | exact hSafe.challenge_ok sIdx hdr m m₀ m₁ hSlot hm) _).bind
                  fun ⟨e?, h2⟩ ⟨hresp, hh2⟩ => ?_;
               dsimp only at hh2; subst hh2; rcases e? with _ | e
               · st_simp; exact .pure ⟨hHSpec.set_table hH rfl rfl, trivial, fun _ _ hs => by cases hs⟩
               · st_simp; exact .pure ⟨hHSpec.set_table hH rfl rfl, trivial, fun _ _ hs => by
                   simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
                   refine ⟨?_, fun _ hv => hv⟩
                   first | exact hSafe.transmit_resp sIdx hdr m e hresp
                         | exact hSafe.challenge_resp sIdx hdr m₀ m₁ e hresp⟩)
      fsRecv_ok := fun ctx _ _ rsv hdr e rec h hH hrsv he => by
        dsimp only [hooksFSMultiDFBucketPaper]; cases rsv with
        | inl rs =>
          st_simp; exact .pure ⟨hH, trivial, fun _ _ _ hs _ hv => by
            cases hfr : fs.receive rs hdr e with
            | none => simp [hfr] at hs
            | some _ => simp only [hfr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
                        rcases hs with ⟨rfl, _, _⟩; simp at hv⟩
        | inr sIdx =>
          have hSlot := hrsv sIdx rfl; st_simp; split
          on_goal 1 =>
            simp only [StateT.run_bind]
            refine (liftBucket_query_safe sIdx _ (hSafe.corrupt_ok sIdx hdr.1 hSlot) h).bind
              fun ⟨o, h1⟩ ⟨_, hh1⟩ => ?_
            dsimp only at hh1; subst hh1; rcases o with _ | _
            · st_simp [Bool.not_false]; exact .pure ⟨hH, trivial, fun _ _ _ hs => by cases hs⟩
            st_simp [Bool.not_true]
          on_goal 2 => st_simp [Bool.not_true]
          all_goals
            split <;> simp only [StateT.run_bind] <;>
              (refine (liftBucket_query_safe sIdx _
                  (by first | exact hSafe.deliver_ok sIdx hdr e hSlot he
                            | exact hSafe.inject_ok sIdx hdr e hSlot he) _).bind
                  fun ⟨res, h2⟩ ⟨_, hh2⟩ => ?_;
               dsimp only at hh2; subst hh2
               rcases res with _ | (_ | ⟨i, mo'⟩)
               · st_simp; exact .pure ⟨hHSpec.set_table hH rfl rfl, trivial, fun _ _ _ hs => by cases hs⟩
               · st_simp; exact .pure ⟨hHSpec.set_table hH rfl rfl, trivial, fun _ _ _ hs => by cases hs⟩
               · st_simp; split_ifs
                 · st_simp; exact .pure ⟨hHSpec.set_table hH rfl rfl, trivial, fun _ _ _ hs => by cases hs⟩
                 · st_simp; rcases mo' with _ | m
                   · rcases rec with _ | _
                     · st_simp; exact .pure ⟨hHSpec.set_table hH rfl rfl, trivial, fun _ _ _ hs => by cases hs⟩
                     · st_simp; exact .pure ⟨hHSpec.set_table hH rfl rfl, trivial, fun _ _ _ hs _ hv => by
                         simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _, _⟩; exact hv⟩
                   · st_simp; exact .pure ⟨hHSpec.set_table hH rfl rfl, trivial, fun _ _ _ hs _ hv => by
                       simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, _, _⟩; exact hv⟩)
      reveal_ok := fun _ _ vp h hH hvp => by
        dsimp only [hooksFSMultiDFBucketPaper]; rcases hvs_eq : vp.vS with _ | (ss | sIdx)
        · split_ifs <;> exact .pure ⟨hH, trivial⟩
        · split_ifs <;> exact .pure ⟨hH, trivial⟩
        · obtain ⟨t0, hSlot⟩ := (hvp.1 sIdx hvs_eq).1
          simp only [StateT.run_bind]
          refine (liftBucket_query_safe sIdx _ (hSafe.corrupt_ok sIdx t0 hSlot) h).bind
            fun ⟨o, h1⟩ ⟨_, hh1⟩ => ?_
          dsimp only at hh1; subst hh1; rcases o with _ | _
          · st_simp; exact .pure ⟨hH, trivial⟩
          · st_simp; split_ifs <;> st_simp <;> exact .pure ⟨hHSpec.set_table hH rfl rfl, trivial⟩
      commit_ok := fun _ _ _ _ _ => by dsimp only [hooksFSMultiDFBucketPaper]; st_simp; exact .pure ⟨rfl, rfl⟩ }
  rcases mode with _ | gMain
  · exact hBase
  · refine {
      hInv_mono := fun hle hH => hHSpec.mono hle hH, hLe_refl := fun _ => trivial,
      hLe_trans := fun _ _ => trivial, slot_mono := fun _ h => h,
      startSend_ok := hBase.startSend_ok, fsSend_ok := hBase.fsSend_ok,
      fsRecv_ok := hBase.fsRecv_ok, commit_ok := hBase.commit_ok,
      startRecv_ok := fun ht1 ctx Pt γ0 σ0 tn0 h hH => by
        dsimp only [hooksFSMultiDFBucketPaperMode]; cases gMain
        · exact hBase.startRecv_ok ht1 ctx Pt γ0 σ0 tn0 h hH
        · st_simp; rcases hc : h.cache _ with _ | ⟨tCached, σc, kVal, optIdx⟩
          · dsimp only; split_ifs <;> st_simp <;>
              exact .pure ⟨hHSpec.mono (Nat.le_succ _) hH, trivial, fun _ hout => by cases hout⟩
          · dsimp only; by_cases ht : tCached = tn0
            · subst ht; st_simp
              refine .pure ⟨hHSpec.mono (Nat.le_succ _) hH, trivial, fun out hout sIdx hrsv => ?_⟩
              simp only [Option.some.injEq] at hout; subst hout; rcases optIdx with _ | idx'
              · simp at hrsv
              · exact (Sum.inr.inj hrsv) ▸ hHSpec.cache_slot hH hc rfl
            · simp only [ht, ↓reduceIte]; split_ifs <;> st_simp <;>
                exact .pure ⟨hHSpec.mono (Nat.le_succ _) hH, trivial, fun _ hout => by cases hout⟩
      reveal_ok := fun ctx Pt vp h hH hvp => by
        dsimp only [hooksFSMultiDFBucketPaperMode]; cases gMain
        · st_simp; split_ifs
          · st_simp; exact .pure ⟨hH, trivial⟩
          · exact hBase.reveal_ok ctx Pt vp h hH hvp
        · exact hBase.reveal_ok ctx Pt vp h hH hvp }

theorem bucketZeroPost_gen
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    {q Δcka Δbucket qep : ℕ} {tL : Option ℕ} {par la : Bool} {okM : M → Bool}
    {Bad : (unifSpec + specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain → Bool}
    (hBadSend : ∀ Pt m r,
      Bad (.inr (.inl (.inl (.inl (.inl (.inl (Pt, m, r))))))) = false → okM m = true)
    {P : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool}
    (hSafe : BucketQuerySafe (BucketSlotAt q Δbucket qep tL par) (pairOk okM)
      (fun _ => True) (fun _ => True) (fun _ _ => True) (fun x => P x = true))
    (hΔb : 2 ≤ Δbucket) (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) (hbad : A.IsQueryBoundP (fun x => Bad x = true) 0) :
    (match mode with
      | none => redFSAuthDFPaperMultiBucket (q + 1) cka prng fs lam Δcka Δbucket qep la tL par A
      | some gMain => redFSAuthDFPaperMultiBucketMode (q + 1) cka prng fs lam Δcka Δbucket qep gMain la tL par A
    ).IsQueryBoundP (fun x => P x = true) 0 := by
  let hk : Hooks (FSMultiSpec SS RS T M E) BSt Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ) :=
    match mode with
    | none => hooksFSMultiDFBucketPaper (q + 1) cka prng fs Δcka Δbucket qep tL par la
    | some gMain => hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs Δcka Δbucket qep gMain tL par la
  let rawImpl := implEDFPaperBucketRaw hk (2 + Δcka) qep fs.maxSkip (bucketAuthCfgGen Δbucket tL par)
  let impl : QueryImpl (unifSpec + specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (StateT (BEs × Option ℕ) (TComp (FSMultiSpec SS RS T M E))) :=
    match mode with
    | none => withWinEpDF (fun c => c.1.1) (fun es => es.g.win) rawImpl
    | some gMain => withWinEpDFMode gMain isHonestHdrFSMultiDFBucket (fun vp => vp.tcur) rawImpl
  have hzh : 0 < q → EngineSafeHooks (fun _ _ => True) (fun x => P x = true)
      (BucketHInv q Δbucket qep tL par) (fun _ _ => True)
      (fun _ => BucketSlotAt q Δbucket qep tL par) (pairOk okM) (fun _ => True) (fun _ => True) hk :=
    fun hqpos => paper_safeHooks mode (bucketHInv_spec hqpos hΔb) hSafe cka prng fs fun _ _ _ _ _ => trivial
  have hWrap : ∀ {Inv : BEs → Prop} (t : _) (st : _),
      GuardedSafePost (fun _ _ => True) (fun x => P x = true) (fun z => Inv z.2) ((rawImpl t).run st.1) →
      GuardedSafePost (fun _ _ => True) (fun x => P x = true) (fun z => Inv z.2.1) ((impl t).run st) := by
    intro Inv t st h; cases mode with
    | none => exact h.bind fun ⟨_, _⟩ hs' => .pure hs'
    | some gMain => dsimp only [impl]; unfold withWinEpDFMode; split <;> exact h.bind fun ⟨_, _⟩ hs' => .pure hs'
  have hm : (match mode with
      | none => redFSAuthDFPaperMultiBucket (q + 1) cka prng fs lam Δcka Δbucket qep la tL par A
      | some gMain => redFSAuthDFPaperMultiBucketMode (q + 1) cka prng fs lam Δcka Δbucket qep gMain la tL par A) =
      ((initFSMultiDFBucketPaper (q + 1) cka prng fs lam Δbucket qep tL par).run {} >>=
        fun ⟨vs, h⟩ => match vs with
        | none => pure false
        | some (vA, vB) =>
          let g : BCtx := { st := fun Pt => match Pt with | .A => vA | .B => vB, b := false }
          (simulateQ impl A).run ({ g, h }, none) >>= fun res =>
            pure (if la then res.2.1.h.lfWin
              else _root_.CryptoGames.SM.Construction.DeliverForge.authOutBucket (2 + Δcka) tL res.2)) := by
    cases mode <;>
      (dsimp only [impl, rawImpl, hk]
       try unfold redFSAuthDFPaperMultiBucket redFSAuthDFPaperMultiBucketGen engRunDFPaperBucket implEDFPaperBucket
       try unfold redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeGen engRunDFPaperBucketMode implEDFPaperBucketMode
       rw [bind_assoc]; congr 1; funext ⟨vs, _⟩; rcases vs with _ | ⟨_, _⟩
       · simp
       · simp only [bind_assoc, pure_bind]; congr 4)
  rw [hm]; apply guardedSafePost_to_isQueryBoundP (post := fun _ => True)
  have hq' : A.IsQueryBoundP (fun x => x.isRight = true) q := hq.of_imp fun x hx => by cases x <;> exact hx
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · refine (initFSMultiDFBucketPaper_safe_any hSafe.inl_ok 1 cka prng fs lam Δbucket qep tL par).bind
      fun ⟨vs, h⟩ _ => ?_
    rcases vs with _ | ⟨vA, vB⟩
    · exact .pure trivial
    · refine (GuardedSafePost.simulateQ_run (RespOk := fun _ _ => True) (I := fun _ => True)
        (GuardedSafePost.of_isQueryBoundP hq')
        (fun t ht st _ => by
          rcases t with u | _
          · exact (hWrap (Inv := fun _ => True) (.inl u) st
              (coinsE_safe (Inv := fun _ => True) hSafe.inl_ok u st.1 trivial)).mono fun _ _ => ⟨trivial, trivial⟩
          · exact absurd rfl ht) trivial).bind fun _ _ => .pure trivial
  · refine (initFSMultiDFBucketPaper_safe hSafe.inl_ok cka prng fs lam hqpos hΔb).bind
      fun ⟨vs, h⟩ ⟨hH, hvs⟩ => ?_
    rcases vs with _ | ⟨vA, vB⟩
    · exact .pure trivial
    · obtain ⟨hvA, hvB⟩ := hvs (vA, vB) rfl
      refine (safe_simulateQ_run_fuel_bad Bad (fun x => P x = true)
        (fun rem st => SlotESInv (BucketHInv q Δbucket qep tL par)
          (fun _ => BucketSlotAt q Δbucket qep tL par) rem st.1) impl
        (fun u _ st hst => hWrap (.inl u) st (coinsE_safe hSafe.inl_ok u st.1 hst))
        (fun qr _ st hnb hst => hWrap (.inr qr) st
          ((implEDFPaperBucketRaw_inr_safe (okM := okM) (hzh hqpos) trivial (fun _ hm => hm)
            (2 + Δcka) qep fs.maxSkip (bucketAuthCfgGen Δbucket tL par) qr st.1
            (by rcases qr with ((((⟨Pt, m, r⟩ | _) | _) | _) | _) | _
                · exact hBadSend Pt m r hnb
                all_goals trivial) hst).mono fun _ hz => hz.2))
        q A hq' hbad ({ g := { st := fun Pt => match Pt with | .A => vA | .B => vB, b := false }, h := h }, none)
        ⟨fun Pt => by cases Pt with | A => exact hvA | B => exact hvB, hH⟩).bind fun _ _ => .pure trivial

end BucketSafeInst

section LibsignalBridges

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)

/-- Inactive-slot `0`-query bound on `redFSAuthDFPaperMultiBucket`. -/
theorem redFSAuthDFPaperMultiBucket_inactive_isQueryBoundP_zero
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q Δcka Δbucket qep : ℕ) (hΔb : 2 ≤ Δbucket := by omega) (tL : Option ℕ) (par la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) (idx : ℕ)
    (hinact : q = 0 ∨ idx ≥ ((qep + 2) - healEpoch tL) * q ∨
      inStage2BucketGen Δbucket tL par (healEpoch tL + idx / q) = false) :
    (redFSAuthDFPaperMultiBucket (q + 1) (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep la tL par
      A).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = idx)) = true) 0 := by
  have hNe : ∀ {t0 sIdx}, BucketSlotAt q Δbucket qep tL par t0 sIdx → sIdx ≠ idx := by
    intro t0 sIdx hS heq; subst heq
    rcases hinact with rfl | hge | hfl
    · simp [BucketSlotAt] at hS
    · exact absurd hS.1 (Nat.not_lt_of_ge hge)
    · rw [hS.2.1] at hfl; exact Bool.noConfusion (hfl.symm.trans hS.2.2)
  exact bucketZeroPost_gen none (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam
    (okM := fun _ => true) (Bad := fun _ => false) (fun _ _ _ _ => rfl)
    { inl_ok := fun _ => by simp, corrupt_ok := fun _ _ hS => by simp [hNe hS],
      transmit_ok := fun _ _ _ hS _ => by simp [hNe hS], transmit_resp := fun _ _ _ _ _ => trivial,
      challenge_ok := fun _ _ _ _ _ hS _ => by simp [hNe hS], challenge_resp := fun _ _ _ _ _ _ => trivial,
      deliver_ok := fun _ _ _ hS _ => by simp [hNe hS], inject_ok := fun _ _ _ hS _ => by simp [hNe hS] }
    hΔb A hq (Computational.Proofs.GameHop.StateSim.isQueryBoundP_false A 0 |>.of_imp fun _ h => by cases h)

end LibsignalBridges

end

end Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti
