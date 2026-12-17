/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bCommon
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux
import VCVio.OracleComp.EvalDist.Measure

namespace Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2c

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme SMScheme)
open _root_.CryptoGames.SM
  (Config GameState Pos Record RecvResult
   authLosingConditionsAvoided healedBy lastLeakGuessAdmissible ltOpt maxOpt spec)
open _root_.CryptoGames.SM.Engine
  (VP Ctx HM EState EM Hooks vSend vRecv commitE abortE deliverE injectE)
open _root_.CryptoGames.SM.Construction
  (Header PartyState healEpoch realParty mkParties sampleT SchemeAdversary)
open _root_.CryptoGames.SM.Construction.AuthL11
  (LeComp comp_inv_accept comp_inv_afterCorr comp_inv_record epMgmt_sync
   epoch_eq_other_of_sendsIn_succ eraseSt eraseSt_accept eraseSt_afterCorr eraseSt_authOK
   eraseSt_b eraseSt_chall eraseSt_comp eraseSt_corrAllowed eraseSt_corrs eraseSt_epoch
   eraseSt_idx eraseSt_inTransit eraseSt_leaks eraseSt_maxAcc eraseSt_record eraseSt_safeInj
   eraseSt_tL eraseSt_trans eraseSt_trivial eraseSt_win evalDist_bind_mono lImpl max_epoch_accept_succ max_epoch_eq_of_eq
   max_epoch_update_succ nilSpec pImpl run_challPrfImpl run_corrImpl run_liftH
   run_processImpl_none run_processImpl_some simulateQ_lImpl_run_lift_sampleT
   simulateQ_pImpl_challPrfQuery simulateQ_pImpl_corrQuery simulateQ_pImpl_processQuery
   simulateQ_pImpl_run_lift_sampleT trivial_false_of_safeInj)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (postLeak bucketAuthCfg PRNGBucketAuthState resolveCorrRoot liftPBucketAuth
   lookupPRNGBucketAuthF rootPRNGBucketAuthHybrid hooksPRNGBucketAuthHybrid
   initPRNGBucketAuthHybrid PRNGBucketAuthEState isHonestHdrPRNGBucket
   hooksPRNGBucketAuthMain hooksPRNGBucketAuthForgedHdr implPRNGBucketAuthGen
   runPRNGAuthBucketHybridGen redPRNGAuthBucketHybridMain redPRNGAuthBucketHybridForgedHdr
   LocalBucketAuthState lookupLocalBucketAuthF rootLocalBucketAuth hooksLocalBucketAuth
   hooksLocalBucketAuthMain hooksLocalBucketAuthForgedHdr initLocalBucketAuth
   LocalBucketAuthEState isHonestHdrLocalBucket implLocalBucketAuthGen localAuthBucketMain
   localAuthBucketForgedHdr)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
  (simulateQ_pImpl_liftPBucketAuth resolveCorrRoot_eq_of_corrRoot_eq resolveCorrRoot_idem
   postLeak_eraseSt admissible_ge_healEpoch epMgmt_some_cases epMgmt_le_qep
   epMgmt_win_st_trans_epoch epMgmt_eq_of_sendsIn_false leComp_of_support_left
   postLeak_epMgmt_of_true postLeak_afterCorr_of_true accept_core_invs_gen
   record_send_core_invs_gen)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bCommon
  (tL_mem_epMgmt run_commitE_prngBucket support_vSend_props support_vRecv_props
   authOutBucket stepPBucketGen runPBucketGen stepPBucketGen_state_eq_of_abort_or_win
   runPBucketGen_doomed eraseSt_set_win)

section Hop2cProofs

set_option linter.unusedSectionVars false

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}

local notation "PBSt" => PRNGBucketAuthState T Sig K I
local notation "LBSt" => LocalBucketAuthState T Sig K I
local notation "VPP'" => VP Γ T (Option Sig) SS RS
local notation "VPL'" => VP Γ T Sig SS RS
local notation "CtxP'" => Ctx Γ T (Option Sig) SS RS M E
local notation "CtxL'" => Ctx Γ T Sig SS RS M E
local notation "EsP" => EState (VPP') M (Header T × E) (PBSt)
local notation "EsL" => EState (VPL') M (Header T × E) (LBSt)
local notation "EsPw" => PRNGBucketAuthEState Γ T Sig SS RS M E K I
local notation "EsLw" => LocalBucketAuthEState Γ T Sig SS RS M E K I
local notation "PRNGGs" => CryptoGames.PRFPRNG.GameState Sig I K
local notation "SMSpecAuth" => unifSpec + spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "SMCompAuth" => OracleComp (unifSpec + spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E))

local macro "run_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte] $(loc)?)
local macro "run_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, $xs,*] $(loc)?)
local macro "supp_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, $xs,*] $(loc)?)

@[local simp]
private theorem simulateQ_pImpl_liftPBucketAuth_local [DecidableEq I]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) {α : Type} (q : PRFPRNG.AdversaryComp Sig I K α)
    (s : PBSt) :
    simulateQ (pImpl prng) ((liftPBucketAuth (T := T) q).run s) =
      (simulateQ (pImpl prng) q >>= fun a => pure (a, s)) :=
  simulateQ_pImpl_liftPBucketAuth prng q s

/-! ### 1. Shared Relations & Core `SyncCoreTop` -/

private def RelCacheBucketAuth (hP : PBSt) (ep : ℕ)
    (cP : Option (T × Option Sig × K)) (cL : Option (T × Sig × K)) : Prop :=
  (cP = none ∧ cL = none) ∨
  ∃ Tc σP σL k,
    cP = some (Tc, σP, k) ∧ cL = some (Tc, σL, k) ∧
      (∀ s, resolveCorrRoot hP ep σP = some s → s = σL)

private structure RelVPBucketAuth (hP : PBSt) (ep : ℕ) (P : Party)
    (vpP : VPP') (vpL : VPL') : Prop where
  id_P : vpP.id = P
  tcur_P : vpP.tcur = ep
  id_L : vpL.id = P
  tcur_L : vpL.tcur = ep
  γ_eq : vpP.γ = vpL.γ
  Tcur_eq : vpP.curCkaMsg = vpL.curCkaMsg
  vS_eq : vpP.vS = vpL.vS
  vR_eq : ∀ t', vpP.vR t' = vpL.vR t'
  root_eq : ∀ s, resolveCorrRoot hP ep vpP.root = some s → s = vpL.root

private theorem relCacheBucketAuth_of_corrRoot_eq {h1 h2 : PBSt}
    (hcr : h1.corrRoot = h2.corrRoot) {ep : ℕ}
    {cP : Option (T × Option Sig × K)} {cL : Option (T × Sig × K)}
    (h : RelCacheBucketAuth h1 ep cP cL) : RelCacheBucketAuth h2 ep cP cL := by
  rcases h with h0 | ⟨Tc, σP, σL, k, hP0, hL0, hres⟩
  · exact Or.inl h0
  · exact Or.inr ⟨Tc, σP, σL, k, hP0, hL0, fun s hs =>
      hres s (by rwa [resolveCorrRoot_eq_of_corrRoot_eq hcr])⟩

private theorem relVPBucketAuth_of_corrRoot_eq {h1 h2 : PBSt}
    (hcr : h1.corrRoot = h2.corrRoot) {ep : ℕ} {P : Party}
    {vpP : VPP'} {vpL : VPL'}
    (h : RelVPBucketAuth h1 ep P vpP vpL) : RelVPBucketAuth h2 ep P vpP vpL :=
  ⟨h.id_P, h.tcur_P, h.id_L, h.tcur_L, h.γ_eq, h.Tcur_eq, h.vS_eq, h.vR_eq,
    fun s hs => h.root_eq s (by rwa [resolveCorrRoot_eq_of_corrRoot_eq hcr])⟩

private theorem relRoot_of_set_corrRoot {hP0 hP1 : PBSt}
    {eC ep : ℕ} {σC σL : Sig} {σP : Option Sig}
    (hcr1 : hP1.corrRoot = some (eC, σC))
    (hres : ∀ s, resolveCorrRoot hP0 ep σP = some s → s = σL)
    (heC : ep = eC → σL = σC) :
    ∀ s, resolveCorrRoot hP1 ep σP = some s → s = σL := by
  intro s hs
  cases hr : σP with
  | some s' =>
    rw [hr] at hs; simp only [resolveCorrRoot, Option.some.injEq] at hs; subst hs
    exact hres s' (by simp [resolveCorrRoot, hr])
  | none =>
    rw [hr] at hs; simp only [resolveCorrRoot, hcr1] at hs
    by_cases heq : (ep == eC) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hs; subst hs
      exact (heC (beq_iff_eq.mp heq)).symm
    · simp [heq] at hs

private theorem relVP_of_set_corrRoot {hP0 hP1 : PBSt}
    {eC ep : ℕ} {σC : Sig} {P : Party}
    {vpP : VPP'} {vpL : VPL'}
    (hcr1 : hP1.corrRoot = some (eC, σC)) (hvp : RelVPBucketAuth hP0 ep P vpP vpL)
    (heC : ep = eC → vpL.root = σC) : RelVPBucketAuth hP1 ep P vpP vpL :=
  ⟨hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L, hvp.γ_eq, hvp.Tcur_eq, hvp.vS_eq, hvp.vR_eq,
    relRoot_of_set_corrRoot hcr1 hvp.root_eq heC⟩

private theorem relCache_of_set_corrRoot {hP0 hP1 : PBSt}
    {eC ep : ℕ} {σC : Sig} {cP : Option (T × Option Sig × K)} {cL : Option (T × Sig × K)}
    (hcr1 : hP1.corrRoot = some (eC, σC)) (hc : RelCacheBucketAuth hP0 ep cP cL)
    (heC : ep = eC → ∀ Tc σL k, cL = some (Tc, σL, k) → σL = σC) :
    RelCacheBucketAuth hP1 ep cP cL := by
  rcases hc with h0 | ⟨Tc, σP, σL, k, hP_s, hL_s, hres⟩
  · exact Or.inl h0
  · exact Or.inr ⟨Tc, σP, σL, k, hP_s, hL_s,
      relRoot_of_set_corrRoot hcr1 hres (fun h => heC h Tc σL k hL_s)⟩

private theorem isHonestHdr_eq_of_relCache [DecidableEq T]
    {hP : PBSt} {hL : LBSt} (hdr : Header T)
    (hcache : RelCacheBucketAuth hP hdr.1 (hP.cache hdr.1) (hL.cache hdr.1)) :
    isHonestHdrPRNGBucket hP hdr = isHonestHdrLocalBucket hL hdr := by
  unfold isHonestHdrPRNGBucket isHonestHdrLocalBucket
  rcases hcache with ⟨hP0, hL0⟩ | ⟨Tc, _, _, _, hP0, hL0, _⟩ <;> cases hdr.2 <;> simp [hP0, hL0]

/-- Shared 15-field invariant core for both `SyncForgedTop` and `SyncMainTop`. -/
private structure SyncCoreTop (Δcka qep : ℕ) (esP : EsP) (sp : PRNGGs) (esL : EsL) : Prop where
  abortP : esP.abort = false
  abortL : esL.abort = false
  g_eq : eraseSt esP.g = eraseSt esL.g
  vp_rel : ∀ P, RelVPBucketAuth esP.h (esL.g.epoch P) P (esP.g.st P) (esL.g.st P)
  cache_rel : ∀ t', RelCacheBucketAuth esP.h t' (esP.h.cache t') (esL.h.cache t')
  fTable_lt : ∀ t0, t0 < qep + 1 → esP.h.fTable t0 = esL.h.fTable t0
  table_top : sp.table = esL.h.fTable (qep + 1)
  sp_b : sp.b = true
  epoch_le_qep : ∀ P, esL.g.epoch P ≤ qep
  comp_inv : ∀ pos ∈ esL.g.comp, healedBy esL.g.tL (2 + Δcka) pos.epoch = false
  trans_epoch : ∀ r ∈ esL.g.trans, r.pos.epoch ≤ esL.g.epoch r.pos.sender ∧ r.ct.1.1 = r.pos.epoch
  vp_curCka : ∀ P, P.sendsIn (esL.g.epoch P + 1) = false → 0 < esL.g.epoch P →
    ∀ Tc, (esL.g.st P).curCkaMsg = some Tc → ∃ σc k, esL.h.cache (esL.g.epoch P) = some (Tc, σc, k)
  trans_cache : ∀ r ∈ esL.g.trans, 0 < r.pos.epoch →
    ∀ Tc, r.ct.1.2 = some Tc → ∃ σc k, esL.h.cache r.pos.epoch = some (Tc, σc, k)
  epoch_le : ∀ P, esL.g.epoch P ≤ esL.g.epoch P.other + 1
  epoch_sends : ∀ P, esL.g.epoch P.other < esL.g.epoch P → P.sendsIn (esL.g.epoch P) = true

private theorem SyncCoreTop.set_win [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {Δcka qep : ℕ} {esP : EsP} {sp : PRNGGs} {esL : EsL}
    (hc : SyncCoreTop Δcka qep esP sp esL) :
    SyncCoreTop Δcka qep { esP with g := { esP.g with win := true } } sp
      { esL with g := { esL.g with win := true } } := by
  have hg := hc.g_eq
  refine ⟨hc.abortP, hc.abortL, ?_, hc.vp_rel, hc.cache_rel, hc.fTable_lt,
    hc.table_top, hc.sp_b, hc.epoch_le_qep, hc.comp_inv, hc.trans_epoch,
    hc.vp_curCka, hc.trans_cache, hc.epoch_le, hc.epoch_sends⟩
  simp [eraseSt, eraseSt_epoch hg, eraseSt_idx hg, eraseSt_tL hg, eraseSt_trans hg,
    eraseSt_chall hg, eraseSt_comp hg, eraseSt_maxAcc hg, eraseSt_b hg,
    eraseSt_leaks hg, eraseSt_corrs hg]

private theorem SyncCoreTop.of_h_step {Δcka qep : ℕ} {esP : EsP} {sp sp1 : PRNGGs} {esL : EsL}
    {hP1 : PBSt} {hL1 : LBSt}
    (hc : SyncCoreTop Δcka qep esP sp esL)
    (hcr : esP.h.corrRoot = hP1.corrRoot)
    (hcP1 : hP1.cache = esP.h.cache) (hcL1 : hL1.cache = esL.h.cache)
    (hb1 : sp1.b = true) (hft1 : ∀ t', t' < qep + 1 → hP1.fTable t' = hL1.fTable t')
    (htop1 : sp1.table = hL1.fTable (qep + 1)) :
    SyncCoreTop Δcka qep { esP with h := hP1 } sp1 { esL with h := hL1 } :=
  ⟨hc.abortP, hc.abortL, hc.g_eq,
    fun P => relVPBucketAuth_of_corrRoot_eq hcr (hc.vp_rel P),
    fun t' => by rw [hcP1, hcL1]; exact relCacheBucketAuth_of_corrRoot_eq hcr (hc.cache_rel t'),
    hft1, htop1, hb1, hc.epoch_le_qep, hc.comp_inv, hc.trans_epoch,
    fun P h1 h2 Tc h3 => by rw [hcL1]; exact hc.vp_curCka P h1 h2 Tc h3,
    fun r hr h1 Tc h2 => by rw [hcL1]; exact hc.trans_cache r hr h1 Tc h2,
    hc.epoch_le, hc.epoch_sends⟩

private theorem SyncCoreTop.of_accept [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {Δcka qep : ℕ} {esP : EsP} {sp sp1 : PRNGGs} {esL : EsL}
    {hP1 : PBSt} {hL1 : LBSt}
    {P : Party} {c : Header T × E} {vpP' : VPP'} {vpL' : VPL'} {pos : Pos}
    (hc : SyncCoreTop Δcka qep esP sp esL)
    (hpos_ep : pos.epoch = c.1.1) (htle : c.1.1 ≤ esL.g.epoch P + 1) (hns : P.sendsIn c.1.1 = false)
    (hvp' : RelVPBucketAuth hP1 (max (esL.g.epoch P) c.1.1) P vpP' vpL')
    (hcr : esP.h.corrRoot = hP1.corrRoot)
    (hcP1 : hP1.cache = esP.h.cache) (hcL1 : hL1.cache = esL.h.cache)
    (hb1 : sp1.b = true) (hft1 : ∀ t', t' < qep + 1 → hP1.fTable t' = hL1.fTable t')
    (htop1 : sp1.table = hL1.fTable (qep + 1))
    (hcur_le : c.1.1 ≤ esL.g.epoch P → vpL'.curCkaMsg = (esL.g.st P).curCkaMsg)
    (hnew_le_other : c.1.1 = esL.g.epoch P + 1 → c.1.1 ≤ esL.g.epoch P.other) :
    SyncCoreTop Δcka qep
      { esP with g := esP.g.accept P vpP' pos, h := hP1 } sp1
      { esL with g := esL.g.accept P vpL' pos, h := hL1 } := by
  obtain ⟨h_qep, h_tr, h_cur, h_tc, h_le, h_sends⟩ := accept_core_invs_gen hpos_ep htle hns hcL1
    hc.epoch_le_qep hc.trans_epoch hc.vp_curCka hc.trans_cache hc.epoch_le hc.epoch_sends
    hcur_le hnew_le_other
  refine ⟨hc.abortP, hc.abortL, eraseSt_accept hc.g_eq P vpP' vpL' pos, ?_,
    fun t' => by rw [hcP1, hcL1]; exact relCacheBucketAuth_of_corrRoot_eq hcr (hc.cache_rel t'),
    hft1, htop1, hb1, h_qep, comp_inv_accept esL.g (2 + Δcka) P vpL' pos hc.comp_inv,
    h_tr, h_cur, h_tc, h_le, h_sends⟩
  intro Q; dsimp only [GameState.accept, GameState.delete]
  by_cases hQ : Q = P
  · subst Q; simp only [Function.update_self, hpos_ep]; exact hvp'
  · simp only [Function.update_of_ne hQ]; exact relVPBucketAuth_of_corrRoot_eq hcr (hc.vp_rel Q)

private theorem SyncCoreTop.afterCorr [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {Δcka qep : ℕ} {esP : EsP} {sp sp' : PRNGGs} {esL : EsL}
    {hP' : PBSt} (hc : SyncCoreTop Δcka qep esP sp esL) (P : Party)
    (hvp : ∀ Q, RelVPBucketAuth hP' (esL.g.epoch Q) Q (esP.g.st Q) (esL.g.st Q))
    (hcache : ∀ t', RelCacheBucketAuth hP' t' (hP'.cache t') (esL.h.cache t'))
    (hft : ∀ t0, t0 < qep + 1 → hP'.fTable t0 = esL.h.fTable t0)
    (htop : sp'.table = esL.h.fTable (qep + 1)) (hb : sp'.b = true) :
    SyncCoreTop Δcka qep { g := esP.g.afterCorr P, h := hP' } sp' { g := esL.g.afterCorr P, h := esL.h } :=
  ⟨rfl, rfl, eraseSt_afterCorr hc.g_eq P, hvp, hcache, hft, htop, hb, hc.epoch_le_qep,
    comp_inv_afterCorr esL.g (2 + Δcka) (by omega) P (fun r hr => (hc.trans_epoch r hr).1) hc.comp_inv,
    hc.trans_epoch, hc.vp_curCka, hc.trans_cache, hc.epoch_le, hc.epoch_sends⟩

private theorem SyncCoreTop.of_record [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {Δcka qep : ℕ} {esP : EsP} {sp sp1 : PRNGGs} {esL : EsL}
    {s₁P : CtxP'} {s₁L : CtxL'} {vpP' : VPP'} {vpL' : VPL'} {hP1 : PBSt} {hL1 : LBSt}
    {P : Party} {m : M} {c : Header T × E}
    (hc : SyncCoreTop Δcka qep esP sp esL)
    (hs₁_er : eraseSt s₁P = eraseSt s₁L) (hs₁_trans : s₁L.trans = esL.g.trans) (hs₁L_st : s₁L.st = esL.g.st)
    (hs₁_ep_fn : s₁L.epoch = if P.sendsIn (esL.g.epoch P + 1) then Function.update esL.g.epoch P (esL.g.epoch P + 1) else esL.g.epoch)
    (hs₁_comp_imp : (∀ pos ∈ esL.g.comp, healedBy esL.g.tL (2 + Δcka) pos.epoch = false) →
      ∀ pos ∈ s₁L.comp, healedBy s₁L.tL (2 + Δcka) pos.epoch = false)
    (hs₁_qep : ∀ Q, s₁L.epoch Q ≤ qep) (hc_hdr : c.1 = (if P.sendsIn (esL.g.epoch P + 1) then esL.g.epoch P + 1 else esL.g.epoch P, vpL'.curCkaMsg))
    (hsends_c : P.sendsIn (esL.g.epoch P + 1) = true →
      (∃ T' k, vpL'.curCkaMsg = some T' ∧ hL1.cache (esL.g.epoch P + 1) = some (T', vpL'.root, k)) ∧
      (∀ t', t' ≠ esL.g.epoch P + 1 → hL1.cache t' = esL.h.cache t'))
    (hns_c : P.sendsIn (esL.g.epoch P + 1) = false → hL1.cache = esL.h.cache ∧ vpL'.curCkaMsg = (esL.g.st P).curCkaMsg)
    (hvp : ∀ Q, RelVPBucketAuth hP1 ((s₁L.record (2 + Δcka) P vpL' ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩ false).epoch Q) Q
      ((s₁P.record (2 + Δcka) P vpP' ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩ false).st Q)
      ((s₁L.record (2 + Δcka) P vpL' ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩ false).st Q))
    (hcache : ∀ t', RelCacheBucketAuth hP1 t' (hP1.cache t') (hL1.cache t'))
    (hft1 : ∀ t', t' < qep + 1 → hP1.fTable t' = hL1.fTable t') (htop1 : sp1.table = hL1.fTable (qep + 1)) (hb1 : sp1.b = true) :
    SyncCoreTop Δcka qep
      { g := s₁P.record (2 + Δcka) P vpP' ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩ false, h := hP1 } sp1
      { g := s₁L.record (2 + Δcka) P vpL' ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩ false, h := hL1 } :=
  let ⟨h_tr, h_cur, h_tc, h_le, h_sends⟩ := record_send_core_invs_gen (Δ := 2 + Δcka) (m := m)
    hs₁_trans hs₁L_st hs₁_ep_fn hc_hdr hc.trans_epoch hc.vp_curCka hc.trans_cache hc.epoch_le hc.epoch_sends hsends_c hns_c
  ⟨rfl, rfl, eraseSt_record hs₁_er (2 + Δcka) P vpP' vpL' _ false, hvp, hcache, hft1, htop1, hb1, hs₁_qep,
    comp_inv_record s₁L (2 + Δcka) P vpL' _ false rfl (hs₁_comp_imp hc.comp_inv), h_tr, h_cur, h_tc, h_le, h_sends⟩

private theorem realParty_eq_of_relVP {hP : PBSt} {ep : ℕ} {P : Party} {vpP : VPP'} {vpL : VPL'}
    (hvp : RelVPBucketAuth hP ep P vpP vpL) :
    realParty vpP vpP.γ vpL.root vpP.vS vpP.vR = realParty vpL vpL.γ vpL.root vpL.vS vpL.vR := by
  dsimp only [realParty]
  rw [hvp.id_P, hvp.id_L, hvp.γ_eq, hvp.Tcur_eq, hvp.tcur_P, hvp.tcur_L, hvp.vS_eq, funext hvp.vR_eq]

private theorem SyncCoreTop.init {Δcka qep : ℕ} {γA γB : Γ} {ss : SS} {rs : RS}
    {σP : Option Sig} {σL : Sig} {hP0 : PBSt} {sp0 : PRNGGs} {hL0 : LBSt}
    (hσ_rel : ∀ s, σP = some s → s = σL) (hcr0 : hP0.corrRoot = none) (hb0 : sp0.b = true)
    (hcP0 : hP0.cache = fun _ => none) (hcL0 : hL0.cache = fun _ => none)
    (hft0 : ∀ t', t' < qep + 1 → hP0.fTable t' = hL0.fTable t') (htop0 : sp0.table = hL0.fTable (qep + 1)) :
    SyncCoreTop (M := M) (E := E) Δcka qep
      ({ g := { st := fun P => match P with | .A => (mkParties γA γB σP ss rs).1 | .B => (mkParties γA γB σP ss rs).2, b := false }, h := hP0 } : EsP) sp0
      ({ g := { st := fun P => match P with | .A => (mkParties γA γB σL ss rs).1 | .B => (mkParties γA γB σL ss rs).2, b := false }, h := hL0 } : EsL) :=
  ⟨rfl, rfl, rfl,
    (fun P => by cases P <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
      fun s hs => hσ_rel s (by cases σP <;> simp [mkParties, resolveCorrRoot, hcr0] at hs ⊢; exact hs)⟩),
    (fun _ => by rw [hcP0, hcL0]; exact Or.inl ⟨rfl, rfl⟩), hft0, htop0, hb0,
    (fun _ => by simp), (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ _ h => by simp at h), (fun _ h => by cases h), (fun _ => by simp), (fun _ h => by simp at h)⟩

/-! ### 2. Hook & Engine Couplings (`root`, `startSend`, `vSend`, `vRecv`, `deliverE`, `injectE`) -/

section TopSteps

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ)

private def hkPRNGBucketChoice (forgedMode : Bool) (t : ℕ) :
    Hooks (PRFPRNG.spec Sig I K) (PBSt)
      Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS :=
  if forgedMode then hooksPRNGBucketAuthForgedHdr cka prng fs Δcka qep tL t
  else hooksPRNGBucketAuthMain cka prng fs Δcka qep tL t

private def hkLocalBucketChoice (forgedMode : Bool) :
    Hooks nilSpec (LBSt) Γ T Sig SS RS M E CCoins Γ Sig SS RS :=
  if forgedMode then hooksLocalBucketAuthForgedHdr cka prng fs Δcka qep tL
  else hooksLocalBucketAuthMain cka prng fs Δcka qep tL

local notation "hkP" => hkPRNGBucketChoice cka prng fs Δcka qep tL
local notation "hkL" => hkLocalBucketChoice cka prng fs Δcka qep tL

@[local simp]
private theorem run_commitE_PRNGBucketChoice (fm : Bool) (t : ℕ)
    (s : CtxP') (P : Party)
    (old new : VPP') (pos : Pos) (es : EsP) :
    (commitE (hkP fm t) s P old new pos).run es = pure (some (s.accept P new pos), es) :=
  run_commitE_prngBucket (hkP fm t) (by intro _ _ _ _; cases fm <;> rfl) s P old new pos es

@[local simp]
private theorem run_commitE_LocalBucketChoice (fm : Bool)
    (s : CtxL') (P : Party)
    (old new : VPL') (pos : Pos) (es : EsL) :
    (commitE (hkL fm) s P old new pos).run es = pure (some (s.accept P new pos), es) := by
  cases fm <;>
    simp [hkLocalBucketChoice, commitE, hooksLocalBucketAuthForgedHdr, hooksLocalBucketAuthMain,
      hooksLocalBucketAuth, GameState.accept]

private theorem leComp_lookupBucketAuthF (t0 : ℕ) (ik : I)
    (hP : PBSt) (sp : PRNGGs) (hL : LBSt)
    (hft : ∀ t', t' < qep + 1 → hP.fTable t' = hL.fTable t') (ht0 : t0 < qep + 1) :
    LeComp (fun rP rL =>
        rP.1.1 = rL.1 ∧ rP.2 = sp ∧ rP.1.2.cache = hP.cache ∧ rP.1.2.corrRoot = hP.corrRoot ∧
        rL.2.cache = hL.cache ∧ (∀ t', t' < qep + 1 → rP.1.2.fTable t' = rL.2.fTable t') ∧
        rL.2.fTable (qep + 1) = hL.fTable (qep + 1))
      ((simulateQ (pImpl prng) ((lookupPRNGBucketAuthF (T := T) (Sig := Sig) t0 ik).run hP)).run sp)
      (simulateQ lImpl ((lookupLocalBucketAuthF (T := T) (Sig := Sig) t0 ik).run hL)) := by
  unfold lookupPRNGBucketAuthF lookupLocalBucketAuthF
  run_simp; rw [hft t0 ht0]
  cases hlk : (hL.fTable t0).lookup ik with
  | some k =>
    run_simp
    exact LeComp.pure ⟨rfl, rfl, rfl, rfl, rfl, hft, rfl⟩
  | none =>
    run_simp [simulateQ_pImpl_run_lift_sampleT, simulateQ_lImpl_run_lift_sampleT]
    refine LeComp.sample_bind ($ᵗ K) fun k _ => ?_
    exact LeComp.pure ⟨rfl, rfl, rfl, rfl, rfl, fun t' ht' => by
      by_cases heq : t' = t0 <;> simp [heq, hft t' ht'], by simp [show qep + 1 ≠ t0 by omega]⟩

private def RootTopPost (t0 : ℕ) (pl : Bool) (σ0 : Sig) (hP : PBSt) (hL : LBSt)
    (rP : (Option (Option Sig × K) × PBSt) × PRNGGs) (rL : (Sig × K) × LBSt) : Prop :=
  rP.1.1 = none ∨
  ∃ σP σL k, rP.1.1 = some (σP, k) ∧ rL.1 = (σL, k) ∧ (∀ s, σP = some s → s = σL) ∧
    (pl = false → rP.2.σ = σL ∧ rP.1.2.corrRoot = none ∧
      (t0 < healEpoch tL → σP = some σL) ∧ (healEpoch tL ≤ t0 → σP = none)) ∧
    (pl = true → σP = some σL ∧ (rP.1.2.corrRoot = hP.corrRoot ∨
      (hP.corrRoot = none ∧ rP.1.2.corrRoot = some (t0 - 1, σ0)))) ∧
    rP.2.b = true ∧ rP.1.2.cache = hP.cache ∧ rL.2.cache = hL.cache ∧
    (∀ t', t' < qep + 1 → rP.1.2.fTable t' = rL.2.fTable t') ∧ rP.2.table = rL.2.fTable (qep + 1)

private theorem leComp_rootBucketAuthTop (t0 : ℕ) (pl : Bool) (ik0 : I)
    (σv0 : Option Sig) (σ0 : Sig) (hP : PBSt) (sp : PRNGGs) (hL : LBSt)
    (ht0 : t0 < qep + 1) (hb : sp.b = true)
    (hft : ∀ t', t' < qep + 1 → hP.fTable t' = hL.fTable t') (htop : sp.table = hL.fTable (qep + 1))
    (hcr_pl : hP.corrRoot.isSome = true → pl = true)
    (hσ_res : ∀ s, resolveCorrRoot hP (t0 - 1) σv0 = some s → s = σ0)
    (hσ_pl_false : pl = false → sp.σ = σ0)
    (hσ_unres : pl = true → resolveCorrRoot hP (t0 - 1) σv0 = none →
      hP.corrRoot = none ∧ σv0 = none ∧ sp.σ = σ0) :
    LeComp (RootTopPost qep tL t0 pl σ0 hP hL)
      ((simulateQ (pImpl prng)
        ((rootPRNGBucketAuthHybrid (T := T) prng tL (qep + 1) t0 pl ik0 σv0).run hP)).run sp)
      (simulateQ lImpl ((rootLocalBucketAuth (T := T) prng qep tL t0 pl ik0 σ0).run hL)) := by
  unfold rootPRNGBucketAuthHybrid rootLocalBucketAuth
  rcases sp with ⟨σ_sp, b_sp, corr_sp, prng_sp, prf_sp, table_sp⟩
  dsimp only at hb htop hσ_pl_false hσ_unres; subst hb
  have hnot_gt : ¬ (qep + 1 < t0) := by omega
  have hnot_eq : ¬ (t0 = qep + 1) := by omega
  have hpure_none : ∀ {pL} {hP' : PBSt} {sp' : PRNGGs},
      LeComp (RootTopPost qep tL t0 pl σ0 hP hL) (pure ((none, hP'), sp')) pL :=
    fun {_ _ _} => LeComp.pure_left _ _ fun _ _ => Or.inl rfl
  run_simp [hnot_gt]
  cases pl
  · have hcr_none : hP.corrRoot = none := Option.not_isSome_iff_eq_none.mp fun hcr => by cases hcr_pl hcr
    have hσ_eq : σ_sp = σ0 := hσ_pl_false rfl; subst σ_sp
    have hpure_pf : ∀ (σP : Option Sig) (σL : Sig) (k : K) {hP' : PBSt} {sp' : PRNGGs} {hL' : LBSt},
        (∀ s, σP = some s → s = σL) → sp'.σ = σL → hP'.corrRoot = none →
        (t0 < healEpoch tL → σP = some σL) → (healEpoch tL ≤ t0 → σP = none) →
        sp'.b = true → hP'.cache = hP.cache → hL'.cache = hL.cache →
        (∀ t', t' < qep + 1 → hP'.fTable t' = hL'.fTable t') → sp'.table = hL'.fTable (qep + 1) →
        LeComp (RootTopPost qep tL t0 false σ0 hP hL) (pure ((some (σP, k), hP'), sp')) (pure ((σL, k), hL')) :=
      fun σP σL k {_ _ _} hr hσ hcr hlt hge hb' hcP hcL hft' htop' =>
        LeComp.pure (Or.inr ⟨σP, σL, k, rfl, rfl, hr, (fun _ => ⟨hσ, hcr, hlt, hge⟩),
          (fun h => by cases h), hb', hcP, hcL, hft', htop'⟩)
    run_simp [Bool.false_or, hcr_none, Option.isSome_none, decide_false, hnot_eq]
    by_cases hge_tH : (!(t0 < healEpoch tL)) = true
    · simp only [hge_tH, ↓reduceIte]
      have hlt_false : t0 < healEpoch tL → False := fun hlt => by simp [hlt] at hge_tH
      by_cases his_tH : (tL.isSome && decide (t0 = healEpoch tL)) = true
      · run_simp [his_tH, simulateQ_pImpl_liftPBucketAuth_local, simulateQ_pImpl_processQuery, run_processImpl_none]
        cases prf_sp
        · run_simp [simulateQ_lImpl_run_lift_sampleT]
          refine LeComp.sample_bind ($ᵗ I) fun ir _ => ?_
          run_simp [simulateQ_pImpl_run_lift_sampleT]
          refine LeComp.sample_bind ($ᵗ K) fun kRand _ => ?_
          exact hpure_pf none (prng.up σ0 ir).1 kRand (fun _ h => by cases h) rfl hcr_none
            (fun h => (hlt_false h).elim) (fun _ => rfl) rfl rfl rfl hft htop
        · run_simp; exact hpure_none
      · run_simp [his_tH, simulateQ_pImpl_liftPBucketAuth_local, simulateQ_pImpl_processQuery, run_processImpl_some]
        cases prf_sp
        · run_simp
          refine (leComp_lookupBucketAuthF prng qep t0 ik0 hP
            { σ := (prng.up σ0 ik0).1, b := true, corr := corr_sp, prng := prng_sp,
              prf := false, table := table_sp } hL hft ht0).bind ?_
          rintro ⟨⟨kP, hP1⟩, sp1⟩ ⟨kL, hL1⟩ ⟨rfl, rfl, hcP1, hcr1, hcL1, hft1, htop1⟩
          run_simp
          exact hpure_pf none (prng.up σ0 ik0).1 kP (fun _ h => by cases h) rfl (hcr1.trans hcr_none)
            (fun h => (hlt_false h).elim) (fun _ => rfl) rfl hcP1 hcL1 hft1 (by rw [htop1, ← htop])
        · run_simp; exact hpure_none
    · have hlt_tH : t0 < healEpoch tL := by simp at hge_tH; exact hge_tH
      have his_tH : (tL.isSome && decide (t0 = healEpoch tL)) = false := by simp [Nat.ne_of_lt hlt_tH]
      run_simp [hge_tH, his_tH, simulateQ_pImpl_liftPBucketAuth_local, simulateQ_pImpl_processQuery, run_processImpl_some]
      cases prf_sp
      · run_simp [simulateQ_pImpl_liftPBucketAuth_local, simulateQ_pImpl_corrQuery, run_corrImpl]
        exact hpure_pf (some (prng.up σ0 ik0).1) (prng.up σ0 ik0).1 (prng.up σ0 ik0).2
          (fun _ h => (Option.some.inj h).symm) rfl hcr_none (fun _ => rfl) (fun hge => by omega) rfl rfl rfl hft htop
      · run_simp; exact hpure_none
  · simp only [Bool.true_or, ↓reduceIte]
    have hpure_pl : ∀ {hP' : PBSt} {sp' : PRNGGs},
        (hP'.corrRoot = hP.corrRoot ∨ (hP.corrRoot = none ∧ hP'.corrRoot = some (t0 - 1, σ0))) →
        sp'.b = true → hP'.cache = hP.cache → hP'.fTable = hP.fTable → sp'.table = table_sp →
        LeComp (RootTopPost qep tL t0 true σ0 hP hL) (pure ((some (some (prng.up σ0 ik0).1, (prng.up σ0 ik0).2), hP'), sp'))
          (pure (((prng.up σ0 ik0).1, (prng.up σ0 ik0).2), hL)) :=
      fun {_ _} hcr' hb' hc' hft' htop' => LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl,
        (fun _ h => (Option.some.inj h).symm), (fun h => by cases h), (fun _ => ⟨rfl, hcr'⟩),
        hb', hc', rfl, (fun t' ht' => hft' ▸ hft t' ht'), htop'.trans htop⟩)
    cases hres : resolveCorrRoot hP (t0 - 1) σv0 with
    | some σ =>
      have hσ_eq : σ = σ0 := hσ_res σ hres; subst σ; run_simp
      exact hpure_pl (Or.inl rfl) rfl rfl rfl rfl
    | none =>
      obtain ⟨hcr_none, _, hσ_eq⟩ := hσ_unres rfl hres; subst σ_sp
      run_simp [simulateQ_pImpl_liftPBucketAuth_local, simulateQ_pImpl_corrQuery, run_corrImpl]
      cases prf_sp
      · run_simp
        exact hpure_pl (Or.inr ⟨hcr_none, rfl⟩) rfl rfl rfl rfl
      · run_simp; exact hpure_none

private theorem leComp_optCoins_top {α β : Type}
    {R : (α × PBSt) × PRNGGs →
         β × LBSt → Prop}
    (r_coins : Option CCoins)
    (fP : CCoins → HM (PRFPRNG.spec Sig I K) (PBSt) α)
    (fL : CCoins → HM nilSpec (LBSt) β)
    (hP : PBSt) (sp : PRNGGs) (hL : LBSt)
    (h : ∀ coins, LeComp R
      ((simulateQ (pImpl prng) ((fP coins).run hP)).run sp)
      (simulateQ lImpl ((fL coins).run hL))) :
    LeComp R
      ((simulateQ (pImpl prng)
        ((match r_coins with | some c => pure c >>= fP | none => StateT.lift (sampleT CCoins) >>= fP).run hP)).run sp)
      (simulateQ lImpl
        ((match r_coins with | some c => pure c >>= fL | none => StateT.lift (sampleT CCoins) >>= fL).run hL)) := by
  cases r_coins with
  | some coins => simpa only [pure_bind] using h coins
  | none =>
    rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind, simulateQ_bind,
      simulateQ_pImpl_run_lift_sampleT, simulateQ_lImpl_run_lift_sampleT, bind_assoc, bind_assoc]
    exact LeComp.sample_bind ($ᵗ CCoins) fun coins _ => by simpa only [pure_bind] using h coins

private def StartSendRelBucketTop (e : ℕ) (pl : Bool)
    (vpL : VPL') (hP : PBSt)
    (hL : LBSt)
    (rP : (Option (Γ × T × Option Sig × SS) × PBSt) × PRNGGs)
    (rL : Option (Γ × T × Sig × SS) × LBSt) : Prop :=
  rP.1.1 = none ∨
  ∃ γ' T' σP σL k,
    rP.1.1 = some (γ', T', σP, fs.initSender k) ∧ rL.1 = some (γ', T', σL, fs.initSender k) ∧
    (∀ s, σP = some s → s = σL) ∧
    (pl = false → rP.2.σ = σL ∧ rP.1.2.corrRoot = none ∧
      (e + 1 < healEpoch tL → σP = some σL) ∧ (healEpoch tL ≤ e + 1 → σP = none)) ∧
    (pl = true → σP = some σL ∧
      (rP.1.2.corrRoot = hP.corrRoot ∨ (hP.corrRoot = none ∧ rP.1.2.corrRoot = some (e, vpL.root)))) ∧
    rP.2.b = true ∧ rP.1.2.cache (e + 1) = some (T', σP, k) ∧ rL.2.cache (e + 1) = some (T', σL, k) ∧
    (∀ t', t' ≠ e + 1 → rP.1.2.cache t' = hP.cache t' ∧ rL.2.cache t' = hL.cache t') ∧
    (∀ t', t' < qep + 1 → rP.1.2.fTable t' = rL.2.fTable t') ∧
    rP.2.table = rL.2.fTable (qep + 1)

private theorem leComp_startSendBucketAuthTop (fm : Bool) {e : ℕ} {P : Party}
    {gP : CtxP'} {gL : CtxL'}
    {vpP : VPP'} {vpL : VPL'} {r_coins : Option CCoins}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    (hpl_eq : postLeak tL gP = postLeak tL gL) (hvp : RelVPBucketAuth hP e P vpP vpL)
    (hft : ∀ t', t' < qep + 1 → hP.fTable t' = hL.fTable t') (htop : sp.table = hL.fTable (qep + 1))
    (hb : sp.b = true) (he_lt : e + 1 < qep + 1)
    (hcr_pl : hP.corrRoot.isSome = true → postLeak tL gL = true)
    (hσ_pl_false : postLeak tL gL = false → sp.σ = vpL.root)
    (hσ_unres : postLeak tL gL = true → resolveCorrRoot hP e vpP.root = none →
      hP.corrRoot = none ∧ vpP.root = none ∧ sp.σ = vpL.root) :
    LeComp (StartSendRelBucketTop fs qep tL e (postLeak tL gL) vpL hP hL)
      ((simulateQ (pImpl prng) (((hkP fm (qep + 1)).startSend gP P (e + 1) vpP.γ vpP.root r_coins).run hP)).run sp)
      (simulateQ lImpl (((hkL fm).startSend gL P (e + 1) vpL.γ vpL.root r_coins).run hL)) := by
  have hssP : (hkP fm (qep + 1)).startSend = (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL (qep + 1)).startSend := by
    cases fm <;> rfl
  have hssL : (hkL fm).startSend = (hooksLocalBucketAuth cka prng fs Δcka qep tL).startSend := by
    cases fm <;> rfl
  rw [hssP, hssL]; unfold hooksPRNGBucketAuthHybrid hooksLocalBucketAuth; dsimp only
  refine leComp_optCoins_top prng r_coins _ _ hP sp hL fun coins => ?_
  rw [hvp.γ_eq, hpl_eq]; run_simp
  refine (leComp_rootBucketAuthTop prng qep tL (e + 1) (postLeak tL gL)
    (cka.send vpL.γ coins).2.2 vpP.root vpL.root hP sp hL he_lt hb hft htop hcr_pl
    (by simpa using hvp.root_eq) hσ_pl_false (by simpa using hσ_unres)).bind ?_
  rintro ⟨⟨res_root, hP1⟩, sp1⟩ ⟨⟨σL, kL⟩, hL1⟩
    (hnone | ⟨σP, σL', k, hres_P, hres_L, hσ_rel, hplF, hplT, hb1, hcP1, hcL1, hft1, htop1⟩)
  · dsimp only at hnone; subst hnone; run_simp
    exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
  · dsimp only at hres_P hres_L; cases hres_L; subst hres_P
    run_simp
    exact LeComp.pure (Or.inr ⟨(cka.send vpL.γ coins).1, (cka.send vpL.γ coins).2.1,
      σP, σL, kL, rfl, rfl, hσ_rel, hplF, (by simpa using hplT), hb1, by simp, by simp,
      fun t' ht' => by dsimp only; rw [Function.update_of_ne ht', Function.update_of_ne ht', hcP1, hcL1]; exact ⟨rfl, rfl⟩,
      hft1, htop1⟩)

private def VSendRelBucketAuthTop (e : ℕ) (P : Party) (pl : Bool)
    (vpP : VPP') (vpL : VPL')
    (hP : PBSt) (sp : PRNGGs) (hL : LBSt)
    (rP : (Option (VPP' × (Header T × E)) × PBSt) × PRNGGs)
    (rL : Option (VPL' × (Header T × E)) × LBSt) : Prop :=
  let e' := if P.sendsIn (e + 1) then e + 1 else e
  rP.1.1 = none ∨
  ∃ vpP' vpL' c,
    rP.1.1 = some (vpP', c) ∧ rL.1 = some (vpL', c) ∧ c.1 = (e', vpL'.curCkaMsg) ∧
    RelVPBucketAuth rP.1.2 e' P vpP' vpL' ∧ rP.2.b = true ∧
    (∀ t', t' < qep + 1 → rP.1.2.fTable t' = rL.2.fTable t') ∧ rP.2.table = rL.2.fTable (qep + 1) ∧
    (P.sendsIn (e + 1) = true →
      (∀ s, vpP'.root = some s → s = vpL'.root) ∧
      (pl = false → rP.2.σ = vpL'.root ∧ rP.1.2.corrRoot = none ∧
        (e + 1 < healEpoch tL → vpP'.root = some vpL'.root) ∧ (healEpoch tL ≤ e + 1 → vpP'.root = none)) ∧
      (pl = true → vpP'.root = some vpL'.root ∧
        (rP.1.2.corrRoot = hP.corrRoot ∨ (hP.corrRoot = none ∧ rP.1.2.corrRoot = some (e, vpL.root)))) ∧
      (∃ T' k, vpL'.curCkaMsg = some T' ∧
        rP.1.2.cache (e + 1) = some (T', vpP'.root, k) ∧ rL.2.cache (e + 1) = some (T', vpL'.root, k)) ∧
      (∀ t', t' ≠ e + 1 → rP.1.2.cache t' = hP.cache t' ∧ rL.2.cache t' = hL.cache t')) ∧
    (P.sendsIn (e + 1) = false →
      rP.1.2 = hP ∧ rP.2 = sp ∧ rL.2 = hL ∧
      vpP'.root = vpP.root ∧ vpL'.root = vpL.root ∧ vpL'.curCkaMsg = vpL.curCkaMsg)

private theorem leComp_vSendBucketAuthTop (fm : Bool) {e : ℕ} {P : Party}
    {gP : CtxP'} {gL : CtxL'}
    {vpP : VPP'} {vpL : VPL'} {m : M} {r_coins : Option CCoins}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    (hpl_eq : postLeak tL gP = postLeak tL gL) (hvp : RelVPBucketAuth hP e P vpP vpL)
    (hft : ∀ t', t' < qep + 1 → hP.fTable t' = hL.fTable t') (htop : sp.table = hL.fTable (qep + 1))
    (hb : sp.b = true) (he_lt : P.sendsIn (e + 1) = true → e + 1 < qep + 1)
    (hcr_pl : P.sendsIn (e + 1) = true → hP.corrRoot.isSome = true → postLeak tL gL = true)
    (hσ_pl_false : P.sendsIn (e + 1) = true → postLeak tL gL = false → sp.σ = vpL.root)
    (hσ_unres : P.sendsIn (e + 1) = true → postLeak tL gL = true →
      resolveCorrRoot hP e vpP.root = none → hP.corrRoot = none ∧ vpP.root = none ∧ sp.σ = vpL.root) :
    LeComp (VSendRelBucketAuthTop qep tL e P (postLeak tL gL) vpP vpL hP sp hL)
      ((simulateQ (pImpl prng) ((vSend (hkP fm (qep + 1)) gP P vpP m none r_coins).run hP)).run sp)
      (simulateQ lImpl ((vSend (hkL fm) gL P vpL m none r_coins).run hL)) := by
  have hfsP : (hkP fm (qep + 1)).fsSend = (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL (qep + 1)).fsSend := by
    cases fm <;> rfl
  have hfsL : (hkL fm).fsSend = (hooksLocalBucketAuth cka prng fs Δcka qep tL).fsSend := by
    cases fm <;> rfl
  unfold vSend; rw [hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L]
  by_cases hsends : P.sendsIn (e + 1) = true
  · run_simp [hsends]
    refine (leComp_startSendBucketAuthTop cka prng fs Δcka qep tL fm hpl_eq hvp hft htop hb
      (he_lt hsends) (hcr_pl hsends) (hσ_pl_false hsends) (hσ_unres hsends)).bind ?_
    rintro ⟨⟨res_ssP, hP1⟩, sp1⟩ ⟨res_ssL, hL1⟩
      (hnone | ⟨γ', T', σP, σL, k, hP_eq, hL_eq, hσ_rel, hplF, hplT, hb1, hcP_s, hcL_s, hc_o, hft1, htop1⟩)
    · dsimp only at hnone; subst hnone; run_simp
      exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · dsimp only at hP_eq hL_eq; subst hP_eq hL_eq; rw [hfsP, hfsL]
      run_simp [hooksPRNGBucketAuthHybrid, hooksLocalBucketAuth]
      refine LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, (by simp [hsends]), ?_, hb1, hft1, htop1,
        (fun _ => ⟨hσ_rel, hplF, hplT, ⟨T', k, rfl, hcP_s, hcL_s⟩, hc_o⟩),
        (fun hns => by rw [hsends] at hns; cases hns)⟩)
      simp only [hsends, ↓reduceIte]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvp.vR_eq, fun s hs => ?_⟩
      by_cases hpl : postLeak tL gL = true
      · rw [(hplT hpl).1] at hs; simp [resolveCorrRoot] at hs; exact hs.symm
      · have hcr1 : hP1.corrRoot = none := (hplF (Bool.eq_false_iff.mpr hpl)).2.1
        cases σP with
        | some s' => simp [resolveCorrRoot] at hs; subst hs; exact hσ_rel s' rfl
        | none => simp [resolveCorrRoot, hcr1] at hs
  · run_simp [hsends]
    have hns : P.sendsIn (e + 1) = false := Bool.eq_false_iff.mpr hsends
    rcases hvSL : vpL.vS with _ | ss
    · have hvSP : vpP.vS = none := hvp.vS_eq.trans hvSL
      run_simp [hvSP, hvp.tcur_P, hvp.tcur_L, hvp.Tcur_eq]
      exact LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, (by simp [hns]), (by simpa [hns] using hvp),
        hb, hft, htop, (fun hs => by rw [hns] at hs; cases hs), (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩)
    · have hvSP : vpP.vS = some ss := hvp.vS_eq.trans hvSL
      rw [hfsP, hfsL]
      run_simp [hvSP, hooksPRNGBucketAuthHybrid, hooksLocalBucketAuth, hvp.tcur_P, hvp.tcur_L, hvp.Tcur_eq]
      exact LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, (by simp [hns]),
        (by run_simp [hns]
            exact ⟨hvp.id_P, rfl, hvp.id_L, rfl, hvp.γ_eq, rfl, rfl, hvp.vR_eq, hvp.root_eq⟩),
        hb, hft, htop, (fun hs => by rw [hns] at hs; cases hs), (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩)

private def VRecvRelBucketTopGen (e : ℕ) (P : Party) (c : Header T × E)
    (vpP : VPP') (vpL : VPL')
    (StateRel : PBSt → PRNGGs → LBSt → Prop)
    (NewHitRel : T → Option Sig → Sig → Prop)
    (rP : (Option (Option (VPP' × ℕ × ℕ × M)) × PBSt) × PRNGGs)
    (rL : Option (Option (VPL' × ℕ × ℕ × M)) × LBSt) : Prop :=
  let t0 := c.1.1
  rP.1.1 = none ∨
  (rP.1.1 = some none ∧ rL.1 = some none ∧ StateRel rP.1.2 rP.2 rL.2) ∨
  ∃ vpP' vpL' i' m',
    rP.1.1 = some (some (vpP', t0, i', m')) ∧ rL.1 = some (some (vpL', t0, i', m')) ∧
    t0 ≤ e + 1 ∧ P.sendsIn t0 = false ∧
    RelVPBucketAuth rP.1.2 (max e t0) P vpP' vpL' ∧ StateRel rP.1.2 rP.2 rL.2 ∧
    (t0 ≤ e → vpP'.root = vpP.root ∧ vpL'.root = vpL.root ∧ vpL'.curCkaMsg = vpL.curCkaMsg) ∧
    (t0 = e + 1 → ∃ tn0, c.1.2 = some tn0 ∧ NewHitRel tn0 vpP'.root vpL'.root)

private theorem leComp_vRecvBucketTopGen (fm : Bool) {e : ℕ} {P : Party}
    {gP : CtxP'} {gL : CtxL'}
    {vpP : VPP'} {vpL : VPL'}
    {c : Header T × E} {rec : Option (Record M (Header T × E))}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    {StateRel : PBSt → PRNGGs → LBSt → Prop}
    {NewHitRel : T → Option Sig → Sig → Prop}
    (hvp : RelVPBucketAuth hP e P vpP vpL) (hStateRefl : StateRel hP sp hL)
    (hstart : ∀ tn0, c.1.1 = e + 1 → c.1.2 = some tn0 →
      LeComp (fun rP rL =>
          rP.1.1 = none ∨ (rP.1.1 = some none ∧ rL.1 = some none ∧ StateRel rP.1.2 rP.2 rL.2) ∨
          ∃ γ' σP' σL' rs0,
            rP.1.1 = some (some (γ', σP', rs0)) ∧ rL.1 = some (some (γ', σL', rs0)) ∧
            StateRel rP.1.2 rP.2 rL.2 ∧
            (∀ s, resolveCorrRoot rP.1.2 (e + 1) σP' = some s → s = σL') ∧ NewHitRel tn0 σP' σL')
        ((simulateQ (pImpl prng) (((hkP fm (qep + 1)).startRecv gP P (e + 1) vpP.γ vpP.root tn0).run hP)).run sp)
        (simulateQ lImpl (((hkL fm).startRecv gL P (e + 1) vpL.γ vpL.root tn0).run hL))) :
    LeComp (VRecvRelBucketTopGen e P c vpP vpL StateRel NewHitRel)
      ((simulateQ (pImpl prng) ((vRecv (hkP fm (qep + 1)) gP P vpP c rec).run hP)).run sp)
      (simulateQ lImpl ((vRecv (hkL fm) gL P vpL c rec).run hL)) := by
  have hfrP : ∀ t0 rs hdr ct rec', (hkP fm (qep + 1)).fsRecv gP P t0 rs hdr ct rec' =
      pure (some (fs.receive rs hdr ct)) := fun _ _ _ _ _ => by cases fm <;> rfl
  have hfrL : ∀ t0 rs hdr ct rec', (hkL fm).fsRecv gL P t0 rs hdr ct rec' =
      pure (some (fs.receive rs hdr ct)) := fun _ _ _ _ _ => by cases fm <;> rfl
  unfold vRecv; dsimp only; rw [hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L]
  by_cases hguard : (P.sendsIn c.1.1 || decide (e + 1 < c.1.1)) = true
  · run_simp [hguard]
    exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, hStateRefl⟩))
  · run_simp [hguard]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
    have hns : P.sendsIn c.1.1 = false := Bool.eq_false_iff.mpr hguard.1
    have htle : c.1.1 ≤ e + 1 := Nat.le_of_not_lt hguard.2
    by_cases hnew : c.1.1 = e + 1
    · simp only [hnew, ↓reduceIte]
      have hmax : max e (e + 1) = e + 1 := Nat.max_eq_right (Nat.le_succ e)
      cases hTn : c.1.2 with
      | none =>
        run_simp
        exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, hStateRefl⟩))
      | some Tn =>
        run_simp
        refine (hstart Tn hnew hTn).bind ?_
        rintro ⟨⟨res_srP, hP1⟩, sp1⟩ ⟨res_srL, hL1⟩
          (hnone | ⟨hP_n, hL_n, hSt1⟩ | ⟨γ', σP', σL', rs0, hP_s, hL_s, hSt1, hσ_rel, hHit⟩)
        · dsimp only at hnone; subst hnone; run_simp
          exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · dsimp only at hP_n hL_n; subst hP_n hL_n; run_simp
          exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, hSt1⟩))
        · dsimp only at hP_s hL_s; subst hP_s hL_s
          simp only [pure_bind, Function.update_self, hfrP, hfrL]
          cases hfs : fs.receive rs0 c.1 c.2 with
          | none =>
            run_simp
            exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, hSt1⟩))
          | some out =>
            rcases out with ⟨rs', i', m'⟩; run_simp
            refine LeComp.pure ?_; dsimp only [VRecvRelBucketTopGen]; rw [hnew, hmax]
            refine Or.inr (Or.inr ⟨_, _, i', m', rfl, rfl, le_rfl, hnew ▸ hns,
              ⟨rfl, rfl, rfl, rfl, rfl, hvp.Tcur_eq, hvp.vS_eq, fun t' => by
                dsimp only; rw [Function.update_idem, Function.update_idem]
                by_cases ht' : t' = e + 1 <;> simp [ht', hvp.vR_eq t'], hσ_rel⟩,
              hSt1, fun _ => by omega, fun _ => ⟨Tn, hTn, hHit⟩⟩)
    · run_simp [hnew]
      have htle_e : c.1.1 ≤ e := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
      rcases hvRL : vpL.vR c.1.1 with _ | rs
      · have hvRP : vpP.vR c.1.1 = none := (hvp.vR_eq c.1.1).trans hvRL
        run_simp [hvRP]
        exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, hStateRefl⟩))
      · have hvRP : vpP.vR c.1.1 = some rs := (hvp.vR_eq c.1.1).trans hvRL
        simp only [hvRP, hfrP, hfrL, pure_bind]
        cases hfs : fs.receive rs c.1 c.2 with
        | none =>
          run_simp
          exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, hStateRefl⟩))
        | some out =>
          rcases out with ⟨rs', i', m'⟩; run_simp
          refine LeComp.pure (Or.inr (Or.inr ⟨_, _, i', m', rfl, rfl, htle, hns, ?_,
            hStateRefl, fun _ => ⟨rfl, rfl, rfl⟩, fun heq => (hnew heq).elim⟩))
          rw [Nat.max_eq_left htle_e]
          exact ⟨hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L, hvp.γ_eq, hvp.Tcur_eq, hvp.vS_eq,
            fun t' => by dsimp only; by_cases ht' : t' = c.1.1 <;> simp [ht', hvp.vR_eq t'], hvp.root_eq⟩

private theorem leComp_deliverETopGen (fm : Bool) (Sync : EsP → PRNGGs → EsL → Prop)
    (arg : Party × (Header T × E)) {esP : EsP} {sp : PRNGGs} {esL : EsL}
    {StateRel : PBSt → PRNGGs → LBSt → Prop}
    {NewHitRel : T → Option Sig → Sig → Prop}
    (hsync : Sync esP sp esL) (habP : esP.abort = false) (habL : esL.abort = false)
    (hg : eraseSt esP.g = eraseSt esL.g)
    (hvRecv : ∀ r, LeComp (VRecvRelBucketTopGen (esL.g.epoch arg.1) arg.1 arg.2
        (esP.g.st arg.1) (esL.g.st arg.1) StateRel NewHitRel)
      ((simulateQ (pImpl prng) ((vRecv (hkP fm (qep + 1)) esP.g arg.1 (esP.g.st arg.1) arg.2 (some r)).run esP.h)).run sp)
      (simulateQ lImpl ((vRecv (hkL fm) esL.g arg.1 (esL.g.st arg.1) arg.2 (some r)).run esL.h)))
    (hh_step : ∀ hP1 sp1 hL1, StateRel hP1 sp1 hL1 → Sync { esP with h := hP1 } sp1 { esL with h := hL1 })
    (hacc : ∀ r, (r ∈ esL.g.trans ∧ r.pos.sender = arg.1.other ∧ r.ct = arg.2) →
      ∀ vpP' vpL' hP1 sp1 hL1,
      arg.2.1.1 ≤ esL.g.epoch arg.1 + 1 → arg.1.sendsIn arg.2.1.1 = false →
      RelVPBucketAuth hP1 (max (esL.g.epoch arg.1) arg.2.1.1) arg.1 vpP' vpL' →
      StateRel hP1 sp1 hL1 →
      (arg.2.1.1 ≤ esL.g.epoch arg.1 →
        vpP'.root = (esP.g.st arg.1).root ∧ vpL'.root = (esL.g.st arg.1).root ∧
        vpL'.curCkaMsg = (esL.g.st arg.1).curCkaMsg) →
      (arg.2.1.1 = esL.g.epoch arg.1 + 1 → ∃ tn0, arg.2.1.2 = some tn0 ∧ NewHitRel tn0 vpP'.root vpL'.root) →
      Sync { esP with g := esP.g.accept arg.1 vpP' r.pos, h := hP1 } sp1
           { esL with g := esL.g.accept arg.1 vpL' r.pos, h := hL1 }) :
    LeComp (fun rP rL => rP.1.2.abort = true ∨ (rP.1.1 = rL.1 ∧ rP.1.2.g.win = esP.g.win ∧ Sync rP.1.2 rP.2 rL.2))
      ((simulateQ (pImpl prng) ((deliverE (hkP fm (qep + 1)) fs.maxSkip (bucketAuthCfg Δcka tL) arg).run esP)).run sp)
      (simulateQ lImpl ((deliverE (hkL fm) fs.maxSkip (bucketAuthCfg Δcka tL) arg).run esL)) := by
  rcases arg with ⟨P, c⟩; unfold deliverE; run_simp
  have hwin_eq : esP.g.win = esL.g.win := eraseSt_win hg
  rw [habP, habL, eraseSt_inTransit hg]
  by_cases habw : (false || esL.g.win) = true
  · run_simp [hwin_eq, habw]
    exact LeComp.pure (Or.inr ⟨rfl, hwin_eq, hsync⟩)
  · run_simp [hwin_eq, habw]
    cases htr : esL.g.inTransit P.other c with
    | none =>
      run_simp; exact LeComp.pure (Or.inr ⟨rfl, hwin_eq, hsync⟩)
    | some r =>
      have hr_mem : r ∈ esL.g.trans ∧ r.pos.sender = P.other ∧ r.ct = c := by
        unfold GameState.inTransit at htr; have hf := List.find?_some htr
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
        exact ⟨List.mem_of_find?_eq_some htr, hf.1, hf.2⟩
      have hcfg_dw : (bucketAuthCfg (M := M) Δcka tL).deliverWin = false := rfl
      run_simp [run_liftH]
      refine (hvRecv r).bind ?_
      rintro ⟨⟨res_vrP, hP1⟩, sp1⟩ ⟨res_vrL, hL1⟩
        (hnone | ⟨hP_n, hL_n, hSt1⟩ | ⟨vpP', vpL', i', m', hP_s, hL_s, htle, hns, hvp', hSt1, hrl, hnh⟩)
      · dsimp only at hnone; subst hnone
        run_simp [abortE]
        exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      · dsimp only at hP_n hL_n; subst hP_n hL_n
        run_simp [hcfg_dw, Bool.false_and]
        exact LeComp.pure (Or.inr ⟨rfl, hwin_eq, hh_step hP1 sp1 hL1 hSt1⟩)
      · dsimp only at hP_s hL_s; subst hP_s hL_s
        run_simp [run_commitE_PRNGBucketChoice, run_commitE_LocalBucketChoice, hcfg_dw, Bool.false_and]
        rw [eraseSt_chall hg]
        exact LeComp.pure (Or.inr ⟨rfl, hwin_eq, hacc r hr_mem vpP' vpL' hP1 sp1 hL1 htle hns hvp' hSt1 hrl hnh⟩)

private theorem leComp_injectETopGen (fm : Bool) (Sync : EsP → PRNGGs → EsL → Prop)
    (arg : Party × (Header T × E)) {esP : EsP} {sp : PRNGGs} {esL : EsL}
    {StateRel : PBSt → PRNGGs → LBSt → Prop}
    {NewHitRel : T → Option Sig → Sig → Prop}
    (hsync : Sync esP sp esL) (habP : esP.abort = false) (habL : esL.abort = false)
    (hg : eraseSt esP.g = eraseSt esL.g)
    (hcomp_inv : ∀ pos ∈ esL.g.comp, healedBy esL.g.tL (2 + Δcka) pos.epoch = false)
    (hvRecv : LeComp (VRecvRelBucketTopGen (esL.g.epoch arg.1) arg.1 arg.2
        (esP.g.st arg.1) (esL.g.st arg.1) StateRel NewHitRel)
      ((simulateQ (pImpl prng) ((vRecv (hkP fm (qep + 1)) esP.g arg.1 (esP.g.st arg.1) arg.2 none).run esP.h)).run sp)
      (simulateQ lImpl ((vRecv (hkL fm) esL.g arg.1 (esL.g.st arg.1) arg.2 none).run esL.h)))
    (hh_step : ∀ hP1 sp1 hL1, StateRel hP1 sp1 hL1 → Sync { esP with h := hP1 } sp1 { esL with h := hL1 })
    (hset_win : ∀ hP1 sp1 hL1, StateRel hP1 sp1 hL1 →
      Sync { esP with g := { esP.g with win := true }, h := hP1 } sp1
           { esL with g := { esL.g with win := true }, h := hL1 })
    (hacc : ∀ i' vpP' vpL' hP1 sp1 hL1,
      arg.2.1.1 ≠ esL.g.epoch arg.1 + 1 → arg.2.1.1 ≤ esL.g.epoch arg.1 + 1 → arg.1.sendsIn arg.2.1.1 = false →
      RelVPBucketAuth hP1 (max (esL.g.epoch arg.1) arg.2.1.1) arg.1 vpP' vpL' → StateRel hP1 sp1 hL1 →
      (arg.2.1.1 ≤ esL.g.epoch arg.1 →
        vpP'.root = (esP.g.st arg.1).root ∧ vpL'.root = (esL.g.st arg.1).root ∧
        vpL'.curCkaMsg = (esL.g.st arg.1).curCkaMsg) →
      (arg.2.1.1 = esL.g.epoch arg.1 + 1 → ∃ tn0, arg.2.1.2 = some tn0 ∧ NewHitRel tn0 vpP'.root vpL'.root) →
      Sync { esP with g := esP.g.accept arg.1 vpP' ⟨arg.1.other, arg.2.1.1, i'⟩, h := hP1 } sp1
           { esL with g := esL.g.accept arg.1 vpL' ⟨arg.1.other, arg.2.1.1, i'⟩, h := hL1 }) :
    LeComp (fun rP rL => rP.1.2.abort = true ∨
        (rP.1.1 = rL.1 ∧ (esP.g.win = true → rP.1.2.g.win = true) ∧ Sync rP.1.2 rP.2 rL.2))
      ((simulateQ (pImpl prng) ((injectE (hkP fm (qep + 1)) (2 + Δcka) qep (bucketAuthCfg Δcka tL) arg).run esP)).run sp)
      (simulateQ lImpl ((injectE (hkL fm) (2 + Δcka) qep (bucketAuthCfg Δcka tL) arg).run esL)) := by
  rcases arg with ⟨P, c⟩; unfold injectE; run_simp
  have hwin_eq : esP.g.win = esL.g.win := eraseSt_win hg
  rw [habP, habL, eraseSt_inTransit hg, eraseSt_safeInj hg]
  by_cases hguard : (false || esL.g.win || (esL.g.inTransit P.other c).isSome || !esL.g.safeInj (2 + Δcka)) = true
  · run_simp [hwin_eq, hguard]
    exact LeComp.pure (Or.inr ⟨rfl, fun h => hwin_eq.trans h, hsync⟩)
  · run_simp [hwin_eq, hguard, run_liftH]
    have hnwinP : esL.g.win = false := by
      simp only [Bool.or_eq_true, not_or] at hguard; exact Bool.eq_false_iff.mpr hguard.1.1.2
    have hsafe : esL.g.safeInj (2 + Δcka) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hguard
      exact Bool.eq_true_of_not_eq_false hguard.2
    refine hvRecv.bind ?_
    rintro ⟨⟨res_vrP, hP1⟩, sp1⟩ ⟨res_vrL, hL1⟩
      (hnone | ⟨hP_n, hL_n, hSt1⟩ | ⟨vpP', vpL', i', m', hP_s, hL_s, htle, hns, hvp', hSt1, hrl, hnh⟩)
    · dsimp only at hnone; subst hnone
      run_simp [abortE]
      exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · dsimp only at hP_n hL_n; subst hP_n hL_n; run_simp
      exact LeComp.pure (Or.inr ⟨rfl, fun h => hwin_eq.trans h, hh_step hP1 sp1 hL1 hSt1⟩)
    · dsimp only at hP_s hL_s; subst hP_s hL_s; run_simp
      by_cases hqep : qep + 1 < c.1.1
      · run_simp [hqep]
        exact LeComp.pure (Or.inr ⟨rfl, fun h => hwin_eq.trans h, hh_step hP1 sp1 hL1 hSt1⟩)
      · simp only [hqep, ↓reduceIte]; rw [eraseSt_trivial hg]
        by_cases htriv : esL.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
        · have hne_e1 : c.1.1 ≠ esL.g.epoch P + 1 := fun heq => by
            rw [heq, trivial_false_of_safeInj esL.g (2 + Δcka) P i' hsafe hcomp_inv] at htriv; cases htriv
          run_simp [htriv, run_commitE_PRNGBucketChoice, run_commitE_LocalBucketChoice]
          exact LeComp.pure (Or.inr ⟨rfl, (fun hw => by rw [hnwinP] at hw; cases hw),
            hacc i' vpP' vpL' hP1 sp1 hL1 hne_e1 htle hns hvp' hSt1 hrl hnh⟩)
        · run_simp [htriv]
          by_cases hfull : (bucketAuthCfg (M := M) Δcka tL).injectFull c.1.1 = true
          · run_simp [hfull]
            exact LeComp.pure (Or.inr ⟨rfl, fun _ => rfl, hset_win hP1 sp1 hL1 hSt1⟩)
          · run_simp [hfull]
            exact LeComp.pure (Or.inr ⟨rfl, fun h => hwin_eq.trans h, hh_step hP1 sp1 hL1 hSt1⟩)

/-! ### 3. Generic Top-to-Local Driver (`runPBucketGen_le_local`, `prng_branch_true_bucketChoice_top_le_local`) -/

private def authOutLocal (st : EsLw) : Bool :=
  match st.2 with
  | none => false
  | some tWin => !st.1.abort && st.1.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin st.1.g

private def stepLBucketChoice (fm : Bool) (q : (SMSpecAuth).Domain) (stL : EsLw) :
    ProbComp ((SMSpecAuth).Range q × EsLw) :=
  simulateQ lImpl ((implLocalBucketAuthGen (hkL fm) Δcka qep fs.maxSkip tL fm q).run stL)

private def runLBucketChoice (fm : Bool) (oa : SMCompAuth Bool) (stL : EsLw) : ProbComp Bool := do
  let r ← simulateQ lImpl ((simulateQ (implLocalBucketAuthGen (hkL fm) Δcka qep fs.maxSkip tL fm) oa).run stL)
  pure (authOutLocal Δcka tL r.2)

private theorem runPBucketGen_le_local (fm : Bool) (Dead : EsPw → Prop) (Rel : EsPw → PRNGGs → EsLw → Prop)
    (hDeadOut : ∀ st, Dead st → authOutBucket Δcka tL st = false)
    (hDeadStep : ∀ q stP sp, Dead stP →
      ∀ r ∈ support (stepPBucketGen prng (hkP fm (qep + 1)) Δcka qep fs.maxSkip tL fm q stP sp), Dead r.1.2)
    (hPureEq : ∀ stP sp stL, Rel stP sp stL →
      stP.2 = stL.2 ∧ stP.1.abort = false ∧ stL.1.abort = false ∧ eraseSt stP.1.g = eraseSt stL.1.g)
    (hStep : ∀ q stP sp stL, Rel stP sp stL →
      LeComp (fun x y => Dead x.1.2 ∨ (x.1.1 = y.1 ∧ Rel x.1.2 x.2 y.2))
        (stepPBucketGen prng (hkP fm (qep + 1)) Δcka qep fs.maxSkip tL fm q stP sp)
        (stepLBucketChoice cka prng fs Δcka qep tL fm q stL))
    (oa : SMCompAuth Bool) {stP : EsPw} {sp : PRNGGs} {stL : EsLw} (hrel : Rel stP sp stL) :
    𝒟[runPBucketGen prng (hkP fm (qep + 1)) Δcka qep fs.maxSkip tL fm oa stP sp] {true} ≤
      𝒟[runLBucketChoice cka prng fs Δcka qep tL fm oa stL] {true} := by
  induction oa using OracleComp.inductionOn generalizing stP sp stL with
  | pure b' =>
    run_simp [runPBucketGen, runLBucketChoice]
    obtain ⟨hwinEp, habP, habL, hg⟩ := hPureEq stP sp stL hrel
    rcases stP with ⟨esP, wP⟩; rcases stL with ⟨esL, wL⟩; dsimp only at hwinEp habP habL hg; subst hwinEp
    cases wP with
    | none => rfl
    | some tWin => simp only [authOutBucket, authOutLocal, habP, habL, eraseSt_win hg, eraseSt_authOK hg (2 + Δcka) tL tWin]; rfl
  | query_bind q k ih =>
    have hP_qb : runPBucketGen prng (hkP fm (qep + 1)) Δcka qep fs.maxSkip tL fm (liftM (OracleSpec.query q) >>= k) stP sp =
        stepPBucketGen prng (hkP fm (qep + 1)) Δcka qep fs.maxSkip tL fm q stP sp >>= fun r =>
          runPBucketGen prng (hkP fm (qep + 1)) Δcka qep fs.maxSkip tL fm (k r.1.1) r.1.2 r.2 := by
      simp [runPBucketGen, stepPBucketGen, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]
    have hL_qb : runLBucketChoice cka prng fs Δcka qep tL fm (liftM (OracleSpec.query q) >>= k) stL =
        stepLBucketChoice cka prng fs Δcka qep tL fm q stL >>= fun r =>
          runLBucketChoice cka prng fs Δcka qep tL fm (k r.1) r.2 := by
      simp [runLBucketChoice, stepLBucketChoice, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]
    rw [hP_qb, hL_qb]
    refine hStep q stP sp stL hrel _ _ ?_
    rintro ⟨⟨uP, stP'⟩, sp'⟩ ⟨uL, stL'⟩ (hd | ⟨hu, hrel'⟩)
    · rw [runPBucketGen_doomed prng _ Δcka qep fs.maxSkip tL fm Dead hDeadOut hDeadStep (k uP) hd]
      exact zero_le
    · dsimp only at hu; subst hu; exact ih uP hrel'

private theorem prng_branch_true_bucketChoice_top_le_local [SampleableType KC]
    (fm : Bool) (lam : I) (A : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (hstep : ∀ (kc : KC) (σP : Option Sig) (σL : Sig) (kL : K)
      (hP0 : PBSt) (sp0 : PRNGGs) (hL0 : LBSt),
      (∀ s, σP = some s → s = σL) → sp0.σ = σL → hP0.corrRoot = none →
      (healEpoch tL ≤ 0 → σP = none) → sp0.b = true →
      hP0.cache = (fun _ => none) → hL0.cache = (fun _ => none) →
      (∀ t', t' < qep + 1 → hP0.fTable t' = hL0.fTable t') → sp0.table = hL0.fTable (qep + 1) →
      let gP0 : CtxP' :=
        { st := fun P => match P with
            | .A => (mkParties (cka.initA kc) (cka.initB kc) σP (fs.initSender kL) (fs.initReceiver kL)).1
            | .B => (mkParties (cka.initA kc) (cka.initB kc) σP (fs.initSender kL) (fs.initReceiver kL)).2, b := false }
      let gL0 : CtxL' :=
        { st := fun P => match P with
            | .A => (mkParties (cka.initA kc) (cka.initB kc) σL (fs.initSender kL) (fs.initReceiver kL)).1
            | .B => (mkParties (cka.initA kc) (cka.initB kc) σL (fs.initSender kL) (fs.initReceiver kL)).2, b := false }
      𝒟[runPBucketGen prng (hkP fm (qep + 1)) Δcka qep fs.maxSkip tL fm A ({ g := gP0, h := hP0 }, none) sp0] {true} ≤
        𝒟[runLBucketChoice cka prng fs Δcka qep tL fm A ({ g := gL0, h := hL0 }, none)] {true}) :
    𝒟[PRFPRNG.branch prng true
        (show PRFPRNG.AdversaryComp Sig I K Bool from do
          match ← runPRNGAuthBucketHybridGen cka prng fs (hkP fm (qep + 1)) lam Δcka qep tL (qep + 1) fm A with
          | none => return false
          | some (_, es, winEp) =>
            match winEp with
            | none => return false
            | some tWin => return (!es.abort && es.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin es.g))] {true} ≤
      𝒟[simulateQ lImpl do
          let (vs, h) ← (initLocalBucketAuth cka prng fs lam qep tL).run {}
          match vs with
          | none => return false
          | some (vA, vB) =>
            let g : CtxL' := { st := fun P => match P with | .A => vA | .B => vB, b := false }
            let (_, es, winEp) ← (simulateQ (implLocalBucketAuthGen (hkL fm) Δcka qep fs.maxSkip tL fm) A).run ({ g, h }, none)
            match winEp with
            | none => return false
            | some tWin => return (!es.abort && es.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin es.g)] {true} := by
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT PRNGGs ProbComp) + prng.oracleImpl = pImpl prng := rfl
  unfold PRFPRNG.branch runPRNGAuthBucketHybridGen initPRNGBucketAuthHybrid initLocalBucketAuth
  run_simp [hpImpl, StateT.run'_eq, map_eq_bind_pure_comp, simulateQ_pImpl_run_lift_sampleT, simulateQ_lImpl_run_lift_sampleT]
  refine evalDist_bind_mono ($ᵗ KR) _ _ fun kr _ => evalDist_bind_mono ($ᵗ KC) _ _ fun kc _ => ?_
  refine (leComp_rootBucketAuthTop (T := T) prng qep tL 0 false lam none (prng.init kr)
    ({} : PBSt) { σ := prng.init kr, b := true }
    ({} : LBSt) (Nat.zero_lt_succ qep) rfl (fun _ _ => rfl) rfl
    (by simp) (by simp [resolveCorrRoot]) (fun _ => rfl) (by simp)) _ _ ?_
  rintro ⟨⟨res0, hP0⟩, sp0⟩ ⟨⟨σL, kL⟩, hL0⟩
    (hnone | ⟨σP, σL', k', hres_eq, hL_eq, hσ_rel, hpl_props, _, hb0, hcP0, hcL0, hft0, htop0⟩)
  · dsimp only at hnone; subst hnone
    run_simp [Function.comp_apply, evalDist_pure]; simp
  · dsimp only at hres_eq hL_eq; injection hL_eq with hσL_eq hk_eq; subst hres_eq hσL_eq hk_eq
    obtain ⟨hsp_σ, hcr0, _, hge0_none⟩ := hpl_props rfl
    run_simp
    have hP_ev : ∀ gP0,
        ((simulateQ (pImpl prng)
          ((simulateQ (implPRNGBucketAuthGen (hkP fm (qep + 1)) Δcka qep fs.maxSkip tL fm) A).run
            ({ g := gP0, h := hP0 }, none))).run sp0 >>= fun x =>
          (simulateQ (pImpl prng) (match x.1.2.2 with
            | none => pure false
            | some tWin => pure (!x.1.2.1.abort && x.1.2.1.g.win &&
                authLosingConditionsAvoided (2 + Δcka) tL tWin x.1.2.1.g))).run x.2 >>= pure ∘ fun x => x.1) =
        runPBucketGen prng (hkP fm (qep + 1)) Δcka qep fs.maxSkip tL fm A ({ g := gP0, h := hP0 }, none) sp0 := by
      intro gP0; unfold runPBucketGen; congr 1; funext ⟨⟨_, _, winEp⟩, _⟩; cases winEp <;> simp [authOutBucket]
    have hL_ev : ∀ gL0,
        (simulateQ lImpl
          ((simulateQ (implLocalBucketAuthGen (hkL fm) Δcka qep fs.maxSkip tL fm) A).run
            ({ g := gL0, h := hL0 }, none)) >>= fun x =>
          simulateQ lImpl (match x.2.2 with
            | none => pure false
            | some tWin => pure (!x.2.1.abort && x.2.1.g.win &&
                authLosingConditionsAvoided (2 + Δcka) tL tWin x.2.1.g))) =
        runLBucketChoice cka prng fs Δcka qep tL fm A ({ g := gL0, h := hL0 }, none) := by
      intro gL0; unfold runLBucketChoice; congr 1; funext ⟨_, _, winEp⟩; cases winEp <;> simp [authOutLocal]
    rw [hP_ev, hL_ev]
    exact hstep kc σP σL kL hP0 sp0 hL0 hσ_rel hsp_σ hcr0 hge0_none hb0 hcP0 hcL0 hft0 htop0

/-! ### 4. Hop 2c (`ForgedHdr`, `t = qep + 1`, `b = true`) -/

private def StartRecvForgedRel (e : ℕ) (tn0 : T)
    (hP : PBSt) (sp : PRNGGs) (hL : LBSt)
    (rP : (Option (Option (Γ × Option Sig × RS)) × PBSt) × PRNGGs)
    (rL : Option (Option (Γ × Sig × RS)) × LBSt) : Prop :=
  rP.1.1 = none ∨ (rP.1.1 = some none ∧ rL.1 = some none ∧ rP.1.2 = hP ∧ rP.2 = sp ∧ rL.2 = hL) ∨
  ∃ γ' σP σL k,
    rP.1.1 = some (some (γ', σP, fs.initReceiver k)) ∧ rL.1 = some (some (γ', σL, fs.initReceiver k)) ∧
    (∀ s, σP = some s → s = σL) ∧ rP.2.σ = sp.σ ∧ rP.2.b = true ∧ rP.1.2.corrRoot = none ∧
    rP.1.2.cache = hP.cache ∧ rL.2.cache = hL.cache ∧
    (∀ t', t' < qep + 1 → rP.1.2.fTable t' = rL.2.fTable t') ∧ rP.2.table = rL.2.fTable (qep + 1) ∧
    (∀ σc kc, hL.cache (e + 1) = some (tn0, σc, kc) → σL = σc)

private theorem leComp_startRecv_cache_miss_forged
    {R : (Option (Option (Γ × Option Sig × RS)) × PBSt) × PRNGGs →
         Option (Option (Γ × Sig × RS)) × LBSt → Prop}
    {e : ℕ} {tn0 : T} {γ' : Γ}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    {missP : HM (PRFPRNG.spec Sig I K) (PBSt) (Option (Option (Γ × Option Sig × RS)))}
    {missL : HM nilSpec (LBSt) (Option (Option (Γ × Sig × RS)))}
    (hcache : RelCacheBucketAuth hP (e + 1) (hP.cache (e + 1)) (hL.cache (e + 1)))
    (hno_cache : ∀ σc kc, hL.cache (e + 1) ≠ some (tn0, σc, kc))
    (hmiss : LeComp R ((simulateQ (pImpl prng) (missP.run hP)).run sp) (simulateQ lImpl (missL.run hL))) :
    LeComp R
      ((simulateQ (pImpl prng) ((match (match hP.cache (e + 1) with
        | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none | none => none) with
        | some (σc, kVal) => pure (some (some (γ', resolveCorrRoot hP (e + 1) σc, fs.initReceiver kVal)))
        | none => missP).run hP)).run sp)
      (simulateQ lImpl ((match (match hL.cache (e + 1) with
        | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none | none => none) with
        | some (σc, kVal) => pure (some (some (γ', σc, fs.initReceiver kVal)))
        | none => missL).run hL)) := by
  rcases hcache with ⟨hcP, hcL⟩ | ⟨Tc, _, σl, k, hcP, hcL, _⟩
  · simpa [hcP, hcL] using hmiss
  · have hne : Tc ≠ tn0 := fun h => hno_cache σl k (h ▸ hcL)
    simpa [hcP, hcL, hne] using hmiss

private theorem leComp_startRecvBucketForgedTop {e : ℕ} {P : Party} {tn0 : T}
    {gP : CtxP'} {gL : CtxL'}
    {vpP : VPP'} {vpL : VPL'}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    (hplP : postLeak tL gP = false) (hplL : postLeak tL gL = false) (hcr : hP.corrRoot = none)
    (hvp : RelVPBucketAuth hP e P vpP vpL)
    (hcache : ∀ t', RelCacheBucketAuth hP t' (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' < qep + 1 → hP.fTable t' = hL.fTable t')
    (htop : sp.table = hL.fTable (qep + 1)) (hb : sp.b = true)
    (he_le : e ≤ qep) (hσ_qep : e = qep → sp.σ = vpL.root) :
    LeComp (StartRecvForgedRel fs qep e tn0 hP sp hL)
      ((simulateQ (pImpl prng) (((hkP true (qep + 1)).startRecv gP P (e + 1) vpP.γ vpP.root tn0).run hP)).run sp)
      (simulateQ lImpl (((hkL true).startRecv gL P (e + 1) vpL.γ vpL.root tn0).run hL)) := by
  unfold hkPRNGBucketChoice hkLocalBucketChoice hooksPRNGBucketAuthForgedHdr hooksPRNGBucketAuthHybrid
    hooksLocalBucketAuthForgedHdr hooksLocalBucketAuth
  simp only [↓reduceIte]; rw [hvp.γ_eq, hplP, hplL]; run_simp
  by_cases hhit : ∃ σc kc, hL.cache (e + 1) = some (tn0, σc, kc)
  · rcases hhit with ⟨σl0, k0, hcL0⟩
    rcases hcache (e + 1) with ⟨_, hcL⟩ | ⟨Tc, σp, σl, k, hcP, hcL, hσ_rel⟩
    · rw [hcL0] at hcL; cases hcL
    · rw [hcL0] at hcL; cases hcL; rw [hcP, hcL0]
      run_simp
      have hres_eq : resolveCorrRoot hP (e + 1) σp = σp := by cases σp <;> simp [resolveCorrRoot, hcr]
      rw [hres_eq]
      exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ tn0).1, σp, σl0, k0, rfl, rfl,
        (fun s hs => hσ_rel s (by rwa [hres_eq])), rfl, hb, hcr, rfl, rfl, hft, htop,
        fun _ _ hc => by rw [hcL0] at hc; cases hc; rfl⟩))
  · have hno_cache : ∀ σc kc, hL.cache (e + 1) ≠ some (tn0, σc, kc) := fun σc kc hc => hhit ⟨σc, kc, hc⟩
    refine leComp_startRecv_cache_miss_forged prng fs (hcache (e + 1)) hno_cache ?_
    have hnot_gt : (!(qep + 1 < e + 1)) = true := by simp; omega
    have hcr_false : hP.corrRoot.isSome = false := by simp [hcr]
    rw [hnot_gt, Bool.true_and]
    by_cases hadm : lastLeakGuessAdmissible (2 + Δcka) tL (e + 1) = true
    · simp only [hadm, ↓reduceIte]
      have hge_prop := admissible_ge_healEpoch Δcka tL (e + 1) hadm
      have hge_tH : (!(e + 1 < healEpoch tL)) = true := by simp; omega
      by_cases his_tH : (tL.isSome && decide (e + 1 = healEpoch tL)) = true
      · run_simp [his_tH]
        exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      · have hnot_gt_b : decide (qep + 1 < e + 1) = false := by simp; omega
        run_simp [his_tH, hcr_false, hnot_gt_b, Bool.or_self, hge_tH]
        by_cases htop_ep : e + 1 = qep + 1
        · have hσ_eq : sp.σ = vpL.root := hσ_qep (by omega)
          run_simp [htop_ep, simulateQ_pImpl_liftPBucketAuth_local, simulateQ_pImpl_challPrfQuery, run_challPrfImpl]
          by_cases hcp : (sp.corr || sp.prng) = true
          · run_simp [hcp]
            exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
          · run_simp [hcp, hb]
            unfold lookupLocalBucketAuthF; run_simp; rw [htop]
            cases hlk : (hL.fTable (qep + 1)).lookup (cka.receive vpL.γ tn0).2 with
            | some R' =>
              run_simp
              exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ tn0).1,
                some (prng.up sp.σ (cka.receive vpL.γ tn0).2).1, (prng.up vpL.root (cka.receive vpL.γ tn0).2).1, R',
                rfl, rfl, (fun _ hs => by cases hs; rw [hσ_eq]), rfl, rfl, hcr, rfl, rfl, hft, rfl,
                fun σc kc hc => (hno_cache σc kc (htop_ep ▸ hc)).elim⟩))
            | none =>
              run_simp [simulateQ_lImpl_run_lift_sampleT]
              exact LeComp.sample_bind ($ᵗ K) fun R' _ =>
                LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ tn0).1,
                  some (prng.up sp.σ (cka.receive vpL.γ tn0).2).1, (prng.up vpL.root (cka.receive vpL.γ tn0).2).1, R',
                  rfl, rfl, (fun _ hs => by cases hs; rw [hσ_eq]), rfl, rfl, hcr, rfl, rfl,
                  fun t' ht' => by simp [show t' ≠ qep + 1 by omega, hft t' ht'], by simp,
                  fun σc kc hc => (hno_cache σc kc (htop_ep ▸ hc)).elim⟩))
        · run_simp [htop_ep]
          refine (leComp_lookupBucketAuthF prng qep (e + 1) (cka.receive vpL.γ tn0).2 hP sp hL hft (by omega)).bind ?_
          rintro ⟨⟨kOut, hP1⟩, sp1⟩ ⟨k', hL1⟩ ⟨rfl, rfl, hcP1, hcr1, hcL1, hft1, htop1⟩
          run_simp
          exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ tn0).1,
            none, (prng.up vpL.root (cka.receive vpL.γ tn0).2).1, kOut, rfl, rfl,
            (fun _ hs => by cases hs), rfl, hb, hcr1.trans hcr, hcP1, hcL1, hft1, by rw [htop1, ← htop],
            fun σc kc hc => (hno_cache σc kc hc).elim⟩))
    · run_simp [hadm]
      exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))

private def ForgedStateRel (hP : PBSt) (sp : PRNGGs)
    (hL : LBSt)
    (hP1 : PBSt) (sp1 : PRNGGs) (hL1 : LBSt) : Prop :=
  hP1.corrRoot = none ∧ hP1.cache = hP.cache ∧ hL1.cache = hL.cache ∧ sp1.b = true ∧ sp1.σ = sp.σ ∧
  (∀ t', t' < qep + 1 → hP1.fTable t' = hL1.fTable t') ∧ sp1.table = hL1.fTable (qep + 1)

private theorem leComp_vRecvBucketForgedTop {e : ℕ} {P : Party}
    {gP : CtxP'} {gL : CtxL'}
    {vpP : VPP'} {vpL : VPL'}
    {c : Header T × E} {rec : Option (Record M (Header T × E))}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    (hplP : postLeak tL gP = false) (hplL : postLeak tL gL = false) (hcr : hP.corrRoot = none)
    (hvp : RelVPBucketAuth hP e P vpP vpL)
    (hcache : ∀ t', RelCacheBucketAuth hP t' (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' < qep + 1 → hP.fTable t' = hL.fTable t')
    (htop : sp.table = hL.fTable (qep + 1)) (hb : sp.b = true) (he_le : e ≤ qep)
    (hσ_qep : e = qep → sp.σ = vpL.root) :
    LeComp (VRecvRelBucketTopGen e P c vpP vpL (ForgedStateRel qep hP sp hL)
        (fun tn0 _ σL' => ∀ σc kc, hL.cache (e + 1) = some (tn0, σc, kc) → σL' = σc))
      ((simulateQ (pImpl prng) ((vRecv (hkP true (qep + 1)) gP P vpP c rec).run hP)).run sp)
      (simulateQ lImpl ((vRecv (hkL true) gL P vpL c rec).run hL)) := by
  refine leComp_vRecvBucketTopGen cka prng fs Δcka qep tL true hvp ⟨hcr, rfl, rfl, hb, rfl, hft, htop⟩ ?_
  intro tn0 _ _ f g hfg
  refine leComp_startRecvBucketForgedTop cka prng fs Δcka qep tL
    hplP hplL hcr hvp hcache hft htop hb he_le hσ_qep f g ?_
  rintro ⟨⟨resP, hP1⟩, sp1⟩ ⟨resL, hL1⟩
    (hnone | ⟨hP_n, hL_n, rfl, rfl, rfl⟩ |
      ⟨γ', σP, σL, k, hP_s, hL_s, hσ_rel, hσ1, hb1, hcr1, hcP1, hcL1, hft1, htop1, hhit⟩)
  · exact hfg _ _ (Or.inl hnone)
  · exact hfg _ _ (Or.inr (Or.inl ⟨hP_n, hL_n, hcr, rfl, rfl, hb, rfl, hft, htop⟩))
  · refine hfg _ _ (Or.inr (Or.inr ⟨γ', σP, σL, fs.initReceiver k, hP_s, hL_s,
      ⟨hcr1, hcP1, hcL1, hb1, hσ1, hft1, htop1⟩, fun s hs => ?_, hhit⟩))
    cases σP with
    | some s' => simp [resolveCorrRoot] at hs; subst hs; exact hσ_rel s' rfl
    | none => dsimp only at hcr1; simp [resolveCorrRoot, hcr1] at hs

private theorem leak_witness_of_postLeak_true {St Msg C : Type} {s : GameState St Msg C}
    (hmem : ∀ cur, s.tL = some cur → cur ∈ s.leaks) (hpl : postLeak tL s = true) :
    ∃ cur ∈ s.leaks, ltOpt tL cur = true ∧ ∃ cur', s.tL = some cur' ∧ cur ≤ cur' := by
  unfold postLeak at hpl
  cases htL : s.tL with
  | none => simp [htL] at hpl
  | some cur => simp [htL] at hpl; exact ⟨cur, hmem cur htL, hpl, cur, rfl, le_rfl⟩

private theorem leak_witness_mono_epMgmt {St Msg C : Type} {s s₁ : GameState St Msg C}
    {Δ q : ℕ} {P : Party} {bad : Bool}
    (hw : ∃ cur ∈ s.leaks, ltOpt tL cur = true ∧ ∃ cur', s.tL = some cur' ∧ cur ≤ cur')
    (hep : s.epMgmt Δ q P bad = some s₁) :
    ∃ cur ∈ s₁.leaks, ltOpt tL cur = true ∧ ∃ cur', s₁.tL = some cur' ∧ cur ≤ cur' := by
  rcases hw with ⟨cur, hcur_mem, hlt, cur', htL_eq, hle⟩
  rcases epMgmt_some_cases hep with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
  · exact ⟨cur, hcur_mem, hlt, cur', htL_eq, hle⟩
  · exact ⟨cur, List.mem_cons_of_mem _ hcur_mem, hlt, max cur' (s.epoch P + 1),
      by simp [GameState.leak, htL_eq, maxOpt], le_trans hle (Nat.le_max_left _ _)⟩
  · exact ⟨cur, hcur_mem, hlt, cur', htL_eq, hle⟩

private structure SyncForgedTop (esP : EsP) (sp : PRNGGs) (esL : EsL) : Prop where
  core : SyncCoreTop Δcka qep esP sp esL
  corrRoot_none : esP.h.corrRoot = none
  pl_false : postLeak tL esL.g = false
  tL_mem_leaks : ∀ cur, esL.g.tL = some cur → cur ∈ esL.g.leaks
  root_max : ∀ P, esL.g.epoch P = max (esL.g.epoch .A) (esL.g.epoch .B) → (esL.g.st P).root = sp.σ
  cache_max : ∀ Tc σc k, esL.h.cache (max (esL.g.epoch .A) (esL.g.epoch .B)) = some (Tc, σc, k) → σc = sp.σ

private def DeadForged (st : EsPw) : Prop :=
  st.1.abort = true ∨
  (st.1.g.win = true ∧ ∀ tWin, st.2 = some tWin → ∃ cur ∈ st.1.g.leaks, ltOpt tL cur = true ∧ cur < tWin) ∨
  (st.1.g.win = false ∧ st.2 = none ∧
    (∀ P, (st.1.g.st P).id = P ∧ (st.1.g.st P).tcur = st.1.g.epoch P) ∧
    (∀ r ∈ st.1.g.trans, r.ct.1.1 = r.pos.epoch) ∧
    ∃ cur ∈ st.1.g.leaks, ltOpt tL cur = true ∧ ∃ cur', st.1.g.tL = some cur' ∧ cur ≤ cur')

private def StepRelForgedTop {α : Type} (x : (α × EsPw) × PRNGGs) (y : α × EsLw) : Prop :=
  DeadForged tL x.1.2 ∨
    (x.1.1 = y.1 ∧ x.1.2.2 = y.2.2 ∧ (x.1.2.1.g.win = false → x.1.2.2 = none) ∧
      SyncForgedTop Δcka qep tL x.1.2.1 x.2 y.2.1)

private theorem syncForgedTop_h_step {esP : EsP} {sp sp1 : PRNGGs} {esL : EsL}
    {hP1 : PBSt} {hL1 : LBSt}
    (hsync : SyncForgedTop Δcka qep tL esP sp esL)
    (hst : ForgedStateRel qep esP.h sp esL.h hP1 sp1 hL1) :
    SyncForgedTop Δcka qep tL { esP with h := hP1 } sp1 { esL with h := hL1 } :=
  let ⟨hcr1, hcP1, hcL1, hb1, hσ1, hft1, htop1⟩ := hst
  ⟨hsync.core.of_h_step (hsync.corrRoot_none.trans hcr1.symm) hcP1 hcL1 hb1 hft1 htop1,
    hcr1, hsync.pl_false, hsync.tL_mem_leaks,
    fun P hmax => (hsync.root_max P hmax).trans hσ1.symm,
    fun Tc σc k hc => (hsync.cache_max Tc σc k (hcL1 ▸ hc)).trans hσ1.symm⟩

private theorem syncForgedTop_of_vRecv_accept {esP : EsP} {sp sp1 : PRNGGs} {esL : EsL}
    {hP1 : PBSt} {hL1 : LBSt}
    {P : Party} {c : Header T × E} {vpP' : VPP'} {vpL' : VPL'} {pos : Pos}
    (hsync : SyncForgedTop Δcka qep tL esP sp esL)
    (hpos_ep : pos.epoch = c.1.1) (htle : c.1.1 ≤ esL.g.epoch P + 1) (hns : P.sendsIn c.1.1 = false)
    (hvp' : RelVPBucketAuth hP1 (max (esL.g.epoch P) c.1.1) P vpP' vpL')
    (hst : ForgedStateRel qep esP.h sp esL.h hP1 sp1 hL1)
    (hroot_le : c.1.1 ≤ esL.g.epoch P → vpL'.root = (esL.g.st P).root ∧ vpL'.curCkaMsg = (esL.g.st P).curCkaMsg)
    (hnew_hit : c.1.1 = esL.g.epoch P + 1 →
      ∃ tn0, c.1.2 = some tn0 ∧ ∀ σc kc, esL.h.cache (esL.g.epoch P + 1) = some (tn0, σc, kc) → vpL'.root = σc)
    (hnew_other : c.1.1 = esL.g.epoch P + 1 →
      c.1.1 ≤ esL.g.epoch P.other ∧
        ∀ tn0, c.1.2 = some tn0 → ∃ σc kc, esL.h.cache (esL.g.epoch P + 1) = some (tn0, σc, kc)) :
    SyncForgedTop Δcka qep tL
      { esP with g := esP.g.accept P vpP' pos, h := hP1 } sp1
      { esL with g := esL.g.accept P vpL' pos, h := hL1 } := by
  obtain ⟨hcr1, hcP1, hcL1, hb1, hσ1, hft1, htop1⟩ := hst
  have hacc_ep : (esL.g.accept P vpL' pos).epoch = Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) := by
    dsimp only [GameState.accept, GameState.delete]; rw [hpos_ep]
  refine ⟨hsync.core.of_accept hpos_ep htle hns hvp' (hsync.corrRoot_none.trans hcr1.symm)
    hcP1 hcL1 hb1 hft1 htop1 (fun h => (hroot_le h).2) (fun h => (hnew_other h).1),
    hcr1, hsync.pl_false, hsync.tL_mem_leaks, ?_, ?_⟩
  · intro Q hQ_max; dsimp only at hQ_max ⊢; rw [hacc_ep] at hQ_max; rw [hσ1]; dsimp only [GameState.accept]
    by_cases hnew : c.1.1 = esL.g.epoch P + 1
    · have hc_le := (hnew_other hnew).1
      have heq_other : esL.g.epoch P.other = esL.g.epoch P + 1 := by
        have := hsync.core.epoch_le P.other; rw [Party.other_other] at this; omega
      have hmax_old : max (esL.g.epoch .A) (esL.g.epoch .B) = esL.g.epoch P + 1 := by
        cases P <;> simp [Party.other] at heq_other ⊢ <;> omega
      have hmax_new : max (Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) .A)
          (Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) .B) = esL.g.epoch P + 1 := by
        rw [hnew]; exact max_epoch_accept_succ (by omega) (by omega)
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self]
        obtain ⟨tn0, htn0, hhit⟩ := hnew_hit hnew
        obtain ⟨σc, kc, hc_eq⟩ := (hnew_other hnew).2 tn0 htn0
        rw [hhit σc kc hc_eq]; rw [← hmax_old] at hc_eq; exact hsync.cache_max tn0 σc kc hc_eq
      · simp only [Function.update_of_ne hQ] at hQ_max ⊢
        exact hsync.root_max Q (by rw [hmax_old, ← hmax_new, hQ_max])
    · have htle_e : c.1.1 ≤ esL.g.epoch P := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
      rw [Nat.max_eq_left htle_e, Function.update_eq_self] at hQ_max
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, (hroot_le htle_e).1]; exact hsync.root_max P hQ_max
      · simp only [Function.update_of_ne hQ]; exact hsync.root_max Q hQ_max
  · intro Tc σc k hc_max; dsimp only at hc_max ⊢; rw [hacc_ep, hcL1] at hc_max; rw [hσ1]
    have hmax_eq : max (Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) .A)
        (Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) .B) = max (esL.g.epoch .A) (esL.g.epoch .B) := by
      by_cases hnew : c.1.1 = esL.g.epoch P + 1
      · have hc_le := (hnew_other hnew).1; cases P <;> simp [Party.other] at hc_le ⊢ <;> omega
      · rw [Nat.max_eq_left (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)), Function.update_eq_self]
    rw [hmax_eq] at hc_max; exact hsync.cache_max Tc σc k hc_max

private theorem authOutBucket_eq_false_of_deadForged (st : EsPw) (hd : DeadForged tL st) :
    authOutBucket Δcka tL st = false := by
  rcases st with ⟨es, winEp⟩
  rcases hd with hab | ⟨_, hbad⟩ | ⟨_, hnone, _, _, _⟩
  · dsimp only at hab; cases winEp <;> simp [authOutBucket, hab]
  · cases winEp with
    | none => rfl
    | some tWin =>
      obtain ⟨cur, hcur_mem, hlt_tL, hlt_win⟩ := hbad tWin rfl
      have hall_f : es.g.leaks.all (fun l => !(ltOpt tL l && decide (l < tWin))) = false :=
        List.all_eq_false.mpr ⟨cur, hcur_mem, by simp [hlt_tL, hlt_win]⟩
      simp only [authOutBucket, authLosingConditionsAvoided, hall_f, Bool.and_false, Bool.false_and]
  · dsimp only at hnone; subst hnone; rfl

private theorem deadForged_accept_invs {g : CtxP'}
    {P : Party} {vp' : VPP'} {pos : Pos}
    (hvp_id : ∀ Q, (g.st Q).id = Q ∧ (g.st Q).tcur = g.epoch Q)
    (htrans_ep : ∀ r ∈ g.trans, r.ct.1.1 = r.pos.epoch)
    (hvp' : vp'.id = P ∧ vp'.tcur = max (g.epoch P) pos.epoch) :
    (∀ Q, ((g.accept P vp' pos).st Q).id = Q ∧ ((g.accept P vp' pos).st Q).tcur = (g.accept P vp' pos).epoch Q) ∧
    (∀ r ∈ (g.accept P vp' pos).trans, r.ct.1.1 = r.pos.epoch) := by
  refine ⟨fun Q => ?_, fun rec' hrec' => htrans_ep rec' (List.mem_filter.mp hrec').1⟩
  dsimp only [GameState.accept, GameState.delete]
  by_cases hQ : Q = P
  · subst Q; simpa only [Function.update_self] using hvp'
  · simpa only [Function.update_of_ne hQ] using hvp_id Q

private theorem stepPForgedTop_dead (q : (SMSpecAuth).Domain) (stP : EsPw) (sp : PRNGGs)
    (hd : DeadForged tL stP) :
    ∀ r ∈ support (stepPBucketGen prng (hkP true (qep + 1)) Δcka qep fs.maxSkip tL true q stP sp),
      DeadForged tL r.1.2 := by
  intro r hr
  rcases stP with ⟨es0, winEp0⟩
  rcases hd with hab | ⟨hwin, hbad⟩ | ⟨hnwin, hwnone, hvp_id, htrans_ep, hwit⟩
  · rw [stepPBucketGen_state_eq_of_abort_or_win prng _ Δcka qep fs.maxSkip tL true q es0 winEp0 sp (Or.inl hab) r hr]
    exact Or.inl hab
  · rw [stepPBucketGen_state_eq_of_abort_or_win prng _ Δcka qep fs.maxSkip tL true q es0 winEp0 sp (Or.inr hwin) r hr]
    exact Or.inr (Or.inl ⟨hwin, hbad⟩)
  · dsimp only at hnwin hwnone hvp_id htrans_ep hwit; subst hwnone
    by_cases hab0 : es0.abort = true
    · rw [stepPBucketGen_state_eq_of_abort_or_win prng _ Δcka qep fs.maxSkip tL true q es0 none sp (Or.inl hab0) r hr]
      exact Or.inl hab0
    · have hsame : DeadForged tL (es0, none) := Or.inr (Or.inr ⟨hnwin, rfl, hvp_id, htrans_ep, hwit⟩)
      rcases q with n | ((((⟨P, m, r_coins⟩ | arg) | ⟨P, c⟩) | ⟨P, c⟩) | P)
      · simp [stepPBucketGen, implPRNGBucketAuthGen, pImpl, StateT.run_lift,
          simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp, bind_assoc] at hr
        rcases hr with ⟨_, _, rfl⟩; exact hsame
      · unfold stepPBucketGen implPRNGBucketAuthGen at hr
        run_simp [QueryImpl.add_apply, hab0, hnwin, Bool.or_self] at hr
        cases hep : es0.g.epMgmt (2 + Δcka) qep P r_coins.isSome with
        | none => simp [hep] at hr; rcases hr with rfl; exact hsame
        | some s₁ =>
          obtain ⟨hs₁_win, hs₁_st, hs₁_tr, hs₁_ep⟩ := epMgmt_win_st_trans_epoch hep
          supp_simp [hep, StateT.run_lift] at hr
          rcases hr with ⟨⟨⟨res_vs, h1⟩, sp1⟩, hvs_mem, hr2⟩
          rcases res_vs with _ | ⟨st', ct⟩
          · simp [StateT.run_set] at hr2; rcases hr2 with rfl; exact Or.inl rfl
          · simp [StateT.run_set] at hr2; rcases hr2 with rfl
            obtain ⟨hst'_id, hst'_tc, hct_ep⟩ := support_vSend_props prng (hkP true (qep + 1)) s₁ P (s₁.st P)
              (es0.g.epoch P) m r_coins es0.h sp (hs₁_st ▸ (hvp_id P).1) (hs₁_st ▸ (hvp_id P).2) hvs_mem rfl
            refine Or.inr (Or.inr ⟨hs₁_win.trans hnwin, rfl, fun Q => ?_, fun rec' hrec' => ?_,
              by dsimp only [GameState.record]; exact leak_witness_mono_epMgmt tL hwit hep⟩)
            · dsimp only [GameState.record]; rw [hs₁_ep]
              by_cases hQ : Q = P
              · subst Q; simp only [Function.update_self]; exact ⟨hst'_id, hst'_tc⟩
              · simp only [Function.update_of_ne hQ, hs₁_st]; exact hvp_id Q
            · rcases List.mem_cons.mp hrec' with rfl | hmem'
              · dsimp only; rw [hct_ep, hs₁_ep, Function.update_self]; exact hst'_tc
              · exact htrans_ep rec' (hs₁_tr ▸ hmem')
      · simp [stepPBucketGen, implPRNGBucketAuthGen] at hr; rcases hr with rfl; exact hsame
      · unfold stepPBucketGen implPRNGBucketAuthGen deliverE at hr
        run_simp [QueryImpl.add_apply, StateT.run_lift, hab0, hnwin, Bool.or_self] at hr
        cases htr : es0.g.inTransit P.other c with
        | none => simp [htr] at hr; rcases hr with rfl; exact hsame
        | some rec0 =>
          have hrec0 : rec0 ∈ es0.g.trans ∧ rec0.ct = c := by
            have hf := List.find?_some htr; simp at hf; exact ⟨List.mem_of_find?_eq_some htr, hf.2⟩
          supp_simp [htr, run_liftH] at hr
          rcases hr with ⟨⟨⟨res_vr, h1⟩, sp1⟩, hvr_mem, hr2⟩
          have hcfg_dw : (bucketAuthCfg (M := M) Δcka tL).deliverWin = false := rfl
          rcases res_vr with _ | (_ | ⟨vp', t0, i', m'⟩)
          · simp [abortE] at hr2; rcases hr2 with rfl; exact Or.inl rfl
          · simp [hcfg_dw] at hr2; rcases hr2 with rfl; exact hsame
          · obtain ⟨_, _, hvp'_id, hvp'_tc⟩ := support_vRecv_props prng (hkP true (qep + 1)) es0.g P
              (es0.g.st P) (es0.g.epoch P) c (some rec0) es0.h sp (hvp_id P).1 (hvp_id P).2 hvr_mem rfl
            simp [run_commitE_PRNGBucketChoice, hcfg_dw] at hr2; rcases hr2 with rfl
            have hpos_ep : rec0.pos.epoch = c.1.1 := by rw [← htrans_ep rec0 hrec0.1, hrec0.2]
            obtain ⟨h1, h2⟩ := deadForged_accept_invs hvp_id htrans_ep (pos := rec0.pos) ⟨hvp'_id, hpos_ep ▸ hvp'_tc⟩
            exact Or.inr (Or.inr ⟨hnwin, rfl, h1, h2, hwit⟩)
      · unfold stepPBucketGen implPRNGBucketAuthGen injectE at hr
        run_simp [QueryImpl.add_apply, StateT.run_lift, hab0, hnwin, Bool.false_or] at hr
        by_cases hguard : ((es0.g.inTransit P.other c).isSome || !es0.g.safeInj (2 + Δcka)) = true
        · simp [hguard, hnwin] at hr; rcases hr with rfl; exact hsame
        · have hsafe : es0.g.safeInj (2 + Δcka) = true := by simp at hguard; exact hguard.2
          supp_simp [hguard, run_liftH] at hr
          rcases hr with ⟨⟨⟨res_vr, h1⟩, sp1⟩, hvr_mem, hr2⟩
          rcases res_vr with _ | (_ | ⟨vp', t0, i', m'⟩)
          · simp [abortE, hnwin] at hr2; rcases hr2 with rfl; exact Or.inl rfl
          · simp [hnwin] at hr2; rcases hr2 with rfl; exact hsame
          · obtain ⟨rfl, _, hvp'_id, hvp'_tc⟩ := support_vRecv_props prng (hkP true (qep + 1)) es0.g P
              (es0.g.st P) (es0.g.epoch P) c none es0.h sp (hvp_id P).1 (hvp_id P).2 hvr_mem rfl
            supp_simp [exists_eq_left] at hr2
            rcases hr2 with ⟨⟨⟨res2, es2⟩, sp2⟩, hmem2, rfl⟩
            by_cases hqep : qep + 1 < c.1.1
            · rw [ite_eq_left hqep] at hmem2; simp at hmem2; rcases hmem2 with ⟨⟨rfl, rfl⟩, rfl⟩
              exact Or.inr (Or.inr ⟨hnwin, by simp [hnwin], hvp_id, htrans_ep, hwit⟩)
            · rw [ite_eq_right hqep] at hmem2
              by_cases htriv : es0.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
              · rw [ite_eq_left htriv] at hmem2; simp [run_commitE_PRNGBucketChoice] at hmem2
                rcases hmem2 with ⟨⟨rfl, rfl⟩, rfl⟩
                obtain ⟨h1, h2⟩ := deadForged_accept_invs hvp_id htrans_ep (pos := ⟨P.other, c.1.1, i'⟩) ⟨hvp'_id, hvp'_tc⟩
                exact Or.inr (Or.inr ⟨hnwin, by simp [GameState.accept, GameState.delete, hnwin], h1, h2, hwit⟩)
              · rw [ite_eq_right htriv] at hmem2
                by_cases hfull : (bucketAuthCfg (M := M) Δcka tL).injectFull c.1.1 = true
                · rw [ite_eq_left hfull] at hmem2; simp at hmem2; rcases hmem2 with ⟨⟨rfl, rfl⟩, rfl⟩
                  refine Or.inr (Or.inl ⟨rfl, fun tWin htWin => ?_⟩)
                  dsimp only at htWin; simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_or] at htWin
                  by_cases hnf : (decide (c.1.1 = (es0.g.st P).tcur + 1) && !isHonestHdrPRNGBucket es0.h c.1) = true
                  · simp only [hnf, ↓reduceIte, Option.some.injEq] at htWin; subst htWin
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnf
                    have hc_ep : c.1.1 = es0.g.epoch P + 1 := by rw [hnf.1, (hvp_id P).2]
                    rcases hwit with ⟨cur, hcur_mem, hlt_tL, cur', htL_eq, hcur_le⟩
                    simp only [GameState.safeInj, healedBy, htL_eq, decide_eq_true_eq] at hsafe
                    have hmin_le : min (es0.g.epoch .A) (es0.g.epoch .B) ≤ es0.g.epoch P := by cases P <;> simp
                    exact ⟨cur, hcur_mem, hlt_tL, by omega⟩
                  · simp [hnf] at htWin
                · rw [ite_eq_right hfull] at hmem2; simp at hmem2; rcases hmem2 with ⟨⟨rfl, rfl⟩, rfl⟩
                  exact Or.inr (Or.inr ⟨hnwin, by simp [hnwin], hvp_id, htrans_ep, hwit⟩)
      · unfold stepPBucketGen implPRNGBucketAuthGen at hr
        run_simp [QueryImpl.add_apply, hab0, hnwin, Bool.false_or] at hr
        by_cases hca : es0.g.corrAllowed P = true
        · supp_simp [hca, Bool.not_true, StateT.run_lift] at hr
          rcases hr with ⟨⟨⟨res_rv, _⟩, _⟩, _, hr2⟩
          rcases res_rv with _ | _
          · simp [StateT.run_set] at hr2; rcases hr2 with rfl; exact Or.inl rfl
          · simp [StateT.run_set] at hr2; rcases hr2 with rfl
            rcases hwit with ⟨cur, hcm, hlt, cur', htL_eq, hle⟩
            exact Or.inr (Or.inr ⟨hnwin, rfl, hvp_id, htrans_ep,
              cur, List.mem_cons_of_mem _ hcm, hlt, max cur' (max (es0.g.epoch .A) (es0.g.epoch .B)),
              by simp [GameState.afterCorr, GameState.leak, htL_eq, maxOpt], le_trans hle (Nat.le_max_left _ _)⟩)
        · simp [hca] at hr; rcases hr with rfl; exact hsame

private theorem leComp_stepPForgedTop (q : (SMSpecAuth).Domain)
    {stP : EsPw} {sp : PRNGGs} {stL : EsLw}
    (hwinEp : stP.2 = stL.2) (hwin_none : stP.1.g.win = false → stP.2 = none)
    (hsync : SyncForgedTop Δcka qep tL stP.1 sp stL.1) :
    LeComp (StepRelForgedTop Δcka qep tL)
      (stepPBucketGen prng (hkP true (qep + 1)) Δcka qep fs.maxSkip tL true q stP sp)
      (stepLBucketChoice cka prng fs Δcka qep tL true q stL) := by
  rcases stP with ⟨esP, winEpP⟩; rcases stL with ⟨esL, winEpL⟩
  dsimp only at hwinEp hwin_none hsync; subst hwinEp
  have hσ_qep : ∀ P, esL.g.epoch P = qep → sp.σ = (esL.g.st P).root := fun P heq =>
    (hsync.root_max P (by
      have := hsync.core.epoch_le_qep .A; have := hsync.core.epoch_le_qep .B
      cases P <;> omega)).symm
  rcases q with n | ((((⟨P, m, r_coins⟩ | arg) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp [stepPBucketGen, stepLBucketChoice, implPRNGBucketAuthGen, implLocalBucketAuthGen,
      QueryImpl.add_apply, pImpl, lImpl, StateT.run_lift, map_eq_bind_pure_comp]
    exact LeComp.sample_bind _ fun _ _ => LeComp.pure (Or.inr ⟨rfl, rfl, hwin_none, hsync⟩)
  · unfold stepPBucketGen stepLBucketChoice implPRNGBucketAuthGen implLocalBucketAuthGen
    run_simp [QueryImpl.add_apply]
    rw [hsync.core.abortP, hsync.core.abortL, eraseSt_win hsync.core.g_eq]
    by_cases habw : (false || esL.g.win) = true
    · run_simp [habw]
      exact LeComp.pure (Or.inr ⟨rfl, rfl, hwin_none, hsync⟩)
    · run_simp [habw]
      have hnwinL : esL.g.win = false := by simpa using habw
      have hnwinP : esP.g.win = false := (eraseSt_win hsync.core.g_eq).trans hnwinL
      have hwnone : winEpP = none := hwin_none hnwinP; subst hwnone
      rcases epMgmt_sync hsync.core.g_eq (2 + Δcka) qep P r_coins.isSome with ⟨h1, h2⟩ |
        ⟨s₁P, s₁L, h1, h2, hs₁_er, hs₁P_st, hs₁L_st, hs₁_trans, hs₁_ep_fn, hs₁_comp_imp⟩
      · run_simp [h1, h2]
        exact LeComp.pure (Or.inr ⟨rfl, rfl, fun _ => rfl, hsync⟩)
      · obtain ⟨hs₁_qep, he1_qep⟩ := epMgmt_le_qep hsync.core.epoch_le_qep h2
        have hmem1L := tL_mem_epMgmt hsync.tL_mem_leaks h2
        have hs₁L_win : s₁L.win = false := (epMgmt_win_st_trans_epoch h2).1.trans hnwinL
        have hs₁P_win : s₁P.win = false := (eraseSt_win hs₁_er).trans hs₁L_win
        run_simp [h1, h2, hs₁P_st, hs₁L_st, StateT.run_lift]
        by_cases hpl1 : postLeak tL s₁L = true
        · refine leComp_of_support_left _ _ fun r hr _ _ => Or.inl ?_
          simp only [MonadAttach.mem_support_bind] at hr
          rcases hr with ⟨⟨⟨res_vs, h1'⟩, sp1⟩, hvs_mem, hr2⟩
          rcases res_vs with _ | ⟨st', ct⟩
          · simp [StateT.run_set] at hr2; rcases hr2 with rfl; exact Or.inl rfl
          · simp [StateT.run_set] at hr2; rcases hr2 with rfl
            obtain ⟨hst'_id, hst'_tc, hct_ep⟩ := support_vSend_props prng (hkP true (qep + 1)) s₁P P
              (esP.g.st P) (esL.g.epoch P) m r_coins esP.h sp (hsync.core.vp_rel P).id_P
              (hsync.core.vp_rel P).tcur_P hvs_mem rfl
            have hs₁P_ep : ∀ Q, s₁P.epoch Q = s₁L.epoch Q := congrFun (eraseSt_epoch hs₁_er)
            have hmem1P : ∀ cur, s₁P.tL = some cur → cur ∈ s₁P.leaks := fun cur hcur => by
              rw [eraseSt_leaks hs₁_er]; exact hmem1L cur (by rwa [← eraseSt_tL hs₁_er])
            refine Or.inr (Or.inr ⟨hs₁P_win, rfl, fun Q => ?_, fun rec' hrec' => ?_,
              leak_witness_of_postLeak_true tL hmem1P ((postLeak_eraseSt hs₁_er tL).trans hpl1)⟩)
            · dsimp only [GameState.record]; rw [hs₁P_ep, hs₁_ep_fn]
              by_cases hQ : Q = P
              · subst Q; simp only [Function.update_self]
                by_cases hs : P.sendsIn (esL.g.epoch P + 1) = true <;>
                  simp only [hs, Bool.false_eq_true, ↓reduceIte, Function.update_self] at hst'_tc ⊢ <;>
                  exact ⟨hst'_id, hst'_tc⟩
              · simp only [Function.update_of_ne hQ, hs₁P_st]
                by_cases hs : P.sendsIn (esL.g.epoch P + 1) = true <;>
                  run_simp [hs, Function.update_of_ne hQ] <;>
                  exact ⟨(hsync.core.vp_rel Q).id_P, (hsync.core.vp_rel Q).tcur_P⟩
            · dsimp only [GameState.record] at hrec'
              rcases List.mem_cons.mp hrec' with rfl | hmem'
              · dsimp only; rw [hct_ep, hs₁P_ep, hs₁_ep_fn]
                by_cases hs : P.sendsIn (esL.g.epoch P + 1) = true <;> simp [hs, hst'_tc]
              · exact (hsync.core.trans_epoch rec' (hs₁_trans ▸ (eraseSt_trans hs₁_er) ▸ hmem')).2
        · have hpl1_f : postLeak tL s₁L = false := Bool.eq_false_iff.mpr hpl1
          have hheq : P.sendsIn (esL.g.epoch P + 1) = true → esL.g.epoch P = esL.g.epoch P.other :=
            epoch_eq_other_of_sendsIn_succ hsync.core.epoch_le hsync.core.epoch_sends
          refine (leComp_vSendBucketAuthTop cka prng fs Δcka qep tL true
            (postLeak_eraseSt hs₁_er tL) (hsync.core.vp_rel P) hsync.core.fTable_lt hsync.core.table_top
            hsync.core.sp_b (fun hs => by have := he1_qep hs; omega)
            (by rw [hsync.corrRoot_none]; simp)
            (fun hs _ => (hsync.root_max P (max_epoch_eq_of_eq (hheq hs)).symm).symm)
            (by rw [hpl1_f]; simp)).bind ?_
          rintro ⟨⟨res_vsP, hP1⟩, sp1⟩ ⟨res_vsL, hL1⟩
            (hnone | ⟨vpP', vpL', c, hP_eq, hL_eq, hc_hdr, hvp', hb1, hft1, htop1, hsends_p, hns_p⟩)
          · dsimp only at hnone; subst hnone; run_simp
            exact LeComp.pure_left _ _ fun _ _ => Or.inl (Or.inl rfl)
          · dsimp only at hP_eq hL_eq hsends_p hns_p; subst hP_eq hL_eq
            run_simp
            rw [eraseSt_epoch hs₁_er, eraseSt_idx hs₁_er]
            have hcore := fun hvp hcache => hsync.core.of_record (vpP' := vpP') (m := m) hs₁_er hs₁_trans hs₁L_st
              hs₁_ep_fn hs₁_comp_imp hs₁_qep hc_hdr
              (fun hs => let ⟨_, _, _, ⟨T', k, hT', _, hcL⟩, hco⟩ := hsends_p hs
                ⟨⟨T', k, hT', hcL⟩, fun t' ht' => (hco t' ht').2⟩)
              (fun hns => let ⟨_, _, hhL1, _, _, hcur_eq⟩ := hns_p hns
                ⟨congrArg LocalBucketAuthState.cache hhL1, hcur_eq⟩) hvp hcache hft1 htop1 hb1
            by_cases hs : P.sendsIn (esL.g.epoch P + 1) = true
            · obtain ⟨hroot_s, hpl_p, _, ⟨T', k, _, hcP_s, hcL_s⟩, hco⟩ := hsends_p hs
              have hcr1 := (hpl_p hpl1_f).2.1; have heq_o := hheq hs
              have hs₁_ep : s₁L.epoch = Function.update esL.g.epoch P (esL.g.epoch P + 1) := by rw [hs₁_ep_fn]; simp [hs]
              have hmax_new : max (s₁L.epoch .A) (s₁L.epoch .B) = esL.g.epoch P + 1 := by
                rw [hs₁_ep, max_epoch_update_succ heq_o]
              refine LeComp.pure (Or.inr ⟨rfl, rfl, fun _ => rfl, ⟨hcore ?_ ?_, hcr1, hpl1_f, hmem1L, ?_, ?_⟩⟩)
              · intro Q; dsimp only [GameState.record]; rw [hs₁_ep]
                by_cases hQ : Q = P
                · subst Q; simpa [hs] using hvp'
                · simp only [Function.update_of_ne hQ, hs₁P_st, hs₁L_st]
                  exact relVPBucketAuth_of_corrRoot_eq (hsync.corrRoot_none.trans hcr1.symm) (hsync.core.vp_rel Q)
              · intro t'
                by_cases ht' : t' = esL.g.epoch P + 1
                · subst ht'
                  refine Or.inr ⟨T', vpP'.root, vpL'.root, k, hcP_s, hcL_s, fun s hs_res => ?_⟩
                  cases hr_vp : vpP'.root with
                  | none => simp [resolveCorrRoot, hcr1, hr_vp] at hs_res
                  | some r => simp only [resolveCorrRoot, hr_vp, Option.some.injEq] at hs_res; subst hs_res; exact hroot_s r hr_vp
                · rw [(hco t' ht').1, (hco t' ht').2]
                  exact relCacheBucketAuth_of_corrRoot_eq (hsync.corrRoot_none.trans hcr1.symm) (hsync.core.cache_rel t')
              · intro Q hQ_max; dsimp only [GameState.record] at hQ_max ⊢; rw [hmax_new, hs₁_ep] at hQ_max
                by_cases hQ : Q = P
                · subst Q; simp only [Function.update_self]; exact (hpl_p hpl1_f).1.symm
                · rw [Function.update_of_ne hQ] at hQ_max; cases Q <;> cases P <;> simp [Party.other] at hQ heq_o hQ_max <;> omega
              · intro Tc σc k0 hc_max; dsimp only [GameState.record] at hc_max ⊢; rw [hmax_new, hcL_s] at hc_max
                cases hc_max; exact (hpl_p hpl1_f).1.symm
            · have hns := Bool.eq_false_iff.mpr hs
              obtain ⟨hhP1, hsp1, hhL1, _, hroot_eq, _⟩ := hns_p hns; subst hhP1 hsp1 hhL1
              have hs₁_ep : s₁L.epoch = esL.g.epoch := by rw [hs₁_ep_fn]; simp [hns]
              refine LeComp.pure (Or.inr ⟨rfl, rfl, fun _ => rfl,
                ⟨hcore (fun Q => by dsimp only [GameState.record]; rw [hs₁_ep]; by_cases hQ : Q = P; · subst Q; simpa [hns] using hvp'
                                    · simp only [Function.update_of_ne hQ, hs₁P_st, hs₁L_st]; exact hsync.core.vp_rel Q)
                  hsync.core.cache_rel, hsync.corrRoot_none, hpl1_f, hmem1L,
                  fun Q hQ_max => by dsimp only [GameState.record] at hQ_max ⊢; rw [hs₁_ep] at hQ_max
                                     by_cases hQ : Q = P; · subst Q; simp only [Function.update_self, hroot_eq]; exact hsync.root_max P hQ_max
                                     · simp only [Function.update_of_ne hQ, hs₁L_st]; exact hsync.root_max Q hQ_max,
                  fun Tc σc k0 hc_max => by dsimp only [GameState.record] at hc_max ⊢; rw [hs₁_ep] at hc_max; exact hsync.cache_max Tc σc k0 hc_max⟩⟩)
  · run_simp [stepPBucketGen, stepLBucketChoice, implPRNGBucketAuthGen, implLocalBucketAuthGen, QueryImpl.add_apply]
    exact LeComp.pure (Or.inr ⟨rfl, rfl, hwin_none, hsync⟩)
  · unfold stepPBucketGen stepLBucketChoice implPRNGBucketAuthGen implLocalBucketAuthGen
    run_simp [QueryImpl.add_apply, StateT.run_lift]
    refine (leComp_deliverETopGen cka prng fs Δcka qep tL true (SyncForgedTop Δcka qep tL) (P, c) hsync
      hsync.core.abortP hsync.core.abortL hsync.core.g_eq
      (fun _ => leComp_vRecvBucketForgedTop cka prng fs Δcka qep tL
        ((postLeak_eraseSt hsync.core.g_eq tL).trans hsync.pl_false) hsync.pl_false hsync.corrRoot_none
        (hsync.core.vp_rel P) hsync.core.cache_rel hsync.core.fTable_lt hsync.core.table_top hsync.core.sp_b
        (hsync.core.epoch_le_qep P) (hσ_qep P))
      (fun _ _ _ hst => syncForgedTop_h_step Δcka qep tL hsync hst)
      (fun r hr_mem vpP' vpL' _ _ _ htle hns hvp' hst hrl hnh =>
        have hr_ep := hsync.core.trans_epoch r hr_mem.1
        have hr_pos_ep : r.pos.epoch = c.1.1 := by rw [← hr_ep.2, hr_mem.2.2]
        syncForgedTop_of_vRecv_accept Δcka qep tL hsync hr_pos_ep htle hns hvp' hst
          (fun h => ⟨(hrl h).2.1, (hrl h).2.2⟩) hnh (fun hnew =>
            ⟨by rw [← hr_pos_ep, ← hr_mem.2.1]; exact hr_ep.1, fun tn0 htn0 => by
              rw [← hnew, ← hr_pos_ep]; exact hsync.core.trans_cache r hr_mem.1 (by omega) tn0 (hr_mem.2.2 ▸ htn0)⟩))).bind ?_
    rintro ⟨⟨outP, esP'⟩, sp'⟩ ⟨outL, esL'⟩ (hab | ⟨hout, hwin_eq, hsync'⟩)
    · run_simp
      exact LeComp.pure (Or.inl (Or.inl hab))
    · dsimp only at hout; subst hout; run_simp
      exact LeComp.pure (Or.inr ⟨rfl, rfl, fun hw => hwin_none (hwin_eq ▸ hw), hsync'⟩)
  · unfold stepPBucketGen stepLBucketChoice implPRNGBucketAuthGen implLocalBucketAuthGen
    run_simp [QueryImpl.add_apply, StateT.run_lift]
    refine (leComp_injectETopGen cka prng fs Δcka qep tL true (SyncForgedTop Δcka qep tL) (P, c) hsync
      hsync.core.abortP hsync.core.abortL hsync.core.g_eq hsync.core.comp_inv
      (leComp_vRecvBucketForgedTop cka prng fs Δcka qep tL
        ((postLeak_eraseSt hsync.core.g_eq tL).trans hsync.pl_false) hsync.pl_false hsync.corrRoot_none
        (hsync.core.vp_rel P) hsync.core.cache_rel hsync.core.fTable_lt hsync.core.table_top hsync.core.sp_b
        (hsync.core.epoch_le_qep P) (hσ_qep P))
      (fun _ _ _ hst => syncForgedTop_h_step Δcka qep tL hsync hst)
      (fun _ _ _ hst => let s1 := syncForgedTop_h_step Δcka qep tL hsync hst
        ⟨s1.core.set_win, s1.corrRoot_none, s1.pl_false, s1.tL_mem_leaks, s1.root_max, s1.cache_max⟩)
      (fun _ vpP' vpL' _ _ _ hne_e1 htle hns hvp' hst hrl hnh =>
        syncForgedTop_of_vRecv_accept Δcka qep tL hsync rfl htle hns hvp' hst
          (fun h => ⟨(hrl h).2.1, (hrl h).2.2⟩) hnh (fun heq => (hne_e1 heq).elim))).bind ?_
    rintro ⟨⟨outP, esP'⟩, sp'⟩ ⟨outL, esL'⟩ (hab | ⟨hout, hwin_imp, hsync'⟩)
    · run_simp
      exact LeComp.pure (Or.inl (Or.inl hab))
    · dsimp only at hout; subst hout; run_simp
      have hwas : esP.g.win = esL.g.win := eraseSt_win hsync.core.g_eq
      have hnow : esP'.g.win = esL'.g.win := eraseSt_win hsync'.core.g_eq
      rw [hwas, hnow, (hsync.core.vp_rel P).tcur_P.trans (hsync.core.vp_rel P).tcur_L.symm,
        isHonestHdr_eq_of_relCache c.1 (hsync.core.cache_rel c.1.1)]
      refine LeComp.pure (Or.inr ⟨rfl, rfl, fun hnwin' => ?_, hsync'⟩)
      have hnwinP : esP.g.win = false := by
        cases hw0 : esP.g.win
        · rfl
        · have := hwin_imp hw0; rw [hnwin'] at this; cases this
      simp [hnow ▸ hnwin', hwin_none hnwinP]
  · unfold stepPBucketGen stepLBucketChoice implPRNGBucketAuthGen implLocalBucketAuthGen
    run_simp [QueryImpl.add_apply]
    rw [hsync.core.abortP, hsync.core.abortL, eraseSt_win hsync.core.g_eq, eraseSt_corrAllowed hsync.core.g_eq]
    by_cases hguard : (false || esL.g.win || !esL.g.corrAllowed P) = true
    · run_simp [hguard]
      exact LeComp.pure (Or.inr ⟨rfl, rfl, hwin_none, hsync⟩)
    · run_simp [hguard, StateT.run_lift, hkPRNGBucketChoice, hkLocalBucketChoice, hooksPRNGBucketAuthForgedHdr, hooksLocalBucketAuthForgedHdr]
      have hnwinL : esL.g.win = false := by
        simp only [Bool.or_eq_true, not_or] at hguard; exact Bool.eq_false_iff.mpr hguard.1.2
      have hnwinP : esP.g.win = false := (eraseSt_win hsync.core.g_eq).trans hnwinL
      have hvp := hsync.core.vp_rel P
      rw [hvp.tcur_P, hvp.tcur_L, eraseSt_epoch hsync.core.g_eq]
      by_cases hrev_g : (!(esL.g.epoch P < healEpoch tL) || !(max (esL.g.epoch .A) (esL.g.epoch .B) < healEpoch tL)) = true
      · run_simp [hrev_g]
        exact LeComp.pure (Or.inl (Or.inl rfl))
      · run_simp [hrev_g]
        rcases hrootP : (esP.g.st P).root with _ | σ
        · run_simp
          exact LeComp.pure (Or.inl (Or.inl rfl))
        · have hσ_eq : σ = (esL.g.st P).root := hvp.root_eq σ (by simp [resolveCorrRoot, hrootP])
          subst σ; run_simp
          have her_ac := eraseSt_afterCorr hsync.core.g_eq P
          have hmem_ac_L : ∀ cur, (esL.g.afterCorr P).tL = some cur → cur ∈ (esL.g.afterCorr P).leaks := fun cur h => by
            simp [GameState.afterCorr, GameState.leak] at h ⊢; omega
          by_cases hpl_ac : postLeak tL (esL.g.afterCorr P) = true
          · have hmem_ac_P : ∀ cur, (esP.g.afterCorr P).tL = some cur → cur ∈ (esP.g.afterCorr P).leaks := fun cur h => by
              rw [eraseSt_leaks her_ac]; exact hmem_ac_L cur (by rwa [← eraseSt_tL her_ac])
            exact LeComp.pure (Or.inl (Or.inr (Or.inr ⟨hnwinP, hwin_none hnwinP,
              fun Q => ⟨(hsync.core.vp_rel Q).id_P, (hsync.core.vp_rel Q).tcur_P.trans (congrFun (eraseSt_epoch hsync.core.g_eq) Q).symm⟩,
              fun r hr => (hsync.core.trans_epoch r (eraseSt_trans hsync.core.g_eq ▸ hr)).2,
              leak_witness_of_postLeak_true tL hmem_ac_P ((postLeak_eraseSt her_ac tL).trans hpl_ac)⟩)))
          · refine LeComp.pure (Or.inr ⟨congrArg some (realParty_eq_of_relVP hvp), rfl, fun _ => hwin_none hnwinP,
              ⟨hsync.core.afterCorr P hsync.core.vp_rel hsync.core.cache_rel hsync.core.fTable_lt hsync.core.table_top hsync.core.sp_b,
                hsync.corrRoot_none, Bool.eq_false_iff.mpr hpl_ac, hmem_ac_L, hsync.root_max, hsync.cache_max⟩⟩)

/-! ### 5. Hop 2c (`Main`, `t = qep + 1`, `b = true`) -/

private theorem postLeak_true_of_afterCorr_ge_tH {St Msg C : Type} {s : GameState St Msg C} (P : Party)
    (hge : healEpoch tL ≤ max (s.epoch .A) (s.epoch .B)) : postLeak tL (s.afterCorr P) = true := by
  unfold GameState.afterCorr postLeak GameState.leak; dsimp only
  cases tL with
  | none => cases s.tL <;> rfl
  | some tL0 => dsimp only [healEpoch] at hge; cases s.tL <;> simp [maxOpt, ltOpt] <;> omega

private theorem leComp_vRecvBucketMainTop {e : ℕ} {P : Party}
    {gP : CtxP'} {gL : CtxL'}
    {vpP : VPP'} {vpL : VPL'}
    {c : Header T × E} {rec : Option (Record M (Header T × E))}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    (hvp : RelVPBucketAuth hP e P vpP vpL)
    (hcache : ∀ t', RelCacheBucketAuth hP t' (hP.cache t') (hL.cache t')) :
    LeComp (VRecvRelBucketTopGen e P c vpP vpL
        (fun hP1 sp1 hL1 => hP1 = hP ∧ sp1 = sp ∧ hL1 = hL)
        (fun tn0 σP' σL' => ∃ σP_c kc,
          hP.cache (e + 1) = some (tn0, σP_c, kc) ∧ hL.cache (e + 1) = some (tn0, σL', kc) ∧
          σP' = resolveCorrRoot hP (e + 1) σP_c))
      ((simulateQ (pImpl prng) ((vRecv (hkP false (qep + 1)) gP P vpP c rec).run hP)).run sp)
      (simulateQ lImpl ((vRecv (hkL false) gL P vpL c rec).run hL)) := by
  refine leComp_vRecvBucketTopGen cka prng fs Δcka qep tL false hvp ⟨rfl, rfl, rfl⟩ fun tn0 _ _ => ?_
  unfold hkPRNGBucketChoice hkLocalBucketChoice hooksPRNGBucketAuthMain hooksLocalBucketAuthMain
  run_simp [hvp.γ_eq]
  have hmiss : ∀ {R : (Option (Option (Γ × Option Sig × RS)) × PBSt) × PRNGGs →
        Option (Option (Γ × Sig × RS)) × LBSt → Prop},
      (∀ x y, x.1.1 = none → R x y) → R ((some none, hP), sp) (some none, hL) →
      LeComp R
        ((simulateQ (pImpl prng) (((if (!(decide (qep + 1 < e + 1)) && lastLeakGuessAdmissible (2 + Δcka) tL (e + 1) &&
            (tL.isSome && decide (e + 1 = healEpoch tL))) = true then pure none else pure (some none)) :
            HM (PRFPRNG.spec Sig I K) PBSt _).run hP)).run sp)
        (simulateQ lImpl (((if (!(decide (qep + 1 < e + 1)) && lastLeakGuessAdmissible (2 + Δcka) tL (e + 1) &&
            (tL.isSome && decide (e + 1 = healEpoch tL))) = true then pure none else pure (some none)) :
            HM nilSpec LBSt _).run hL)) := fun hn hs => by
    by_cases hg : (!(decide (qep + 1 < e + 1)) && lastLeakGuessAdmissible (2 + Δcka) tL (e + 1) &&
        (tL.isSome && decide (e + 1 = healEpoch tL))) = true
    · run_simp [hg]; exact LeComp.pure (hn _ _ rfl)
    · run_simp [hg]; exact LeComp.pure hs
  rcases hcache (e + 1) with ⟨hcP, hcL⟩ | ⟨Tc, σP_c, σL_c, kc, hcP, hcL, hσc_rel⟩
  · simp only [hcP, hcL]; exact hmiss (fun _ _ h => Or.inl h) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
  · simp only [hcP, hcL]
    by_cases hTeq : Tc = tn0
    · subst hTeq; run_simp
      exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ Tc).1, resolveCorrRoot hP (e + 1) σP_c, σL_c,
        fs.initReceiver kc, rfl, rfl, ⟨rfl, rfl, rfl⟩,
        fun s hs => hσc_rel s (by rwa [resolveCorrRoot_idem] at hs), ⟨σP_c, kc, rfl, rfl, rfl⟩⟩))
    · simp only [hTeq, ↓reduceIte]; exact hmiss (fun _ _ h => Or.inl h) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))

private structure SyncMainTop (esP : EsP) (sp : PRNGGs) (esL : EsL) : Prop where
  core : SyncCoreTop Δcka qep esP sp esL
  cache_zero : esL.h.cache 0 = none
  cache_lt_max : ∀ t', max (esL.g.epoch .A) (esL.g.epoch .B) < t' → esL.h.cache t' = none
  vp_cache_root : ∀ P, 0 < esL.g.epoch P →
    ∃ Tc σP k, esP.h.cache (esL.g.epoch P) = some (Tc, σP, k) ∧
      esL.h.cache (esL.g.epoch P) = some (Tc, (esL.g.st P).root, k) ∧
      (∀ s, σP = some s → (esP.g.st P).root = some s) ∧ (esP.h.corrRoot = none → (esP.g.st P).root = σP)
  vp_zero_root : ∀ P Q, esL.g.epoch P = 0 → esL.g.epoch Q = 0 → (esL.g.st P).root = (esL.g.st Q).root
  zero_some_lt_tH : ∀ P, esP.h.corrRoot = none → esL.g.epoch P = 0 →
    (esP.g.st P).root.isSome = true → 0 < healEpoch tL
  cache_some_pl : ∀ e0, healEpoch tL ≤ e0 →
    ∀ Tc σs k, esP.h.cache e0 = some (Tc, some σs, k) → postLeak tL esL.g = true
  cache_some_mono : ∀ e0 t', healEpoch tL ≤ e0 → e0 ≤ t' →
    (∃ Tc0 σs0 k0, esP.h.cache e0 = some (Tc0, some σs0, k0)) →
    ∀ Tc σP k, esP.h.cache t' = some (Tc, σP, k) → σP.isSome = true
  corrRoot_bound : ∀ eC σC, esP.h.corrRoot = some (eC, σC) →
    postLeak tL esL.g = true ∧ eC ≤ max (esL.g.epoch .A) (esL.g.epoch .B) ∧
      (∀ t', eC < t' → ∀ Tc σP k, esP.h.cache t' = some (Tc, σP, k) → σP.isSome = true)
  root_max_of_none : ∀ P, esL.g.epoch P = max (esL.g.epoch .A) (esL.g.epoch .B) →
    (postLeak tL esL.g = false ∨ (esP.h.corrRoot = none ∧ (esP.g.st P).root = none)) →
    (esL.g.st P).root = sp.σ

private theorem SyncMainTop.max_unres {esP : EsP} {sp : PRNGGs} {esL : EsL}
    (hsync : SyncMainTop Δcka qep tL esP sp esL) {P : Party}
    (hmax : esL.g.epoch P = max (esL.g.epoch .A) (esL.g.epoch .B))
    (hunres : resolveCorrRoot esP.h (esL.g.epoch P) (esP.g.st P).root = none) :
    esP.h.corrRoot = none ∧ (esP.g.st P).root = none ∧ (esL.g.st P).root = sp.σ := by
  have hvp_none : (esP.g.st P).root = none := by
    cases hr : (esP.g.st P).root with
    | none => rfl
    | some s => rw [hr] at hunres; simp [resolveCorrRoot] at hunres
  have hcr_none : esP.h.corrRoot = none := by
    cases hcr : esP.h.corrRoot with
    | none => rfl
    | some pair =>
      rcases pair with ⟨eC, σC⟩
      obtain ⟨_, heC_le, hgt_some⟩ := hsync.corrRoot_bound eC σC hcr; rw [← hmax] at heC_le
      by_cases heq : esL.g.epoch P = eC
      · rw [hvp_none, heq] at hunres; simp [resolveCorrRoot, hcr] at hunres
      · obtain ⟨Tc, σP, k, hcP, _, hs_imp, _⟩ := hsync.vp_cache_root P (by omega)
        have his := hgt_some (esL.g.epoch P) (by omega) Tc σP k hcP
        cases σP with
        | none => simp at his
        | some s => have := hs_imp s rfl; rw [hvp_none] at this; cases this
  exact ⟨hcr_none, hvp_none, hsync.root_max_of_none P hmax (Or.inr ⟨hcr_none, hvp_none⟩)⟩

private theorem SyncMainTop.cacheP_none {esP : EsP} {sp : PRNGGs} {esL : EsL}
    (hsync : SyncMainTop Δcka qep tL esP sp esL) {t' : ℕ} (h : esL.h.cache t' = none) :
    esP.h.cache t' = none := by
  rcases hsync.core.cache_rel t' with ⟨hP, _⟩ | ⟨_, _, _, _, _, hL, _⟩
  · exact hP
  · rw [h] at hL; cases hL

private theorem SyncMainTop.heC_vp {esP : EsP} {sp : PRNGGs} {esL : EsL}
    (hsync : SyncMainTop Δcka qep tL esP sp esL) (P Q : Party) (heq : esL.g.epoch Q = esL.g.epoch P) :
    (esL.g.st Q).root = (esL.g.st P).root := by
  by_cases h0 : esL.g.epoch P = 0
  · exact hsync.vp_zero_root Q P (heq.trans h0) h0
  · obtain ⟨_, _, _, _, hcLP, _, _⟩ := hsync.vp_cache_root P (Nat.pos_of_ne_zero h0)
    obtain ⟨_, _, _, _, hcLQ, _, _⟩ := hsync.vp_cache_root Q (by omega)
    rw [heq, hcLP] at hcLQ
    exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hcLQ)).2).1.symm

private theorem SyncMainTop.heC_cache {esP : EsP} {sp : PRNGGs} {esL : EsL}
    (hsync : SyncMainTop Δcka qep tL esP sp esL) (P : Party) {ep : ℕ} (hep : ep = esL.g.epoch P) :
    ∀ Tc σL k, esL.h.cache ep = some (Tc, σL, k) → σL = (esL.g.st P).root := by
  subst hep; intro Tc σL k hcL
  by_cases h0 : esL.g.epoch P = 0
  · rw [h0, hsync.cache_zero] at hcL; cases hcL
  · obtain ⟨_, _, _, _, hcLP, _, _⟩ := hsync.vp_cache_root P (Nat.pos_of_ne_zero h0)
    rw [hcLP] at hcL
    exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hcL)).2).1.symm

private theorem syncMainTop_of_vRecv_accept {esP : EsP} {sp : PRNGGs} {esL : EsL}
    {P : Party} {c : Header T × E} {vpP' : VPP'} {vpL' : VPL'} {pos : Pos}
    (hsync : SyncMainTop Δcka qep tL esP sp esL)
    (hpos_ep : pos.epoch = c.1.1) (htle : c.1.1 ≤ esL.g.epoch P + 1) (hns : P.sendsIn c.1.1 = false)
    (hvp' : RelVPBucketAuth esP.h (max (esL.g.epoch P) c.1.1) P vpP' vpL')
    (hroot_le : c.1.1 ≤ esL.g.epoch P →
      vpP'.root = (esP.g.st P).root ∧ vpL'.root = (esL.g.st P).root ∧ vpL'.curCkaMsg = (esL.g.st P).curCkaMsg)
    (hnew_hit : c.1.1 = esL.g.epoch P + 1 →
      ∃ tn0 σP_c kc, c.1.2 = some tn0 ∧
        esP.h.cache (esL.g.epoch P + 1) = some (tn0, σP_c, kc) ∧
        esL.h.cache (esL.g.epoch P + 1) = some (tn0, vpL'.root, kc) ∧
        vpP'.root = resolveCorrRoot esP.h (esL.g.epoch P + 1) σP_c) :
    SyncMainTop Δcka qep tL { esP with g := esP.g.accept P vpP' pos } sp { esL with g := esL.g.accept P vpL' pos } := by
  have hacc_ep : (esL.g.accept P vpL' pos).epoch = Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) := by
    dsimp only [GameState.accept, GameState.delete]; rw [hpos_ep]
  have hnew_le_other : c.1.1 = esL.g.epoch P + 1 → c.1.1 ≤ esL.g.epoch P.other := by
    intro hnew; obtain ⟨_, _, _, _, _, hcL_hit, _⟩ := hnew_hit hnew
    by_contra hlt; have := hsync.cache_lt_max (esL.g.epoch P + 1)
      (by cases P <;> simp [Party.other] at hnew hlt ⊢ <;> omega)
    rw [this] at hcL_hit; cases hcL_hit
  have hmax_acc_eq : max ((esL.g.accept P vpL' pos).epoch .A) ((esL.g.accept P vpL' pos).epoch .B) =
      max (esL.g.epoch .A) (esL.g.epoch .B) := by
    rw [hacc_ep]
    by_cases hnew : c.1.1 = esL.g.epoch P + 1
    · have := hnew_le_other hnew; cases P <;> simp [Party.other, hnew] at this ⊢ <;> omega
    · rw [Nat.max_eq_left (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)), Function.update_eq_self]
  refine ⟨hsync.core.of_accept hpos_ep htle hns hvp' rfl rfl rfl hsync.core.sp_b hsync.core.fTable_lt
    hsync.core.table_top (fun h => (hroot_le h).2.2) hnew_le_other,
    hsync.cache_zero, fun t' hgt => hsync.cache_lt_max t' (hmax_acc_eq ▸ hgt),
    ?_, ?_, ?_, hsync.cache_some_pl, hsync.cache_some_mono,
    fun eC σC hcr => hmax_acc_eq.symm ▸ hsync.corrRoot_bound eC σC hcr, ?_⟩
  · intro Q hpos_Q; rw [hacc_ep] at hpos_Q ⊢; dsimp only [GameState.accept, GameState.delete]
    by_cases hQ : Q = P
    · subst Q; simp only [Function.update_self] at hpos_Q ⊢
      by_cases hnew : c.1.1 = esL.g.epoch P + 1
      · obtain ⟨tn0, σP_c, kc, _, hcP_h, hcL_h, hvpP_eq⟩ := hnew_hit hnew
        rw [show max (esL.g.epoch P) c.1.1 = esL.g.epoch P + 1 by omega]
        exact ⟨tn0, σP_c, kc, hcP_h, hcL_h, fun s hs => by rw [hvpP_eq, hs]; rfl,
          fun hcr => by rw [hvpP_eq]; cases σP_c <;> simp [resolveCorrRoot, hcr]⟩
      · have hle := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
        rw [Nat.max_eq_left hle] at hpos_Q ⊢; rw [(hroot_le hle).1, (hroot_le hle).2.1]
        exact hsync.vp_cache_root P hpos_Q
    · simp only [Function.update_of_ne hQ] at hpos_Q ⊢; exact hsync.vp_cache_root Q hpos_Q
  · intro Q1 Q2 h1 h2; rw [hacc_ep] at h1 h2; dsimp only [GameState.accept, GameState.delete]
    have hz : ∀ Q, Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) Q = 0 →
        esL.g.epoch Q = 0 ∧ (Function.update esL.g.st P vpL' Q).root = (esL.g.st Q).root := fun Q hQ0 => by
      by_cases hQP : Q = P
      · subst Q; simp only [Function.update_self] at hQ0 ⊢; exact ⟨by omega, (hroot_le (by omega)).2.1⟩
      · rw [Function.update_of_ne hQP] at hQ0 ⊢; exact ⟨hQ0, rfl⟩
    obtain ⟨he1, hr1⟩ := hz Q1 h1; obtain ⟨he2, hr2⟩ := hz Q2 h2
    rw [hr1, hr2]; exact hsync.vp_zero_root Q1 Q2 he1 he2
  · intro Q hcr_none hQ0 his; rw [hacc_ep] at hQ0; dsimp only [GameState.accept, GameState.delete] at his
    by_cases hQP : Q = P
    · subst Q; simp only [Function.update_self] at hQ0 his
      rw [(hroot_le (by omega)).1] at his; exact hsync.zero_some_lt_tH P hcr_none (by omega) his
    · simp only [Function.update_of_ne hQP] at hQ0 his; exact hsync.zero_some_lt_tH Q hcr_none hQ0 his
  · intro Q hQ_max hcond; rw [hmax_acc_eq, hacc_ep] at hQ_max; dsimp only [GameState.accept, GameState.delete] at hcond ⊢
    by_cases hQP : Q = P
    · subst Q; simp only [Function.update_self] at hQ_max hcond ⊢
      by_cases hnew : c.1.1 = esL.g.epoch P + 1
      · obtain ⟨tn0, σP_c, kc, _, hcP_h, hcL_h, hvpP_eq⟩ := hnew_hit hnew
        rw [show max (esL.g.epoch P) c.1.1 = esL.g.epoch P + 1 by omega] at hQ_max
        have hle_o := hnew_le_other hnew
        have ho_le_m : esL.g.epoch P.other ≤ max (esL.g.epoch .A) (esL.g.epoch .B) := by cases P <;> simp [Party.other]
        have ho_eq : esL.g.epoch P.other = esL.g.epoch P + 1 := by omega
        obtain ⟨Tc_o, σP_o, k_o, hcP_o, hcL_o, _, hcr_o⟩ := hsync.vp_cache_root P.other (by omega)
        rw [ho_eq] at hcP_o hcL_o
        have hL_eq_o : vpL'.root = (esL.g.st P.other).root := by
          rw [hcL_h] at hcL_o; exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hcL_o)).2).1
        rw [hL_eq_o]
        rcases hcond with hpl_f | ⟨hcr_none, hvpP_none⟩
        · exact hsync.root_max_of_none P.other (by omega) (Or.inl hpl_f)
        · have hσP_c_none : σP_c = none := by
            rw [hvpP_eq] at hvpP_none; cases σP_c <;> simp [resolveCorrRoot, hcr_none] at hvpP_none ⊢
          have hσP_o_eq : σP_o = σP_c := by
            rw [hcP_h] at hcP_o; exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hcP_o)).2).1.symm
          exact hsync.root_max_of_none P.other (by omega) (Or.inr ⟨hcr_none, by rw [hcr_o hcr_none, hσP_o_eq, hσP_c_none]⟩)
      · have hle := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
        rw [Nat.max_eq_left hle] at hQ_max; rw [(hroot_le hle).2.1]; rw [(hroot_le hle).1] at hcond
        exact hsync.root_max_of_none P hQ_max hcond
    · simp only [Function.update_of_ne hQP] at hQ_max hcond ⊢; exact hsync.root_max_of_none Q hQ_max hcond

private theorem syncMainTop_afterCorr_set_corrRoot {esP : EsP} {sp : PRNGGs} {esL : EsL}
    (hsync : SyncMainTop Δcka qep tL esP sp esL) (P : Party) (sp' : PRNGGs)
    (hsp_b : sp'.b = true) (hsp_table : sp'.table = esL.h.fTable (qep + 1))
    (hpl_ac : postLeak tL (esL.g.afterCorr P) = true)
    (hgt_some : ∀ t', esL.g.epoch P < t' → ∀ Tc σP k, esP.h.cache t' = some (Tc, σP, k) → σP.isSome = true) :
    SyncMainTop Δcka qep tL
      { g := esP.g.afterCorr P, h := { esP.h with corrRoot := some (esL.g.epoch P, (esL.g.st P).root) } } sp'
      { g := esL.g.afterCorr P, h := esL.h } := by
  have he_le_max : esL.g.epoch P ≤ max (esL.g.epoch .A) (esL.g.epoch .B) := by cases P <;> simp
  refine ⟨hsync.core.afterCorr P
    (fun Q => relVP_of_set_corrRoot rfl (hsync.core.vp_rel Q) (SyncMainTop.heC_vp Δcka qep tL hsync P Q))
    (fun t' => relCache_of_set_corrRoot rfl (hsync.core.cache_rel t') (SyncMainTop.heC_cache Δcka qep tL hsync P))
    hsync.core.fTable_lt hsp_table hsp_b,
    hsync.cache_zero, hsync.cache_lt_max,
    fun Q hpos => let ⟨Tc0, σP0, k0, hcP0, hcL0, hs_i, _⟩ := hsync.vp_cache_root Q hpos
      ⟨Tc0, σP0, k0, hcP0, hcL0, hs_i, fun h => by simp at h⟩,
    hsync.vp_zero_root, fun _ h => by simp at h, fun _ _ _ _ _ _ => hpl_ac, hsync.cache_some_mono,
    fun eC σC hcr' => by
      dsimp only at hcr'; cases hcr'; exact ⟨hpl_ac, he_le_max, hgt_some⟩,
    fun _ _ hcond => by
      rcases hcond with hpl_f | ⟨hcr_n, _⟩
      · dsimp only at hpl_f; rw [hpl_ac] at hpl_f; cases hpl_f
      · simp at hcr_n⟩

private def StepRelMainTop {α : Type} (rP : (α × EsPw) × PRNGGs) (rL : α × EsLw) : Prop :=
  rP.1.2.1.abort = true ∨ (rP.1.1 = rL.1 ∧ rP.1.2.2 = rL.2.2 ∧ SyncMainTop Δcka qep tL rP.1.2.1 rP.2 rL.2.1)

private theorem leComp_stepPMainTop (q : (SMSpecAuth).Domain)
    {stP : EsPw} {sp : PRNGGs} {stL : EsLw}
    (hwinEp : stP.2 = stL.2) (hsync : SyncMainTop Δcka qep tL stP.1 sp stL.1) :
    LeComp (StepRelMainTop Δcka qep tL)
      (stepPBucketGen prng (hkP false (qep + 1)) Δcka qep fs.maxSkip tL false q stP sp)
      (stepLBucketChoice cka prng fs Δcka qep tL false q stL) := by
  rcases stP with ⟨esP, winEpP⟩; rcases stL with ⟨esL, winEpL⟩
  dsimp only at hwinEp hsync; subst hwinEp
  rcases q with n | ((((⟨P, m, r_coins⟩ | arg) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp [stepPBucketGen, stepLBucketChoice, implPRNGBucketAuthGen, implLocalBucketAuthGen,
      QueryImpl.add_apply, pImpl, lImpl, StateT.run_lift, map_eq_bind_pure_comp]
    exact LeComp.sample_bind _ fun _ _ => LeComp.pure (Or.inr ⟨rfl, rfl, hsync⟩)
  · unfold stepPBucketGen stepLBucketChoice implPRNGBucketAuthGen implLocalBucketAuthGen
    run_simp [QueryImpl.add_apply]
    rw [hsync.core.abortP, hsync.core.abortL, eraseSt_win hsync.core.g_eq]
    by_cases habw : (false || esL.g.win) = true
    · run_simp [habw]
      exact LeComp.pure (Or.inr ⟨rfl, rfl, hsync⟩)
    · run_simp [habw]
      rcases epMgmt_sync hsync.core.g_eq (2 + Δcka) qep P r_coins.isSome with ⟨h1, h2⟩ |
        ⟨s₁P, s₁L, h1, h2, hs₁_er, hs₁P_st, hs₁L_st, hs₁_trans, hs₁_ep_fn, hs₁_comp_imp⟩
      · run_simp [h1, h2]; exact LeComp.pure (Or.inr ⟨rfl, rfl, hsync⟩)
      · obtain ⟨hs₁_qep, he1_qep⟩ := epMgmt_le_qep hsync.core.epoch_le_qep h2
        have hheq : P.sendsIn (esL.g.epoch P + 1) = true → esL.g.epoch P = esL.g.epoch P.other :=
          epoch_eq_other_of_sendsIn_succ hsync.core.epoch_le hsync.core.epoch_sends
        have hcr_pl : P.sendsIn (esL.g.epoch P + 1) = true → esP.h.corrRoot.isSome = true →
            postLeak tL s₁L = true := fun _ hcr => by
          cases h : esP.h.corrRoot with
          | none => simp [h] at hcr
          | some p => exact postLeak_epMgmt_of_true (hsync.corrRoot_bound p.1 p.2 h).1 h2
        have hσ_pl_f : P.sendsIn (esL.g.epoch P + 1) = true → postLeak tL s₁L = false → sp.σ = (esL.g.st P).root := by
          intro hs hpl1_f
          have hpl0_f : postLeak tL esL.g = false := by
            cases hpl0 : postLeak tL esL.g
            · rfl
            · rw [postLeak_epMgmt_of_true hpl0 h2] at hpl1_f; cases hpl1_f
          exact (hsync.root_max_of_none P (max_epoch_eq_of_eq (hheq hs)).symm (Or.inl hpl0_f)).symm
        have hσ_unres : P.sendsIn (esL.g.epoch P + 1) = true → postLeak tL s₁L = true →
            resolveCorrRoot esP.h (esL.g.epoch P) (esP.g.st P).root = none →
            esP.h.corrRoot = none ∧ (esP.g.st P).root = none ∧ sp.σ = (esL.g.st P).root := by
          intro hs _ hunres
          obtain ⟨h1, h2, h3⟩ := SyncMainTop.max_unres Δcka qep tL hsync (max_epoch_eq_of_eq (hheq hs)).symm hunres
          exact ⟨h1, h2, h3.symm⟩
        run_simp [h1, h2, hs₁P_st, hs₁L_st, StateT.run_lift]
        refine (leComp_vSendBucketAuthTop cka prng fs Δcka qep tL false
          (postLeak_eraseSt hs₁_er tL) (hsync.core.vp_rel P) hsync.core.fTable_lt hsync.core.table_top
          hsync.core.sp_b (fun hs => by have := he1_qep hs; omega) hcr_pl hσ_pl_f hσ_unres).bind ?_
        rintro ⟨⟨res_vsP, hP1⟩, sp1⟩ ⟨res_vsL, hL1⟩
          (hnone | ⟨vpP', vpL', c, hP_eq, hL_eq, hc_hdr, hvp', hb1, hft1, htop1, hsends_p, hns_p⟩)
        · dsimp only at hnone; subst hnone
          run_simp
          exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · dsimp only at hP_eq hL_eq hsends_p hns_p; subst hP_eq hL_eq
          run_simp
          rw [eraseSt_epoch hs₁_er, eraseSt_idx hs₁_er]
          have hcore := fun hvp hcache => hsync.core.of_record (vpP' := vpP') (m := m) hs₁_er hs₁_trans hs₁L_st
            hs₁_ep_fn hs₁_comp_imp hs₁_qep hc_hdr
            (fun hs => let ⟨_, _, _, ⟨T', k, hT', _, hcL⟩, hco⟩ := hsends_p hs
              ⟨⟨T', k, hT', hcL⟩, fun t' ht' => (hco t' ht').2⟩)
            (fun hns => let ⟨_, _, hhL1, _, _, hcur_eq⟩ := hns_p hns
              ⟨congrArg LocalBucketAuthState.cache hhL1, hcur_eq⟩) hvp hcache hft1 htop1 hb1
          by_cases hs : P.sendsIn (esL.g.epoch P + 1) = true
          · obtain ⟨_, hplF, hplT, ⟨T', kv, _, hcP_s, hcL_s⟩, hco⟩ := hsends_p hs
            have heq_o := hheq hs
            have hs₁_ep : s₁L.epoch = Function.update esL.g.epoch P (esL.g.epoch P + 1) := by rw [hs₁_ep_fn]; simp [hs]
            have hmax_new : max (s₁L.epoch .A) (s₁L.epoch .B) = esL.g.epoch P + 1 := by
              rw [hs₁_ep, max_epoch_update_succ heq_o]
            have hcr_cases : hP1.corrRoot = esP.h.corrRoot ∨
                (postLeak tL s₁L = true ∧ esP.h.corrRoot = none ∧ hP1.corrRoot = some (esL.g.epoch P, (esL.g.st P).root)) := by
              by_cases hpl1 : postLeak tL s₁L = true
              · rcases (hplT hpl1).2 with h | ⟨h0, hset⟩
                · exact Or.inl h
                · exact Or.inr ⟨hpl1, h0, hset⟩
              · have hpl1_f := Bool.eq_false_iff.mpr hpl1
                have hcr0_n : esP.h.corrRoot = none := Option.not_isSome_iff_eq_none.mp fun h => by
                  rw [hcr_pl hs h] at hpl1_f; cases hpl1_f
                exact Or.inl ((hplF hpl1_f).2.1.trans hcr0_n.symm)
            have hcr0_of_cr1 : hP1.corrRoot = none → esP.h.corrRoot = none := fun h => by
              rcases hcr_cases with hcr_eq | ⟨_, _, hcr_set⟩
              · exact hcr_eq.symm.trans h
              · rw [h] at hcr_set; cases hcr_set
            have hQ_eq_P : ∀ Q, s₁L.epoch Q = esL.g.epoch P + 1 → Q = P := fun Q hQ => by
              by_contra hQP; rw [hs₁_ep, Function.update_of_ne hQP] at hQ
              cases Q <;> cases P <;> simp [Party.other] at hQP heq_o hQ <;> omega
            refine LeComp.pure (Or.inr ⟨rfl, rfl, ⟨hcore ?_ ?_,
                by rw [(hco 0 (by omega)).2]; exact hsync.cache_zero,
                fun t' hgt => by dsimp only [GameState.record] at hgt; rw [hmax_new] at hgt
                                 rw [(hco t' (by omega)).2]; exact hsync.cache_lt_max t' (by rw [max_epoch_eq_of_eq heq_o]; omega),
                ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩)
            · intro Q; dsimp only [GameState.record]; rw [hs₁_ep]
              by_cases hQ : Q = P
              · subst Q; simpa [hs] using hvp'
              · simp only [Function.update_of_ne hQ, hs₁P_st, hs₁L_st]
                rcases hcr_cases with hcr_eq | ⟨_, _, hcr_set⟩
                · exact relVPBucketAuth_of_corrRoot_eq hcr_eq.symm (hsync.core.vp_rel Q)
                · exact relVP_of_set_corrRoot hcr_set (hsync.core.vp_rel Q) (SyncMainTop.heC_vp Δcka qep tL hsync P Q)
            · intro t'
              by_cases ht' : t' = esL.g.epoch P + 1
              · subst ht'
                exact Or.inr ⟨T', vpP'.root, vpL'.root, kv, hcP_s, hcL_s,
                  (show RelVPBucketAuth hP1 (esL.g.epoch P + 1) P vpP' vpL' by simpa [hs] using hvp').root_eq⟩
              · rw [(hco t' ht').1, (hco t' ht').2]
                rcases hcr_cases with hcr_eq | ⟨_, _, hcr_set⟩
                · exact relCacheBucketAuth_of_corrRoot_eq hcr_eq.symm (hsync.core.cache_rel t')
                · exact relCache_of_set_corrRoot hcr_set (hsync.core.cache_rel t') (SyncMainTop.heC_cache Δcka qep tL hsync P)
            · intro Q hpos_Q; dsimp only [GameState.record] at hpos_Q ⊢; rw [hs₁_ep] at hpos_Q ⊢
              by_cases hQ : Q = P
              · subst Q; simp only [Function.update_self]; exact ⟨T', vpP'.root, kv, hcP_s, hcL_s, fun _ h => h, fun _ => rfl⟩
              · simp only [Function.update_of_ne hQ, hs₁P_st, hs₁L_st] at hpos_Q ⊢
                have hne : esL.g.epoch Q ≠ esL.g.epoch P + 1 := fun h => hQ (hQ_eq_P Q (by rw [hs₁_ep, Function.update_of_ne hQ, h]))
                obtain ⟨Tc0, σP0, k0, hcP0, hcL0, hs_i, hcr_i⟩ := hsync.vp_cache_root Q hpos_Q
                exact ⟨Tc0, σP0, k0, (hco _ hne).1.trans hcP0, (hco _ hne).2.trans hcL0, hs_i, fun h => hcr_i (hcr0_of_cr1 h)⟩
            · intro Q1 Q2 h1 h2; dsimp only [GameState.record] at h1 h2 ⊢; rw [hs₁_ep] at h1 h2
              have hne1 : Q1 ≠ P := by intro rfl; simp at h1
              have hne2 : Q2 ≠ P := by intro rfl; simp at h2
              rw [Function.update_of_ne hne1] at h1; rw [Function.update_of_ne hne2] at h2
              simp only [Function.update_of_ne hne1, Function.update_of_ne hne2, hs₁L_st]; exact hsync.vp_zero_root Q1 Q2 h1 h2
            · intro Q hcr1_n hQ0 his; dsimp only [GameState.record] at hQ0 his; rw [hs₁_ep] at hQ0
              have hneQ : Q ≠ P := by intro rfl; simp at hQ0
              rw [Function.update_of_ne hneQ] at hQ0; simp only [Function.update_of_ne hneQ, hs₁P_st] at his
              exact hsync.zero_some_lt_tH Q (hcr0_of_cr1 hcr1_n) hQ0 his
            · intro e0 he0 Tc σs k hc; change postLeak tL s₁L = true
              by_cases heq : e0 = esL.g.epoch P + 1
              · subst heq; rw [hcP_s] at hc
                have hσ_eq : vpP'.root = some σs := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hc)).2).1
                cases hpl1 : postLeak tL s₁L
                · rw [(hplF hpl1).2.2.2 he0] at hσ_eq; cases hσ_eq
                · rfl
              · rw [(hco e0 heq).1] at hc; exact postLeak_epMgmt_of_true (hsync.cache_some_pl e0 he0 Tc σs k hc) h2
            · intro e0 t' he0 hle ⟨Tc0, σs0, k0, hc0⟩ Tc σP k hct'
              by_cases ht' : t' = esL.g.epoch P + 1
              · subst ht'
                by_cases heq0 : e0 = esL.g.epoch P + 1
                · subst heq0; rw [hc0] at hct'; cases hct'; rfl
                · rw [(hco e0 heq0).1] at hc0
                  have hvp_s := (hplT (postLeak_epMgmt_of_true (hsync.cache_some_pl e0 he0 Tc0 σs0 k0 hc0) h2)).1
                  rw [hcP_s] at hct'; cases hct'; simp [hvp_s]
              · rw [(hco t' ht').1] at hct'
                by_cases heq0 : e0 = esL.g.epoch P + 1
                · subst heq0
                  rw [SyncMainTop.cacheP_none Δcka qep tL hsync (hsync.cache_lt_max t' (by rw [max_epoch_eq_of_eq heq_o]; omega))] at hct'; cases hct'
                · rw [(hco e0 heq0).1] at hc0; exact hsync.cache_some_mono e0 t' he0 hle ⟨Tc0, σs0, k0, hc0⟩ Tc σP k hct'
            · intro eC σC hcr1_s; dsimp only [GameState.record]
              change postLeak tL s₁L = true ∧ eC ≤ max (s₁L.epoch .A) (s₁L.epoch .B) ∧ _
              have hpl1 : postLeak tL s₁L = true := by
                cases hpl : postLeak tL s₁L
                · rw [(hplF hpl).2.1] at hcr1_s; cases hcr1_s
                · rfl
              have hself_s : ∀ Tc σP k, hP1.cache (esL.g.epoch P + 1) = some (Tc, σP, k) → σP.isSome = true :=
                fun Tc σP k h => by rw [hcP_s] at h; cases h; simp [(hplT hpl1).1]
              rw [hmax_new]
              rcases (hplT hpl1).2 with hcr_eq | ⟨_, hcr_set⟩
              · obtain ⟨_, heC_le, hgt_s⟩ := hsync.corrRoot_bound eC σC (hcr_eq.symm.trans hcr1_s)
                rw [max_epoch_eq_of_eq heq_o] at heC_le
                refine ⟨hpl1, by omega, fun t' ht' Tc σP k hct' => ?_⟩
                by_cases ht1 : t' = esL.g.epoch P + 1
                · subst ht1; exact hself_s Tc σP k hct'
                · rw [(hco t' ht1).1] at hct'; exact hgt_s t' ht' Tc σP k hct'
              · rw [hcr_set] at hcr1_s; cases hcr1_s
                refine ⟨hpl1, by omega, fun t' ht' Tc σP k hct' => ?_⟩
                by_cases ht1 : t' = esL.g.epoch P + 1
                · subst ht1; exact hself_s Tc σP k hct'
                · rw [(hco t' ht1).1] at hct'
                  rw [SyncMainTop.cacheP_none Δcka qep tL hsync (hsync.cache_lt_max t' (by rw [max_epoch_eq_of_eq heq_o]; omega))] at hct'; cases hct'
            · intro Q hQ_max hcond; dsimp only [GameState.record] at hQ_max hcond ⊢
              rw [hmax_new] at hQ_max; rw [hQ_eq_P Q hQ_max] at hcond ⊢; simp only [Function.update_self] at hcond ⊢
              rcases hcond with hpl1_f | ⟨_, hvp_n⟩
              · exact (hplF hpl1_f).1.symm
              · cases hpl1 : postLeak tL s₁L
                · exact (hplF hpl1).1.symm
                · rw [(hplT hpl1).1] at hvp_n; cases hvp_n
          · have hns := Bool.eq_false_iff.mpr hs
            obtain ⟨hhP1, hsp1, hhL1, hvpP_eq, hvpL_eq, _⟩ := hns_p hns; subst hhP1 hsp1 hhL1
            have hs₁_eq := epMgmt_eq_of_sendsIn_false hns h2; subst hs₁_eq
            refine LeComp.pure (Or.inr ⟨rfl, rfl,
              ⟨hcore (fun Q => by dsimp only [GameState.record]; by_cases hQ : Q = P; · subst Q; simpa [hns] using hvp'
                                  · simp only [Function.update_of_ne hQ, hs₁P_st]; exact hsync.core.vp_rel Q)
                hsync.core.cache_rel,
                hsync.cache_zero, hsync.cache_lt_max,
                fun Q hpos_Q => by dsimp only [GameState.record] at hpos_Q ⊢
                                   by_cases hQ : Q = P; · subst Q; simp only [Function.update_self, hvpP_eq, hvpL_eq]; exact hsync.vp_cache_root P hpos_Q
                                   · simp only [Function.update_of_ne hQ, hs₁P_st]; exact hsync.vp_cache_root Q hpos_Q,
                fun Q1 Q2 h1 h2 => by dsimp only [GameState.record] at h1 h2 ⊢
                                      have hr : ∀ Q, (Function.update esL.g.st P vpL' Q).root = (esL.g.st Q).root := fun Q => by
                                        by_cases hQ : Q = P <;> simp [hQ, hvpL_eq]
                                      rw [hr, hr]; exact hsync.vp_zero_root Q1 Q2 h1 h2,
                fun Q hcr_n hQ0 his => by dsimp only [GameState.record] at hQ0 his
                                          by_cases hQ : Q = P; · subst Q; simp only [Function.update_self, hvpP_eq] at his; exact hsync.zero_some_lt_tH P hcr_n hQ0 his
                                          · simp only [Function.update_of_ne hQ, hs₁P_st] at his; exact hsync.zero_some_lt_tH Q hcr_n hQ0 his,
                hsync.cache_some_pl, hsync.cache_some_mono, hsync.corrRoot_bound,
                fun Q hQ_max hcond => by dsimp only [GameState.record] at hQ_max hcond ⊢
                                         by_cases hQ : Q = P; · subst Q; simp only [Function.update_self, hvpP_eq, hvpL_eq] at hcond ⊢; exact hsync.root_max_of_none P hQ_max hcond
                                         · simp only [Function.update_of_ne hQ, hs₁P_st] at hcond ⊢; exact hsync.root_max_of_none Q hQ_max hcond⟩⟩)
  · run_simp [stepPBucketGen, stepLBucketChoice, implPRNGBucketAuthGen, implLocalBucketAuthGen, QueryImpl.add_apply]
    exact LeComp.pure (Or.inr ⟨rfl, rfl, hsync⟩)
  · unfold stepPBucketGen stepLBucketChoice implPRNGBucketAuthGen implLocalBucketAuthGen
    run_simp [QueryImpl.add_apply, StateT.run_lift]
    refine (leComp_deliverETopGen cka prng fs Δcka qep tL false (SyncMainTop Δcka qep tL) (P, c) hsync
      hsync.core.abortP hsync.core.abortL hsync.core.g_eq
      (fun _ => leComp_vRecvBucketMainTop cka prng fs Δcka qep tL (hsync.core.vp_rel P) hsync.core.cache_rel)
      (fun _ _ _ ⟨h1, h2, h3⟩ => by subst h1 h2 h3; exact hsync)
      (fun r hr_mem vpP' vpL' _ _ _ htle hns hvp' ⟨h1, h2, h3⟩ hrl hnh => by
        subst h1 h2 h3
        exact syncMainTop_of_vRecv_accept Δcka qep tL hsync (by rw [← (hsync.core.trans_epoch r hr_mem.1).2, hr_mem.2.2])
          htle hns hvp' hrl (fun h => let ⟨tn0, htn0, σP_c, kc, h1, h2, h3⟩ := hnh h
            ⟨tn0, σP_c, kc, htn0, h1, h2, h3⟩))).bind ?_
    rintro ⟨⟨outP, esP'⟩, sp'⟩ ⟨outL, esL'⟩ (hab | ⟨hout, _, hsync'⟩)
    · run_simp; exact LeComp.pure (Or.inl hab)
    · dsimp only at hout; subst hout
      run_simp
      exact LeComp.pure (Or.inr ⟨rfl, rfl, hsync'⟩)
  · unfold stepPBucketGen stepLBucketChoice implPRNGBucketAuthGen implLocalBucketAuthGen
    run_simp [QueryImpl.add_apply, StateT.run_lift]
    refine (leComp_injectETopGen cka prng fs Δcka qep tL false (SyncMainTop Δcka qep tL) (P, c) hsync
      hsync.core.abortP hsync.core.abortL hsync.core.g_eq hsync.core.comp_inv
      (leComp_vRecvBucketMainTop cka prng fs Δcka qep tL (hsync.core.vp_rel P) hsync.core.cache_rel)
      (fun _ _ _ ⟨h1, h2, h3⟩ => by subst h1 h2 h3; exact hsync)
      (fun _ _ _ ⟨h1, h2, h3⟩ => by
        subst h1 h2 h3
        exact ⟨hsync.core.set_win, hsync.cache_zero, hsync.cache_lt_max, hsync.vp_cache_root,
          hsync.vp_zero_root, hsync.zero_some_lt_tH, hsync.cache_some_pl, hsync.cache_some_mono,
          hsync.corrRoot_bound, hsync.root_max_of_none⟩)
      (fun i' vpP' vpL' _ _ _ _ htle hns hvp' ⟨h1, h2, h3⟩ hrl hnh => by
        subst h1 h2 h3
        exact syncMainTop_of_vRecv_accept (pos := ⟨P.other, c.1.1, i'⟩) Δcka qep tL hsync rfl htle hns hvp' hrl
          (fun h => let ⟨tn0, htn0, σP_c, kc, h1, h2, h3⟩ := hnh h; ⟨tn0, σP_c, kc, htn0, h1, h2, h3⟩))).bind ?_
    rintro ⟨⟨outP, esP'⟩, sp'⟩ ⟨outL, esL'⟩ (hab | ⟨hout, _, hsync'⟩)
    · run_simp; exact LeComp.pure (Or.inl hab)
    · dsimp only at hout; subst hout
      run_simp [Bool.not_false, Bool.true_or, Bool.and_true]
      rw [eraseSt_win hsync.core.g_eq, eraseSt_win hsync'.core.g_eq]
      exact LeComp.pure (Or.inr ⟨rfl, rfl, hsync'⟩)
  · unfold stepPBucketGen stepLBucketChoice implPRNGBucketAuthGen implLocalBucketAuthGen
    run_simp [QueryImpl.add_apply]
    rw [hsync.core.abortP, hsync.core.abortL, eraseSt_win hsync.core.g_eq, eraseSt_corrAllowed hsync.core.g_eq]
    by_cases hguard : (false || esL.g.win || !esL.g.corrAllowed P) = true
    · run_simp [hguard]
      exact LeComp.pure (Or.inr ⟨rfl, rfl, hsync⟩)
    · run_simp [hguard, StateT.run_lift, hkPRNGBucketChoice, hkLocalBucketChoice, hooksPRNGBucketAuthMain, hooksPRNGBucketAuthHybrid, hooksLocalBucketAuthMain, hooksLocalBucketAuth]
      have hvp := hsync.core.vp_rel P
      rw [hvp.tcur_P, eraseSt_epoch hsync.core.g_eq, postLeak_eraseSt hsync.core.g_eq tL]
      have hout_eq := realParty_eq_of_relVP hvp
      cases hres : resolveCorrRoot esP.h (esL.g.epoch P) (esP.g.st P).root with
      | some σ =>
        have hσ_eq : σ = (esL.g.st P).root := hvp.root_eq σ hres; subst σ
        by_cases hset : (!(esL.g.epoch P < healEpoch tL) && esP.h.corrRoot.isNone) = true
        · run_simp [hset, hout_eq]
          have hge_tH : healEpoch tL ≤ esL.g.epoch P := by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hset; exact Nat.le_of_not_lt (of_decide_eq_false hset.1)
          have hcr_n : esP.h.corrRoot = none := by
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hset; exact hset.2
          have hvpP_s : (esP.g.st P).root = some (esL.g.st P).root := by
            cases hrP : (esP.g.st P).root with
            | none => simp [resolveCorrRoot, hcr_n, hrP] at hres
            | some s => simp [resolveCorrRoot, hrP] at hres; simp [hres]
          have he_pos : 0 < esL.g.epoch P := by
            by_cases he0 : esL.g.epoch P = 0
            · have := hsync.zero_some_lt_tH P hcr_n he0 (by simp [hvpP_s]); omega
            · exact Nat.pos_of_ne_zero he0
          refine LeComp.pure (Or.inr ⟨rfl, rfl, syncMainTop_afterCorr_set_corrRoot Δcka qep tL hsync P sp
            hsync.core.sp_b hsync.core.table_top
            (postLeak_true_of_afterCorr_ge_tH tL P (Nat.le_trans hge_tH (by cases P <;> simp)))
            fun t' ht' Tc σP k hct' => ?_⟩)
          obtain ⟨Tc0, σP0, k0, hcP0, _, _, hcr_i⟩ := hsync.vp_cache_root P he_pos
          rw [(hcr_i hcr_n).symm.trans hvpP_s] at hcP0
          exact hsync.cache_some_mono _ t' hge_tH (by omega) ⟨Tc0, (esL.g.st P).root, k0, hcP0⟩ Tc σP k hct'
        · run_simp [hset, hout_eq]
          refine LeComp.pure (Or.inr ⟨rfl, rfl,
            ⟨hsync.core.afterCorr P hsync.core.vp_rel hsync.core.cache_rel hsync.core.fTable_lt hsync.core.table_top hsync.core.sp_b,
              hsync.cache_zero, hsync.cache_lt_max, hsync.vp_cache_root, hsync.vp_zero_root,
              hsync.zero_some_lt_tH,
              fun e0 he0 Tc σs k hc => postLeak_afterCorr_of_true P (hsync.cache_some_pl e0 he0 Tc σs k hc),
              hsync.cache_some_mono,
              fun eC σC hcr' => let ⟨hpl0, heC, hgt⟩ := hsync.corrRoot_bound eC σC hcr'
                ⟨postLeak_afterCorr_of_true P hpl0, heC, hgt⟩,
              fun Q hQ_max hcond => by
                dsimp only at hQ_max hcond ⊢
                rcases hcond with hpl_f | hcr_vp
                · have hpl0_f : postLeak tL esL.g = false := by
                    cases hpl0 : postLeak tL esL.g
                    · rfl
                    · rw [postLeak_afterCorr_of_true P hpl0] at hpl_f; cases hpl_f
                  exact hsync.root_max_of_none Q hQ_max (Or.inl hpl0_f)
                · exact hsync.root_max_of_none Q hQ_max (Or.inr hcr_vp)⟩⟩)
      | none =>
        by_cases hcond_q : (!postLeak tL esL.g && esP.h.corrRoot.isNone &&
            !(esL.g.epoch P < healEpoch tL) && (esL.g.epoch P == max (esL.g.epoch .A) (esL.g.epoch .B))) = true
        · run_simp [hcond_q, simulateQ_pImpl_liftPBucketAuth_local, simulateQ_pImpl_corrQuery, run_corrImpl]
          have hge_tH : healEpoch tL ≤ esL.g.epoch P := by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond_q; exact Nat.le_of_not_lt (of_decide_eq_false hcond_q.1.2)
          have hmax : esL.g.epoch P = max (esL.g.epoch .A) (esL.g.epoch .B) := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond_q; exact hcond_q.2
          obtain ⟨_, _, hroot_sp⟩ := SyncMainTop.max_unres Δcka qep tL hsync hmax hres
          rcases sp with ⟨σ_sp, b_sp, corr_sp, prng_sp, prf_sp, table_sp⟩
          dsimp only at hroot_sp; subst σ_sp
          cases prf_sp
          · run_simp [hout_eq]
            exact LeComp.pure (Or.inr ⟨rfl, rfl, syncMainTop_afterCorr_set_corrRoot Δcka qep tL hsync P _
              hsync.core.sp_b hsync.core.table_top (postLeak_true_of_afterCorr_ge_tH tL P (hmax ▸ hge_tH))
              fun t' ht' Tc σP k hct' => by
                rw [SyncMainTop.cacheP_none Δcka qep tL hsync (hsync.cache_lt_max t' (hmax ▸ ht'))] at hct'; cases hct'⟩)
          · run_simp
            exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · run_simp [hcond_q]
          exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl

end TopSteps

/-! ### 6. Public Hop 2c Theorems (`ForgedHdr` & `Main`) -/

theorem prng_branch_true_redPRNGAuthBucketHybridForgedHdr_top_le_local_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (_htH : healEpoch tL ≤ qep + 1)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true
        (redPRNGAuthBucketHybridForgedHdr cka prng fs lam Δcka qep tL (qep + 1) A)] {true} ≤
      𝒟[localAuthBucketForgedHdr cka prng fs lam Δcka qep tL A] {true} := by
  refine prng_branch_true_bucketChoice_top_le_local cka prng fs Δcka qep tL true lam A
    fun kc σP σL kL hP0 sp0 hL0 hσ_rel hsp_σ hcr0 _ hb0 hcP0 hcL0 hft0 htop0 =>
    runPBucketGen_le_local cka prng fs Δcka qep tL true (DeadForged tL)
      (fun stP sp stL => stP.2 = stL.2 ∧ (stP.1.g.win = false → stP.2 = none) ∧
        SyncForgedTop Δcka qep tL stP.1 sp stL.1)
      (authOutBucket_eq_false_of_deadForged Δcka tL)
      (stepPForgedTop_dead cka prng fs Δcka qep tL)
      (fun _ _ _ ⟨hw, _, hs⟩ => ⟨hw, hs.core.abortP, hs.core.abortL, hs.core.g_eq⟩)
      (fun q _ _ _ ⟨hw, hwn, hs⟩ f g hfg => leComp_stepPForgedTop cka prng fs Δcka qep tL q hw hwn hs f g
        fun x y h => hfg x y (h.imp_right fun ⟨hu, hw', hwn', hs'⟩ => ⟨hu, hw', hwn', hs'⟩))
      A ⟨rfl, (fun _ => rfl), ⟨SyncCoreTop.init hσ_rel hcr0 hb0 hcP0 hcL0 hft0 htop0,
        hcr0, rfl, (fun _ h => by cases h),
        (fun P _ => by cases P <;> exact hsp_σ.symm),
        (fun _ _ _ hc => by dsimp only at hc; rw [hcL0] at hc; cases hc)⟩⟩

theorem prng_branch_true_redPRNGAuthBucketHybridMain_top_le_local_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (_htH : healEpoch tL ≤ qep + 1)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true
        (redPRNGAuthBucketHybridMain cka prng fs lam Δcka qep tL (qep + 1) A)] {true} ≤
      𝒟[localAuthBucketMain cka prng fs lam Δcka qep tL A] {true} := by
  refine prng_branch_true_bucketChoice_top_le_local cka prng fs Δcka qep tL false lam A
    fun kc σP σL kL hP0 sp0 hL0 hσ_rel hsp_σ hcr0 hge0_none hb0 hcP0 hcL0 hft0 htop0 =>
    runPBucketGen_le_local cka prng fs Δcka qep tL false (fun st => st.1.abort = true)
      (fun stP sp stL => stP.2 = stL.2 ∧ SyncMainTop Δcka qep tL stP.1 sp stL.1)
      (fun st hab => by rcases st with ⟨es, w⟩; dsimp only at hab; cases w <;> simp [authOutBucket, hab])
      (fun q stP sp hab r hr =>
        (stepPBucketGen_state_eq_of_abort_or_win prng _ Δcka qep fs.maxSkip tL false q stP.1 stP.2 sp (Or.inl hab) r hr) ▸ hab)
      (fun _ _ _ ⟨hw, hs⟩ => ⟨hw, hs.core.abortP, hs.core.abortL, hs.core.g_eq⟩)
      (fun q _ _ _ ⟨hw, hs⟩ f g hfg => leComp_stepPMainTop cka prng fs Δcka qep tL q hw hs f g
        fun x y h => hfg x y (h.imp_right fun ⟨hu, hw', hs'⟩ => ⟨hu, hw', hs'⟩))
      A ⟨rfl, ⟨SyncCoreTop.init hσ_rel hcr0 hb0 hcP0 hcL0 hft0 htop0,
        (by dsimp only; rw [hcL0]), (fun _ _ => by dsimp only; rw [hcL0]),
        (fun _ h => by simp at h), (fun P Q _ _ => by cases P <;> cases Q <;> rfl),
        (fun P _ _ his => by
          have his_σP : σP.isSome = true := by cases P <;> exact his
          by_contra hnot_lt; rw [hge0_none (Nat.le_of_not_lt hnot_lt)] at his_σP; cases his_σP),
        (fun _ _ _ _ _ hc => by dsimp only at hc; rw [hcP0] at hc; cases hc),
        (fun _ _ _ _ ⟨_, _, _, hc0⟩ _ _ _ _ => by dsimp only at hc0; rw [hcP0] at hc0; cases hc0),
        (fun _ _ hcr => by dsimp only at hcr; rw [hcr0] at hcr; cases hcr),
        (fun P _ _ => by cases P <;> exact hsp_σ.symm)⟩⟩

end Hop2cProofs

end

end Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2c
