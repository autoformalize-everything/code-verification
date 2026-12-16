/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.FSAEAD.Lazy -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Reductions -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem12.Stage2Defs -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Engine
import Computational.Proofs.CryptoGames.SM.Theorem12.Lemma13
import Computational.Proofs.CryptoGames.SM.Theorem12.Lemma14

/-!
# Stage-2 Switch-Back Lemma 14 (`b = true` Coupling) (`SM/Theorem12/Stage2L14U.lean`)

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Proves `branch_redCKAPrivU_true_dEq_redPRNGPriv_true`: for `0 < t` and admissible `tL`,
`CKA.branch cka Δcka (healEpoch tL) true (redCKAPrivU ... tL t A)` is distributionally equal (`DEq`)
to `PRFPRNG.branch prng true (redPRNGPriv ... tL t A)`.-/

set_option autoImplicit false

open OracleComp OracleSpec ENNReal CryptoGames CryptoGames.Lazy

namespace CryptoGames.SM.Construction

namespace PrivL14U

open Engine PrivL14
open Function (update update_self update_of_ne)
open GameState (accept delete record)

set_option linter.unusedSectionVars false

section Internal

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

local notation "PS_L" => PartyState (Option Γ) T Sig SS RS
local notation "PS_R" => PartyState Γ T (Option Sig) SS RS
local notation "ES_L" => EState PS_L M (Header T × E) (CKAUState T I K)
local notation "ES_R" => EState PS_R M (Header T × E) (PRNGState T Sig K)
local notation "GS" => CKA.GameState Γ T
local notation "PG" => PRFPRNG.GameState Sig I K
local notation "SMS" => unifSpec + spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "Δ2" => 2 + Δcka
local notation "oC" t:arg => CKA.oracleImpl cka Δcka t
local notation "oP" => PRFPRNG.oracleImpl prng
local notation "HkU" mo:arg => hooksCKAU cka prng fs Δcka mo
local notation "HkP" mo:arg => hooksPRNG cka prng fs mo

abbrev m14 (tL : Option ℕ) (tStar : ℕ) : Mode := ⟨false, tL, tStar⟩
abbrev p14 (tL : Option ℕ) (tStar : ℕ) : Policy := ⟨false, tL, tStar⟩

set_option quotPrecheck false in
local notation "eL14" tL:arg tS:arg b:arg oa:arg s:arg =>
  evalEng (oC (healEpoch tL)) (HkU (m14 tL tS)) Δ2 qep fs.maxSkip
    (Config.priv tS) (p14 tL tS) b oa s

set_option quotPrecheck false in
local notation "eR14" tL:arg tS:arg b:arg oa:arg s:arg =>
  evalEng oP (HkP (m14 tL tS)) Δ2 qep fs.maxSkip
    (Config.priv tS) (p14 tL tS) b oa s

abbrev optRoot {Sig : Type} (tL : Option ℕ) (tStar t : ℕ) (σ : Sig) : Option Sig :=
  if decide (tStar ≤ t) || (tL.isSome && decide (t < healEpoch tL)) then some σ else none

abbrev prngPre {Sig I K : Type} (tL : Option ℕ) (t : ℕ) (σ : Sig)
    (ps : PRFPRNG.GameState Sig I K) : Prop :=
  ps.table = [] ∧ ps.prf = false ∧ ps.prng = false ∧
  ps.corr = (tL.isSome && decide (t < healEpoch tL)) ∧ ps.σ = σ

def projL (es : ES_L) : EState PS_L M (Header T × E) (CKAState T I) :=
  { g := es.g, h := es.h.1, abort := es.abort }

def patchES (tStar : ℕ) (esL : ES_L) (esR : ES_R) : ES_R :=
  { g := esR.g, abort := esR.abort
    h := { cache := fun e =>
      if e = tStar then
        match esR.h.cache e, esL.h.1.cache e with
        | some (Tc, σopt, _), some (_, Ik) =>
          some (Tc, σopt, (prng.up (esL.g.st (Party.senderOf tStar).other).root Ik).2)
        | x, _ => x
      else esR.h.cache e } }

def SyncU (tL : Option ℕ) (tStar : ℕ) (sL : ES_L × GS) (sR : ES_R × PG) : Prop :=
  Sync prng Δcka tL tStar (projL sL.1, sL.2)
    (patchES prng tStar sL.1 sR.1, { sR.2 with b := false }) ∧
  sR.2.b = true ∧
  (max (sL.1.g.epoch .A) (sL.1.g.epoch .B) < tStar → sR.2.table = [] ∧ sL.1.h.2 = none) ∧
  (∀ Tc σopt k, sR.1.h.cache tStar = some (Tc, σopt, k) → sL.1.h.2 = some k)

def startSendRes14 (t tStar : ℕ) (γv : Option Γ) (Tm : T) (Ik : I) (σ : Sig)
    (h : CKAUState T I K) (cs : GS) :
    ProbComp ((Option (Option Γ × T × Sig × SS) × CKAUState T I K) × GS) :=
  let p := prng.up σ Ik
  if t = tStar then
    ($ᵗ K : ProbComp K) >>= fun kU =>
      pure ((some (γv, Tm, p.1, fs.initSender kU),
        ({ cache := update h.1.cache t (some (Tm, Ik)) }, some kU)), cs)
  else
    pure ((some (γv, Tm, p.1, fs.initSender p.2),
      ({ cache := update h.1.cache t (some (Tm, Ik)) }, h.2)), cs)

def sendPost {Γv Sv HS OS : Type} (Δ : ℕ) (s₁ : Ctx Γv T Sv SS RS M E)
    (P : Party) (ep : ℕ) (m : M) (isChall : Bool)
    (es : EState (PartyState Γv T Sv SS RS) M (Header T × E) HS)
    (res : (Option (Γv × T × Sv × SS) × HS) × OS) :
    ProbComp (Option (Header T × E) ×
      (EState (PartyState Γv T Sv SS RS) M (Header T × E) HS × OS)) :=
  match res.1.1 with
  | none => pure (none, ({ es with h := res.1.2, abort := true }, res.2))
  | some (γ', T', σ', ss) =>
    let h : Header T := (ep + 1, some T')
    let fsOut := fs.send ss h m
    let st' : PartyState Γv T Sv SS RS := { es.g.st P with
      tcur := ep + 1, γ := γ', curCkaMsg := some T', root := σ', vS := some fsOut.1 }
    let rcd : Record M (Header T × E) := ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, (h, fsOut.2)⟩
    pure (some (h, fsOut.2), ({ es with g := s₁.record Δ P st' rcd isChall, h := res.1.2 }, res.2))

local notation "SyncU14" => SyncU prng Δcka

variable {cka} {prng} {fs} {lam} {Δcka} {qep}

theorem patchES_h_of_root (tStar : ℕ) (esL : ES_L) (esR : ES_R)
    (gL' : Ctx (Option Γ) T Sig SS RS M E) (gR' : Ctx Γ T (Option Sig) SS RS M E)
    (hroot : ∀ R, (gL'.st R).root = (esL.g.st R).root) :
    (patchES prng tStar { esL with g := gL' } { esR with g := gR' }).h =
      (patchES prng tStar esL esR).h := by
  dsimp only [patchES]; congr 1; funext e; by_cases het : e = tStar <;> simp [het, hroot]

section WithTL
variable {tL : Option ℕ} {tStar : ℕ}

theorem SyncU.privOutP_eq (b b' : Bool) {sL : ES_L × GS}
    {sR : ES_R × PG} (hs : SyncU14 tL tStar sL sR) :
    privOutP Δ2 (p14 tL tStar) b b' sL.1 = privOutP Δ2 (p14 tL tStar) b b' sR.1 := by
  simpa [privOutP, projL, patchES] using Sync.privOutP_eq prng Δcka tL tStar b b' hs.1

theorem SyncU.set_win {esL : ES_L} {cs : GS} {esR : ES_R} {ps : PG}
    (hs : SyncU14 tL tStar (esL, cs) (esR, ps)) :
    SyncU14 tL tStar ({ esL with g := { esL.g with win := true } }, cs)
      ({ esR with g := { esR.g with win := true } }, ps) :=
  ⟨hs.1.set_win, hs.2.1, hs.2.2.1, hs.2.2.2⟩

theorem sync_congr_cache_tStar
    {esL : EState PS_L M (Header T × E) (CKAState T I)} {cs : GS} {esR : ES_R} {ps : PG}
    {hR' : PRNGState T Sig K} (hs : Sync prng Δcka tL tStar (esL, cs) (esR, ps))
    (hne : ∀ e, e ≠ tStar → hR'.cache e = esR.h.cache e)
    (hnone : esR.h.cache tStar = none → hR'.cache tStar = none)
    (hnotsend : ∀ P t0, P.sendsIn (t0 + 1) = true →
      esL.g.epoch P = t0 + 1 → esL.g.epoch P.other = t0 → t0 + 1 ≠ tStar) :
    Sync prng Δcka tL tStar (esL, cs) ({ esR with h := hR' }, ps) := by
  rcases hs with ⟨habL, habR, he, hinv, hp, hcka, ⟨hpp1, hpp2⟩, hprng⟩
  refine ⟨habL, habR, he, hinv, hp, hcka, ⟨fun t' ht' => ?_, ?_⟩, hprng⟩
  · rcases hpp1 t' ht' with ⟨h1, h2⟩
    exact ⟨h1, if het : t' = tStar then het.symm ▸ hnone (het ▸ h2) else (hne t' het).trans h2⟩
  · rcases hpp2 with hleft | ⟨P, t0, Tc, Ik, hP, hepP, hepPo, hcL, ⟨hcR, hroot⟩, hcs⟩
    · exact Or.inl hleft
    · exact Or.inr ⟨P, t0, Tc, Ik, hP, hepP, hepPo, hcL,
        ⟨by rw [hne (t0 + 1) (hnotsend P t0 hP hepP hepPo)]; exact hcR, hroot⟩, hcs⟩

theorem runHM_lift_state2 {α : Type}
    {oimpl : QueryImpl (CKA.spec Γ CCoins T I) (StateT GS ProbComp)}
    (mx : CKA.AdversaryComp Γ CCoins T I α) (h : CKAUState T I K) (cs : GS) :
    runHM oimpl (StateT.lift mx : Engine.HM (CKA.spec Γ CCoins T I) (CKAUState T I K) α) h cs =
      (fun r => ((r.1.1, (r.1.2, h.2)), r.2)) <$>
        runHM oimpl (liftC mx) h.1 cs := by
  simp [runHM, liftC, StateT.run_lift, map_eq_bind_pure_comp]

theorem runHM_reveal_hooksCKAU {oimpl : QueryImpl (CKA.spec Γ CCoins T I) (StateT GS ProbComp)}
    (mo : Mode) (ctx : Ctx (Option Γ) T Sig SS RS M E) (P : Party) (vp : PS_L)
    (h : CKAUState T I K) (cs : GS) :
    runHM oimpl ((HkU mo).reveal ctx P vp) h cs =
      (fun r => ((r.1.1, (r.1.2, h.2)), r.2)) <$>
        runHM oimpl ((hooksCKA cka prng fs Δcka mo).reveal ctx P vp) h.1 cs := by
  dsimp only [hooksCKAU, hooksCKA]
  cases vp.γ with
  | some γ => simp [runHM_pure]
  | none =>
    rw [runHM_bind, runHM_bind, runHM_lift_state2, bind_map_left, map_bind]
    congr 1; funext ⟨⟨γ?, h1⟩, cs1⟩; cases γ? <;> simp [runHM_pure]

theorem runHM_commit_hooksCKAU {oimpl : QueryImpl (CKA.spec Γ CCoins T I) (StateT GS ProbComp)}
    (mo : Mode) (ctx : Ctx (Option Γ) T Sig SS RS M E) (P : Party) (old new : PS_L)
    (h : CKAUState T I K) (cs : GS) :
    runHM oimpl ((HkU mo).commit ctx P old new) h cs =
      (fun r => ((r.1.1, (r.1.2, h.2)), r.2)) <$>
        runHM oimpl ((hooksCKA cka prng fs Δcka mo).commit ctx P old new) h.1 cs := by
  dsimp only [hooksCKAU, hooksCKA]
  by_cases hc : (decide (old.tcur < new.tcur) && old.γ.isNone) = true
  · simp only [hc, ↓reduceIte]; rw [runHM_bind, runHM_bind, runHM_lift_state2, bind_map_left, map_bind]
    congr 1; funext ⟨⟨u, h1⟩, cs1⟩
    cases u with
    | none => simp [runHM_pure]
    | some _ =>
      dsimp only
      by_cases h2 : mo.tH + Δcka ≤ new.tcur
      · simp only [h2, ↓reduceIte]; rw [runHM_bind, runHM_bind, runHM_lift_state2, bind_map_left, map_bind]
        congr 1; funext ⟨⟨γ?, h1'⟩, cs2⟩; cases γ? <;> simp [runHM_pure]
      · simp [h2, runHM_pure]
  · simp [hc, runHM_pure]

theorem runEM_corrE_syncU (P : Party) {sL : ES_L × GS}
    {sR : ES_R × PG} (hs : SyncU14 tL tStar sL sR)
    (hvg : lastLeakGuessAdmissible Δ2 tL tStar = true) :
    ∃ ans sL' sR',
      runEM (oC (healEpoch tL)) (corrE (HkU (m14 tL tStar)) (p14 tL tStar) P) sL =
        pure (ans, sL') ∧
      runEM oP (corrE (HkP (m14 tL tStar)) (p14 tL tStar) P) sR = pure (ans, sR') ∧
      (SyncU14 tL tStar sL' sR' ∨ (Doom tL sL'.1 ∧ Doom tL sR'.1)) := by
  rcases sL with ⟨esL, cs⟩; rcases sR with ⟨esR, ps⟩
  rcases hs with ⟨hs14, hb, hpre, hcache⟩; dsimp only at hs14 hb hpre hcache
  have habL : esL.abort = false := hs14.1; have habR : esR.abort = false := hs14.2.1
  have he : eraseSt esL.g = eraseSt esR.g := hs14.2.2.1
  unfold corrE
  rw [runEM_bind, runEM_get, pure_bind, runEM_bind, runEM_get, pure_bind]; dsimp only
  rw [habL, habR, ← eraseSt_win he, ← eraseSt_corrAllowed he P]
  by_cases hguard : (esL.g.win || !esL.g.corrAllowed P) = true
  · simp only [Bool.false_or, hguard, ↓reduceIte, runEM_pure]
    exact ⟨none, (esL, cs), (esR, ps), rfl, rfl, Or.inl ⟨hs14, hb, hpre, hcache⟩⟩
  · simp only [Bool.false_or, hguard, Bool.false_eq_true, ↓reduceIte]
    have he_ac := eraseSt_afterCorr he P
    rw [← eraseSt_leakDoom he he_ac (p14 tL tStar), ← eraseSt_corrDoom he (p14 tL tStar) P]
    by_cases hdoom : (Policy.leakDoom (p14 tL tStar) esL.g (esL.g.afterCorr P) ||
        Policy.corrDoom (p14 tL tStar) esL.g P) = true
    · simp only [hdoom, ↓reduceIte, runEM_abort_pure]
      exact ⟨none, ({ esL with abort := true }, cs), ({ esR with abort := true }, ps),
        rfl, rfl, Or.inr ⟨Or.inl rfl, Or.inl rfl⟩⟩
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte]
      have hdoom' := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hdoom)
      rcases runHM_reveal_sync cka prng fs Δcka tL tStar P (projL esL) cs
        (patchES prng tStar esL esR) { ps with b := false } hs14 hvg hdoom'.1 hdoom'.2 with
        ⟨hrevL, hrevR⟩
      have hrevLU :
          runHM (oC (healEpoch tL)) ((HkU (m14 tL tStar)).reveal esL.g P (esL.g.st P))
            esL.h cs = pure ((some (realParty (esR.g.st P) (esR.g.st P).γ (esL.g.st P).root
              (esR.g.st P).vS (esR.g.st P).vR), esL.h), cs) := by
        rcases hs14.2.2.2.2.1 P with ⟨_, _, _, _, hvS, hvR, _⟩
        dsimp only [projL, patchES] at hvS hvR hrevL
        rw [runHM_reveal_hooksCKAU, hrevL, map_pure, Prod.mk.eta, hvS, hvR]
      have hrevRU :
          runHM oP ((HkP (m14 tL tStar)).reveal esR.g P (esR.g.st P)) esR.h ps =
            pure ((some (realParty (esR.g.st P) (esR.g.st P).γ (esL.g.st P).root
              (esR.g.st P).vS (esR.g.st P).vR), esR.h), ps) := by
        have hrootSome : (esR.g.st P).root = some (esL.g.st P).root := by
          dsimp only [hooksPRNG, projL, patchES] at hrevR
          cases hr : (esR.g.st P).root with
          | none => simp [hr, runHM_pure] at hrevR
          | some σ =>
            simp only [hr, runHM_pure] at hrevR
            injection hrevR with h1; rcases Prod.mk.inj (Prod.mk.inj h1).1 with ⟨h3, _⟩
            injection h3 with h4; simpa [realParty] using congrArg PartyState.root h4
        dsimp only [hooksPRNG]; simp [hrootSome, runHM_pure]
      rw [runEM_bind, runEM_liftH, hrevLU, map_pure, pure_bind]; dsimp only; rw [runEM_modify_pure]
      rw [runEM_bind, runEM_liftH, hrevRU, map_pure, pure_bind]; dsimp only; rw [runEM_modify_pure]
      rcases hs14 with ⟨_, _, _, hinv, hp, hcka, hpp, hprng⟩
      exact ⟨_, _, _, rfl, rfl,
        Or.inl ⟨⟨habL, habR, he_ac, hinv.afterCorr, hp, hcka, hpp, hprng⟩, hb, hpre, hcache⟩⟩

theorem runHM_vRecv_syncU (P : Party) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) {esL : ES_L} {cs : GS} {esR : ES_R} {ps : PG}
    (hs : SyncU14 tL tStar (esL, cs) (esR, ps)) :
    (runHM (oC (healEpoch tL)) (vRecv (HkU (m14 tL tStar)) esL.g P (esL.g.st P) c rec)
        esL.h cs = pure ((some none, esL.h), cs) ∧
      runHM oP (vRecv (HkP (m14 tL tStar)) esR.g P (esR.g.st P) c rec)
        esR.h ps = pure ((some none, esR.h), ps)) ∨
    ∃ st'L st'R i m,
      runHM (oC (healEpoch tL)) (vRecv (HkU (m14 tL tStar)) esL.g P (esL.g.st P) c rec)
        esL.h cs = pure ((some (some (st'L, c.1.1, i, m)), esL.h), cs) ∧
      runHM oP (vRecv (HkP (m14 tL tStar)) esR.g P (esR.g.st P) c rec)
        esR.h ps = pure ((some (some (st'R, c.1.1, i, m)), esR.h), ps) ∧
      RecvStep cka Δcka tL tStar (projL esL) (patchES prng tStar esL esR) cs P c.1.1 st'L st'R := by
  rcases hs with ⟨⟨_, _, _, _, hp, _, hpp, _⟩, _, _, hcache⟩
  dsimp only [projL, patchES] at hp hcache
  rcases hp P with ⟨hidL, hidR, htcurL, htcurR, hvS, hvR, hTcur, hγ, hroot⟩
  unfold vRecv; dsimp only; rw [hidL, hidR, htcurL, htcurR]
  by_cases hbad : (P.sendsIn c.1.1 || decide (esL.g.epoch P + 1 < c.1.1)) = true
  · left; simp [hbad, runHM_pure]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    have hbad' : P.sendsIn c.1.1 = false ∧ c.1.1 ≤ esL.g.epoch P + 1 := by
      rcases Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hbad) with ⟨h1, h2⟩
      exact ⟨h1, by have := of_decide_eq_false h2; omega⟩
    by_cases hstep : c.1.1 = esL.g.epoch P + 1
    · simp only [hstep, ↓reduceIte]
      cases hTn : c.1.2 with
      | none => left; simp [runHM_pure]
      | some Tn =>
        have hsends : P.sendsIn (esL.g.epoch P + 1) = false := hstep ▸ hbad'.1
        rcases hpp.recv_step P with ⟨hcL, hcR⟩ | ⟨_, hepO, Tc, Ik, hcL, ⟨hcR, hrootO⟩, hcsO⟩
        · dsimp only [projL, patchES] at hcL hcR
          have hcR' : esR.h.cache (esL.g.epoch P + 1) = none := by
            by_cases het : esL.g.epoch P + 1 = tStar
            · simp only [het, ↓reduceIte] at hcR
              rcases hx : esR.h.cache tStar with _ | ⟨_, _, _⟩
              · simpa [het] using hx
              · rw [het] at hcL; simp [hx, hcL] at hcR
            · simpa [het] using hcR
          left; dsimp only [hooksCKAU, hooksPRNG]
          simp [runHM_bind, runHM_get, hcL, hcR', runHM_pure]
        · dsimp only [projL, patchES] at hcL hcR hepO hrootO
          have hexR : ∃ kEpoch,
              esR.h.cache (esL.g.epoch P + 1) =
                some (Tc, optRoot tL tStar (esL.g.epoch P + 1) (prng.up (esL.g.st P).root Ik).1, kEpoch) ∧
              (esL.g.epoch P + 1 = tStar → esL.h.2 = some kEpoch) ∧
              (esL.g.epoch P + 1 ≠ tStar → kEpoch = (prng.up (esL.g.st P).root Ik).2) := by
            by_cases het : esL.g.epoch P + 1 = tStar
            · simp only [het, ↓reduceIte] at hcR; rw [het] at hcL
              rcases hx : esR.h.cache tStar with _ | ⟨Tc', σopt', k'⟩
              · simp [hx] at hcR
              · simp only [hx, hcL] at hcR; injection hcR with hval
                rcases Prod.mk.inj hval with ⟨rfl, hval2⟩; rcases Prod.mk.inj hval2 with ⟨rfl, _⟩
                exact ⟨k', by simp [het, hx], fun _ => hcache Tc' _ k' hx, fun h => absurd het h⟩
            · simp only [het, ↓reduceIte] at hcR
              exact ⟨_, hcR, fun h => absurd h het, fun _ => rfl⟩
          rcases hexR with ⟨kEpoch, hcR', hkEq, hkNe⟩
          by_cases hTc : Tc = Tn
          · subst hTc
            have hsrL : runHM (oC (healEpoch tL))
                ((HkU ⟨false, tL, tStar⟩).startRecv esL.g P (esL.g.epoch P + 1)
                  (esL.g.st P).γ (esL.g.st P).root Tc) esL.h cs =
                pure ((some (some ((esL.g.st P).γ.map fun γ => (cka.receive γ Tc).1,
                  (prng.up (esL.g.st P).root Ik).1, fs.initReceiver kEpoch)), esL.h), cs) := by
              dsimp only [hooksCKAU]; rw [runHM_bind, runHM_get, pure_bind]; simp only [hcL, ↓reduceIte]
              by_cases het : esL.g.epoch P + 1 = tStar
              · simp [het, hkEq het, runHM_pure]
              · simp [het, hkNe het, runHM_pure]
            rw [runHM_bind, hsrL, pure_bind]; dsimp only [hooksCKAU, hooksPRNG]
            simp only [runHM_bind, runHM_get, pure_bind, hcR', ↓reduceIte,
              runHM_pure, update_self]
            cases hfs : fs.receive (fs.initReceiver kEpoch) c.1 c.2 with
            | none => left; simp [runHM_pure]
            | some res =>
              rcases res with ⟨v', i, m⟩; right
              refine ⟨_, _, i, m, by rw [runHM_pure], by rw [runHM_pure], Or.inr ?_⟩
              refine ⟨rfl, hsends, rfl, rfl, rfl, rfl, hvS, by rw [hvR], hTcur, ?_, rfl,
                hepO, hrootO, Tc, rfl, hcsO⟩
              dsimp only [projL, patchES]
              cases hγ' : (esL.g.st P).γ with
              | none => rfl
              | some γ0 =>
                rw [hγ] at hγ'; split at hγ'
                · simp [Option.some.inj hγ'.symm]
                · contradiction
          · left; dsimp only [hooksCKAU, hooksPRNG]
            simp [runHM_bind, runHM_get, hcL, hcR', hTc, runHM_pure]
    · have hle : c.1.1 ≤ esL.g.epoch P := by omega
      simp only [hstep, ↓reduceIte, pure_bind]; rw [hvR]
      cases hvRt : (esR.g.st P).vR c.1.1 with
      | none => left; simp [runHM_pure]
      | some v =>
        dsimp only [hooksCKAU, hooksPRNG]
        rw [runHM_bind, runHM_pure, pure_bind, runHM_bind, runHM_pure, pure_bind]; dsimp only
        cases hfs : fs.receive v c.1 c.2 with
        | none => left; simp [runHM_pure]
        | some res =>
          rcases res with ⟨v', i, m⟩; right
          refine ⟨_, _, i, m, by rw [runHM_pure], by rw [runHM_pure], Or.inl ?_⟩
          exact ⟨hle, htcurL, rfl, rfl, hidL, hidR, htcurL, htcurR, hvS, rfl, hTcur, hγ, hroot⟩

theorem runEM_commitE_syncU (P : Party) (pos : Pos)
    (st'L : PS_L) (st'R : PS_R) {esL : ES_L} {cs : GS} {esR : ES_R} {ps : PG}
    (hs : SyncU14 tL tStar (esL, cs) (esR, ps))
    (hr : RecvStep cka Δcka tL tStar (projL esL) (patchES prng tStar esL esR) cs P pos.epoch st'L st'R) :
    ∃ s₁L s₁R cs',
      runEM (oC (healEpoch tL)) (commitE (HkU (m14 tL tStar)) esL.g P (esL.g.st P) st'L pos)
        (esL, cs) = pure (some s₁L, (esL, cs')) ∧
      runEM oP (commitE (HkP (m14 tL tStar)) esR.g P (esR.g.st P) st'R pos)
        (esR, ps) = pure (some s₁R, (esR, ps)) ∧
      SyncU14 tL tStar ({ esL with g := s₁L }, cs') ({ esR with g := s₁R }, ps) := by
  rcases hs with ⟨hs14, hb, hpre, hcache⟩; dsimp only at hs14 hb hpre hcache
  rcases runEM_commitE_sync cka prng fs Δcka tL tStar P pos st'L st'R
    (projL esL) cs (patchES prng tStar esL esR) { ps with b := false } hs14 hr with
    ⟨s₁L, s₁R, cs', hcommL14, hcommR14, hs14'⟩
  have hdet0 : ∃ opt cs1,
      runHM (oC (healEpoch tL)) ((hooksCKA cka prng fs Δcka (m14 tL tStar)).commit
          (esL.g.accept P st'L pos) P (esL.g.st P) st'L) esL.h.1 cs = pure ((opt, esL.h.1), cs1) := by
    dsimp only [hooksCKA]
    by_cases hc : (decide ((esL.g.st P).tcur < st'L.tcur) && (esL.g.st P).γ.isNone) = true
    · simp only [hc, ↓reduceIte]; rw [runHM_bind, runHM_liftC_receive]
      split
      · exact ⟨_, _, by rw [pure_bind, runHM_pure]⟩
      · cases cs.lastMsg with
        | none => exact ⟨_, _, by rw [pure_bind, runHM_pure]⟩
        | some Tc =>
          rw [pure_bind]; dsimp only
          by_cases h2 : (m14 tL tStar).tH + Δcka ≤ st'L.tcur
          · simp only [h2, ↓reduceIte]; rw [runHM_bind, runHM_liftC_corr, pure_bind]
            split <;> exact ⟨_, _, by rw [runHM_pure]⟩
          · exact ⟨_, _, by simp only [h2, ↓reduceIte]; rw [runHM_pure]⟩
    · exact ⟨_, _, by simp only [hc, Bool.false_eq_true, ↓reduceIte]; rw [runHM_pure]⟩
  rcases hdet0 with ⟨opt, cs1, hdet0⟩
  unfold commitE at hcommL14; dsimp only [projL] at hcommL14
  rw [runEM_bind, runEM_liftH, hdet0, map_pure, pure_bind] at hcommL14
  rcases opt with _ | new'
  · rw [runEM_abort_pure] at hcommL14; simp at hcommL14
  simp only [runEM_pure] at hcommL14; injection hcommL14 with hpair
  rcases Prod.mk.inj hpair with ⟨hs1, hcs1⟩
  cases congrArg Prod.snd hcs1
  have hs1L_form : s₁L = { esL.g.accept P st'L pos with st := update (esL.g.accept P st'L pos).st P new' } :=
    Option.some.inj hs1.symm
  have hcommLU : runEM (oC (healEpoch tL))
      (commitE (HkU (m14 tL tStar)) esL.g P (esL.g.st P) st'L pos) (esL, cs) =
      pure (some s₁L, (esL, cs')) := by
    unfold commitE; rw [runEM_bind, runEM_liftH, runHM_commit_hooksCKAU]; dsimp only; rw [hdet0]
    rcases esL with ⟨gL, ⟨h1, h2⟩, abL⟩; simp [hs1L_form, runEM_pure]
  have hcommRU : runEM oP
      (commitE (HkP (m14 tL tStar)) esR.g P (esR.g.st P) st'R pos) (esR, ps) =
      pure (some s₁R, (esR, ps)) := by
    have hs1R : s₁R = esR.g.accept P st'R pos := by
      unfold commitE hooksPRNG at hcommR14; dsimp only [patchES] at hcommR14
      simp only [runEM_bind, runEM_liftH, runHM_pure, map_pure, pure_bind, runEM_pure,
        accept_update_st] at hcommR14
      injection hcommR14 with hpair; exact Option.some.inj (Prod.mk.inj hpair).1.symm
    subst hs1R; unfold commitE hooksPRNG
    simp [runEM_bind, runEM_liftH, runHM_pure, runEM_pure, accept_update_st]
  have hep_acc : s₁L.epoch = (esL.g.accept P st'L pos).epoch := by rw [hs1L_form]
  refine ⟨s₁L, s₁R, cs', hcommLU, hcommRU, ?_, hb, ?_, hcache⟩
  · rcases hr with ⟨hle, hst_tcur, hst_root, _, _⟩ |
      ⟨ht_step, _, _, _, _, _, _, _, _, _, _, hepO, _, _, _, _⟩
    · dsimp only [projL] at hle hst_tcur hst_root
      have hnotlt : ¬((esL.g.st P).tcur < st'L.tcur) := by
        have := (hs14.2.2.2.2.1 P).2.2.1; dsimp only [projL] at this; omega
      have hnew_eq : new' = st'L := by
        dsimp only [hooksCKA] at hdet0
        simp only [hnotlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          runHM_pure] at hdet0
        injection hdet0 with h1; exact Option.some.inj (Prod.mk.inj (Prod.mk.inj h1).1).1.symm
      have hs1L_eq : s₁L = esL.g.accept P st'L pos := by rw [hs1L_form, hnew_eq, accept_update_st]
      have hpatch_eq := patchES_h_of_root (prng := prng) tStar esL esR s₁L s₁R fun R => by
        rw [hs1L_eq]; by_cases hRP : R = P <;> simp [SM.GameState.accept, SM.GameState.delete, hRP, hst_root]
      dsimp only [projL] at hs14' ⊢
      change Sync prng Δcka tL tStar ({ g := s₁L, h := esL.h.1, abort := esL.abort }, cs')
        ({ g := s₁R, h := (patchES prng tStar { esL with g := s₁L } { esR with g := s₁R }).h,
           abort := esR.abort }, { ps with b := false })
      rw [hpatch_eq]; exact hs14'
    · have hep_both : ∀ R, s₁L.epoch R = esL.g.epoch P + 1 := fun R => by
        rw [hep_acc]; simp only [SM.GameState.accept, SM.GameState.delete]
        dsimp only [projL] at ht_step hepO
        by_cases hRP : R = P
        · rw [hRP]; simp [update_self, ht_step]
        · have hRo : R = P.other := by cases P <;> cases R <;> simp at hRP ⊢
          rw [hRo]; simp [update_of_ne (Party.other_ne P), hepO]
      exact sync_congr_cache_tStar
        (esL := { g := s₁L, h := esL.h.1, abort := esL.abort })
        (esR := { g := s₁R, h := (patchES prng tStar esL esR).h, abort := esR.abort })
        (hR' := (patchES prng tStar { esL with g := s₁L } { esR with g := s₁R }).h) hs14'
        (fun e he => by simp [patchES, he])
        (fun hnone => by
          dsimp only [patchES] at hnone ⊢; simp only [↓reduceIte] at hnone ⊢
          rcases hx : esR.h.cache tStar with _ | ⟨_, _, _⟩
          · rfl
          · cases hy : esL.h.1.cache tStar <;> simp [hx, hy] at hnone)
        (fun Q t0 _ h1 h2 => by rw [hep_both Q] at h1; rw [hep_both Q.other] at h2; omega)
  · intro hlt; dsimp only at hlt; apply hpre
    have hep_le : ∀ R, esL.g.epoch R ≤ s₁L.epoch R := fun R => by
      rw [hep_acc]; by_cases hRP : R = P <;> simp [SM.GameState.accept, SM.GameState.delete, hRP]
    have hA := hep_le .A; have hB := hep_le .B; omega

theorem runHM_rootPRNG_ne_tStar {t : ℕ} {Ik : I} {σ : Sig} {σv : Option Sig}
    (h : PRNGState T Sig K) (ps : PG) (hne : t ≠ tStar) (hb : ps.b = true)
    (hσv : tStar < t → σv = optRoot tL tStar (t - 1) σ)
    (ht0 : 0 < t → t - 1 < tStar → prngPre tL (t - 1) σ ps)
    (hz : t = 0 → ps.table = [] ∧ ps.prf = false ∧ ps.prng = false ∧ ps.corr = false ∧ ps.σ = σ)
    (hnotH : ¬(tL.isSome = true ∧ t = healEpoch tL)) :
    ∃ ps',
      runHM oP (rootPRNG prng (m14 tL tStar) t Ik σv) h ps =
        pure ((some (optRoot tL tStar t (prng.up σ Ik).1, (prng.up σ Ik).2), h), ps') ∧
      ps'.b = true ∧ (t < tStar → prngPre tL t (prng.up σ Ik).1 ps') := by
  unfold rootPRNG
  by_cases hgt : tStar < t
  · simp only [hgt, ↓reduceIte, hσv hgt, optRoot, decide_eq_true (by omega : tStar ≤ t - 1),
      decide_eq_true (by omega : tStar ≤ t), Bool.true_or, runHM_pure]
    exact ⟨ps, rfl, hb, fun hlt => absurd hlt (by omega)⟩
  · have hlt : t < tStar := by omega
    have hcond : ((m14 tL tStar).tL.isSome && decide (t = (m14 tL tStar).tH)) = false :=
      Bool.and_eq_false_imp.mpr fun h1 => decide_eq_false fun h2 => hnotH ⟨h1, h2⟩
    simp only [hgt, hne, ↓reduceIte, hcond, Bool.false_eq_true]
    have ⟨htbl, hprf, hprng, hσ⟩ : ps.table = [] ∧ ps.prf = false ∧ ps.prng = false ∧ ps.σ = σ := by
      by_cases hpos : 0 < t
      · rcases ht0 hpos (by omega) with ⟨a, b, c, _, d⟩; exact ⟨a, b, c, d⟩
      · rcases hz (by omega) with ⟨a, b, c, _, d⟩; exact ⟨a, b, c, d⟩
    have hnotle : decide (tStar ≤ t) = false := decide_eq_false (by omega)
    by_cases hltH : tL.isSome = true ∧ t < healEpoch tL
    · have hcond2 : ((m14 tL tStar).tL.isSome && decide (t < (m14 tL tStar).tH)) = true := by
        simp [Mode.tH, hltH.1, hltH.2]
      simp only [hcond2, ↓reduceIte]; rw [runHM_processCorr_some prng Ik h ps hprf, hσ]
      exact ⟨{ ps with σ := (prng.up σ Ik).1, corr := true }, by simp [optRoot, hnotle, hltH.1, hltH.2], hb,
        fun _ => ⟨htbl, hprf, hprng, by simp [hltH.1, hltH.2], rfl⟩⟩
    · have hfalse : (tL.isSome && decide (t < healEpoch tL)) = false :=
        Bool.and_eq_false_imp.mpr fun h1 => decide_eq_false fun h2 => hltH ⟨h1, h2⟩
      have hcond2 : ((m14 tL tStar).tL.isSome && decide (t < (m14 tL tStar).tH)) = false := hfalse
      simp only [hcond2, Bool.false_eq_true, ↓reduceIte]
      rw [runHM_bind, runHM_liftP_process_some prng Ik h ps hprf, pure_bind]; dsimp only
      rw [hσ, runHM_pure]
      refine ⟨{ ps with σ := (prng.up σ Ik).1, corr := ps.corr }, by simp [optRoot, hnotle, hfalse], hb,
        fun _ => ⟨htbl, hprf, hprng, ?_, rfl⟩⟩
      rw [hfalse]
      by_cases hpos : 0 < t
      · rw [(ht0 hpos (by omega)).2.2.2.1]
        cases htL : tL.isSome
        · rfl
        · exact Bool.true_and _ ▸ decide_eq_false (by
            have h1 : t ≠ healEpoch tL := fun h => hnotH ⟨htL, h⟩
            have h2 : ¬(t < healEpoch tL) := fun h => hltH ⟨htL, h⟩; omega)
      · exact (hz (by omega)).2.2.2.1

theorem runHM_rootPRNG_heal_lt {t : ℕ} {Ik : I} {σ : Sig} {σv : Option Sig}
    (h : PRNGState T Sig K) (ps : PG) (hlt : t < tStar) (htL : tL.isSome = true) (htH : t = healEpoch tL)
    (hps : ps.b = true ∧ ps.table = [] ∧ ps.prf = false ∧ ps.prng = false ∧ ps.σ = σ) :
    ∃ ps' : I → PG,
      runHM oP (rootPRNG prng (m14 tL tStar) t Ik σv) h ps =
        (fun Ir => ((some (optRoot tL tStar t (prng.up σ Ir).1, (prng.up σ Ir).2), h), ps' Ir)) <$>
          ($ᵗ I : ProbComp I) ∧
      (∀ Ir, (ps' Ir).b = true ∧ prngPre tL t (prng.up σ Ir).1 (ps' Ir)) := by
  rcases hps with ⟨hb, htbl, hprf, hprng, hσ⟩
  have hcond : ((m14 tL tStar).tL.isSome && decide (t = (m14 tL tStar).tH)) = true := by
    simp [Mode.tH, htL, htH]
  unfold rootPRNG; simp only [show ¬(tStar < t) by omega, show t ≠ tStar by omega, ↓reduceIte, hcond]
  rw [runHM_bind, runHM_liftP_process_none prng h ps hprf]
  have hnotle : decide (tStar ≤ t) = false := decide_eq_false (by omega)
  have hnotltH : decide (t < healEpoch tL) = false := decide_eq_false (by omega)
  refine ⟨fun Ir => { ps with σ := (prng.up σ Ir).1, corr := false }, ?_,
    fun Ir => by simp [prngPre, hb, htbl, hprf, hprng, hnotltH]⟩
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  exact bind_congr fun Ir => by simp [runHM_pure, hσ, optRoot, hnotle, hnotltH]

theorem runHM_rootPRNG_eq_tStar_notH {Ik : I} {σ : Sig} {σv : Option Sig}
    (h : PRNGState T Sig K) (ps : PG) (hnotH : ¬(tL.isSome = true ∧ tStar = healEpoch tL))
    (hps : ps.b = true ∧ ps.table = [] ∧ ps.prf = false ∧ ps.prng = false ∧
      ps.corr = false ∧ ps.σ = σ) :
    runHM oP (rootPRNG prng (m14 tL tStar) tStar Ik σv) h ps =
      (($ᵗ K : ProbComp K) >>= fun kU =>
        pure ((some (optRoot tL tStar tStar (prng.up σ Ik).1, kU), h),
          { ps with prf := true, table := [(Ik, kU)] })) := by
  rcases hps with ⟨hb, htbl, hprf, hprng, hcorr, hσ⟩
  have hcond : ((m14 tL tStar).tL.isSome && decide (tStar = (m14 tL tStar).tH)) = false :=
    Bool.and_eq_false_imp.mpr fun h1 => decide_eq_false fun h2 => hnotH ⟨h1, h2⟩
  have hchall : runHM oP (liftP (PRFPRNG.challPrfQuery Ik)) h ps =
      (($ᵗ K : ProbComp K) >>= fun kU =>
        pure ((some ((prng.up ps.σ Ik).1, kU), h), { ps with prf := true, table := [(Ik, kU)] })) := by
    simp [runHM, liftP, PRFPRNG.challPrfQuery, outerFull, PRFPRNG.oracleImpl,
      PRFPRNG.challPrfImpl, StateT.run_lift, simulateQ_query, hb, htbl, hcorr, hprng]
  unfold rootPRNG; simp only [lt_irrefl, ↓reduceIte, hcond, Bool.false_eq_true]
  rw [runHM_bind, hchall, bind_assoc]
  exact bind_congr fun kU => by rw [pure_bind]; dsimp only; rw [runHM_pure]; simp [hσ, optRoot]

theorem runHM_rootPRNG_eq_tStar_heal {Ik : I} {σ : Sig} {σv : Option Sig}
    (h : PRNGState T Sig K) (ps : PG) (htL : tL.isSome = true) (htH : tStar = healEpoch tL)
    (hps : ps.b = true ∧ ps.prf = false ∧ ps.σ = σ) :
    runHM oP (rootPRNG prng (m14 tL tStar) tStar Ik σv) h ps =
      (($ᵗ I : ProbComp I) >>= fun Ir => ($ᵗ K : ProbComp K) >>= fun kU =>
        pure ((some (optRoot tL tStar tStar (prng.up σ Ir).1, kU), h),
          { ps with σ := (prng.up σ Ir).1, corr := true, prng := true })) := by
  rcases hps with ⟨hb, hprf, hσ⟩
  have hcond : ((m14 tL tStar).tL.isSome && decide (tStar = (m14 tL tStar).tH)) = true := by
    simp [Mode.tH, htL, htH]
  have hchall : runHM oP (liftP (PRFPRNG.challPrngQuery none)) h ps =
      (($ᵗ I : ProbComp I) >>= fun Ir => ($ᵗ K : ProbComp K) >>= fun kU =>
        pure ((some kU, h), { ps with σ := (prng.up ps.σ Ir).1, corr := false, prng := true })) := by
    simp [runHM, liftP, PRFPRNG.challPrngQuery, outerFull, PRFPRNG.oracleImpl,
      PRFPRNG.challPrngImpl, PRFPRNG.samIfNec, StateT.run_lift, simulateQ_query, hb, hprf]
  unfold rootPRNG; simp only [lt_irrefl, ↓reduceIte, hcond]
  rw [runHM_bind, hchall]; simp only [bind_assoc]
  refine bind_congr fun Ir => bind_congr fun kU => ?_
  rw [pure_bind]; dsimp only
  rw [runHM_bind, runHM_liftP_corr prng h
    { ps with σ := (prng.up ps.σ Ir).1, corr := false, prng := true } hprf, pure_bind]
  dsimp only; rw [runHM_pure]; simp [hσ, optRoot]

theorem syncU_after_same_send (P : Party) (m : M) (isChall : Bool)
    {esL : ES_L} {cs : GS} {esR : ES_R} {ps : PG} (hs : SyncU14 tL tStar (esL, cs) (esR, ps)) :
    let h : Header T := (esL.g.epoch P, (esL.g.st P).curCkaMsg)
    let stcL : PS_L × (Header T × E) := match (esL.g.st P).vS with
      | none => (esL.g.st P, (h, default))
      | some v => let o := fs.send v h m; ({ esL.g.st P with vS := some o.1 }, (h, o.2))
    let stcR : PS_R × (Header T × E) := match (esR.g.st P).vS with
      | none => (esR.g.st P, (h, default))
      | some v => let o := fs.send v h m; ({ esR.g.st P with vS := some o.1 }, (h, o.2))
    let recL : Record M (Header T × E) := ⟨⟨P, esL.g.epoch P, esL.g.idx P + 1⟩, m, stcL.2⟩
    SyncU14 tL tStar
      ({ esL with g := esL.g.record Δ2 P stcL.1 recL isChall }, cs)
      ({ esR with g := esR.g.record Δ2 P stcR.1 recL isChall }, ps) := by
  intro h stcL stcR recL; rcases hs with ⟨hs14, hb, hpre, hcache⟩
  have hs14' := sync_after_same_send prng fs Δcka tL tStar P m isChall
    (projL esL) cs (patchES prng tStar esL esR) { ps with b := false } hs14
  have hvS : (esL.g.st P).vS = (esR.g.st P).vS := (hs14.2.2.2.2.1 P).2.2.2.2.1
  have hrootL : stcL.1.root = (esL.g.st P).root := by dsimp [stcL]; cases (esL.g.st P).vS <;> rfl
  have hpatch_eq := patchES_h_of_root (prng := prng) tStar esL esR
    (esL.g.record Δ2 P stcL.1 recL isChall) (esR.g.record Δ2 P stcR.1 recL isChall) fun Q => by
      by_cases hQP : Q = P <;> simp [SM.GameState.record, hQP, hrootL]
  refine ⟨?_, hb, hpre, hcache⟩
  dsimp only [projL] at hs14' ⊢
  change Sync prng Δcka tL tStar
    ({ g := esL.g.record Δ2 P stcL.1 recL isChall, h := esL.h.1, abort := esL.abort }, cs)
    ({ g := esR.g.record Δ2 P stcR.1 recL isChall,
       h := (patchES prng tStar { esL with g := esL.g.record Δ2 P stcL.1 recL isChall }
         { esR with g := esR.g.record Δ2 P stcR.1 recL isChall }).h,
       abort := esR.abort }, { ps with b := false })
  rw [hpatch_eq]; dsimp only [stcL, stcR, recL, h]; rw [← hvS]; exact hs14'

theorem syncU_after_new_send (P : Party) (m : M) (bad isChall : Bool)
    (coins : CCoins) (Ik : I) (kEpoch : K) (kOpt1 : Option K)
    {s₁L : Ctx (Option Γ) T Sig SS RS M E} {s₁R : Ctx Γ T (Option Sig) SS RS M E}
    {esL : ES_L} {cs : GS} {esR : ES_R} {ps : PG} (ps' : PG)
    (hs : SyncU14 tL tStar (esL, cs) (esR, ps))
    (hsends : P.sendsIn (esL.g.epoch P + 1) = true)
    (hepL : esL.g.epMgmt Δ2 qep P bad = some s₁L)
    (hepR : esR.g.epMgmt Δ2 qep P bad = some s₁R) (hb' : ps'.b = true)
    (hps' : esL.g.epoch P + 1 < tStar → prngPre tL (esL.g.epoch P + 1) (prng.up (esL.g.st P).root Ik).1 ps')
    (hkOpt_eq : esL.g.epoch P + 1 = tStar → kOpt1 = some kEpoch)
    (hkOpt_ne : esL.g.epoch P + 1 ≠ tStar → kOpt1 = esL.h.2)
    (hkEp_ne : esL.g.epoch P + 1 ≠ tStar → kEpoch = (prng.up (esL.g.st P).root Ik).2) :
    let ep := esL.g.epoch P
    let c_cka := cka.send (esR.g.st P).γ coins
    let p := prng.up (esL.g.st P).root Ik
    let γ'L : Option Γ :=
      if tL.isNone || decide (healEpoch tL + Δcka ≤ ep + 1) then some c_cka.1 else none
    let σ'R : Option Sig := optRoot tL tStar (ep + 1) p.1
    let h : Header T := (ep + 1, some c_cka.2.1)
    let fsOut := fs.send (fs.initSender kEpoch) h m
    let st'L : PS_L := { s₁L.st P with
      tcur := ep + 1, γ := γ'L, curCkaMsg := some c_cka.2.1, root := p.1, vS := some fsOut.1 }
    let st'R : PS_R := { s₁R.st P with
      tcur := ep + 1, γ := c_cka.1, curCkaMsg := some c_cka.2.1, root := σ'R, vS := some fsOut.1 }
    let recL : Record M (Header T × E) := ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, (h, fsOut.2)⟩
    let recR : Record M (Header T × E) := ⟨⟨P, s₁R.epoch P, s₁R.idx P + 1⟩, m, (h, fsOut.2)⟩
    let h'L : CKAUState T I K :=
      ({ cache := update esL.h.1.cache (ep + 1) (some (c_cka.2.1, Ik)) }, kOpt1)
    let h'R : PRNGState T Sig K :=
      { cache := update esR.h.cache (ep + 1) (some (c_cka.2.1, σ'R, kEpoch)) }
    let cs' : GS :=
      if tL.isNone || decide (healEpoch tL + Δcka ≤ ep) then cs
      else cs.afterSend P c_cka.1 c_cka.2.1
    SyncU14 tL tStar
      ({ esL with g := s₁L.record Δ2 P st'L recL isChall, h := h'L }, cs')
      ({ esR with g := s₁R.record Δ2 P st'R recR isChall, h := h'R }, ps') := by
  intro ep c_cka p γ'L σ'R h fsOut st'L st'R recL recR h'L h'R cs'
  rcases hs with ⟨⟨habL, habR, he, hinv, hp, hcka, hpp, hprng⟩, hb, hpre, hcache⟩
  dsimp only [projL, patchES] at habL habR he hinv hp hcka hprng hpre hcache
  rcases eraseSt_epMgmt_some he hepL with ⟨s₁R', hepR', he₁, hst₁L, hst₁R⟩
  rw [hepR] at hepR'; cases hepR'
  have hep₁L : s₁L.epoch = update esL.g.epoch P (ep + 1) := by rw [epMgmt_sendsIn_true hsends hepL]
  have hrec_eq : recR = recL := by dsimp [recL, recR]; rw [eraseSt_epoch he₁, eraseSt_idx he₁]
  have hrec_ep : recL.ct.1.1 = recL.pos.epoch := by dsimp [recL, h]; rw [hep₁L, update_self]
  rcases hpp.synced_of_sendsIn hsends with ⟨hAB, hrootAB⟩; dsimp only [projL] at hAB hrootAB
  have hep_other : esL.g.epoch P.other = ep := by cases P <;> dsimp [ep] <;> omega
  have hroot_other : (esL.g.st P.other).root = (esL.g.st P).root := by cases P <;> simp [Party.other, hrootAB]
  have hmax_new :
      max ((s₁L.record (2 + Δcka) P st'L recL isChall).epoch .A)
          ((s₁L.record (2 + Δcka) P st'L recL isChall).epoch .B) = ep + 1 := by
    simp only [SM.GameState.record, hep₁L]; cases P <;> simp [update, hAB, ep]
  have hcs'_unh : tL.isSome = true → ep < healEpoch tL + Δcka →
      cs' = cs.afterSend P c_cka.1 c_cka.2.1 := fun htL hunh => by
    cases tL with
    | none => simp at htL
    | some l => dsimp [cs']; simp [decide_eq_false (by omega : ¬(healEpoch (some l) + Δcka ≤ ep))]
  refine ⟨⟨habL, habR,
    hrec_eq ▸ eraseSt_record he₁ (2 + Δcka) P st'L st'R recL isChall,
    (hinv.epMgmt hepL).record hrec_ep, ?_, ?_, ?_, ?_⟩, hb', ?_, ?_⟩
  · intro Q; dsimp [projL, patchES]
    by_cases hQP : Q = P
    · subst hQP; simp only [SM.GameState.record, hep₁L, update_self]
      rcases hp Q with ⟨hidL, hidR, _, _, _, hvR, _, _, _⟩
      dsimp [st'L, st'R]; rw [hst₁L, hst₁R]; exact ⟨hidL, hidR, rfl, rfl, rfl, hvR, rfl, rfl, rfl⟩
    · simp only [SM.GameState.record, hep₁L, update_of_ne hQP, hst₁L, hst₁R]; exact hp Q
  · refine ⟨by dsimp [cs']; split <;> exact hcka.1, fun Q htL hQlt => ?_⟩
    simp only [projL, SM.GameState.record, hep₁L] at hQlt ⊢
    have hunh : ep < healEpoch tL + Δcka := by
      by_cases hQP : Q = P
      · subst hQP; simp only [update_self] at hQlt; omega
      · simp only [update_of_ne hQP] at hQlt
        have : esL.g.epoch Q = ep := by cases P <;> cases Q <;> dsimp [ep] <;> omega
        omega
    rw [hcs'_unh htL hunh]
    by_cases hQP : Q = P
    · subst hQP; simp only [CKA.GameState.afterSend, update_self, patchES]
      exact ⟨rfl, by rw [(hcka.2 Q htL hunh).2]⟩
    · simp only [CKA.GameState.afterSend, update_of_ne hQP, patchES, hst₁R] at hQlt ⊢
      exact hcka.2 Q htL hQlt
  · refine ⟨fun t' ht' => ?_, Or.inr ⟨P, ep, c_cka.2.1, Ik, hsends, ?_, ?_, ?_, ?_, ?_⟩⟩
    · dsimp only [projL] at ht' ⊢; rw [hmax_new] at ht'
      have hne : t' ≠ ep + 1 := by omega
      have hpp1 := hpp.1 t' (by dsimp [projL]; cases P <;> simp [hAB, ep] at ht' ⊢ <;> omega)
      dsimp only [projL, patchES] at hpp1; rcases hpp1 with ⟨hcL_t', hcR_t'⟩
      have hcL_new : h'L.1.cache t' = none := by dsimp [h'L]; rw [update_of_ne hne]; exact hcL_t'
      refine ⟨hcL_new, ?_⟩; dsimp only [patchES, h'R]; rw [update_of_ne hne]
      by_cases het : t' = tStar
      · subst het; simp only [↓reduceIte, hcL_t'] at hcR_t'; simp only [↓reduceIte, hcL_new]
        rcases hx : esR.h.cache t' with _ | ⟨_, _, _⟩ <;> simp [hx] at hcR_t' ⊢
      · simp only [het, ↓reduceIte] at hcR_t' ⊢; exact hcR_t'
    · simp [projL, SM.GameState.record, hep₁L]
    · simp [projL, SM.GameState.record, hep₁L, Party.other_ne, hep_other]
    · dsimp [projL, h'L]; rw [update_self]
    · dsimp [projL, patchES, h'R, h'L, st'L, p, σ'R, ep]
      refine ⟨?_, by simp [SM.GameState.record, update_self,
        update_of_ne (Party.other_ne P), hst₁L, hroot_other]⟩
      by_cases het : esL.g.epoch P + 1 = tStar
      · simp only [het, ↓reduceIte, update_self]
        rw [senderOf_eq_of_sendsIn (het ▸ hsends)]
        simp [SM.GameState.record, hst₁L, update_of_ne (Party.other_ne P), hroot_other]
      · simp [het, optRoot, update_self, hkEp_ne het, SM.GameState.record, hst₁L,
          update_of_ne (Party.other_ne P), hroot_other]
    · intro htL hunh; rw [hcs'_unh htL hunh]
      simp [CKA.GameState.afterSend, (hcka.2 P htL hunh).2, ep]
  · unfold PRNGRel; dsimp [projL, patchES]; simp only [hmax_new]; intro hlt
    rw [senderOf_eq_of_sendsIn hsends]; simp only [SM.GameState.record, update_self]
    rcases hps' hlt with ⟨_, hprf, hprng1, hcorr, hσ⟩; exact ⟨trivial, hprf, hprng1, hcorr, hσ⟩
  · intro hlt; dsimp [h'L] at hlt ⊢; rw [hmax_new] at hlt
    refine ⟨(hps' hlt).1, ?_⟩; rw [hkOpt_ne (by omega)]
    exact (hpre (by dsimp [ep] at hlt; cases P <;> simp [hAB] at hlt ⊢ <;> omega)).2
  · intro Tc0 σopt0 k0 hc; dsimp [h'L, h'R] at hc ⊢
    by_cases het : tStar = ep + 1
    · rw [het, update_self] at hc; injection hc with hval
      rcases Prod.mk.inj (Prod.mk.inj hval).2 with ⟨_, rfl⟩; exact hkOpt_eq het.symm
    · rw [update_of_ne het] at hc; rw [hkOpt_ne (Ne.symm het)]; exact hcache Tc0 σopt0 k0 hc

theorem runHM_hooksCKAU_some (ctx : Ctx (Option Γ) T Sig SS RS M E)
    (P : Party) (ep : ℕ) (γ : Γ) (σ : Sig) (rcoins : Option CCoins) (h : CKAUState T I K) (cs : GS) :
    runHM (oC (healEpoch tL)) ((HkU (m14 tL tStar)).startSend ctx P (ep + 1) (some γ) σ rcoins) h cs =
      (match rcoins with | some c => pure c | none => ($ᵗ CCoins : ProbComp CCoins)) >>= fun coins =>
        startSendRes14 prng fs (ep + 1) tStar (some (cka.send γ coins).1) (cka.send γ coins).2.1
          (cka.send γ coins).2.2 σ h cs := by
  dsimp only [hooksCKAU, startSendRes14]
  cases rcoins with
  | some coins =>
    by_cases het : ep + 1 = tStar <;>
      simp [het, cacheCU, runHM_bind, runHM_get, runHM_modify, runHM_sampleT, runHM_pure,
        map_eq_bind_pure_comp, bind_assoc]
  | none =>
    rw [runHM_bind, runHM_get, pure_bind]; dsimp only
    rw [runHM_bind, runHM_sampleT, bind_map_left]; refine bind_congr fun coins => ?_; dsimp only
    by_cases het : ep + 1 = tStar <;>
      simp [het, cacheCU, runHM_bind, runHM_modify, runHM_sampleT, runHM_pure,
        map_eq_bind_pure_comp, bind_assoc]

theorem runHM_hooksCKAU_none_tail (P : Party) (ep : ℕ) (γ' : Γ)
    (T' : T) (Ik : I) (σ : Sig) (h : CKAUState T I K) (cs : GS)
    (htL : tL.isNone = false) (hcsep : cs.epoch P = ep) :
    runHM (oC (healEpoch tL))
      (do
        cacheCU (ep + 1) (T', Ik)
        let p := prng.up σ Ik
        let (kEpoch, kOpt1) ←
          if ep + 1 = tStar then do let kU ← StateT.lift (sampleT K); pure (kU, some kU)
          else pure (p.2, h.2)
        modify fun s : CKAUState T I K => (s.1, kOpt1)
        if (m14 tL tStar).tH + Δcka ≤ ep + 1 then
          match ← StateT.lift (CKA.corrQuery P) with
          | none => return none
          | some γ0 => return some (some γ0, T', p.1, fs.initSender kEpoch)
        else return some (none, T', p.1, fs.initSender kEpoch) :
        Engine.HM (CKA.spec Γ CCoins T I) (CKAUState T I K) (Option (Option Γ × T × Sig × SS)))
      h (cs.afterSend P γ' T') =
      startSendRes14 prng fs (ep + 1) tStar
        (if tL.isNone || decide (healEpoch tL + Δcka ≤ ep + 1) then some γ' else none)
        T' Ik σ h (cs.afterSend P γ' T') := by
  have hcorr : ∀ (kEp : K) (kOpt1 : Option K),
      runHM (oC (healEpoch tL))
        (if (m14 tL tStar).tH + Δcka ≤ ep + 1 then
          StateT.lift (CKA.corrQuery P) >>= fun x =>
            match x with | none => pure none | some γ0 => pure (some (some γ0, T', (prng.up σ Ik).1, fs.initSender kEp))
         else pure (some (none, T', (prng.up σ Ik).1, fs.initSender kEp)))
        (({ cache := update h.1.cache (ep + 1) (some (T', Ik)) } : CKAState T I), kOpt1)
        (cs.afterSend P γ' T') =
      pure ((some (if tL.isNone || decide (healEpoch tL + Δcka ≤ ep + 1) then some γ' else none,
        T', (prng.up σ Ik).1, fs.initSender kEp),
        (({ cache := update h.1.cache (ep + 1) (some (T', Ik)) } : CKAState T I), kOpt1)),
        cs.afterSend P γ' T') := fun kEp kOpt1 => by
    by_cases hfin : healEpoch tL + Δcka ≤ ep + 1
    · have hfin' : (m14 tL tStar).tH + Δcka ≤ ep + 1 := hfin
      simp only [hfin', ↓reduceIte]
      rw [runHM_bind, runHM_lift_state2, runHM_liftC_corr, map_pure, pure_bind]
      simp [CKA.GameState.finished, CKA.GameState.afterSend, hcsep, hfin, runHM_pure]
    · have hfin' : ¬((m14 tL tStar).tH + Δcka ≤ ep + 1) := hfin
      simp [hfin', htL, hfin, runHM_pure]
  dsimp only [startSendRes14]; rw [runHM_bind]; simp only [cacheCU, runHM_modify, pure_bind]
  by_cases het : ep + 1 = tStar
  · simp only [het, ↓reduceIte]; rw [runHM_bind, runHM_sampleT, bind_map_left]
    refine bind_congr fun kU => ?_; simp only [pure_bind, runHM_bind, runHM_modify]
    simpa only [het] using hcorr kU (some kU)
  · simp only [het, ↓reduceIte, runHM_bind, pure_bind, runHM_modify]
    exact hcorr (prng.up σ Ik).2 h.2

theorem runHM_hooksPRNG_none (mo : Mode) (ctx : Ctx Γ T (Option Sig) SS RS M E)
    (P : Party) (t : ℕ) (γ : Γ) (σv : Option Sig) (h : PRNGState T Sig K) (ps : PG) :
    runHM oP ((HkP mo).startSend ctx P t γ σv none) h ps =
      ($ᵗ CCoins : ProbComp CCoins) >>= fun coins =>
        runHM oP ((HkP mo).startSend ctx P t γ σv (some coins)) h ps := by
  dsimp only [hooksPRNG]; rw [runHM_bind, runHM_sampleT, bind_map_left]
  exact bind_congr fun coins => by dsimp only; symm; rw [runHM_bind, runHM_pure, pure_bind]

theorem prng_pre_of_syncU_sendsIn {P : Party}
    {esL : ES_L} {cs : GS} {esR : ES_R} {ps : PG}
    (hs : SyncU14 tL tStar (esL, cs) (esR, ps))
    (hsends : P.sendsIn (esL.g.epoch P + 1) = true) :
    (esR.g.st P).root = optRoot tL tStar (esL.g.epoch P) (esL.g.st P).root ∧
    ps.b = true ∧
    (esL.g.epoch P < tStar → prngPre tL (esL.g.epoch P) (esL.g.st P).root ps) := by
  rcases hs with ⟨hs14, hb, hpre, _⟩
  rcases prng_pre_of_sync_sendsIn hs14 hsends with ⟨hroot_pre, hps_pre⟩
  dsimp only [projL, patchES] at hroot_pre hps_pre
  rcases hs14.2.2.2.2.2.2.1.synced_of_sendsIn hsends with ⟨hAB, _⟩; dsimp only [projL] at hAB
  refine ⟨hroot_pre, hb, fun hlt => ?_⟩
  rcases hps_pre hlt with ⟨_, hprf, hprng1, hcorr, hσ⟩
  exact ⟨(hpre (by cases P <;> simp [hAB] at hlt ⊢ <;> omega)).1, hprf, hprng1, hcorr, hσ⟩

theorem runEM_sendCore_eq_sendPost {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS Γv Sv HS : Type}
    (oimpl : QueryImpl tspec (StateT OS ProbComp))
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SS RS)
    (hfs : ∀ ctx P t ss h m pair, hk.fsSend ctx P t ss h m pair = pure (some (fs.send ss h m)))
    (Δ : ℕ) (s₁ : Ctx Γv T Sv SS RS M E) (P : Party) (m : M)
    (pair : Option (M × M)) (r : Option CCoins) (isChall : Bool)
    (es : EState (PartyState Γv T Sv SS RS) M (Header T × E) HS) (os : OS)
    (hst : s₁.st = es.g.st) (htcur : (es.g.st P).tcur = es.g.epoch P)
    (hsends : (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1) = true) :
    runEM oimpl (sendCore hk Δ s₁ P m pair r isChall) (es, os) =
      runHM oimpl (hk.startSend s₁ P (es.g.epoch P + 1) (es.g.st P).γ (es.g.st P).root r) es.h os >>=
        sendPost fs Δ s₁ P (es.g.epoch P) m isChall es := by
  rw [runEM_sendCore_sendsIn_true oimpl hk fs hfs Δ s₁ P m pair r isChall es os hsends]
  simp only [hst, htcur]
  exact bind_congr fun res => by rcases res with ⟨⟨_ | ⟨γ', T', σ', ss⟩, h'⟩, os'⟩ <;> simp [sendPost]

theorem sendCore_step_knownU {b : Bool} (P : Party) (m : M)
    (bad isChall : Bool) (coins : CCoins) (γ'L : Option Γ) (cs' : GS)
    {s₁L : Ctx (Option Γ) T Sig SS RS M E} {s₁R : Ctx Γ T (Option Sig) SS RS M E}
    {esL : ES_L} {cs : GS} {esR : ES_R} {ps : PG} {k : Option (Header T × E) → OracleComp SMS Bool}
    (hvg : lastLeakGuessAdmissible Δ2 tL tStar = true)
    (hs : SyncU14 tL tStar (esL, cs) (esR, ps))
    (hsends : P.sendsIn (esL.g.epoch P + 1) = true)
    (hepL : esL.g.epMgmt Δ2 qep P bad = some s₁L)
    (hepR : esR.g.epMgmt Δ2 qep P bad = some s₁R)
    (hst₁L : s₁L.st = esL.g.st) (hst₁R : s₁R.st = esR.g.st)
    (hnotH : ¬(tL.isSome = true ∧ esL.g.epoch P + 1 = healEpoch tL))
    (hγ'L : γ'L = (if tL.isNone || decide (healEpoch tL + Δcka ≤ esL.g.epoch P + 1)
      then some (cka.send (esR.g.st P).γ coins).1 else none))
    (hcs' : cs' = (if tL.isNone || decide (healEpoch tL + Δcka ≤ esL.g.epoch P) then cs
      else cs.afterSend P (cka.send (esR.g.st P).γ coins).1 (cka.send (esR.g.st P).γ coins).2.1))
    (ih : ∀ r sL' sR', SyncU14 tL tStar sL' sR' →
      DEq (eL14 tL tStar b (k r) sL') (eR14 tL tStar b (k r) sR')) :
    DEq (startSendRes14 prng fs (esL.g.epoch P + 1) tStar γ'L
            (cka.send (esR.g.st P).γ coins).2.1 (cka.send (esR.g.st P).γ coins).2.2
            (esL.g.st P).root esL.h cs' >>= fun x =>
          sendPost fs Δ2 s₁L P (esL.g.epoch P) m isChall esL x >>=
            fun r => eL14 tL tStar b (k r.1) r.2)
        (runHM oP ((HkP (m14 tL tStar)).startSend s₁R P (esL.g.epoch P + 1)
            (esR.g.st P).γ (esR.g.st P).root (some coins)) esR.h ps >>= fun x =>
          sendPost fs Δ2 s₁R P (esL.g.epoch P) m isChall esR x >>=
            fun r => eR14 tL tStar b (k r.1) r.2) := by
  subst hγ'L; subst hcs'
  set ep := esL.g.epoch P; set c := cka.send (esR.g.st P).γ coins
  set p := prng.up (esL.g.st P).root c.2.2
  conv => rhs; enter [1]; dsimp only [hooksPRNG]; rw [runHM_bind, runHM_pure, pure_bind]; dsimp only
  dsimp only [startSendRes14]
  rcases prng_pre_of_syncU_sendsIn hs hsends with ⟨hroot_pre, hb, hps_pre⟩
  by_cases het : ep + 1 = tStar
  · simp only [het, ↓reduceIte, bind_assoc, pure_bind]
    rcases hps_pre (by omega) with ⟨htbl, hprf, hprng1, hcorr, hσ⟩
    have hcorrF : ps.corr = false := by
      rw [hcorr]
      rcases validGuess_healed hvg with hnone | ⟨l, rfl, _, hvh⟩
      · simp [hnone]
      · have hneH : tStar ≠ healEpoch (some l) := fun h => hnotH ⟨rfl, het.trans h⟩
        simp only [Option.isSome_some, Bool.true_and, decide_eq_false_iff_not]; omega
    rw [runHM_bind, runHM_rootPRNG_eq_tStar_notH esR.h ps (fun h => hnotH ⟨h.1, het.trans h.2⟩)
      ⟨hb, htbl, hprf, hprng1, hcorrF, hσ⟩]
    simp only [bind_assoc, pure_bind, runHM_bind, runHM_modify, runHM_pure, sendPost]
    refine DEq.bind_right ($ᵗ K) fun kU => ?_
    have hsync' := syncU_after_new_send (cka := cka) (fs := fs) (qep := qep) P m bad isChall coins c.2.2 kU (some kU)
      { ps with prf := true, table := [(c.2.2, kU)] } hs hsends hepL hepR hb
      (fun hlt' => absurd hlt' (by omega)) (fun _ => rfl) (fun hne => absurd het hne) (fun hne => absurd het hne)
    dsimp only [ep, c, p] at het ⊢; simp only [het, hst₁L, hst₁R] at hsync' ⊢; exact ih _ _ _ hsync'
  · simp only [het, ↓reduceIte, pure_bind]
    rcases runHM_rootPRNG_ne_tStar (prng := prng) esR.h ps het hb (fun _ => hroot_pre) (fun _ => hps_pre) (by omega)
      hnotH (Ik := c.2.2) with ⟨ps', hroot_run, hb', hps'⟩
    rw [runHM_bind, hroot_run, pure_bind]; dsimp only
    rw [runHM_bind, runHM_modify, pure_bind, runHM_pure]; simp only [pure_bind, sendPost]
    have hsync' := syncU_after_new_send (cka := cka) (fs := fs) (qep := qep) P m bad isChall coins c.2.2 p.2 esL.h.2 ps'
      hs hsends hepL hepR hb' hps' (fun heq => absurd heq het) (fun _ => rfl) (fun _ => rfl)
    simp only [hst₁L, hst₁R] at hsync' ⊢; exact ih _ _ _ hsync'

theorem evalEng_sendCore_syncU {b : Bool} (P : Party) (m : M)
    (pair : Option (M × M)) (rcoins : Option CCoins) (isChall : Bool)
    {s₁L : Ctx (Option Γ) T Sig SS RS M E} {s₁R : Ctx Γ T (Option Sig) SS RS M E}
    {esL : ES_L} {cs : GS} {esR : ES_R} {ps : PG}
    {k : Option (Header T × E) → OracleComp SMS Bool}
    (hvg : lastLeakGuessAdmissible Δ2 tL tStar = true)
    (hs : SyncU14 tL tStar (esL, cs) (esR, ps))
    (hepL : esL.g.epMgmt Δ2 qep P rcoins.isSome = some s₁L)
    (hepR : esR.g.epMgmt Δ2 qep P rcoins.isSome = some s₁R)
    (hld : Policy.leakDoom (p14 tL tStar) esL.g s₁L = false)
    (ih : ∀ r sL' sR', SyncU14 tL tStar sL' sR' →
      DEq (eL14 tL tStar b (k r) sL') (eR14 tL tStar b (k r) sR')) :
    DEq (runEM (oC (healEpoch tL))
          (sendCore (HkU (m14 tL tStar)) Δ2 s₁L P m pair rcoins isChall) (esL, cs) >>=
          fun r => eL14 tL tStar b (k r.1) r.2)
        (runEM oP
          (sendCore (HkP (m14 tL tStar)) Δ2 s₁R P m pair rcoins isChall) (esR, ps) >>=
          fun r => eR14 tL tStar b (k r.1) r.2) := by
  have ⟨⟨habL, habR, he, hinv, hp, hcka, hpp, hprng⟩, hb, hpre, hcache⟩ := hs
  dsimp [projL, patchES] at habL habR he hinv hp hcka hprng
  rcases eraseSt_epMgmt_some he hepL with ⟨s₁R', hepR', he₁, hst₁L, hst₁R⟩
  rw [hepR] at hepR'; cases hepR'
  by_cases hmL : MissedTL tL s₁L
  · exact (evalEng_sendCore_of_missedTL _ _ Δ2 qep fs.maxSkip (Config.priv tStar)
      (p14 tL tStar) b s₁L P m pair rcoins isChall k (esL, cs) hmL).trans
      (evalEng_sendCore_of_missedTL _ _ Δ2 qep fs.maxSkip (Config.priv tStar)
        (p14 tL tStar) b s₁R P m pair rcoins isChall k (esR, ps) (eraseSt_missedTL he₁ hmL)).symm
  · rcases hp P with ⟨hidL, hidR, htcurL, htcurR, hvS, hvR, hTcur, hγ, hroot⟩
    set ep := esL.g.epoch P
    have hfsL : ∀ ctx P t ss h m pair, (HkU (m14 tL tStar)).fsSend ctx P t ss h m pair =
      pure (some (fs.send ss h m)) := fun _ _ _ _ _ _ _ => rfl
    have hfsR : ∀ ctx P t ss h m pair, (HkP (m14 tL tStar)).fsSend ctx P t ss h m pair =
      pure (some (fs.send ss h m)) := fun _ _ _ _ _ _ _ => rfl
    have hepochR : esR.g.epoch P = esL.g.epoch P := (congrFun (eraseSt_epoch he) P).symm
    by_cases hsends : P.sendsIn (ep + 1) = true
    · rw [runEM_sendCore_eq_sendPost _ _ hfsL _ s₁L P m pair rcoins isChall esL cs hst₁L htcurL
            (by rw [hst₁L, hidL, htcurL]; exact hsends),
          runEM_sendCore_eq_sendPost _ _ hfsR _ s₁R P m pair rcoins isChall esR ps hst₁R
            (htcurR.trans hepochR.symm) (by rw [hst₁R, hidR, htcurR]; exact hsends),
          hepochR]
      simp only [bind_assoc]
      rcases hpp.synced_of_sendsIn hsends with ⟨hAB, _⟩; dsimp [projL] at hAB
      by_cases hloc : (tL.isNone || decide (healEpoch tL + Δcka ≤ ep)) = true
      · have hloc_next : (tL.isNone || decide (healEpoch tL + Δcka ≤ ep + 1)) = true := by
          rcases Bool.or_eq_true_iff.mp hloc with h1 | h2
          · simp [h1]
          · simp only [decide_eq_true_eq] at h2; simp [decide_eq_true (by omega : healEpoch tL + Δcka ≤ ep + 1)]
        have hnotH : ¬(tL.isSome = true ∧ ep + 1 = healEpoch tL) := by
          rintro ⟨htL, heqH⟩; rcases Bool.or_eq_true_iff.mp hloc with h1 | h2
          · cases tL <;> simp at h1 htL
          · simp only [decide_eq_true_eq] at h2; omega
        rw [show (esL.g.st P).γ = some (esR.g.st P).γ by rw [hγ, hloc]; rfl, runHM_hooksCKAU_some]
        cases rcoins with
        | some coins =>
          simp only [pure_bind]
          exact sendCore_step_knownU P m true isChall coins _ cs hvg hs hsends hepL hepR hst₁L hst₁R
            hnotH (by dsimp only [ep] at hloc_next; simp [hloc_next]) (by dsimp only [ep] at hloc; simp [hloc]) ih
        | none =>
          rw [runHM_hooksPRNG_none]; simp only [bind_assoc]
          exact DEq.bind_right ($ᵗ CCoins) fun coins =>
            sendCore_step_knownU P m false isChall coins _ cs hvg hs hsends hepL hepR hst₁L hst₁R
              hnotH (by dsimp only [ep] at hloc_next; simp [hloc_next]) (by dsimp only [ep] at hloc; simp [hloc]) ih
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hloc
        rcases hloc with ⟨htL_not_none, hunh⟩
        have htL_some : tL.isSome = true := by cases tL <;> simp at htL_not_none ⊢
        have htL_none_false : tL.isNone = false := by cases tL <;> simp at htL_not_none ⊢
        have hloc_false : (tL.isNone || decide (healEpoch tL + Δcka ≤ ep)) = false := by
          simp [htL_none_false, decide_eq_false (by omega : ¬(healEpoch tL + Δcka ≤ ep))]
        have hvh : healEpoch tL + Δcka ≤ tStar := by
          rcases validGuess_healed hvg with hnone | ⟨_, rfl, _, hvh⟩
          · rw [hnone] at htL_some; contradiction
          · exact hvh
        rw [show (esL.g.st P).γ = none by rw [hγ, hloc_false]; rfl]
        have hPO : esL.g.epoch P.other = ep := by cases P <;> dsimp [ep, Party.other] <;> omega
        rcases hcka.2 P htL_some hunh with ⟨hcs_stP, hcs_epP⟩
        rcases hcka.2 P.other htL_some (hPO ▸ hunh) with ⟨_, hcs_epO⟩
        have hcanSend : cs.canSend P = true := by
          unfold CKA.GameState.canSend; rw [hcs_epP, hcs_epO]; simp [hPO, ep, hsends]
        let ssRes (coins : CCoins) (Ir : I) :=
          startSendRes14 prng fs (esL.g.epoch P + 1) tStar
            (if tL.isNone || decide (healEpoch tL + Δcka ≤ esL.g.epoch P + 1) then
              some (cka.send (esR.g.st P).γ coins).1 else none)
            (cka.send (esR.g.st P).γ coins).2.1 Ir (esL.g.st P).root esL.h
            (cs.afterSend P (cka.send (esR.g.st P).γ coins).1 (cka.send (esR.g.st P).γ coins).2.1)
        cases rcoins with
        | some coins =>
          rcases Option.isSome_iff_exists.mp htL_some with ⟨l, rfl⟩
          by_cases hle_l : ep + 1 ≤ l
          · have hallow : decide (cs.epoch P + 1 + 2 ≤ healEpoch (some l)) = true := by
              rw [hcs_epP]; dsimp [healEpoch, ep]; exact decide_eq_true (by omega)
            have hL_ss : runHM (oC (healEpoch (some l)))
                ((HkU (m14 (some l) tStar)).startSend s₁L P (esL.g.epoch P + 1) none (esL.g.st P).root (some coins))
                esL.h cs = ssRes coins (cka.send (esR.g.st P).γ coins).2.2 := by
              dsimp only [hooksCKAU]; rw [runHM_bind, runHM_get, pure_bind]; dsimp only
              rw [runHM_bind, runHM_lift_state2, runHM_liftC_sendBad]
              simp only [hcanSend, Bool.not_true, hallow, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                hcs_stP, map_pure]
              rw [pure_bind]
              exact runHM_hooksCKAU_none_tail P (esL.g.epoch P) _ _ _ (esL.g.st P).root esL.h cs htL_none_false hcs_epP
            rw [hL_ss]; dsimp only [ssRes]
            exact sendCore_step_knownU P m true isChall coins _ _ hvg hs hsends hepL hepR hst₁L hst₁R
              (by dsimp [healEpoch]; omega) rfl (by simp; intro h; dsimp only [ep] at hunh; omega) ih
          · exact absurd (missedTL_of_bad_send hinv hAB hsends hepL hld hvh hunh (by omega)) hmL
        | none =>
          by_cases heqH : ep + 1 = healEpoch tL
          · rcases prng_pre_of_syncU_sendsIn hs hsends with ⟨_, hb0, hps_pre⟩
            rcases hps_pre (by omega) with ⟨htbl, hprf, hprng1, _, hσ⟩
            have hcs_eqH : (cs.epoch P + 1 != healEpoch tL) = false := by
              dsimp only [ep] at heqH; rw [hcs_epP, heqH]; simp
            have hL_ss : runHM (oC (healEpoch tL))
                ((HkU (m14 tL tStar)).startSend s₁L P (esL.g.epoch P + 1) none (esL.g.st P).root none)
                esL.h cs = ($ᵗ CCoins : ProbComp CCoins) >>= fun coins => ($ᵗ I : ProbComp I) >>= fun Ir => ssRes coins Ir := by
              dsimp only [hooksCKAU]; rw [runHM_bind, runHM_get, pure_bind]; dsimp only
              rw [ite_eq_left_of_eq_true _ _ (eq_true (show esL.g.epoch P + 1 = (m14 tL tStar).tH from heqH)),
                runHM_bind, runHM_lift_state2, runHM_liftC_chall cka Δcka (healEpoch tL) P esL.h.1 cs hcka.1]
              simp only [hcanSend, Bool.not_true, hcs_eqH, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                hcs_stP, map_bind, map_pure, bind_assoc]
              refine bind_congr fun coins => bind_congr fun Ir => ?_
              rw [pure_bind]
              exact runHM_hooksCKAU_none_tail P (esL.g.epoch P) _ _ Ir (esL.g.st P).root esL.h cs htL_none_false hcs_epP
            rw [hL_ss, runHM_hooksPRNG_none]; dsimp only [ssRes]
            simp only [bind_assoc]
            refine DEq.bind_right ($ᵗ CCoins) fun coins => ?_
            conv => rhs; enter [1]; dsimp only [hooksPRNG]; rw [runHM_bind, runHM_pure, pure_bind]; dsimp only
            dsimp only [startSendRes14, ep] at heqH ⊢
            by_cases het : esL.g.epoch P + 1 = tStar
            · simp only [het, ↓reduceIte, bind_assoc, pure_bind]
              rw [runHM_bind, runHM_rootPRNG_eq_tStar_heal esR.h ps htL_some
                (het.symm.trans heqH) ⟨hb0, hprf, hσ⟩]
              simp only [pure_bind, runHM_bind, runHM_modify, runHM_pure, bind_assoc, sendPost]
              refine DEq.bind_right ($ᵗ I) fun Ir => DEq.bind_right ($ᵗ K) fun kU => ?_
              have hsync' := syncU_after_new_send (cka := cka) (fs := fs) (qep := qep) P m false isChall coins Ir kU (some kU)
                { ps with σ := (prng.up ps.σ Ir).1, corr := true, prng := true }
                hs hsends hepL hepR hb0 (fun hlt' => absurd hlt' (by omega))
                (fun _ => rfl) (fun hne => absurd het hne) (fun hne => absurd het hne)
              dsimp only [ep] at hloc_false ⊢
              simp only [het, hσ, hst₁L, hst₁R, hloc_false, Bool.false_eq_true, ↓reduceIte] at hsync' ⊢
              exact ih _ _ _ hsync'
            · simp only [het, ↓reduceIte, pure_bind]
              have hlt_tStar : esL.g.epoch P + 1 < tStar := by omega
              rcases runHM_rootPRNG_heal_lt (prng := prng) esR.h ps hlt_tStar htL_some heqH
                ⟨hb0, htbl, hprf, hprng1, hσ⟩
                (Ik := (cka.send (esR.g.st P).γ coins).2.2) (σv := (esR.g.st P).root) with ⟨ps', hroot_heal, hps'⟩
              rw [runHM_bind, hroot_heal, bind_map_left]
              simp only [bind_assoc, pure_bind, runHM_bind, runHM_modify, runHM_pure, sendPost]
              refine DEq.bind_right ($ᵗ I) fun Ir => ?_
              have hsync' := syncU_after_new_send (cka := cka) (fs := fs) (qep := qep) P m false isChall coins Ir
                (prng.up (esL.g.st P).root Ir).2 esL.h.2 (ps' Ir) hs hsends hepL hepR (hps' Ir).1 (fun _ => (hps' Ir).2)
                (fun heq => absurd heq het) (fun _ => rfl) (fun _ => rfl)
              dsimp only [ep] at hloc_false ⊢
              simp only [hst₁L, hst₁R, hloc_false, Bool.false_eq_true, ↓reduceIte] at hsync' ⊢
              exact ih _ _ _ hsync'
          · have hcs_neH : (cs.epoch P + 1 == healEpoch tL) = false := by
              dsimp only [ep] at heqH; rw [hcs_epP]; exact beq_eq_false_iff_ne.mpr heqH
            have hL_ss : runHM (oC (healEpoch tL))
                ((HkU (m14 tL tStar)).startSend s₁L P (esL.g.epoch P + 1) none (esL.g.st P).root none)
                esL.h cs = ($ᵗ CCoins : ProbComp CCoins) >>= fun coins => ssRes coins (cka.send (esR.g.st P).γ coins).2.2 := by
              dsimp only [hooksCKAU]; rw [runHM_bind, runHM_get, pure_bind]; dsimp only
              rw [ite_eq_right_of_eq_false _ _ (eq_false (show esL.g.epoch P + 1 ≠ (m14 tL tStar).tH from heqH)),
                runHM_bind, runHM_lift_state2, runHM_liftC_send cka Δcka (healEpoch tL) P esL.h.1 cs]
              simp only [hcanSend, Bool.not_true, hcs_neH, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                hcs_stP, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
              refine bind_congr fun coins => ?_
              rw [pure_bind]
              exact runHM_hooksCKAU_none_tail P (esL.g.epoch P) _ _ _ (esL.g.st P).root esL.h cs htL_none_false hcs_epP
            rw [hL_ss, runHM_hooksPRNG_none]; dsimp only [ssRes]
            simp only [bind_assoc]
            exact DEq.bind_right ($ᵗ CCoins) fun coins =>
              sendCore_step_knownU P m false isChall coins _ _ hvg hs hsends hepL hepR hst₁L hst₁R
                (fun h => heqH h.2) rfl (by dsimp only [ep] at hloc_false; simp [hloc_false]) ih
    · have hsendsF : P.sendsIn (ep + 1) = false := Bool.eq_false_iff.mpr hsends
      have hs₁L_eq := epMgmt_sendsIn_false hsendsF hepL
      have hs₁R_eq := epMgmt_sendsIn_false (eraseSt_epoch he ▸ hsendsF) hepR
      subst hs₁L_eq; subst hs₁R_eq
      rw [runEM_sendCore_sendsIn_false _ _ fs hfsL _ esL.g P m pair rcoins isChall esL cs
            (by rw [hidL, htcurL]; exact hsendsF),
          runEM_sendCore_sendsIn_false _ _ fs hfsR _ esR.g P m pair rcoins isChall esR ps
            (by rw [hidR, htcurR]; exact hsendsF)]
      simp only [htcurL, htcurR, ← hTcur, ← hvS, pure_bind]
      have hidxR : esR.g.idx P = esL.g.idx P := (congrFun (eraseSt_idx he) P).symm
      have hsync' := syncU_after_same_send (fs := fs) P m isChall hs
      dsimp only [ep] at htcurL htcurR hsync' ⊢; rw [hepochR, hidxR]
      cases hvs : (esL.g.st P).vS <;>
        (simp only [← hvS, hvs, htcurL, htcurR, ← hTcur] at hsync' ⊢; exact ih _ _ _ hsync')

theorem evalEng_syncU {b : Bool} (oa : OracleComp SMS Bool)
    {sL : ES_L × GS} {sR : ES_R × PG} (hvg : lastLeakGuessAdmissible Δ2 tL tStar = true)
    (hs : SyncU14 tL tStar sL sR) :
    DEq (eL14 tL tStar b oa sL) (eR14 tL tStar b oa sR) :=
  evalEng_sync_gen (SyncRel := SyncU14 tL tStar) cka prng fs Δcka qep tL tStar b
    (HkU (m14 tL tStar)) (fun b' _ _ h => h.privOutP_eq b b')
    (fun _ _ _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩)
    (fun P m pair rcoins isChall _ _ _ _ _ _ _ h hepL hepR hld ih =>
      evalEng_sendCore_syncU P m pair rcoins isChall hvg h hepL hepR hld ih)
    (fun q esL cs esR ps h =>
      runEM_deliverE_gen
        (RStep := fun eL eR c P t sL sR =>
          RecvStep cka Δcka tL tStar (projL eL) (patchES prng tStar eL eR) c P t sL sR)
        (SyncRel := SyncU14 tL tStar) cka prng fs Δcka fs.maxSkip (Config.priv tStar)
        tL tStar (HkU (m14 tL tStar)) (fun _ _ _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1⟩)
        (fun _ _ _ _ h => h.set_win)
        (fun P c rec _ _ _ _ h => runHM_vRecv_syncU P c rec h)
        (fun P pos st'L st'R _ _ _ _ h hr => runEM_commitE_syncU P pos st'L st'R h hr)
        q esL cs esR ps h)
    (fun q esL cs esR ps h =>
      runEM_injectE_gen
        (RStep := fun eL eR c P t sL sR =>
          RecvStep cka Δcka tL tStar (projL eL) (patchES prng tStar eL eR) c P t sL sR)
        (SyncRel := SyncU14 tL tStar) cka prng fs Δcka qep (Config.priv tStar)
        tL tStar (HkU (m14 tL tStar)) (fun _ _ _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩)
        (fun _ _ _ _ h => h.set_win)
        (fun P c _ _ _ _ h => runHM_vRecv_syncU P c none h)
        (fun P pos st'L st'R _ _ _ _ h hr => runEM_commitE_syncU P pos st'L st'R h hr)
        q esL cs esR ps h)
    (fun P _ _ h => runEM_corrE_syncU P h hvg) oa sL sR hs

end WithTL

theorem init_syncU (tL : Option ℕ) (tStar : ℕ) (b : Bool) (kr : KR) (kc_game kc : KC) (ps₁ : PG)
    (hkc : tL.isSome = true → kc_game = kc) (hb₁ : ps₁.b = true)
    (hps₁ : 0 < tStar → prngPre tL 0 (prng.up (prng.init kr) lam).1 ps₁) :
    let out := prng.up (prng.init kr) lam
    let γAL : Option Γ := if tL.isNone then some (cka.initA kc) else none
    let γBL : Option Γ := if tL.isNone then some (cka.initB kc) else none
    let σR : Option Sig := optRoot tL tStar 0 out.1
    let pL := mkParties (T := T) γAL γBL out.1 (fs.initSender out.2) (fs.initReceiver out.2)
    let pR := mkParties (T := T) (cka.initA kc) (cka.initB kc) σR
      (fs.initSender out.2) (fs.initReceiver out.2)
    let gL : Ctx (Option Γ) T Sig SS RS M E := { st := fun P => match P with | .A => pL.1 | .B => pL.2, b }
    let gR : Ctx Γ T (Option Sig) SS RS M E := { st := fun P => match P with | .A => pR.1 | .B => pR.2, b }
    SyncU14 tL tStar
      ({ g := gL, h := ({}, none) }, CKA.initState cka kc_game true) ({ g := gR, h := {} }, ps₁) := by
  intro out γAL γBL σR pL pR gL gR
  have hpatch : patchES prng tStar ({ g := gL, h := ({}, none) } : ES_L) ({ g := gR, h := {} } : ES_R) =
      { g := gR, h := {} } := by
    dsimp [patchES]; congr 2; funext e; by_cases het : e = tStar <;> simp [het]
  refine ⟨?_, hb₁, fun hlt => ⟨(hps₁ (by have : max (gL.epoch .A) (gL.epoch .B) = 0 := rfl; omega)).1, rfl⟩,
    fun _ _ _ hc => by contradiction⟩
  dsimp [projL]; rw [hpatch]
  exact init_sync cka prng fs lam Δcka tL tStar b kr kc_game kc { ps₁ with b := false } hkc
    fun hlt => let ⟨_, hprf, hprng1, hcorr, hσ⟩ := hps₁ hlt; ⟨rfl, hprf, hprng1, hcorr, hσ⟩

theorem runHM_initCKAU_eq (mo : Mode) (cs : GS) :
    runHM (oC (healEpoch mo.tL)) (initCKAU cka prng fs lam mo) ({}, none) cs =
      (fun r => ((r.1.1, (r.1.2, none)), r.2)) <$>
        runHM (oC (healEpoch mo.tL)) (initCKA cka prng fs lam mo) {} cs := by
  unfold runHM initCKAU
  change StateT.run (simulateQ (outerFull (oC (healEpoch mo.tL)))
    ((initCKA cka prng fs lam mo).run {} >>= fun x => pure (x.1, (x.2, none)))) cs = _
  simp [simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp]

end Internal

end PrivL14U

public section

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

/-- Stage-2 switch-back Lemma 14 (`b = true` coupling): for `0 < t` and admissible `tL`,
`CKA.branch ... true (redCKAPrivU ... tL t A)` is distributionally equal (`DEq`) to
`PRFPRNG.branch prng true (redPRNGPriv ... tL t A)`. -/
theorem branch_redCKAPrivU_true_dEq_redPRNGPriv_true
    (tL : Option ℕ) (t : ℕ) (ht : 0 < t)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    DEq (CKA.branch cka Δcka (healEpoch tL) true
          (redCKAPrivU cka prng fs lam Δcka qep tL t A))
        (PRFPRNG.branch prng true
          (redPRNGPriv cka prng fs lam Δcka qep tL t A)) := by
  open Engine PrivL14 PrivL14U in
  have hLHS := congrArg (Bind.bind ($ᵗ KC : ProbComp KC)) (funext fun kc =>
    engRun_priv_branch_eq (CKA.oracleImpl cka Δcka (healEpoch tL))
      (hooksCKAU cka prng fs Δcka ⟨false, tL, t⟩) (initCKAU cka prng fs lam ⟨false, tL, t⟩) ({}, none)
      (2 + Δcka) qep fs.maxSkip tL t A (redCKAPrivU cka prng fs lam Δcka qep tL t A)
      (by unfold redCKAPrivU runCKAU; simp only [Mode.cfg, Mode.policy, Bool.false_eq_true, ↓reduceIte]; congr 1; funext b; congr 1; funext res; cases res <;> rfl)
      (CKA.initState cka kc true))
  have hRHS := congrArg (Bind.bind ($ᵗ KR : ProbComp KR)) (funext fun kr =>
    engRun_priv_branch_eq (PRFPRNG.oracleImpl prng)
      (hooksPRNG cka prng fs ⟨false, tL, t⟩) (initPRNG cka prng fs lam ⟨false, tL, t⟩) {}
      (2 + Δcka) qep fs.maxSkip tL t A (redPRNGPriv cka prng fs lam Δcka qep tL t A)
      (by unfold redPRNGPriv runPRNG; simp only [Mode.cfg, Mode.policy, Bool.false_eq_true, ↓reduceIte]; congr 1; funext b; congr 1; funext res; cases res <;> rfl)
      { σ := prng.init kr, b := true })
  unfold CKA.branch PRFPRNG.branch; rw [hLHS, hRHS]
  have hnotH0 : ¬(tL.isSome = true ∧ 0 = healEpoch tL) := fun ⟨htL, h0⟩ => by
    cases tL with | none => simp at htL | some l => simp [healEpoch] at h0
  exact branch_redCKAPriv_valid_gen cka prng fs lam Δcka qep tL t true
    (hooksCKAU cka prng fs Δcka ⟨false, tL, t⟩) (initCKAU cka prng fs lam ⟨false, tL, t⟩) ({}, none) A
    (fun cs h => by
      subst h
      rw [runHM_initCKAU_eq ⟨false, none, t⟩ cs,
        runHM_initCKA_none cka prng fs lam Δcka t {} cs]; simp [map_bind])
    (fun l cs h => by
      subst h
      rw [runHM_initCKAU_eq ⟨false, some l, t⟩ cs,
        runHM_initCKA_some cka prng fs lam Δcka l t {} cs]; simp)
    (fun kr => by
      obtain ⟨ps₁, hroot0, hb₁, hps₁⟩ := runHM_rootPRNG_ne_tStar (prng := prng) (tStar := t) (t := 0)
        ({} : PRNGState T Sig K) { σ := prng.init kr, b := true } (by omega) rfl
        (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
        (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hnotH0 (Ik := lam) (σv := none)
      exact ⟨ps₁, hroot0, fun b kc_game kc hkc => by
        dsimp only
        convert evalEng_syncU (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (qep := qep) A hvg
          (init_syncU (cka := cka) (prng := prng) (fs := fs) (lam := lam) (Δcka := Δcka)
            tL t b kr kc_game kc ps₁ hkc hb₁ hps₁) using 2
        · congr 3; funext P; cases P <;> rfl
        · congr 3; funext P; cases P <;> rfl⟩)

end

end CryptoGames.SM.Construction
