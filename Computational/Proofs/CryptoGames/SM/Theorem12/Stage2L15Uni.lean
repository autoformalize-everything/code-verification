/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem12.Stage2Defs
import Computational.Proofs.CryptoGames.SM.Theorem12.Lemma15
import Computational.Proofs.CryptoGames.FSAEAD.Lazy

/-!
# Unified Lemma 15 Coupling for Stage-2 Switch-Back (`SM/Theorem12`)

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Lifts `hooksCKAU` to an eager single-slot `KeySlot K` oracle and couples
`CKA.branch cka Δcka 0 false (redCKAPrivUUniAll ...)` (`0 < t`) to
`FSAEAD.game fs (redFSPrivUni ...)` up to an FS-AEAD `win` (`FSAEAD.advantage fs (redFSPrivUniCoin ...)`),
reusing `PrivL15.ActiveInv` via a ghost witness alongside the eager single-slot CKA coupling.-/

set_option autoImplicit false

open OracleComp OracleSpec ENNReal MeasureTheory CryptoGames.Lazy
open CryptoGames.SM.Engine
open Function (update update_self update_of_ne)
open CryptoGames.SM.GameState (leak accept delete record epMgmt afterCorr safeCh inTransit)

namespace CryptoGames.SM.Construction

namespace PrivL15U

open PrivL15

set_option linter.unusedSectionVars false

section Internal

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

/-! ### Part A: Eager key-slot commutation and outcome reductions -/

abbrev KeySpec (K : Type) : OracleSpec Unit := Unit →ₒ K
abbrev CKAKeySpec (Γ CCoins T I K : Type) := CKA.spec Γ CCoins T I + KeySpec K
abbrev CKAEagerState (Γ T K : Type) := CKA.GameState Γ T × KeySlot K

def queryKey {Γ CCoins T I K : Type} : OracleComp (unifSpec + CKAKeySpec Γ CCoins T I K) K :=
  query (spec := unifSpec + CKAKeySpec Γ CCoins T I K) (Sum.inr (Sum.inr ()))

def liftCKAImpl {Γ CCoins T I K : Type} :
    QueryImpl (unifSpec + CKA.spec Γ CCoins T I) (OracleComp (unifSpec + CKAKeySpec Γ CCoins T I K))
  | Sum.inl n => query (spec := unifSpec + CKAKeySpec Γ CCoins T I K) (Sum.inl n)
  | Sum.inr q => query (spec := unifSpec + CKAKeySpec Γ CCoins T I K) (Sum.inr (Sum.inl q))

def liftCKAComp {Γ CCoins T I K α : Type} (x : CKA.AdversaryComp Γ CCoins T I α) :
    OracleComp (unifSpec + CKAKeySpec Γ CCoins T I K) α :=
  simulateQ liftCKAImpl x

def cacheCUEager {T I K : Type} (t : ℕ) (x : T × I) :
    HM (CKAKeySpec Γ CCoins T I K) (CKAUState T I K) Unit :=
  modify fun s => ({ s.1 with cache := update s.1.cache t (some x) }, s.2)

def liftHCKA {α : Type} (m : HM (CKA.spec Γ CCoins T I) (CKAUState T I K) α) :
    HM (CKAKeySpec Γ CCoins T I K) (CKAUState T I K) α :=
  StateT.mk fun s => liftCKAComp (m.run s)

def hooksCKAUEager (mo : Mode) :
    Hooks (CKAKeySpec Γ CCoins T I K) (CKAUState T I K) Γ T Sig SS RS M E CCoins
      (Option Γ) Sig SS RS where
  startSend ctx P t γv σ r := do
    let s0 ← get
    match γv with
    | some γ =>
      let coins ← match r with | some c => pure c | none => StateT.lift (sampleT CCoins)
      let c := cka.send γ coins
      cacheCUEager t (c.2.1, c.2.2)
      let p := prng.up σ c.2.2
      let (kEpoch, kOpt1) ←
        if t = mo.tStar then do let kU ← StateT.lift queryKey; pure (kU, some kU)
        else pure (p.2, s0.2)
      modify fun s => (s.1, kOpt1)
      return some (some c.1, c.2.1, p.1, fs.initSender kEpoch)
    | none => liftHCKA ((hooksCKAU cka prng fs Δcka mo).startSend ctx P t none σ r)
  startRecv ctx P t γv σ Tn := liftHCKA ((hooksCKAU cka prng fs Δcka mo).startRecv ctx P t γv σ Tn)
  fsSend ctx P t ss h m pair := liftHCKA ((hooksCKAU cka prng fs Δcka mo).fsSend ctx P t ss h m pair)
  fsRecv ctx P t rs h e rec := liftHCKA ((hooksCKAU cka prng fs Δcka mo).fsRecv ctx P t rs h e rec)
  commit ctx P old new := liftHCKA ((hooksCKAU cka prng fs Δcka mo).commit ctx P old new)
  reveal ctx P vp := liftHCKA ((hooksCKAU cka prng fs Δcka mo).reveal ctx P vp)

def initCKAUEager (mo : Mode) :
    HM (CKAKeySpec Γ CCoins T I K) (CKAUState T I K)
      (Option (PartyState (Option Γ) T Sig SS RS × PartyState (Option Γ) T Sig SS RS)) :=
  liftHCKA (initCKAU cka prng fs lam mo)

def fillKeyCKA {Γ T K : Type} [SampleableType K] (_ : CKA.GameState Γ T) :
    KeySlot K → ProbComp (KeySlot K)
  | .unknown => KeySlot.ready <$> ($ᵗ K)
  | sl => pure sl

def liftCKAM {Γ T K α : Type} (x : StateT (CKA.GameState Γ T) ProbComp α) :
    StateT (CKAEagerState Γ T K) ProbComp α :=
  StateT.mk fun s => (fun r => (r.1, (r.2, s.2))) <$> x.run s.1

def drawKeyCKA {Γ T K : Type} [SampleableType K] : StateT (CKAEagerState Γ T K) ProbComp K :=
  StateT.mk fun s => (fun r => (r.1, (s.1, r.2))) <$> consumeKey s.2

def realCKAKeyImpl (tstar : ℕ) :
    QueryImpl (CKAKeySpec Γ CCoins T I K) (StateT (CKA.GameState Γ T) ProbComp) :=
  (CKA.oracleImpl cka Δcka tstar :
      QueryImpl (CKA.spec Γ CCoins T I) (StateT (CKA.GameState Γ T) ProbComp)) +
    (fun _ => liftM ($ᵗ K : ProbComp K) : QueryImpl (KeySpec K) (StateT (CKA.GameState Γ T) ProbComp))

def eagerCKAKeyImpl (tstar : ℕ) :
    QueryImpl (CKAKeySpec Γ CCoins T I K) (StateT (CKAEagerState Γ T K) ProbComp) :=
  ((fun q => liftCKAM (CKA.oracleImpl cka Δcka tstar q)) :
      QueryImpl (CKA.spec Γ CCoins T I) (StateT (CKAEagerState Γ T K) ProbComp)) +
    (fun _ => drawKeyCKA : QueryImpl (KeySpec K) (StateT (CKAEagerState Γ T K) ProbComp))

abbrev m15 (t : ℕ) : Mode := ⟨false, none, t⟩
local notation "Δ2" => 2 + Δcka
local notation "π15" => polUni12 Δcka
local notation "FSS" => FSState T Sig K I SS RS E
local notation "FSOS" => FSAEAD.State SS RS (Header T) M E
local notation "VPU" => VP (Option Γ) T Sig SS RS
local notation "VPG" => VP Γ T (Option Sig) SS RS
local notation "VPR" => VP Γ T Sig (Option SS) (Option RS)
local notation "ESU" => EState VPU M (Header T × E) (CKAUState T I K)
local notation "SLU" => ESU × CKAEagerState Γ T K
local notation "SLG" => StateL Γ T Sig SS RS M E K I
local notation "SR" => StateR Γ T Sig K I SS RS M E
local notation "ASpec" => AdvSpec Γ T Sig SS RS M CCoins E
local notation "oEK" => eagerCKAKeyImpl (K := K) cka Δcka 0
local notation "oRK" => realCKAKeyImpl (K := K) cka Δcka 0
local notation "oC0" => CKA.oracleImpl cka Δcka 0
local notation "oFS" => FSAEAD.oracleImpl fs
local notation "HkE" mo:arg => hooksCKAUEager cka prng fs Δcka mo
local notation "HkU" mo:arg => hooksCKAU cka prng fs Δcka mo
local notation "HkF" mo:arg => hooksFS cka prng fs Δcka mo 0
local notation "ActI" => ActiveInv fs Δcka qep none

def privOutUni {VPt C HS : Type} (Δ t : ℕ) (b b' : Bool) (es : EState VPt M C HS) :
    ProbComp Bool :=
  if privValidUni Δ t es then pure (b == b') else ($ᵗ Bool : ProbComp Bool)

def fsPrivOutUni {VPt C HS : Type} (Δ t : ℕ) (b b' : Bool) (es : EState VPt M C HS)
    (win : Bool) : ProbComp Bool :=
  if win then pure true else privOutUni Δ t b b' es

section GenericEval
variable {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS Γv Sv SSv RSv HS : Type}

local notation "ESx" => EState (VP Γv T Sv SSv RSv) M (Header T × E) HS
local notation "Hkx" => Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv
local notation "HkFSx" => Hooks (FSAEAD.spec SS RS (Header T) M E) HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv

def evalEngU (oimpl : QueryImpl tspec (StateT OS ProbComp)) (hk : Hkx)
    (Δ qep maxSkip t : ℕ) (π : Policy) (b : Bool) (oa : OracleComp ASpec Bool) (s : ESx × OS) :
    ProbComp Bool :=
  runEM oimpl (simulateQ (implE hk Δ qep maxSkip (Config.priv t) π) oa) s >>=
    fun r => privOutUni Δ t b r.1 r.2.1

def evalEngMU (hk : HkFSx) (Δ qep maxSkip t : ℕ) (π : Policy) (b : Bool)
    (oa : OracleComp ASpec Bool) (s : ESx × FSOS) : ProbComp Bool :=
  runEM oFS (simulateQ (implE hk Δ qep maxSkip (Config.priv t) π) oa) s >>=
    fun r => fsPrivOutUni Δ t b r.1 r.2.1 r.2.2.win

def evalAfterInitU (oimpl : QueryImpl tspec (StateT OS ProbComp)) (hk : Hkx)
    (Δ qep maxSkip t : ℕ) (π : Policy) (b : Bool) (oa : OracleComp ASpec Bool)
    (r : (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv) × HS) × OS) : ProbComp Bool :=
  match r.1.1 with
  | none => ($ᵗ Bool : ProbComp Bool)
  | some (vA, vB) =>
    evalEngU oimpl hk Δ qep maxSkip t π b oa
      ({ g := { st := fun P => match P with | .A => vA | .B => vB, b }, h := r.1.2 }, r.2)

def evalAfterInitMU (hk : HkFSx) (Δ qep maxSkip t : ℕ) (π : Policy) (b b₀ : Bool)
    (oa : OracleComp ASpec Bool)
    (r : (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv) × HS) × FSOS) : ProbComp Bool :=
  match r.1.1 with
  | none => if r.2.win then pure true else ($ᵗ Bool : ProbComp Bool)
  | some (vA, vB) =>
    evalEngMU fs hk Δ qep maxSkip t π b oa
      ({ g := { st := fun P => match P with | .A => vA | .B => vB, b := b₀ }, h := r.1.2 }, r.2)

end GenericEval

def redCKAPrivUUniAllEager (t : ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    OracleComp (unifSpec + CKAKeySpec Γ CCoins T I K) Bool := do
  let b ← sampleT Bool
  match ← engRun (HkE (m15 t)) Δ2 qep fs.maxSkip
    (Config.priv t) (π15 t) (initCKAUEager cka prng fs lam (m15 t)) ({}, none) b A with
  | none => sampleT Bool
  | some (b', es) => if privValidUni Δ2 t es then pure (b == b') else sampleT Bool

def StepNRCKA {Γ T K α : Type} (m₁ : StateT (CKAEagerState Γ T K) ProbComp α)
    (m₂ : StateT (CKA.GameState Γ T) ProbComp α) : Prop :=
  ∀ g sl, NonReady sl →
    Prod.map id Prod.fst <$> m₁.run (g, sl) = m₂.run g ∧
    ∀ z ∈ support (m₁.run (g, sl)), NonReady z.2.2

def epStepCtx {St : Type} (Δ : ℕ) (g : GameState St M (Header T × E)) (P : Party)
    (bad : Bool) (t' : ℕ) : GameState St M (Header T × E) :=
  { (if bad && !g.safeCh Δ P then g.leak t' else g) with
      epoch := update g.epoch P t'
      idx := update g.idx P 0 }

def midCtx {St : Type} (Δ : ℕ) (g : GameState St M (Header T × E)) (P : Party)
    (bad : Bool) (t' : ℕ) (st₁ : St) : GameState St M (Header T × E) :=
  { (if bad && !g.safeCh Δ P then g.leak t' else g) with
      st := update g.st P st₁
      epoch := update g.epoch P t'
      idx := update g.idx P 0 }

def AbortInvU (b : Bool) (sL : SLU) (sR : SR) : Prop :=
  sL.1.abort = true ∧ sR.1.abort = true ∧ sR.2.win = false ∧ sR.2.b = b

structure SyncU15 (t : ℕ) (b : Bool) (sL : SLU) (sL_g : SLG) (sR : SR) : Prop where
  abortL : sL.1.abort = false
  winL : sL.1.g.win = false
  bL : sL.1.g.b = b
  epoch_eq : sL.1.g.epoch = sR.1.g.epoch
  idx_eq : sL.1.g.idx = sR.1.g.idx
  tL_eq : sL.1.g.tL = sR.1.g.tL
  chall_eq : sL.1.g.chall = sR.1.g.chall
  comp_eq : sL.1.g.comp = sR.1.g.comp
  maxAcc_eq : sL.1.g.maxAcc = sR.1.g.maxAcc
  leaks_eq : sL.1.g.leaks = sR.1.g.leaks
  corrs_eq : sL.1.g.corrs = sR.1.g.corrs
  trans_eq : sL.1.g.trans = sL_g.1.g.trans
  idL : ∀ P, (sL.1.g.st P).id = P
  tcurL : ∀ P, (sL.1.g.st P).tcur = sR.1.g.epoch P
  γ_eq : ∀ P, (sL.1.g.st P).γ = some (sR.1.g.st P).γ
  Tcur_eq : ∀ P, (sL.1.g.st P).curCkaMsg = (sR.1.g.st P).curCkaMsg
  root_eq : ∀ P, (sL.1.g.st P).root = (sR.1.g.st P).root
  vS_eq : ∀ P, (sL.1.g.st P).vS = (sL_g.1.g.st P).vS
  vR_eq : ∀ P, (sL.1.g.st P).vR = (sL_g.1.g.st P).vR
  same_ep_root : sR.1.g.epoch .A = sR.1.g.epoch .B → (sR.1.g.st .A).root = (sR.1.g.st .B).root
  cacheL_none : ∀ t', sR.1.h.cache t' = none → sL.1.h.1.cache t' = none
  cache_pending : ∀ t' Tc σc kc ext,
    sR.1.g.epoch (Party.receiverOf t') < t' → sR.1.h.cache t' = some (Tc, σc, kc, ext) →
    (sR.1.g.st (Party.senderOf t')).root = σc ∧
      ∃ Ik, sL.1.h.1.cache t' = some (Tc, Ik) ∧
        (prng.up (sR.1.g.st (Party.receiverOf t')).root Ik).1 = σc ∧
        (t' ≠ t → (prng.up (sR.1.g.st (Party.receiverOf t')).root Ik).2 = kc)
  kOpt_eq : ∀ Tc σL k₀, sL_g.1.h.cache t = some (Tc, σL, k₀) → sL.1.h.2 = some k₀
  slot_eq : sL.2.2 = sL_g.2.2

def Inv15U (t : ℕ) (b : Bool) (sL : SLU) (sR : SR) : Prop :=
  AbortInvU b sL sR ∨ ∃ sL_g, ActI t b sL_g sR ∧ SyncU15 prng t b sL sL_g sR

def CloseByEngU (t : ℕ) (b : Bool) (oa : OracleComp ASpec Bool) (sL : SLU) (sR : SR) : Prop :=
  CloseBy
    (evalEngU oEK (HkE (m15 t)) Δ2 qep fs.maxSkip t (π15 t) b oa sL)
    (evalEngMU fs (HkF (m15 t)) Δ2 qep fs.maxSkip t (π15 t) b oa sR)
    (evalEngL fs (HkF (m15 t)) Δ2 qep fs.maxSkip (Config.priv t) (π15 t) oa sR)

structure SteppedVPU (sL : SLU) (sL_g : SLG) (sR : SR) (P : Party) (t' : ℕ)
    (s₁LU : VPU) (s₁L : VPG) (s₁R : VPR) : Prop where
  idL : s₁LU.id = P
  tcurL : s₁LU.tcur = max (sR.1.g.epoch P) t'
  γ_eq : s₁LU.γ = some s₁R.γ
  Tcur_eq : s₁LU.curCkaMsg = s₁R.curCkaMsg
  root_eq : s₁LU.root = s₁R.root
  vS_eq : s₁LU.vS = s₁L.vS
  vR_eq : s₁LU.vR = s₁L.vR
  step_cases : (t' ≤ sR.1.g.epoch P ∧ s₁R.root = (sR.1.g.st P).root) ∨
    (t' = sR.1.g.epoch P + 1 ∧ s₁R.root = (sR.1.g.st P.other).root)

local notation "SyncU" => SyncU15 prng
local notation "InvU" => Inv15U prng fs Δcka qep
local notation "CBU" => CloseByEngU cka prng fs Δcka qep

variable {cka} {prng} {fs} {lam} {Δcka} {qep}

theorem fillKeyCKA_idem : Idem (fillKeyCKA (Γ := Γ) (T := T) (K := K)) := fun _ sl => by
  cases sl <;>
    simp only [fillKeyCKA, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] <;>
    exact DEq.refl _

theorem comm_liftCKAM {α : Type} (x : StateT (CKA.GameState Γ T) ProbComp α) :
    Comm (fillKeyCKA (Γ := Γ) (T := T) (K := K)) (liftCKAM x) := by
  rintro ⟨g, sl⟩
  have hfg : ∀ g' : CKA.GameState Γ T, fillKeyCKA (K := K) g' = fillKeyCKA g := fun _ => rfl
  simp only [fillSt, fillOut, liftCKAM, StateT.run_mk, map_eq_bind_pure_comp, bind_assoc,
    Function.comp_apply, pure_bind, hfg]
  refine (DEq.swap _ _ _).trans (DEq.bind_right _ fun r => ?_)
  simpa only [bind_assoc] using DEq.bind_left (fillKeyCKA_idem g sl) (fun y => pure (r.1, r.2, y))

theorem comm_eagerCKAKeyImpl (tstar : ℕ) (q : (unifSpec + CKAKeySpec Γ CCoins T I K).Domain) :
    Comm (fillKeyCKA (Γ := Γ) (T := T) (K := K)) (outerFull (eagerCKAKeyImpl cka Δcka tstar) q) := by
  rcases q with n | (q | _)
  · exact comm_liftCKAM (query (spec := unifSpec) n)
  · exact comm_liftCKAM (CKA.oracleImpl cka Δcka tstar q)
  · change Comm (fillKeyCKA (Γ := Γ) (T := T) (K := K)) drawKeyCKA
    rintro ⟨g, sl⟩
    cases sl <;>
      simp only [fillSt, fillOut, fillKeyCKA, drawKeyCKA, consumeKey, StateT.run_mk,
        map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] <;>
      exact DEq.refl _

theorem stepNRCKA_liftCKAM {α : Type} (x : StateT (CKA.GameState Γ T) ProbComp α) :
    StepNRCKA (K := K) (liftCKAM x) x := fun g sl hsl =>
  ⟨by simp [liftCKAM], fun z hz => by
    simp only [liftCKAM, StateT.run_mk, support_map, Set.mem_image] at hz
    rcases hz with ⟨_, _, rfl⟩; exact hsl⟩

theorem simulateQ_eagerCKAKeyImpl_nonReady {α : Type} (tstar : ℕ)
    (oa : OracleComp (unifSpec + CKAKeySpec Γ CCoins T I K) α) :
    ∀ s : CKAEagerState Γ T K, NonReady s.2 →
      Prod.map id Prod.fst <$> (simulateQ (outerFull (eagerCKAKeyImpl cka Δcka tstar)) oa).run s =
        (simulateQ (outerFull (realCKAKeyImpl cka Δcka tstar)) oa).run s.1 := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s _; simp
  | query_bind q k ih =>
    intro ⟨g, sl⟩ hsl
    have hstep : StepNRCKA (outerFull (eagerCKAKeyImpl cka Δcka tstar) q)
        (outerFull (realCKAKeyImpl cka Δcka tstar) q) := by
      rcases q with n | (q | _)
      · exact stepNRCKA_liftCKAM (query (spec := unifSpec) n)
      · exact stepNRCKA_liftCKAM (CKA.oracleImpl cka Δcka tstar q)
      · change StepNRCKA (Γ := Γ) (T := T) (K := K) drawKeyCKA (liftM ($ᵗ K : ProbComp K))
        intro g sl hsl; have hc := consumeKey_of_nonReady hsl
        refine ⟨by simp [drawKeyCKA, hc, StateT.run_monadLift, map_eq_bind_pure_comp], fun z hz => by
          simp only [drawKeyCKA, hc, StateT.run_mk, support_map, Set.mem_image] at hz
          rcases hz with ⟨_, ⟨_, _, rfl⟩, rfl⟩; trivial⟩
    obtain ⟨h1, h2⟩ := hstep g sl hsl
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rw [← h1, bind_map_left]
    exact bind_congr_of_forall_mem_support _ fun z hz => ih z.1 z.2 (h2 z hz)

theorem simulateQ_realCKAKeyImpl_liftCKAComp {α : Type} (tstar : ℕ)
    (x : CKA.AdversaryComp Γ CCoins T I α) :
    simulateQ (outerFull (realCKAKeyImpl cka Δcka tstar)) (liftCKAComp (K := K) x) =
      simulateQ (outerFull (CKA.oracleImpl cka Δcka tstar)) x := by
  induction x using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    rcases q with n | q <;>
      (simp only [liftCKAComp, simulateQ_bind, liftCKAImpl, simulateQ_query, outerFull,
         realCKAKeyImpl]; exact congrArg (_ >>= ·) (funext ih))

theorem simulateQ_realCKAKeyImpl_queryKey (tstar : ℕ) :
    simulateQ (outerFull (realCKAKeyImpl cka Δcka tstar))
      (queryKey (Γ := Γ) (CCoins := CCoins) (T := T) (I := I) (K := K)) =
      simulateQ (outerFull (CKA.oracleImpl cka Δcka tstar)) (sampleT K) := by
  ext os; rw [simulateQ_outerFull_sampleT]; simp [queryKey, outerFull, realCKAKeyImpl]

section QueryBindLemmas
variable {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS Γv Sv SSv RSv HS : Type}

local notation "ESx" => EState (VP Γv T Sv SSv RSv) M (Header T × E) HS
local notation "Hkx" => Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv
local notation "HkFSx" => Hooks (FSAEAD.spec SS RS (Header T) M E) HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv

theorem evalEngU_query_bind (oimpl : QueryImpl tspec (StateT OS ProbComp)) (hk : Hkx)
    (Δ qep maxSkip t : ℕ) (π : Policy) (b : Bool) (q : (ASpec).Domain)
    (k : (ASpec).Range q → OracleComp ASpec Bool) (s : ESx × OS) :
    evalEngU oimpl hk Δ qep maxSkip t π b (liftM (OracleSpec.query q) >>= k) s =
      runEM oimpl (implE hk Δ qep maxSkip (Config.priv t) π q) s >>=
        fun r => evalEngU oimpl hk Δ qep maxSkip t π b (k r.1) r.2 := by
  simp [evalEngU, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, runEM_bind, bind_assoc]

theorem evalEngMU_query_bind (hk : HkFSx) (Δ qep maxSkip t : ℕ) (π : Policy) (b : Bool)
    (q : (ASpec).Domain) (k : (ASpec).Range q → OracleComp ASpec Bool) (s : ESx × FSOS) :
    evalEngMU fs hk Δ qep maxSkip t π b (liftM (OracleSpec.query q) >>= k) s =
      runEM oFS (implE hk Δ qep maxSkip (Config.priv t) π q) s >>=
        fun r => evalEngMU fs hk Δ qep maxSkip t π b (k r.1) r.2 := by
  simp [evalEngMU, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, runEM_bind, bind_assoc]

theorem evalEngL_liftM_query_bind (hk : HkFSx) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (π : Policy) (q : (ASpec).Domain) (k : (ASpec).Range q → OracleComp ASpec Bool) (s : ESx × FSOS) :
    evalEngL fs hk Δ qep maxSkip cfg π (liftM (OracleSpec.query q) >>= k) s =
      runEM oFS (implE hk Δ qep maxSkip cfg π q) s >>=
        fun r => evalEngL fs hk Δ qep maxSkip cfg π (k r.1) r.2 :=
  evalEngL_query_bind fs hk Δ qep maxSkip cfg π q k s

end QueryBindLemmas

theorem evalDist_game_redFSPrivUni (t : ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[FSAEAD.game fs (redFSPrivUni cka prng fs lam Δcka qep t A)] =
    𝒟[do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let k ← ($ᵗ K : ProbComp K)
      let r ← runHM oFS (initFS cka prng fs lam (m15 t) 0)
        ({} : FSS) (FSAEAD.initState fs k b)
      evalAfterInitMU fs (HkF (m15 t)) Δ2 qep fs.maxSkip t (π15 t) b false A r] := by
  unfold FSAEAD.game redFSPrivUni runFSUni
  refine evalDist_bind_congr _ _ _ fun b => evalDist_bind_congr _ _ _ fun k => ?_
  change 𝒟[(simulateQ (fsFullImpl fs) _).run (FSAEAD.initState fs k b) >>=
    fun z => pure (b == z.1 || z.2.win)] = _
  simp only [engRun, simulateQ_bind, StateT.run_bind, bind_assoc, runHM]
  refine evalDist_bind_congr _ _ _ fun ⟨⟨vs, h⟩, os₁⟩ => ?_
  cases vs with
  | none =>
    cases hwin : os₁.win
    · simp only [evalAfterInitMU, hwin, Bool.false_eq_true, ↓reduceIte, simulateQ_pure,
        StateT.run_pure, pure_bind, evalDist_sampleT_bool_run, bind_map_left, Bool.or_false]
      simpa only [Bool.beq_comm] using evalDist_uniformBool_beq b
    · simp only [evalAfterInitMU, hwin, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind,
        evalDist_sampleT_bool_run, bind_map_left, Bool.or_true]
      exact (DEq.bind_const ($ᵗ Bool) (pure true)).evalDist_eq
  | some vAvB =>
    rcases vAvB with ⟨vA, vB⟩
    simp only [evalAfterInitMU, evalEngMU, runEM, simulateQ_bind, StateT.run_bind, bind_assoc,
      simulateQ_pure, StateT.run_pure, pure_bind, bind_map_left]
    refine evalDist_bind_congr _ _ _ fun ⟨⟨b', es⟩, st⟩ => ?_
    cases hwin : st.win <;> cases hv : privValidUni Δ2 t es
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, fsPrivOutUni, privOutUni,
        evalDist_sampleT_bool_run, bind_map_left, hwin, Bool.or_false]
      simpa only [Bool.beq_comm] using evalDist_uniformBool_beq b
    · simp [fsPrivOutUni, privOutUni, hwin, hv]
    · simp only [Bool.false_eq_true, ↓reduceIte, fsPrivOutUni, evalDist_sampleT_bool_run,
        bind_map_left, hwin, Bool.or_true]
      exact (DEq.bind_const ($ᵗ Bool) (pure true)).evalDist_eq
    · simp [fsPrivOutUni, hwin]

theorem advantage_redFSPrivUniCoin (t : ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    FSAEAD.advantage fs (redFSPrivUniCoin cka prng fs lam Δcka qep t A) =
    𝒟[do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let k ← ($ᵗ K : ProbComp K)
      let r ← runHM oFS (initFS cka prng fs lam (m15 t) 0)
        ({} : FSS) (FSAEAD.initState fs k b)
      evalAfterInitCoin fs (HkF (m15 t)) Δ2 qep fs.maxSkip (Config.priv t) (π15 t) false A r] {true} := by
  unfold FSAEAD.advantage FSAEAD.game redFSPrivUniCoin runFSUni
  have hdist :
      𝒟[do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let k ← ($ᵗ K : ProbComp K)
        let (b', st) ← (simulateQ (fsFullImpl fs) (do
          let _ ← engRun (HkF (m15 t)) Δ2 qep fs.maxSkip (Config.priv t)
            (π15 t) (initFS cka prng fs lam (m15 t) 0) {} false A
          sampleT Bool)).run (FSAEAD.initState fs k b)
        pure (b == b' || st.win)] =
      𝒟[(do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let k ← ($ᵗ K : ProbComp K)
        let r ← runHM oFS (initFS cka prng fs lam (m15 t) 0)
          ({} : FSS) (FSAEAD.initState fs k b)
        evalAfterInitCoin fs (HkF (m15 t)) Δ2 qep fs.maxSkip (Config.priv t) (π15 t) false A r) >>= fun w =>
        if w then pure true else ($ᵗ Bool : ProbComp Bool)] := by
    conv_rhs => simp only [bind_assoc]
    refine evalDist_bind_congr _ _ _ fun b => evalDist_bind_congr _ _ _ fun k => ?_
    simp only [engRun, simulateQ_bind, StateT.run_bind, bind_assoc, runHM]
    refine evalDist_bind_congr _ _ _ fun ⟨⟨vs, h⟩, os₁⟩ => ?_
    cases vs with
    | none =>
      simp only [evalAfterInitCoin, simulateQ_pure, StateT.run_pure, pure_bind]
      exact evalDist_coin_or_win fs b os₁
    | some vAvB =>
      rcases vAvB with ⟨vA, vB⟩
      simp only [evalAfterInitCoin, evalEngL, runEM, simulateQ_bind, StateT.run_bind, bind_assoc,
        simulateQ_pure, StateT.run_pure, pure_bind, bind_map_left]
      exact evalDist_bind_congr _ _ _ fun ⟨_, st⟩ => evalDist_coin_or_win fs b st
  exact (congrArg Measure.boolBias hdist).trans (boolBias_coin_or_win _)

theorem runEM_implE_hooksCKAUEager (mo : Mode) (t : ℕ) (π : Policy) (q : (ASpec).Domain)
    (s : ESU × CKA.GameState Γ T) :
    runEM oRK (implE (HkE mo) Δ2 qep fs.maxSkip (Config.priv t) π q) s =
      runEM oC0 (implE (HkU mo) Δ2 qep fs.maxSkip (Config.priv t) π q) s := by
  have hlift : ∀ {α : Type} (xE : HM (CKAKeySpec Γ CCoins T I K) (CKAUState T I K) α)
      (xR : HM (CKA.spec Γ CCoins T I) (CKAUState T I K) α) (es : ESU) (os : CKA.GameState Γ T),
      runHM oRK xE es.h os = runHM oC0 xR es.h os →
      runEM oRK (liftH xE) (es, os) = runEM oC0 (liftH xR) (es, os) := fun xE xR es os hEq => by
    simp only [runEM, StateT_run_liftH, simulateQ_bind, StateT.run_bind, simulateQ_pure,
      StateT.run_pure, runHM] at hEq ⊢; rw [hEq]
  have hbind : ∀ {α β : Type} (m : HM (CKA.spec Γ CCoins T I) (CKAUState T I K) α)
      (kE : α → HM (CKAKeySpec Γ CCoins T I K) (CKAUState T I K) β)
      (kR : α → HM (CKA.spec Γ CCoins T I) (CKAUState T I K) β)
      (h : CKAUState T I K) (os : CKA.GameState Γ T),
      (∀ a h' os', runHM oRK (kE a) h' os' = runHM oC0 (kR a) h' os') →
      runHM oRK (liftHCKA m >>= kE) h os = runHM oC0 (m >>= kR) h os := by
    intro α β m kE kR h os hk
    simp only [runHM, liftHCKA, StateT.run_bind, simulateQ_bind, StateT.run_mk,
      simulateQ_realCKAKeyImpl_liftCKAComp (K := K)]
    exact bind_congr fun ⟨⟨a, h'⟩, os'⟩ => hk a h' os'
  have hebind : ∀ {α β : Type}
      {mE : EM (CKAKeySpec Γ CCoins T I K) (Option Γ) T Sig SS RS M E (CKAUState T I K) α}
      {mR : EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAUState T I K) α}
      {kE : α → EM (CKAKeySpec Γ CCoins T I K) (Option Γ) T Sig SS RS M E (CKAUState T I K) β}
      {kR : α → EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAUState T I K) β},
      (∀ s0, runEM oRK mE s0 = runEM oC0 mR s0) →
      (∀ a s0, runEM oRK (kE a) s0 = runEM oC0 (kR a) s0) →
      ∀ s0, runEM oRK (mE >>= kE) s0 = runEM oC0 (mR >>= kR) s0 := fun hm hk s0 => by
    simp only [runEM_bind, hm s0]; exact bind_congr fun ⟨a, s'⟩ => hk a s'
  have hstartSend : ∀ ctx P t' γv σ r h os,
      runHM oRK ((HkE mo).startSend ctx P t' γv σ r) h os =
        runHM oC0 ((HkU mo).startSend ctx P t' γv σ r) h os := fun ctx P t' γv σ r h os => by
    cases γv with
    | none => simp [hooksCKAUEager, liftHCKA, runHM, simulateQ_realCKAKeyImpl_liftCKAComp]
    | some γ =>
      cases r <;> by_cases ht : t' = mo.tStar <;>
        simp [hooksCKAUEager, liftHCKA, hooksCKAU, cacheCUEager, cacheCU, runHM, ht, StateT.run_bind,
          simulateQ_bind, simulateQ_outerFull_sampleT, simulateQ_realCKAKeyImpl_queryKey]
  have hsendStep : ∀ s₁ P m pair r isChall s0,
      runEM oRK (vSendRecord (HkE mo) Δ2 s₁ P m pair r isChall) s0 =
        runEM oC0 (vSendRecord (HkU mo) Δ2 s₁ P m pair r isChall) s0 := by
    intro s₁ P m pair r isChall; dsimp only [vSendRecord]
    refine hebind (fun ⟨es, os⟩ => hlift _ _ es os ?_) (fun x => by
      rcases x with _ | ⟨_, _⟩ <;> exact hebind (fun _ => rfl) (fun _ _ => rfl))
    unfold vSend; split_ifs
    · simp only [runHM, StateT.run_bind, simulateQ_bind]
      rw [show (simulateQ (outerFull oRK) (((HkE mo).startSend s₁ P ((s₁.st P).tcur + 1) (s₁.st P).γ
          (s₁.st P).root r).run es.h)).run os =
        (simulateQ (outerFull oC0) (((HkU mo).startSend s₁ P ((s₁.st P).tcur + 1) (s₁.st P).γ
          (s₁.st P).root r).run es.h)).run os from hstartSend s₁ P _ _ _ r es.h os]
      refine bind_congr fun ⟨⟨ans, h₁⟩, os₁⟩ => ?_
      rcases ans with _ | ⟨_, _, _, _⟩
      · simp
      · simp only [pure_bind]
        exact hbind _ _ _ h₁ os₁ fun a _ _ => by rcases a with _ | ⟨_, _⟩ <;> simp [runHM]
    · simp only [pure_bind]
      cases (s₁.st P).vS with
      | none => simp [runHM]
      | some ss => exact hbind _ _ _ es.h os fun a _ _ => by rcases a with _ | ⟨_, _⟩ <;> simp [runHM]
  have hvRecv : ∀ (g : Ctx (Option Γ) T Sig SS RS M E) (P : Party) (c : Header T × E)
      (rec : Option (Record M (Header T × E))) (s0 : ESU × CKA.GameState Γ T),
      runEM oRK (liftH (vRecv (HkE mo) g P (g.st P) c rec)) s0 =
        runEM oC0 (liftH (vRecv (HkU mo) g P (g.st P) c rec)) s0 := by
    intro g P c rec ⟨es, os⟩; apply hlift; dsimp only [vRecv]; split_ifs
    · simp [runHM]
    · cases c.1.2
      · simp [runHM]
      · refine hbind _ _ _ es.h os fun res h₁ os₁ => ?_
        rcases res with _ | _ | ⟨_, _, _⟩
        · simp [runHM]
        · simp [runHM]
        · simp only [pure_bind, update_self]
          exact hbind _ _ _ h₁ os₁ fun a _ _ => by rcases a with _ | _ | ⟨_, _, _⟩ <;> simp [runHM]
    · simp only [pure_bind]
      cases (g.st P).vR c.1.1 with
      | none => simp [runHM]
      | some rs => exact hbind _ _ _ es.h os fun a _ _ => by rcases a with _ | _ | ⟨_, _, _⟩ <;> simp [runHM]
  have hcommit : ∀ ctx P old new pos s0,
      runEM oRK (commitE (HkE mo) ctx P old new pos) s0 =
        runEM oC0 (commitE (HkU mo) ctx P old new pos) s0 := fun ctx P old new pos => by
    dsimp only [commitE]
    refine hebind (fun ⟨es, os⟩ => hlift _ _ es os (by
      simp [hooksCKAUEager, liftHCKA, runHM, simulateQ_realCKAKeyImpl_liftCKAComp (K := K)])) ?_
    rintro (_ | _) <;> [exact hebind (fun _ => rfl) (fun _ _ => rfl); exact fun _ => rfl]
  rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp [runEM, implE, coinsE, outerFull, StateT.run_lift]
  · change runEM oRK (transmitE (HkE mo) Δ2 qep π ⟨P, m, r⟩) s =
      runEM oC0 (transmitE (HkU mo) Δ2 qep π ⟨P, m, r⟩) s
    dsimp only [transmitE]; refine hebind (fun _ => rfl) (fun es => ?_) s
    split_ifs; · exact fun _ => rfl
    rcases es.g.epMgmt Δ2 qep P r.isSome with _ | s₁
    · exact fun _ => rfl
    · dsimp only; split_ifs <;> [exact hebind (fun _ => rfl) (fun _ _ => rfl); exact hsendStep s₁ P m none r false]
  · change runEM oRK (challE (HkE mo) Δ2 qep (Config.priv t) π ⟨P, m₀, m₁, r⟩) s =
      runEM oC0 (challE (HkU mo) Δ2 qep (Config.priv t) π ⟨P, m₀, m₁, r⟩) s
    dsimp only [challE]; refine hebind (fun _ => rfl) (fun es => ?_) s
    cases es.abort || es.g.win
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases es.g.epMgmt Δ2 qep P r.isSome with _ | s₁
      · exact fun _ => rfl
      · dsimp only; split_ifs <;> first
          | exact fun _ => rfl | exact hebind (fun _ => rfl) (fun _ _ => rfl) | exact hsendStep s₁ P _ _ r true
    · simp only [↓reduceIte]; exact fun _ => rfl
  · change runEM oRK (deliverE (HkE mo) fs.maxSkip (Config.priv t) ⟨P, c⟩) s =
      runEM oC0 (deliverE (HkU mo) fs.maxSkip (Config.priv t) ⟨P, c⟩) s
    dsimp only [deliverE]; refine hebind (fun _ => rfl) (fun es => ?_) s
    split_ifs; · exact fun _ => rfl
    rcases es.g.inTransit P.other c with _ | rec
    · exact fun _ => rfl
    · dsimp only; refine hebind (hvRecv es.g P c (some rec)) fun x => ?_
      rcases x with _ | _ | ⟨st', _, _, _⟩
      · exact hebind (fun _ => rfl) (fun _ _ => rfl)
      · dsimp only; split_ifs <;> [exact hebind (fun _ => rfl) (fun _ _ => rfl); exact fun _ => rfl]
      · refine hebind (hcommit es.g P (es.g.st P) st' rec.pos) fun y => ?_
        rcases y with _ | _ <;> [exact fun _ => rfl; exact hebind (fun _ => rfl) (fun _ _ => rfl)]
  · change runEM oRK (injectE (HkE mo) Δ2 qep (Config.priv t) ⟨P, c⟩) s =
      runEM oC0 (injectE (HkU mo) Δ2 qep (Config.priv t) ⟨P, c⟩) s
    dsimp only [injectE]; refine hebind (fun _ => rfl) (fun es => ?_) s
    split_ifs; · exact fun _ => rfl
    refine hebind (hvRecv es.g P c none) fun x => ?_
    rcases x with _ | _ | ⟨st', t', i', _⟩
    · exact hebind (fun _ => rfl) (fun _ _ => rfl)
    · exact fun _ => rfl
    · dsimp only; split_ifs
      · exact fun _ => rfl
      · refine hebind (hcommit es.g P (es.g.st P) st' ⟨P.other, t', i'⟩) fun y => ?_
        rcases y with _ | _ <;> [exact fun _ => rfl; exact hebind (fun _ => rfl) (fun _ _ => rfl)]
      · exact hebind (fun _ => rfl) (fun _ _ => rfl)
      · exact fun _ => rfl
  · change runEM oRK (corrE (HkE mo) π P) s = runEM oC0 (corrE (HkU mo) π P) s
    dsimp only [corrE]; refine hebind (fun _ => rfl) (fun es => ?_) s
    split_ifs
    · exact fun _ => rfl
    · exact hebind (fun _ => rfl) (fun _ _ => rfl)
    · refine hebind (fun ⟨es', os'⟩ => hlift _ _ es' os' (by
        simp [hooksCKAUEager, liftHCKA, runHM, simulateQ_realCKAKeyImpl_liftCKAComp (K := K)])) fun x => ?_
      rcases x with _ | _ <;> exact hebind (fun _ => rfl) (fun _ _ => rfl)

theorem evalDist_branch_redCKAPrivUUniAll_eq_eager (t : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[CKA.branch cka Δcka 0 false (redCKAPrivUUniAll cka prng fs lam Δcka qep t A)] =
    𝒟[do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let k_fs ← ($ᵗ K : ProbComp K)
      let kc₀ ← ($ᵗ KC : ProbComp KC)
      let r ← runHM oEK (initCKAUEager cka prng fs lam (m15 t)) ({}, none)
        (CKA.initState cka kc₀ false, .ready k_fs)
      evalAfterInitU oEK (HkE (m15 t)) Δ2 qep fs.maxSkip t (π15 t) b A r] := by
  let red := redCKAPrivUUniAllEager cka prng fs lam Δcka qep t A
  have hpriv : ∀ {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS VPt C HS : Type}
      (oimpl : QueryImpl tspec (StateT OS ProbComp)) (Δ t : ℕ) (b b' : Bool)
      (es : EState VPt M C HS) (os : OS),
      Prod.fst <$> (simulateQ (outerFull oimpl)
        (if privValidUni Δ t es then pure (b == b') else sampleT Bool)).run os =
      privOutUni Δ t b b' es := fun oimpl Δ t b b' es os => by
    cases hv : privValidUni Δ t es <;> simp [privOutUni, hv, simulateQ_outerFull_sampleT]
  have hengEq : ∀ (b : Bool) (oa : OracleComp ASpec Bool) s,
      evalEngU oRK (HkE (m15 t)) Δ2 qep fs.maxSkip t (π15 t) b oa s =
        evalEngU oC0 (HkU (m15 t)) Δ2 qep fs.maxSkip t (π15 t) b oa s := by
    intro b oa; induction oa using OracleComp.inductionOn with
    | pure b' => intro s; simp [evalEngU, runEM_pure]
    | query_bind q k ih =>
      intro s; rw [evalEngU_query_bind, evalEngU_query_bind, runEM_implE_hooksCKAUEager]
      exact bind_congr fun r => ih r.1 r.2
  have h1 : CKA.branch cka Δcka 0 false (redCKAPrivUUniAll cka prng fs lam Δcka qep t A) =
      (($ᵗ KC : ProbComp KC) >>= fun kc₀ =>
        Prod.fst <$> (simulateQ (outerFull oRK) red).run (CKA.initState cka kc₀ false)) := by
    refine bind_congr fun kc₀ => ?_
    change Prod.fst <$> (simulateQ (outerFull oC0)
      (redCKAPrivUUniAll cka prng fs lam Δcka qep t A)).run (CKA.initState cka kc₀ false) = _
    dsimp only [red]; unfold redCKAPrivUUniAll runCKAUUni redCKAPrivUUniAllEager
    simp only [engRun, simulateQ_bind, StateT.run_bind, bind_assoc,
      simulateQ_outerFull_sampleT, bind_map_left, map_bind]
    refine bind_congr fun b => ?_
    have hinit :
        (simulateQ (outerFull oC0) ((initCKAU cka prng fs lam (m15 t)).run ({}, none))).run
          (CKA.initState cka kc₀ false) =
        (simulateQ (outerFull oRK) ((initCKAUEager cka prng fs lam (m15 t)).run ({}, none))).run
          (CKA.initState cka kc₀ false) := by
      simp only [initCKAUEager, liftHCKA, StateT.run_mk, simulateQ_realCKAKeyImpl_liftCKAComp (K := K)]
    rw [hinit]; refine bind_congr fun ⟨⟨vs, h⟩, os₁⟩ => ?_
    cases vs with
    | none => simp [simulateQ_outerFull_sampleT]
    | some vAvB =>
      rcases vAvB with ⟨vA, vB⟩
      have heng := hengEq b A ({ g := { st := fun P => match P with | .A => vA | .B => vB, b }, h }, os₁)
      simp only [evalEngU, runEM, simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_pure,
        StateT.run_pure, pure_bind, bind_map_left, hpriv] at heng ⊢
      exact heng.symm
  rw [h1]
  have h2 : ∀ kc₀ : KC,
      DEq (Prod.fst <$> (simulateQ (outerFull oRK) red).run (CKA.initState cka kc₀ false))
          (($ᵗ K : ProbComp K) >>= fun k_fs =>
            Prod.fst <$> (simulateQ (outerFull oEK) red).run (CKA.initState cka kc₀ false, .ready k_fs)) := fun kc₀ => by
    rw [← simulateQ_eagerCKAKeyImpl_nonReady (cka := cka) (Δcka := Δcka) 0 _
      (CKA.initState cka kc₀ false, .unknown) trivial]
    simp only [Functor.map_map]
    change DEq (Prod.fst <$> (simulateQ (outerFull oEK) red).run (CKA.initState cka kc₀ false, .unknown)) _
    have hcomm := Comm.simulateQ fillKeyCKA_idem (comm_eagerCKAKeyImpl (cka := cka) (Δcka := Δcka) 0)
      red (CKA.initState cka kc₀ false, .unknown)
    have hdrop : ∀ m : ProbComp (Bool × CKAEagerState Γ T K),
        DEq (Prod.fst <$> (m >>= fillOut (fillKeyCKA (Γ := Γ) (T := T) (K := K)))) (Prod.fst <$> m) := fun m => by
      simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, fillOut, fillSt]
      exact DEq.bind_right m fun z => by
        simpa only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] using
          DEq.bind_const (fillKeyCKA z.2.1 z.2.2) (pure z.1)
    refine (hdrop _).symm.trans ((DEq.map hcomm.symm Prod.fst).trans ?_)
    simp only [fillSt, fillKeyCKA, Functor.map_map, bind_map_left, bind_assoc, map_bind]
    exact DEq.bind_right ($ᵗ K) fun k_fs => by simpa only [map_bind] using hdrop _
  have hunf : ∀ k_fs kc₀,
      Prod.fst <$> (simulateQ (outerFull oEK) red).run (CKA.initState cka kc₀ false, .ready k_fs) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        runHM oEK (initCKAUEager cka prng fs lam (m15 t)) ({}, none)
          (CKA.initState cka kc₀ false, .ready k_fs) >>= fun r =>
        evalAfterInitU oEK (HkE (m15 t)) Δ2 qep fs.maxSkip t (π15 t) b A r) := by
    intro k_fs kc₀; dsimp only [red]; unfold redCKAPrivUUniAllEager
    simp only [engRun, simulateQ_bind, StateT.run_bind, bind_assoc,
      simulateQ_outerFull_sampleT, bind_map_left, map_bind, runHM]
    refine bind_congr fun b => bind_congr fun ⟨⟨vs, h⟩, os₁⟩ => ?_
    cases vs with
    | none => simp [evalAfterInitU, simulateQ_outerFull_sampleT]
    | some vAvB =>
      rcases vAvB with ⟨vA, vB⟩
      simp only [evalAfterInitU, evalEngU, runEM, simulateQ_bind, StateT.run_bind, bind_assoc,
        simulateQ_pure, StateT.run_pure, pure_bind, bind_map_left, hpriv]; rfl
  refine ((DEq.bind_right ($ᵗ KC) h2).trans ((DEq.swap ($ᵗ KC) ($ᵗ K) _).trans ?_)).evalDist_eq
  simp_rw [hunf]
  exact (DEq.bind_right ($ᵗ K) fun k_fs => DEq.swap ($ᵗ KC) ($ᵗ Bool) _).trans (DEq.swap ($ᵗ K) ($ᵗ Bool) _)

/-! ### Part B: Step helpers and invariant projections -/

theorem epStepCtx_st {St : Type} (Δ : ℕ) (g : GameState St M (Header T × E)) (P : Party)
    (bad : Bool) (t' : ℕ) : (epStepCtx Δ g P bad t').st = g.st := by
  simp only [epStepCtx]; split_ifs <;> simp [leak]

theorem midCtx_of_epStepCtx {St : Type} (Δ : ℕ) (g : GameState St M (Header T × E)) (P : Party)
    (bad : Bool) (t' : ℕ) (st₁ : St) :
    { epStepCtx Δ g P bad t' with st := update (epStepCtx Δ g P bad t').st P st₁ } =
      midCtx Δ g P bad t' st₁ := by
  simp only [epStepCtx, midCtx]; split_ifs <;> simp [leak]

section RecvStepLemmas
variable {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS Γv Sv SSv RSv HS : Type}
  {oimpl : QueryImpl tspec (StateT OS ProbComp)}
  {hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}
  {Δ qep maxSkip t : ℕ} {π : Policy} {P : Party} {c : Header T × E}
  {es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS} {os os' : OS} {h' : HS}

theorem deliverE_reject {rec : Record M (Header T × E)}
    (hab : es.abort = false) (hwin : es.g.win = false) (hitr : es.g.inTransit P.other c = some rec)
    (hv : runHM oimpl (vRecv hk es.g P (es.g.st P) c (some rec)) es.h os =
      pure ((some none, h'), os')) :
    runEM oimpl (implE hk Δ qep maxSkip (Config.priv t) π
        (Sum.inr (Sum.inl (Sum.inl (Sum.inr (P, c)))))) (es, os) =
      pure (some .rejected, ({ es with h := h' }, os')) := by
  simp only [runHM] at hv
  simp [runEM, implE, deliverE, Config.priv, StateT_run_liftH, hab, hwin, hitr, hv]

theorem deliverE_accept {rec : Record M (Header T × E)} {st' : VP Γv T Sv SSv RSv}
    {t' i' : ℕ} {m' : M}
    (hab : es.abort = false) (hwin : es.g.win = false) (hitr : es.g.inTransit P.other c = some rec)
    (hv : runHM oimpl (vRecv hk es.g P (es.g.st P) c (some rec)) es.h os =
      pure ((some (some (st', t', i', m')), h'), os'))
    (hcomm : ∀ es', (commitE hk es.g P (es.g.st P) st' rec.pos).run es' =
      pure (some (es.g.accept P st' rec.pos), es')) :
    runEM oimpl (implE hk Δ qep maxSkip (Config.priv t) π
        (Sum.inr (Sum.inl (Sum.inl (Sum.inr (P, c)))))) (es, os) =
      pure (some (.accepted t' i' (if es.g.chall.contains rec.pos then none else some m')),
        ({ es with g := es.g.accept P st' rec.pos, h := h' }, os')) := by
  simp only [runHM] at hv
  simp [runEM, implE, deliverE, Config.priv, StateT_run_liftH,
    hab, hwin, hitr, hv, hcomm]

theorem injectE_reject_none
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hitr : (es.g.inTransit P.other c).isSome = false) (hsafe : es.g.safeInj Δ = true)
    (hv : runHM oimpl (vRecv hk es.g P (es.g.st P) c none) es.h os =
      pure ((some none, h'), os')) :
    runEM oimpl (implE hk Δ qep maxSkip (Config.priv t) π
        (Sum.inr (Sum.inl (Sum.inr (P, c))))) (es, os) =
      pure (some .rejected, ({ es with h := h' }, os')) := by
  simp only [runHM] at hv
  simp [runEM, implE, injectE, StateT_run_liftH, hab, hwin, hitr, hsafe, hv]

theorem injectE_reject_nontriv {st' : VP Γv T Sv SSv RSv} {t' i' : ℕ} {m' : M}
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hitr : (es.g.inTransit P.other c).isSome = false) (hsafe : es.g.safeInj Δ = true)
    (hnot_gt : ¬(qep + 1 < t')) (htriv : es.g.trivial Δ ⟨P.other, t', i'⟩ = false)
    (hv : runHM oimpl (vRecv hk es.g P (es.g.st P) c none) es.h os =
      pure ((some (some (st', t', i', m')), h'), os')) :
    runEM oimpl (implE hk Δ qep maxSkip (Config.priv t) π
        (Sum.inr (Sum.inl (Sum.inr (P, c))))) (es, os) =
      pure (some .rejected, ({ es with h := h' }, os')) := by
  simp only [runHM] at hv
  simp [runEM, implE, injectE, Config.priv, StateT_run_liftH,
    hab, hwin, hitr, hsafe, hnot_gt, htriv, hv]

theorem injectE_accept {st' : VP Γv T Sv SSv RSv} {t' i' : ℕ} {m' : M}
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hitr : (es.g.inTransit P.other c).isSome = false) (hsafe : es.g.safeInj Δ = true)
    (hnot_gt : ¬(qep + 1 < t')) (htriv : es.g.trivial Δ ⟨P.other, t', i'⟩ = true)
    (hv : runHM oimpl (vRecv hk es.g P (es.g.st P) c none) es.h os =
      pure ((some (some (st', t', i', m')), h'), os'))
    (hcomm : ∀ es', (commitE hk es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run es' =
      pure (some (es.g.accept P st' ⟨P.other, t', i'⟩), es')) :
    runEM oimpl (implE hk Δ qep maxSkip (Config.priv t) π
        (Sum.inr (Sum.inl (Sum.inr (P, c))))) (es, os) =
      pure (some (.accepted t' i' (some m')),
        ({ es with g := es.g.accept P st' ⟨P.other, t', i'⟩, h := h' }, os')) := by
  simp only [runHM] at hv
  simp [runEM, implE, injectE, StateT_run_liftH,
    hab, hwin, hitr, hsafe, hnot_gt, htriv, hv, hcomm]

end RecvStepLemmas

section CoupledSteps
variable {t : ℕ} {b : Bool}
  {sL : EState (VP (Option Γ) T Sig SS RS) M (Header T × E) (CKAUState T I K) ×
    CKAEagerState Γ T K}
  {sL_g : StateL Γ T Sig SS RS M E K I} {sR : StateR Γ T Sig K I SS RS M E}

theorem SyncU15.safeCh_eq (hs : SyncU t b sL sL_g sR) (Δ : ℕ) (P : Party) :
    sL.1.g.safeCh Δ P = sR.1.g.safeCh Δ P := by simp [safeCh, hs.tL_eq, hs.epoch_eq]

theorem SyncU15.trivial_eq (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR) (Δ : ℕ) (pos : Pos) :
    sL.1.g.trivial Δ pos = sR.1.g.trivial Δ pos :=
  (by simp [GameState.trivial, hs.comp_eq, hg.comp_eq, hs.trans_eq, hs.tL_eq, hg.tL_eq] :
    sL.1.g.trivial Δ pos = sL_g.1.g.trivial Δ pos).trans (hg.trivial_eq Δ pos)

theorem SyncU15.corrAllowed_eq (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR) (P : Party) :
    sL.1.g.corrAllowed P = sR.1.g.corrAllowed P :=
  (by simp [GameState.corrAllowed, hs.chall_eq, hg.chall_eq, hs.trans_eq, hs.comp_eq, hg.comp_eq] :
    sL.1.g.corrAllowed P = sL_g.1.g.corrAllowed P).trans (hg.corrAllowed_eq P)

theorem leakDoom_eq_of_fields {StL StR : Type} {gL gL' : GameState StL M (Header T × E)}
    {gR gR' : GameState StR M (Header T × E)}
    (hep : gL.epoch = gR.epoch) (hleaks : gL'.leaks = gR'.leaks) (π : Policy) :
    π.leakDoom gL gL' = π.leakDoom gR gR' := by simp [Policy.leakDoom, hep, hleaks]

theorem closeBy_of_det_stepU {q : (ASpec).Domain} {k : (ASpec).Range q → OracleComp ASpec Bool}
    (sL' : SLU) (sR' : SR) (ans : (ASpec).Range q)
    (hL : runEM oEK (implE (HkE (m15 t)) Δ2 qep fs.maxSkip (Config.priv t) (π15 t) q) sL = pure (ans, sL'))
    (hR : runEM oFS (implE (HkF (m15 t)) Δ2 qep fs.maxSkip (Config.priv t) (π15 t) q) sR = pure (ans, sR'))
    (ih : ∀ u sL₁ sR₁, InvU t b sL₁ sR₁ → CBU t b (k u) sL₁ sR₁)
    (hpost : sR'.2.win = true ∨ InvU t b sL' sR') :
    CBU t b (liftM (OracleSpec.query q) >>= k) sL sR := by
  unfold CloseByEngU
  rw [evalEngU_query_bind, evalEngMU_query_bind, evalEngL_liftM_query_bind, hL, hR,
    pure_bind, pure_bind, pure_bind]
  rcases hpost with hwin | hInv'
  · exact closeBy_of_evalDist_eq_one (evalEngL_eq_one_of_win fs _ _ _ _ _ _ (k ans) sR' hwin)
  · exact ih ans sL' sR' hInv'

theorem closeBy_noop_stepU {q : (ASpec).Domain} {k : (ASpec).Range q → OracleComp ASpec Bool}
    (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR) (ans : (ASpec).Range q)
    (hL : runEM oEK (implE (HkE (m15 t)) Δ2 qep fs.maxSkip (Config.priv t) (π15 t) q) sL = pure (ans, sL))
    (hR : runEM oFS (implE (HkF (m15 t)) Δ2 qep fs.maxSkip (Config.priv t) (π15 t) q) sR = pure (ans, sR))
    (ih : ∀ u sL₁ sR₁, InvU t b sL₁ sR₁ → CBU t b (k u) sL₁ sR₁) :
    CBU t b (liftM (OracleSpec.query q) >>= k) sL sR :=
  closeBy_of_det_stepU sL sR ans hL hR ih (Or.inr (Or.inr ⟨sL_g, hg, hs⟩))

theorem closeBy_abort_stepU {q : (ASpec).Domain} {k : (ASpec).Range q → OracleComp ASpec Bool}
    (hg : ActI t b sL_g sR) (ans : (ASpec).Range q)
    (hL : runEM oEK (implE (HkE (m15 t)) Δ2 qep fs.maxSkip (Config.priv t) (π15 t) q) sL =
      pure (ans, ({ sL.1 with abort := true }, sL.2)))
    (hR : runEM oFS (implE (HkF (m15 t)) Δ2 qep fs.maxSkip (Config.priv t) (π15 t) q) sR =
      pure (ans, ({ sR.1 with abort := true }, sR.2)))
    (ih : ∀ u sL₁ sR₁, InvU t b sL₁ sR₁ → CBU t b (k u) sL₁ sR₁) :
    CBU t b (liftM (OracleSpec.query q) >>= k) sL sR :=
  closeBy_of_det_stepU _ _ ans hL hR ih (Or.inr (Or.inl ⟨rfl, rfl, hg.winFS, hg.bFS⟩))

/-! ### Part C: `corrE` -/

theorem SyncU15.afterCorr {hR' : FSS} {osR' : FSOS}
    (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR) (P : Party)
    (hg' : ActI t b ({ sL_g.1 with g := sL_g.1.g.afterCorr P }, sL_g.2)
      ({ sR.1 with g := sR.1.g.afterCorr P, h := hR' }, osR'))
    (hcache : hR'.cache = sR.1.h.cache) :
    SyncU t b ({ sL.1 with g := sL.1.g.afterCorr P }, sL.2)
      ({ sL_g.1 with g := sL_g.1.g.afterCorr P }, sL_g.2)
      ({ sR.1 with g := sR.1.g.afterCorr P, h := hR' }, osR') :=
  have hcompL : (sL.1.g.afterCorr P).comp = (sL_g.1.g.afterCorr P).comp := by
    simp [GameState.afterCorr, leak, hs.trans_eq, hs.comp_eq, hg.comp_eq]
  { abortL := hs.abortL, winL := hs.winL, bL := hs.bL, epoch_eq := hs.epoch_eq, idx_eq := hs.idx_eq
    tL_eq := by simp [GameState.afterCorr, leak, hs.epoch_eq, hs.tL_eq]
    chall_eq := hs.chall_eq, comp_eq := hcompL.trans hg'.comp_eq, maxAcc_eq := hs.maxAcc_eq
    leaks_eq := by simp [GameState.afterCorr, leak, hs.epoch_eq, hs.tL_eq, hs.leaks_eq]
    corrs_eq := by simp [GameState.afterCorr, leak, hs.corrs_eq, hs.epoch_eq]
    trans_eq := hs.trans_eq, idL := hs.idL, tcurL := hs.tcurL, γ_eq := hs.γ_eq
    Tcur_eq := hs.Tcur_eq, root_eq := hs.root_eq, vS_eq := hs.vS_eq, vR_eq := hs.vR_eq
    same_ep_root := hs.same_ep_root
    cacheL_none := fun t' hc => hs.cacheL_none t' (hcache ▸ hc)
    cache_pending := fun t' Tc σc kc ext hlt hc => hs.cache_pending t' Tc σc kc ext hlt (hcache ▸ hc)
    kOpt_eq := hs.kOpt_eq, slot_eq := hs.slot_eq }

theorem reveal_fs_with_cache (hg : ActI t b sL_g sR) (P : Party) (hca : sR.1.g.corrAllowed P = true) :
    ∃ hR' osR',
      runHM oFS ((HkF (m15 t)).reveal sR.1.g P (sR.1.g.st P)) sR.1.h sR.2 = pure ((some (realSt sR P), hR'), osR') ∧
      ActI t b ({ sL_g.1 with g := sL_g.1.g.afterCorr P }, sL_g.2)
        ({ sR.1 with g := sR.1.g.afterCorr P, h := hR' }, osR') ∧ hR'.cache = sR.1.h.cache := by
  cases hext : sR.1.h.ext with
  | some p =>
    rcases p with ⟨ss₀, rs₀⟩
    have hcurSS : curSS sR.1.h sR.2 = ss₀ := by simp [curSS, hext]
    have hcurRS : curRS sR.1.h sR.2 = rs₀ := by simp [curRS, hext]
    refine ⟨sR.1.h, sR.2, ?_, hg.afterCorr_unchanged P hca, rfl⟩
    rcases hvS : (sR.1.g.st P).vS with _ | _ | ss <;> rcases hvR : (sR.1.g.st P).vR t with _ | _ | rs <;>
    · simp [runHM, hooksFS, hext, hvS, hvR, realSt, hcurSS, hcurRS]; congr 1; funext t'
      first | exact hg.vR_map_of_ne_some_none P (by simp [hvR]) rs₀ t'
            | exact ActiveInv.vR_map_some ((sR.1.g.st P).vR t') rs₀
  | none =>
    have hcurSS : curSS sR.1.h sR.2 = sR.2.senderState := by simp [curSS, hext]
    have hcurRS : curRS sR.1.h sR.2 = sR.2.receiverState := by simp [curRS, hext]
    by_cases hvSn : (sR.1.g.st P).vS = some none
    · rcases hg.afterCorr_corruptSender P hca hext hvSn with ⟨hvR, hended, hInv'⟩
      refine ⟨_, _, ?_, hInv', rfl⟩
      simp [runHM, hooksFS, liftF, FSAEAD.corruptSenderQuery, FSAEAD.oracleImpl,
        FSAEAD.corruptSenderImpl, FSAEAD.corruptSender, hext, hvSn, hvR, hended,
        realSt, hcurSS, hcurRS, outerFull]
      congr 1; funext t'; exact hg.vR_map_of_ne_some_none P (by simp [hvR]) sR.2.receiverState t'
    · by_cases hvRn : (sR.1.g.st P).vR t = some none
      · rcases hg.afterCorr_corruptReceiver P hca hext hvRn with ⟨hcr, hInv'⟩
        refine ⟨_, _, ?_, hInv', rfl⟩
        rcases hvS : (sR.1.g.st P).vS with _ | _ | ss <;>
        · first | exact absurd hvS hvSn |
            (simp [runHM, hooksFS, liftF, FSAEAD.corruptReceiverQuery, FSAEAD.oracleImpl,
               FSAEAD.corruptReceiverImpl, hext, hvS, hvRn, hcr, realSt, hcurSS, hcurRS, outerFull]
             congr 1; funext t'; exact ActiveInv.vR_map_some ((sR.1.g.st P).vR t') sR.2.receiverState)
      · refine ⟨sR.1.h, sR.2, ?_, hg.afterCorr_unchanged P hca, rfl⟩
        rcases hvS : (sR.1.g.st P).vS with _ | _ | ss <;> rcases hvR : (sR.1.g.st P).vR t with _ | _ | rs <;>
        · first | exact absurd hvS hvSn | exact absurd hvR hvRn |
            (simp [runHM, hooksFS, hvS, hvR, realSt, hcurSS, hcurRS]; congr 1; funext t'
             exact hg.vR_map_of_ne_some_none P (by simp [hvR]) sR.2.receiverState t')

theorem closeBy_corrEU (P : Party)
    (k : (ASpec).Range (Sum.inr (Sum.inr P)) → OracleComp ASpec Bool)
    (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    (ih : ∀ u sL₁ sR₁, InvU t b sL₁ sR₁ → CBU t b (k u) sL₁ sR₁) :
    CBU t b (liftM (OracleSpec.query (Sum.inr (Sum.inr P))) >>= k) sL sR := by
  have hca_eq := hs.corrAllowed_eq hg P
  cases hca : sR.1.g.corrAllowed P
  · exact closeBy_noop_stepU hg hs none
      (by simp [runEM, implE, corrE, hs.abortL, hs.winL, hca_eq, hca])
      (by simp [runEM, implE, corrE, hg.abortR, hg.winR, hca]) ih
  · have hleaks_corr : (sL.1.g.afterCorr P).leaks = (sR.1.g.afterCorr P).leaks := by
      simp [afterCorr, leak, hs.epoch_eq, hs.tL_eq, hs.leaks_eq]
    have hld_eq := leakDoom_eq_of_fields hs.epoch_eq hleaks_corr (π15 t)
    have hcd_eq : (π15 t).corrDoom sL.1.g P = (π15 t).corrDoom sR.1.g P := by
      simp [Policy.corrDoom, hs.epoch_eq]
    cases hdoom : ((π15 t).leakDoom sR.1.g (sR.1.g.afterCorr P) || (π15 t).corrDoom sR.1.g P)
    · have hreal : realParty (sL.1.g.st P) (sR.1.g.st P).γ (sL.1.g.st P).root
          (sL.1.g.st P).vS (sL.1.g.st P).vR = realSt sR P := by
        simp only [realParty, realSt, hs.idL P, hg.idR P, hs.root_eq P,
          hs.vS_eq P, hg.vS_eq P, hs.vR_eq P, hs.Tcur_eq P, hs.tcurL P, hg.tcurR P]
        congr 1; funext t'; exact hg.vR_eq P t'
      have hrevL : ((HkE (m15 t)).reveal sL.1.g P (sL.1.g.st P)).run sL.1.h =
          pure (some (realSt sR P), sL.1.h) := by
        simp [hooksCKAUEager, liftHCKA, hooksCKAU, liftCKAComp, hs.γ_eq P, hreal]
      rcases reveal_fs_with_cache (cka := cka) (prng := prng) hg P hca with ⟨hR', osR', hrevR, hg', hcache⟩
      simp only [runHM] at hrevR
      exact closeBy_of_det_stepU ({ sL.1 with g := sL.1.g.afterCorr P }, sL.2)
        ({ sR.1 with g := sR.1.g.afterCorr P, h := hR' }, osR') (some (realSt sR P))
        (by simp [runEM, implE, corrE, StateT_run_liftH,
            hs.abortL, hs.winL, hca_eq, hca, hld_eq, hcd_eq, hdoom, hrevL, -Bool.or_eq_true])
        (by simp [runEM, implE, corrE, StateT_run_liftH,
            hg.abortR, hg.winR, hca, hdoom, hrevR, -Bool.or_eq_true])
        ih (Or.inr (Or.inr ⟨_, hg', hs.afterCorr hg P hg' hcache⟩))
    · exact closeBy_abort_stepU hg none
        (by simp [runEM, implE, corrE, abortE,
            hs.abortL, hs.winL, hca_eq, hca, hld_eq, hcd_eq, hdoom, -Bool.or_eq_true])
        (by simp [runEM, implE, corrE, abortE,
            hg.abortR, hg.winR, hca, hdoom, -Bool.or_eq_true]) ih

/-! ### Part D: `deliverE` and `injectE` -/

theorem prepRecvU (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    (P : Party) (c : Header T × E) (recL recR : Option (Record M (Header T × E))) :
    ((vRecv (HkE (m15 t)) sL.1.g P (sL.1.g.st P) c recL).run sL.1.h = pure (some none, sL.1.h) ∧
     (vRecv (HkF (m15 t)) sR.1.g P (sR.1.g.st P) c recR).run sR.1.h = pure (some none, sR.1.h)) ∨
    ∃ s₁LU s₁L s₁R rsv,
      SteppedVP fs none t sL_g sR P c.1.1 s₁L s₁R ∧ SteppedVPU sL sL_g sR P c.1.1 s₁LU s₁L s₁R ∧
      s₁R.vR c.1.1 = some rsv ∧
      (vRecv (HkE (m15 t)) sL.1.g P (sL.1.g.st P) c recL).run sL.1.h =
        pure (match fs.receive (rsv.getD (curRS sR.1.h sR.2)) c.1 c.2 with
          | none => some none
          | some (v', i, m) =>
            some (some ({ s₁LU with vR := update s₁LU.vR c.1.1 (some v') }, c.1.1, i, m)), sL.1.h) ∧
      (vRecv (HkF (m15 t)) sR.1.g P (sR.1.g.st P) c recR).run sR.1.h =
        (((HkF (m15 t)).fsRecv sR.1.g P c.1.1 rsv c.1 c.2 recR).run sR.1.h >>= fun p =>
          pure (match p.1 with
            | none => none | some none => some none
            | some (some (v', i, m)) =>
              some (some ({ s₁R with vR := update s₁R.vR c.1.1 (some v') }, c.1.1, i, m)), p.2)) := by
  cases hcond : (P.sendsIn c.1.1 || decide (sR.1.g.epoch P + 1 < c.1.1))
  · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hcond
    have hPr : P = Party.receiverOf c.1.1 := (Party.sendsIn_false_iff_receiverOf P c.1.1).mp hcond.1
    rcases eq_or_ne c.1.1 (sR.1.g.epoch P + 1) with ht_succ | ht_ne
    · cases hc2 : c.1.2 with
      | none =>
        left; exact ⟨by simp [vRecv, hs.idL P, hs.tcurL P, hcond.1, ← ht_succ, hc2],
          by simp [vRecv, hg.idR P, hg.tcurR P, hcond.1, ← ht_succ, hc2]⟩
      | some Tn =>
        cases hcache : sR.1.h.cache c.1.1 with
        | none =>
          have hcacheLU := hs.cacheL_none c.1.1 hcache
          left; exact ⟨by simp [vRecv, hooksCKAUEager, liftHCKA, hooksCKAU, liftCKAComp,
              hs.idL P, hs.tcurL P, hcond.1, ← ht_succ, hc2, hcacheLU],
            by simp [vRecv, hooksFS, hg.idR P, hg.tcurR P, hcond.1, ← ht_succ, hc2, hcache]⟩
        | some val =>
          rcases val with ⟨Tc, σc, kc, ext⟩
          rcases hs.cache_pending c.1.1 Tc σc kc ext (by rw [← hPr]; omega) hcache with
            ⟨hsender_root, Ik, hcacheLU, hp1, hp2⟩
          rw [← hPr] at hp1 hp2
          rcases hg.cache_lookup hPr ht_succ hcache with ⟨σL, k₀, hcacheLg, hσL, hrs₀, hext_eq⟩
          rcases eq_or_ne Tc Tn with rfl | hne_T
          · have hPother_root : σc = (sR.1.g.st P.other).root := by
              rw [← hsender_root, hPr, Party.other_receiverOf]
            have hmax : max (sR.1.g.epoch P) c.1.1 = c.1.1 := Nat.max_eq_right (by omega)
            let s₁LU : VPU := { sL.1.g.st P with
              tcur := c.1.1, γ := some (cka.receive (sR.1.g.st P).γ Tc).1, root := σc,
              vR := update (sL.1.g.st P).vR c.1.1 (some (fs.initReceiver k₀)) }
            right
            refine ⟨s₁LU, _, _, if ext then none else some (fs.initReceiver kc),
              hg.steppedVP_advance cka hPr ht_succ hcache hσL hrs₀ hext_eq,
              { idL := hs.idL P, tcurL := by simp [s₁LU, hmax], γ_eq := rfl, Tcur_eq := hs.Tcur_eq P,
                root_eq := rfl, vS_eq := hs.vS_eq P, vR_eq := by simp [s₁LU, hs.vR_eq P],
                step_cases := Or.inr ⟨ht_succ, hPother_root⟩ }, by simp, ?_, ?_⟩
            · have hstartLU :
                  ((HkE (m15 t)).startRecv sL.1.g P c.1.1 (sL.1.g.st P).γ (sL.1.g.st P).root Tc).run sL.1.h =
                  pure (some (some (some (cka.receive (sR.1.g.st P).γ Tc).1, σc, fs.initReceiver k₀)), sL.1.h) := by
                rcases eq_or_ne c.1.1 t with hct | hct
                · subst hct
                  simp [hooksCKAUEager, liftHCKA, hooksCKAU, liftCKAComp, StateT.run_mk, StateT.run_bind,
                    StateT.run_get, pure_bind, hcacheLU, hs.root_eq P, hp1, hs.γ_eq P,
                    hs.kOpt_eq Tc σL k₀ hcacheLg]
                · have hk₀_eq : k₀ = kc := by
                    have hco := hg.cache_other c.1.1 hct; rw [hcache, hcacheLg] at hco
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hco; exact hco.2.2
                  simp [hooksCKAUEager, liftHCKA, hooksCKAU, liftCKAComp, StateT.run_mk, StateT.run_bind,
                    StateT.run_get, pure_bind, hcacheLU, hs.root_eq P, hp1, hs.γ_eq P, hct, hp2 hct, hk₀_eq]
              cases hrecv : fs.receive (fs.initReceiver k₀) c.1 c.2 <;>
              · simp only [vRecv, hs.idL P, hs.tcurL P, hcond.1, ← ht_succ, hc2, Nat.lt_irrefl,
                  decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                  hstartLU, pure_bind, update_self, hrs₀]
                simp [hooksCKAUEager, liftHCKA, hooksCKAU, liftCKAComp, s₁LU, hrecv, hs.idL P]
            · have hstartR :
                  ((HkF (m15 t)).startRecv sR.1.g P c.1.1 (sR.1.g.st P).γ (sR.1.g.st P).root Tc).run sR.1.h =
                  pure (some (some ((cka.receive (sR.1.g.st P).γ Tc).1, σc,
                    if ext then none else some (fs.initReceiver kc))), sR.1.h) := by simp [hooksFS, hcache]
              simp only [vRecv, hg.idR P, hg.tcurR P, hcond.1, ← ht_succ, hc2, Nat.lt_irrefl,
                decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                hstartR, pure_bind, update_self]
              congr 1; funext ⟨res, h'⟩; rcases res with _ | _ | ⟨_, _, _⟩ <;> simp
          · left; exact ⟨by simp [vRecv, hooksCKAUEager, liftHCKA, hooksCKAU, liftCKAComp,
                hs.idL P, hs.tcurL P, hcond.1, ← ht_succ, hc2, hcacheLU, hne_T],
              by simp [vRecv, hooksFS, hg.idR P, hg.tcurR P, hcond.1, ← ht_succ, hc2, hcache, hne_T]⟩
    · have hle : c.1.1 ≤ sR.1.g.epoch P := by omega
      have hmax : max (sR.1.g.epoch P) c.1.1 = sR.1.g.epoch P := Nat.max_eq_left hle
      cases hvR : (sR.1.g.st P).vR c.1.1 with
      | none =>
        have hvRLU : (sL.1.g.st P).vR c.1.1 = none := by rw [hs.vR_eq P, hg.vR_eq P c.1.1, hvR]; rfl
        left; exact ⟨by simp [vRecv, hs.idL P, hs.tcurL P, hcond.1, not_lt.mpr hcond.2, ht_ne, hvRLU],
          by simp [vRecv, hg.idR P, hg.tcurR P, hcond.1, not_lt.mpr hcond.2, ht_ne, hvR]⟩
      | some rsv =>
        have hvRLU : (sL.1.g.st P).vR c.1.1 = some (rsv.getD (curRS sR.1.h sR.2)) := by
          rw [hs.vR_eq P, hg.vR_eq P c.1.1, hvR]; rfl
        right
        refine ⟨sL.1.g.st P, sL_g.1.g.st P, sR.1.g.st P, rsv, hg.steppedVP_stay hPr hle,
          { idL := hs.idL P, tcurL := by rw [hmax, hs.tcurL P], γ_eq := hs.γ_eq P,
            Tcur_eq := hs.Tcur_eq P, root_eq := hs.root_eq P, vS_eq := hs.vS_eq P,
            vR_eq := hs.vR_eq P, step_cases := Or.inl ⟨hle, rfl⟩ }, hvR, ?_, ?_⟩
        · cases hrecv : fs.receive (rsv.getD (curRS sR.1.h sR.2)) c.1 c.2 <;>
            simp [vRecv, hooksCKAUEager, liftHCKA, hooksCKAU, liftCKAComp, hs.idL P, hs.tcurL P,
              hcond.1, not_lt.mpr hcond.2, ht_ne, hvRLU, hrecv]
        · simp only [vRecv, hg.idR P, hg.tcurR P, hcond.1, not_lt.mpr hcond.2, decide_false,
            Bool.or_false, Bool.false_eq_true, ht_ne, ↓reduceIte, StateT.run_bind, pure_bind, hvR]
          congr 1; funext ⟨res, h'⟩; rcases res with _ | _ | ⟨_, _, _⟩ <;> simp
  · left; exact ⟨by simp [vRecv, hs.idL P, hs.tcurL P, hcond, -Bool.or_eq_true],
      by simp [vRecv, hg.idR P, hg.tcurR P, hcond, -Bool.or_eq_true]⟩

theorem StateT_run_commitE_ckau {mo : Mode} {s : Ctx (Option Γ) T Sig SS RS M E} {P : Party}
    {old new : VPU} {pos : Pos} {es : ESU} (hγ : old.γ.isNone = false) :
    (commitE (HkE mo) s P old new pos).run es = pure (some (s.accept P new pos), es) := by
  have hγ_ne : old.γ ≠ none := fun h => by simp [h] at hγ
  simp [commitE, hooksCKAUEager, liftHCKA, hooksCKAU, liftCKAComp, StateT_run_liftH,
    hγ_ne, accept_update_st_self]

theorem SteppedVPU.accept_sync {P : Party} {t' : ℕ} {s₁LU : VPU} {s₁L : VPG} {s₁R : VPR}
    (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    (hs_vp : SteppedVP fs none t sL_g sR P t' s₁L s₁R)
    (hu_vp : SteppedVPU sL sL_g sR P t' s₁LU s₁L s₁R)
    (rs' : RS) (vR_R' : Option RS) (pos : Pos) (hR' : FSS) (osR' : FSOS)
    (hpos_ep : pos.epoch = t') (hcache : hR'.cache = sR.1.h.cache) :
    SyncU t b
      ({ sL.1 with g := sL.1.g.accept P { s₁LU with vR := update s₁LU.vR t' (some rs') } pos }, sL.2)
      ({ sL_g.1 with g := sL_g.1.g.accept P { s₁L with vR := update s₁L.vR t' (some rs') } pos }, sL_g.2)
      ({ sR.1 with g := sR.1.g.accept P { s₁R with vR := update s₁R.vR t' (some vR_R') } pos, h := hR' }, osR') := by
  refine
    { abortL := hs.abortL, winL := hs.winL, bL := hs.bL
      epoch_eq := by simp [accept, delete, hu_vp.tcurL, hs_vp.tcurR, hs.epoch_eq]
      idx_eq := hs.idx_eq, tL_eq := hs.tL_eq
      chall_eq := by simp [accept, delete, hs.chall_eq]
      comp_eq := by simp [accept, delete, hs.comp_eq]
      maxAcc_eq := by simp [accept, delete, hs.maxAcc_eq]
      leaks_eq := hs.leaks_eq, corrs_eq := hs.corrs_eq
      trans_eq := by simp [accept, delete, hs.trans_eq]
      idL := fun Q => by by_cases hQP : Q = P <;> simp [accept, delete, hu_vp.idL, hs.idL, hQP]
      tcurL := fun Q => by by_cases hQP : Q = P <;> simp [accept, delete, hu_vp.tcurL, hpos_ep, hs.tcurL, hQP]
      γ_eq := fun Q => by by_cases hQP : Q = P <;> simp [accept, delete, hu_vp.γ_eq, hs.γ_eq, hQP]
      Tcur_eq := fun Q => by by_cases hQP : Q = P <;> simp [accept, delete, hu_vp.Tcur_eq, hs.Tcur_eq, hQP]
      root_eq := fun Q => by by_cases hQP : Q = P <;> simp [accept, delete, hu_vp.root_eq, hs.root_eq, hQP]
      vS_eq := fun Q => by by_cases hQP : Q = P <;> simp [accept, delete, hu_vp.vS_eq, hs.vS_eq, hQP]
      vR_eq := fun Q => by by_cases hQP : Q = P <;> simp [accept, delete, hu_vp.vR_eq, hs.vR_eq, hQP]
      same_ep_root := ?_, cacheL_none := fun t'' hc => hs.cacheL_none t'' (hcache ▸ hc)
      cache_pending := ?_, kOpt_eq := hs.kOpt_eq, slot_eq := hs.slot_eq }
  · rcases hu_vp.step_cases with ⟨hle, hroot_stay⟩ | ⟨_, hroot_adv⟩
    · have hmax : max (sR.1.g.epoch P) t' = sR.1.g.epoch P := Nat.max_eq_left hle
      intro hepAB
      have hepAB₀ : sR.1.g.epoch .A = sR.1.g.epoch .B := by
        cases P <;> simp [accept, delete, hs_vp.tcurR, hmax, hpos_ep] at hepAB <;> omega
      cases P <;> simp [accept, delete, hroot_stay, hs.same_ep_root hepAB₀]
    · intro _; cases P <;> simp [accept, delete, Party.other, hroot_adv]
  · rcases hu_vp.step_cases with ⟨hle, hroot_stay⟩ | ⟨ht_succ, _⟩
    · have hmax : max (sR.1.g.epoch P) t' = sR.1.g.epoch P := Nat.max_eq_left hle
      intro t'' Tc σc kc ext hlt hc
      have hep_same : ∀ Q,
          (sR.1.g.accept P { s₁R with vR := update s₁R.vR t' (some vR_R') } pos).epoch Q = sR.1.g.epoch Q :=
        fun Q => by by_cases hQP : Q = P <;> simp [accept, delete, hpos_ep, hmax, hQP]
      have hroot_same : ∀ Q,
          ((sR.1.g.accept P { s₁R with vR := update s₁R.vR t' (some vR_R') } pos).st Q).root = (sR.1.g.st Q).root :=
        fun Q => by by_cases hQP : Q = P <;> simp [accept, delete, hroot_stay, hQP]
      rw [hep_same] at hlt; simp only [hroot_same]; exact hs.cache_pending t'' Tc σc kc ext hlt (hcache ▸ hc)
    · intro t'' Tc σc kc ext hlt hc; exfalso
      have hle_max := (hg.cache_some_le_maxEp t'' (by rw [← hcache, hc]; simp)).2
      have hmax_t : max (sR.1.g.epoch P) t' = t' := Nat.max_eq_right (by omega)
      set epM := max (sR.1.g.epoch .A) (sR.1.g.epoch .B)
      have hepM_eq : epM = t' := by
        have hSe := hg.sender_epoch; have hRe := hg.receiver_epoch; have hle_vp := hs_vp.t'_le_maxEp
        change t' ≤ epM at hle_vp; change sR.1.g.epoch (Party.senderOf epM) = epM at hSe
        change sR.1.g.epoch (Party.receiverOf epM) = epM ∨ (1 ≤ epM ∧ sR.1.g.epoch (Party.receiverOf epM) + 1 = epM) at hRe
        rcases Party.eq_senderOf_or_receiverOf P epM with hPs | hPr <;> [rw [hPs, hSe] at ht_succ; rw [hPr] at ht_succ] <;> omega
      have hPother_ep : sR.1.g.epoch P.other = t' := by
        have : epM = sR.1.g.epoch .A ∨ epM = sR.1.g.epoch .B := max_choice _ _
        cases P <;> simp only [Party.other] <;> omega
      have hep_new : ∀ Q,
          (sR.1.g.accept P { s₁R with vR := update s₁R.vR t' (some vR_R') } pos).epoch Q = t' := fun Q => by
        rcases eq_or_ne Q P with rfl | hne
        · simp [accept, delete, hmax_t, hpos_ep]
        · have hQP : Q = P.other := by cases Q <;> cases P <;> first | exact absurd rfl hne | rfl
          subst hQP; simp [accept, delete, hne, hPother_ep]
      change (sR.1.g.accept P _ pos).epoch (Party.receiverOf t'') < t'' at hlt
      rw [hep_new] at hlt; change t'' ≤ epM at hle_max; omega

theorem vRecv_nonExtNone (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    {P : Party} {c : Header T × E} {recL recR : Option (Record M (Header T × E))}
    {s₁LU : VPU} {s₁L : VPG} {s₁R : VPR} {rsv : Option RS}
    (hs_vp : SteppedVP fs none t sL_g sR P c.1.1 s₁L s₁R)
    (hu_vp : SteppedVPU sL sL_g sR P c.1.1 s₁LU s₁L s₁R) (hvR_R : s₁R.vR c.1.1 = some rsv)
    (hvL : (vRecv (HkE (m15 t)) sL.1.g P (sL.1.g.st P) c recL).run sL.1.h =
      pure (match fs.receive (rsv.getD (curRS sR.1.h sR.2)) c.1 c.2 with
        | none => some none
        | some (v', i, m) =>
          some (some ({ s₁LU with vR := update s₁LU.vR c.1.1 (some v') }, c.1.1, i, m)), sL.1.h))
    (hvR : (vRecv (HkF (m15 t)) sR.1.g P (sR.1.g.st P) c recR).run sR.1.h =
      (((HkF (m15 t)).fsRecv sR.1.g P c.1.1 rsv c.1 c.2 recR).run sR.1.h >>= fun p =>
        pure (match p.1 with
          | none => none | some none => some none
          | some (some (v', i, m)) =>
            some (some ({ s₁R with vR := update s₁R.vR c.1.1 (some v') }, c.1.1, i, m)), p.2)))
    (hnot_main : ¬(t = c.1.1 ∧ sR.1.h.ext = none)) :
    (runHM oEK (vRecv (HkE (m15 t)) sL.1.g P (sL.1.g.st P) c recL) sL.1.h sL.2 =
        pure ((some none, sL.1.h), sL.2) ∧
     runHM oFS (vRecv (HkF (m15 t)) sR.1.g P (sR.1.g.st P) c recR) sR.1.h sR.2 =
        pure ((some none, sR.1.h), sR.2)) ∨
    ∃ (rs' : RS) (vR_R' : Option RS) (i' : ℕ) (m' : M) (hR' : FSS),
      let stLU' := { s₁LU with vR := update s₁LU.vR c.1.1 (some rs') }
      let stR' := { s₁R with vR := update s₁R.vR c.1.1 (some vR_R') }
      runHM oEK (vRecv (HkE (m15 t)) sL.1.g P (sL.1.g.st P) c recL) sL.1.h sL.2 =
        pure ((some (some (stLU', c.1.1, i', m')), sL.1.h), sL.2) ∧
      runHM oFS (vRecv (HkF (m15 t)) sR.1.g P (sR.1.g.st P) c recR) sR.1.h sR.2 =
        pure ((some (some (stR', c.1.1, i', m')), hR'), sR.2) ∧
      (sR.1.g.trivial Δ2 ⟨P.other, c.1.1, i'⟩ = false → hR' = sR.1.h) ∧
      (∀ idx : ℕ, let pos : Pos := ⟨P.other, c.1.1, idx⟩
        InvU t b ({ sL.1 with g := sL.1.g.accept P stLU' pos }, sL.2)
          ({ sR.1 with g := sR.1.g.accept P stR' pos, h := hR' }, sR.2)) := by
  rcases eq_or_ne t c.1.1 with rfl | hne_t
  · cases hext : sR.1.h.ext with
    | none => exact absurd ⟨rfl, hext⟩ hnot_main
    | some val =>
      rcases val with ⟨ss_val, rs_val⟩
      have hvR_t := hs_vp.vR_t_receiver hs_vp.P_eq
      simp only [Nat.le_max_right, ↓reduceIte, hvR_R] at hvR_t; cases hvR_t
      have hcurRS : (none : Option RS).getD (curRS sR.1.h sR.2) = rs_val := by simp [curRS, hext]
      have hfs_ext := hooksFS_fsRecv_ext_some cka prng fs Δcka (m15 c.1.1) 0
        sR.1.g P c.1.1 c.1 c.2 recR sR.1.h ss_val rs_val hext
      cases hrecv : fs.receive rs_val c.1 c.2 with
      | none =>
        exact Or.inl ⟨by simp [runHM, hvL, hcurRS, hrecv], by simp [runHM, hvR, hfs_ext, hrecv]⟩
      | some val =>
        rcases val with ⟨rs', i', m'⟩
        refine Or.inr ⟨rs', none, i', m', { sR.1.h with ext := some (ss_val, rs') },
          by simp [runHM, hvL, hcurRS, hrecv], by simp [runHM, hvR, hfs_ext, hrecv],
          fun hf => absurd (hg.trivial_of_ext_some P.other i' (by simp [hext])) (by simp [hf]), fun idx =>
          Or.inr ⟨_, hs_vp.accept_t_ext_some hg ss_val rs_val rs' idx hext,
            hu_vp.accept_sync hg hs hs_vp rs' none ⟨P.other, c.1.1, idx⟩ _ sR.2 rfl rfl⟩⟩
  · rcases Option.isSome_iff_exists.mp (hs_vp.vR_other c.1.1 rsv hne_t.symm hvR_R).1 with ⟨rs, rfl⟩
    cases hrecv : fs.receive rs c.1 c.2 with
    | none =>
      exact Or.inl ⟨by simp [runHM, hvL, hrecv], by simp [runHM, hvR, hooksFS_fsRecv_some, hrecv]⟩
    | some val =>
      rcases val with ⟨rs', i', m'⟩
      refine Or.inr ⟨rs', some rs', i', m', sR.1.h,
        by simp [runHM, hvL, hrecv], by simp [runHM, hvR, hooksFS_fsRecv_some, hrecv], fun _ => rfl, fun idx =>
        Or.inr ⟨_, hs_vp.accept_other hg hne_t.symm rs' idx,
          hu_vp.accept_sync hg hs hs_vp rs' (some rs') ⟨P.other, c.1.1, idx⟩ sR.1.h sR.2 rfl rfl⟩⟩

theorem closeBy_deliverEU (P : Party) (c : Header T × E)
    (k : (ASpec).Range (Sum.inr (Sum.inl (Sum.inl (Sum.inr (P, c))))) → OracleComp ASpec Bool)
    (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    (ih : ∀ u sL₁ sR₁, InvU t b sL₁ sR₁ → CBU t b (k u) sL₁ sR₁) :
    CBU t b (liftM (OracleSpec.query (Sum.inr (Sum.inl (Sum.inl (Sum.inr (P, c)))))) >>= k) sL sR := by
  have hγ_none : (sL.1.g.st P).γ.isNone = false := by simp [hs.γ_eq P]
  have hitr_u : sL.1.g.inTransit P.other c = sL_g.1.g.inTransit P.other c := by simp [inTransit, hs.trans_eq]
  have hmap := hg.inTransit_map_eq P.other c
  cases hitr : sR.1.g.inTransit P.other c with
  | none =>
    rw [hitr, Option.map_none, Option.map_eq_none_iff] at hmap
    exact closeBy_noop_stepU hg hs none
      (by simp [runEM, implE, deliverE, hs.abortL, hs.winL, hitr_u, hmap])
      (by simp [runEM, implE, deliverE, hg.abortR, hg.winR, hitr]) ih
  | some rR =>
    rw [hitr, Option.map_some, Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨rL, hitrL, hr_eq⟩
    have hitrL' : sL.1.g.inTransit P.other c = some rL := hitr_u.trans hitrL
    have hrpos_eq : rL.pos = rR.pos := by injection hr_eq
    have hr_pred := List.find?_some hitr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
    have hr_ep : rR.pos.epoch = c.1.1 := by rw [(hg.trans_wf rR (List.mem_of_find?_eq_some hitr)).1, hr_pred.2]
    have hr_pos : rR.pos = ⟨P.other, c.1.1, rR.pos.idx⟩ := by
      rcases rR with ⟨⟨s, e, i⟩, msg, ct⟩; exact congrArg₂ (Pos.mk · · i) hr_pred.1 hr_ep
    have hcommL : ∀ st' es', (commitE (HkE (m15 t)) sL.1.g P (sL.1.g.st P) st' rL.pos).run es' =
        pure (some (sL.1.g.accept P st' rL.pos), es') := fun _ _ => StateT_run_commitE_ckau hγ_none
    have hcommR : ∀ st' es', (commitE (HkF (m15 t)) sR.1.g P (sR.1.g.st P) st' rR.pos).run es' =
        pure (some (sR.1.g.accept P st' rR.pos), es') := fun st' es' =>
      StateT_run_commitE_fs cka prng fs Δcka (m15 t) 0 sR.1.g P (sR.1.g.st P) st' rR.pos es'
    rcases prepRecvU (cka := cka) (prng := prng) hg hs P c (some rL) (some rR) with
      ⟨hvL, hvR⟩ | ⟨s₁LU, s₁L, s₁R, rsv, hs_vp, hu_vp, hvR_R, hvL, hvR⟩
    · exact closeBy_noop_stepU hg hs (some .rejected)
        (deliverE_reject hs.abortL hs.winL hitrL' (by simp [runHM, hvL]))
        (deliverE_reject hg.abortR hg.winR hitr (by simp [runHM, hvR])) ih
    · by_cases hmain : t = c.1.1 ∧ sR.1.h.ext = none
      · rcases hmain with ⟨rfl, hext⟩
        have hvR_t := hs_vp.vR_t_receiver hs_vp.P_eq
        simp only [Nat.le_max_right, ↓reduceIte, hvR_R] at hvR_t; cases hvR_t
        have hcurRS : (none : Option RS).getD (curRS sR.1.h sR.2) = sR.2.receiverState := by simp [curRS, hext]
        have hended : sR.2.ended = false := (hg.ext_none hext).1
        rcases hg.inTransit_deliver_t hs_vp.P_eq rfl hext hitr with ⟨_, hfs_find, r_fs, hr_fs, hidx_eq, hchall_eq⟩
        have hfs_del := hooksFS_fsRecv_deliver cka prng fs Δcka (m15 c.1.1) 0
          sR.1.g P c.1.1 c.1 c.2 rR sR.1.h rR.pos.idx c.1 c.2 hext hfs_find
        cases hrecv : fs.receive sR.2.receiverState c.1 c.2 with
        | none =>
          let win' := sR.2.win ||
            (!sR.2.isCompromised r_fs.idx && decide (r_fs.idx ≤ sR.2.receiverIdx + fs.maxSkip + 1))
          refine closeBy_of_det_stepU sL (sR.1, { sR.2 with win := win' }) (some .rejected)
            (deliverE_reject hs.abortL hs.winL hitrL' (by simp [runHM, hvL, hcurRS, hrecv]))
            (deliverE_reject hg.abortR hg.winR hitr (by
              simp [runHM, hvR, hfs_del, liftF, FSAEAD.deliverQuery, FSAEAD.oracleImpl,
                FSAEAD.deliverImpl, FSAEAD.deliver, outerFull, hended, hr_fs, hrecv, win'])) ih ?_
          cases hwin' : win'
          · right
            have hos : { sR.2 with win := false } = sR.2 := by have hw := hg.winFS; revert hw; cases sR.2; rintro rfl; rfl
            rw [hos]; exact Or.inr ⟨sL_g, hg, hs⟩
          · exact Or.inl rfl
        | some val =>
          rcases val with ⟨rs', i', m'⟩
          let win' := sR.2.win || ((!sR.2.isCompromised r_fs.idx &&
            decide (r_fs.idx ≤ sR.2.receiverIdx + fs.maxSkip + 1)) && (i' != r_fs.idx || m' != r_fs.msg))
          let stLU' := { s₁LU with vR := update s₁LU.vR c.1.1 (some rs') }
          let stR' := { s₁R with vR := update s₁R.vR c.1.1 (some none) }
          let hR' := { sR.1.h with fsTrans := sR.1.h.fsTrans.filter (·.1 != rR.pos.idx) }
          let osR' := ({ sR.2 with
            receiverState := rs', receiverIdx := max sR.2.receiverIdx i', win := win' }).removeFromTransit rR.pos.idx
          let mR' := if rR.pos ∈ sR.1.g.chall then rR.msg else m'
          have hvL' : runHM oEK (vRecv (HkE (m15 c.1.1)) sL.1.g P (sL.1.g.st P) c (some rL)) sL.1.h sL.2 =
              pure ((some (some (stLU', c.1.1, i', m')), sL.1.h), sL.2) := by
            simp [runHM, hvL, hcurRS, hrecv, stLU']
          have hvR' : runHM oFS (vRecv (HkF (m15 c.1.1)) sR.1.g P (sR.1.g.st P) c (some rR)) sR.1.h sR.2 =
              pure ((some (some (stR', c.1.1, i', mR')), hR'), osR') := by
            by_cases hch : rR.pos ∈ sR.1.g.chall <;>
              simp [runHM, hvR, hfs_del, liftF, FSAEAD.deliverQuery, FSAEAD.oracleImpl, FSAEAD.deliverImpl,
                FSAEAD.deliver, outerFull, hended, hr_fs, hrecv, hidx_eq, hchall_eq, hch, win', stR', hR', osR', mR']
          have hm_eq : (if sR.1.g.chall.contains rR.pos then none else some mR') =
              (if sR.1.g.chall.contains rR.pos then none else some m') := by
            by_cases hch : rR.pos ∈ sR.1.g.chall <;> simp [mR', hch]
          refine closeBy_of_det_stepU ({ sL.1 with g := sL.1.g.accept P stLU' rR.pos }, sL.2)
            ({ sR.1 with g := sR.1.g.accept P stR' rR.pos, h := hR' }, osR')
            (some (.accepted c.1.1 i' (if sR.1.g.chall.contains rR.pos then none else some m')))
            (by simpa only [hs.chall_eq, hrpos_eq] using deliverE_accept hs.abortL hs.winL hitrL' hvL' (hcommL stLU'))
            (by simpa only [hm_eq] using deliverE_accept hg.abortR hg.winR hitr hvR' (hcommR stR')) ih ?_
          cases hwin' : win'
          · right; have hg' := hs_vp.accept_t_ext_none hg rs' i' rR.pos.idx win' hwin' hext
            dsimp only at hg'; rw [← hr_pos] at hg'
            exact Or.inr ⟨_, hg', hu_vp.accept_sync hg hs hs_vp rs' none rR.pos hR' osR' hr_ep rfl⟩
          · left; simp [osR', FSAEAD.State.removeFromTransit, hwin']
      · rcases vRecv_nonExtNone hg hs hs_vp hu_vp hvR_R hvL hvR hmain with
          ⟨hvL', hvR'⟩ | ⟨rs', vR_R', i', m', hR', hvL', hvR', _, hInv'⟩
        · exact closeBy_noop_stepU hg hs (some .rejected)
            (deliverE_reject hs.abortL hs.winL hitrL' hvL') (deliverE_reject hg.abortR hg.winR hitr hvR') ih
        · have hInvR := hInv' rR.pos.idx; dsimp only at hInvR; rw [← hr_pos] at hInvR
          exact closeBy_of_det_stepU _ _ _
            (by simpa only [hs.chall_eq, hrpos_eq] using deliverE_accept hs.abortL hs.winL hitrL' hvL' (hcommL _))
            (deliverE_accept hg.abortR hg.winR hitr hvR' (hcommR _)) ih (Or.inr hInvR)

theorem closeBy_injectEU (P : Party) (c : Header T × E)
    (k : (ASpec).Range (Sum.inr (Sum.inl (Sum.inr (P, c)))) → OracleComp ASpec Bool)
    (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    (ih : ∀ u sL₁ sR₁, InvU t b sL₁ sR₁ → CBU t b (k u) sL₁ sR₁) :
    CBU t b (liftM (OracleSpec.query (Sum.inr (Sum.inl (Sum.inr (P, c))))) >>= k) sL sR := by
  have hγ_none : (sL.1.g.st P).γ.isNone = false := by simp [hs.γ_eq P]
  have hitr_eq : (sL.1.g.inTransit P.other c).isSome = (sR.1.g.inTransit P.other c).isSome := by
    simp only [inTransit, hs.trans_eq]; exact hg.inTransit_isSome_eq P.other c
  have hsafe_eq : sL.1.g.safeInj Δ2 = sR.1.g.safeInj Δ2 := by simp [GameState.safeInj, hs.tL_eq, hs.epoch_eq]
  cases hguard : ((sR.1.g.inTransit P.other c).isSome || !sR.1.g.safeInj Δ2)
  · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hguard
    rcases hguard with ⟨hitr, hsafe⟩
    have hitrL := hitr_eq.trans hitr; have hsafeL := hsafe_eq.trans hsafe
    have hcommL : ∀ st' pos es', (commitE (HkE (m15 t)) sL.1.g P (sL.1.g.st P) st' pos).run es' =
        pure (some (sL.1.g.accept P st' pos), es') := fun _ _ _ => StateT_run_commitE_ckau hγ_none
    have hcommR : ∀ st' pos es', (commitE (HkF (m15 t)) sR.1.g P (sR.1.g.st P) st' pos).run es' =
        pure (some (sR.1.g.accept P st' pos), es') := fun st' pos es' =>
      StateT_run_commitE_fs cka prng fs Δcka (m15 t) 0 sR.1.g P (sR.1.g.st P) st' pos es'
    rcases prepRecvU (cka := cka) (prng := prng) hg hs P c none none with
      ⟨hvL, hvR⟩ | ⟨s₁LU, s₁L, s₁R, rsv, hs_vp, hu_vp, hvR_R, hvL, hvR⟩
    · exact closeBy_noop_stepU hg hs (some .rejected)
        (injectE_reject_none hs.abortL hs.winL hitrL hsafeL (by simp [runHM, hvL]))
        (injectE_reject_none hg.abortR hg.winR hitr hsafe (by simp [runHM, hvR])) ih
    · have hnot_gt : ¬(qep + 1 < c.1.1) := by have := hs_vp.t'_le_maxEp; have := hg.maxEp_le_qep; omega
      by_cases hmain : t = c.1.1 ∧ sR.1.h.ext = none
      · rcases hmain with ⟨rfl, hext⟩
        have hvR_t := hs_vp.vR_t_receiver hs_vp.P_eq
        simp only [Nat.le_max_right, ↓reduceIte, hvR_R] at hvR_t; cases hvR_t
        have hcurRS : (none : Option RS).getD (curRS sR.1.h sR.2) = sR.2.receiverState := by simp [curRS, hext]
        have hended : sR.2.ended = false := (hg.ext_none hext).1
        rcases hg.inTransit_inject_t hs_vp.P_eq hext hitr with ⟨hfs_find, hin_any⟩
        have hfs_inj := hooksFS_fsRecv_inject cka prng fs Δcka (m15 c.1.1) 0
          sR.1.g P c.1.1 c.1 c.2 none sR.1.h hext hfs_find
        cases hrecv : fs.receive sR.2.receiverState c.1 c.2 with
        | none =>
          exact closeBy_noop_stepU hg hs (some .rejected)
            (injectE_reject_none hs.abortL hs.winL hitrL hsafeL (by simp [runHM, hvL, hcurRS, hrecv]))
            (injectE_reject_none hg.abortR hg.winR hitr hsafe (by
              simp [runHM, hvR, hfs_inj, liftF, FSAEAD.injectQuery, FSAEAD.oracleImpl,
                FSAEAD.injectImpl, FSAEAD.inject, outerFull, hended, hin_any, hrecv])) ih
        | some val =>
          rcases val with ⟨rs', i', m'⟩
          let stLU' := { s₁LU with vR := update s₁LU.vR c.1.1 (some rs') }
          let stR' := { s₁R with vR := update s₁R.vR c.1.1 (some none) }
          let hR' := { sR.1.h with fsTrans := sR.1.h.fsTrans.filter (·.1 != i') }
          let osR_win := ({ sR.2 with
            receiverState := rs', receiverIdx := max sR.2.receiverIdx i', win := true }).removeFromTransit i'
          let osR_nowin := ({ sR.2 with
            receiverState := rs', receiverIdx := max sR.2.receiverIdx i', win := false }).removeFromTransit i'
          have hvL_acc : runHM oEK (vRecv (HkE (m15 c.1.1)) sL.1.g P (sL.1.g.st P) c none) sL.1.h sL.2 =
              pure ((some (some (stLU', c.1.1, i', m')), sL.1.h), sL.2) := by
            simp [runHM, hvL, hcurRS, hrecv, stLU']
          cases hcomp_i : sR.2.isCompromised i'
          · have hvR_win : runHM oFS (vRecv (HkF (m15 c.1.1)) sR.1.g P (sR.1.g.st P) c none) sR.1.h sR.2 =
                pure ((some (some (stR', c.1.1, i', m')), hR'), osR_win) := by
              simp [runHM, hvR, hfs_inj, liftF, FSAEAD.injectQuery, FSAEAD.oracleImpl, FSAEAD.injectImpl,
                FSAEAD.inject, outerFull, hended, hin_any, hrecv, hcomp_i, stR', hR', osR_win]
            cases htriv : sR.1.g.trivial Δ2 ⟨P.other, c.1.1, i'⟩
            · exact closeBy_of_det_stepU sL ({ sR.1 with h := hR' }, osR_win) (some .rejected)
                (injectE_reject_nontriv hs.abortL hs.winL hitrL hsafeL hnot_gt
                  ((hs.trivial_eq hg _ _).trans htriv) hvL_acc)
                (injectE_reject_nontriv hg.abortR hg.winR hitr hsafe hnot_gt htriv hvR_win)
                ih (Or.inl (by simp [osR_win, FSAEAD.State.removeFromTransit]))
            · exact closeBy_of_det_stepU _ _ _
                (injectE_accept hs.abortL hs.winL hitrL hsafeL hnot_gt
                  ((hs.trivial_eq hg _ _).trans htriv) hvL_acc (hcommL stLU' _))
                (injectE_accept hg.abortR hg.winR hitr hsafe hnot_gt htriv hvR_win (hcommR stR' _))
                ih (Or.inl (by simp [osR_win, FSAEAD.State.removeFromTransit]))
          · have htriv := hg.trivial_of_isCompromised P.other i' hext hcomp_i
            have hvR_nw : runHM oFS (vRecv (HkF (m15 c.1.1)) sR.1.g P (sR.1.g.st P) c none) sR.1.h sR.2 =
                pure ((some (some (stR', c.1.1, i', m')), hR'), osR_nowin) := by
              simp [runHM, hvR, hfs_inj, liftF, FSAEAD.injectQuery, FSAEAD.oracleImpl, FSAEAD.injectImpl,
                FSAEAD.inject, outerFull, hended, hin_any, hrecv, hcomp_i, hg.winFS, stR', hR', osR_nowin]
            exact closeBy_of_det_stepU _ _ _
              (injectE_accept hs.abortL hs.winL hitrL hsafeL hnot_gt
                ((hs.trivial_eq hg _ _).trans htriv) hvL_acc (hcommL stLU' _))
              (injectE_accept hg.abortR hg.winR hitr hsafe hnot_gt htriv hvR_nw (hcommR stR' _))
              ih (Or.inr (Or.inr ⟨_, hs_vp.accept_t_ext_none hg rs' i' i' false rfl hext,
                hu_vp.accept_sync hg hs hs_vp rs' none ⟨P.other, c.1.1, i'⟩ hR' osR_nowin rfl rfl⟩))
      · rcases vRecv_nonExtNone hg hs hs_vp hu_vp hvR_R hvL hvR hmain with
          ⟨hvL', hvR'⟩ | ⟨rs', vR_R', i', m', hR', hvL', hvR', hR_eq, hInv'⟩
        · exact closeBy_noop_stepU hg hs (some .rejected)
            (injectE_reject_none hs.abortL hs.winL hitrL hsafeL hvL')
            (injectE_reject_none hg.abortR hg.winR hitr hsafe hvR') ih
        · cases htriv : sR.1.g.trivial Δ2 ⟨P.other, c.1.1, i'⟩
          · rw [hR_eq htriv] at hvR'
            exact closeBy_noop_stepU hg hs (some .rejected)
              (injectE_reject_nontriv hs.abortL hs.winL hitrL hsafeL hnot_gt
                ((hs.trivial_eq hg _ _).trans htriv) hvL')
              (injectE_reject_nontriv hg.abortR hg.winR hitr hsafe hnot_gt htriv hvR') ih
          · exact closeBy_of_det_stepU _ _ _
              (injectE_accept hs.abortL hs.winL hitrL hsafeL hnot_gt
                ((hs.trivial_eq hg _ _).trans htriv) hvL' (hcommL _ _))
              (injectE_accept hg.abortR hg.winR hitr hsafe hnot_gt htriv hvR' (hcommR _ _))
              ih (Or.inr (hInv' i'))
  · exact closeBy_noop_stepU hg hs none
      (by simp [runEM, implE, injectE, hs.abortL, hs.winL, hitr_eq, hsafe_eq, hguard, -Bool.or_eq_true])
      (by simp [runEM, implE, injectE, hg.abortR, hg.winR, hguard, -Bool.or_eq_true]) ih

/-! ### Part E: `transmitE` and `challE` -/

theorem hooksFS_fsSend_cache_eq (mo : Mode) (g : Ctx Γ T Sig (Option SS) (Option RS) M E)
    (P : Party) (t' : ℕ) (ssv : Option SS) (hdr : Header T) (m : M) (pair : Option (M × M))
    (h : FSS) (os : FSOS) {r : (Option (Option SS × E) × FSS) × FSOS}
    (hmem : r ∈ support (runHM oFS ((HkF mo).fsSend g P t' ssv hdr m pair) h os)) :
    r.1.2.cache = h.cache := by
  rcases r with ⟨⟨res, h'⟩, os'⟩; dsimp only
  cases ssv with
  | some ss => simp [runHM, hooksFS] at hmem; rcases hmem with ⟨⟨_, rfl⟩, _⟩; rfl
  | none =>
    cases hext : h.ext with
    | some val => rcases val with ⟨_, _⟩; simp [runHM, hooksFS, hext] at hmem; rcases hmem with ⟨⟨_, rfl⟩, _⟩; rfl
    | none =>
      by_cases hc : !(g.safeCh Δ2 P) && !h.fsSCorr
      · cases pair <;>
        · simp only [runHM, hooksFS, hext, hc, ↓reduceIte, liftF, StateT.run_bind, simulateQ_bind,
            StateT.run_lift, StateT.run_get, pure_bind, mem_support_bind_iff, Prod.exists] at hmem
          rcases hmem with ⟨a₁, h₁, os₁, hmem₁, hmem₂⟩
          simp [outerFull] at hmem₁; rcases hmem₁ with ⟨_, rfl⟩
          cases a₁ with
          | none => simp at hmem₂; rcases hmem₂ with ⟨⟨_, rfl⟩, _⟩; rfl
          | some _ =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
              simulateQ_bind, StateT.run_modify, StateT.run_lift, StateT.run_pure, simulateQ_pure,
              pure_bind, mem_support_bind_iff, Prod.exists] at hmem₂
            rcases hmem₂ with ⟨a₂, h₂, os₂, hmem₂', hmem₃⟩
            simp [outerFull] at hmem₂'; rcases hmem₂' with ⟨_, rfl⟩
            cases a₂ <;> simp at hmem₃ <;> rcases hmem₃ with ⟨⟨_, rfl⟩, _⟩ <;> rfl
      · cases pair <;>
        · simp only [runHM, hooksFS, hext, hc, Bool.false_eq_true, Bool.not_true, ↓reduceIte, liftF,
            StateT.run_bind, simulateQ_bind, StateT.run_lift, StateT.run_get, pure_bind,
            mem_support_bind_iff, Prod.exists] at hmem
          rcases hmem with ⟨a₂, h₂, os₂, hmem₂', hmem₃⟩
          simp [outerFull] at hmem₂'; rcases hmem₂' with ⟨_, rfl⟩
          cases a₂ <;> simp at hmem₃ <;> rcases hmem₃ with ⟨⟨_, rfl⟩, _⟩ <;> rfl

theorem vSendRecord_fs_stay_preserves (mo : Mode)
    (g gR₀ : Ctx Γ T Sig (Option SS) (Option RS) M E) (P : Party) (mR : M)
    (pair : Option (M × M)) (r : Option CCoins) (bad : Bool) (sR sR' : SR) {c : Header T × E}
    (hid : (g.st P).id = P) (htcur : (g.st P).tcur = g.epoch P) (hPs : P.sendsIn (g.epoch P) = true)
    (hrun : runEM oFS (vSendRecord (HkF mo) Δ2 g P mR pair r bad) ({ sR.1 with g := gR₀ }, sR.2) =
      pure (some c, sR')) :
    sR'.1.h.cache = sR.1.h.cache ∧ ∀ Q, (sR'.1.g.st Q).root = (g.st Q).root := by
  have hPs_next : P.sendsIn ((g.st P).tcur + 1) = false := by rw [htcur, Party.sendsIn_succ, hPs]; rfl
  cases hvS : (g.st P).vS with
  | none =>
    simp [vSendRecord, vSend, hid, hPs_next, hvS, runEM, StateT_run_liftH] at hrun
    rcases hrun with ⟨_, rfl⟩
    exact ⟨rfl, fun Q => by by_cases hQP : Q = P <;> simp [record, hQP]⟩
  | some ssv =>
    have hmem : (some c, sR') ∈ support (runEM oFS (vSendRecord (HkF mo) Δ2 g P mR pair r bad)
        ({ sR.1 with g := gR₀ }, sR.2)) := by rw [hrun]; simp
    simp only [vSendRecord, vSend, hid, hPs_next, Bool.false_eq_true, ↓reduceIte, hvS,
      runEM_liftH_bind, pure_bind, mem_support_bind_iff] at hmem
    rcases hmem with ⟨res, hfs, hmem₂⟩
    have hcache := hooksFS_fsSend_cache_eq mo g P (g.st P).tcur ssv
      ((g.st P).tcur, (g.st P).curCkaMsg) mR pair sR.1.h sR.2 hfs
    rcases res with ⟨⟨_ | ⟨v', e⟩, h'⟩, os'⟩
    · simp [runEM, StateT_run_liftH, abortE] at hmem₂
    · simp [runEM, StateT_run_liftH] at hmem₂; rcases hmem₂ with ⟨_, rfl⟩
      exact ⟨hcache, fun Q => by by_cases hQP : Q = P <;> simp [record, hQP]⟩

theorem SyncU15.of_record_stay {sR' : SR} (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    (P : Party) (vS' : Option SS) (mL : M) (c : Header T × E) (bad : Bool)
    (hg' : ActI t b ({ sL_g.1 with
        g := sL_g.1.g.record Δ2 P { sL_g.1.g.st P with vS := vS' }
          ⟨⟨P, sL_g.1.g.epoch P, sL_g.1.g.idx P + 1⟩, mL, c⟩ bad }, sL_g.2) sR')
    (hcache : sR'.1.h.cache = sR.1.h.cache)
    (hroot_R : ∀ Q, (sR'.1.g.st Q).root = (sR.1.g.st Q).root) :
    SyncU t b
      ({ sL.1 with
          g := sL.1.g.record Δ2 P { sL.1.g.st P with vS := vS' }
            ⟨⟨P, sL.1.g.epoch P, sL.1.g.idx P + 1⟩, mL, c⟩ bad }, sL.2)
      ({ sL_g.1 with
          g := sL_g.1.g.record Δ2 P { sL_g.1.g.st P with vS := vS' }
            ⟨⟨P, sL_g.1.g.epoch P, sL_g.1.g.idx P + 1⟩, mL, c⟩ bad }, sL_g.2) sR' := by
  have hep' : sR'.1.g.epoch = sR.1.g.epoch := by simpa [record, hg.epoch_eq] using hg'.epoch_eq.symm
  exact
    { abortL := hs.abortL, winL := hs.winL, bL := hs.bL
      epoch_eq := by simpa [record, hep'] using hs.epoch_eq
      idx_eq := by simpa [record, hs.epoch_eq, hg.epoch_eq, hs.idx_eq, hg.idx_eq] using hg'.idx_eq
      tL_eq := by simpa [record, hs.tL_eq, hg.tL_eq] using hg'.tL_eq
      chall_eq := by simpa [record, hs.chall_eq, hg.chall_eq, hs.epoch_eq, hg.epoch_eq, hs.idx_eq, hg.idx_eq] using hg'.chall_eq
      comp_eq := by
        have hsafe := hs.safeCh_eq Δ2 P; have hsafeG := hg.safeCh_eq Δ2 P
        simpa [record, hs.comp_eq, hg.comp_eq, hsafe, hsafeG, hs.epoch_eq, hg.epoch_eq, hs.idx_eq, hg.idx_eq] using hg'.comp_eq
      maxAcc_eq := by simpa [record, hs.maxAcc_eq, hg.maxAcc_eq] using hg'.maxAcc_eq
      leaks_eq := by simpa [record, hs.leaks_eq, hg.leaks_eq] using hg'.leaks_eq
      corrs_eq := by simpa [record, hs.corrs_eq, hg.corrs_eq] using hg'.corrs_eq
      trans_eq := by simp [record, hs.trans_eq, hs.epoch_eq, hg.epoch_eq, hs.idx_eq, hg.idx_eq]
      idL := fun Q => by by_cases hQP : Q = P <;> simp [record, hs.idL, hQP]
      tcurL := fun Q => by by_cases hQP : Q = P <;> simp [record, hep', hs.tcurL, hQP]
      γ_eq := fun Q => by rw [← hg'.γ_eq Q]; by_cases hQP : Q = P <;> simp [record, hs.γ_eq, hg.γ_eq, hQP]
      Tcur_eq := fun Q => by rw [← hg'.Tcur_eq Q]; by_cases hQP : Q = P <;> simp [record, hs.Tcur_eq, hg.Tcur_eq, hQP]
      root_eq := fun Q => by rw [hroot_R Q]; by_cases hQP : Q = P <;> simp [record, hs.root_eq, hQP]
      vS_eq := fun Q => by by_cases hQP : Q = P <;> simp [record, hs.vS_eq, hQP]
      vR_eq := fun Q => by by_cases hQP : Q = P <;> simp [record, hs.vR_eq, hQP]
      same_ep_root := fun h => by rw [hroot_R .A, hroot_R .B]; exact hs.same_ep_root (by simpa [hep'] using h)
      cacheL_none := fun t' hc => hs.cacheL_none t' (hcache ▸ hc)
      cache_pending := fun t' Tc σc kc ext hlt hc => by
        simp only [hep', hroot_R] at hlt ⊢; exact hs.cache_pending t' Tc σc kc ext hlt (hcache ▸ hc)
      kOpt_eq := hs.kOpt_eq, slot_eq := hs.slot_eq }

theorem vSend_stay_coupled (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    {P : Party} (hPs : P.sendsIn (sR.1.g.epoch P) = true)
    (mL mR : M) (pair : Option (M × M)) (r : Option CCoins) (bad : Bool)
    (gLU₀ : Ctx (Option Γ) T Sig SS RS M E) (gLg₀ : Ctx Γ T (Option Sig) SS RS M E)
    (gR₀ : Ctx Γ T Sig (Option SS) (Option RS) M E) {c : Header T × E} {sL_g' : SLG} {sR' : SR}
    (hLg : runEM (eagerOracleImpl prng) (vSendRecord (hooksPRNG cka prng fs (m15 t))
      Δ2 sL_g.1.g P mL pair r bad) ({ sL_g.1 with g := gLg₀ }, sL_g.2) = pure (some c, sL_g'))
    (hR : runEM oFS (vSendRecord (HkF (m15 t)) Δ2 sR.1.g P mR pair r bad)
      ({ sR.1 with g := gR₀ }, sR.2) = pure (some c, sR'))
    (hg' : ActI t b sL_g' sR') :
    ∃ sL' : SLU,
      runEM oEK (vSendRecord (HkE (m15 t)) Δ2 sL.1.g P mL pair r bad)
        ({ sL.1 with g := gLU₀ }, sL.2) = pure (some c, sL') ∧ SyncU t b sL' sL_g' sR' := by
  have hPs_next_g : P.sendsIn ((sL_g.1.g.st P).tcur + 1) = false := by rw [hg.tcurL P, Party.sendsIn_succ, hPs]; rfl
  have hPs_next_u : P.sendsIn ((sL.1.g.st P).tcur + 1) = false := by rw [hs.tcurL P, Party.sendsIn_succ, hPs]; rfl
  have hhdr : ((sL.1.g.st P).tcur, (sL.1.g.st P).curCkaMsg) = ((sL_g.1.g.st P).tcur, (sL_g.1.g.st P).curCkaMsg) := by
    rw [hs.tcurL P, hg.tcurL P, hs.Tcur_eq P, hg.Tcur_eq P]
  rcases vSendRecord_fs_stay_preserves (m15 t) sR.1.g gR₀ P mR pair r bad sR sR' (hg.idR P) (hg.tcurR P) hPs hR with
    ⟨hcache, hroot_R⟩
  cases hvSg : (sL_g.1.g.st P).vS with
  | none =>
    have hvSu : (sL.1.g.st P).vS = none := (hs.vS_eq P).trans hvSg
    simp [vSendRecord, vSend, hg.idL P, hPs_next_g, hvSg, runEM, StateT_run_liftH] at hLg
    rcases hLg with ⟨rfl, rfl⟩
    have hstU : { sL.1.g.st P with vS := none } = sL.1.g.st P := by cases h : sL.1.g.st P; simp_all
    have hstG : { sL_g.1.g.st P with vS := none } = sL_g.1.g.st P := by cases h : sL_g.1.g.st P; simp_all
    let rec₀ : Record M (Header T × E) :=
      ⟨⟨P, sL.1.g.epoch P, sL.1.g.idx P + 1⟩, mL, (((sL_g.1.g.st P).tcur, (sL_g.1.g.st P).curCkaMsg), default)⟩
    refine ⟨({ sL.1 with g := sL.1.g.record Δ2 P (sL.1.g.st P) rec₀ bad }, sL.2),
      by simp [vSendRecord, vSend, hs.idL P, hPs_next_u, hvSu, hhdr, runEM, StateT_run_liftH, rec₀], ?_⟩
    simpa [hstU, hstG, rec₀] using hs.of_record_stay hg P none mL
      (((sL_g.1.g.st P).tcur, (sL_g.1.g.st P).curCkaMsg), default) bad (by simpa [hstG] using hg') hcache hroot_R
  | some ss₀ =>
    have hvSu : (sL.1.g.st P).vS = some ss₀ := (hs.vS_eq P).trans hvSg
    have hid_next_g : (sL_g.1.g.st P).id.sendsIn ((sL_g.1.g.st P).tcur + 1) = false := by rw [hg.idL P]; exact hPs_next_g
    have hid_next_u : (sL.1.g.st P).id.sendsIn ((sL.1.g.st P).tcur + 1) = false := by rw [hs.idL P]; exact hPs_next_u
    simp [vSendRecord, vSend, hooksPRNG, hid_next_g, hvSg, runEM, StateT_run_liftH] at hLg
    rcases hLg with ⟨rfl, rfl⟩
    let vS' : Option SS := some (fs.send ss₀ ((sL_g.1.g.st P).tcur, (sL_g.1.g.st P).curCkaMsg) mL).1
    let ct' : Header T × E := (((sL_g.1.g.st P).tcur, (sL_g.1.g.st P).curCkaMsg),
      (fs.send ss₀ ((sL_g.1.g.st P).tcur, (sL_g.1.g.st P).curCkaMsg) mL).2)
    let rec' : Record M (Header T × E) := ⟨⟨P, sL.1.g.epoch P, sL.1.g.idx P + 1⟩, mL, ct'⟩
    exact ⟨({ sL.1 with g := sL.1.g.record Δ2 P { sL.1.g.st P with vS := vS' } rec' bad }, sL.2),
      by simp [vSendRecord, vSend, hooksCKAUEager, liftHCKA, hooksCKAU, liftCKAComp,
        hid_next_u, hvSu, hhdr, runEM, StateT_run_liftH, vS', ct', rec'],
      hs.of_record_stay hg P vS' mL ct' bad hg' hcache hroot_R⟩

theorem SyncU15.advance_sync (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    {P : Party} (hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = true) (bad : Bool)
    (γ' : Γ) (T' : T) (Ik : I) (σL' : Option Sig) (kL : K) (pgL' : EagerState Sig I K)
    (slU' : KeySlot K) (kR : K) (ext : Bool) (kOpt' : Option K) (hR_mid : FSS)
    (hslot' : slU' = pgL'.2)
    (hkR_ne : sR.1.g.epoch P + 1 ≠ t → (prng.up (sR.1.g.st P).root Ik).2 = kR)
    (hkOpt_t : sR.1.g.epoch P + 1 = t → kOpt' = some kL)
    (hkOpt_ne : sR.1.g.epoch P + 1 ≠ t → kOpt' = sL.1.h.2) :
    let t' := sR.1.g.epoch P + 1
    let p := prng.up (sR.1.g.st P).root Ik
    let stLU₁ : VPU := { sL.1.g.st P with root := p.1, vS := some (fs.initSender kL), γ := some γ', curCkaMsg := some T', tcur := t' }
    let stL₁ : VPG := { sL_g.1.g.st P with root := σL', vS := some (fs.initSender kL), γ := γ', curCkaMsg := some T', tcur := t' }
    let stR₁ : VPR := { sR.1.g.st P with
      root := p.1, vS := some (if ext then none else some (fs.initSender kR)),
      γ := γ', curCkaMsg := some T', tcur := t' }
    let hLU' : CKAUState T I K := ({ sL.1.h.1 with cache := update sL.1.h.1.cache t' (some (T', Ik)) }, kOpt')
    let hL' : PRNGState T Sig K := { cache := update sL_g.1.h.cache t' (some (T', σL', kL)) }
    let hR' : FSS := { hR_mid with cache := update sR.1.h.cache t' (some (T', p.1, kR, ext)) }
    SyncU t b ({ sL.1 with g := midCtx Δ2 sL.1.g P bad t' stLU₁, h := hLU' }, (sL.2.1, slU'))
      ({ sL_g.1 with g := midCtx Δ2 sL_g.1.g P bad t' stL₁, h := hL' }, pgL')
      ({ sR.1 with g := midCtx Δ2 sR.1.g P bad t' stR₁, h := hR' }, sR.2) := by
  intro t' p stLU₁ stL₁ stR₁ hLU' hL' hR'
  rcases hg.epoch_of_sendsIn_succ hPs_next with ⟨_, _, hPs1, hepM, hall_ep⟩
  have hsafeL := hs.safeCh_eq Δ2 P; have hsafeG := hg.safeCh_eq Δ2 P
  have hepAB₀ : sR.1.g.epoch .A = sR.1.g.epoch .B := (hall_ep .A).trans (hall_ep .B).symm
  have hroot_all : ∀ Q, (sR.1.g.st Q).root = (sR.1.g.st P).root := fun Q => by
    have hAB := hs.same_ep_root hepAB₀; cases Q <;> cases P <;> simp [hAB]
  exact
    { abortL := hs.abortL
      winL := by simp only [midCtx]; split_ifs <;> simp [leak, hs.winL]
      bL := by simp only [midCtx]; split_ifs <;> simp [leak, hs.bL]
      epoch_eq := by simp [midCtx, hs.epoch_eq]
      idx_eq := by simp [midCtx, hs.idx_eq]
      tL_eq := by simp only [midCtx, hsafeL]; split_ifs <;> simp [leak, hs.tL_eq]
      chall_eq := by simp only [midCtx, hsafeL]; split_ifs <;> simp [leak, hs.chall_eq]
      comp_eq := by simp only [midCtx, hsafeL]; split_ifs <;> simp [leak, hs.comp_eq]
      maxAcc_eq := by simp only [midCtx, hsafeL]; split_ifs <;> simp [leak, hs.maxAcc_eq]
      leaks_eq := by simp only [midCtx, hsafeL]; split_ifs <;> simp [leak, hs.tL_eq, hs.leaks_eq]
      corrs_eq := by simp only [midCtx, hsafeL]; split_ifs <;> simp [leak, hs.corrs_eq]
      trans_eq := by simp only [midCtx, hsafeL, hsafeG]; split_ifs <;> simp [leak, hs.trans_eq]
      idL := fun Q => by by_cases hQP : Q = P <;> simp [midCtx, stLU₁, hs.idL, hQP]
      tcurL := fun Q => by by_cases hQP : Q = P <;> simp [midCtx, stLU₁, hs.tcurL, hQP]
      γ_eq := fun Q => by by_cases hQP : Q = P <;> simp [midCtx, stLU₁, stR₁, hs.γ_eq, hQP]
      Tcur_eq := fun Q => by by_cases hQP : Q = P <;> simp [midCtx, stLU₁, stR₁, hs.Tcur_eq, hQP]
      root_eq := fun Q => by by_cases hQP : Q = P <;> simp [midCtx, stLU₁, stR₁, hs.root_eq, hQP]
      vS_eq := fun Q => by by_cases hQP : Q = P <;> simp [midCtx, stLU₁, stL₁, hs.vS_eq, hQP]
      vR_eq := fun Q => by by_cases hQP : Q = P <;> simp [midCtx, stLU₁, stL₁, hs.vR_eq, hQP]
      same_ep_root := fun hepAB => by exfalso; cases P <;> simp [midCtx, t', hepAB₀] at hepAB
      cacheL_none := fun t'' hc => by
        rcases eq_or_ne t'' t' with rfl | hne
        · simp [hR'] at hc
        · simp only [hR', update_of_ne hne] at hc; simp [hLU', hne, hs.cacheL_none t'' hc]
      cache_pending := fun t'' Tc σc kc ext' hlt hc => by
        rcases eq_or_ne t'' t' with rfl | hne
        · simp only [hR', update_self, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl, rfl⟩
          have hPr_ne : Party.receiverOf t' ≠ P := fun heq => Party.senderOf_ne_receiverOf t' (hPs1.symm.trans heq.symm)
          exact ⟨by simp [midCtx, stR₁, t', ← hPs1], Ik, by simp [hLU'],
            by simp [midCtx, hPr_ne, hroot_all (Party.receiverOf t'), p],
            fun hne_t => by simp [midCtx, hPr_ne, hroot_all (Party.receiverOf t'), hkR_ne hne_t]⟩
        · exfalso; dsimp only at hlt; simp only [hR', update_of_ne hne] at hc
          have hle_max := (hg.cache_some_le_maxEp t'' (by simp [hc])).2; rw [hepM] at hle_max
          have hge : sR.1.g.epoch P ≤ (midCtx Δ2 sR.1.g P bad t' stR₁).epoch (Party.receiverOf t'') := by
            rcases eq_or_ne (Party.receiverOf t'') P with heq | hneP
            · simp [midCtx, heq, t']
            · simp [midCtx, hneP, hall_ep (Party.receiverOf t'')]
          omega
      kOpt_eq := fun Tc σL k₀ hc => by
        rcases eq_or_ne t t' with rfl | hne
        · simp only [hL', update_self, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨_, _, rfl⟩; exact hkOpt_t rfl
        · simp only [hL', update_of_ne hne] at hc
          exact (hkOpt_ne (Ne.symm hne)).trans (hs.kOpt_eq Tc σL k₀ hc)
      slot_eq := hslot' }

theorem closeBy_startSendU (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    {P : Party} (hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = true)
    (hqep : ¬(qep < sR.1.g.epoch P + 1)) (bad : Bool) (r : Option CCoins)
    (s₁_epLU : Ctx (Option Γ) T Sig SS RS M E)
    (s₁_epR : Ctx Γ T Sig (Option SS) (Option RS) M E)
    (fR : (Option (Option Γ × T × Sig × SS) × CKAUState T I K) × CKAEagerState Γ T K → ProbComp Bool)
    (fM fL : (Option (Γ × T × Sig × Option SS) × FSS) × FSOS → ProbComp Bool)
    (hcont : ∀ (γ' : Γ) (T' : T) (σL' : Option Sig) (kL : K) (pgL' : EagerState Sig I K)
        (slU' : KeySlot K) (σR' : Sig) (kR : K) (ext : Bool)
        (hLU' : CKAUState T I K) (hL' : PRNGState T Sig K) (hR' : FSS),
      let t' := sR.1.g.epoch P + 1
      let gMidLU := midCtx Δ2 sL.1.g P bad t'
        { sL.1.g.st P with root := σR', vS := some (fs.initSender kL), γ := some γ', curCkaMsg := some T', tcur := t' }
      let gMidL := midCtx Δ2 sL_g.1.g P bad t'
        { sL_g.1.g.st P with root := σL', vS := some (fs.initSender kL), γ := γ', curCkaMsg := some T', tcur := t' }
      let gMidR := midCtx Δ2 sR.1.g P bad t'
        { sR.1.g.st P with
          root := σR', vS := some (if ext then none else some (fs.initSender kR)),
          γ := γ', curCkaMsg := some T', tcur := t' }
      ActI t b ({ sL_g.1 with g := gMidL, h := hL' }, pgL') ({ sR.1 with g := gMidR, h := hR' }, sR.2) →
      SyncU t b ({ sL.1 with g := gMidLU, h := hLU' }, (sL.2.1, slU'))
        ({ sL_g.1 with g := gMidL, h := hL' }, pgL') ({ sR.1 with g := gMidR, h := hR' }, sR.2) →
      CloseBy (fR ((some (some γ', T', σR', fs.initSender kL), hLU'), (sL.2.1, slU')))
        (fM ((some (γ', T', σR', if ext then none else some (fs.initSender kR)), hR'), sR.2))
        (fL ((some (γ', T', σR', if ext then none else some (fs.initSender kR)), hR'), sR.2))) :
    CloseBy
      (runHM oEK ((HkE (m15 t)).startSend s₁_epLU P (sR.1.g.epoch P + 1)
        (some (sR.1.g.st P).γ) (sR.1.g.st P).root r) sL.1.h sL.2 >>= fR)
      (runHM oFS ((HkF (m15 t)).startSend s₁_epR P (sR.1.g.epoch P + 1)
        (sR.1.g.st P).γ (sR.1.g.st P).root r) sR.1.h sR.2 >>= fM)
      (runHM oFS ((HkF (m15 t)).startSend s₁_epR P (sR.1.g.epoch P + 1)
        (sR.1.g.st P).γ (sR.1.g.st P).root r) sR.1.h sR.2 >>= fL) := by
  have hckau_opt : runHM oEK ((HkE (m15 t)).startSend s₁_epLU P (sR.1.g.epoch P + 1)
      (some (sR.1.g.st P).γ) (sR.1.g.st P).root r) sL.1.h sL.2 =
      optSample CCoins r >>= fun coins =>
        runHM oEK ((HkE (m15 t)).startSend s₁_epLU P (sR.1.g.epoch P + 1)
          (some (sR.1.g.st P).γ) (sR.1.g.st P).root (some coins)) sL.1.h sL.2 := by
    cases r with
    | some coins => simp [optSample]
    | none => simp [optSample, hooksCKAUEager, runHM, StateT.run_bind, simulateQ_bind,
        simulateQ_outerFull_sampleT, bind_map_left]
  rw [hckau_opt, runHM_startSend_fs_eq, bind_assoc, bind_assoc, bind_assoc]
  refine closeBy_bind (optSample CCoins r) fun coins => ?_
  rcases hg.epoch_of_sendsIn_succ hPs_next with ⟨_, _, _, hepM, _⟩
  set c := cka.send (sR.1.g.st P).γ coins; set p := prng.up (sR.1.g.st P).root c.2.2
  have hL_ne : sR.1.g.epoch P + 1 ≠ t →
      runHM oEK ((HkE (m15 t)).startSend s₁_epLU P (sR.1.g.epoch P + 1)
        (some (sR.1.g.st P).γ) (sR.1.g.st P).root (some coins)) sL.1.h sL.2 =
      pure ((some (some c.1, c.2.1, p.1, fs.initSender p.2),
        ({ sL.1.h.1 with cache := update sL.1.h.1.cache (sR.1.g.epoch P + 1) (some (c.2.1, c.2.2)) },
          sL.1.h.2)), (sL.2.1, sL.2.2)) := fun hne => by
    rcases sL.2 with ⟨sc, sl⟩; simp [runHM, hooksCKAUEager, cacheCUEager, hne, c, p]
  have hR_ne : sR.1.g.epoch P + 1 ≠ t →
      runHM oFS ((HkF (m15 t)).startSend s₁_epR P (sR.1.g.epoch P + 1)
        (sR.1.g.st P).γ (sR.1.g.st P).root (some coins)) sR.1.h sR.2 =
      pure ((some (c.1, c.2.1, p.1, if false then none else some (fs.initSender p.2)),
        { sR.1.h with cache := update sR.1.h.cache (sR.1.g.epoch P + 1) (some (c.2.1, p.1, p.2, false)) }),
        sR.2) := fun hne => by
    by_cases hgt : t < sR.1.g.epoch P + 1 <;> simp [runHM, hooksFS, rootFS, extOf, hgt, hne, c, p]
  rcases lt_trichotomy t (sR.1.g.epoch P + 1) with hgt | rfl | hlt
  · have hne : sR.1.g.epoch P + 1 ≠ t := by omega
    rw [hL_ne hne, hR_ne hne, pure_bind, pure_bind, pure_bind]
    exact hcont c.1 c.2.1 (some p.1) p.2 sL_g.2 sL.2.2 p.1 p.2 false _ _ _
      (hg.advance_core hPs_next hqep bad c.1 c.2.1 (some p.1) p.2 sL_g.2 p.1 p.2 false sR.1.h
        (by simp; omega) (fun _ => rfl) (by simp; omega) ⟨rfl, rfl, rfl, rfl⟩
        (fun ht => absurd ht hne) (fun ht => absurd ht (by omega)))
      (hs.advance_sync hg hPs_next bad c.1 c.2.1 c.2.2 (some p.1) p.2 sL_g.2 sL.2.2 p.2 false
        sL.1.h.2 sR.1.h hs.slot_eq (fun _ => rfl) (fun ht => absurd ht hne) (fun _ => rfl))
  · rcases hg.before_t (by rw [hepM]; omega) with
      ⟨_, _, _, _, _, _, _, htableR, hsessR, _, _, _, hextR, k_fs, hslot_g, hosR⟩
    have hslotU : sL.2.2 = .ready k_fs := hs.slot_eq.trans hslot_g
    have hL_eval : runHM oEK ((HkE (m15 (sR.1.g.epoch P + 1))).startSend s₁_epLU P (sR.1.g.epoch P + 1)
        (some (sR.1.g.st P).γ) (sR.1.g.st P).root (some coins)) sL.1.h sL.2 =
      pure ((some (some c.1, c.2.1, p.1, fs.initSender k_fs),
        ({ sL.1.h.1 with cache := update sL.1.h.1.cache (sR.1.g.epoch P + 1) (some (c.2.1, c.2.2)) },
          some k_fs)), (sL.2.1, .done)) := by
      rcases sL with ⟨esL, sc, sl⟩; dsimp only at hslotU ⊢; subst hslotU
      simp [runHM, hooksCKAUEager, cacheCUEager, queryKey, outerFull, eagerCKAKeyImpl, drawKeyCKA, consumeKey, c, p]
    have hR_eval : runHM oFS ((HkF (m15 (sR.1.g.epoch P + 1))).startSend s₁_epR P (sR.1.g.epoch P + 1)
        (sR.1.g.st P).γ (sR.1.g.st P).root (some coins)) sR.1.h sR.2 =
      (($ᵗ K : ProbComp K) >>= fun k =>
        pure ((some (c.1, c.2.1, p.1, if true then none else some (fs.initSender k)),
          { ({ sR.1.h with table := [(c.2.2, k)], sessions := [c.2.2] } : FSS) with
              cache := update sR.1.h.cache (sR.1.g.epoch P + 1) (some (c.2.1, p.1, k, true)) }), sR.2)) := by
      simp [runHM, hooksFS, rootFS, extOf, isExt, lookupF, htableR, hsessR,
        StateT.run_bind, simulateQ_outerFull_sampleT, bind_map_left, c, p]
    rw [hL_eval, hR_eval, pure_bind, bind_assoc, bind_assoc]
    refine closeBy_bind_right_const fun k => ?_; simp only [pure_bind]
    let pgL' : EagerState Sig I K := ({ sL_g.2.1 with prf := true, table := [(c.2.2, k_fs)] }, .done)
    exact hcont c.1 c.2.1 (some p.1) k_fs pgL' .done p.1 k true _ _ _
      (hg.advance_core hPs_next hqep bad c.1 c.2.1 (some p.1) k_fs pgL' p.1 k true
        { sR.1.h with table := [(c.2.2, k)], sessions := [c.2.2] }
        (by simp) (fun hne => absurd rfl hne) (by simp) ⟨rfl, rfl, rfl, rfl⟩
        (fun _ => by simp [hosR, FSAEAD.initState, hextR]) (fun ht => absurd ht (by omega)))
      (hs.advance_sync hg hPs_next bad c.1 c.2.1 c.2.2 (some p.1) k_fs pgL' .done k true
        (some k_fs) { sR.1.h with table := [(c.2.2, k)], sessions := [c.2.2] }
        rfl (fun hne => absurd rfl hne) (fun _ => rfl) (fun hne => absurd rfl hne))
  · have hne : sR.1.g.epoch P + 1 ≠ t := by omega
    rcases hg.before_t (by rw [hepM]; omega) with
      ⟨hbL, hcorrL, hprngL, hprfL, htableL, _, _,
       htableR, hsessR, hfsTransR, hfsCountR, hfsSCorrR, hextR, k_fs, hslot_g, hosR⟩
    rw [hL_ne hne, hR_ne hne, pure_bind, pure_bind, pure_bind]
    let pgL' : EagerState Sig I K := ({ sL_g.2.1 with σ := p.1 }, sL_g.2.2)
    exact hcont c.1 c.2.1 none p.2 pgL' sL.2.2 p.1 p.2 false _ _ _
      (hg.advance_core hPs_next hqep bad c.1 c.2.1 none p.2 pgL' p.1 p.2 false sR.1.h
        (by simp [hne]) (fun _ => rfl) (by simp [hlt]) ⟨rfl, rfl, rfl, rfl⟩ (fun ht => absurd ht hne)
        (fun _ => ⟨hbL, by simpa using hcorrL, hprngL, hprfL, htableL, rfl,
          htableR, hsessR, hfsTransR, hfsCountR, hfsSCorrR, hextR, k_fs, hslot_g, hosR⟩))
      (hs.advance_sync hg hPs_next bad c.1 c.2.1 c.2.2 none p.2 pgL' sL.2.2 p.2 false
        sL.1.h.2 sR.1.h hs.slot_eq (fun _ => rfl) (fun ht => absurd ht hne) (fun _ => rfl))

theorem SyncU15.epMgmt_stay (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    {P : Party} (hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = false) (bad : Bool) :
    P.sendsIn (sR.1.g.epoch P) = true ∧ sL.1.g.epMgmt Δ2 qep P bad = some sL.1.g ∧
    sR.1.g.epMgmt Δ2 qep P bad = some sR.1.g ∧
    (π15 t).leakDoom sL.1.g sL.1.g = (π15 t).leakDoom sR.1.g sR.1.g := by
  rcases hg.epMgmt_stay hPs_next bad with ⟨hPs, _, hepR, _⟩
  have hqep_le : sR.1.g.epoch P ≤ qep := by simpa [epMgmt, hPs_next] using hepR
  exact ⟨hPs, by simp [epMgmt, hs.epoch_eq, hPs_next, hqep_le], hepR,
    leakDoom_eq_of_fields hs.epoch_eq hs.leaks_eq (π15 t)⟩

theorem SyncU15.epMgmt_advance (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    {P : Party} (hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = true)
    (hqep : ¬(qep < sR.1.g.epoch P + 1)) (bad : Bool) :
    let t' := sR.1.g.epoch P + 1
    let s₁_epLU := epStepCtx Δ2 sL.1.g P bad t'
    let s₁_epR := epStepCtx Δ2 sR.1.g P bad t'
    sL.1.g.epMgmt Δ2 qep P bad = some s₁_epLU ∧ sR.1.g.epMgmt Δ2 qep P bad = some s₁_epR ∧
    (π15 t).leakDoom sL.1.g s₁_epLU = (π15 t).leakDoom sR.1.g s₁_epR ∧
    s₁_epLU.safeCh Δ2 P = s₁_epR.safeCh Δ2 P ∧ s₁_epLU.epoch P = t' ∧ s₁_epR.epoch P = t' := by
  intro t' s₁_epLU s₁_epR
  rcases hg.epMgmt_advance hPs_next hqep bad with ⟨_, hepR, _, _, _, hepR_t⟩
  have hsafe := hs.safeCh_eq Δ2 P
  have hleaks : s₁_epLU.leaks = s₁_epR.leaks := by
    simp only [s₁_epLU, s₁_epR, epStepCtx, hsafe]; split_ifs <;> simp [leak, hs.tL_eq, hs.leaks_eq]
  have htL_ep : s₁_epLU.tL = s₁_epR.tL := by
    simp only [s₁_epLU, s₁_epR, epStepCtx, hsafe]; split_ifs <;> simp [leak, hs.tL_eq]
  refine ⟨?_, hepR, leakDoom_eq_of_fields hs.epoch_eq hleaks (π15 t), ?_,
    by simp [s₁_epLU, epStepCtx], hepR_t⟩
  · dsimp only [epMgmt]; simp only [hs.epoch_eq, hPs_next, ↓reduceIte, hqep, s₁_epLU, epStepCtx, t']
    cases (bad && !sL.1.g.safeCh Δ2 P) <;> simp [leak, hs.epoch_eq]
  · simp only [safeCh, htL_ep]; simp [s₁_epLU, s₁_epR, epStepCtx, hs.epoch_eq]

theorem closeBy_vSend_advanceU (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    {P : Party} (hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = true)
    (hqep : ¬(qep < sR.1.g.epoch P + 1)) (mL mR : M) (pair : Option (M × M))
    (r : Option CCoins) (isChall : Bool) (k : Option (Header T × E) → OracleComp ASpec Bool)
    (ih : ∀ u sL₁ sR₁, InvU t b sL₁ sR₁ → CBU t b (k u) sL₁ sR₁)
    (hstay : ∀ (sL_m : SLU) (sL_gm : SLG) (sR_m : SR),
      sR_m.1.g.epoch P = sR.1.g.epoch P + 1 →
      sR_m.1.g.tL = (epStepCtx Δ2 sR.1.g P r.isSome (sR.1.g.epoch P + 1)).tL →
      ActI t b sL_gm sR_m → SyncU t b sL_m sL_gm sR_m →
      ∃ c sL_g' sR',
        runEM (eagerOracleImpl prng) (vSendRecord (hooksPRNG cka prng fs (m15 t))
          Δ2 sL_gm.1.g P mL pair r isChall) ({ sL_gm.1 with g := sL_g.1.g }, sL_gm.2) = pure (some c, sL_g') ∧
        runEM oFS (vSendRecord (HkF (m15 t)) Δ2 sR_m.1.g P mR pair r isChall)
          ({ sR_m.1 with g := sR.1.g }, sR_m.2) = pure (some c, sR') ∧ ActI t b sL_g' sR') :
    let s₁_epLU := epStepCtx Δ2 sL.1.g P r.isSome (sR.1.g.epoch P + 1)
    let s₁_epR := epStepCtx Δ2 sR.1.g P r.isSome (sR.1.g.epoch P + 1)
    CloseBy
      (runEM oEK (vSendRecord (HkE (m15 t)) Δ2 s₁_epLU P mL pair r isChall) sL >>=
        fun x => evalEngU oEK (HkE (m15 t)) Δ2 qep fs.maxSkip t (π15 t) b (k x.1) x.2)
      (runEM oFS (vSendRecord (HkF (m15 t)) Δ2 s₁_epR P mR pair r isChall) sR >>=
        fun x => evalEngMU fs (HkF (m15 t)) Δ2 qep fs.maxSkip t (π15 t) b (k x.1) x.2)
      (runEM oFS (vSendRecord (HkF (m15 t)) Δ2 s₁_epR P mR pair r isChall) sR >>=
        fun x => evalEngL fs (HkF (m15 t)) Δ2 qep fs.maxSkip (Config.priv t) (π15 t) (k x.1) x.2) := by
  intro s₁_epLU s₁_epR
  have hst_u : s₁_epLU.st P = sL.1.g.st P := congrFun (epStepCtx_st _ _ _ _ _) P
  have hst_r : s₁_epR.st P = sR.1.g.st P := congrFun (epStepCtx_st _ _ _ _ _) P
  rw [runEM_vSend_advance _ _ _ _ P mL pair r isChall sL (hst_u ▸ hs.idL P) (by rw [hst_u, hs.tcurL P]; exact hPs_next) (fun _ => rfl),
      runEM_vSend_advance _ _ _ _ P mR pair r isChall sR (hst_r ▸ hg.idR P) (by rw [hst_r, hg.tcurR P]; exact hPs_next) (fun _ => rfl)]
  simp only [hst_u, hst_r, hs.tcurL P, hg.tcurR P, hs.γ_eq P, hs.root_eq P, bind_assoc]
  refine closeBy_startSendU hg hs hPs_next hqep r.isSome r s₁_epLU s₁_epR _ _ _
    fun γ' T' σL' kL pgL' slU' σR' kR ext hLU' hL' hR' hg_mid hs_mid => ?_
  dsimp only; rw [midCtx_of_epStepCtx, midCtx_of_epStepCtx]
  rcases hstay _ _ _ (by simp [midCtx]) (by simp [midCtx, epStepCtx]) hg_mid hs_mid with ⟨c, sL_g', sR', hLg_v, hR_v, hg'⟩
  rcases vSend_stay_coupled hg_mid hs_mid (by simpa [midCtx] using hPs_next) mL mR pair r isChall
      sL.1.g sL_g.1.g sR.1.g hLg_v hR_v hg' with ⟨sL', hLU_v, hs'⟩
  rw [hLU_v, hR_v, pure_bind, pure_bind, pure_bind]; exact ih (some c) sL' sR' (Or.inr ⟨sL_g', hg', hs'⟩)

theorem closeBy_transmitEU (P : Party) (m : M) (r : Option CCoins)
    (k : (ASpec).Range (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (P, m, r)))))) → OracleComp ASpec Bool)
    (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    (ih : ∀ u sL₁ sR₁, InvU t b sL₁ sR₁ → CBU t b (k u) sL₁ sR₁) :
    CBU t b (liftM (OracleSpec.query (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (P, m, r))))))) >>= k) sL sR := by
  have htrL := runEM_implE_transmitE oEK (HkE (m15 t)) Δ2 qep fs.maxSkip (Config.priv t) (π15 t) P m r sL hs.abortL hs.winL
  have htrR := runEM_implE_transmitE oFS (HkF (m15 t)) Δ2 qep fs.maxSkip (Config.priv t) (π15 t) P m r sR hg.abortR hg.winR
  cases hPs_next : P.sendsIn (sR.1.g.epoch P + 1)
  · rcases hs.epMgmt_stay hg hPs_next r.isSome with ⟨hPs, hepLU, hepR, hld_eq⟩
    cases hld : (π15 t).leakDoom sR.1.g sR.1.g
    · rcases hg.vSend_stay_transmit cka prng hPs m r sL_g.1.g sR.1.g with ⟨c, sL_g', sR', hLg_v, hR_v, hg'⟩
      rcases vSend_stay_coupled hg hs hPs m m none r false sL.1.g sL_g.1.g sR.1.g hLg_v hR_v hg' with ⟨sL', hLU_v, hs'⟩
      exact closeBy_of_det_stepU sL' sR' (some c) (by rw [htrL]; simp [hepLU, hld_eq, hld, hLU_v])
        (by rw [htrR]; simp [hepR, hld, hR_v]) ih (Or.inr (Or.inr ⟨sL_g', hg', hs'⟩))
    · exact closeBy_abort_stepU hg none
        (by rw [htrL]; simp [hepLU, hld_eq, hld]) (by rw [htrR]; simp [hepR, hld]) ih
  · by_cases hqep : qep < sR.1.g.epoch P + 1
    · exact closeBy_noop_stepU hg hs none (by rw [htrL]; simp [epMgmt, hs.epoch_eq, hPs_next, hqep])
        (by rw [htrR]; simp [epMgmt, hPs_next, hqep]) ih
    · rcases hs.epMgmt_advance hg hPs_next hqep r.isSome with ⟨hepLU, hepR, hld_eq, _, _, _⟩
      cases hld : (π15 t).leakDoom sR.1.g (epStepCtx Δ2 sR.1.g P r.isSome (sR.1.g.epoch P + 1))
      · unfold CloseByEngU
        rw [evalEngU_query_bind, evalEngMU_query_bind, evalEngL_liftM_query_bind, htrL, htrR]
        simp only [hepLU, hepR, hld_eq, hld, Bool.false_eq_true, ↓reduceIte]
        exact closeBy_vSend_advanceU hg hs hPs_next hqep m m none r false k ih
          fun _ _ _ hep_m _ hg_m _ => hg_m.vSend_stay_transmit cka prng (hep_m ▸ hPs_next) m r sL_g.1.g sR.1.g
      · exact closeBy_abort_stepU hg none
          (by rw [htrL]; simp [hepLU, hld_eq, hld]) (by rw [htrR]; simp [hepR, hld]) ih

theorem closeBy_challEU (P : Party) (m₀ m₁ : M) (r : Option CCoins)
    (k : (ASpec).Range (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (P, m₀, m₁, r)))))) → OracleComp ASpec Bool)
    (hg : ActI t b sL_g sR) (hs : SyncU t b sL sL_g sR)
    (ih : ∀ u sL₁ sR₁, InvU t b sL₁ sR₁ → CBU t b (k u) sL₁ sR₁) :
    CBU t b (liftM (OracleSpec.query (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (P, m₀, m₁, r))))))) >>= k) sL sR := by
  have hchL := runEM_implE_challE oEK (HkE (m15 t)) Δ2 qep fs.maxSkip t (π15 t) P m₀ m₁ r sL hs.abortL hs.winL
  have hchR := runEM_implE_challE oFS (HkF (m15 t)) Δ2 qep fs.maxSkip t (π15 t) P m₀ m₁ r sR hg.abortR hg.winR
  cases hPs_next : P.sendsIn (sR.1.g.epoch P + 1)
  · rcases hs.epMgmt_stay hg hPs_next r.isSome with ⟨hPs, hepLU, hepR, hld_eq⟩
    have hsafe_eq := hs.safeCh_eq Δ2 P
    cases hguard : (!(sR.1.g.safeCh Δ2 P) || !((Config.priv (Msg := M) t).challAllowedIn (sR.1.g.epoch P)))
    · simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Config.priv, beq_iff_eq] at hguard
      rcases hguard with ⟨hsafe, ht_eq⟩
      cases hld : (π15 t).leakDoom sR.1.g sR.1.g
      · rcases hg.vSend_stay_chall cka prng hPs ht_eq hsafe m₀ m₁ r sL_g.1.g sR.1.g with ⟨c, sL_g', sR', hLg_v, hR_v, hg'⟩
        rcases vSend_stay_coupled hg hs hPs (if b then m₁ else m₀) m₀ (some (m₀, m₁)) r true
            sL.1.g sL_g.1.g sR.1.g hLg_v hR_v hg' with ⟨sL', hLU_v, hs'⟩
        exact closeBy_of_det_stepU sL' sR' (some c)
          (by rw [hchL]; simp [hepLU, hsafe_eq, hsafe, hs.epoch_eq, ht_eq, Config.priv, hld_eq, hld, hs.bL, hLU_v])
          (by rw [hchR]; simp [hepR, hsafe, ht_eq, Config.priv, hld, hg.bR, hR_v]) ih (Or.inr (Or.inr ⟨sL_g', hg', hs'⟩))
      · exact closeBy_abort_stepU hg none
          (by rw [hchL]; simp [hepLU, hsafe_eq, hsafe, hs.epoch_eq, ht_eq, Config.priv, hld_eq, hld])
          (by rw [hchR]; simp [hepR, hsafe, ht_eq, Config.priv, hld]) ih
    · exact closeBy_noop_stepU hg hs none
        (by rw [hchL]; simp [hepLU, hsafe_eq, hs.epoch_eq, hguard, -Bool.or_eq_true])
        (by rw [hchR]; simp [hepR, hguard, -Bool.or_eq_true]) ih
  · by_cases hqep : qep < sR.1.g.epoch P + 1
    · exact closeBy_noop_stepU hg hs none (by rw [hchL]; simp [epMgmt, hs.epoch_eq, hPs_next, hqep])
        (by rw [hchR]; simp [epMgmt, hPs_next, hqep]) ih
    · rcases hs.epMgmt_advance hg hPs_next hqep r.isSome with ⟨hepLU, hepR, hld_eq, hsafe_ep, hepLU_t, hepR_t⟩
      set s₁_epLU := epStepCtx Δ2 sL.1.g P r.isSome (sR.1.g.epoch P + 1)
      set s₁_epR := epStepCtx Δ2 sR.1.g P r.isSome (sR.1.g.epoch P + 1)
      cases hguard : (!(s₁_epR.safeCh Δ2 P) || !((Config.priv (Msg := M) t).challAllowedIn (s₁_epR.epoch P)))
      · simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Config.priv, beq_iff_eq] at hguard
        rcases hguard with ⟨hsafe, ht_eq⟩
        cases hld : (π15 t).leakDoom sR.1.g s₁_epR
        · unfold CloseByEngU
          rw [evalEngU_query_bind, evalEngMU_query_bind, evalEngL_liftM_query_bind, hchL, hchR]
          have hguardL : (!(s₁_epLU.safeCh Δ2 P) || !((Config.priv (Msg := M) t).challAllowedIn (s₁_epLU.epoch P))) = false := by
            simp [hsafe_ep, hsafe, hepLU_t, ← hepR_t, ht_eq, Config.priv]
          have hguardR : (!(s₁_epR.safeCh Δ2 P) || !((Config.priv (Msg := M) t).challAllowedIn (s₁_epR.epoch P))) = false := by
            simp [hsafe, ht_eq, Config.priv]
          simp only [hepLU, hepR, hguardL, hguardR, hld_eq, hld, Bool.false_eq_true, ↓reduceIte, hs.bL, hg.bR]
          exact closeBy_vSend_advanceU hg hs hPs_next hqep (if b then m₁ else m₀) m₀ (some (m₀, m₁)) r true k ih
            fun _ _ sR_m hep_m htL_m hg_m _ =>
            hg_m.vSend_stay_chall cka prng (hep_m ▸ hPs_next) (hep_m.trans (hepR_t ▸ ht_eq))
              (by simpa [safeCh, hep_m, htL_m, s₁_epR, epStepCtx] using hsafe) m₀ m₁ r sL_g.1.g sR.1.g
        · exact closeBy_abort_stepU hg none
            (by rw [hchL]; simp [hepLU, hsafe_ep, hsafe, hepLU_t, ← hepR_t, ht_eq, Config.priv, hld_eq, hld])
            (by rw [hchR]; simp [hepR, hsafe, ht_eq, Config.priv, hld]) ih
      · exact closeBy_noop_stepU hg hs none
          (by rw [hchL]; simp [hepLU, hsafe_ep, hepLU_t, ← hepR_t, hguard, -Bool.or_eq_true])
          (by rw [hchR]; simp [hepR, hguard, -Bool.or_eq_true]) ih

end CoupledSteps

/-! ### Part F: Induction over `oa` and init coupling -/

theorem closeBy_evalEngU (t : ℕ) (b : Bool) (oa : OracleComp ASpec Bool) :
    ∀ (sL : SLU) (sR : SR), InvU t b sL sR → CBU t b oa sL sR := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro sL sR hInv; unfold CloseByEngU
    simp only [evalEngU, evalEngMU, simulateQ_pure, runEM_pure, pure_bind]
    refine closeBy_of_eq ?_
    rcases hInv with ⟨habL, habR, hwinFS, _⟩ | ⟨sL_g, hg, hs⟩
    · simp [fsPrivOutUni, privOutUni, privValidUni, habL, habR, hwinFS]
    · simp [fsPrivOutUni, privOutUni, privValidUni, hs.abortL, hg.abortR, hg.winFS,
        canon_eq_of_leaks_eq _ _ _ hs.leaks_eq]
  | query_bind q k ih =>
    intro sL sR hInv
    rcases q with n | q
    · unfold CloseByEngU; rw [evalEngU_query_bind, evalEngMU_query_bind, evalEngL_liftM_query_bind]
      have hL : runEM oEK (implE (HkE ⟨false, none, t⟩) (2 + Δcka) qep fs.maxSkip
          (Config.priv t) (polUni12 Δcka t) (.inl n)) sL =
          (fun u => (u, sL)) <$> (OracleSpec.query (spec := unifSpec) n : ProbComp _) := by
        simp [runEM, implE, coinsE, outerFull, StateT.run_lift, map_eq_bind_pure_comp]
      have hR : runEM oFS (implE (HkF ⟨false, none, t⟩) (2 + Δcka) qep fs.maxSkip
          (Config.priv t) (polUni12 Δcka t) (.inl n)) sR =
          (fun u => (u, sR)) <$> (OracleSpec.query (spec := unifSpec) n : ProbComp _) := by
        simp [runEM, implE, coinsE, outerFull, StateT.run_lift, map_eq_bind_pure_comp]
      rw [hL, hR, bind_map_left, bind_map_left, bind_map_left]
      exact closeBy_bind _ fun u => ih u sL sR hInv
    · rcases hInv with hab | ⟨sL_g, hg, hs⟩
      · rcases q with ((((q | q) | q) | q) | q) <;>
          exact closeBy_of_det_stepU sL sR none
            (by simp [runEM, implE, transmitE, challE, deliverE,
              injectE, corrE, hab.1])
            (by simp [runEM, implE, transmitE, challE, deliverE,
              injectE, corrE, hab.2.1])
            ih (Or.inr (Or.inl hab))
      · rcases q with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
        · exact closeBy_transmitEU P m r k hg hs ih
        · exact closeBy_challEU P m₀ m₁ r k hg hs ih
        · exact closeBy_deliverEU P c k hg hs ih
        · exact closeBy_injectEU P c k hg hs ih
        · exact closeBy_corrEU P k hg hs ih

theorem runHM_initCKAUEager_eq (t : ℕ) (osL : CKAEagerState Γ T K) :
    runHM oEK (initCKAUEager cka prng fs lam ⟨false, none, t⟩) ({}, none) osL =
    (($ᵗ KR : ProbComp KR) >>= fun kr => ($ᵗ KC : ProbComp KC) >>= fun kc =>
      let out := prng.up (prng.init kr) lam
      pure ((some (mkParties (T := T) (some (cka.initA kc)) (some (cka.initB kc))
        out.1 (fs.initSender out.2) (fs.initReceiver out.2)), ({}, none)), osL)) := by
  have hLift : ∀ {α : Type} (x : CKA.AdversaryComp Γ CCoins T I α) (os : CKAEagerState Γ T K),
      (simulateQ (outerFull oEK) (simulateQ (liftCKAImpl (K := K)) x)).run os =
        (fun r => (r.1, (r.2, os.2))) <$> (simulateQ (outerFull oC0) x).run os.1 := by
    intro α x; induction x using OracleComp.inductionOn with
    | pure a => rintro ⟨g, sl⟩; simp
    | query_bind q k ih =>
      rintro ⟨g, sl⟩; rcases q with n | q
      · simp [liftCKAImpl, outerFull, bind_map_left, map_bind]; exact bind_congr fun u => ih u (g, sl)
      · simp [liftCKAImpl, outerFull, eagerCKAKeyImpl, liftCKAM, bind_map_left, map_bind]
        exact bind_congr fun ⟨a, g'⟩ => ih a (g', sl)
  unfold runHM initCKAUEager liftHCKA liftCKAComp; rw [StateT.run_mk, hLift]
  change (fun r => (r.1, r.2, osL.2)) <$>
    (simulateQ (outerFull oC0) ((initCKA cka prng fs lam ⟨false, none, t⟩).run {} >>=
      fun x => pure (x.1, (x.2, none)))).run osL.1 = _
  simp [initCKA, StateT.run_bind, simulateQ_bind, simulateQ_outerFull_sampleT, bind_map_left, map_bind]

end Internal

end PrivL15U

public section

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

/-- Unified Stage-2 Lemma 15 (`0 < t`): the `boolDist` between
`CKA.branch cka Δcka 0 false (redCKAPrivUUniAll ...)` and `FSAEAD.game fs (redFSPrivUni ...)` is at
most `FSAEAD.advantage fs (redFSPrivUniCoin ...)`. -/
theorem boolDist_redCKAPrivUUniAll_redFSPrivUni_le
    (t : ℕ) (ht : 0 < t) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[CKA.branch cka Δcka 0 false
        (redCKAPrivUUniAll cka prng fs lam Δcka qep t A)].boolDist
      𝒟[FSAEAD.game fs (redFSPrivUni cka prng fs lam Δcka qep t A)] ≤
    FSAEAD.advantage fs (redFSPrivUniCoin cka prng fs lam Δcka qep t A) := by
  open PrivL15 PrivL15U in
  rw [evalDist_branch_redCKAPrivUUniAll_eq_eager, evalDist_game_redFSPrivUni,
    advantage_redFSPrivUniCoin]
  refine boolDist_le_of_closeBy (closeBy_bind ($ᵗ Bool) fun b => closeBy_bind ($ᵗ K) fun k_fs => ?_)
  have hdropKC : ∀ {cR : KC → ProbComp Bool} {cM cL : ProbComp Bool},
      (∀ a, CloseBy (cR a) cM cL) → CloseBy (($ᵗ KC : ProbComp KC) >>= cR) cM cL := fun h => by
    have h' := closeBy_bind ($ᵗ KC) h
    unfold CloseBy at h' ⊢; simpa only [OracleComp.evalDist_bind_const] using h'
  refine hdropKC fun kc₀ => ?_
  rw [runHM_initCKAUEager_eq, runHM_initFS_eq, bind_assoc, bind_assoc, bind_assoc]
  refine closeBy_bind ($ᵗ KR) fun kr => ?_
  rw [bind_assoc, bind_assoc, bind_assoc]
  refine closeBy_bind ($ᵗ KC) fun kc => ?_
  set out := prng.up (prng.init kr) lam
  have hnot_gt : ¬(t < 0) := by omega
  have hne0 : 0 ≠ t := by omega
  have hR_body :
      runHM (FSAEAD.oracleImpl fs) (initFSBody cka prng fs lam ⟨false, none, t⟩ 0 kr kc)
        ({} : FSState T Sig K I SS RS E) (FSAEAD.initState fs k_fs b) =
      pure ((some (mkParties (T := T) (cka.initA kc) (cka.initB kc) out.1
        (if false then none else some (fs.initSender out.2))
        (if false then none else some (fs.initReceiver out.2))),
        ({} : FSState T Sig K I SS RS E)), FSAEAD.initState fs k_fs b) := by
    simp [runHM, initFSBody, rootFS, extOf, hnot_gt, hne0, out]
  rw [hR_body]; simp only [pure_bind, evalAfterInitU, evalAfterInitMU, evalAfterInitCoin]
  let pgL : EagerState Sig I K :=
    ({ σ := out.1, b := true, corr := false, prng := false, prf := false, table := [] }, .ready k_fs)
  have hg₀ := ActiveInv.init_mkParties (fs := fs) (Δcka := Δcka) (qep := qep) (tL := none) (t := t)
    (b := b) (cka.initA kc) (cka.initB kc) none out.2 out.1 out.2 false pgL
    ({} : FSState T Sig K I SS RS E) k_fs (by simp; omega) (fun _ => rfl) (by simp [ht]) rfl
    ⟨rfl, rfl, rfl, rfl⟩ (fun ht0 => absurd ht0.symm hne0)
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  exact closeBy_evalEngU t b A _ _ (Or.inr ⟨_, hg₀,
    { abortL := rfl, winL := rfl, bL := rfl, epoch_eq := rfl, idx_eq := rfl, tL_eq := rfl
      chall_eq := rfl, comp_eq := rfl, maxAcc_eq := rfl, leaks_eq := rfl, corrs_eq := rfl
      trans_eq := rfl, idL := fun P => by cases P <;> rfl, tcurL := fun P => by cases P <;> rfl
      γ_eq := fun P => by cases P <;> rfl, Tcur_eq := fun P => by cases P <;> rfl
      root_eq := fun P => by cases P <;> rfl, vS_eq := fun P => by cases P <;> rfl
      vR_eq := fun P => by cases P <;> rfl, same_ep_root := fun _ => rfl
      cacheL_none := fun _ _ => rfl, cache_pending := fun _ _ _ _ _ _ hc => nomatch hc
      kOpt_eq := fun _ _ _ hc => nomatch hc
      slot_eq := rfl }⟩)

end

end CryptoGames.SM.Construction
