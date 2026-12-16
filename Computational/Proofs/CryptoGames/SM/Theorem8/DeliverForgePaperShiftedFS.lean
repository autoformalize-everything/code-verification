/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.HeadlineV1.DeliverForgeShifted -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeFS -- proof-setup: allow-public-import

/-!
# Shifted-Paper Definitions and Hop 3

Defines `trivB1`, the shifted-paper base games, engines, and reductions, and proves
`lemma11_df_shifted_paper`.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory OracleComp OracleSpec

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction
open CryptoGames.LibsignalSM.Proofs.Refinement

/-- `Dir2` (`B1(tStar)`) triviality predicate. -/
@[expose] def trivB1 {St Msg C : Type} (tStar : ℕ) (s : SM.GameState St Msg C) (pos : SM.Pos) :
    Bool :=
  s.trivial 2 pos ||
    (pos.epoch != tStar && decide (pos.epoch < min (s.epoch .A) (s.epoch .B)))

@[simp] theorem trivB1_self_epoch {St Msg C : Type} (tStar : ℕ)
    (s : SM.GameState St Msg C) (pos : SM.Pos) (h : pos.epoch = tStar) :
    trivB1 tStar s pos = s.trivial 2 pos := by
  simp [trivB1, h]

theorem trivB1_of_not_lt_min {St Msg C : Type} (tStar : ℕ)
    (s : SM.GameState St Msg C) (pos : SM.Pos)
    (h : ¬ pos.epoch < min (s.epoch .A) (s.epoch .B)) :
    trivB1 tStar s pos = s.trivial 2 pos := by
  simp [trivB1, h]

theorem trivB1_eq_trivial_of_new_epoch {St Msg C : Type} (tStar : ℕ)
    (s : SM.GameState St Msg C) (P : Party) (pos : SM.Pos) (h : pos.epoch = s.epoch P + 1) :
    trivB1 tStar s pos = s.trivial 2 pos := by
  apply trivB1_of_not_lt_min
  have : min (s.epoch .A) (s.epoch .B) ≤ s.epoch P := by cases P <;> simp
  omega

theorem trivB1_of_trivial {St Msg C : Type} {tStar : ℕ}
    {s : SM.GameState St Msg C} {pos : SM.Pos} (h : s.trivial 2 pos = true) :
    trivB1 tStar s pos = true := by
  simp [trivB1, h]

@[expose] def injectImplB1 {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMScheme Key St Msg Coins C) (qep tStar : ℕ) (cfg : SM.Config Msg) :
    QueryImpl ((Party × C) →ₒ Option (SM.RecvResult Msg))
      (StateT (SM.GameState St Msg C) ProbComp) := fun ⟨P, c⟩ => do
  let s ← get
  if s.win || (s.inTransit P.other c).isSome || !(s.safeInj 2) then return none
  match sm.receive (s.st P) c with
  | none => return some .rejected
  | some (st', t', i', m') =>
    if qep + 1 < t' then return some .rejected
    let pos : SM.Pos := ⟨P.other, t', i'⟩
    if trivB1 tStar s pos then
      set (s.accept P st' pos)
      return some (.accepted t' i' (some m'))
    else
      if cfg.injectFull t' then set { s with win := true }
      return some .rejected

@[expose] def deliverForgeBaseImplB1 {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMScheme Key St Msg Coins C) (qep tStar : ℕ) (sameHdr : C → C → Bool)
    (cfg : SM.Config Msg) :
    QueryImpl ((Party × C × C) →ₒ Option (SM.RecvResult Msg))
      (StateT (SM.GameState St Msg C) ProbComp) := fun ⟨P, c, c'⟩ => do
  let s ← get
  if s.win then return none
  match s.inTransit P.other c with
  | none => return none
  | some r =>
    if (s.inTransit P.other c').isSome || s.comp.contains r.pos || !(sameHdr c c') then return none
    match sm.receive (s.st P) c' with
    | none => return some .rejected
    | some (st', t', i', m') =>
      if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
      let pos : SM.Pos := ⟨P.other, t', i'⟩
      if trivB1 tStar s pos then
        set (s.accept P st' pos)
        return some (.accepted t' i' (some m'))
      else
        if cfg.injectFull t' then set { s with win := true }
        return some .rejected

@[expose] def corrImplShiftedPaper {St Msg C : Type} (l : ℕ) :
    QueryImpl (Party →ₒ Option St) (StateT (SM.GameState St Msg C) ProbComp) := fun P => do
  let s ← get
  if s.win || !(s.corrAllowedPaper P) then return none
  set (DeliverForge.afterCorrShifted l s P)
  return some (s.st P)

@[expose] def oracleImplShiftedPaper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Coins] (sm : SMScheme Key St Msg Coins C) (Δ l qep : ℕ) (cfg : SM.Config Msg) :
    QueryImpl (SM.spec St Msg Coins C) (StateT (SM.GameState St Msg C) ProbComp) :=
  SM.transmitImpl sm Δ qep + SM.challImpl sm Δ qep cfg + SM.deliverImpl sm cfg +
    SM.injectImpl sm Δ qep cfg + corrImplShiftedPaper (St := St) (Msg := Msg) (C := C) l

@[expose] def oracleImplShiftedDir2Paper {Key St Msg Coins C : Type} [DecidableEq Msg]
    [DecidableEq C] [SampleableType Coins] (sm : SMScheme Key St Msg Coins C) (l qep tStar : ℕ)
    (cfg : SM.Config Msg) :
    QueryImpl (SM.spec St Msg Coins C) (StateT (SM.GameState St Msg C) ProbComp) :=
  SM.transmitImpl sm 2 qep + SM.challImpl sm 2 qep cfg + SM.deliverImpl sm cfg +
    injectImplB1 sm qep tStar cfg + corrImplShiftedPaper (St := St) (Msg := Msg) (C := C) l

@[expose] def oracleImplBaseDFShiftedPaper {Key St Msg Coins C : Type} [DecidableEq Msg]
    [DecidableEq C] [SampleableType Coins] (sm : SMScheme Key St Msg Coins C) (Δ l qep : ℕ)
    (sameHdr : C → C → Bool) (cfg : SM.Config Msg) :
    QueryImpl (DeliverForge.specDF St Msg Coins C) (StateT (SM.GameState St Msg C) ProbComp) :=
  oracleImplShiftedPaper sm Δ l qep cfg + DeliverForge.deliverForgeBaseImpl sm Δ qep sameHdr cfg

@[expose] def oracleImplBaseDFShiftedDir2Paper {Key St Msg Coins C : Type} [DecidableEq Msg]
    [DecidableEq C] [SampleableType Coins] (sm : SMScheme Key St Msg Coins C) (l qep tStar : ℕ)
    (sameHdr : C → C → Bool) (cfg : SM.Config Msg) :
    QueryImpl (DeliverForge.specDF St Msg Coins C) (StateT (SM.GameState St Msg C) ProbComp) :=
  oracleImplShiftedDir2Paper sm l qep tStar cfg + deliverForgeBaseImplB1 sm qep tStar sameHdr cfg

abbrev fullImplBaseDFShiftedPaper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Coins] (sm : SMScheme Key St Msg Coins C) (Δ l qep : ℕ)
    (sameHdr : C → C → Bool) (cfg : SM.Config Msg) :
    QueryImpl (unifSpec + DeliverForge.specDF St Msg Coins C)
      (StateT (SM.GameState St Msg C) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (SM.GameState St Msg C) ProbComp) +
    oracleImplBaseDFShiftedPaper sm Δ l qep sameHdr cfg

abbrev fullImplBaseDFShiftedDir2Paper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Coins] (sm : SMScheme Key St Msg Coins C) (l qep tStar : ℕ)
    (sameHdr : C → C → Bool) (cfg : SM.Config Msg) :
    QueryImpl (unifSpec + DeliverForge.specDF St Msg Coins C)
      (StateT (SM.GameState St Msg C) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (SM.GameState St Msg C) ProbComp) +
    oracleImplBaseDFShiftedDir2Paper sm l qep tStar sameHdr cfg

@[expose] def runBaseDFShiftedPaper {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ l qep : ℕ)
    (sameHdr : C → C → Bool) (cfg : SM.Config Msg) (b : Bool)
    (B : DeliverForge.AdversaryDF St Msg Coins C) : ProbComp (Bool × SM.GameState St Msg C) := do
  let k ← $ᵗ Key
  (simulateQ (fullImplBaseDFShiftedPaper sm Δ l qep sameHdr cfg) B).run (SM.initState sm k b)

@[expose] def runBaseDFShiftedDir2Paper {Key St Msg Coins C : Type} [DecidableEq Msg]
    [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (l qep tStar : ℕ)
    (sameHdr : C → C → Bool) (cfg : SM.Config Msg) (b : Bool)
    (B : DeliverForge.AdversaryDF St Msg Coins C) : ProbComp (Bool × SM.GameState St Msg C) := do
  let k ← $ᵗ Key
  (simulateQ (fullImplBaseDFShiftedDir2Paper sm l qep tStar sameHdr cfg) B).run
    (SM.initState sm k b)

/-- `Δ = 2` shifted paper game at `l = tStar - 1`. -/
@[expose] def forgeGameGuessedShiftedDir2Paper {Key St Msg Coins C : Type} [DecidableEq Msg]
    [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (qep : ℕ) (sameHdr : C → C → Bool)
    (l tStar : ℕ) (B : DeliverForge.AdversaryDF St Msg Coins C) : ProbComp Bool := do
  let (_, s') ← runBaseDFShiftedDir2Paper sm l qep tStar sameHdr (SM.Config.auth tStar) false B
  return s'.win && authOKDir2 (some (l - 1)) tStar s'

@[expose] noncomputable def forgeGuessedAdvantageShiftedDir2Paper {Key St Msg Coins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (qep : ℕ) (sameHdr : C → C → Bool)
    (l tStar : ℕ) (B : DeliverForge.AdversaryDF St Msg Coins C) : ℝ≥0∞ :=
  𝒟[forgeGameGuessedShiftedDir2Paper sm qep sameHdr l tStar B] {true}

/-- `Δ`-parametric shifted paper game at `l = tStar - 2`. -/
@[expose] def forgeGameGuessedShiftedPaper {Key St Msg Coins C : Type} [DecidableEq Msg]
    [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (sameHdr : C → C → Bool)
    (l tStar : ℕ) (B : DeliverForge.AdversaryDF St Msg Coins C) : ProbComp Bool := do
  let (_, s') ← runBaseDFShiftedPaper sm Δ l qep sameHdr (SM.Config.auth tStar) false B
  return s'.win && SM.authLosingConditionsAvoided Δ (some (l - 1)) tStar s'

@[expose] noncomputable def forgeGuessedAdvantageShiftedPaper {Key St Msg Coins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (sameHdr : C → C → Bool)
    (l tStar : ℕ) (B : DeliverForge.AdversaryDF St Msg Coins C) : ℝ≥0∞ :=
  𝒟[forgeGameGuessedShiftedPaper sm Δ qep sameHdr l tStar B] {true}

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι}
  {HS KC Γ CCoins T I KR Sig K SS RS M E Γv Sv SSv RSv : Type}

@[expose] def injectEB1 [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep tStar : ℕ) (cfg : SM.Config M) :
    QueryImpl ((Party × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun ⟨P, c⟩ => do
  let es ← get
  let s := es.g
  if es.abort || s.win || (s.inTransit P.other c).isSome || !(s.safeInj 2) then return none
  match ← liftH (vRecv hk s P (s.st P) c none) with
  | none =>
    abortE
    return none
  | some none => return some .rejected
  | some (some (st', t', i', m')) =>
    if qep + 1 < t' then return some .rejected
    let pos : SM.Pos := ⟨P.other, t', i'⟩
    if trivB1 tStar s pos then
      match ← commitE hk s P (s.st P) st' pos with
      | none => return none
      | some s₁ =>
        modify fun es => { es with g := s₁ }
        return some (.accepted t' i' (some m'))
    else
      if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
      return some .rejected

@[expose] def deliverForgeEB1 [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep tStar : ℕ) (cfg : SM.Config M) :
    QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun ⟨P, c, c'⟩ => do
  let es ← get
  let s := es.g
  if es.abort || s.win then return none
  match s.inTransit P.other c with
  | none => return none
  | some r =>
    if (s.inTransit P.other c').isSome || s.comp.contains r.pos || c.1 != c'.1 then return none
    match ← liftH (vRecv hk s P (s.st P) c' none) with
    | none =>
      abortE
      return none
    | some none => return some .rejected
    | some (some (st', t', i', m')) =>
      if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
      let pos : SM.Pos := ⟨P.other, t', i'⟩
      if trivB1 tStar s pos then
        match ← commitE hk s P (s.st P) st' pos with
        | none => return none
        | some s₁ =>
          modify fun es => { es with g := s₁ }
          return some (.accepted t' i' (some m'))
      else
        if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
        return some .rejected

@[expose] def corrEShiftedPaper (l : ℕ)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (π : Policy) :
    QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun P => do
  let es ← get
  if es.abort || es.g.win || !(es.g.corrAllowedPaper P) then return none
  let s₁ := DeliverForge.afterCorrShifted l es.g P
  if π.leakDoom es.g s₁ || π.corrDoom es.g P then
    abortE
    return none
  else
    let stOpt ← liftH (hk.reveal es.g P (es.g.st P))
    match stOpt with
    | none =>
      abortE
      return none
    | some st =>
      modify fun es => { es with g := s₁ }
      return some st

@[expose] def implEDFShiftedPaper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : SM.Config M) (π : Policy) :
    QueryImpl (unifSpec + DeliverForge.specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  let i₁ : QueryImpl (SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (transmitE hk Δ qep π) (challE hk Δ qep cfg π))
      (deliverE hk maxSkip cfg)) (injectE hk Δ qep cfg)) (corrEShiftedPaper l hk π)
  let i₂ : QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := DeliverForge.deliverForgeE hk Δ qep cfg
  HAdd.hAdd i₀ (HAdd.hAdd i₁ i₂)

@[expose] def implEDFShiftedDir2Paper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip tStar : ℕ) (cfg : SM.Config M) (π : Policy) :
    QueryImpl (unifSpec + DeliverForge.specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  let i₁ : QueryImpl (SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (transmitE hk 2 qep π) (challE hk 2 qep cfg π))
      (deliverE hk maxSkip cfg)) (injectEB1 hk qep tStar cfg)) (corrEShiftedPaper l hk π)
  let i₂ : QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := deliverForgeEB1 hk qep tStar cfg
  HAdd.hAdd i₀ (HAdd.hAdd i₁ i₂)

@[expose] def engRunDFShiftedPaper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : SM.Config M) (π : Policy)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS) (b : Bool)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    TComp tspec (Option (Bool × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)) := do
  let (vpOpt, h₁) ← init.run h₀
  match vpOpt with
  | none => return none
  | some (vpA, vpB) =>
    let g₀ : SM.GameState (VP Γv T Sv SSv RSv) M (Header T × E) :=
      { st := fun | .A => vpA | .B => vpB, b := b }
    let es₀ : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS :=
      { g := g₀, h := h₁, abort := false }
    let res ← (simulateQ (implEDFShiftedPaper l hk Δ qep maxSkip cfg π) A).run es₀
    return some res

@[expose] def engRunDFShiftedDir2Paper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip tStar : ℕ) (cfg : SM.Config M) (π : Policy)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS) (b : Bool)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    TComp tspec (Option (Bool × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)) := do
  let (vpOpt, h₁) ← init.run h₀
  match vpOpt with
  | none => return none
  | some (vpA, vpB) =>
    let g₀ : SM.GameState (VP Γv T Sv SSv RSv) M (Header T × E) :=
      { st := fun | .A => vpA | .B => vpB, b := b }
    let es₀ : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS :=
      { g := g₀, h := h₁, abort := false }
    let res ← (simulateQ (implEDFShiftedDir2Paper l hk qep maxSkip tStar cfg π) A).run es₀
    return some res

@[expose] def authSimDFShiftedPaper [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (l : ℕ) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS)
    (tL : Option ℕ) (tStar : ℕ) (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    TComp tspec Bool := do
  let π : Policy := ⟨true, tL, tStar⟩
  let r ← engRunDFShiftedPaper l hk (2 + Δcka) qep fs.maxSkip (SM.Config.auth tStar) π
    init h₀ false A
  match r with
  | none => return false
  | some (_, es) => return authOut (2 + Δcka) π es

@[expose] def authSimDFShiftedDir2Paper [DecidableEq T] [DecidableEq M] [DecidableEq E]
    [Inhabited E] (l : ℕ) (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS)
    (tL : Option ℕ) (tStar : ℕ) (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    TComp tspec Bool := do
  let π : Policy := ⟨true, tL, tStar⟩
  let r ← engRunDFShiftedDir2Paper l hk qep fs.maxSkip tStar (SM.Config.auth tStar) π
    init h₀ false A
  match r with
  | none => return false
  | some (_, es) => return authOut 2 π es

@[expose] def redCKAAuthDFShiftedPaper [DecidableEq T] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep l tStar : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    CKA.Adversary Γ CCoins T I :=
  show CKA.AdversaryComp Γ CCoins T I Bool from
  authSimDFShiftedPaper l fs Δcka qep
    (DeliverForge.hooksCKAShifted cka prng fs l tStar)
    (DeliverForge.initCKAShifted cka prng fs lam l) {} (some (l - 1)) tStar A

@[expose] def redCKAAuthDFShiftedDir2Paper [DecidableEq T] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l tStar : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    CKA.Adversary Γ CCoins T I :=
  show CKA.AdversaryComp Γ CCoins T I Bool from
  authSimDFShiftedDir2Paper l fs qep
    (DeliverForge.hooksCKAShifted cka prng fs l 0)
    (DeliverForge.initCKAShifted cka prng fs lam l) {} (some (l - 1)) tStar A

@[expose] def redPRNGAuthDFShiftedPaper [DecidableEq T] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep l tStar : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    PRFPRNG.Adversary Sig I K :=
  show PRFPRNG.AdversaryComp Sig I K Bool from
  authSimDFShiftedPaper l fs Δcka qep
    (hooksPRNG cka prng fs ⟨true, some (l - 1), tStar⟩)
    (initPRNG cka prng fs lam ⟨true, some (l - 1), tStar⟩) {} (some (l - 1)) tStar A

@[expose] def redPRNGAuthDFShiftedDir2Paper [DecidableEq T] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l tStar : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    PRFPRNG.Adversary Sig I K :=
  show PRFPRNG.AdversaryComp Sig I K Bool from
  authSimDFShiftedDir2Paper l fs qep
    (hooksPRNG cka prng fs ⟨false, some (l - 1), tStar⟩)
    (initPRNG cka prng fs lam ⟨false, some (l - 1), tStar⟩) {} (some (l - 1)) tStar A

@[expose] def redFSAuthDFShiftedPaper [DecidableEq T] [DecidableEq M] [DecidableEq E]
    [DecidableEq I] [Inhabited E] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep j l tStar : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    FSAEAD.Adversary SS RS (Header T) M E :=
  show FSAEAD.AdversaryComp SS RS (Header T) M E Bool from do
  let _ ← engRunDFShiftedPaper l (hooksFS cka prng fs Δcka ⟨true, some (l - 1), tStar⟩ j)
    (2 + Δcka) qep fs.maxSkip (SM.Config.auth tStar) ⟨true, some (l - 1), tStar⟩
    (initFS cka prng fs lam ⟨true, some (l - 1), tStar⟩ j) {} false A
  sampleT Bool

@[expose] def redFSAuthDFShiftedDir2Paper [DecidableEq T] [DecidableEq M] [DecidableEq E]
    [DecidableEq I] [Inhabited E] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep j l tStar : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    FSAEAD.Adversary SS RS (Header T) M E :=
  show FSAEAD.AdversaryComp SS RS (Header T) M E Bool from do
  let _ ← engRunDFShiftedDir2Paper l (hooksFS cka prng fs 0 ⟨false, some (l - 1), tStar⟩ j)
    qep fs.maxSkip tStar (SM.Config.auth tStar) ⟨true, some (l - 1), tStar⟩
    (initFS cka prng fs lam ⟨false, some (l - 1), tStar⟩ j) {} false A
  sampleT Bool

/-! ## Shifted-paper Lemma 11 -/

section AuthL11ShiftedPaper

open AuthL11

variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

omit [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K] in
theorem corrGFactsShifted (Δcka l : ℕ) :
    CorrGFacts (M := M) (T := T) (E := E) Δcka
      (fun s Q => s.corrAllowedPaper Q) (fun s Q => DeliverForge.afterCorrShifted l s Q) :=
  { erase_allow := fun h P => eraseSt_corrAllowedPaper h P
    erase_after := fun h P => eraseSt_afterCorrShifted h l P
    st_eq := fun _ _ => rfl
    epoch_eq := fun _ _ => rfl
    trans_eq := fun _ _ => rfl
    win_eq := fun _ _ => rfl
    comp_inv := fun s P htr hci => comp_inv_afterCorrShifted s l (2 + Δcka) (by omega) P htr hci }

omit [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K] in
theorem corrGLFSFactsShifted (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) :
    CorrGLFSFacts (Γ := Γ) (Sig := Sig) (I := I) fs Δcka qep
      (fun s Q => s.corrAllowedPaper Q) (fun s Q => DeliverForge.afterCorrShifted l s Q) :=
  { allow_eq := fun _ _ _ _ {_ _ _} hs => by
      simp only [GameState.corrAllowedPaper, ← hs.hchallF, hs.hchall]
    doom_eq := fun _ _ _ _ {_ _ _} hs => by
      simp only [Policy.leakDoom, Policy.corrDoom, afterCorrShifted, GameState.leak,
        ← hs.hepoch, ← hs.htL, ← hs.hleaks]
    sync_loc := fun _ _ _ P {_ _ _} hs =>
      { hs with
        htL := by simp [afterCorrShifted, GameState.leak, hs.htL, hs.hepoch]
        hcomp := by simp [afterCorrShifted, GameState.leak, hs.htrans, hs.hcomp]
        hcomp_inv := comp_inv_afterCorrShifted _ l (2 + Δcka) (by omega) P
          (fun r hr => by rw [← hs.htcur_epoch r.pos.sender]; exact (hs.htrans_wf r hr).2.2.1)
          hs.hcomp_inv
        hleaks := by simp [afterCorrShifted, GameState.leak, hs.htL, hs.hepoch, hs.hleaks]
        hcorrs := by simp [afterCorrShifted, GameState.leak, hs.hepoch, hs.hcorrs]
        hcorr_sync := fun corrAt hcorr => by
          obtain ⟨hsJ, hqep, hheal, hcomp_mem⟩ := hs.hcorr_sync corrAt hcorr
          exact ⟨hsJ, hqep, healedBy_leak_false_of_false hheal, fun r hr hepoch_r hlt_r =>
            List.mem_append_right _ (hcomp_mem r hr hepoch_r hlt_r)⟩ }
    corr_heal := fun _ P _ hep => by
      dsimp only [afterCorrShifted, GameState.leak]
      exact healedBy_leak_false_of_le (by omega) (by split_ifs <;> cases P <;> omega)
    trans_eq := fun _ _ => rfl }

@[expose] def runLocDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esL : EStateL Γ T Sig SS RS M E K I) : ProbComp Bool := do
  let r ← simulateQ lImpl
    ((simulateQ (implEDFShiftedPaper l (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip
      mo.cfg mo.policy) oa).run esL)
  pure (authOut (2 + Δcka) mo.policy r.2)

@[expose] def localAuthDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (Δcka qep l : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocal cka prng fs lam mo).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLocDFShiftedPaper cka prng fs Δcka qep l mo A { g, h }

def runFSDFShiftedPaper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep l : ℕ) (mo : Mode)
    (j : ℕ) (b : Bool) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    FSAEAD.AdversaryComp SS RS (Header T) M E
      (Option (Bool × EState (PartyState Γ T Sig (Option SS) (Option RS)) M (Header T × E)
        (FSState T Sig K I SS RS E))) :=
  engRunDFShiftedPaper l (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep fs.maxSkip
    mo.cfg mo.policy (initFS cka prng fs lam mo j) {} b A

theorem branch_redPRNGAuthDFShiftedPaper_le_localAuthDFShiftedPaper
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep l t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true
        (redPRNGAuthDFShiftedPaper cka prng fs lam Δcka qep l t A)] {true} ≤
      𝒟[localAuthDFShiftedPaper cka prng fs lam Δcka qep l (some (l - 1)) t A] {true} := by
  let mo : Mode := ⟨true, some (l - 1), t⟩
  have hred : redPRNGAuthDFShiftedPaper cka prng fs lam Δcka qep l t A =
      prngAuthG cka prng fs lam Δcka mo
        (implEDFG (fun s Q => s.corrAllowedPaper Q) (fun s Q => DeliverForge.afterCorrShifted l s Q)
          (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) mo.policy A := by
    simp only [redPRNGAuthDFShiftedPaper, authSimDFShiftedPaper, engRunDFShiftedPaper, prngAuthG,
      bind_assoc, Mode.cfg, Mode.policy, mo]
    congr 1; funext ⟨vp, h⟩
    cases vp with
    | none => simp
    | some vAB => rcases vAB with ⟨vA, vB⟩; simp only [pure_bind, bind_assoc]; congr 1
  rw [hred]
  exact branch_initPRNG_le_localAuthDFG_of_corr cka prng fs lam Δcka qep mo
    (fun s Q => s.corrAllowedPaper Q) (fun s Q => DeliverForge.afterCorrShifted l s Q)
    (corrGFactsShifted Δcka l) rfl A

end AuthL11ShiftedPaper

/-- Shifted-paper Lemma 11 for `DeliverForge`: the PRF-PRNG branch of `redPRNGAuthDFShiftedPaper`
is bounded by the sum over `j < q` of the FS-AEAD advantages of `redFSAuthDFShiftedPaper j`. -/
theorem lemma11_df_shifted_paper [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
    [Inhabited E] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep l t q : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    𝒟[PRFPRNG.branch prng true
        (redPRNGAuthDFShiftedPaper cka prng fs lam Δcka qep l t A)] {true} ≤
      ∑ j ∈ Finset.range q,
        FSAEAD.advantage fs (redFSAuthDFShiftedPaper cka prng fs lam Δcka qep j l t A) := by
  let mo : Mode := ⟨true, some (l - 1), t⟩
  have hfs : ∀ j, redFSAuthDFShiftedPaper cka prng fs lam Δcka qep j l t A =
      (AuthL11.runFSG cka prng fs lam mo
        (AuthL11.implEDFG (fun s Q => s.corrAllowedPaper Q)
          (fun s Q => DeliverForge.afterCorrShifted l s Q) (hooksFS cka prng fs Δcka mo j)
          (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) j A >>= fun _ => sampleT Bool) := by
    intro j
    simp only [redFSAuthDFShiftedPaper, engRunDFShiftedPaper, AuthL11.runFSG, Mode.cfg,
      Mode.policy, mo]
    congr 1; congr 1; funext ⟨vp, h⟩
    cases vp with
    | none => rfl
    | some vAB => rcases vAB with ⟨vA, vB⟩; rfl
  simp_rw [hfs]
  exact le_trans
    (branch_redPRNGAuthDFShiftedPaper_le_localAuthDFShiftedPaper cka prng fs lam Δcka qep l t A)
    (AuthL11.localAuthDFG_le_sum_fsWinDFG_of_corr cka prng fs lam Δcka qep mo
      (fun s Q => s.corrAllowedPaper Q) (fun s Q => DeliverForge.afterCorrShifted l s Q)
      (corrGFactsShifted Δcka l) (corrGLFSFactsShifted fs Δcka qep l) rfl A hq)

end CryptoGames.SM.Construction.DeliverForge
