/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Reductions -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem1.Lemma17 -- proof-setup: allow-public-import
import VCVio.OracleComp.EvalDist.Measure
public import Computational.Proofs.CryptoGames.SM.Engine -- proof-setup: allow-public-import

/-!
# `DeliverForge` Game and Epoch-Guessing Reduction

**Checked by Lean.** Extends the SM game, engine, and authenticity simulator with the proof-side
`deliverForge` oracle, which tests same-header ciphertext modifications against uncompromised
in-transit records without requiring `safeInj`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Thm1 CryptoGames.SM.Thm1L17

/-! ## Extended oracle specification and game state -/

/-- Extended SM oracle specification adding `deliverForge` to `SM.spec`. -/
abbrev specDF (St Msg Coins C : Type) :=
  SM.spec St Msg Coins C + ((Party × C × C) →ₒ Option (RecvResult Msg))

abbrev AdversaryCompDF (St Msg Coins C : Type) :=
  OracleComp (unifSpec + specDF St Msg Coins C)

instance (priority := high) {St Msg Coins C : Type} :
    MonadLift ProbComp (AdversaryCompDF St Msg Coins C) :=
  inferInstanceAs (MonadLift ProbComp (TComp _))

abbrev AdversaryDF (St Msg Coins C : Type) :=
  AdversaryCompDF St Msg Coins C Bool

/-- `A` makes at most `q` `specDF` oracle queries on every execution path. -/
@[expose] def MakesAtMostQueriesDF {St Msg Coins C α : Type}
    (A : AdversaryCompDF St Msg Coins C α) (q : ℕ) : Prop :=
  A.IsQueryBoundP (· matches .inr _) q

/-- Extended SM game state tracking the `deliverForge` win flag and forged epoch. -/
structure GameStateDF (St Msg C : Type) where
  base : GameState St Msg C
  forgeWin : Bool := false
  forgeEpoch : Option ℕ := none

section QueriesDF

variable {St Msg Coins C : Type}

@[expose] def transmitQueryDF (P : Party) (m : Msg) (r : Option Coins) :
    AdversaryCompDF St Msg Coins C (Option C) :=
  query (spec := unifSpec + specDF St Msg Coins C)
    (.inr (.inl (.inl (.inl (.inl (.inl (P, m, r)))))))

@[expose] def challQueryDF (P : Party) (m₀ m₁ : Msg) (r : Option Coins) :
    AdversaryCompDF St Msg Coins C (Option C) :=
  query (spec := unifSpec + specDF St Msg Coins C)
    (.inr (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))))

@[expose] def deliverQueryDF (P : Party) (c : C) :
    AdversaryCompDF St Msg Coins C (Option (RecvResult Msg)) :=
  query (spec := unifSpec + specDF St Msg Coins C)
    (.inr (.inl (.inl (.inl (.inr (P, c))))))

@[expose] def injectQueryDF (P : Party) (c : C) :
    AdversaryCompDF St Msg Coins C (Option (RecvResult Msg)) :=
  query (spec := unifSpec + specDF St Msg Coins C)
    (.inr (.inl (.inl (.inr (P, c)))))

@[expose] def corrQueryDF (P : Party) :
    AdversaryCompDF St Msg Coins C (Option St) :=
  query (spec := unifSpec + specDF St Msg Coins C)
    (.inr (.inl (.inr P)))

@[expose] def deliverForgeQuery (P : Party) (c c' : C) :
    AdversaryCompDF St Msg Coins C (Option (RecvResult Msg)) :=
  query (spec := unifSpec + specDF St Msg Coins C)
    (.inr (.inr (P, c, c')))

end QueriesDF

/-! ## Oracle implementations -/

section OraclesDF

variable {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]

/-- `deliverForge-P(c, c')` on `GameState`, evaluating `c'` against an uncompromised in-transit `c`
with matching header without requiring `safeInj`. -/
@[expose] def deliverForgeBaseImpl (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ)
    (sameHdr : C → C → Bool) (cfg : Config Msg) :
    QueryImpl ((Party × C × C) →ₒ Option (RecvResult Msg))
      (StateT (GameState St Msg C) ProbComp) := fun ⟨P, c, c'⟩ => do
  let s ← get
  if s.win then return none
  match s.inTransit P.other c with
  | none => return none
  | some r =>
    if (s.inTransit P.other c').isSome || s.comp.contains r.pos || !sameHdr c c' then
      return none
    match sm.receive (s.st P) c' with
    | none => return some .rejected
    | some (st', t', i', m') =>
      if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
      let pos : Pos := ⟨P.other, t', i'⟩
      if s.trivial Δ pos then
        set (s.accept P st' pos)
        return some (.accepted t' i' (some m'))
      else
        if cfg.injectFull t' then set { s with win := true }
        return some .rejected

@[expose] def oracleImplBaseDF (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) [SampleableType Coins]
    (sameHdr : C → C → Bool) (cfg : Config Msg) :
    QueryImpl (specDF St Msg Coins C) (StateT (GameState St Msg C) ProbComp) :=
  oracleImpl sm Δ qep cfg + deliverForgeBaseImpl sm Δ qep sameHdr cfg

abbrev fullImplBaseDF (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) [SampleableType Coins]
    (sameHdr : C → C → Bool) (cfg : Config Msg) :
    QueryImpl (unifSpec + specDF St Msg Coins C) (StateT (GameState St Msg C) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (GameState St Msg C) ProbComp) + oracleImplBaseDF sm Δ qep sameHdr cfg

@[expose] def liftBaseImpl {ι : Type} {ospec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl ospec (StateT (GameState St Msg C) ProbComp))
    (noneOut : (t : ι) → ospec.Range t) :
    QueryImpl ospec (StateT (GameStateDF St Msg C) ProbComp) := fun t => do
  let s ← get
  if s.forgeWin then return noneOut t
  let (res, base') ← StateT.lift ((impl t).run s.base)
  set { s with base := base' }
  return res

@[expose] def deliverForgeImpl (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ)
    (sameHdr : C → C → Bool) (cfg : Config Msg) :
    QueryImpl ((Party × C × C) →ₒ Option (RecvResult Msg))
      (StateT (GameStateDF St Msg C) ProbComp) := fun ⟨P, c, c'⟩ => do
  let s ← get
  if s.forgeWin || s.base.win then return none
  match s.base.inTransit P.other c with
  | none => return none
  | some r =>
    if (s.base.inTransit P.other c').isSome || s.base.comp.contains r.pos || !sameHdr c c' then
      return none
    match sm.receive (s.base.st P) c' with
    | none => return some .rejected
    | some (st', t', i', m') =>
      if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
      let pos : Pos := ⟨P.other, t', i'⟩
      if s.base.trivial Δ pos then
        set { s with base := s.base.accept P st' pos }
        return some (.accepted t' i' (some m'))
      else
        if cfg.injectFull t' then
          set { s with base := { s.base with win := true }
                       forgeWin := true
                       forgeEpoch := some t' }
        return some .rejected

@[expose] def noneOutBase : (q : (spec St Msg Coins C).Domain) → (spec St Msg Coins C).Range q
  | .inl (.inl (.inl (.inl _))) => none
  | .inl (.inl (.inl (.inr _))) => none
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr _ => none

@[expose] def oracleImplDF (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) [SampleableType Coins]
    (sameHdr : C → C → Bool) (cfg : Config Msg) :
    QueryImpl (specDF St Msg Coins C) (StateT (GameStateDF St Msg C) ProbComp) :=
  liftBaseImpl (oracleImpl sm Δ qep cfg) noneOutBase +
    deliverForgeImpl sm Δ qep sameHdr cfg

abbrev fullImplDF (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) [SampleableType Coins]
    (sameHdr : C → C → Bool) (cfg : Config Msg) :
    QueryImpl (unifSpec + specDF St Msg Coins C) (StateT (GameStateDF St Msg C) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (GameStateDF St Msg C) ProbComp) + oracleImplDF sm Δ qep sameHdr cfg

end OraclesDF

/-! ## Engine wrapper -/

section EngineDF

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι}
  {Γ T Sig SS RS M CCoins E HS Γv Sv SSv RSv : Type}
  [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]

local notation "EMt" => EM tspec Γv T Sv SSv RSv M E HS

/-- Engine implementation of `deliverForge-P(c, c')` via `vRecv` and `commitE`. -/
@[expose] def deliverForgeE (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep : ℕ) (cfg : Config M) :
    QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (RecvResult M)) EMt :=
  fun ⟨P, c, c'⟩ => do
    let es ← get
    let s := es.g
    if es.abort || s.win then return none
    match s.inTransit P.other c with
    | none => return none
    | some r =>
      if (s.inTransit P.other c').isSome || s.comp.contains r.pos || c.1 != c'.1 then
        return none
      match ← liftH (vRecv hk s P (s.st P) c' none) with
      | none =>
        abortE
        return none
      | some none => return some .rejected
      | some (some (st', t', i', m')) =>
        if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
        let pos : Pos := ⟨P.other, t', i'⟩
        if s.trivial Δ pos then
          match ← commitE hk s P (s.st P) st' pos with
          | none => return none
          | some s₁ =>
            modify fun es => { es with g := s₁ }
            return some (.accepted t' i' (some m'))
        else
          if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
          return some .rejected

@[expose] def implEDF (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) :
    QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) EMt :=
  let i₀ : QueryImpl unifSpec EMt := coinsE
  let i₁ : QueryImpl (spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) EMt :=
    HAdd.hAdd
      (HAdd.hAdd
        (HAdd.hAdd
          (HAdd.hAdd (transmitE hk Δ qep π) (challE hk Δ qep cfg π))
          (deliverE hk maxSkip cfg))
        (injectE hk Δ qep cfg))
      (corrE hk π)
  let i₂ : QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (RecvResult M)) EMt :=
    deliverForgeE hk Δ qep cfg
  HAdd.hAdd i₀ (HAdd.hAdd i₁ i₂)

@[expose] def engRunDF (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS)
    (b : Bool) (A : AdversaryDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) :
    TComp tspec (Option (Bool × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)) := do
  let (vs, h) ← init.run h₀
  match vs with
  | none => return none
  | some (vA, vB) =>
    let g : Ctx Γv T Sv SSv RSv M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := b }
    let (b', es) ← (simulateQ (implEDF hk Δ qep maxSkip cfg π) A).run { g := g, h := h }
    return some (b', es)

end EngineDF

/-! ## Authenticity reductions -/

section ReductionsDF

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

abbrev SchemeAdversaryDF (Γ T Sig SS RS M CCoins E : Type) :=
  AdversaryDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

@[expose] def authSimDF {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS)
    (tL : Option ℕ) (tStar : ℕ) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    TComp tspec Bool := do
  let π : Policy := ⟨true, tL, tStar⟩
  let r ← engRunDF hk (2 + Δcka) qep fs.maxSkip (Config.auth tStar) π init h₀ false A
  return match r with
    | none => false
    | some (_, es) => authOut (2 + Δcka) π es

@[expose] def redCKAAuthDF (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (tStar : ℕ) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    CKA.Adversary Γ CCoins T I :=
  show CKA.AdversaryComp Γ CCoins T I Bool from
  authSimDF fs Δcka qep (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩)
    (initCKA cka prng fs lam ⟨true, tL, tStar⟩) {} tL tStar A

@[expose] def redPRNGAuthDF (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (tStar : ℕ) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    PRFPRNG.Adversary Sig I K :=
  show PRFPRNG.AdversaryComp Sig I K Bool from
  authSimDF fs Δcka qep (hooksPRNG cka prng fs ⟨true, tL, tStar⟩)
    (initPRNG cka prng fs lam ⟨true, tL, tStar⟩) {} tL tStar A

@[expose] def redFSAuthDF (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (j : ℕ) (tL : Option ℕ) (tStar : ℕ) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    FSAEAD.Adversary SS RS (Header T) M E :=
  show FSAEAD.AdversaryComp SS RS (Header T) M E Bool from do
  let _ ← engRunDF (hooksFS cka prng fs Δcka ⟨true, tL, tStar⟩ j) (2 + Δcka) qep fs.maxSkip
    (Config.auth tStar) ⟨true, tL, tStar⟩ (initFS cka prng fs lam ⟨true, tL, tStar⟩ j) {} false A
  sampleT Bool

end ReductionsDF

/-! ## Authenticity simulator `challSimDF` -/

section SimDF

variable {St Msg Coins C : Type}

local notation "CompDF" => AdversaryCompDF St Msg Coins C
local notation "RedMDF" => StateT (Mirror Msg C) (AdversaryCompDF St Msg Coins C)

@[expose] def simTransmitDF (Δ qep : ℕ) :
    QueryImpl ((Party × Msg × Option Coins) →ₒ Option C) RedMDF :=
  fun ⟨P, m, r⟩ => do
    let s ← get
    let res ← StateT.lift (transmitQueryDF (St := St) P m r)
    match res, s.epMgmt Δ qep P r.isSome with
    | some c, some s₁ => set (s₁.record Δ P () ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ false)
    | _, _ => pure ()
    return res

@[expose] def simChallDF (Δ qep : ℕ) :
    QueryImpl ((Party × Msg × Msg × Option Coins) →ₒ Option C) RedMDF :=
  fun ⟨P, m₀, m₁, r⟩ => do
    let s ← get
    match s.epMgmt Δ qep P r.isSome with
    | none => return none
    | some s₁ =>
      if !(s₁.safeCh Δ P) then return none
      let mb := if s.b then m₁ else m₀
      let res ← StateT.lift (transmitQueryDF (St := St) P mb r)
      match res with
      | none => return none
      | some c =>
        set (s₁.record Δ P () ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, mb, c⟩ true)
        return some c

@[expose] def simDeliverDF [DecidableEq C] : QueryImpl ((Party × C) →ₒ Option (RecvResult Msg)) RedMDF :=
  fun ⟨P, c⟩ => do
    let s ← get
    let res ← StateT.lift (deliverQueryDF (St := St) (Coins := Coins) P c)
    match res, s.inTransit P.other c with
    | some (.accepted t' i' m), some r =>
      set (s.accept P () r.pos)
      return some (.accepted t' i' (if s.chall.contains r.pos then none else m))
    | _, _ => return res

@[expose] def simInjectDF : QueryImpl ((Party × C) →ₒ Option (RecvResult Msg)) RedMDF :=
  fun ⟨P, c⟩ => do
    let s ← get
    let res ← StateT.lift (injectQueryDF (St := St) (Coins := Coins) P c)
    match res with
    | some (.accepted t' i' _) => set (s.accept P () ⟨P.other, t', i'⟩)
    | _ => pure ()
    return res

@[expose] def simCorrDF : QueryImpl (Party →ₒ Option St) RedMDF := fun P => do
  let s ← get
  let res ← StateT.lift (corrQueryDF (Msg := Msg) (Coins := Coins) (C := C) P)
  if res.isSome then set (s.afterCorr P)
  return res

@[expose] def simDeliverForgeDF :
    QueryImpl ((Party × C × C) →ₒ Option (RecvResult Msg)) RedMDF :=
  fun ⟨P, c, c'⟩ => do
    let s ← get
    let res ← StateT.lift (deliverForgeQuery (St := St) (Coins := Coins) P c c')
    match res with
    | some (.accepted t' i' _) => set (s.accept P () ⟨P.other, t', i'⟩)
    | _ => pure ()
    return res

@[expose] def simCoinsDF : QueryImpl unifSpec RedMDF := fun n =>
  StateT.lift (query (spec := unifSpec + specDF St Msg Coins C) (.inl n))

@[expose] def simOraclesDF [DecidableEq C] (Δ qep : ℕ) : QueryImpl (specDF St Msg Coins C) RedMDF :=
  let i₁ : QueryImpl ((Party × Msg × Option Coins) →ₒ Option C) RedMDF := simTransmitDF Δ qep
  let i₂ : QueryImpl ((Party × Msg × Msg × Option Coins) →ₒ Option C) RedMDF := simChallDF Δ qep
  let i₃ : QueryImpl ((Party × C) →ₒ Option (RecvResult Msg)) RedMDF := simDeliverDF
  let i₄ : QueryImpl ((Party × C) →ₒ Option (RecvResult Msg)) RedMDF := simInjectDF
  let i₅ : QueryImpl (Party →ₒ Option St) RedMDF := simCorrDF
  let i₆ : QueryImpl ((Party × C × C) →ₒ Option (RecvResult Msg)) RedMDF := simDeliverForgeDF
  HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd i₁ i₂) i₃) i₄) i₅) i₆

@[expose] def simImplDF [DecidableEq C] (Δ qep : ℕ) :
    QueryImpl (unifSpec + specDF St Msg Coins C) RedMDF :=
  let c : QueryImpl unifSpec RedMDF := simCoinsDF
  let o : QueryImpl (specDF St Msg Coins C) RedMDF := simOraclesDF Δ qep
  HAdd.hAdd c o

/-- Authenticity simulator lifting `Thm1.challSim` to `specDF`. -/
@[expose] def challSimDF [DecidableEq C] (Δ qep : ℕ) (A : AdversaryDF St Msg Coins C) :
    AdversaryDF St Msg Coins C :=
  show AdversaryCompDF St Msg Coins C Bool from do
  let b ← (liftM ($ᵗ Bool : ProbComp Bool) : AdversaryCompDF St Msg Coins C Bool)
  (simulateQ (simImplDF Δ qep) A).run' ({ st := fun _ => (), b } : Mirror Msg C)

end SimDF

/-! ## Games and epoch-guessing reduction -/

section GamesDF

variable {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]

@[expose] def runBaseDF (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ)
    [SampleableType Key] [SampleableType Coins]
    (sameHdr : C → C → Bool) (cfg : Config Msg) (b : Bool)
    (B : AdversaryDF St Msg Coins C) : ProbComp (Bool × GameState St Msg C) := do
  let k ← $ᵗ Key
  (simulateQ (fullImplBaseDF sm Δ qep sameHdr cfg) B).run (initState sm k b)

/-- Guessed `DeliverForge` authenticity game for target `(tLStar, tStar)`. -/
@[expose] def forgeGameGuessed (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ)
    [SampleableType Key] [SampleableType Coins]
    (sameHdr : C → C → Bool) (tLStar : Option ℕ) (tStar : ℕ)
    (B : AdversaryDF St Msg Coins C) : ProbComp Bool := do
  let (_, s) ← runBaseDF sm Δ qep sameHdr (Config.auth tStar) false B
  return s.win && authLosingConditionsAvoided Δ tLStar tStar s

@[expose] noncomputable def forgeGuessedAdvantage (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ)
    [SampleableType Key] [SampleableType Coins]
    (sameHdr : C → C → Bool) (tLStar : Option ℕ) (tStar : ℕ)
    (B : AdversaryDF St Msg Coins C) : ℝ≥0∞ :=
  𝒟[forgeGameGuessed sm Δ qep sameHdr tLStar tStar B] {true}

end GamesDF

/-! ## Triviality of in-transit records -/

section BoundaryA

theorem inTransit_mem_trans {St Msg C : Type} [DecidableEq C]
    {s : GameState St Msg C} {Q : Party} {c : C} {r : Record Msg C}
    (h : s.inTransit Q c = some r) :
    r ∈ s.trans ∧ r.pos.sender = Q ∧ r.ct = c := by
  unfold GameState.inTransit at h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp.1, hp.2⟩

theorem trivial_false_of_inTransit_uncomp {St Msg C : Type} [DecidableEq C]
    (Δ : ℕ) {s : GameState St Msg C} {Q : Party} {c : C} {r : Record Msg C}
    (h : s.inTransit Q c = some r) (hcomp : s.comp.contains r.pos = false) :
    s.trivial Δ r.pos = false := by
  unfold GameState.trivial
  rw [List.any_eq_true.mpr ⟨r, (inTransit_mem_trans h).1, by simp⟩, hcomp]; rfl

end BoundaryA

end CryptoGames.SM.Construction.DeliverForge
