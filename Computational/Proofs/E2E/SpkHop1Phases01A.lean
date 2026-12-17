/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SpkHop1 -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import VCVio.EvalDist.EvalDistEq

/-!
# Parameterized Hop-2 Runner and Phases 1–2

Defines `Hop2RunCfg` to unify plain and tracker-halted Hop-2/SPK game evaluators (`runHop2Cfg`),
and proves the generic absorbing-state, Phase 2, and Phase 1 hybrid-transition bounds once for all
conforming configurations.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Classical OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.SpkHop1

open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CryptoGames.HMAC CryptoGames.MACScheme CBC
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSM.Proofs.Refinement (GameSt)

/-! ## Parameterized Hop-2 / SPK Runner Configuration -/

section RunCfg

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC]

local notation "AdSpec" ℓ:arg =>
  unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes
local notation "CfgR" ℓ:arg decT:arg encT:arg =>
  configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := CBC.Plain ℓ) decT encT

abbrev SendRecEq {ℓ : ℕ} (P : Params Bytes PQC) (f : GameSt Bytes ℓ → GameSt Bytes ℓ)
    (s₁ : GameSt Bytes ℓ) (Q : Party) (m : CBC.Plain ℓ) (coins : PQC) (isCh : Bool) : Prop :=
  let o₁ := (sessionSchemeU P ℓ).send (s₁.st Q) m coins
  let o₂ := (sessionSchemeU P ℓ).send ((f s₁).st Q) m coins
  o₂.2 = o₁.2 ∧
    (f s₁).record 3 Q o₂.1 ⟨⟨Q, (f s₁).epoch Q, (f s₁).idx Q + 1⟩, m, o₂.2⟩ isCh =
      f (s₁.record 3 Q o₁.1 ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m, o₁.2⟩ isCh)

/-- Configuration abstracting the tracker state threaded through `transmit`, `chall`, and
`deliver` in both plain (`Unit`) and `KemFailSessionTrack`-halted Hop-2 / SPK reductions. -/
structure Hop2RunCfg (Pt PQC Tr : Type) [SampleableType PQC] (ℓ : ℕ)
    (P : Params Bytes PQC) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (qep : ℕ) where
  transmitStep : Party × CBC.Plain ℓ × Option PQC → GameSt Bytes ℓ → Tr →
    ProbComp ((Option Bytes × GameSt Bytes ℓ) × Tr)
  challStep : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC → GameSt Bytes ℓ → Tr →
    ProbComp ((Option Bytes × GameSt Bytes ℓ) × Tr)
  onDeliver : Tr → Party × Bytes → Option (SM.RecvResult (CBC.Plain ℓ)) → Tr
  transmit_support : ∀ x s tr z, z ∈ support (transmitStep x s tr) →
    z.1 = (none, s) ∨ z.1 ∈ support ((SM.transmitR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) x).run s)
  chall_support : ∀ x s tr z, z ∈ support (challStep x s tr) →
    z.1 = (none, s) ∨ z.1 ∈ support ((SM.challR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) x).run s)
  transmit_mapSt : ∀ (f : GameSt Bytes ℓ → GameSt Bytes ℓ)
      (x : Party × CBC.Plain ℓ × Option PQC) (s : GameSt Bytes ℓ) (tr : Tr),
      (CfgR ℓ decT encT).sendOK (f s) x.1 = (CfgR ℓ decT encT).sendOK s x.1 →
      (f s).win = s.win →
      (∀ bad, (f s).epMgmt 3 qep x.1 bad = Option.map f (s.epMgmt 3 qep x.1 bad)) →
      ((CfgR ℓ decT encT).sendOK s x.1 = true → s.win = false →
        ∀ bad s₁ coins, s.epMgmt 3 qep x.1 bad = some s₁ →
          SendRecEq P f s₁ x.1 x.2.1 coins false) →
      transmitStep x (f s) tr = Prod.map (Prod.map id f) id <$> transmitStep x s tr
  chall_mapSt : ∀ (f : GameSt Bytes ℓ → GameSt Bytes ℓ)
      (x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC) (s : GameSt Bytes ℓ) (tr : Tr),
      (CfgR ℓ decT encT).sendOK (f s) x.1 = (CfgR ℓ decT encT).sendOK s x.1 →
      (f s).win = s.win → (f s).b = s.b →
      (∀ bad, (f s).epMgmt 3 qep x.1 bad = Option.map f (s.epMgmt 3 qep x.1 bad)) →
      ((CfgR ℓ decT encT).sendOK s x.1 = true → s.win = false →
        ∀ bad s₁, s.epMgmt 3 qep x.1 bad = some s₁ →
          (f s₁).safeCh 3 x.1 = s₁.safeCh 3 x.1 ∧
            (CfgR ℓ decT encT).base.challAllowedIn ((f s₁).epoch x.1) =
              (CfgR ℓ decT encT).base.challAllowedIn (s₁.epoch x.1) ∧
            (CfgR ℓ decT encT).base.challMsg ((f s₁).epoch x.1) =
              (CfgR ℓ decT encT).base.challMsg (s₁.epoch x.1)) →
      ((CfgR ℓ decT encT).sendOK s x.1 = true → s.win = false →
        ∀ bad s₁ m coins, s.epMgmt 3 qep x.1 bad = some s₁ → SendRecEq P f s₁ x.1 m coins true) →
      challStep x (f s) tr = Prod.map (Prod.map id f) id <$> challStep x s tr

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- Untracked (`Tr := Unit`) runner configuration matching `hop2Impl` and `spkOracleImpl`. -/
@[expose] def plainRunCfg {ℓ : ℕ} (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qep : ℕ) :
    Hop2RunCfg Pt PQC Unit ℓ P decT encT qep where
  transmitStep x s tr :=
    (·, tr) <$> (SM.transmitR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) x).run s
  challStep x s tr :=
    (·, tr) <$> (SM.challR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) x).run s
  onDeliver tr _ _ := tr
  transmit_support _ _ _ z hz := by
    simp only [support_map, Set.mem_image] at hz; rcases hz with ⟨a, ha, rfl⟩; exact .inr ha
  chall_support _ _ _ z hz := by
    simp only [support_map, Set.mem_image] at hz; rcases hz with ⟨a, ha, rfl⟩; exact .inr ha
  transmit_mapSt f x s tr hok hw hep hsend := by
    rcases x with ⟨Q, m, r⟩; dsimp only at hok hep hsend
    have htr : (SM.transmitR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) (Q, m, r)).run (f s) =
        Prod.map id f <$> (SM.transmitR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) (Q, m, r)).run s := by
      unfold SM.transmitR SM.transmitImpl
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hok]
      cases hk : (CfgR ℓ decT encT).sendOK s Q
      · simp [StateT.run_pure]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hw]
        cases hwf : s.win
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, bind_assoc, pure_bind, map_bind]
          refine bind_congr fun cb => ?_; rw [hep cb.2]
          cases hs₁ : s.epMgmt 3 qep Q cb.2 with
          | none => simp [StateT.run_pure]
          | some s₁ =>
            obtain ⟨hc1, hc2⟩ := hsend hk hwf cb.2 s₁ cb.1 hs₁
            simp only [Option.map_some, StateT.run_bind, StateT.run_set, StateT.run_pure,
              pure_bind, map_pure, Prod.map_apply, id_eq]
            exact congrArg pure (Prod.ext (congrArg some hc1) hc2)
        · simp [StateT.run_pure]
    change (·, tr) <$> _ = _; rw [htr]; simp [map_eq_bind_pure_comp, bind_assoc]
  chall_mapSt f x s tr hok hw hb hep hsafe hsend := by
    rcases x with ⟨Q, m₀, m₁, r⟩; dsimp only at hok hep hsafe hsend
    have hch_eq : (SM.challR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) (Q, m₀, m₁, r)).run (f s) =
        Prod.map id f <$> (SM.challR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) (Q, m₀, m₁, r)).run s := by
      unfold SM.challR SM.challImpl
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hok]
      cases hk : (CfgR ℓ decT encT).sendOK s Q
      · simp [StateT.run_pure]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hw]
        cases hwf : s.win
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, bind_assoc, pure_bind, map_bind]
          refine bind_congr fun cb => ?_; rw [hep cb.2]
          cases hs₁ : s.epMgmt 3 qep Q cb.2 with
          | none => simp [StateT.run_pure]
          | some s₁ =>
            obtain ⟨hsf, hall, hmsg⟩ := hsafe hk hwf cb.2 s₁ hs₁
            simp only [Option.map_some, hsf, hall, hmsg, hb]
            cases (!s₁.safeCh 3 Q || !(CfgR ℓ decT encT).base.challAllowedIn (s₁.epoch Q))
            · obtain ⟨hc1, hc2⟩ := hsend hk hwf cb.2 s₁
                (((CfgR ℓ decT encT).base.challMsg (s₁.epoch Q)).getD (if s.b then m₁ else m₀)) cb.1 hs₁
              simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
                StateT.run_pure, pure_bind, map_pure, Prod.map_apply, id_eq]
              exact congrArg pure (Prod.ext (congrArg some hc1) hc2)
            · simp [StateT.run_pure]
        · simp [StateT.run_pure]
    change (·, tr) <$> _ = _; rw [hch_eq]; simp [map_eq_bind_pure_comp, bind_assoc]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem plainRunCfg_transmitStep {ℓ : ℕ} (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qep : ℕ)
    (x : Party × CBC.Plain ℓ × Option PQC) (s : GameSt Bytes ℓ) (tr : Unit) :
    (plainRunCfg P decT encT qep).transmitStep x s tr =
      (·, tr) <$> (SM.transmitR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) x).run s := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem plainRunCfg_challStep {ℓ : ℕ} (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qep : ℕ)
    (x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC) (s : GameSt Bytes ℓ) (tr : Unit) :
    (plainRunCfg P decT encT qep).challStep x s tr =
      (·, tr) <$> (SM.challR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) x).run s := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem plainRunCfg_onDeliver {ℓ : ℕ} (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qep : ℕ)
    (tr : Unit) (y : Party × Bytes) (r : Option (SM.RecvResult (CBC.Plain ℓ))) :
    (plainRunCfg P decT encT qep).onDeliver tr y r = tr := rfl

/-- Parameterized Hop-2 oracle implementation threading `Tr`. -/
@[expose] def hop2CfgImpl {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256) (h : Hop2Hyb Pt) :
    QueryImpl (AdSpec ℓ) (StateT (Hop2State Pt ℓ) (StateT Tr (Hop2Comp Pt)))
  | .inl u => StateT.lift (StateT.lift (OracleSpec.query (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inl u)))
  | .inr (.inl (.inl (.inl (.inl y)))) =>
    StateT.mk fun st => StateT.mk fun tr =>
      (fun z => ((z.1.1, (z.1.2, st.2)), z.2)) <$>
        (liftM (cfg.transmitStep y st.1 tr) : Hop2Comp Pt _)
  | .inr (.inl (.inl (.inl (.inr y)))) =>
    StateT.mk fun st => StateT.mk fun tr =>
      (fun z => ((z.1.1, (z.1.2, st.2)), z.2)) <$>
        (liftM (cfg.challStep y st.1 tr) : Hop2Comp Pt _)
  | .inr (.inl (.inl (.inr y))) =>
    StateT.mk fun st => StateT.mk fun tr =>
      (fun rs => (rs, cfg.onDeliver tr y rs.1)) <$> (hop2Deliver P Dh encT decT s h y).run st
  | .inr (.inl (.inr y)) =>
    StateT.mk fun st => StateT.lift ((hop2Inject P Dh encT decT qep s h y).run st)
  | .inr (.inr y) =>
    StateT.mk fun st => StateT.lift ((hop2Lift (SM.corrR (CfgR ℓ decT encT) y)).run st)

/-- Parameterized `lazyImpl` evaluator for `hop2CfgImpl`. -/
@[expose] def runHop2Cfg {Tr : Type} {ℓ : ℕ} {β : Type} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256) (h : Hop2Hyb Pt)
    (oa : OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) : ProbComp Bool :=
  (simulateQ (lazyImpl (Pt := Pt)) (do
    let ((_, st'), _) ← ((simulateQ (hop2CfgImpl cfg Dh s h) oa).run st).run tr
    return st'.2.bad)).run' tbl

section CfgLemmas

variable {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
variable {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
variable (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
variable (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256) (h : Hop2Hyb Pt)

omit [SampleableType Pt] in
@[simp] theorem runHop2Cfg_pure {β : Type} (a : β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) :
    runHop2Cfg cfg Dh s h (pure a) st tr tbl = pure st.2.bad := rfl

omit [SampleableType Pt] in
theorem runHop2Cfg_bind_query {β : Type} (t : (AdSpec ℓ).Domain)
    (k : (AdSpec ℓ).Range t → OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) :
    runHop2Cfg cfg Dh s h (liftM (OracleSpec.query (spec := AdSpec ℓ) t) >>= k) st tr tbl =
      (do
        let z ← (simulateQ (lazyImpl (Pt := Pt))
          (((hop2CfgImpl cfg Dh s h t).run st).run tr)).run tbl
        runHop2Cfg cfg Dh s h (k z.1.1.1) z.1.1.2 z.1.2 z.2) := by
  unfold runHop2Cfg
  simp only [StateT.run'_eq, simulateQ_bind, simulateQ_pure, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind, StateT.run_pure,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

omit [SampleableType Pt] in
theorem runHop2Cfg_unif {β : Type} (u : unifSpec.Domain)
    (k : unifSpec.Range u → OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) :
    (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        (((hop2CfgImpl cfg Dh s h (.inl u)).run st).run tr)).run tbl
      runHop2Cfg cfg Dh s h (k z.1.1.1) z.1.1.2 z.1.2 z.2) =
    (do
      let a ← (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _)
      runHop2Cfg cfg Dh s h (k a) st tr tbl) := by
  simp [hop2CfgImpl, lazyImpl, QueryImpl.add_apply_inl, StateT.run_lift,
    StateT.run_monadLift, monadLift_self, map_eq_bind_pure_comp, bind_assoc]

omit [SampleableType Pt] in
theorem runHop2Cfg_transmit {β : Type} (y : Party × CBC.Plain ℓ × Option PQC)
    (k : Option Bytes → OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) :
    (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        (((hop2CfgImpl cfg Dh s h (.inr (.inl (.inl (.inl (.inl y)))))).run st).run tr)).run tbl
      runHop2Cfg cfg Dh s h (k z.1.1.1) z.1.1.2 z.1.2 z.2) =
    (do
      let r ← cfg.transmitStep y st.1 tr
      runHop2Cfg cfg Dh s h (k r.1.1) (r.1.2, st.2) r.2 tbl) := by
  simp [hop2CfgImpl, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_lazyImpl_liftM,
    StateT.run_bind, StateT.run_pure, bind_assoc]

omit [SampleableType Pt] in
theorem runHop2Cfg_chall {β : Type} (y : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC)
    (k : Option Bytes → OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) :
    (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        (((hop2CfgImpl cfg Dh s h (.inr (.inl (.inl (.inl (.inr y)))))).run st).run tr)).run tbl
      runHop2Cfg cfg Dh s h (k z.1.1.1) z.1.1.2 z.1.2 z.2) =
    (do
      let r ← cfg.challStep y st.1 tr
      runHop2Cfg cfg Dh s h (k r.1.1) (r.1.2, st.2) r.2 tbl) := by
  simp [hop2CfgImpl, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_lazyImpl_liftM,
    StateT.run_bind, StateT.run_pure, bind_assoc]

omit [SampleableType Pt] in
theorem runHop2Cfg_deliver {β : Type} (y : Party × Bytes)
    (k : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) :
    (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        (((hop2CfgImpl cfg Dh s h (.inr (.inl (.inl (.inr y))))).run st).run tr)).run tbl
      runHop2Cfg cfg Dh s h (k z.1.1.1) z.1.1.2 z.1.2 z.2) =
    (do
      let z ← (simulateQ (lazyImpl (Pt := Pt)) ((hop2Deliver P Dh encT decT s h y).run st)).run tbl
      runHop2Cfg cfg Dh s h (k z.1.1) z.1.2 (cfg.onDeliver tr y z.1.1) z.2) := by
  simp [hop2CfgImpl, map_eq_bind_pure_comp, simulateQ_bind, StateT.run_bind, StateT.run_pure,
    bind_assoc]

omit [SampleableType Pt] in
theorem runHop2Cfg_inject {β : Type} (y : Party × Bytes)
    (k : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) :
    (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        (((hop2CfgImpl cfg Dh s h (.inr (.inl (.inr y)))).run st).run tr)).run tbl
      runHop2Cfg cfg Dh s h (k z.1.1.1) z.1.1.2 z.1.2 z.2) =
    (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Inject P Dh encT decT qep s h y).run st)).run tbl
      runHop2Cfg cfg Dh s h (k z.1.1) z.1.2 tr z.2) := by
  simp [hop2CfgImpl, StateT.run_lift, map_eq_bind_pure_comp, simulateQ_bind, StateT.run_bind,
    StateT.run_pure, bind_assoc]

omit [SampleableType Pt] in
theorem runHop2Cfg_corr {β : Type} (Q : Party)
    (k : Option (GhostState Bytes) → OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) :
    (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        (((hop2CfgImpl cfg Dh s h (.inr (.inr Q))).run st).run tr)).run tbl
      runHop2Cfg cfg Dh s h (k z.1.1.1) z.1.1.2 z.1.2 z.2) =
    (do
      let r ← (SM.corrR (CfgR ℓ decT encT) Q).run st.1
      runHop2Cfg cfg Dh s h (k r.1) (r.2, st.2) tr tbl) := by
  simp [hop2CfgImpl, hop2Lift, StateT.run_lift, map_eq_bind_pure_comp, simulateQ_bind,
    simulateQ_lazyImpl_liftM, StateT.run_bind, StateT.run_pure, bind_assoc]

omit [SampleableType Pt] in
theorem runHop2_eq_runHop2Cfg {β : Type} (oa : OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256)) :
    runHop2 P Dh encT decT qep s h oa st tbl =
      runHop2Cfg (plainRunCfg P decT encT qep) Dh s h oa st () tbl := by
  induction oa using OracleComp.inductionOn generalizing st tbl with
  | pure a => rfl
  | query_bind t k ih =>
    rw [runHop2_bind_query, runHop2Cfg_bind_query (cfg := plainRunCfg P decT encT qep)]
    rcases t with u | ((((y_tr | y_ch) | y_del) | y_inj) | y_corr)
    · rw [runHop2_unif, runHop2Cfg_unif]; exact bind_congr fun a => ih a st tbl
    · dsimp only [hop2Impl]; rw [runHop2_hop2Lift', runHop2Cfg_transmit]
      simp only [plainRunCfg_transmitStep, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      exact bind_congr fun r => ih r.1 (r.2, st.2) tbl
    · dsimp only [hop2Impl]; rw [runHop2_hop2Lift', runHop2Cfg_chall]
      simp only [plainRunCfg_challStep, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      exact bind_congr fun r => ih r.1 (r.2, st.2) tbl
    · dsimp only [hop2Impl]; rw [runHop2Cfg_deliver]
      exact bind_congr fun z => ih z.1.1 z.1.2 z.2
    · dsimp only [hop2Impl]; rw [runHop2Cfg_inject]
      exact bind_congr fun z => ih z.1.1 z.1.2 z.2
    · dsimp only [hop2Impl]; rw [runHop2_hop2Lift', runHop2Cfg_corr]
      exact bind_congr fun r => ih r.1 (r.2, st.2) tbl

omit [SampleableType Pt] in
theorem evalDist_runHop2Cfg_tbl_cons_fresh {β : Type} (oa : OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256))
    (I : Pt) (hfresh : tbl.lookup I = none) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u =>
        runHop2Cfg cfg Dh s h oa st tr ((I, u) :: tbl)] =
      𝒟[runHop2Cfg cfg Dh s h oa st tr tbl] :=
  evalDist_lazyImpl_cons_fresh _ I tbl hfresh

omit [SampleableType Pt] in
theorem evalDist_runHop2Cfg_tbl_discard {β : Type} (oa : OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) (I : Pt) :
    𝒟[(do let (_, tbl') ← (lazyStep I).run tbl; runHop2Cfg cfg Dh s h oa st tr tbl')] =
      𝒟[runHop2Cfg cfg Dh s h oa st tr tbl] := by
  simpa [runHop2Cfg, StateT.run'_eq, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc] using
    evalDist_lazyStep_discard I (do
      let ((_, fin), _) ← ((simulateQ (hop2CfgImpl cfg Dh s h) oa).run st).run tr
      return fin.2.bad) tbl

omit [SampleableType Pt] in
theorem simulateQ_hop2CfgImpl_withLazy_congr {β : Type} (oa : OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr)
    {l₁ l₂ : List ((ℕ × Pt) × BitVec 256)} (hlook : LookupEq l₁ l₂) :
    (do let ((_, st'), _) ← ((simulateQ (hop2CfgImpl cfg Dh s h) oa).run (withLazy l₁ st)).run tr
        return st'.2.bad) =
    (do let ((_, st'), _) ← ((simulateQ (hop2CfgImpl cfg Dh s h) oa).run (withLazy l₂ st)).run tr
        return st'.2.bad) := by
  induction oa using OracleComp.inductionOn generalizing st tr l₁ l₂ with
  | pure a => simp [StateT.run_pure, withLazy]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    rcases t with u | ((((y_tr | y_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | y_corr)
    · simp only [hop2CfgImpl, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
        pure_bind]
      exact bind_congr fun a => ih a st tr hlook
    · simp only [hop2CfgImpl, StateT.run_mk, withLazy, map_eq_bind_pure_comp, bind_assoc,
        pure_bind, Function.comp_apply]
      exact bind_congr fun r => ih r.1.1 (r.1.2, st.2) r.2 hlook
    · simp only [hop2CfgImpl, StateT.run_mk, withLazy, map_eq_bind_pure_comp, bind_assoc,
        pure_bind, Function.comp_apply]
      exact bind_congr fun r => ih r.1.1 (r.1.2, st.2) r.2 hlook
    · simp only [hop2CfgImpl, StateT.run_mk, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_apply]
      by_cases hw : st.1.win = true
      · unfold hop2Deliver
        simp only [StateT.run_bind, StateT.run_get, pure_bind, withLazy, hw, ↓reduceIte, StateT.run_pure]
        exact ih none st (cfg.onDeliver tr (Q, c) none) hlook
      · have hwF := Bool.eq_false_iff.mpr hw
        cases hin : st.1.inTransit Q.other c with
        | none =>
          unfold hop2Deliver
          simp only [StateT.run_bind, StateT.run_get, pure_bind, withLazy, hwF, Bool.false_eq_true,
            ↓reduceIte, hin, StateT.run_pure]
          exact ih none st (cfg.onDeliver tr (Q, c) none) hlook
        | some r =>
          rw [hop2Deliver_run_withLazy P Dh encT decT s h Q c l₁ st r hwF hin,
            hop2Deliver_run_withLazy P Dh encT decT s h Q c l₂ st r hwF hin]
          simp only [bind_assoc]; refine bind_congr fun rc => ?_
          cases hop2LazyKey P Dh encT decT h (st.1.st Q) c st with
          | none =>
            simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
            exact bind_congr fun _ => ih _ _ _ hlook
          | some val =>
            rcases val with ⟨tq, msg, sc⟩; dsimp only []; rw [hlook tq]
            cases l₂.lookup tq with
            | some u => simp only [pure_bind]; exact ih _ _ _ hlook
            | none =>
              simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
              exact bind_congr fun u => ih _ _ _ (hlook.cons tq u)
    · simp only [hop2CfgImpl, StateT.run_mk, StateT.run_lift, bind_assoc, pure_bind]
      by_cases hg : (st.1.win || (st.1.inTransit Q.other c).isSome || !(st.1.safeInj 3) ||
          !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
      · unfold hop2Inject
        simp only [StateT.run_bind, StateT.run_get, pure_bind, withLazy, hg, ↓reduceIte, StateT.run_pure]
        exact ih none st tr hlook
      · have hgF := Bool.eq_false_iff.mpr hg
        rw [hop2Inject_run_withLazy P Dh encT decT qep s h Q c l₁ st hgF,
          hop2Inject_run_withLazy P Dh encT decT qep s h Q c l₂ st hgF]
        simp only [bind_assoc]; refine bind_congr fun rc => ?_
        cases hop2LazyKey P Dh encT decT h (st.1.st Q) c st with
        | none =>
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
          exact bind_congr fun _ => ih _ _ tr hlook
        | some val =>
          rcases val with ⟨tq, msg, sc⟩; dsimp only []; rw [hlook tq]
          cases l₂.lookup tq with
          | some u => simp only [pure_bind]; exact ih _ _ tr hlook
          | none =>
            simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
            exact bind_congr fun u => ih _ _ tr (hlook.cons tq u)
    · simp only [hop2CfgImpl, hop2Lift, StateT.run_mk, StateT.run_lift, withLazy,
        bind_assoc, pure_bind]
      exact bind_congr fun r => ih r.1 (r.2, st.2) tr hlook

omit [SampleableType Pt] in
theorem runHop2Cfg_withLazy_congr {β : Type} (oa : OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256))
    {l₁ l₂ : List ((ℕ × Pt) × BitVec 256)} (hlook : LookupEq l₁ l₂) :
    runHop2Cfg cfg Dh s h oa (withLazy l₁ st) tr tbl =
      runHop2Cfg cfg Dh s h oa (withLazy l₂ st) tr tbl := by
  unfold runHop2Cfg; rw [simulateQ_hop2CfgImpl_withLazy_congr cfg Dh s h oa st tr hlook]

omit [SampleableType Pt] in
theorem runHop2Cfg_recvWithPost {β : Type} (Q : Party) (c : Bytes)
    (l : List ((ℕ × Pt) × BitVec 256)) (st : Hop2State Pt ℓ)
    (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr) (tbl : List (Pt × BitVec 256))
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsHop2Post P s Q c (st.1.st Q) post)
    (k : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) β) :
    (do
      let z ← (simulateQ (lazyImpl (Pt := Pt)) (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT h (st.1.st Q) c rc).run (withLazy l st)
        return post res.1 res.2)).run tbl
      runHop2Cfg cfg Dh s h (k z.1.1) z.1.2 (tr_next z.1.1) z.2) =
    (do
      let rc ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      match hop2LazyKey P Dh encT decT h (st.1.st Q) c st with
      | none =>
        let z ← (simulateQ (lazyImpl (Pt := Pt))
          ((hop2Recv P Dh encT decT h (st.1.st Q) c rc).run (withLazy [] st))).run tbl
        let p := post z.1.1 st
        runHop2Cfg cfg Dh s h (k p.1) (withLazy l p.2) (tr_next p.1) z.2
      | some (tq, msg, sc) =>
        match l.lookup tq with
        | some u =>
          let p := post (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u) st
          runHop2Cfg cfg Dh s h (k p.1) (withLazy l p.2) (tr_next p.1) tbl
        | none =>
          let u ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
          let p := post (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u) st
          runHop2Cfg cfg Dh s h (k p.1) (withLazy ((tq, u) :: l) p.2) (tr_next p.1) tbl) := by
  have h1 : (do
      let rc ← hop2Unif (Pt := Pt)
      let res ← (hop2Recv P Dh encT decT h (st.1.st Q) c rc).run (withLazy l st)
      return post res.1 res.2) =
    (do
      let rc ← hop2Unif (Pt := Pt)
      match hop2LazyKey P Dh encT decT h (st.1.st Q) c st with
      | none =>
        (fun r => ((post r.1 st).1, withLazy l (post r.1 st).2)) <$>
          (hop2Recv P Dh encT decT h (st.1.st Q) c rc).run (withLazy [] st)
      | some (tq, msg, sc) =>
        match l.lookup tq with
        | some u =>
          pure ((post (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u) st).1,
            withLazy l (post (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u) st).2)
        | none =>
          (fun u => ((post (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u) st).1,
            withLazy ((tq, u) :: l)
              (post (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u) st).2)) <$>
            hop2Unif (Pt := Pt)) :=
    bind_congr fun rc => hop2RecvWithPost_withLazy P Dh encT decT s h Q c (st.1.st Q) post hpost rc l st
  rw [h1]
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_lazyImpl_hop2Unif,
    stateT_lift_probComp_run, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  refine bind_congr fun rc => ?_
  cases hop2LazyKey P Dh encT decT h (st.1.st Q) c st with
  | none => simp [simulateQ_bind]
  | some val =>
    rcases val with ⟨tq, msg, sc⟩; dsimp only []
    cases l.lookup tq with
    | some u => simp [StateT.run_pure]
    | none =>
      simp [simulateQ_bind, StateT.run_bind, simulateQ_lazyImpl_hop2Unif,
        StateT.run_pure, map_eq_bind_pure_comp, bind_assoc]

omit [SampleableType Pt] in
private theorem evalDist_runHop2Cfg_recvWithPost_cons_fresh {β : Type} (Q : Party) (c : Bytes)
    (st : Hop2State Pt ℓ) (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr)
    (tbl : List (Pt × BitVec 256))
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsHop2Post P s Q c (st.1.st Q) post)
    (k : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) β)
    (l : List ((ℕ × Pt) × BitVec 256)) (tq : ℕ × Pt) (hfresh : l.lookup tq = none)
    (ih : ∀ a st' tr' tbl' l', l'.lookup tq = none →
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u =>
          runHop2Cfg cfg Dh s h (k a) (withLazy ((tq, u) :: l') st') tr' tbl'] =
        𝒟[runHop2Cfg cfg Dh s h (k a) (withLazy l' st') tr' tbl']) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u => do
        let z ← (simulateQ (lazyImpl (Pt := Pt)) (do
          let rc ← hop2Unif (Pt := Pt)
          let res ← (hop2Recv P Dh encT decT h (st.1.st Q) c rc).run (withLazy ((tq, u) :: l) st)
          return post res.1 res.2)).run tbl
        runHop2Cfg cfg Dh s h (k z.1.1) z.1.2 (tr_next z.1.1) z.2] =
    𝒟[do
        let z ← (simulateQ (lazyImpl (Pt := Pt)) (do
          let rc ← hop2Unif (Pt := Pt)
          let res ← (hop2Recv P Dh encT decT h (st.1.st Q) c rc).run (withLazy l st)
          return post res.1 res.2)).run tbl
        runHop2Cfg cfg Dh s h (k z.1.1) z.1.2 (tr_next z.1.1) z.2] := by
  have hl1 : ∀ u, (do
      let z ← (simulateQ (lazyImpl (Pt := Pt)) (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT h (st.1.st Q) c rc).run (withLazy ((tq, u) :: l) st)
        return post res.1 res.2)).run tbl
      runHop2Cfg cfg Dh s h (k z.1.1) z.1.2 (tr_next z.1.1) z.2) = _ :=
    fun u => runHop2Cfg_recvWithPost cfg Dh s h Q c ((tq, u) :: l) st tr_next tbl post hpost k
  simp_rw [hl1, runHop2Cfg_recvWithPost cfg Dh s h Q c l st tr_next tbl post hpost k]
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ BitVec 256)]
  refine evalDist_bind_congr ($ᵗ BitVec 256) _ _ fun rc => ?_
  cases hop2LazyKey P Dh encT decT h (st.1.st Q) c st with
  | none =>
    dsimp only []
    rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)]
    exact evalDist_bind_congr _ _ _ fun z =>
      ih (post z.1.1 st).1 (post z.1.1 st).2 (tr_next (post z.1.1 st).1) z.2 l hfresh
  | some val =>
    rcases val with ⟨tq', msg, sc⟩; dsimp only [List.lookup]
    by_cases heq : (tq' == tq) = true
    · obtain rfl := eq_of_beq heq; simp only [heq, hfresh]
    · have hne : (tq' == tq) = false := Bool.eq_false_iff.mpr heq
      have hne_val : tq' ≠ tq := beq_eq_false_iff_ne.mp hne
      simp only [hne]
      cases l.lookup tq' with
      | some u' => exact ih _ _ _ tbl l hfresh
      | none =>
        dsimp only []
        rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ BitVec 256)]
        refine evalDist_bind_congr ($ᵗ BitVec 256) _ _ fun u' => ?_
        have hswap : ∀ u,
            runHop2Cfg cfg Dh s h (k (post (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u') st).1)
              (withLazy ((tq', u') :: (tq, u) :: l)
                (post (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u') st).2)
              (tr_next (post (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u') st).1) tbl =
            runHop2Cfg cfg Dh s h (k (post (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u') st).1)
              (withLazy ((tq, u) :: (tq', u') :: l)
                (post (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u') st).2)
              (tr_next (post (hop2OffChainOut P ℓ (st.1.st Q) msg sc rc u') st).1) tbl :=
          fun u => runHop2Cfg_withLazy_congr cfg Dh s h _ _ _ tbl
            (LookupEq.swap_cons tq' tq u' u l hne_val)
        simp_rw [hswap]
        have hfresh' : (((tq', u') :: l).lookup tq) = none := by
          simp [List.lookup, beq_eq_false_iff_ne.mpr hne_val.symm, hfresh]
        exact ih _ _ _ tbl ((tq', u') :: l) hfresh'

omit [SampleableType Pt] in
theorem evalDist_runHop2Cfg_lazy_cons_fresh {β : Type} (oa : OracleComp (AdSpec ℓ) β)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256))
    (l : List ((ℕ × Pt) × BitVec 256)) (tq : ℕ × Pt) (hfresh : l.lookup tq = none) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u =>
        runHop2Cfg cfg Dh s h oa (withLazy ((tq, u) :: l) st) tr tbl] =
      𝒟[runHop2Cfg cfg Dh s h oa (withLazy l st) tr tbl] := by
  induction oa using OracleComp.inductionOn generalizing st tr tbl l with
  | pure a =>
    simp only [runHop2Cfg_pure, withLazy, OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]
  | query_bind t k ih =>
    simp_rw [runHop2Cfg_bind_query]
    rcases t with u_q | ((((y_tr | y_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | y_corr)
    · simp_rw [runHop2Cfg_unif]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)]
      exact evalDist_bind_congr _ _ _ fun a => ih a st tr tbl l hfresh
    · simp_rw [runHop2Cfg_transmit, withLazy]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)]
      exact evalDist_bind_congr _ _ _ fun r => ih r.1.1 (r.1.2, st.2) r.2 tbl l hfresh
    · simp_rw [runHop2Cfg_chall, withLazy]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)]
      exact evalDist_bind_congr _ _ _ fun r => ih r.1.1 (r.1.2, st.2) r.2 tbl l hfresh
    · simp_rw [runHop2Cfg_deliver]
      by_cases hw : st.1.win = true
      · simp only [hop2Deliver, StateT.run_bind, StateT.run_get, pure_bind, withLazy, hw,
          ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact ih none st _ tbl l hfresh
      · have hwF := Bool.eq_false_iff.mpr hw
        cases hin : st.1.inTransit Q.other c with
        | none =>
          simp only [hop2Deliver, StateT.run_bind, StateT.run_get, pure_bind, withLazy, hwF,
            Bool.false_eq_true, ↓reduceIte, hin, StateT.run_pure, simulateQ_pure]
          exact ih none st _ tbl l hfresh
        | some r =>
          simp_rw [fun l' => hop2Deliver_run_eq_post P Dh encT decT s h Q c (withLazy l' st) r hwF hin]
          exact evalDist_runHop2Cfg_recvWithPost_cons_fresh cfg Dh s h Q c st
            (cfg.onDeliver tr (Q, c)) tbl _ (hop2DeliverPost_isHop2Post P s Q c (st.1.st Q) r)
            k l tq hfresh ih
    · simp_rw [runHop2Cfg_inject]
      by_cases hg : (st.1.win || (st.1.inTransit Q.other c).isSome || !(st.1.safeInj 3) ||
          !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
      · simp only [hop2Inject, StateT.run_bind, StateT.run_get, pure_bind, withLazy, hg,
          ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact ih none st tr tbl l hfresh
      · have hgF := Bool.eq_false_iff.mpr hg
        simp_rw [fun l' => hop2Inject_run_eq_post P Dh encT decT qep s h Q c (withLazy l' st) hgF]
        exact evalDist_runHop2Cfg_recvWithPost_cons_fresh cfg Dh s h Q c st
          (fun _ => tr) tbl _ (hop2InjectPost_isHop2Post (Pt := Pt) (ℓ := ℓ) P qep s Q c (st.1.st Q))
          k l tq hfresh ih
    · simp_rw [runHop2Cfg_corr, withLazy]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)]
      exact evalDist_bind_congr _ _ _ fun r => ih r.1 (r.2, st.2) tr tbl l hfresh

omit [SampleableType Pt] in
theorem simulateQ_lazyImpl_hop2CfgImpl_pureStep (k' : ℕ) (rc : Ratchet.RootKey × BitVec 256)
    (f : Pt → BitVec 256) (t : (AdSpec ℓ).Domain)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) :
    (simulateQ (lazyImpl (Pt := Pt))
      (((hop2CfgImpl cfg Dh s (pureStepHyb k' rc f) t).run st).run tr)).run tbl =
      (·, tbl) <$> simulateQ (pureStepImpl f)
        (((hop2CfgImpl cfg Dh s (pureStepHyb k' rc f) t).run st).run tr) := by
  rcases t with u | ((((y_tr | y_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | y_corr)
  · simp [hop2CfgImpl, lazyImpl, pureStepImpl, StateT.run_lift, StateT.run_monadLift,
      monadLift_self, StateT.run_pure, bind_assoc, pure_bind, map_eq_bind_pure_comp,
      Function.comp_apply]
  · simp [hop2CfgImpl, simulateQ_bind, simulateQ_lazyImpl_liftM, simulateQ_pureStepImpl_liftM,
      StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
  · simp [hop2CfgImpl, simulateQ_bind, simulateQ_lazyImpl_liftM, simulateQ_pureStepImpl_liftM,
      StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
  · dsimp only [hop2CfgImpl]
    have hp := simulateQ_lazyImpl_hop2Impl_pureStep P Dh encT decT qep s k' rc f
      (.inr (.inl (.inl (.inr (Q, c))))) st tbl
    dsimp only [hop2Impl] at hp
    simp only [StateT.run_mk, map_eq_bind_pure_comp, simulateQ_bind, StateT.run_bind,
      simulateQ_pure, StateT.run_pure, Function.comp_apply, bind_assoc, pure_bind] at hp ⊢
    rw [hp]; simp [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  · dsimp only [hop2CfgImpl]
    have hp := simulateQ_lazyImpl_hop2Impl_pureStep P Dh encT decT qep s k' rc f
      (.inr (.inl (.inr (Q, c)))) st tbl
    dsimp only [hop2Impl] at hp
    simp only [StateT.run_mk, StateT.run_lift, map_eq_bind_pure_comp, simulateQ_bind,
      StateT.run_bind, simulateQ_pure, StateT.run_pure, Function.comp_apply, bind_assoc,
      pure_bind] at hp ⊢
    rw [hp]; simp [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  · simp [hop2CfgImpl, hop2Lift, StateT.run_lift, StateT.run_bind, simulateQ_bind,
      simulateQ_lazyImpl_liftM, simulateQ_pureStepImpl_liftM, StateT.run_pure,
      map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]

omit [SampleableType Pt] in
theorem simulateQ_prfReal_hop2CfgImpl_eq_runHop2Cfg {α : Type} (k' : ℕ)
    (rc : Ratchet.RootKey × BitVec 256) (f : Pt → BitVec 256)
    (m : OracleComp (AdSpec ℓ) α) (st : Hop2State Pt ℓ) (tr : Tr) :
    (do
      let ((_, fin), _) ← simulateQ (pureStepImpl f)
        (((simulateQ (hop2CfgImpl cfg Dh s (pureStepHyb k' rc f)) m).run st).run tr)
      return fin.2.bad : ProbComp Bool) =
      runHop2Cfg cfg Dh s (pureStepHyb k' rc f) m st tr [] := by
  have hrun : ∀ (oa : OracleComp (AdSpec ℓ) α) st tr tbl,
      (simulateQ (lazyImpl (Pt := Pt))
        (((simulateQ (hop2CfgImpl cfg Dh s (pureStepHyb k' rc f)) oa).run st).run tr)).run tbl =
      (·, tbl) <$> simulateQ (pureStepImpl f)
        (((simulateQ (hop2CfgImpl cfg Dh s (pureStepHyb k' rc f)) oa).run st).run tr) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro _ _ _; simp [StateT.run_pure]
    | query_bind t k ih =>
      intro st tr tbl
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        StateT.run_bind, simulateQ_lazyImpl_hop2CfgImpl_pureStep cfg Dh s k' rc f t st tr tbl,
        map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
      refine bind_congr fun z => ?_
      simpa only [map_eq_bind_pure_comp, Function.comp_apply, id_eq] using ih z.1.1 z.1.2 z.2 tbl
  unfold runHop2Cfg
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, hrun m st tr []]
  simp [StateT.run_pure, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem Hop2RunCfg.transmitStep_patchGamePartyIdx (m : ℕ) (rk : Ratchet.RootKey) (idx : Party → Option ℕ)
    (sg : GameSt Bytes ℓ) (tr : Tr) (y : Party × CBC.Plain ℓ × Option PQC) :
    cfg.transmitStep y (patchGamePartyIdx m rk idx sg) tr =
      Prod.map (Prod.map id (patchGamePartyIdx m rk idx)) id <$> cfg.transmitStep y sg tr := by
  refine cfg.transmit_mapSt (patchGamePartyIdx m rk idx) y sg tr
    (patchGamePartyIdx_noBobEpoch0 m rk idx sg y.1) rfl
    (patchGamePartyIdx_epMgmt m rk idx sg 3 qep y.1) ?_
  intro _ _ _ s₁ coins _
  have hst1 : (patchGamePartyIdx m rk idx s₁).st y.1 =
      patchPartyIdx m rk (idx y.1) (s₁.st y.1) := rfl
  have hep1 : (patchGamePartyIdx m rk idx s₁).epoch y.1 = s₁.epoch y.1 := rfl
  have hidx1 : (patchGamePartyIdx m rk idx s₁).idx y.1 = s₁.idx y.1 := rfl
  dsimp only [SendRecEq]; rw [hst1, hep1, hidx1]; simp only [sessionSchemeU, send_patchPartyIdx_eq]
  exact ⟨trivial, patchGamePartyIdx_record m rk idx s₁ 3 y.1
    (P.send (s₁.st y.1) y.2.1.toList coins).1 _ false⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem Hop2RunCfg.challStep_patchGamePartyIdx (m : ℕ) (rk : Ratchet.RootKey) (idx : Party → Option ℕ)
    (sg : GameSt Bytes ℓ) (tr : Tr) (y : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC) :
    cfg.challStep y (patchGamePartyIdx m rk idx sg) tr =
      Prod.map (Prod.map id (patchGamePartyIdx m rk idx)) id <$> cfg.challStep y sg tr := by
  refine cfg.chall_mapSt (patchGamePartyIdx m rk idx) y sg tr
    (patchGamePartyIdx_noBobEpoch0 m rk idx sg y.1) rfl rfl
    (patchGamePartyIdx_epMgmt m rk idx sg 3 qep y.1) (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩) ?_
  intro _ _ _ s₁ msg coins _
  have hst1 : (patchGamePartyIdx m rk idx s₁).st y.1 =
      patchPartyIdx m rk (idx y.1) (s₁.st y.1) := rfl
  have hep1 : (patchGamePartyIdx m rk idx s₁).epoch y.1 = s₁.epoch y.1 := rfl
  have hidx1 : (patchGamePartyIdx m rk idx s₁).idx y.1 = s₁.idx y.1 := rfl
  dsimp only [SendRecEq]; rw [hst1, hep1, hidx1]; simp only [sessionSchemeU, send_patchPartyIdx_eq]
  exact ⟨trivial, patchGamePartyIdx_record m rk idx s₁ 3 y.1
    (P.send (s₁.st y.1) msg.toList coins).1 _ true⟩

omit [SampleableType Pt] in
private theorem evalDist_runHop2Cfg_eq_of_inv (inv : Hop2State Pt ℓ → Prop) (b₀ : Bool)
    (hbad : ∀ st, inv st → st.2.bad = b₀)
    (htr : ∀ y st r, inv st → r ∈ support ((SM.transmitR (sessionSchemeU P ℓ) 3 qep
        (CfgR ℓ decT encT) y).run st.1) → inv (r.2, st.2))
    (hch : ∀ y st r, inv st → r ∈ support ((SM.challR (sessionSchemeU P ℓ) 3 qep
        (CfgR ℓ decT encT) y).run st.1) → inv (r.2, st.2))
    (hdel : ∀ Q c st tbl z, inv st → z ∈ support ((simulateQ (lazyImpl (Pt := Pt))
        ((hop2Deliver P Dh encT decT s h (Q, c)).run st)).run tbl) → inv z.1.2)
    (hinj : ∀ Q c st tbl z, inv st → z ∈ support ((simulateQ (lazyImpl (Pt := Pt))
        ((hop2Inject P Dh encT decT qep s h (Q, c)).run st)).run tbl) → inv z.1.2)
    (hcorr : ∀ Q st r, inv st → r ∈ support ((SM.corrR (CfgR ℓ decT encT) Q).run st.1) →
        inv (r.2, st.2))
    (oa : OracleComp (AdSpec ℓ) Bool) (st : Hop2State Pt ℓ) (tr : Tr)
    (tbl : List (Pt × BitVec 256)) (hinv : inv st) :
    𝒟[runHop2Cfg cfg Dh s h oa st tr tbl] {true} = 𝒟[(pure b₀ : ProbComp Bool)] {true} := by
  induction oa using OracleComp.inductionOn generalizing st tr tbl with
  | pure a => rw [runHop2Cfg_pure, hbad st hinv]
  | query_bind t k ih =>
    rw [runHop2Cfg_bind_query]
    rcases t with u_q | ((((y_tr | y_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | y_corr)
    · rw [runHop2Cfg_unif]
      exact bind_eq_of_support _ _ (measurableSet_singleton _) fun a _ => ih a st tr tbl hinv
    · rw [runHop2Cfg_transmit]
      refine bind_eq_of_support _ _ (measurableSet_singleton _) fun r hr => ?_
      rcases cfg.transmit_support y_tr st.1 tr r hr with heq | hmem
      · rw [heq]; exact ih none st r.2 tbl hinv
      · exact ih r.1.1 (r.1.2, st.2) r.2 tbl (htr y_tr st r.1 hinv hmem)
    · rw [runHop2Cfg_chall]
      refine bind_eq_of_support _ _ (measurableSet_singleton _) fun r hr => ?_
      rcases cfg.chall_support y_ch st.1 tr r hr with heq | hmem
      · rw [heq]; exact ih none st r.2 tbl hinv
      · exact ih r.1.1 (r.1.2, st.2) r.2 tbl (hch y_ch st r.1 hinv hmem)
    · rw [runHop2Cfg_deliver]
      exact bind_eq_of_support _ _ (measurableSet_singleton _) fun z hz =>
        ih z.1.1 z.1.2 _ z.2 (hdel Q c st tbl z hinv hz)
    · rw [runHop2Cfg_inject]
      exact bind_eq_of_support _ _ (measurableSet_singleton _) fun z hz =>
        ih z.1.1 z.1.2 tr z.2 (hinj Q c st tbl z hinv hz)
    · rw [runHop2Cfg_corr]
      exact bind_eq_of_support _ _ (measurableSet_singleton _) fun r hr =>
        ih r.1 (r.2, st.2) tr tbl (hcorr y_corr st r hinv hr)

omit [SampleableType Pt] in
private theorem evalDist_runHop2Cfg_eq_of_post_inv (inv : Hop2State Pt ℓ → Prop) (b₀ : Bool)
    (hbad : ∀ st, inv st → st.2.bad = b₀)
    (htr : ∀ y st r, inv st → r ∈ support ((SM.transmitR (sessionSchemeU P ℓ) 3 qep
        (CfgR ℓ decT encT) y).run st.1) → inv (r.2, st.2))
    (hch : ∀ y st r, inv st → r ∈ support ((SM.challR (sessionSchemeU P ℓ) 3 qep
        (CfgR ℓ decT encT) y).run st.1) → inv (r.2, st.2))
    (hpost : ∀ Q c st tbl post, IsHop2Post P s Q c (st.1.st Q) post → inv st →
      ∀ z ∈ support ((simulateQ (lazyImpl (Pt := Pt)) (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT h (st.1.st Q) c rc).run st
        return post res.1 res.2)).run tbl), inv z.1.2)
    (hcorr : ∀ Q st r, inv st → r ∈ support ((SM.corrR (CfgR ℓ decT encT) Q).run st.1) →
        inv (r.2, st.2))
    (oa : OracleComp (AdSpec ℓ) Bool) (st : Hop2State Pt ℓ) (tr : Tr)
    (tbl : List (Pt × BitVec 256)) (hinv : inv st) :
    𝒟[runHop2Cfg cfg Dh s h oa st tr tbl] {true} = 𝒟[(pure b₀ : ProbComp Bool)] {true} :=
  evalDist_runHop2Cfg_eq_of_inv cfg Dh s h inv b₀ hbad htr hch
    (fun Q c st' tbl' z hi hz => by
      by_cases hw : st'.1.win = true
      · unfold hop2Deliver at hz
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hw, ↓reduceIte,
          StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hi
      · have hwF := Bool.eq_false_iff.mpr hw
        cases hin : st'.1.inTransit Q.other c with
        | none =>
          unfold hop2Deliver at hz
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hwF, Bool.false_eq_true,
            ↓reduceIte, hin, StateT.run_pure, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hz
          subst hz; exact hi
        | some r =>
          rw [hop2Deliver_run_eq_post P Dh encT decT s h Q c st' r hwF hin] at hz
          exact hpost Q c st' tbl' _ (hop2DeliverPost_isHop2Post P s Q c (st'.1.st Q) r) hi z hz)
    (fun Q c st' tbl' z hi hz => by
      by_cases hg : (st'.1.win || (st'.1.inTransit Q.other c).isSome || !(st'.1.safeInj 3) ||
          !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
      · unfold hop2Inject at hz
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hg, ↓reduceIte,
          StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hi
      · rw [hop2Inject_run_eq_post P Dh encT decT qep s h Q c st' (Bool.eq_false_iff.mpr hg)] at hz
        exact hpost Q c st' tbl' _ (hop2InjectPost_isHop2Post P qep s Q c (st'.1.st Q)) hi z hz)
    hcorr oa st tr tbl hinv

omit [SampleableType Pt] in
theorem evalDist_runHop2Cfg_eq_zero_of_done (oa : OracleComp (AdSpec ℓ) Bool)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256))
    (hdone : Hop2LastDone P s st) :
    𝒟[runHop2Cfg cfg Dh s h oa st tr tbl] {true} = 0 := by
  rw [evalDist_runHop2Cfg_eq_of_post_inv cfg Dh s h (Hop2LastDone P s) false (fun _ hd => hd.bad_false)
    (fun y _ r hd hr => hd.of_stSendStep (transmitR_support_stSendStep P decT encT qep y _ r hr))
    (fun y _ r hd hr => hd.of_stSendStep (challR_support_stSendStep P decT encT qep y _ r hr))
    (fun Q c st' tbl' post hp hd z hz => hop2RecvWithPost_support_done P Dh encT decT s h Q c st' tbl' post hp hd z hz)
    (fun Q _ r hd hr => hd.of_stSendStep (corrR_support_stSendStep P decT encT Q _ r hr))
    oa st tr tbl hdone]; simp

omit [SampleableType Pt] in
theorem evalDist_runHop2Cfg_eq_one_of_bad_true (oa : OracleComp (AdSpec ℓ) Bool)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) (hbad : st.2.bad = true) :
    𝒟[runHop2Cfg cfg Dh s h oa st tr tbl] {true} = 1 := by
  rw [evalDist_runHop2Cfg_eq_of_post_inv cfg Dh s h (fun s' => s'.2.bad = true) true (fun _ hb => hb)
    (fun _ _ _ hb _ => hb) (fun _ _ _ hb _ => hb)
    (fun Q c st' tbl' post hp hb z hz => hop2RecvWithPost_support_bad_true P Dh encT decT s h Q c st' tbl' post hp hb z hz)
    (fun _ _ _ hb _ => hb) oa st tr tbl hbad]; simp

omit [SampleableType Pt] in
theorem evalDist_runHop2Cfg_eq_of_win_true (oa : OracleComp (AdSpec ℓ) Bool)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) (hwin : st.1.win = true) :
    𝒟[runHop2Cfg cfg Dh s h oa st tr tbl] {true} = 𝒟[(pure st.2.bad : ProbComp Bool)] {true} :=
  evalDist_runHop2Cfg_eq_of_inv cfg Dh s h (fun s' => s'.1.win = true ∧ s'.2.bad = st.2.bad)
    st.2.bad (fun _ hp => hp.2)
    (fun y _ r hp hr => ⟨transmitR_support_win_true P decT encT qep y _ hp.1 r hr, hp.2⟩)
    (fun y _ r hp hr => ⟨challR_support_win_true P decT encT qep y _ hp.1 r hr, hp.2⟩)
    (fun Q c st' tbl' z hp hz => by
      unfold hop2Deliver at hz
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hp.1, ↓reduceIte,
        StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hp)
    (fun Q c st' tbl' z hp hz => by
      unfold hop2Inject at hz
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hp.1, Bool.true_or, ↓reduceIte,
        StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hp)
    (fun Q _ r hp hr => ⟨corrR_support_win_true decT encT Q _ hp.1 r hr, hp.2⟩)
    oa st tr tbl ⟨hwin, rfl⟩

omit [SampleableType Pt] in
theorem evalDist_runHop2Cfg_of_absorbed (oa : OracleComp (AdSpec ℓ) Bool)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256))
    (habs : Hop2Absorbed st) :
    𝒟[runHop2Cfg cfg Dh s h oa st tr tbl] {true} = 𝒟[(pure st.2.bad : ProbComp Bool)] {true} := by
  rcases habs with hbad | hwin | ⟨hpA, hpB, hpos⟩
  · rw [evalDist_runHop2Cfg_eq_one_of_bad_true cfg Dh s h oa st tr tbl hbad, hbad]; simp
  · exact evalDist_runHop2Cfg_eq_of_win_true cfg Dh s h oa st tr tbl hwin
  · cases hbad : st.2.bad with
    | true => rw [evalDist_runHop2Cfg_eq_one_of_bad_true cfg Dh s h oa st tr tbl hbad]; simp
    | false =>
      rw [evalDist_runHop2Cfg_eq_zero_of_done cfg Dh s h oa st tr tbl ⟨hbad, hpA, hpB, hpos⟩]; simp

end CfgLemmas

/-! ## Generic Phase 2 Bound -/

section Phase2Cfg

variable {ℓ : ℕ} {P : Params Bytes PQC}
variable {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
variable {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

theorem evalDist_runHop2Cfg_phase2_le {Tr : Type} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hz : ∀ x, Dh.dh x 0 = 0)
    (s : BitVec 256) (k : ℕ) (rc_L : Ratchet.RootKey × BitVec 256)
    (u_chall : BitVec 256) (Q_create : Pt)
    (oa : OracleComp (AdSpec ℓ) Bool) (rem : ℕ) (hq : SM.MakesAtMostQueries oa rem)
    (st_L : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) (st_R : Hop2State Pt ℓ)
    (hrel : Hop2Phase2Rel P decT encT k u_chall Q_create st_L tbl st_R)
    (hwin_inv : Hop2WindowInv P st_R.1) :
    𝒟[runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) oa st_L tr tbl] {true} ≤
      𝒟[runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall) oa st_R tr []] {true} +
      ((5 * rem : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh := by
  induction oa using OracleComp.inductionOn generalizing rem st_L tr tbl st_R with
  | pure a => rw [runHop2Cfg_pure, runHop2Cfg_pure, hrel.bad_eq]; exact le_self_add
  | query_bind t k_oa ih =>
    by_cases habs_R : Hop2Absorbed st_R
    · have habs_L : Hop2Absorbed st_L :=
        (hop2Absorbed_of_patchGamePartyIdx _ _ st_L st_R hrel.st1_eq hrel.bad_eq).mpr habs_R
      rw [evalDist_runHop2Cfg_of_absorbed cfg Dh s _ _ st_L tr tbl habs_L,
        evalDist_runHop2Cfg_of_absorbed cfg Dh s _ _ st_R tr [] habs_R, hrel.bad_eq]
      exact le_self_add
    · have hcore := hop2WindowCore_of_not_absorbed hrel.inv_R hwin_inv habs_R
      rw [SM.MakesAtMostQueries, isQueryBoundP_query_bind_iff] at hq
      rw [runHop2Cfg_bind_query, runHop2Cfg_bind_query]
      have hle_rem : 0 < rem → ((5 * (rem - 1) : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh ≤
          ((5 * rem : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh := fun _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le
      have hSend : ∀ (step : GameSt Bytes ℓ → ProbComp ((Option Bytes × GameSt Bytes ℓ) × Tr))
          (k_step : Option Bytes → OracleComp (AdSpec ℓ) Bool),
          (∀ a, SM.MakesAtMostQueries (k_step a) (rem - 1)) → 0 < rem →
          step st_L.1 = Prod.map (Prod.map id (patchGamePartyIdx (k + 2)
              (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).1 st_R.2.idx)) id <$> step st_R.1 →
          (∀ r ∈ support (step st_R.1), r.1 = (none, st_R.1) ∨
            (Hop2GameInv P decT encT (r.1.2, st_R.2) ∧ Hop2WindowInv P r.1.2)) →
          (∀ a rem', SM.MakesAtMostQueries (k_step a) rem' →
            ∀ sL tr' tL sR, Hop2Phase2Rel P decT encT k u_chall Q_create sL tL sR →
              Hop2WindowInv P sR.1 →
              𝒟[runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) (k_step a) sL tr' tL] {true} ≤
                𝒟[runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall) (k_step a) sR tr' []]
                  {true} + ((5 * rem' : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh) →
          𝒟[step st_L.1 >>= fun r => runHop2Cfg cfg Dh s (hop2HybPrf k rc_L)
              (k_step r.1.1) (r.1.2, st_L.2) r.2 tbl] {true} ≤
            𝒟[step st_R.1 >>= fun r => runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
              (k_step r.1.1) (r.1.2, st_R.2) r.2 []] {true} +
              ((5 * rem : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh :=
        fun step k_step hqk hq0 hmap hsupp ih_s => by
          rw [hmap]
          simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind, Prod.map]
          refine (bind_evalDist_true_le_add_of_support_window _ _ _ _ fun r hr => ?_).trans
            (add_le_add le_rfl (hle_rem hq0))
          rcases hsupp r hr with hnone | ⟨hginv', hwin'⟩
          · rcases r with ⟨⟨_, _⟩, r2⟩; cases hnone
            simp only [id_eq, ← hrel.st1_eq, Prod.mk.eta]
            exact ih_s none (rem - 1) (hqk none) st_L r2 tbl st_R hrel hwin_inv
          · exact ih_s r.1.1 (rem - 1) (hqk r.1.1) _ r.2 tbl (r.1.2, st_R.2)
              (hrel.of_st1_step r.1.2 hginv') hwin'
      rcases t with u_q | ((((y_tr | y_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | y_corr)
      · rw [runHop2Cfg_unif, runHop2Cfg_unif]
        exact bind_evalDist_true_le_add_of_support_window _ _ _ _ fun a _ =>
          ih a rem (by simpa [SM.MakesAtMostQueries] using hq.2 a) st_L tr tbl st_R hrel hwin_inv
      · rw [runHop2Cfg_transmit, runHop2Cfg_transmit]
        exact hSend (fun sg => cfg.transmitStep y_tr sg tr) k_oa
          (fun a => by simpa [SM.MakesAtMostQueries] using hq.2 a) (hq.1.resolve_left (by simp))
          (by rw [hrel.st1_eq]; exact cfg.transmitStep_patchGamePartyIdx (k + 2) _ st_R.2.idx st_R.1 tr y_tr)
          (fun r hr => (cfg.transmit_support y_tr st_R.1 tr r hr).imp id fun hmem =>
            ⟨transmitR_support_hop2GameInv P hcodec hL Dh encPt decT encT hX hdec qep y_tr st_R hrel.inv_R r.1 hmem,
             transmitR_support_hop2WindowInv P hcodec hL decT encT qep y_tr st_R hrel.inv_R hwin_inv r.1 hmem⟩) ih
      · rw [runHop2Cfg_chall, runHop2Cfg_chall]
        exact hSend (fun sg => cfg.challStep y_ch sg tr) k_oa
          (fun a => by simpa [SM.MakesAtMostQueries] using hq.2 a) (hq.1.resolve_left (by simp))
          (by rw [hrel.st1_eq]; exact cfg.challStep_patchGamePartyIdx (k + 2) _ st_R.2.idx st_R.1 tr y_ch)
          (fun r hr => (cfg.chall_support y_ch st_R.1 tr r hr).imp id fun hmem =>
            ⟨challR_support_hop2GameInv P hcodec hL Dh encPt decT encT hX hdec qep y_ch st_R hrel.inv_R r.1 hmem,
             challR_support_hop2WindowInv P hcodec hL decT encT qep y_ch st_R hrel.inv_R hwin_inv r.1 hmem⟩) ih
      · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
        rw [runHop2Cfg_deliver, runHop2Cfg_deliver]
        have hadd : ((5 * (rem - 1) : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh +
            (5 : ℝ≥0∞) * hop2GuessUnit Dh = ((5 * rem : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh := by
          rw [← add_mul]; congr 1; exact_mod_cast (by omega : 5 * (rem - 1) + 5 = 5 * rem)
        refine (evalDist_runHop2_phase2_deliver_le (qep := qep) hcodec hX hdec hz rc_L hrel
          hcore Q c
          (fun r sL tL => runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) (k_oa r) sL
            (cfg.onDeliver tr (Q, c) r) tL)
          (fun r sR tR => runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall) (k_oa r) sR
            (cfg.onDeliver tr (Q, c) r) tR)
          (((5 * (rem - 1) : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh)
          (fun r sL tL sR hrel' hwin' =>
            ih r (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r) sL
              (cfg.onDeliver tr (Q, c) r) tL sR hrel' hwin')).trans ?_
        rw [add_assoc, hadd]
      · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
        rw [runHop2Cfg_inject, runHop2Cfg_inject]
        exact (evalDist_runHop2_phase2_inject_le (qep := qep) hcodec hX hz rc_L hrel
          hwin_inv Q c
          (fun r sL tL => runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) (k_oa r) sL tr tL)
          (fun r sR tR => runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall) (k_oa r) sR
            tr tR)
          (((5 * (rem - 1) : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh)
          (fun r sL tL sR hrel' hwin' =>
            ih r (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r) sL tr tL sR
              hrel' hwin')).trans (add_le_add le_rfl (hle_rem hq0))
      · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
        rw [runHop2Cfg_corr, runHop2Cfg_corr]
        have hok_R := corrOK_eq_false_of_epoch_A_lt_10 decT encT st_R.1 y_corr
          (by have := hcore.nA_le; have := hcore.epA_le; omega)
        have hok_L : (CfgR ℓ decT encT).corrOK st_L.1 y_corr = false := by rw [hrel.st1_eq]; exact hok_R
        unfold SM.corrR
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hok_L, hok_R, Bool.not_false,
          Bool.or_true, ↓reduceIte, StateT.run_pure, Prod.mk.eta]
        exact (ih none (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 none)
          st_L tr tbl st_R hrel hwin_inv).trans (add_le_add le_rfl (hle_rem hq0))

theorem evalDist_runHop2Cfg_phase2_le_createColl {Tr : Type} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hz : ∀ x, Dh.dh x 0 = 0)
    (s : BitVec 256) (k : ℕ) (rc_L : Ratchet.RootKey × BitVec 256)
    (u_chall : BitVec 256) (Q_create : Pt)
    (oa : OracleComp (AdSpec ℓ) Bool) (rem : ℕ) (hq : SM.MakesAtMostQueries oa rem)
    (st_L : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) (st_R : Hop2State Pt ℓ)
    (hrel : Hop2Phase2Rel P decT encT k u_chall Q_create st_L tbl st_R)
    (hwin_inv : Hop2WindowInv P st_R.1) :
    𝒟[runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) oa st_L tr tbl] {true} ≤
      𝒟[runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall) oa st_R tr []] {true} +
      ((5 * rem : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh :=
  (evalDist_runHop2Cfg_phase2_le cfg hcodec hL hX hdec hz s k rc_L u_chall Q_create oa rem hq
    st_L tr tbl st_R hrel hwin_inv).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hop2GuessUnit_le_hop2CreateCollUnit P Dh encPt encT hX) zero_le))

abbrev Hop2CfgPhase2Bound {Tr : Type} {qep : ℕ} (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (s : BitVec 256) (k : ℕ) (rc_L : Ratchet.RootKey × BitVec 256) : Prop :=
  ∀ (u_chall : BitVec 256) (Q_create : Pt) (oa : OracleComp (AdSpec ℓ) Bool) (rem : ℕ),
    SM.MakesAtMostQueries oa rem →
    ∀ (sL : Hop2State Pt ℓ) (tr : Tr) (tL : List (Pt × BitVec 256)) (sR : Hop2State Pt ℓ),
    Hop2Phase2Rel P decT encT k u_chall Q_create sL tL sR → Hop2WindowInv P sR.1 →
    𝒟[runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) oa sL tr tL] {true} ≤
      𝒟[runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall) oa sR tr []] {true} +
      ((5 * rem : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh

end Phase2Cfg

end RunCfg

/-! ## Distribution Utilities and `hop2Recv` Decomposition -/

section Phases01

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC]

theorem bind_evalDist_true_le_of_support {α : Type} (mx : ProbComp α)
    (f g : α → ProbComp Bool) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support mx, 𝒟[f a] {true} ≤ 𝒟[g a] {true} + ε) :
    𝒟[mx >>= f] {true} ≤ 𝒟[mx >>= g] {true} + ε := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a (by simp)
  | query_bind t k ih =>
    rw [bind_assoc, bind_assoc]
    exact bind_le_add_of_support (liftM (OracleSpec.query t)) _ _ ε fun u _ =>
      ih u fun a ha => h a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, ha⟩)

theorem bind_apply_le_add_of_evalDist_le_on_good {α : Type} (mx : ProbComp α)
    (f g : α → ProbComp Bool) (bad : α → Bool)
    (hle : ∀ c, bad c = false → 𝒟[f c] {true} ≤ 𝒟[g c] {true}) :
    𝒟[mx >>= f] {true} ≤ 𝒟[mx >>= g] {true} + 𝒟[mx >>= fun c => pure (bad c)] {true} := by
  let : MeasurableSpace α := ⊤
  have h1 : ∀ (k : α → ProbComp Bool), 𝒟[mx >>= k] {true} = ∫⁻ c, 𝒟[k c] {true} ∂𝒟[mx] := fun k => by
    rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  rw [h1 f, h1 g, h1 (fun c => pure (bad c)), ← MeasureTheory.lintegral_add_left Measurable.of_discrete]
  refine MeasureTheory.lintegral_mono fun c => ?_
  rcases hbc : bad c
  · exact (hle c hbc).trans le_self_add
  · simp only [evalDist_pure, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
    exact ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
      (evalDist_apply_univ_eq_one _)).trans le_add_self

theorem bind_or_evalDist_true_le {α : Type} (mx : ProbComp α) (b1 b2 : α → Bool) :
    𝒟[mx >>= fun a => pure (b1 a || b2 a)] {true} ≤
      𝒟[mx >>= fun a => pure (b1 a)] {true} + 𝒟[mx >>= fun a => pure (b2 a)] {true} :=
  bind_apply_le_add_of_evalDist_le_on_good mx (fun a => pure (b1 a || b2 a))
    (fun a => pure (b1 a)) b2 fun a hb2 => by rw [hb2, Bool.or_false]

theorem evalDist_bind_unif_swap {α β : Type} [SampleableType α]
    (mx : ProbComp β) (f : α → β → ProbComp Bool) :
    𝒟[($ᵗ α : ProbComp α) >>= fun a => mx >>= fun b => f a b] {true} =
      𝒟[mx >>= fun b => ($ᵗ α : ProbComp α) >>= fun a => f a b] {true} := by
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ α) mx]

theorem bind_unif_swap_evalDist_true_le {α β : Type} [SampleableType α]
    (mx : ProbComp β) (f g : α → β → ProbComp Bool) (ε : ℝ≥0∞)
    (h : ∀ y ∈ support mx,
      𝒟[($ᵗ α : ProbComp α) >>= fun x => f x y] {true} ≤
        𝒟[($ᵗ α : ProbComp α) >>= fun x => g x y] {true} + ε) :
    𝒟[($ᵗ α : ProbComp α) >>= fun x => mx >>= fun y => f x y] {true} ≤
    𝒟[($ᵗ α : ProbComp α) >>= fun x => mx >>= fun y => g x y] {true} + ε := by
  rw [evalDist_bind_unif_swap mx f, evalDist_bind_unif_swap mx g]
  exact bind_evalDist_true_le_of_support mx _ _ ε h

theorem evalDist_unif_bind_const {α : Type} [SampleableType α] (mx : ProbComp Bool) :
    𝒟[($ᵗ α : ProbComp α) >>= fun _ => mx] {true} = 𝒟[mx] {true} := by simp

omit [SampleableType Pt] in
theorem hop2Recv_run_of_le_made_none {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (h : Hop2Hyb Pt) (t : ℕ) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (st : Hop2State Pt ℓ) (msg : SignalMessage) (T : Pt) (sc : SenderChain)
    (hidx : st.2.idx g.party = some t) (htle : t ≤ h.k)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true)
    (hdec : decT msg.senderRatchetKey = some T) (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : g.session.senderChain = some sc) (hQ0 : Dh.dh (st.2.coins g.party) T ≠ 0)
    (hmade : st.2.made.lookup (t, Dh.dh (st.2.coins g.party) T) = none) :
    (hop2Recv (ℓ := ℓ) P Dh encT decT h g c rc).run st =
      (fun r => (hop2OffChainOut P ℓ g msg sc rc r.1, r.2)) <$>
        (hop2Lazy t (Dh.dh (st.2.coins g.party) T)).run st := by
  simpa only [withLazy_self] using hop2Recv_run_of_hop2LazyKey_some P Dh encT decT h g c rc
    st.2.lazy st (t, Dh.dh (st.2.coins g.party) T) msg sc
    (by unfold hop2LazyKey; simp [htry, hidx, hfind, hdec, hT, hsc, hQ0, htle, hmade])

@[expose] def hop2SteppedGhost (P : Params Bytes PQC) (g : GhostState Bytes)
    (s_base : SessionState Bytes) (rc : BitVec 256) (rk2 : Ratchet.RootKey) (ckS : BitVec 256) :
    GhostState Bytes :=
  let epochs :=
    (g.chainEpochs ++ [g.epoch + 1]).drop ((g.chainEpochs.length + 1) - s_base.receiverChains.length)
  { g with
    session := { s_base with rootKey := rk2, senderChain := some ⟨KeyPair.generate P.C rc, ⟨ckS, 0⟩⟩ }
    epoch := g.epoch + 1, chainEpochs := epochs }

@[expose] def hop2CreateOut (P : Params Bytes PQC) (ℓ : ℕ) (g : GhostState Bytes)
    (msg : SignalMessage) (sc : SenderChain) (rc ckR : BitVec 256) (rk2 : Ratchet.RootKey)
    (ckS : BitVec 256) (upd : Option (Hop2Upd Pt)) : Hop2Out Pt ℓ :=
  let prev := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1
  let sess' : SessionState Bytes :=
    { g.session with
      previousCounter := prev, rootKey := rk2
      receiverChains := RatchetState.evictReceiverChains
        (g.session.receiverChains ++ [⟨msg.senderRatchetKey, some ⟨ckR, 0⟩, []⟩])
      senderChain := some ⟨KeyPair.generate P.C rc, ⟨ckS, 0⟩⟩ }
  match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc sess' with
  | (.error _, _) => none
  | (.ok m, s_out) =>
    let epochs :=
      (g.chainEpochs ++ [g.epoch + 1]).drop ((g.chainEpochs.length + 1) - s_out.receiverChains.length)
    some (({ g with session := s_out, epoch := g.epoch + 1, chainEpochs := epochs },
      g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m), upd)

@[expose] def hop2CreateOutL (P : Params Bytes PQC) (ℓ : ℕ) (g : GhostState Bytes)
    (msg : SignalMessage) (sc : SenderChain) (rc ckR u : BitVec 256) : Hop2Out Pt ℓ :=
  let (rk2, ckS) := Ratchet.rootExpand P.C.F (keyToBytes32 u)
  hop2CreateOut P ℓ g msg sc rc ckR rk2 ckS (some ⟨none, rc, none⟩)

@[expose] def hop2CreateOutChain (P : Params Bytes PQC) (ℓ : ℕ) (j : ℕ) (Q_create : Pt)
    (g : GhostState Bytes) (msg : SignalMessage) (sc : SenderChain) (rc ckR ckS : BitVec 256) :
    Hop2Out Pt ℓ :=
  hop2CreateOut P ℓ g msg sc rc ckR 0 ckS (some ⟨some (j + 1), rc, some ((j, Q_create), ckS)⟩)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2CreateOut_eq_of_tryDecrypt {ℓ : ℕ} (P : Params Bytes PQC) (g : GhostState Bytes)
    (msg : SignalMessage) (sc : SenderChain) (rc ckR : BitVec 256) (rk2 : Ratchet.RootKey)
    (ckS : BitVec 256) (upd : Option (Hop2Upd Pt))
    (hfind : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true) :
    let prev := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1
    hop2CreateOut P ℓ g msg sc rc ckR rk2 ckS upd =
      match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg
          .whisper 0 (steppedSessBase g msg prev ckR) with
      | (.error _, _) => none
      | (.ok m, s_base) =>
        some ((hop2SteppedGhost P g s_base rc rk2 ckS,
          g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m), upd) := by
  intro prev; have hnone := Option.isNone_iff_eq_none.mp hfind
  unfold hop2CreateOut hop2SteppedGhost; dsimp only []
  have hstep := tryDecryptFromRecord_steppedSess P g msg rc prev rk2 ckR
    (some ⟨KeyPair.generate P.C rc, ⟨ckS, 0⟩⟩) hnone
  change (match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
      { steppedSessBase g msg prev ckR with rootKey := rk2, senderChain := _ } with
      | (.error _, _) => none | (.ok m, s_out) => _) = _
  dsimp only [] at hstep
  rw [hstep, tryDecryptFromRecord_steppedSessBase_rc_irrel P g msg rc prev ckR hnone]
  rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg
    .whisper 0 (steppedSessBase g msg prev ckR) with ⟨r_tr, _⟩
  cases r_tr <;> rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2CreateOutL_eq_of_tryDecrypt {ℓ : ℕ} (P : Params Bytes PQC)
    (g : GhostState Bytes) (msg : SignalMessage) (sc : SenderChain) (rc ckR u : BitVec 256)
    (hfind : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true) :
    let prev := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1
    let (rk2, ckS) := Ratchet.rootExpand P.C.F (keyToBytes32 u)
    hop2CreateOutL (Pt := Pt) P ℓ g msg sc rc ckR u =
      match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg
          .whisper 0 (steppedSessBase g msg prev ckR) with
      | (.error _, _) => none
      | (.ok m, s_base) =>
        some ((hop2SteppedGhost P g s_base rc rk2 ckS,
          g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m), some ⟨none, rc, none⟩) :=
  hop2CreateOut_eq_of_tryDecrypt P g msg sc rc ckR _ _ _ hfind

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2CreateOutChain_eq_of_tryDecrypt {ℓ : ℕ} (P : Params Bytes PQC)
    (j : ℕ) (Q_create : Pt) (g : GhostState Bytes) (msg : SignalMessage) (sc : SenderChain)
    (rc ckR ckS : BitVec 256)
    (hfind : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true) :
    let prev := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1
    hop2CreateOutChain (Pt := Pt) P ℓ j Q_create g msg sc rc ckR ckS =
      match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg
          .whisper 0 (steppedSessBase g msg prev ckR) with
      | (.error _, _) => none
      | (.ok m, s_base) =>
        some ((hop2SteppedGhost P g s_base rc 0 ckS,
          g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m),
          some ⟨some (j + 1), rc, some ((j, Q_create), ckS)⟩) :=
  hop2CreateOut_eq_of_tryDecrypt P g msg sc rc ckR 0 ckS _ hfind

theorem hop2Recv_run_at_create_prf {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (hX : X25519RealizesDh P.C Dh encPt encT)
    (k : ℕ) (rc_L : Ratchet.RootKey × BitVec 256) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (st : Hop2State Pt ℓ) (msg : SignalMessage) (T : Pt) (sc : SenderChain) (ckR : BitVec 256)
    (hidx : st.2.idx g.party = some k) (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true)
    (hdec : decT msg.senderRatchetKey = some T) (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : g.session.senderChain = some sc) (hQ0 : Dh.dh (st.2.coins g.party) T ≠ 0)
    (hmade : st.2.made.lookup (k, Dh.dh (st.2.coins g.party) T) = some ckR) :
    (hop2Recv (ℓ := ℓ) P Dh encT decT (hop2HybPrf k rc_L) g c rc).run st =
      (fun u => (hop2CreateOutL P ℓ g msg sc rc ckR u, st)) <$>
        evalQuery (Input := Pt) (Tag := BitVec 256) (Dh.dh rc T) := by
  have hrc0 : Dh.dh rc T ≠ 0 :=
    (CryptoGames.LibsignalSM.Proofs.Refinement.libX25519Rel_model hX).dh_ne_zero rc T fun h0 => hT (.inl h0)
  have hnotlt : ¬ (k + 1 < k) := by omega
  unfold hop2Recv hop2DH hop2RecvHalf hop2SendHalf hop2CreateOutL hop2CreateOut
  simp only [htry, StateT.run_bind, StateT.run_get, pure_bind, hidx, hfind, ↓reduceIte, hdec, hT,
    hsc, hQ0, hop2HybPrf_k, le_refl, hmade, StateT.run_pure, stateT_lift_run_hop2, hrc0, hnotlt,
    Nat.add_one_ne_self, hop2HybPrf_step, map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun u => ?_; dsimp only [Function.comp_apply]
  rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc _ with ⟨r_tr, _⟩
  cases r_tr <;> simp [StateT.run_pure]

theorem hop2Recv_run_of_succ_lt_made_some {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (hX : X25519RealizesDh P.C Dh encPt encT)
    (h : Hop2Hyb Pt) (t : ℕ) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (st : Hop2State Pt ℓ) (msg : SignalMessage) (T : Pt) (sc : SenderChain) (ckR : BitVec 256)
    (hidx : st.2.idx g.party = some t) (htlt : t + 1 < h.k)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true)
    (hdec : decT msg.senderRatchetKey = some T) (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : g.session.senderChain = some sc) (hQ0 : Dh.dh (st.2.coins g.party) T ≠ 0)
    (hmade : st.2.made.lookup (t, Dh.dh (st.2.coins g.party) T) = some ckR) :
    (hop2Recv (ℓ := ℓ) P Dh encT decT h g c rc).run st =
      (fun ckS => (hop2CreateOutChain P ℓ (t + 1) (Dh.dh rc T) g msg sc rc ckR ckS, st)) <$>
        hop2Unif (Pt := Pt) := by
  have hrc0 : Dh.dh rc T ≠ 0 :=
    (CryptoGames.LibsignalSM.Proofs.Refinement.libX25519Rel_model hX).dh_ne_zero rc T fun h0 => hT (.inl h0)
  have htle : t ≤ h.k := by omega
  unfold hop2Recv hop2DH hop2RecvHalf hop2SendHalf hop2CreateOutChain hop2CreateOut
  simp only [htry, StateT.run_bind, StateT.run_get, pure_bind, hidx, hfind, ↓reduceIte, hdec, hT,
    hsc, hQ0, htle, hmade, StateT.run_pure, stateT_lift_run_hop2, hrc0, htlt,
    map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun ckS => ?_; dsimp only [Function.comp_apply]
  rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc _ with ⟨r_tr, _⟩
  cases r_tr <;> simp [StateT.run_pure]

theorem hop2Recv_run_of_succ_eq_made_some {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (hX : X25519RealizesDh P.C Dh encPt encT)
    (h : Hop2Hyb Pt) (t : ℕ) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (st : Hop2State Pt ℓ) (msg : SignalMessage) (T : Pt) (sc : SenderChain) (ckR : BitVec 256)
    (hidx : st.2.idx g.party = some t) (hteq : t + 1 = h.k)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true)
    (hdec : decT msg.senderRatchetKey = some T) (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : g.session.senderChain = some sc) (hQ0 : Dh.dh (st.2.coins g.party) T ≠ 0)
    (hmade : st.2.made.lookup (t, Dh.dh (st.2.coins g.party) T) = some ckR) :
    (hop2Recv (ℓ := ℓ) P Dh encT decT h g c rc).run st =
      pure (hop2CreateOutChain P ℓ (t + 1) (Dh.dh rc T) g msg sc rc ckR h.chall.2, st) := by
  have hrc0 : Dh.dh rc T ≠ 0 :=
    (CryptoGames.LibsignalSM.Proofs.Refinement.libX25519Rel_model hX).dh_ne_zero rc T fun h0 => hT (.inl h0)
  have htle : t ≤ h.k := by omega
  unfold hop2Recv hop2DH hop2RecvHalf hop2SendHalf hop2CreateOutChain hop2CreateOut
  simp only [htry, StateT.run_bind, StateT.run_get, pure_bind, hidx, hfind, ↓reduceIte, hdec, hT,
    hsc, hQ0, htle, hmade, StateT.run_pure, stateT_lift_run_hop2, hrc0, hteq, lt_self_iff_false]
  rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc _ with ⟨r_tr, _⟩
  cases r_tr <;> rfl

end Phases01

/-! ## Generic Phase 1 Bound -/

section Phase1

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC]

local notation "AdSpec" ℓ:arg =>
  unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes

/-- Full Hop-2 game invariant: `Hop2GameInv` plus `Hop2WindowInv`. -/
structure Hop2FullInv {ℓ : ℕ} (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (st : Hop2State Pt ℓ) :
    Prop extends Hop2GameInv P decT encT st where
  winInv : Hop2WindowInv P st.1

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2FullInv_init {ℓ : ℕ} (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : Bool) (ck0 x alice pqr ck1 : BitVec 256) (I0 : Pt) :
    let spk := (KeyPair.generate P.C x).publicKey
    let sessA := ((SessionState.new currentVersion P.idA P.idB 0
      (P.spqr.init .a2b pqr)).addReceiverChain spk ⟨ck0, 0⟩).setSenderChain
      (KeyPair.generate P.C alice) ⟨ck1, 0⟩
    let stA : GhostState Bytes := ⟨.A, sessA.setUnacknowledgedPreKeyMessage, 0, [0]⟩
    let stB := P.initB ⟨0, ck0, x, alice, pqr⟩
    let initSt : GameSt Bytes ℓ := { st := fun Q => match Q with | .A => stA | .B => stB, b := b }
    let aux0 : Hop2Aux Pt :=
      { made := [((0, I0), ck1)]
        idx := fun Q => match Q with | .A => some 1 | .B => some 0
        coins := fun Q => match Q with | .A => alice | .B => x }
    Hop2FullInv P decT encT (initSt, aux0) :=
  ⟨hop2GameInv_init P decT encT b ck0 x alice pqr ck1 I0,
    hop2WindowInv_init P b 0 ck0 x alice pqr ck1⟩

theorem Hop2RunCfg.transmitStep_support_hop2FullInv {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (x : Party × CBC.Plain ℓ × Option PQC) (st : Hop2State Pt ℓ) (tr : Tr)
    (hinv : Hop2FullInv P decT encT st) :
    ∀ z ∈ support (cfg.transmitStep x st.1 tr), Hop2FullInv P decT encT (z.1.2, st.2) := by
  intro z hz
  rcases cfg.transmit_support x st.1 tr z hz with heq | hmem
  · rw [congrArg Prod.snd heq]; exact hinv
  · exact ⟨transmitR_support_hop2GameInv P hcodec hL Dh encPt decT encT hX hdec qep x st
        hinv.toHop2GameInv z.1 hmem,
      transmitR_support_hop2WindowInv P hcodec hL decT encT qep x st
        hinv.toHop2GameInv hinv.winInv z.1 hmem⟩

theorem Hop2RunCfg.challStep_support_hop2FullInv {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC) (st : Hop2State Pt ℓ) (tr : Tr)
    (hinv : Hop2FullInv P decT encT st) :
    ∀ z ∈ support (cfg.challStep x st.1 tr), Hop2FullInv P decT encT (z.1.2, st.2) := by
  intro z hz
  rcases cfg.chall_support x st.1 tr z hz with heq | hmem
  · rw [congrArg Prod.snd heq]; exact hinv
  · exact ⟨challR_support_hop2GameInv P hcodec hL Dh encPt decT encT hX hdec qep x st
        hinv.toHop2GameInv z.1 hmem,
      challR_support_hop2WindowInv P hcodec hL decT encT qep x st
        hinv.toHop2GameInv hinv.winInv z.1 hmem⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem corrR_support_hop2FullInv {ℓ : ℕ} (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (x : Party) (st : Hop2State Pt ℓ) (hinv : Hop2FullInv P decT encT st) :
    ∀ z ∈ support ((SM.corrR (configRefuseEarlyBobCorr decT encT) x).run st.1),
      Hop2FullInv P decT encT (z.2, st.2) :=
  fun z hz => ⟨corrR_support_hop2GameInv P decT encT x st hinv.toHop2GameInv z hz,
    corrR_support_hop2WindowInv P decT encT x st.1 hinv.winInv z hz⟩

@[expose] def badDeliverRc {ℓ : ℕ} (P : Params Bytes PQC) (st : Hop2State Pt ℓ)
    (Q : Party) (rc : BitVec 256) : Bool :=
  decide ((st.1.st Q.other).session.receiverChains.length ≤ 5) &&
    hasKeyInChainsBool (KeyPair.generate P.C rc).publicKey (st.1.st Q.other).session.receiverChains

theorem badDeliverRc_prob_le {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (st : Hop2State Pt ℓ) (Q : Party) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc => pure (badDeliverRc P st Q rc)] {true} ≤
      (5 : ℝ≥0∞) * hop2CreateCollUnit Dh := by
  unfold badDeliverRc
  by_cases hlen : (st.1.st Q.other).session.receiverChains.length ≤ 5
  · simp only [decide_eq_true hlen, Bool.true_and]
    exact ((hasKeyInChainsBool_prob_le_hop2GuessUnit P Dh encPt decT encT hX hdec _).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) zero_le)).trans
      (mul_le_mul_of_nonneg_left (hop2GuessUnit_le_hop2CreateCollUnit P Dh encPt encT hX) zero_le)
  · simp [decide_eq_false hlen]

theorem bind_evalDist_true_le_of_good_rc {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (st : Hop2State Pt ℓ) (Q : Party) (f g : BitVec 256 → ProbComp Bool) (d ε : ℝ≥0∞)
    (hd : d + (5 : ℝ≥0∞) * hop2CreateCollUnit Dh ≤ ε)
    (h : ∀ rc, badDeliverRc P st Q rc = false → 𝒟[f rc] {true} ≤ 𝒟[g rc] {true} + d) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= f] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= g] {true} + ε := by
  have h1 := (bind_apply_le_add_of_evalDist_le_on_good_window ($ᵗ BitVec 256) f g
    (badDeliverRc P st Q) d h).trans
    (add_le_add_right (badDeliverRc_prob_le P Dh encPt decT encT hX hdec st Q) _)
  rw [add_assoc] at h1; exact h1.trans (add_le_add le_rfl hd)

theorem bind_unif_swap_evalDist_true_le_of_good_rc {α : Type} [SampleableType α] {ℓ : ℕ}
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (st : Hop2State Pt ℓ) (Q : Party) (f g : α → BitVec 256 → ProbComp Bool) (d ε : ℝ≥0∞)
    (hd : d + (5 : ℝ≥0∞) * hop2CreateCollUnit Dh ≤ ε)
    (h : ∀ rc, badDeliverRc P st Q rc = false →
      𝒟[($ᵗ α : ProbComp α) >>= fun x => f x rc] {true} ≤
        𝒟[($ᵗ α : ProbComp α) >>= fun x => g x rc] {true} + d) :
    𝒟[($ᵗ α : ProbComp α) >>= fun x => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
        f x rc] {true} ≤
    𝒟[($ᵗ α : ProbComp α) >>= fun x => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
        g x rc] {true} + ε := by
  rw [evalDist_bind_unif_swap ($ᵗ BitVec 256) f, evalDist_bind_unif_swap ($ᵗ BitVec 256) g]
  exact bind_evalDist_true_le_of_good_rc P Dh encPt decT encT hX hdec st Q _ _ d ε hd h

@[expose] def IsDeliverInTransitOrInjectPost {ℓ : ℕ} (P : Params Bytes PQC) (qep : ℕ)
    (s : BitVec 256) (Q : Party) (c : Bytes) (st1 : GameSt Bytes ℓ)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ) :
    Prop :=
  (∃ r, st1.inTransit Q.other c = some r ∧ post = hop2DeliverPost P s Q c (st1.st Q) r) ∨
    post = hop2InjectPost P qep s Q c (st1.st Q)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem IsDeliverInTransitOrInjectPost.toIsDeliverOrInjectPost {ℓ : ℕ} {P : Params Bytes PQC}
    {qep : ℕ} {s : BitVec 256} {Q : Party} {c : Bytes} {st1 : GameSt Bytes ℓ}
    {post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ}
    (hpost : IsDeliverInTransitOrInjectPost (Pt := Pt) P qep s Q c st1 post) :
    IsDeliverOrInjectPost (Pt := Pt) P qep s Q c (st1.st Q) post := by
  rcases hpost with ⟨r, _, rfl⟩ | rfl
  · exact .inl ⟨r, rfl⟩
  · exact .inr rfl

@[expose] def IsGoodDeliverOrInjectPost {ℓ : ℕ} (P : Params Bytes PQC)
    (qep : ℕ) (s : BitVec 256) (Q : Party) (c : Bytes) (rc : BitVec 256) (st : Hop2State Pt ℓ)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ) :
    Prop :=
  badDeliverRc P st Q rc = false ∧ IsDeliverInTransitOrInjectPost (Pt := Pt) P qep s Q c st.1 post

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem IsDeliverInTransitOrInjectPost.withGoodRc {ℓ : ℕ} {P : Params Bytes PQC}
    {qep : ℕ} {s : BitVec 256} {Q : Party} {c : Bytes} {rc : BitVec 256} {st : Hop2State Pt ℓ}
    {post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ}
    (hpost : IsDeliverInTransitOrInjectPost (Pt := Pt) P qep s Q c st.1 post)
    (hgood : badDeliverRc P st Q rc = false) :
    IsGoodDeliverOrInjectPost (Pt := Pt) P qep s Q c rc st post := ⟨hgood, hpost⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem IsGoodDeliverOrInjectPost.toIsDeliverOrInjectPost {ℓ : ℕ} {P : Params Bytes PQC}
    {qep : ℕ} {s : BitVec 256} {Q : Party} {c : Bytes} {rc : BitVec 256} {st : Hop2State Pt ℓ}
    {post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ}
    (hpost : IsGoodDeliverOrInjectPost (Pt := Pt) P qep s Q c rc st post) :
    IsDeliverOrInjectPost (Pt := Pt) P qep s Q c (st.1.st Q) post := hpost.2.toIsDeliverOrInjectPost

omit [SampleableType Pt] in
theorem hop2DeliverPost_preserves_pos_chainEpochs {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (s : BitVec 256) (h : Hop2Hyb Pt) (Q : Party) (c : Bytes)
    (r_rec : SM.Record (CBC.Plain ℓ) Bytes) (rc : BitVec 256) (st : Hop2State Pt ℓ)
    (tbl : List (Pt × BitVec 256)) (hpos : ∀ e ∈ (st.1.st .A).chainEpochs, 0 < e)
    (z : (Hop2Out Pt ℓ × Hop2State Pt ℓ) × List (Pt × BitVec 256))
    (hz : z ∈ support ((simulateQ (lazyImpl (Pt := Pt))
      ((hop2Recv P Dh encT decT h (st.1.st Q) c rc).run st)).run tbl)) :
    Hop2WindowInv P (hop2DeliverPost P s Q c (st.1.st Q) r_rec z.1.1 z.1.2).2.1 := by
  have hdone := hop2Recv_support_done P Dh encT decT h (st.1.st Q) c rc st tbl z hz
  cases ho : z.1.1 with
  | none => dsimp only [hop2DeliverPost]; rw [hdone.1]; exact .inl hpos
  | some val =>
    rcases val with ⟨⟨st', t', i', m'⟩, u⟩; dsimp only [hop2DeliverPost]; rw [hdone.1]; left
    dsimp only [SM.GameState.accept, SM.GameState.delete]
    cases Q with
    | A => rw [Function.update_self]; exact (hdone.2.2 st' t' i' m' u ho).2 hpos
    | B => rw [Function.update_of_ne (by decide)]; exact hpos

omit [SampleableType Pt] in
theorem IsGoodDeliverOrInjectPost.preserves_hop2FullInv {ℓ : ℕ} {P : Params Bytes PQC}
    {Dh : DHFun (BitVec 256) Pt} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {qep : ℕ} {s : BitVec 256} {h : Hop2Hyb Pt} {Q : Party} {c : Bytes} {rc : BitVec 256}
    {st : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)}
    {post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ}
    (hpost : IsGoodDeliverOrInjectPost (Pt := Pt) P qep s Q c rc st post)
    (hinv : Hop2FullInv P decT encT st)
    (z : (Hop2Out Pt ℓ × Hop2State Pt ℓ) × List (Pt × BitVec 256))
    (hz : z ∈ support ((simulateQ (lazyImpl (Pt := Pt))
      ((hop2Recv P Dh encT decT h (st.1.st Q) c rc).run st)).run tbl)) :
    Hop2FullInv P decT encT (post z.1.1 z.1.2).2 := by
  refine ⟨hpost.toIsDeliverOrInjectPost.preserves_hop2GameInv hinv.toHop2GameInv z hz, ?_⟩
  rcases hpost.2 with ⟨r, hin, rfl⟩ | rfl
  · rcases hinv.winInv with hpos | hcore
    · exact hop2DeliverPost_preserves_pos_chainEpochs P Dh encT decT s h Q c r rc st tbl hpos z hz
    · have hlen : (st.1.st Q.other).session.receiverChains.length ≤ 5 := by
        cases Q.other with | A => exact hcore.nA_le | B => exact hcore.csB_le
      have hkey : hasKeyInChainsBool (KeyPair.generate P.C rc).publicKey
          (st.1.st Q.other).session.receiverChains = false := by
        have hg := hpost.1; unfold badDeliverRc at hg; simpa [decide_eq_true hlen] using hg
      exact hop2DeliverPost_preserves_hop2WindowInv P Dh encT decT s h Q c r rc st tbl
        (.inr hcore) hin hkey z hz
  · exact hop2InjectPost_preserves_hop2WindowInv P Dh encT decT qep s h Q c rc st tbl hinv.winInv z hz

/-- Phase 1 state relation between `hop2HybPrf k` and `hop2HybPrg (k + 1)` before table `k + 1`
is created. -/
structure Hop2Phase1Rel {ℓ : ℕ} (P : Params Bytes PQC) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (k : ℕ) (st_L : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256))
    (st_R : Hop2State Pt ℓ) : Prop where
  inv_R : Hop2FullInv P decT encT st_R
  st1_eq : st_L.1 = st_R.1
  bad_eq : st_L.2.bad = st_R.2.bad
  idx_eq : st_L.2.idx = st_R.2.idx
  coins_eq : st_L.2.coins = st_R.2.coins
  made_eq : st_L.2.made = st_R.2.made
  idx_pk_R : st_R.2.idx (partyOfParity k) = none ∨ st_R.2.idx (partyOfParity k) = some k
  idx_pk1_R : st_R.2.idx (partyOfParity (k + 1)) = none ∨
    st_R.2.idx (partyOfParity (k + 1)) = some (k + 1)
  made_k1_none : ∀ Q, st_R.2.made.lookup (k + 1, Q) = none
  lazy_le_k : ∀ t ≤ k, ∀ Q, st_L.2.lazy.lookup (t, Q) = st_R.2.lazy.lookup (t, Q)
  tbl_eq : ∀ Q, tbl.lookup Q = st_R.2.lazy.lookup (k + 1, Q)

omit [Zero Pt] [SampleableType Pt] in
theorem Hop2Phase1Rel.of_st1_step {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {k : ℕ}
    {st_L : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)} {st_R : Hop2State Pt ℓ}
    (hrel : Hop2Phase1Rel P decT encT k st_L tbl st_R) (s_R' : GameSt Bytes ℓ)
    (hinv' : Hop2FullInv P decT encT (s_R', st_R.2)) :
    Hop2Phase1Rel P decT encT k (s_R', st_L.2) tbl (s_R', st_R.2) :=
  ⟨hinv', rfl, hrel.bad_eq, hrel.idx_eq, hrel.coins_eq, hrel.made_eq, hrel.idx_pk_R,
    hrel.idx_pk1_R, hrel.made_k1_none, hrel.lazy_le_k, hrel.tbl_eq⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem withLazy_nil_eq_of_fields {ℓ : ℕ} {st_L st_R : Hop2State Pt ℓ}
    (hst1 : st_L.1 = st_R.1) (hbad : st_L.2.bad = st_R.2.bad) (hidx : st_L.2.idx = st_R.2.idx)
    (hcoins : st_L.2.coins = st_R.2.coins) (hmade : st_L.2.made = st_R.2.made) :
    withLazy [] st_L = withLazy [] st_R := by
  rcases st_L with ⟨sL, lL, mL, iL, cL, bL⟩; rcases st_R with ⟨sR, lR, mR, iR, cR, bR⟩
  dsimp only [] at hst1 hbad hidx hcoins hmade; subst hst1 hbad hidx hcoins hmade; rfl

omit [Zero Pt] [SampleableType Pt] in
theorem hop2Phase1Rel_of_post {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {qep : ℕ} {s : BitVec 256} {k : ℕ} {Q : Party}
    {st_L : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)} {st_R : Hop2State Pt ℓ}
    (hrel : Hop2Phase1Rel P decT encT k st_L tbl st_R) {c : Bytes}
    {post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ}
    (hpost : IsDeliverOrInjectPost (Pt := Pt) P qep s Q c (st_R.1.st Q) post)
    (o : Hop2Out Pt ℓ) (st2_L st2_R : Hop2State Pt ℓ) (tbl' : List (Pt × BitVec 256))
    (hinv' : Hop2FullInv P decT encT (post o st2_R).2)
    (hL : st2_L.1 = st_L.1 ∧ st2_L.2.bad = st_L.2.bad ∧ st2_L.2.idx = st_L.2.idx ∧
      st2_L.2.coins = st_L.2.coins ∧ st2_L.2.made = st_L.2.made)
    (hR : st2_R.1 = st_R.1 ∧ st2_R.2.bad = st_R.2.bad ∧ st2_R.2.idx = st_R.2.idx ∧
      st2_R.2.coins = st_R.2.coins ∧ st2_R.2.made = st_R.2.made)
    (hlazy_le_k : ∀ t ≤ k, ∀ Q', st2_L.2.lazy.lookup (t, Q') = st2_R.2.lazy.lookup (t, Q'))
    (htbl_eq : ∀ Q', tbl'.lookup Q' = st2_R.2.lazy.lookup (k + 1, Q'))
    (ho_upd : ∀ x ∈ o, x.2 = none ∨ ∃ rc', x.2 = some ⟨none, rc', none⟩) :
    (post o st2_L).1 = (post o st2_R).1 ∧
      Hop2Phase1Rel P decT encT k (post o st2_L).2 tbl' (post o st2_R).2 := by
  have hp := hpost.isHop2Post
  have hnil : withLazy [] st2_L = withLazy [] st2_R := withLazy_nil_eq_of_fields
    (hL.1.trans (hrel.st1_eq.trans hR.1.symm)) (hL.2.1.trans (hrel.bad_eq.trans hR.2.1.symm))
    (hL.2.2.1.trans (hrel.idx_eq.trans hR.2.2.1.symm))
    (hL.2.2.2.1.trans (hrel.coins_eq.trans hR.2.2.2.1.symm))
    (hL.2.2.2.2.trans (hrel.made_eq.trans hR.2.2.2.2.symm))
  have hcomm_L : post o st2_L =
      ((post o (withLazy [] st2_L)).1, withLazy st2_L.2.lazy (post o (withLazy [] st2_L)).2) := by
    simpa only [withLazy_withLazy, withLazy_self] using hp.withLazy_comm st2_L.2.lazy o (withLazy [] st2_L)
  have hcomm_R : post o st2_R =
      ((post o (withLazy [] st2_R)).1, withLazy st2_R.2.lazy (post o (withLazy [] st2_R)).2) := by
    simpa only [withLazy_withLazy, withLazy_self] using hp.withLazy_comm st2_R.2.lazy o (withLazy [] st2_R)
  have h_aux_R : ((post o st2_R).2.2.idx = st_R.2.idx ∧ (post o st2_R).2.2.made = st_R.2.made) ∨
      ((post o st2_R).2.2.idx = Function.update st_R.2.idx Q none ∧
        (post o st2_R).2.2.made = st_R.2.made) := by
    cases ho_case : o with
    | none => rw [hp.on_none st2_R]; exact .inl ⟨hR.2.2.1, hR.2.2.2.2⟩
    | some val =>
      rcases val with ⟨⟨st', t', i', m'⟩, u⟩
      rcases (hp.on_some st' t' i' m' u st2_R).2.2 with ⟨_, hidx', _, hmade'⟩ | ⟨_, hidx', _, hmade'⟩
      · exact .inl ⟨hidx'.trans hR.2.2.1, hmade'.trans hR.2.2.2.2⟩
      · rcases ho_upd ((st', t', i', m'), u) (by simp [ho_case]) with rfl | ⟨rc', rfl⟩
        · exact .inl ⟨hidx'.trans hR.2.2.1, hmade'.trans hR.2.2.2.2⟩
        · exact .inr ⟨by rw [hidx']; dsimp only [hop2Commit]; rw [hR.2.2.1],
            by rw [hmade']; exact hR.2.2.2.2⟩
  refine ⟨by rw [hcomm_L, hcomm_R, hnil], ⟨hinv', by rw [hcomm_L, hcomm_R, hnil]; rfl,
    by rw [hcomm_L, hcomm_R, hnil]; rfl, by rw [hcomm_L, hcomm_R, hnil]; rfl,
    by rw [hcomm_L, hcomm_R, hnil]; rfl, by rw [hcomm_L, hcomm_R, hnil]; rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rcases h_aux_R with ⟨hi, _⟩ | ⟨hi, _⟩
    · rw [hi]; exact hrel.idx_pk_R
    · rw [hi]; by_cases hQ : partyOfParity k = Q
      · subst hQ; simp
      · rw [Function.update_of_ne hQ]; exact hrel.idx_pk_R
  · rcases h_aux_R with ⟨hi, _⟩ | ⟨hi, _⟩
    · rw [hi]; exact hrel.idx_pk1_R
    · rw [hi]; by_cases hQ : partyOfParity (k + 1) = Q
      · subst hQ; simp
      · rw [Function.update_of_ne hQ]; exact hrel.idx_pk1_R
  · intro Q'; rcases h_aux_R with ⟨_, hm⟩ | ⟨_, hm⟩ <;> (rw [hm]; exact hrel.made_k1_none Q')
  · intro t ht Q'
    rw [show (post o st2_L).2.2.lazy = st2_L.2.lazy by rw [hcomm_L]; rfl,
      show (post o st2_R).2.2.lazy = st2_R.2.lazy by rw [hcomm_R]; rfl]
    exact hlazy_le_k t ht Q'
  · intro Q'; rw [show (post o st2_R).2.2.lazy = st2_R.2.lazy by rw [hcomm_R]; rfl]; exact htbl_eq Q'

omit [Zero Pt] [SampleableType Pt] in
theorem patchGamePartyIdx_eq_self_of_phase1 {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {k : ℕ}
    {st_L : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)} {st_R : Hop2State Pt ℓ}
    (hrel : Hop2Phase1Rel P decT encT k st_L tbl st_R) (rk : Ratchet.RootKey) :
    patchGamePartyIdx (k + 2) rk st_R.2.idx st_R.1 = st_R.1 := by
  have hne : ∀ Q : Party, st_R.2.idx Q ≠ some (k + 2) := fun Q => by
    rcases party_eq_partyOfParity_or_succ k Q with rfl | rfl
    · rcases hrel.idx_pk_R with h | h <;> simp [h]
    · rcases hrel.idx_pk1_R with h | h <;> simp [h]
  unfold patchGamePartyIdx
  rw [show (fun Q => patchPartyIdx (k + 2) rk (st_R.2.idx Q) (st_R.1.st Q)) = st_R.1.st from
    funext fun Q => patchPartyIdx_of_ne (k + 2) rk (st_R.2.idx Q) (st_R.1.st Q) (hne Q)]

omit [Zero Pt] [SampleableType Pt] in
theorem hop2Phase2Rel_of_create_commit {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {qep : ℕ} {s : BitVec 256} {k : ℕ} {u_chall : BitVec 256} {Q_create : Pt}
    {st_L : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)} {st_R : Hop2State Pt ℓ}
    (hrel : Hop2Phase1Rel P decT encT k st_L tbl st_R)
    {c : Bytes} {s_base : SessionState Bytes} {rc : BitVec 256} {m_plain : Bytes} {msg : SignalMessage}
    {post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ}
    (hpost : IsDeliverOrInjectPost (Pt := Pt) P qep s (partyOfParity k) c
      (st_R.1.st (partyOfParity k)) post)
    (hcomm : (∃ r_rec, post = hop2DeliverPost P s (partyOfParity k) c
        (st_R.1.st (partyOfParity k)) r_rec) ∨
      (post = hop2InjectPost P qep s (partyOfParity k) c (st_R.1.st (partyOfParity k)) ∧
        ¬ (qep + 1 < (st_R.1.st (partyOfParity k)).epoch + 1) ∧
        st_R.1.trivial 3
          ⟨(partyOfParity k).other, (st_R.1.st (partyOfParity k)).epoch + 1,
            msg.counter.toNat + 1⟩ = true))
    (hinv' : Hop2GameInv P decT encT
      (post (some ((hop2SteppedGhost P (st_R.1.st (partyOfParity k)) s_base rc 0
          (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2,
        (st_R.1.st (partyOfParity k)).epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m_plain),
        some ⟨some (k + 2), rc,
          some ((k + 1, Q_create), (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2)⟩)) st_R).2) :
    let g := st_R.1.st (partyOfParity k)
    let rk_chall := (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).1
    let ck_chall := (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2
    let o_L : Hop2Out Pt ℓ := some ((hop2SteppedGhost P g s_base rc rk_chall ck_chall,
      g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m_plain), some ⟨none, rc, none⟩)
    let o_R : Hop2Out Pt ℓ := some ((hop2SteppedGhost P g s_base rc 0 ck_chall,
      g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m_plain),
      some ⟨some (k + 2), rc, some ((k + 1, Q_create), ck_chall)⟩)
    (post o_L st_L).1 = (post o_R st_R).1 ∧
    Hop2Phase2Rel P decT encT k u_chall Q_create (post o_L st_L).2
      ((Q_create, u_chall) :: tbl) (post o_R st_R).2 := by
  intro g rk_chall ck_chall o_L o_R; set Q := partyOfParity k
  have hQ1_ne : partyOfParity (k + 1) ≠ Q := partyOfParity_succ_ne k
  have hstep := hpost.patchGamePartyIdx_step (k + 2) rk_chall st_L st_R
    (by rw [hrel.st1_eq, patchGamePartyIdx_eq_self_of_phase1 hrel rk_chall]) hrel.bad_eq o_L o_R
    (by dsimp only [o_L, o_R, Option.map, hop2Commit]; rw [Function.update_self, patchPartyIdx_some_self]; rfl)
    (fun x hx R hR => by simp only [o_R, Option.mem_def, Option.some.injEq] at hx; subst hx; exact Function.update_of_ne hR _ _)
  have hcommit_R : (post o_L st_L).2.2.idx = Function.update st_L.2.idx Q none ∧
      (post o_L st_L).2.2.coins = Function.update st_L.2.coins Q rc ∧
      (post o_R st_R).2.2.idx = Function.update st_R.2.idx Q (some (k + 2)) ∧
      (post o_R st_R).2.2.coins = Function.update st_R.2.coins Q rc ∧
      (post o_R st_R).2.2.made = ((k + 1, Q_create), ck_chall) :: st_R.2.made := by
    rcases hcomm with ⟨r_rec, rfl⟩ | ⟨rfl, hqep, htriv⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only [hop2InjectPost, o_L, o_R, g, Q] at hqep htriv ⊢
      rw [hrel.st1_eq]; simp only [hqep, ↓reduceIte, htriv]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hstep.1, ⟨hinv', hstep.2.1, hstep.2.2.1,
    by rw [hcommit_R.1, Function.update_self],
    by rw [hcommit_R.2.2.1, Function.update_self]; exact .inr rfl,
    by rw [hcommit_R.1, hcommit_R.2.2.1, Function.update_of_ne hQ1_ne,
        Function.update_of_ne hQ1_ne, hrel.idx_eq],
    by rw [hcommit_R.2.2.1, Function.update_of_ne hQ1_ne]; exact hrel.idx_pk1_R,
    by rw [hcommit_R.2.2.2.2]; simp [List.lookup, ck_chall],
    fun Q' hQ' => by
      rw [hcommit_R.2.2.2.2]
      simp [List.lookup, beq_eq_false_iff_ne.mpr (fun heq => hQ' (Prod.mk.inj heq).2),
        hrel.made_k1_none Q'],
    by simp [List.lookup],
    fun Q' hQ' => by
      rw [hstep.2.2.2.2.1]; simp [List.lookup, beq_eq_false_iff_ne.mpr hQ', hrel.tbl_eq Q'],
    fun _ => by
      rw [hcommit_R.2.1, hcommit_R.2.2.2.1, Function.update_of_ne hQ1_ne,
        Function.update_of_ne hQ1_ne, hrel.coins_eq]⟩⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2InjectPost_eq_of_not_commit {ℓ : ℕ} (P : Params Bytes PQC)
    (qep : ℕ) (s : BitVec 256) (Q : Party) (c : Bytes) (g₀ : GhostState Bytes)
    (st1' st2' : GhostState Bytes) (t' i' : ℕ) (m' : CBC.Plain ℓ) (u1 u2 : Option (Hop2Upd Pt))
    (st : Hop2State Pt ℓ)
    (hnc : ¬ (¬ (qep + 1 < t') ∧ st.1.trivial 3 ⟨Q.other, t', i'⟩ = true)) :
    hop2InjectPost P qep s Q c g₀ (some ((st1', t', i', m'), u1)) st =
      hop2InjectPost P qep s Q c g₀ (some ((st2', t', i', m'), u2)) st := by
  dsimp only [hop2InjectPost]
  by_cases hqep : qep + 1 < t'
  · simp [hqep]
  · have htriv : st.1.trivial 3 ⟨Q.other, t', i'⟩ = false := by
      cases h : st.1.trivial 3 ⟨Q.other, t', i'⟩ with
      | false => rfl
      | true => exact absurd ⟨hqep, h⟩ hnc
    simp [hqep, htriv]

section Phase1Steps

variable {ℓ : ℕ} {P : Params Bytes PQC}
variable {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
variable {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
variable {Tr : Type} {qep : ℕ} (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
variable {s : BitVec 256} {k : ℕ} (rc_L : Ratchet.RootKey × BitVec 256)

omit [SampleableType Pt] in
private theorem evalDist_runHop2Cfg_phase1_of_pure_recv
    {st_L : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)} {st_R : Hop2State Pt ℓ}
    (hrel : Hop2Phase1Rel P decT encT k st_L tbl st_R)
    (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr)
    (Q : Party) (c : Bytes) (rc : BitVec 256) (o : Hop2Out Pt ℓ)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsGoodDeliverOrInjectPost (Pt := Pt) P qep s Q c rc st_R post)
    (hrun_L : (hop2Recv (ℓ := ℓ) P Dh encT decT (hop2HybPrf k rc_L)
      (st_R.1.st Q) c rc).run st_L = pure (o, st_L))
    (hrun_R : ∀ u_chall, (hop2Recv (ℓ := ℓ) P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall)
      (st_R.1.st Q) c rc).run st_R = pure (o, st_R))
    (ho_upd : ∀ x ∈ o, x.2 = none ∨ ∃ rc', x.2 = some ⟨none, rc', none⟩)
    (k_oa : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) Bool) (ε : ℝ≥0∞)
    (ih' : ∀ r sL tL sR, Hop2Phase1Rel P decT encT k sL tL sR → tL.length ≤ tbl.length + 1 →
      𝒟[runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) (k_oa r) sL (tr_next r) tL] {true} ≤
        𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
            (k_oa r) sR (tr_next r) []] {true} + ε) :
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrf k rc_L) (st_R.1.st Q) c rc).run st_L)).run tbl
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} ≤
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall)
          (st_R.1.st Q) c rc).run st_R)).run []
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
        (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} + ε := by
  rw [hrun_L]; simp only [hrun_R, simulateQ_pure, StateT.run_pure, pure_bind]
  have hinv' := hpost.preserves_hop2FullInv (tbl := []) hrel.inv_R ((o, st_R), [])
    (by rw [hrun_R 0]; simp [simulateQ_pure, StateT.run_pure])
  have hpost_rel := hop2Phase1Rel_of_post hrel hpost.toIsDeliverOrInjectPost o st_L st_R tbl hinv'
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ hrel.lazy_le_k hrel.tbl_eq ho_upd
  rw [hpost_rel.1]; exact ih' _ _ _ _ hpost_rel.2 (Nat.le_succ _)

omit [SampleableType Pt] in
private theorem evalDist_runHop2Cfg_phase1_of_lazy_step
    {st_L : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)} {st_R : Hop2State Pt ℓ}
    (hrel : Hop2Phase1Rel P decT encT k st_L tbl st_R)
    (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr)
    (Q : Party) (c : Bytes) (rc : BitVec 256) (msg : SignalMessage) (sc : SenderChain)
    (t : ℕ) (Q_in : Pt) (opt : Option (BitVec 256))
    (st2_L : BitVec 256 → Hop2State Pt ℓ) (tbl2 : BitVec 256 → List (Pt × BitVec 256))
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsGoodDeliverOrInjectPost (Pt := Pt) P qep s Q c rc st_R post)
    (k_oa : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) Bool) (ε : ℝ≥0∞)
    (hrun_L : (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrf k rc_L) (st_R.1.st Q) c rc).run st_L)).run tbl =
      opt.elim
        ((fun u => ((hop2OffChainOut P ℓ (st_R.1.st Q) msg sc rc u, st2_L u), tbl2 u)) <$>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)))
        (fun u0 => pure ((hop2OffChainOut P ℓ (st_R.1.st Q) msg sc rc u0, st_L), tbl)))
    (hrun_R : ∀ u_chall, (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) (st_R.1.st Q) c rc).run st_R)).run [] =
      opt.elim
        ((fun u => ((hop2OffChainOut P ℓ (st_R.1.st Q) msg sc rc u,
          (st_R.1, { st_R.2 with lazy := ((t, Q_in), u) :: st_R.2.lazy })), [])) <$>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)))
        (fun u0 => pure ((hop2OffChainOut P ℓ (st_R.1.st Q) msg sc rc u0, st_R), [])))
    (hL_fields : ∀ u, (st2_L u).1 = st_L.1 ∧ (st2_L u).2.bad = st_L.2.bad ∧
      (st2_L u).2.idx = st_L.2.idx ∧ (st2_L u).2.coins = st_L.2.coins ∧ (st2_L u).2.made = st_L.2.made)
    (hlazy_le : ∀ u, ∀ t' ≤ k, ∀ Q', (st2_L u).2.lazy.lookup (t', Q') =
      (((t, Q_in), u) :: st_R.2.lazy).lookup (t', Q'))
    (htbl_eq : ∀ u Q', (tbl2 u).lookup Q' = (((t, Q_in), u) :: st_R.2.lazy).lookup (k + 1, Q'))
    (hlen2 : ∀ u, (tbl2 u).length ≤ tbl.length + 1)
    (ih' : ∀ r sL tL sR, Hop2Phase1Rel P decT encT k sL tL sR → tL.length ≤ tbl.length + 1 →
      𝒟[runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) (k_oa r) sL (tr_next r) tL] {true} ≤
        𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
            (k_oa r) sR (tr_next r) []] {true} + ε) :
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrf k rc_L) (st_R.1.st Q) c rc).run st_L)).run tbl
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} ≤
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall)
          (st_R.1.st Q) c rc).run st_R)).run []
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
        (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} + ε := by
  have h_upd : ∀ u : BitVec 256, ∀ x ∈ hop2OffChainOut (Pt := Pt) P ℓ (st_R.1.st Q) msg sc rc u,
      x.2 = none ∨ ∃ rc', x.2 = some ⟨none, rc', none⟩ := fun u ⟨⟨st', t', i', m'⟩, upd⟩ hx =>
    .inr ⟨rc, (hop2OffChainOut_some_props P (st_R.1.st Q) msg sc rc u (hrel.inv_R.sender_inv Q)
      st' t' i' m' upd hx).1⟩
  rw [hrun_L]; simp only [hrun_R]
  cases opt with
  | some u0 =>
    simp only [Option.elim, pure_bind]; set o := hop2OffChainOut (Pt := Pt) P ℓ (st_R.1.st Q) msg sc rc u0
    have hinv' := hpost.preserves_hop2FullInv (tbl := []) hrel.inv_R ((o, st_R), [])
      (by rw [hrun_R 0]; simp [o])
    have hpost_rel := hop2Phase1Rel_of_post hrel hpost.toIsDeliverOrInjectPost o st_L st_R tbl hinv'
      ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ hrel.lazy_le_k hrel.tbl_eq (h_upd u0)
    rw [hpost_rel.1]; exact ih' _ _ _ _ hpost_rel.2 (Nat.le_succ _)
  | none =>
    simp only [Option.elim, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
    rw [evalDist_bind_unif_swap ($ᵗ BitVec 256)]
    refine bind_evalDist_true_le_of_support ($ᵗ BitVec 256) _ _ ε fun u _ => ?_
    set o := hop2OffChainOut (Pt := Pt) P ℓ (st_R.1.st Q) msg sc rc u
    set st2_R : Hop2State Pt ℓ := (st_R.1, { st_R.2 with lazy := ((t, Q_in), u) :: st_R.2.lazy })
    have hinv' := hpost.preserves_hop2FullInv (tbl := []) hrel.inv_R ((o, st2_R), [])
      (by rw [hrun_R 0]
          simp only [Option.elim, map_eq_bind_pure_comp, Function.comp_apply,
            MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
          exact ⟨u, by simp, rfl⟩)
    have hpost_rel := hop2Phase1Rel_of_post hrel hpost.toIsDeliverOrInjectPost o (st2_L u) st2_R
      (tbl2 u) hinv' (hL_fields u) ⟨rfl, rfl, rfl, rfl, rfl⟩ (hlazy_le u) (htbl_eq u) (h_upd u)
    rw [hpost_rel.1]; exact ih' _ _ _ _ hpost_rel.2 (hlen2 u)

private theorem evalDist_runHop2Cfg_phase1_of_create_pk
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hph2 : Hop2CfgPhase2Bound cfg Dh encPt s k rc_L)
    {st_L : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)} {st_R : Hop2State Pt ℓ}
    (hrel : Hop2Phase1Rel P decT encT k st_L tbl st_R)
    (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr)
    (c : Bytes) (msg : SignalMessage) (T : Pt) (sc : SenderChain) (ckR : BitVec 256)
    (hidx_R : st_R.2.idx (st_R.1.st (partyOfParity k)).party = some k)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : ((st_R.1.st (partyOfParity k)).session.receiverChains.findIdx?
      (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true)
    (hdec_T : decT msg.senderRatchetKey = some T) (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : (st_R.1.st (partyOfParity k)).session.senderChain = some sc)
    (hQ0_R : Dh.dh (st_R.2.coins (st_R.1.st (partyOfParity k)).party) T ≠ 0)
    (hmade_R : st_R.2.made.lookup (k, Dh.dh (st_R.2.coins (st_R.1.st (partyOfParity k)).party) T) = some ckR)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsDeliverInTransitOrInjectPost (Pt := Pt) P qep s (partyOfParity k) c st_R.1 post)
    (k_oa : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) Bool)
    (rem_next : ℕ) (hq_k : ∀ r, SM.MakesAtMostQueries (k_oa r) rem_next) (d_ih ε : ℝ≥0∞)
    (hd_ih : d_ih + (5 : ℝ≥0∞) * hop2CreateCollUnit Dh ≤ ε)
    (hd_ph2 : ((5 * rem_next : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh +
      ((5 : ℝ≥0∞) * hop2CreateCollUnit Dh + (tbl.length : ℝ≥0∞) * hop2CreateCollUnit Dh) ≤ ε)
    (ih' : ∀ r sL tL sR, Hop2Phase1Rel P decT encT k sL tL sR → tL.length ≤ tbl.length + 1 →
      𝒟[runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) (k_oa r) sL (tr_next r) tL] {true} ≤
        𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
            (k_oa r) sR (tr_next r) []] {true} + d_ih) :
    let g := st_R.1.st (partyOfParity k)
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrf k rc_L) g c rc).run st_L)).run tbl
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} ≤
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) g c rc).run st_R)).run []
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
        (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} + ε := by
  intro g; set Q := partyOfParity k
  have hrun_L : ∀ rc,
      (hop2Recv (ℓ := ℓ) P Dh encT decT (hop2HybPrf k rc_L) g c rc).run st_L =
      (fun u => (hop2CreateOutL P ℓ g msg sc rc ckR u, st_L)) <$>
        evalQuery (Input := Pt) (Tag := BitVec 256) (Dh.dh rc T) := fun rc =>
    hop2Recv_run_at_create_prf P Dh encPt encT decT hX k rc_L g c rc st_L msg T sc ckR
      (by rw [hrel.idx_eq]; exact hidx_R) htry hfind hdec_T hT hsc
      (by rw [hrel.coins_eq]; exact hQ0_R) (by rw [hrel.made_eq, hrel.coins_eq]; exact hmade_R)
  have hrun_R : ∀ rc u_chall,
      (hop2Recv (ℓ := ℓ) P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) g c rc).run st_R =
      pure (hop2CreateOutChain P ℓ (k + 1) (Dh.dh rc T) g msg sc rc ckR
        (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2, st_R) := fun rc u_chall =>
    hop2Recv_run_of_succ_eq_made_some P Dh encPt encT decT hX
      (hop2HybPrg P encPt (k + 1) u_chall) k g c rc st_R msg T sc ckR hidx_R rfl htry hfind
      hdec_T hT hsc hQ0_R hmade_R
  have hinv_step : ∀ rc u_chall, badDeliverRc P st_R Q rc = false →
      Hop2FullInv P decT encT (post (hop2CreateOutChain P ℓ (k + 1) (Dh.dh rc T) g msg sc rc ckR
        (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2) st_R).2 :=
    fun rc u_chall hgood_rc => (hpost.withGoodRc hgood_rc).preserves_hop2FullInv (tbl := [])
      hrel.inv_R
      ((hop2CreateOutChain P ℓ (k + 1) (Dh.dh rc T) g msg sc rc ckR
        (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2, st_R), [])
      (by rw [hrun_R rc u_chall]; simp [simulateQ_pure, StateT.run_pure])
  have hout_L := fun rc u => hop2CreateOutL_eq_of_tryDecrypt (Pt := Pt) (ℓ := ℓ) P g msg sc rc ckR u hfind
  have hout_R := fun rc ckS =>
    hop2CreateOutChain_eq_of_tryDecrypt (Pt := Pt) (ℓ := ℓ) P (k + 1) (Dh.dh rc T) g msg sc rc ckR ckS hfind
  have hDiscard : ∀ (o0 : Hop2Out Pt ℓ),
      (∀ rc u, post (hop2CreateOutL P ℓ g msg sc rc ckR u) st_L = post o0 st_L) →
      (∀ rc u_chall, post (hop2CreateOutChain P ℓ (k + 1) (Dh.dh rc T) g msg sc rc ckR
        (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2) st_R = post o0 st_R) →
      (∀ x ∈ o0, x.2 = none ∨ ∃ rc', x.2 = some ⟨none, rc', none⟩) →
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc => (do
        let z ← (simulateQ (lazyImpl (Pt := Pt))
          ((hop2Recv P Dh encT decT (hop2HybPrf k rc_L) g c rc).run st_L)).run tbl
        let p := post z.1.1 z.1.2
        runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall => (do
        let z ← (simulateQ (lazyImpl (Pt := Pt))
          ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) g c rc).run st_R)).run []
        let p := post z.1.1 z.1.2
        runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
          (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} + ε := fun o0 hL_c hR_c hupd0 => by
    refine bind_evalDist_true_le_of_good_rc P Dh encPt decT encT hX hdec st_R Q _ _ d_ih ε hd_ih
      fun rc hgood_rc => ?_
    rw [hrun_L rc]
    simp only [map_eq_bind_pure_comp, Function.comp_apply, simulateQ_bind,
      simulateQ_lazyImpl_evalQuery, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
      pure_bind, hrun_R rc, hL_c rc, hR_c rc]
    have hdisc := congrArg (fun d => d {true}) (evalDist_runHop2Cfg_tbl_discard cfg Dh s
      (hop2HybPrf k rc_L) (k_oa (post o0 st_L).1) (post o0 st_L).2
      (tr_next (post o0 st_L).1) tbl (Dh.dh rc T))
    dsimp only [] at hdisc; rw [hdisc]
    have hinv0 : Hop2FullInv P decT encT (post o0 st_R).2 := by
      have h0 := hinv_step rc 0 hgood_rc; rw [hR_c rc 0] at h0; exact h0
    have hpost_rel := hop2Phase1Rel_of_post hrel hpost.toIsDeliverOrInjectPost o0 st_L st_R tbl
      hinv0 ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ hrel.lazy_le_k hrel.tbl_eq hupd0
    rw [hpost_rel.1]; exact ih' _ _ _ _ hpost_rel.2 (Nat.le_succ _)
  rcases htr0 : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper 0
    (steppedSessBase g msg (if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1) ckR) with ⟨r_tr, s_base⟩
  cases r_tr with
  | error e =>
    exact hDiscard none (fun rc u => by simp only [hout_L rc u, htr0])
      (fun rc u_chall => by simp only [hout_R rc, htr0]) (fun _ hx => by cases hx)
  | ok m_plain =>
    by_cases hcomm : (∃ r_rec, post = hop2DeliverPost P s Q c g r_rec) ∨
        (post = hop2InjectPost P qep s Q c g ∧ ¬ (qep + 1 < g.epoch + 1) ∧
          st_R.1.trivial 3 ⟨Q.other, g.epoch + 1, msg.counter.toNat + 1⟩ = true)
    · have hM := CryptoGames.LibsignalSM.Proofs.Refinement.libX25519Rel_model hX
      have hbad_le : 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
          pure (badDeliverRc P st_R Q rc || (tbl.lookup (Dh.dh rc T)).isSome)] {true} ≤
          (5 : ℝ≥0∞) * hop2CreateCollUnit Dh + (tbl.length : ℝ≥0∞) * hop2CreateCollUnit Dh :=
        (bind_or_evalDist_true_le ($ᵗ BitVec 256) _ _).trans
          (add_le_add (badDeliverRc_prob_le P Dh encPt decT encT hX hdec st_R Q)
            (dh_lookup_isSome_prob_le_hop2CreateCollUnit Dh hM.dh_ne_zero T (fun h0 => hT (.inl h0)) tbl))
      refine (bind_apply_le_add_of_evalDist_le_on_good_window ($ᵗ BitVec 256) _ _
        (fun rc => badDeliverRc P st_R Q rc || (tbl.lookup (Dh.dh rc T)).isSome)
        (((5 * rem_next : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh) ?_).trans
        (by rw [add_assoc]; exact add_le_add le_rfl ((add_le_add le_rfl hbad_le).trans hd_ph2))
      intro rc hgood; obtain ⟨hgood_rc, hgood_tbl⟩ := Bool.or_eq_false_iff.mp hgood
      rw [hrun_L rc, simulateQ_lazyImpl_map_evalQuery]
      have hlook : tbl.lookup (Dh.dh rc T) = none := by
        cases h : tbl.lookup (Dh.dh rc T) with
        | none => rfl | some _ => rw [h] at hgood_tbl; cases hgood_tbl
      simp only [pure_bind, hlook, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_apply,
        bind_assoc, hrun_R rc, simulateQ_pure]
      refine bind_evalDist_true_le_of_support ($ᵗ BitVec 256) _ _ _ fun u_chall _ => ?_
      have hL_eq : hop2CreateOutL (Pt := Pt) P ℓ g msg sc rc ckR u_chall =
          some ((hop2SteppedGhost P g s_base rc
            (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).1
            (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2,
            g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m_plain),
            some ⟨none, rc, none⟩) := by
        have h := hout_L rc u_chall
        rcases hre : Ratchet.rootExpand P.C.F (keyToBytes32 u_chall) with ⟨rk_c, ck_c⟩
        dsimp only at h; rw [htr0] at h; simpa only [hre] using h
      have hR_eq : hop2CreateOutChain (Pt := Pt) P ℓ (k + 1) (Dh.dh rc T) g msg sc rc ckR
          (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2 =
          some ((hop2SteppedGhost P g s_base rc 0 (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2,
            g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m_plain),
            some ⟨some (k + 2), rc,
              some ((k + 1, Dh.dh rc T), (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2)⟩) := by
        have h := hout_R rc (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2
        dsimp only at h; rw [htr0] at h; exact h
      rw [hL_eq, hR_eq]
      have hinv_u : Hop2FullInv P decT encT (post (some ((hop2SteppedGhost P g s_base rc 0
          (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2,
          g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m_plain),
          some ⟨some (k + 2), rc,
            some ((k + 1, Dh.dh rc T), (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2)⟩)) st_R).2 := by
        have h0 := hinv_step rc u_chall hgood_rc; rw [hR_eq] at h0; exact h0
      have hph2_rel := hop2Phase2Rel_of_create_commit (s_base := s_base) (rc := rc)
        (u_chall := u_chall) (Q_create := Dh.dh rc T) (m_plain := m_plain) (msg := msg)
        hrel hpost.toIsDeliverOrInjectPost hcomm hinv_u.toHop2GameInv
      rw [hph2_rel.1]
      exact hph2 u_chall (Dh.dh rc T) _ rem_next (hq_k _) _ _ _ _ hph2_rel.2 hinv_u.winInv
    · rcases hpost.toIsDeliverOrInjectPost with ⟨r_rec, hdel⟩ | hinj
      · exact absurd (.inl ⟨r_rec, hdel⟩) hcomm
      · have hnc_R : ¬ (¬ (qep + 1 < g.epoch + 1) ∧
            st_R.1.trivial 3 ⟨Q.other, g.epoch + 1, msg.counter.toNat + 1⟩ = true) :=
          fun h => hcomm (.inr ⟨hinj, h.1, h.2⟩)
        have hnc_L : ¬ (¬ (qep + 1 < g.epoch + 1) ∧
            st_L.1.trivial 3 ⟨Q.other, g.epoch + 1, msg.counter.toNat + 1⟩ = true) := by
          rw [hrel.st1_eq]; exact hnc_R
        set o_dummy : Hop2Out Pt ℓ :=
          some ((g, g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m_plain), none)
        exact hDiscard o_dummy
          (fun rc u => by
            simp only [hout_L rc u, htr0, hinj]
            exact hop2InjectPost_eq_of_not_commit P qep s Q c g _ _ _ _ _ _ _ st_L hnc_L)
          (fun rc u_chall => by
            simp only [hout_R rc, htr0, hinj]
            exact hop2InjectPost_eq_of_not_commit P qep s Q c g _ _ _ _ _ _ _ st_R hnc_R)
          (fun x hx => by simp only [o_dummy, Option.mem_def, Option.some.injEq] at hx; subst hx; exact .inl rfl)

private theorem evalDist_runHop2Cfg_phase1_recvWithPost_le
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hph2 : Hop2CfgPhase2Bound cfg Dh encPt s k rc_L)
    {st_L : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)} {st_R : Hop2State Pt ℓ}
    (hrel : Hop2Phase1Rel P decT encT k st_L tbl st_R)
    (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr) (Q : Party) (c : Bytes)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsDeliverInTransitOrInjectPost (Pt := Pt) P qep s Q c st_R.1 post)
    (k_oa : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) Bool)
    (rem_next : ℕ) (hq_k : ∀ r, SM.MakesAtMostQueries (k_oa r) rem_next) (d_ih ε : ℝ≥0∞)
    (hd_ih : d_ih + (5 : ℝ≥0∞) * hop2CreateCollUnit Dh ≤ ε)
    (hd_ph2 : ((5 * rem_next : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh +
      ((5 : ℝ≥0∞) * hop2CreateCollUnit Dh + (tbl.length : ℝ≥0∞) * hop2CreateCollUnit Dh) ≤ ε)
    (ih' : ∀ r sL tL sR, Hop2Phase1Rel P decT encT k sL tL sR → tL.length ≤ tbl.length + 1 →
      𝒟[runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) (k_oa r) sL (tr_next r) tL] {true} ≤
        𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
            (k_oa r) sR (tr_next r) []] {true} + d_ih) :
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt)) (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT (hop2HybPrf k rc_L) (st_L.1.st Q) c rc).run st_L
        return post res.1 res.2)).run tbl
      runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) (k_oa z.1.1) z.1.2 (tr_next z.1.1) z.2)] {true} ≤
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt)) (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall)
          (st_R.1.st Q) c rc).run st_R
        return post res.1 res.2)).run []
      runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
        (k_oa z.1.1) z.1.2 (tr_next z.1.1) z.2)] {true} + ε := by
  rw [show st_L.1.st Q = st_R.1.st Q by rw [hrel.st1_eq]]
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_lazyImpl_hop2Unif,
    stateT_lift_probComp_run, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
  rw [evalDist_bind_unif_swap ($ᵗ BitVec 256)]
  have hNone := fun (Q' : Party) (hpost' : IsDeliverInTransitOrInjectPost (Pt := Pt) P qep s Q' c st_R.1 post)
      (hidx_R : st_R.2.idx (st_R.1.st Q').party = none) (rc : BitVec 256) (hgood : badDeliverRc P st_R Q' rc = false) =>
    evalDist_runHop2Cfg_phase1_of_pure_recv cfg rc_L hrel tr_next Q' c rc _ post (hpost'.withGoodRc hgood)
      (hop2Recv_run_of_idx_none P Dh encT decT (hop2HybPrf k rc_L) _ c rc st_L
        (by rw [hrel.idx_eq]; exact hidx_R))
      (fun u_chall => hop2Recv_run_of_idx_none P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) _ c rc st_R hidx_R)
      (fun x hx => by simp only [Option.mem_def, Option.map_eq_some_iff] at hx; rcases hx with ⟨_, _, rfl⟩; exact .inl rfl)
      k_oa d_ih ih'
  have hNonDh := fun (Q' : Party) (j : ℕ) (hpost' : IsDeliverInTransitOrInjectPost (Pt := Pt) P qep s Q' c st_R.1 post)
      (hidx_R : st_R.2.idx (st_R.1.st Q').party = some j)
      (hdh : ¬ ∃ msg T sc, SignalMessage.tryFrom P.codec c = .ok msg ∧
        ((st_R.1.st Q').session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true ∧
        decT msg.senderRatchetKey = some T ∧ ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey) ∧
        (st_R.1.st Q').session.senderChain = some sc ∧ Dh.dh (st_R.2.coins (st_R.1.st Q').party) T ≠ 0)
      (rc : BitVec 256) (hgood : badDeliverRc P st_R Q' rc = false) =>
    evalDist_runHop2Cfg_phase1_of_pure_recv cfg rc_L hrel tr_next Q' c rc _ post (hpost'.withGoodRc hgood)
      (hop2Recv_run_of_idx_some_non_dh P Dh encT decT (hop2HybPrf k rc_L) j _ c rc st_L
        (by rw [hrel.idx_eq]; exact hidx_R) (by rw [hrel.coins_eq]; exact hdh))
      (fun u_chall => hop2Recv_run_of_idx_some_non_dh P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) j _ c rc st_R hidx_R hdh)
      (fun x hx => .inl (hop2NonDhOut_snd_none P _ c rc x hx)) k_oa d_ih ih'
  rcases party_eq_partyOfParity_or_succ k Q with rfl | rfl
  · set Q0 := partyOfParity k; set g := st_R.1.st Q0; have hp_R : g.party = Q0 := hrel.inv_R.party_eq Q0
    rcases hrel.idx_pk_R with hnone_R | hsome_R
    · exact bind_evalDist_true_le_of_good_rc P Dh encPt decT encT hX hdec st_R Q0 _ _ d_ih ε hd_ih
        fun rc hgood => hNone Q0 hpost (by rw [hp_R]; exact hnone_R) rc hgood
    · have hidx_R : st_R.2.idx g.party = some k := by rw [hp_R]; exact hsome_R
      by_cases hdh : ∃ msg T sc, SignalMessage.tryFrom P.codec c = .ok msg ∧
          (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true ∧
          decT msg.senderRatchetKey = some T ∧ ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey) ∧
          g.session.senderChain = some sc ∧ Dh.dh (st_R.2.coins g.party) T ≠ 0
      · rcases hdh with ⟨msg, T, sc, htry, hfind, hdec_T, hT, hsc, hQ0_R⟩
        cases hmade_R : st_R.2.made.lookup (k, Dh.dh (st_R.2.coins g.party) T) with
        | none =>
          exact bind_evalDist_true_le_of_good_rc P Dh encPt decT encT hX hdec st_R Q0 _ _ d_ih ε hd_ih
            fun rc hgood =>
              let Q_in := Dh.dh (st_R.2.coins g.party) T
              evalDist_runHop2Cfg_phase1_of_lazy_step cfg rc_L hrel tr_next Q0 c rc msg sc k Q_in
                (st_R.2.lazy.lookup (k, Q_in))
                (fun u => (st_L.1, { st_L.2 with lazy := ((k, Q_in), u) :: st_L.2.lazy }))
                (fun _ => tbl) post (hpost.withGoodRc hgood) k_oa d_ih
                (by
                  have hL := hop2Recv_run_of_le_made_none P Dh encT decT (hop2HybPrf k rc_L) k g c rc st_L
                    msg T sc (by rw [hrel.idx_eq]; exact hidx_R) (by simp) htry hfind hdec_T hT hsc
                    (by rw [hrel.coins_eq]; exact hQ0_R) (by rw [hrel.made_eq, hrel.coins_eq]; exact hmade_R)
                  rw [hrel.coins_eq] at hL; rw [hL, simulateQ_lazyImpl_map_hop2Lazy,
                    hrel.lazy_le_k k (le_refl k) Q_in]; cases st_R.2.lazy.lookup (k, Q_in) <;> rfl)
                (fun u_chall => by
                  rw [hop2Recv_run_of_le_made_none P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) k g c rc
                    st_R msg T sc hidx_R (by simp) htry hfind hdec_T hT hsc hQ0_R hmade_R,
                    simulateQ_lazyImpl_map_hop2Lazy]
                  cases st_R.2.lazy.lookup (k, Q_in) <;> rfl)
                (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
                (fun u t' ht' Q' => by
                  dsimp only [List.lookup]; cases ((t', Q') == (k, Q_in))
                  · exact hrel.lazy_le_k t' ht' Q'
                  · rfl)
                (fun u Q' => by
                  have hne : ((k + 1, Q') == (k, Q_in)) = false :=
                    beq_eq_false_iff_ne.mpr fun heq => by rcases Prod.mk.inj heq with ⟨h1, _⟩; omega
                  dsimp only [List.lookup]; rw [hne]; exact hrel.tbl_eq Q')
                (fun _ => Nat.le_succ _) ih'
        | some ckR =>
          exact evalDist_runHop2Cfg_phase1_of_create_pk cfg rc_L hX hdec hph2 hrel tr_next c msg T sc
            ckR hidx_R htry hfind hdec_T hT hsc hQ0_R hmade_R post hpost k_oa rem_next hq_k
            d_ih ε hd_ih hd_ph2 ih'
      · exact bind_evalDist_true_le_of_good_rc P Dh encPt decT encT hX hdec st_R Q0 _ _ d_ih ε hd_ih
          fun rc hgood => hNonDh Q0 k hpost hidx_R hdh rc hgood
  · set Q1 := partyOfParity (k + 1); set g := st_R.1.st Q1; have hp_R : g.party = Q1 := hrel.inv_R.party_eq Q1
    refine bind_evalDist_true_le_of_good_rc P Dh encPt decT encT hX hdec st_R Q1 _ _ d_ih ε hd_ih
      fun rc hgood => ?_
    rcases hrel.idx_pk1_R with hnone_R | hsome_R
    · exact hNone Q1 hpost (by rw [hp_R]; exact hnone_R) rc hgood
    · have hidx_R : st_R.2.idx g.party = some (k + 1) := by rw [hp_R]; exact hsome_R
      by_cases hdh : ∃ msg T sc, SignalMessage.tryFrom P.codec c = .ok msg ∧
          (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true ∧
          decT msg.senderRatchetKey = some T ∧ ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey) ∧
          g.session.senderChain = some sc ∧ Dh.dh (st_R.2.coins g.party) T ≠ 0
      · rcases hdh with ⟨msg, T, sc, htry, hfind, hdec_T, hT, hsc, hQ0_R⟩
        let Q_in := Dh.dh (st_R.2.coins g.party) T
        exact evalDist_runHop2Cfg_phase1_of_lazy_step cfg rc_L hrel tr_next Q1 c rc msg sc (k + 1) Q_in
          (tbl.lookup Q_in) (fun _ => st_L) (fun u => (Q_in, u) :: tbl) post (hpost.withGoodRc hgood) k_oa d_ih
          (by
            have hL := hop2Recv_run_at_succ P Dh encT decT k rc_L g c rc st_L msg T sc
              (by rw [hrel.idx_eq]; exact hidx_R) htry hfind hdec_T hT hsc (by rw [hrel.coins_eq]; exact hQ0_R)
            rw [hrel.coins_eq] at hL; rw [hL, simulateQ_lazyImpl_map_evalQuery]
            cases tbl.lookup Q_in <;> rfl)
          (fun u_chall => by
            rw [hop2Recv_run_of_le_made_none P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) (k + 1) g c rc
              st_R msg T sc hidx_R (by simp) htry hfind hdec_T hT hsc hQ0_R (hrel.made_k1_none Q_in),
              simulateQ_lazyImpl_map_hop2Lazy, ← hrel.tbl_eq Q_in]
            cases tbl.lookup Q_in <;> rfl)
          (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
          (fun u t' ht' Q' => by
            have hne : ((t', Q') == (k + 1, Q_in)) = false :=
              beq_eq_false_iff_ne.mpr fun heq => by rcases Prod.mk.inj heq with ⟨rfl, _⟩; omega
            dsimp only [List.lookup]; rw [hne]; exact hrel.lazy_le_k t' ht' Q')
          (fun u Q' => by
            by_cases hQ' : Q' = Q_in
            · subst hQ'; simp [List.lookup]
            · have hne : ((k + 1, Q') == (k + 1, Q_in)) = false :=
                beq_eq_false_iff_ne.mpr fun heq => hQ' (Prod.mk.inj heq).2
              dsimp only [List.lookup]; rw [beq_eq_false_iff_ne.mpr hQ', hne]; exact hrel.tbl_eq Q')
          (fun _ => le_rfl) ih'
      · exact hNonDh Q1 (k + 1) hpost hidx_R hdh rc hgood

end Phase1Steps

theorem evalDist_runHop2Cfg_phase1_le {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (s : BitVec 256) (k : ℕ) (rc_L : Ratchet.RootKey × BitVec 256)
    (hph2 : Hop2CfgPhase2Bound cfg Dh encPt s k rc_L)
    (oa : OracleComp (AdSpec ℓ) Bool) (rem : ℕ) (hq : SM.MakesAtMostQueries oa rem)
    (st_L : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256)) (st_R : Hop2State Pt ℓ)
    (hrel : Hop2Phase1Rel P decT encT k st_L tbl st_R) :
    𝒟[runHop2Cfg cfg Dh s (hop2HybPrf k rc_L) oa st_L tr tbl] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
        runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall) oa st_R tr []] {true} +
      ((6 * rem + tbl.length : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh := by
  induction oa using OracleComp.inductionOn generalizing rem st_L tr tbl st_R with
  | pure a => simp only [runHop2Cfg_pure, evalDist_unif_bind_const, hrel.bad_eq]; exact le_self_add
  | query_bind t k_oa ih =>
    rw [SM.MakesAtMostQueries, isQueryBoundP_query_bind_iff] at hq
    rw [runHop2Cfg_bind_query]; simp only [runHop2Cfg_bind_query]
    have hrem_bds : 0 < rem →
        ((6 * (rem - 1) + (tbl.length + 1) : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh +
          (5 : ℝ≥0∞) * hop2CreateCollUnit Dh ≤
          ((6 * rem + tbl.length : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh ∧
        ((5 * (rem - 1) : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh +
          ((5 : ℝ≥0∞) * hop2CreateCollUnit Dh + (tbl.length : ℝ≥0∞) * hop2CreateCollUnit Dh) ≤
          ((6 * rem + tbl.length : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh := fun hq0 =>
      ⟨by rw [← add_mul]; exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : 6 * (rem - 1) + (tbl.length + 1) + 5 ≤ 6 * rem + tbl.length)) zero_le,
       by rw [← add_mul, ← add_mul]; exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : 5 * (rem - 1) + (5 + tbl.length) ≤ 6 * rem + tbl.length)) zero_le⟩
    rcases t with u_q | ((((y_tr | y_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | y_corr)
    · rw [runHop2Cfg_unif]; simp only [runHop2Cfg_unif]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)]
      exact bind_evalDist_true_le_of_support _ _ _ _ fun a _ =>
        ih a rem (by simpa [SM.MakesAtMostQueries] using hq.2 a) st_L tr tbl st_R hrel
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
      have hinv := cfg.transmitStep_support_hop2FullInv hcodec hL Dh encPt hX hdec y_tr st_R tr hrel.inv_R
      rw [runHop2Cfg_transmit, hrel.st1_eq]; simp only [runHop2Cfg_transmit]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)]
      exact bind_evalDist_true_le_of_support _ _ _ _ fun r hr =>
        (ih r.1.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r.1.1)
          (r.1.2, st_L.2) r.2 tbl (r.1.2, st_R.2) (hrel.of_st1_step r.1.2 (hinv r hr))).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le))
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
      have hinv := cfg.challStep_support_hop2FullInv hcodec hL Dh encPt hX hdec y_ch st_R tr hrel.inv_R
      rw [runHop2Cfg_chall, hrel.st1_eq]; simp only [runHop2Cfg_chall]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)]
      exact bind_evalDist_true_le_of_support _ _ _ _ fun r hr =>
        (ih r.1.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r.1.1)
          (r.1.2, st_L.2) r.2 tbl (r.1.2, st_R.2) (hrel.of_st1_step r.1.2 (hinv r hr))).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le))
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
      obtain ⟨hd_ih, hd_ph2⟩ := hrem_bds hq0
      rw [runHop2Cfg_deliver]; simp only [runHop2Cfg_deliver]
      have hwin_eq : st_L.1.win = st_R.1.win := by rw [hrel.st1_eq]
      have hin_eq : st_L.1.inTransit Q.other c = st_R.1.inTransit Q.other c := by rw [hrel.st1_eq]
      by_cases hw : st_R.1.win = true
      · simp only [hop2Deliver, StateT.run_bind, StateT.run_get, pure_bind, hwin_eq.trans hw, hw,
          ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact (ih none (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 none)
          st_L _ tbl st_R hrel).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le))
      · have hw_R := Bool.eq_false_iff.mpr hw; have hw_L := hwin_eq.trans hw_R
        cases hin_R : st_R.1.inTransit Q.other c with
        | none =>
          simp only [hop2Deliver, StateT.run_bind, StateT.run_get, pure_bind, hw_L, hw_R,
            Bool.false_eq_true, ↓reduceIte, hin_eq.trans hin_R, hin_R, StateT.run_pure, simulateQ_pure]
          exact (ih none (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 none)
            st_L _ tbl st_R hrel).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le))
        | some r =>
          rw [hop2Deliver_run_eq_post P Dh encT decT s (hop2HybPrf k rc_L) Q c st_L r hw_L (hin_eq.trans hin_R)]
          simp only [hop2Deliver_run_eq_post P Dh encT decT s _ Q c st_R r hw_R hin_R,
            show hop2DeliverPost (Pt := Pt) (ℓ := ℓ) P s Q c (st_L.1.st Q) r =
              hop2DeliverPost (Pt := Pt) (ℓ := ℓ) P s Q c (st_R.1.st Q) r by rw [hrel.st1_eq]]
          exact evalDist_runHop2Cfg_phase1_recvWithPost_le cfg rc_L hX hdec hph2 hrel
            (cfg.onDeliver tr (Q, c)) Q c _ (.inl ⟨r, hin_R, rfl⟩) k_oa (rem - 1)
            (fun r' => by simpa [SM.MakesAtMostQueries] using hq.2 r')
            (((6 * (rem - 1) + (tbl.length + 1) : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh) _ hd_ih hd_ph2
            fun r' sL tL sR hrel' hlen =>
              (ih r' (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r') sL _ tL sR hrel').trans
                (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le))
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
      obtain ⟨hd_ih, hd_ph2⟩ := hrem_bds hq0
      rw [runHop2Cfg_inject]; simp only [runHop2Cfg_inject]
      have hg_eq : (st_L.1.win || (st_L.1.inTransit Q.other c).isSome || !(st_L.1.safeInj 3) ||
          !(ratchetKeyAdmissible protoSignalCodec decT encT c)) =
          (st_R.1.win || (st_R.1.inTransit Q.other c).isSome || !(st_R.1.safeInj 3) ||
          !(ratchetKeyAdmissible protoSignalCodec decT encT c)) := by rw [hrel.st1_eq]
      by_cases hg : (st_R.1.win || (st_R.1.inTransit Q.other c).isSome || !(st_R.1.safeInj 3) ||
          !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
      · simp only [hop2Inject, StateT.run_bind, StateT.run_get, pure_bind, hg_eq.trans hg, hg,
          ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact (ih none (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 none)
          st_L tr tbl st_R hrel).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le))
      · have hg_R := Bool.eq_false_iff.mpr hg
        rw [hop2Inject_run_eq_post P Dh encT decT qep s (hop2HybPrf k rc_L) Q c st_L (hg_eq.trans hg_R)]
        simp only [hop2Inject_run_eq_post P Dh encT decT qep s _ Q c st_R hg_R,
          show hop2InjectPost (Pt := Pt) (ℓ := ℓ) P qep s Q c (st_L.1.st Q) =
            hop2InjectPost (Pt := Pt) (ℓ := ℓ) P qep s Q c (st_R.1.st Q) by rw [hrel.st1_eq]]
        exact evalDist_runHop2Cfg_phase1_recvWithPost_le cfg rc_L hX hdec hph2 hrel
          (fun _ => tr) Q c _ (.inr rfl) k_oa (rem - 1)
          (fun r' => by simpa [SM.MakesAtMostQueries] using hq.2 r')
          (((6 * (rem - 1) + (tbl.length + 1) : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh) _ hd_ih hd_ph2
          fun r' sL tL sR hrel' hlen =>
            (ih r' (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r') sL tr tL sR hrel').trans
              (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le))
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
      have hinv := corrR_support_hop2FullInv P decT encT y_corr st_R hrel.inv_R
      rw [runHop2Cfg_corr, hrel.st1_eq]; simp only [runHop2Cfg_corr]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)]
      exact bind_evalDist_true_le_of_support _ _ _ _ fun r hr =>
        (ih r.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r.1)
          (r.2, st_L.2) tr tbl (r.2, st_R.2) (hrel.of_st1_step r.2 (hinv r hr))).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le))

end Phase1

end CryptoVerification.E2E.SpkHop1
