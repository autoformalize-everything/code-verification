/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import flatRShift, flatSlot, fc*, embFlatR1, embFlatR2, fAAdv, ramRunHaltsFlat, RAMPhaseHaltsFlat appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import RAMKindBudgetAt, FlatModelWireOK, FlatModelPausedAdvOK, zeroPrefixCtx, advContOfCfg, advQueryCont, flatModelDispR, flatR2QBufOK appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import ctxExtendedInitP0 appear in public signatures
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-! # Flat Bank-`0..3` CLI 2-Stage Prologue Specification, Context, & Cost Model (`FlatSessionPrologueCliSpec`) -/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec
open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot
  RAMTransducerMid ShortAnsAt TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec
  ansBudgetSum decodeOrDefault evalRAMPhase packBits ramCanonQueriesWhere
  ramLoad ramRunWithin runRAMHandleLoop stepFuel unpackWords wordsFor)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits ShortAnsNonemptyAt
  unpackWords_congr wordsFor_mono)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advQuerySitesAux)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz immCapC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedMemBelow)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (ctxExtendedInitP0
  ctxExtendedInitP0_pres)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  flatRShift flatSlot flatSlot_end_le_four_bank ramRunHaltsFlat relocQNextCfg)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatModelPausedAdvOKAt
  FlatModelWireOK RAMKindBudgetAt advContOfCfg advQueryCont flatModelDispR flatR2PhaseOK
  flatR2QBufOK zeroPrefixCtx)

/-! ## §0. Parametric Bank-`0..3` Layout Geometry (`r1InHi3 : Bool`) -/

section CliBankGeom
abbrev flatCliAdvLim (w : ℕ) (r1InHi3 : Bool) : ℕ :=
  match r1InHi3 with | false => bankSz w | true => 2 * bankSz w
abbrev flatCliR1Base (w slotWords : ℕ) (r1InHi3 : Bool) : ℕ :=
  match r1InHi3 with | false => bankSz w | true => 3 * bankSz w + 8 * slotWords
abbrev flatCliR1Sz (w slotWords : ℕ) (r1InHi3 : Bool) : ℕ :=
  match r1InHi3 with | false => bankSz w | true => 8 * slotWords
theorem flatCliAdvLim_le_two (w : ℕ) (r1InHi3 : Bool) :
    flatCliAdvLim w r1InHi3 ≤ 2 * bankSz w := by
  cases r1InHi3 <;> simp only [flatCliAdvLim] <;> omega
theorem flatCliAdvLim_le_r1Base (w slotWords : ℕ) (r1InHi3 : Bool) :
    flatCliAdvLim w r1InHi3 ≤ flatCliR1Base w slotWords r1InHi3 := by
  cases r1InHi3 <;> simp only [flatCliAdvLim, flatCliR1Base] <;> omega
theorem flatCliR1End_le_four {w slotWords : ℕ} (G_geom : BankGeom w slotWords) (r1InHi3 : Bool) :
    flatCliR1Base w slotWords r1InHi3 + flatCliR1Sz w slotWords r1InHi3 ≤ 4 * bankSz w := by
  have := G_geom.hSlot_fit; cases r1InHi3 <;> simp only [flatCliR1Base, flatCliR1Sz] <;> omega
theorem flatCliR1Sz_ge2 {w slotWords : ℕ} (G_geom : BankGeom w slotWords)
    (hSlot768 : wordsFor w 768 ≤ slotWords) (r1InHi3 : Bool) :
    2 ≤ flatCliR1Sz w slotWords r1InHi3 := by
  have hw := G_geom.hw_lo
  cases r1InHi3 with
  | false =>
      have : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [flatCliR1Sz]; omega
  | true =>
      have h1 : 1 ≤ wordsFor w 768 := by
        unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
        exact Nat.div_pos (by omega) (by omega)
      simp only [flatCliR1Sz]; omega
theorem flatCliR1Base_lt_immCapC {w slotWords : ℕ} (G_geom : BankGeom w slotWords) (r1InHi3 : Bool) :
    flatCliR1Base w slotWords r1InHi3 < immCapC := by
  have := flatCliR1End_le_four G_geom r1InHi3; have := G_geom.bank_lt_immCap (k := 4) (by decide); omega
theorem flatCliR1Sz_lt_immCapC {w slotWords : ℕ} (G_geom : BankGeom w slotWords) (r1InHi3 : Bool) :
    flatCliR1Sz w slotWords r1InHi3 < immCapC := by
  have := flatCliR1End_le_four G_geom r1InHi3; have := G_geom.bank_lt_immCap (k := 4) (by decide); omega
theorem flatCliR1_disj_r2 {w slotWords : ℕ} (r1InHi3 : Bool) :
    flatCliR1Base w slotWords r1InHi3 + flatCliR1Sz w slotWords r1InHi3 ≤ 2 * bankSz w ∨
      3 * bankSz w ≤ flatCliR1Base w slotWords r1InHi3 := by
  cases r1InHi3 <;> simp only [flatCliR1Base, flatCliR1Sz] <;> [left; right] <;> omega
theorem flatCliR1_disj_slots {w slotWords : ℕ} (r1InHi3 : Bool) :
    flatCliR1Base w slotWords r1InHi3 + flatCliR1Sz w slotWords r1InHi3 ≤ 3 * bankSz w ∨
      3 * bankSz w + 5 * slotWords ≤ flatCliR1Base w slotWords r1InHi3 := by
  cases r1InHi3 <;> simp only [flatCliR1Base, flatCliR1Sz] <;> [left; right] <;> omega
end CliBankGeom

/-! ## §1. Multi-Step Per-Kind Decrement Relation (`RemDecN`) & Wire Codecs -/
section RemDecAndWire
inductive RemDecN {K : ℕ} (P : Fin K → Prop) : ℕ → (Fin K → ℕ) → (Fin K → ℕ) → Prop where
  | zero (r : Fin K → ℕ) : RemDecN P 0 r r
  | succ {n : ℕ} {r rMid : Fin K → ℕ} (k : Fin K) :
      P k → 0 < rMid k → RemDecN P n r rMid →
      RemDecN P (n + 1) r (Function.update rMid k (rMid k - 1))
private theorem remDecN_ge_sub {K : ℕ} {P : Fin K → Prop} {n : ℕ} {r r' : Fin K → ℕ}
    (h : RemDecN P n r r') : ∀ k : Fin K, r k - n ≤ r' k := by
  induction h with
  | zero _ => intro _; simp
  | succ k₀ _ _ _ ih =>
      intro k; have hk := ih k
      by_cases heq : k = k₀
      · subst heq; rw [Function.update_self]; omega
      · rw [Function.update_of_ne heq]; omega
theorem remDecN_pos {K : ℕ} {P : Fin K → Prop} {m n : ℕ} {r r' : Fin K → ℕ}
    (hBound : ∀ k : Fin K, P k → m ≤ r k) (hDec : RemDecN P n r r') (hn : n < m)
    {k : Fin K} (hPk : P k) : 0 < r' k := by
  have := hBound k hPk; have := remDecN_ge_sub hDec k; omega
theorem remDecN_step {K : ℕ} {P : Fin K → Prop} {m n : ℕ} {r r' : Fin K → ℕ}
    (hBound : ∀ k : Fin K, P k → m ≤ r k) (hDec : RemDecN P n r r') (hn : n < m)
    {k : Fin K} (hPk : P k) : RemDecN P (n + 1) r (Function.update r' k (r' k - 1)) :=
  RemDecN.succ k hPk (remDecN_pos hBound hDec hn hPk) hDec
structure FlatCliR1WireOK {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    {ℓ : ℕ} {Pt : Type} [BitCodec G₀.Domain]
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool) : Prop where
  hInEnc : ws₁.cIn.encode () = []
  hAInDec : ∀ bs, ws₁.cAIn.decodeOut bs = ()
  hAOutEnc : ∀ b : Bool, ws₁.cAOut.encode b = [b]
  hAOutDef : ws₁.cAOut.defaultVal = false
  hOutDec : ∀ bs, ws₁.cOut.decodeOut bs = decodeOrDefault false bs
  hGameEnc : ∀ gq : G₀.Domain, ws₁.game.encQ gq = BitCodec.encode gq
@[expose] def flatR1QBufOK {ιG1 : Type} (G₁ : OracleSpec ιG1) [BitCodec G₁.Domain]
    (Pt : Type) [BitCodec Pt] {K₁ : ℕ} (ℓ n_1 : ℕ)
    (kindOf1 : G₁.Domain → Fin K₁) (g1KindOK : Fin K₁ → Prop)
    (rawLen : ℕ) (bs : List Bool) : Prop :=
  (∃ pq : (MPrimGA ℓ Pt).Domain,
    bs = BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain)) ∨
  (∃ g1q : G₁.Domain, g1KindOK (kindOf1 g1q) ∧ (BitCodec.encode g1q).length ≤ n_1 ∧
    rawLen = (BitCodec.encode g1q).length + 1 ∧
    bs = BitCodec.encode (.inr g1q : (MPrimGA ℓ Pt + G₁).Domain))
end RemDecAndWire

/-! ## §2. `FlatCliMid`, `FlatCliCtx`, & Honest `toRAMMid` Projection -/
section CliMidAndCtx
@[expose] def r1PhaseContOfCfg {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ : ℕ} (w T₁ : ℕ) (p₁ : RAMProgram r₁) (fuelR1 : ℕ)
    (c_R1 : RAMCfg r₁) : OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) (List Bool × RAMSnapshot r₁) :=
  ramRunWithin (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none p₁ T₁ fuelR1 c_R1 >>= fun res =>
    match res with
    | some (out, c') => pure (out, ⟨c'.data, c'.touched⟩)
    | none => pure ([], RAMSnapshot.empty r₁)
@[expose] def r1PhaseQueryCont {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ : ℕ} (w T₁ : ℕ) (p₁ : RAMProgram r₁) (fuelR1 : ℕ)
    (c_R1 : RAMCfg r₁) (ptr1 len1 outR1 outLen1 : Fin r₁) (g1q : G₁.Domain) (ans₁ : G₁.Range g1q) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) (List Bool × RAMSnapshot r₁) :=
  let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ :
    Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
  let c_R1' := relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits
  if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + (packBits w bits).length) then
    if c_R1'.time ≤ T₁ then r1PhaseContOfCfg (Pt := Pt) (ℓ := ℓ) w T₁ p₁ fuelR1 c_R1'
    else pure ([], RAMSnapshot.empty r₁)
  else pure ([], RAMSnapshot.empty r₁)
@[expose] def r1TailFromLoop {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (w : ℕ) (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (oa : OracleComp (unifSpec + G₀) Bool) (qFuelA : ℕ) (snap₁ : RAMSnapshot R₁.r) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + G₁)) Bool := do
  let (b₁, snap₁') ←
    runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + G₁) w RAMMacros.none R₁.handleP
      (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game ws₁.cAOut oa qFuelA snap₁
  let (outBits, _) ←
    evalRAMPhase (spec := MPrimGA ℓ Pt + G₁) w RAMMacros.none R₁.finishP R₁.tFin snap₁'
      (ws₁.cAOut.encode b₁)
  pure (ws₁.cOut.decodeOut outBits)
inductive FlatCliMid {ιG0 ιG1 : Type} (G₀ : OracleSpec ιG0) (G₁ : OracleSpec ιG1)
    (r_A r₁ r₂ : ℕ) : Type where
  | done (b₂ : Bool) (snap₂ : RAMSnapshot r₂)
  | pausedInit (g1q : G₁.Domain) (snap₂ : RAMSnapshot r₂)
      (c_R1 : RAMCfg r₁) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin r₁) (k1 : ℕ)
  | pausedHandle (g1q : G₁.Domain) (snap₂ : RAMSnapshot r₂)
      (c_R1 : RAMCfg r₁) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin r₁) (k1 : ℕ)
      (g0q : G₀.Domain) (c_A : RAMCfg r_A) (fuelA qFuelA_rem : ℕ)
      (ptr0 len0 outR0 outLen0 : Fin r_A) (k0 : ℕ)
  | pausedFin (g1q : G₁.Domain) (snap₂ : RAMSnapshot r₂)
      (c_R1 : RAMCfg r₁) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin r₁) (k1 : ℕ) (b₁ : Bool)
  | aborted
@[expose] def FlatCliMid.toRAMMid {ιG0 ιG1 ιT1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A r₂ : ℕ}
    (mprimImpl : QueryImpl (unifSpec + (MPrimGA ℓ Pt + G₁)) (OracleComp (unifSpec + G₁)))
    (w T_A qFuelA : ℕ) (p_A : RAMProgram r_A) (dOut : Bool) (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool) :
    FlatCliMid G₀ G₁ r_A R₁.r r₂ → RAMTransducerMid G₁ Bool r₂
  | .done b₂ snap₂ => .done b₂ snap₂
  | .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ =>
      .paused g1q snap₂ fun ans₁ => simulateQ mprimImpl do
        let (_, snap₁) ← r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w R₁.tInit R₁.initP fuelR1 c_R1
          ptr1 len1 outR1 outLen1 g1q ans₁
        r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
          (MainSecurity.evalOracleRAM (spec := G₀) w RAMMacros.none p_A dOut T_A ()) qFuelA snap₁
  | .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ g0q c_A fuelA qFuelA_rem
      ptr0 len0 outR0 outLen0 _ =>
      .paused g1q snap₂ fun ans₁ => simulateQ mprimImpl do
        let (outR1, snap₁) ← r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w
          (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) R₁.handleP fuelR1 c_R1
          ptr1 len1 outR1 outLen1 g1q ans₁
        r1TailFromLoop (Pt := Pt) (ℓ := ℓ) w R₁ ws₁
          (advQueryCont w T_A p_A dOut fuelA c_A ptr0 len0 outR0 outLen0 g0q
            (ws₁.game.decR g0q outR1)) qFuelA_rem snap₁
  | .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ =>
      .paused g1q snap₂ fun ans₁ => simulateQ mprimImpl do
        let (outFin, _) ← r1PhaseQueryCont (Pt := Pt) (ℓ := ℓ) w R₁.tFin R₁.finishP fuelR1 c_R1
          ptr1 len1 outR1 outLen1 g1q ans₁
        pure (ws₁.cOut.decodeOut outFin)
  | .aborted => .done false (RAMSnapshot.empty r₂)
abbrev FlatCliCtx {ιG0 ιG1 : Type} (G₀ : OracleSpec ιG0) (G₁ : OracleSpec ιG1)
    (r_A r₁ r₂ : ℕ) : Type := PrefixCtx × FlatCliMid G₀ G₁ r_A r₁ r₂
@[expose] def flatCliDfltCtx {ιG0 ιG1 : Type} (G₀ : OracleSpec ιG0) (G₁ : OracleSpec ιG1)
    (r_A r₁ r₂ : ℕ) (dfltCtx : PrefixCtx) : FlatCliCtx G₀ G₁ r_A r₁ r₂ :=
  (dfltCtx, .done false (RAMSnapshot.empty r₂))
end CliMidAndCtx

/-! ## §3. Paused `R₁` Continuation Obligations, Amortized Time Model, & `FlatCliSpec` -/
section CliSpecAndCost
variable {ιG0 ιG1 ιT1 ιT2 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  {ℓ r_A r₁ r₂ w slotWords K₀ K₁ : ℕ} {Pt : Type}
  [BitCodec Pt]
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
@[expose] def FlatCliPausedR1OKAt (G₁ : OracleSpec ιG1)
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    (w T₁ r1Sz : ℕ) (p₁ : RAMProgram r₁) (ansG1 : G₁.Domain → ℕ) (n_1 : ℕ)
    (kindOf1 : G₁.Domain → Fin K₁) (g1KindOK : Fin K₁ → Prop) (qG_max : ℕ)
    (g1q : G₁.Domain) (c_R1 : RAMCfg r₁) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin r₁)
    (qP_u qG_u wP_u : ℕ) (rem₁_start rem₁_after : Fin K₁ → ℕ)
    (post₁ : List Bool → RAMSnapshot r₁ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ k₁ : Fin K₁, g1KindOK k₁ → qG_max ≤ rem₁_start k₁) ∧
  RemDecN g1KindOK (qG_u + 1) rem₁_start rem₁_after ∧
  ∀ ans₁ : G₁.Range g1q, ShortAnsAt G₁ ansG1 g1q ans₁ →
    let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ :
      Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
    let ws := packBits w bits
    let c_R1' := relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits
    Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + ws.length) ∧ c_R1'.time ≤ T₁ ∧
    (∀ x ∈ Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws.length), x < r1Sz) ∧
    ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ r1Sz
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < r1Sz)
      post₁ fuelR1 qP_u (qG_u + 1) wP_u c_R1' ∧
    ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK)
      p₁ T₁ (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuelR1 c_R1'
@[expose] def flatCliDispR1 (R₁ : OracleRAMTransducer) : ℕ :=
  max (advDispFuel (advQuerySitesAux 0 R₁.initP).length)
    (max (advDispFuel (advQuerySitesAux 0 R₁.handleP).length)
      (advDispFuel (advQuerySitesAux 0 R₁.finishP).length))
abbrev flatCliDispR2 (R₂ : TwoStageRAMTransducer) : ℕ := flatModelDispR R₂
@[expose] def flatCliPrimStepCost1 (callerBase : ℕ) (R₁ : OracleRAMTransducer) : ℕ :=
  110 + 2 * callerBase + 2 * flatCliDispR1 R₁
@[expose] def flatCliPrimStepCost2 (callerBase : ℕ) (R₂ : TwoStageRAMTransducer) : ℕ :=
  115 + 2 * callerBase + 2 * flatCliDispR2 R₂
@[expose] def flatCliR1G1StepCost (w n_1 nAns_1 : ℕ) (R₁ : OracleRAMTransducer) : ℕ :=
  160 + 63 * n_1 + 21 * nAns_1 + 11 * (n_1 / w) + 11 * (nAns_1 / w) + 2 * flatCliDispR1 R₁
@[expose] def flatCliSessStepCost (n_sess nAns_sess : ℕ) (R₂ : TwoStageRAMTransducer) : ℕ :=
  120 + 54 * n_sess + 21 * nAns_sess + 2 * flatCliDispR2 R₂
@[expose] def flatCliAdvQCost {r_A : ℕ} (n_A nAns_A : ℕ) (p_A : RAMProgram r_A) : ℕ :=
  100 + 63 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length
@[expose] def flatCliResumeOverhead (n_1 nAns_1 : ℕ) (R₁ : OracleRAMTransducer) : ℕ :=
  300 + 21 * (n_1 + nAns_1) + 2 * flatCliDispR1 R₁
@[expose] def flatCliRemTime {r_A : ℕ}
    (w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess : ℕ)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer)
    (tR1Rem qP1Rem qG1Rem wP1Rem tR2Rem qP2Rem qG2Rem wP2Rem tARem qARem : ℕ) : ℕ :=
  2 * tR1Rem + flatCliPrimStepCost1 callerBase R₁ * qP1Rem +
    flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1Rem + 12 * wP1Rem +
  2 * tR2Rem + flatCliPrimStepCost2 callerBase R₂ * qP2Rem +
    flatCliSessStepCost n_sess nAns_sess R₂ * qG2Rem + 12 * wP2Rem +
  tARem + flatCliAdvQCost n_A nAns_A p_A * qARem
@[expose] def flatCliStage1Fixed (w inBitLen n_A n_1 nChMax : ℕ) (saveTopSlot28 : Bool) : ℕ :=
  (if saveTopSlot28 then 11 * wordsFor w inBitLen + 20 else 0) +
    17000 + 42 * n_A + 42 * n_1 + 11 * (n_1 / w) + 11 * (nChMax / w)
@[expose] def flatCliTotalTime {r_A : ℕ}
    (w callerBase inBitLen T_A Q_A T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot n_A nAns_A n_1 nAns_1 nChMax n_sess nAns_sess : ℕ)
    (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) : ℕ :=
  flatCliStage1Fixed w inBitLen n_A n_1 nChMax saveTopSlot28 +
    flatCliRemTime w callerBase n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot T_A Q_A +
    flatCliResumeOverhead n_1 nAns_1 R₁ + 200
abbrev flatR1PhaseOK (G₁ : OracleSpec ιG1)
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    (Pt : Type) [BitCodec Pt] {K₁ r₁ : ℕ} (ℓ w r1Sz n_1 : ℕ) (ansG1 : G₁.Domain → ℕ)
    (kindOf1 : G₁.Domain → Fin K₁) (g1Kind : Fin K₁ → Prop) (p₁ : RAMProgram r₁) (T₁ : ℕ)
    (post : List Bool → RAMSnapshot r₁ → ℕ → ℕ → ℕ → ℕ → Prop)
    (snap : RAMSnapshot r₁) (inBits : List Bool) : Prop :=
  RAMPhaseHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T₁ T₁ r1Sz
    (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < r1Sz) post snap inBits ∧
  RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
    (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1Kind) p₁ T₁
    (ansBudgetSum (mprimAnsBudget ℓ) ansG1) snap inBits
set_option quotPrecheck false in
local notation "R2RespOK" g1q:max ws2:max ansG1:max rb:max cont:max =>
  rb = [] ∨ ((rb).length ≤ ansG1 g1q ∧
    BitCodec.encode (⟨g1q, (ws2).game.decR g1q rb⟩ : Σ q', G₁.Range q') =
      BitCodec.encode g1q ++ rb ∧ cont)
/-- Amortized 4-counter phase specification for flat Bank-`0..3` CLI 2-stage `A → R₁ → R₂ → Session`. -/
structure FlatCliSpecAt
    (G_geom : BankGeom w slotWords)
    (p_A : RAMProgram r_A) (dOut : Bool) (T_A Q_A Sp_A n_A nAns_A : ℕ) (ans_A : G₀.Domain → ℕ)
    (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 : ℕ) (ansG1 : G₁.Domain → ℕ)
    (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop)
    (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    (qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess : ℕ)
    (ansSess : (SessGA ℓ).Domain → ℕ) (qPredSess : (SessGA ℓ).Domain → Prop)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop) (r1InHi3 : Bool) : Prop where
  hWire1 : FlatCliR1WireOK ws₁
  hWire2 : FlatModelWireOK ws₂ dfltCtx
  hLawG0 : LawfulBitCodec G₀.Domain
  hLawG1 : LawfulBitCodec G₁.Domain
  hGameQ0Pos : ∀ g0q : G₀.Domain, 0 < (BitCodec.encode g0q).length
  hGameQ1Pos : ∀ g1q : G₁.Domain, 0 < (BitCodec.encode g1q).length
  hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain
  hLawSess : LawfulBitCodec (SessGA ℓ).Domain
  hShortNEMPrim : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)
  hShortNEG1 : ShortAnsNonemptyAt G₁ ansG1
  hShortNESess : ShortAnsNonemptyAt (SessGA ℓ) ansSess
  hAnsALe : ∀ g0q : G₀.Domain, ans_A g0q ≤ nAns_A
  hAdvHalts : RAMPhaseHaltsStepAt G₀ w p_A T_A Q_A Sp_A ans_A
    (fun s => ∀ a ∈ s, a < flatCliAdvLim w r1InHi3)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
    (RAMSnapshot.empty r_A) []
  hAdvCanon : RAMPhaseCanonQueriesWhere G₀ w
    (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q)
    p_A T_A ans_A (RAMSnapshot.empty r_A) []
  hAdvKind : ∀ c_A0, ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0 →
    RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 T_A counts0 c_A0
  hSlot768 : wordsFor w 768 ≤ slotWords
  hSlotQA : wordsFor w (n_A + nAns_A + 1) ≤ slotWords
  hFitQA : Fits w (n_A + nAns_A + 1)
  hBankQA : 1 + wordsFor w n_A ≤ flatCliR1Sz w slotWords r1InHi3
  hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords
  hFitG1 : Fits w (n_1 + nAns_1 + 2)
  hBankG1 : 1 + wordsFor w n_1 ≤ bankSz w
  hAnsG1Le : ∀ g1q : G₁.Domain, (BitCodec.encode g1q).length ≤ n_1 → ansG1 g1q ≤ nAns_1
  hSlotCh : wordsFor w nChMax ≤ slotWords
  hFitCh : Fits w (nChMax + 1)
  hSlotSess : wordsFor w (n_sess + 1) ≤ slotWords
  hFitSess : Fits w (n_sess + nAns_sess + 1)
  hAnsSessLe : ∀ sq : (SessGA ℓ).Domain, qPredSess sq →
    (BitCodec.encode sq).length ≤ n_sess → ansSess sq ≤ nAns_sess
  hFitFuelA : Fits w qFuelA
  hFitFuel1 : Fits w qFuel₁
  hFitFuel2 : Fits w qFuel₂
  hFitQGSess : Fits w Q_G2_tot
  hFuelASmall : qFuelA < immCapC
  hFuel1Small : qFuel₁ < immCapC
  hFuel2Small : qFuel₂ < immCapC
  hQGSessSmall : Q_G2_tot < immCapC
  hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w
  hR1InitSitesFit : (advQuerySitesAux 0 R₁.initP).length < 2 ^ w
  hR1HandleSitesFit : (advQuerySitesAux 0 R₁.handleP).length < 2 ^ w
  hR1FinSitesFit : (advQuerySitesAux 0 R₁.finishP).length < 2 ^ w
  hR2InitSitesFit : (advQuerySitesAux 0 R₂.initP).length < 2 ^ w
  hR2PreSitesFit : (advQuerySitesAux 0 R₂.handlePreP).length < 2 ^ w
  hR2CDSitesFit : (advQuerySitesAux 0 R₂.chDoneP).length < 2 ^ w
  hR2ResSitesFit : (advQuerySitesAux 0 R₂.resumeP).length < 2 ^ w
  hR2PostSitesFit : (advQuerySitesAux 0 R₂.handlePostP).length < 2 ^ w
  hR2FinSitesFit : (advQuerySitesAux 0 R₂.finishP).length < 2 ^ w
  hMPrimFit : ∀ (pq : (MPrimGA ℓ Pt).Domain),
    let qLen := (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length
    (wordsFor w qLen ≤ W_P2_tot ∨ 0 < Q_P1_tot) →
    Fits w (w + qLen) ∧ 1 + wordsFor w qLen ≤ bankSz w ∧
    ∀ (a : (MPrimGA ℓ Pt).Range pq), ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a →
      let bits := BitCodec.encode
        (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q')
      Fits w (w + bits.length) ∧ 1 + (packBits w bits).length ≤ bankSz w
  hInvW :
    (∀ fuelA rem0 tR1 qP1 qG1 wP1 rem1 snap1, InvR1 fuelA rem0 tR1 qP1 qG1 wP1 rem1 snap1 → qP1 ≤ Q_P1_tot) ∧
    (∀ fuel rem tRem qPRem wPRem snap, InvPre fuel rem tRem qPRem wPRem snap → wPRem ≤ W_P2_tot) ∧
    (∀ gq rem tRem qPRem wPRem snap, InvPaused gq rem tRem qPRem wPRem snap → wPRem ≤ W_P2_tot) ∧
    (∀ tRem qPRem wPRem snap, InvDone tRem qPRem wPRem snap → wPRem ≤ W_P2_tot) ∧
    (∀ fuel rem tRem qPRem wPRem snap, InvPost fuel rem tRem qPRem wPRem snap → wPRem ≤ W_P2_tot) ∧
    (∀ tRem qPRem wPRem snap, InvFin tRem qPRem wPRem snap → wPRem ≤ W_P2_tot)
  hR1InitKindBound : ∀ k₁ : Fin K₁, g1KindInit k₁ → qG_init ≤ counts1 k₁
  hR1Init :
    flatR1PhaseOK G₁ Pt ℓ w (flatCliR1Sz w slotWords r1InHi3) n_1 ansG1 kindOf1 g1KindInit
      R₁.initP R₁.tInit
      (fun _ snap₁ tU qP qG wP =>
        tU ≤ T_R1_tot ∧ qP ≤ Q_P1_tot ∧ qG ≤ Q_G1_tot ∧ qG ≤ qG_init ∧ wP ≤ W_P1_tot ∧
        ∀ rem₁', RemDecN g1KindInit qG counts1 rem₁' →
          InvR1 qFuelA counts0 (T_R1_tot - tU) (Q_P1_tot - qP) (Q_G1_tot - qG) (W_P1_tot - wP) rem₁' snap₁)
      (RAMSnapshot.empty R₁.r) []
  hR1HandleKindBound : ∀ fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q,
    InvR1 (fuelA + 1) rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → 0 < rem₀ (kindOf0 g0q) →
    (BitCodec.encode g0q).length ≤ n_A → ∀ k₁ : Fin K₁, g1KindStep g0q k₁ → qG_step g0q ≤ rem₁ k₁
  hR1Handle : ∀ fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ g0q,
    InvR1 (fuelA + 1) rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → 0 < rem₀ (kindOf0 g0q) →
    (BitCodec.encode g0q).length ≤ n_A →
    let rem₀' := Function.update rem₀ (kindOf0 g0q) (rem₀ (kindOf0 g0q) - 1)
    flatR1PhaseOK G₁ Pt ℓ w (flatCliR1Sz w slotWords r1InHi3) n_1 ansG1 kindOf1 (g1KindStep g0q)
      R₁.handleP (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q)
      (fun outBits snap₁' tU qP qG wP =>
        tU ≤ tR1 ∧ qP ≤ qP1 ∧ qG ≤ qG1 ∧ qG ≤ qG_step g0q ∧ wP ≤ wP1 ∧ outBits.length ≤ ans_A g0q ∧
        BitCodec.encode (⟨g0q, ws₁.game.decR g0q outBits⟩ : Σ q', G₀.Range q') =
          BitCodec.encode g0q ++ outBits ∧
        ∀ rem₁', RemDecN (g1KindStep g0q) qG rem₁ rem₁' →
          InvR1 fuelA rem₀' (tR1 - tU) (qP1 - qP) (qG1 - qG) (wP1 - wP) rem₁' snap₁')
      snap₁ (BitCodec.encode g0q)
  hR1FinKindBound : ∀ fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁,
    InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ → ∀ k₁ : Fin K₁, g1KindFin k₁ → qG_fin ≤ rem₁ k₁
  hR1Fin : ∀ fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ (b₁ : Bool),
    InvR1 fuelA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁ →
    flatR1PhaseOK G₁ Pt ℓ w (flatCliR1Sz w slotWords r1InHi3) n_1 ansG1 kindOf1 g1KindFin
      R₁.finishP R₁.tFin
      (fun outBits _ tU qP qG wP =>
        tU ≤ tR1 ∧ qP ≤ qP1 ∧ qG ≤ qG1 ∧ qG ≤ qG_fin ∧ wP ≤ wP1 ∧
        ∃ y rem, BitCodec.decode (α := Bool) outBits = some (y, rem))
      snap₁ [b₁]
  hR2Init :
    flatR2PhaseOK Pt (w := w) (n_sess := n_sess) ansSess qPredSess false R₂.initP R₂.tInit
      (fun _ snap₂ tU qP qG wP =>
        qG = 0 ∧ tU ≤ T_R2_tot ∧ qP ≤ Q_P2_tot ∧ wP ≤ W_P2_tot ∧
        InvPre qFuel₁ counts1 (T_R2_tot - tU) (Q_P2_tot - qP) (W_P2_tot - wP) snap₂)
      (RAMSnapshot.empty R₂.r) []
  hR2Pre : ∀ fuel rem₁ tRem qPRem wPRem snap₂ g1q,
    InvPre (fuel + 1) rem₁ tRem qPRem wPRem snap₂ → 0 < rem₁ (kindOf1 g1q) →
    (BitCodec.encode g1q).length ≤ n_1 →
    let rem₁' := Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)
    flatR2PhaseOK Pt (w := w) (n_sess := n_sess) ansSess qPredSess false R₂.handlePreP
      (stepFuel w R₂.tPre R₂.tPreK ws₂.game g1q)
      (fun outBits snap₂' tU qP qG wP =>
        qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
        match outBits with
        | true :: chBits =>
            chBits.length ≤ nChMax ∧
            (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
            InvPaused g1q rem₁' (tRem - tU) (qPRem - qP) (wPRem - wP) snap₂'
        | false :: respBits =>
            respBits.length ≤ ansG1 g1q ∧
            BitCodec.encode (⟨g1q, ws₂.game.decR g1q respBits⟩ : Σ q', G₁.Range q') =
              BitCodec.encode g1q ++ respBits ∧
            InvPre fuel rem₁' (tRem - tU) (qPRem - qP) (wPRem - wP) snap₂'
        | [] => True)
      snap₂ (BitCodec.encode g1q)
  hR2CD : ∀ fuel rem₁ tRem qPRem wPRem snap₂ (b₂ : Bool),
    InvPre fuel rem₁ tRem qPRem wPRem snap₂ →
    flatR2PhaseOK Pt (w := w) (n_sess := n_sess) ansSess qPredSess false R₂.chDoneP R₂.tCD
      (fun chBits snap₂' tU qP qG wP =>
        qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
        (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
        InvDone (tRem - tU) (qPRem - qP) (wPRem - wP) snap₂')
      snap₂ [b₂]
  hR2Res : ∀ g1q rem₁ tRem qPRem wPRem snap₂, InvPaused g1q rem₁ tRem qPRem wPRem snap₂ →
    flatR2PhaseOK Pt (w := w) (n_sess := n_sess) ansSess qPredSess true R₂.resumeP R₂.tRes
      (fun respBits snap₂' tU qP _ wP => tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
        R2RespOK g1q ws₂ ansG1 respBits (InvPost qFuel₂ rem₁ (tRem - tU) (qPRem - qP) (wPRem - wP) snap₂'))
      snap₂ [flip]
  hR2Post : ∀ fuel rem₁ tRem qPRem wPRem snap₂ g1q,
    InvPost (fuel + 1) rem₁ tRem qPRem wPRem snap₂ → 0 < rem₁ (kindOf1 g1q) →
    (BitCodec.encode g1q).length ≤ n_1 →
    let rem₁' := Function.update rem₁ (kindOf1 g1q) (rem₁ (kindOf1 g1q) - 1)
    flatR2PhaseOK Pt (w := w) (n_sess := n_sess) ansSess qPredSess true R₂.handlePostP
      (stepFuel w R₂.tPost R₂.tPostK ws₂.game g1q)
      (fun respBits snap₂' tU qP _ wP => tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
        R2RespOK g1q ws₂ ansG1 respBits (InvPost fuel rem₁' (tRem - tU) (qPRem - qP) (wPRem - wP) snap₂'))
      snap₂ (BitCodec.encode g1q)
  hR2DoneToFin : ∀ tRem qPRem wPRem snap₂, InvDone tRem qPRem wPRem snap₂ →
    InvFin tRem qPRem wPRem snap₂
  hR2PostToFin : ∀ fuel rem₁ tRem qPRem wPRem snap₂, InvPost fuel rem₁ tRem qPRem wPRem snap₂ →
    InvFin tRem qPRem wPRem snap₂
  hR2Fin : ∀ tRem qPRem wPRem snap₂ (b₂ : Bool), InvFin tRem qPRem wPRem snap₂ →
    flatR2PhaseOK Pt (w := w) (n_sess := n_sess) ansSess qPredSess true R₂.finishP R₂.tFin
      (fun _ _ tU qP _ wP => tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem) snap₂ [b₂, flip]
abbrev FlatCliSpec
    (G_geom : BankGeom w slotWords)
    (p_A : RAMProgram r_A) (dOut : Bool) (T_A Q_A Sp_A n_A nAns_A : ℕ) (ans_A : G₀.Domain → ℕ)
    (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 : ℕ) (ansG1 : G₁.Domain → ℕ)
    (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop)
    (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    (qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess : ℕ)
    (ansSess : (SessGA ℓ).Domain → ℕ) (qPredSess : (SessGA ℓ).Domain → Prop)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop) : Prop :=
  FlatCliSpecAt G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
    T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
    qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
    Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
    InvPost InvFin false
omit [BitCodec (Σ q : G₁.Domain, G₁.Range q)] in
theorem mprim_inl_len_eq (pq : (MPrimGA ℓ Pt).Domain) :
    (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain)).length =
      (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + SessGA ℓ).Domain)).length := rfl
omit [BitCodec G₁.Domain] in
theorem mprim_sigma_inl_eq (pq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range pq) :
    BitCodec.encode (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q') =
      BitCodec.encode (⟨.inl pq, a⟩ : Σ q' : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q') := rfl
omit [BitCodec G₁.Domain] in
theorem r1_sigma_inr_eq (g1q : G₁.Domain) (ans₁ : G₁.Range g1q) :
    BitCodec.encode (⟨.inr g1q, ans₁⟩ : Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q') =
      true :: BitCodec.encode (⟨g1q, ans₁⟩ : Σ q' : G₁.Domain, G₁.Range q') := rfl
@[expose] def FlatCliDoneValid (Q_P2_tot : ℕ)
    (InvDone : ℕ → ℕ → ℕ → RAMSnapshot r₂ → Prop) (snap₂ : RAMSnapshot r₂) (tR2 qP2 wP2 : ℕ) : Prop :=
  qP2 ≤ Q_P2_tot ∧ InvDone tR2 qP2 wP2 snap₂
abbrev FlatCliPausedInitValidAt (w r1Sz : ℕ) (counts0 : Fin K₀ → ℕ) (R₁ : OracleRAMTransducer)
    (qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 : ℕ) (ansG1 : G₁.Domain → ℕ)
    (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ) (qG_init : ℕ) (g1KindInit : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (Q_P2_tot : ℕ)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (g1q : G₁.Domain) (snap₂ : RAMSnapshot R₂.r) (c_R1 : RAMCfg R₁.r) (fuelR1 : ℕ)
    (ptr1 len1 outR1 outLen1 : Fin R₁.r) (rem₁ : Fin K₁ → ℕ) (tR1 qP1 qG1 wP1 tR2 qP2 wP2 : ℕ) : Prop :=
  c_R1.time ≤ T_R1_tot ∧ qP1 ≤ Q_P1_tot ∧ qG1 ≤ Q_G1_tot ∧ wP1 ≤ W_P1_tot ∧
  qP2 ≤ Q_P2_tot ∧ tR1 = T_R1_tot - c_R1.time ∧ InvPaused g1q rem₁ tR2 qP2 wP2 snap₂ ∧
  ∃ qP_u qG_u wP_u, qP_u + qP1 = Q_P1_tot ∧ qG_u + 1 + qG1 = Q_G1_tot ∧ wP_u + wP1 = W_P1_tot ∧
    FlatCliPausedR1OKAt (Pt := Pt) (ℓ := ℓ) G₁ w R₁.tInit r1Sz R₁.initP ansG1 n_1 kindOf1
      g1KindInit qG_init g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u counts1 rem₁
      (fun _ snap₁ tU qP qG wP =>
        tU ≤ T_R1_tot ∧ qP ≤ Q_P1_tot ∧ qG ≤ Q_G1_tot ∧ qG ≤ qG_init ∧ wP ≤ W_P1_tot ∧
        ∀ rem₁', RemDecN g1KindInit qG counts1 rem₁' →
          InvR1 qFuelA counts0 (T_R1_tot - tU) (Q_P1_tot - qP) (Q_G1_tot - qG) (W_P1_tot - wP) rem₁' snap₁)
abbrev flatCliPausedTailAt (w T₁ r1Sz Q_P1_tot n_1 : ℕ) (p₁ : RAMProgram r₁)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (qG_max : ℕ) (g1KindOK : Fin K₁ → Prop)
    (g1q : G₁.Domain) (c_R1 : RAMCfg r₁) (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin r₁)
    (rem₁ : Fin K₁ → ℕ) (tR1 qP1 qG1 wP1 : ℕ)
    (mkPost : ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → List Bool → RAMSnapshot r₁ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ tR1_0 qP1_0 qG1_0 wP1_0 qP_u qG_u wP_u, ∃ rem₁_0 : Fin K₁ → ℕ,
    c_R1.time ≤ tR1_0 ∧ tR1 = tR1_0 - c_R1.time ∧ qP_u + qP1 = qP1_0 ∧ qP1_0 ≤ Q_P1_tot ∧
    qG_u + 1 + qG1 = qG1_0 ∧ wP_u + wP1 = wP1_0 ∧
    FlatCliPausedR1OKAt (Pt := Pt) (ℓ := ℓ) G₁ w T₁ r1Sz p₁ ansG1 n_1 kindOf1
      g1KindOK qG_max g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_0 rem₁
      (mkPost tR1_0 qP1_0 qG1_0 wP1_0 rem₁_0)
abbrev FlatCliPausedHandleValidAt (w advLim r1Sz T_A Q_A Sp_A n_A : ℕ) (ans_A : G₀.Domain → ℕ)
    (p_A : RAMProgram r_A) (kindOf0 : G₀.Domain → Fin K₀) (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (Q_P1_tot n_1 : ℕ) (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁)
    (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (Q_P2_tot : ℕ)
    (InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (g1q : G₁.Domain) (snap₂ : RAMSnapshot R₂.r) (c_R1 : RAMCfg R₁.r) (fuelR1 : ℕ)
    (ptr1 len1 outR1 outLen1 : Fin R₁.r) (g0q : G₀.Domain) (c_A : RAMCfg r_A)
    (fuelA qFuelA_rem : ℕ) (ptr0 len0 outR0 outLen0 : Fin r_A)
    (rem₀ : Fin K₀ → ℕ) (rem₁ : Fin K₁ → ℕ) (tR1 qP1 qG1 wP1 tR2 qP2 wP2 : ℕ) : Prop :=
  qP1 ≤ Q_P1_tot ∧ qP2 ≤ Q_P2_tot ∧ InvPaused g1q rem₁ tR2 qP2 wP2 snap₂ ∧
  FlatModelPausedAdvOKAt G₀ w T_A Q_A Sp_A n_A ans_A advLim p_A kindOf0 g0q c_A fuelA
    ptr0 len0 outR0 outLen0 rem₀ ∧
  flatCliPausedTailAt (Pt := Pt) (ℓ := ℓ) w (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) r1Sz
    Q_P1_tot n_1 R₁.handleP ansG1 kindOf1 (qG_step g0q) (g1KindStep g0q) g1q c_R1 fuelR1
    ptr1 len1 outR1 outLen1 rem₁ tR1 qP1 qG1 wP1
    (fun tR1_0 qP1_0 qG1_0 wP1_0 rem₁_0 outBits snap₁' tU qP qG wP =>
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_step g0q ∧ wP ≤ wP1_0 ∧
      outBits.length ≤ ans_A g0q ∧
      BitCodec.encode (⟨g0q, ws₁.game.decR g0q outBits⟩ : Σ q', G₀.Range q') =
        BitCodec.encode g0q ++ outBits ∧
      ∀ rem₁', RemDecN (g1KindStep g0q) qG rem₁_0 rem₁' →
        InvR1 qFuelA_rem rem₀ (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - qG) (wP1_0 - wP) rem₁' snap₁')
abbrev FlatCliPausedFinValidAt (w r1Sz : ℕ) (R₁ : OracleRAMTransducer) (Q_P1_tot n_1 : ℕ)
    (ansG1 : G₁.Domain → ℕ) (kindOf1 : G₁.Domain → Fin K₁) (qG_fin : ℕ) (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (Q_P2_tot : ℕ)
    (InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop)
    (g1q : G₁.Domain) (snap₂ : RAMSnapshot R₂.r) (c_R1 : RAMCfg R₁.r) (fuelR1 : ℕ)
    (ptr1 len1 outR1 outLen1 : Fin R₁.r) (rem₁ : Fin K₁ → ℕ) (tR1 qP1 qG1 wP1 tR2 qP2 wP2 : ℕ) : Prop :=
  qP1 ≤ Q_P1_tot ∧ qP2 ≤ Q_P2_tot ∧ InvPaused g1q rem₁ tR2 qP2 wP2 snap₂ ∧
  flatCliPausedTailAt (Pt := Pt) (ℓ := ℓ) w R₁.tFin r1Sz Q_P1_tot n_1 R₁.finishP ansG1 kindOf1
    qG_fin g1KindFin g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 rem₁ tR1 qP1 qG1 wP1
    (fun tR1_0 qP1_0 qG1_0 wP1_0 _ outBits _ tU qP qG wP =>
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_fin ∧ wP ≤ wP1_0 ∧
      ∃ y rem, BitCodec.decode (α := Bool) outBits = some (y, rem))
@[expose] def flatCliPausedR1Base (w slotWords n_1 : ℕ) (r1InHi3 : Bool) (p₁ : RAMProgram r₁)
    (T₁ : ℕ) (hr₁ : r₁ ≤ 256) (hr₂ : r₂ ≤ 256) (phVal : ℕ) (g1q : G₁.Domain)
    (snap₂ : RAMSnapshot r₂) (c_R1 : RAMCfg r₁) (ptr1 len1 outR1 outLen1 : Fin r₁) (k1 : ℕ)
    (mem : ℕ → ℕ) (regsA : Fin (flatRShift + r_A) → ℕ) : Prop :=
  let r1Base := flatCliR1Base w slotWords r1InHi3; let r1Sz := flatCliR1Sz w slotWords r1InHi3
  let getCtrl (c : ℕ) (hc : c < 32) := regsA ⟨512 + c, by unfold flatRShift; omega⟩
  getCtrl 2 (by decide) = 1 ∧ getCtrl 16 (by decide) = phVal ∧
  (∀ i : Fin r₂, regsA ⟨256 + i.val, by unfold flatRShift; omega⟩ = snap₂.data.regs i) ∧
  (∀ u < bankSz w, mem (2 * bankSz w + u) = snap₂.data.mem u) ∧
  (∀ i : Fin r₁, regsA ⟨i.val, by unfold flatRShift; omega⟩ = c_R1.data.regs i) ∧
  (∀ u < r1Sz, mem (r1Base + u) = c_R1.data.mem u) ∧
  c_R1.data.regs outR1 < r1Sz ∧ getCtrl 13 (by decide) = r1Base + c_R1.data.regs outR1 ∧
  getCtrl 14 (by decide) = k1 ∧ getCtrl 15 (by decide) = c_R1.data.regs len1 ∧
  unpackWords w mem (flatSlot w slotWords 2) (c_R1.data.regs len1) = true :: BitCodec.encode g1q ∧
  RAMDataFits w snap₂.data ∧ RAMDataFits w c_R1.data ∧
  (∃ hk1 : k1 < (advQuerySitesAux 0 p₁).length,
    (advQuerySitesAux 0 p₁)[k1] = (c_R1.pc, ptr1, len1, outR1, outLen1)) ∧
  p₁[c_R1.pc]? = some (.query ptr1 len1 outR1 outLen1) ∧
  c_R1.data.regs len1 = (BitCodec.encode g1q).length + 1 ∧ (BitCodec.encode g1q).length ≤ n_1 ∧
  c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) ≤ T₁ ∧ c_R1.queries + 1 ≤ T₁ ∧
  Fits w (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) ∧
  (∀ x ∈ Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)),
    x < r1Sz)
private theorem flatSlot_unpack_pres {w slotWords s n m : ℕ} (G_geom : BankGeom w slotWords)
    (hs : s + 1 ≤ 32) (hLe : n ≤ m) (hSlot : wordsFor w m ≤ slotWords) {m₁ m₂ : ℕ → ℕ}
    (hB4 : ∀ a < 4 * bankSz w, m₂ a = m₁ a) :
    unpackWords w m₂ (flatSlot w slotWords s) n = unpackWords w m₁ (flatSlot w slotWords s) n :=
  unpackWords_congr w (flatSlot w slotWords s) n fun _ hj => by
    have := flatSlot_end_le_four_bank G_geom hs; have := (wordsFor_mono w hLe).trans hSlot
    exact hB4 _ (by omega)
omit [BitCodec (Σ q : G₁.Domain, G₁.Range q)] in
theorem flatCliPausedR1Base_pres {n_1 nAns_1 T₁ phVal k1 : ℕ} {r1InHi3 : Bool}
    (G_geom : BankGeom w slotWords) (hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords)
    {p₁ : RAMProgram r₁} {hr₁ : r₁ ≤ 256} {hr₂ : r₂ ≤ 256} {g1q : G₁.Domain}
    {snap₂ : RAMSnapshot r₂} {c_R1 : RAMCfg r₁} {ptr1 len1 outR1 outLen1 : Fin r₁}
    {m₁ m₂ : ℕ → ℕ} {regsA : Fin (flatRShift + r_A) → ℕ}
    (hB4 : ∀ a < 4 * bankSz w, m₂ a = m₁ a)
    (h : flatCliPausedR1Base w slotWords n_1 r1InHi3 p₁ T₁ hr₁ hr₂ phVal g1q snap₂ c_R1
      ptr1 len1 outR1 outLen1 k1 m₁ regsA) :
    flatCliPausedR1Base w slotWords n_1 r1InHi3 p₁ T₁ hr₁ hr₂ phVal g1q snap₂ c_R1
      ptr1 len1 outR1 outLen1 k1 m₂ regsA := by
  have hR1End := flatCliR1End_le_four G_geom r1InHi3
  rcases h with ⟨hP, hPh, hR2, hM2, hR1, hM1, hOutLt, hSO, hSR, hSL, hUnp, hF2, hF1,
    hSite, hpQ, hLenEq, hLenLe, hPreT, hQLe, hFitQ, hIcoQ⟩
  exact ⟨hP, hPh, hR2, fun u hu => (hB4 _ (by omega)).trans (hM2 u hu),
    hR1, fun u hu => (hB4 _ (by omega)).trans (hM1 u hu), hOutLt, hSO, hSR, hSL,
    (flatSlot_unpack_pres G_geom (by decide) (by omega) hSlotG1 hB4).trans hUnp,
    hF2, hF1, hSite, hpQ, hLenEq, hLenLe, hPreT, hQLe, hFitQ, hIcoQ⟩
structure FlatCliPauseCost (K₁ : ℕ) where
  rem₁ : Fin K₁ → ℕ
  (tR1 qP1 qG1 wP1 tR2 qP2 wP2 : ℕ)

section FlatCliSpecMethods
variable
  {T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1
    qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess nAns_sess : ℕ}
  {ans_A : G₀.Domain → ℕ} {ansG1 : G₁.Domain → ℕ}
  {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
  {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
  {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
  {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
  {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
  {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
  {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
  {g1KindFin : Fin K₁ → Prop} {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
  {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
    Unit PrefixCtx Bool Unit Bool Bool}
  {dfltCtx : PrefixCtx} {flip : Bool}
  {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
  {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop} {r1InHi3 : Bool}
local notation "SpecT" =>
  FlatCliSpecAt G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
    T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
    qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
    Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
    InvPost InvFin r1InHi3
local notation "remTm" cb:max a1:max a2:max a3:max a4:max a5:max a6:max a7:max a8:max a9:max =>
  flatCliRemTime w cb n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
    a1 a2 a3 a4 a5 a6 Q_G2_tot a7 a8 a9
local notation "VInit" g:max s:max c:max f:max p1:max l1:max o1:max ol1:max r1:max t1:max qp1:max qg1:max wp1:max t2:max qp2:max wp2:max =>
  FlatCliPausedInitValidAt (Pt := Pt) (ℓ := ℓ) w (flatCliR1Sz w slotWords r1InHi3) counts0 R₁ qFuelA
    T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit R₂ Q_P2_tot
    InvR1 InvPaused g s c f p1 l1 o1 ol1 r1 t1 qp1 qg1 wp1 t2 qp2 wp2
local notation "VHnd" g:max s:max c:max f:max p1:max l1:max o1:max ol1:max g0:max ca:max fa:max qfa:max p0:max l0:max o0:max ol0:max r0:max r1:max t1:max qp1:max qg1:max wp1:max t2:max qp2:max wp2:max =>
  FlatCliPausedHandleValidAt (Pt := Pt) (ℓ := ℓ) w (flatCliAdvLim w r1InHi3)
    (flatCliR1Sz w slotWords r1InHi3) T_A Q_A Sp_A n_A ans_A p_A kindOf0 R₁ ws₁ Q_P1_tot
    n_1 ansG1 kindOf1 qG_step g1KindStep R₂ Q_P2_tot InvR1 InvPaused
    g s c f p1 l1 o1 ol1 g0 ca fa qfa p0 l0 o0 ol0 r0 r1 t1 qp1 qg1 wp1 t2 qp2 wp2
local notation "VFin" g:max s:max c:max f:max p1:max l1:max o1:max ol1:max r1:max t1:max qp1:max qg1:max wp1:max t2:max qp2:max wp2:max =>
  FlatCliPausedFinValidAt (Pt := Pt) (ℓ := ℓ) w (flatCliR1Sz w slotWords r1InHi3) R₁ Q_P1_tot n_1
    ansG1 kindOf1 qG_fin g1KindFin R₂ Q_P2_tot InvPaused g s c f p1 l1 o1 ol1 r1 t1 qp1 qg1 wp1 t2 qp2 wp2

noncomputable abbrev flatCliOptCost {α : Type} (V : α → Prop) (cost : α → ℕ) (ovh : ℕ) : ℕ :=
  open Classical in if h : ∃ c, ∃ x, V x ∧ cost x ≤ c then Nat.find h + ovh else ovh

theorem flatCliOptCost_le {α : Type} {V : α → Prop} {cost : α → ℕ} {ovh : ℕ} {x : α} (hV : V x) :
    flatCliOptCost V cost ovh ≤ cost x + ovh := by
  classical
  have hEx : ∃ c, ∃ y, V y ∧ cost y ≤ c := ⟨cost x, x, hV, le_rfl⟩
  dsimp only [flatCliOptCost]; simp only [hEx, ↓reduceDIte]
  exact Nat.add_le_add_right (Nat.find_min' hEx ⟨x, hV, le_rfl⟩) ovh

theorem flatCliOptCost_spec {α : Type} {V : α → Prop} {cost : α → ℕ} {ovh m : ℕ}
    (hEq : m = flatCliOptCost V cost ovh) (hEx0 : ∃ x, V x) : ∃ x, V x ∧ cost x + ovh ≤ m := by
  classical
  have hEx : ∃ c, ∃ y, V y ∧ cost y ≤ c := let ⟨x, hx⟩ := hEx0; ⟨cost x, x, hx, le_rfl⟩
  obtain ⟨x, hx, hc⟩ := Nat.find_spec hEx
  exact ⟨x, hx, by rw [hEq]; dsimp only [flatCliOptCost]; simp only [hEx, ↓reduceDIte]; omega⟩

private theorem flatCliOptCost_mono {α : Type} {V : α → Prop} {c₁ c₂ : α → ℕ} {ovh : ℕ}
    (h : ∀ x, c₁ x ≤ c₂ x) : flatCliOptCost V c₁ ovh ≤ flatCliOptCost V c₂ ovh := by
  classical
  dsimp only [flatCliOptCost]
  split_ifs with h₁ h₂ h₃
  · obtain ⟨x, hx, hc⟩ := Nat.find_spec h₂
    exact Nat.add_le_add_right (Nat.find_min' h₁ ⟨x, hx, (h x).trans hc⟩) ovh
  · obtain ⟨_, x, hx, _⟩ := h₁; exact absurd ⟨c₂ x, x, hx, le_rfl⟩ h₂
  · obtain ⟨_, x, hx, _⟩ := h₃; exact absurd ⟨c₁ x, x, hx, le_rfl⟩ h₁
  · exact le_rfl

@[expose] noncomputable def FlatCliSpecAt.minCost (_S : SpecT) (callerBase : ℕ)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) : ℕ :=
  let ovh := flatCliResumeOverhead n_1 nAns_1 R₁ + 200
  let pCost (tA qA : ℕ) (p : FlatCliPauseCost K₁) :=
    remTm callerBase p.tR1 p.qP1 p.qG1 p.wP1 p.tR2 p.qP2 p.wP2 tA qA
  match o.2 with
  | .done _ snap₂ => flatCliOptCost
      (fun p : ℕ × ℕ × ℕ => FlatCliDoneValid Q_P2_tot InvDone snap₂ p.1 p.2.1 p.2.2)
      (fun p => remTm callerBase 0 0 0 0 p.1 p.2.1 p.2.2 0 0) 100
  | .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ => flatCliOptCost
      (fun p : FlatCliPauseCost K₁ =>
        VInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 p.rem₁ p.tR1 p.qP1 p.qG1 p.wP1 p.tR2 p.qP2 p.wP2)
      (pCost T_A Q_A) ovh
  | .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ g0q c_A fuelA qFuelA_rem
      ptr0 len0 outR0 outLen0 _ => flatCliOptCost
      (fun p : (Fin K₀ → ℕ) × FlatCliPauseCost K₁ =>
        VHnd g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
          ptr0 len0 outR0 outLen0 p.1 p.2.rem₁ p.2.tR1 p.2.qP1 p.2.qG1 p.2.wP1 p.2.tR2 p.2.qP2 p.2.wP2)
      (fun p => pCost (T_A - c_A.time) (Q_A - c_A.queries) p.2) ovh
  | .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 _ _ => flatCliOptCost
      (fun p : FlatCliPauseCost K₁ =>
        VFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 p.rem₁ p.tR1 p.qP1 p.qG1 p.wP1 p.tR2 p.qP2 p.wP2)
      (pCost 0 0) ovh
  | .aborted => 20

theorem FlatCliSpecAt.minCost_mono_cb (S : SpecT) {c₁ c₂ : ℕ}
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) (h : c₁ ≤ c₂) : S.minCost c₁ o ≤ S.minCost c₂ o := by
  have hR (t1 qp1 qg1 wp1 t2 qp2 wp2 tA qA : ℕ) :
      remTm c₁ t1 qp1 qg1 wp1 t2 qp2 wp2 tA qA ≤ remTm c₂ t1 qp1 qg1 wp1 t2 qp2 wp2 tA qA := by
    unfold flatCliRemTime flatCliPrimStepCost1 flatCliPrimStepCost2
    have h1 := Nat.mul_le_mul_right qp1 (show 110 + 2 * c₁ + 2 * flatCliDispR1 R₁ ≤
      110 + 2 * c₂ + 2 * flatCliDispR1 R₁ by omega)
    have h2 := Nat.mul_le_mul_right qp2 (show 115 + 2 * c₁ + 2 * flatCliDispR2 R₂ ≤
      115 + 2 * c₂ + 2 * flatCliDispR2 R₂ by omega)
    omega
  unfold FlatCliSpecAt.minCost
  cases o.2 with
  | aborted => exact le_rfl
  | done _ _ | pausedInit _ _ _ _ _ _ _ _ _ | pausedHandle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | pausedFin _ _ _ _ _ _ _ _ _ _ => exact flatCliOptCost_mono fun _ => hR _ _ _ _ _ _ _ _ _

@[expose] def FlatCliSpecAt.baseInitP0 (_S : SpecT) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
    (mem : ℕ → ℕ) (regsA : Fin (flatRShift + r_A) → ℕ) : Prop :=
  let advLim := flatCliAdvLim w r1InHi3; let r1Base := flatCliR1Base w slotWords r1InHi3
  let getCtrl (c : ℕ) (hc : c < 32) := regsA ⟨512 + c, by unfold flatRShift; omega⟩
  getCtrl 5 (by decide) = r1Base ∧ getCtrl 6 (by decide) = 2 * bankSz w ∧
  getCtrl 9 (by decide) = qFuel₂ ∧
  match o.2 with
  | .done b₂ snap₂ =>
      getCtrl 2 (by decide) = 0 ∧ getCtrl 3 (by decide) = (if b₂ then 1 else 0) ∧
      (∀ i : Fin R₂.r, regsA ⟨256 + i.val, by unfold flatRShift; omega⟩ = snap₂.data.regs i) ∧
      (∀ u < bankSz w, mem (2 * bankSz w + u) = snap₂.data.mem u) ∧ RAMDataFits w snap₂.data ∧
      (∃ tR2 qP2 wP2, FlatCliDoneValid Q_P2_tot InvDone snap₂ tR2 qP2 wP2)
  | .pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 =>
      getCtrl 7 (by decide) = qFuelA ∧
      (∀ j : Fin r_A, regsA ⟨flatRShift + j.val, by omega⟩ = 0) ∧ (∀ u < advLim, mem u = 0) ∧
      flatCliPausedR1Base w slotWords n_1 r1InHi3 R₁.initP R₁.tInit hr₁ hr₂ 0 g1q snap₂ c_R1
        ptr1 len1 outR1 outLen1 k1 mem regsA ∧
      (∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
        VInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2)
  | .pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
      g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 k0 =>
      getCtrl 7 (by decide) = qFuelA_rem ∧ Fits w qFuelA_rem ∧
      flatCliPausedR1Base w slotWords n_1 r1InHi3 R₁.handleP
        (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) hr₁ hr₂ 1 g1q snap₂ c_R1
        ptr1 len1 outR1 outLen1 k1 mem regsA ∧
      (∀ j : Fin r_A, regsA ⟨flatRShift + j.val, by omega⟩ = c_A.data.regs j) ∧
      (∀ u < advLim, mem u = c_A.data.mem u) ∧
      getCtrl 10 (by decide) = c_A.data.regs outR0 ∧ getCtrl 11 (by decide) = k0 ∧
      getCtrl 12 (by decide) = c_A.data.regs len0 ∧
      unpackWords w mem (flatSlot w slotWords 0) (c_A.data.regs len0) = BitCodec.encode g0q ∧
      RAMDataFits w c_A.data ∧
      (∃ hk0 : k0 < (advQuerySitesAux 0 p_A).length,
        (advQuerySitesAux 0 p_A)[k0] = (c_A.pc, ptr0, len0, outR0, outLen0)) ∧
      p_A[c_A.pc]? = some (.query ptr0 len0 outR0 outLen0) ∧
      c_A.data.regs len0 = (BitCodec.encode g0q).length ∧ (BitCodec.encode g0q).length ≤ n_A ∧
      c_A.time + 1 + wordsFor w (c_A.data.regs len0) ≤ T_A ∧ c_A.queries + 1 ≤ Q_A ∧
      Fits w (c_A.data.regs ptr0 + wordsFor w (c_A.data.regs len0)) ∧
      (∀ x ∈ Finset.Ico (c_A.data.regs ptr0) (c_A.data.regs ptr0 + wordsFor w (c_A.data.regs len0)),
        x < advLim) ∧
      (∃ rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
        VHnd g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 g0q c_A fuelA qFuelA_rem
          ptr0 len0 outR0 outLen0 rem₀ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2)
  | .pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 _ =>
      flatCliPausedR1Base w slotWords n_1 r1InHi3 R₁.finishP R₁.tFin hr₁ hr₂ 2 g1q snap₂ c_R1
        ptr1 len1 outR1 outLen1 k1 mem regsA ∧
      (∃ rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2,
        VFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 rem₁ tR1 qP1 qG1 wP1 tR2 qP2 wP2)
  | .aborted => getCtrl 2 (by decide) = 2

@[expose] def FlatCliSpecAt.initP0 (S : SpecT) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
    (mem : ℕ → ℕ) (regsA : Fin (flatRShift + r_A) → ℕ) : Prop :=
  ctxExtendedInitP0 w slotWords (fun o' => BitCodec.encode o'.1) S.baseInitP0 o mem regsA

theorem FlatCliSpecAt.initP0_pres (S : SpecT) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
    {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin (flatRShift + r_A) → ℕ} (hInit : S.initP0 o m₁ r₁)
    (hMem : ∀ addr, IsSavedMemBelow w slotWords 0 addr → m₂ addr = m₁ addr)
    (hRegs : r₂ = r₁) : S.initP0 o m₂ r₂ := by
  have hAdvLe := flatCliAdvLim_le_two w r1InHi3; rcases hRegs with rfl
  refine ctxExtendedInitP0_pres (fun m₁' m₂' regsA hB4 ⟨hBk1, hBk2, hF2, hBody⟩ =>
    ⟨hBk1, hBk2, hF2, ?_⟩) (by rw [encode_prefixCtx_length]; exact S.hSlot768) m₁ m₂ r₂ hMem hInit
  rcases o with ⟨ctx, mid⟩
  cases mid with
  | done b₂ snap₂ =>
      rcases hBody with ⟨hP, hB, hR2, hM2, hFits, hInv⟩
      exact ⟨hP, hB, hR2, fun u hu => (hB4 _ (by omega)).trans (hM2 u hu), hFits, hInv⟩
  | pausedInit _ _ _ _ _ _ _ _ _ =>
      rcases hBody with ⟨hFA, hAdv0, hM0, hBase1, hVal⟩
      exact ⟨hFA, hAdv0, fun u hu => (hB4 _ (by omega)).trans (hM0 u hu),
        flatCliPausedR1Base_pres G_geom S.hSlotG1 hB4 hBase1, hVal⟩
  | pausedHandle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rcases hBody with ⟨hFA, hFitFA, hBase1, hAdv, hM0, hSO, hSR, hSL, hUnp, hFAd,
        hSite, hpQ, hLenEq, hLenLe, hPreT, hQLe, hFitQ, hIcoQ, hVal⟩
      exact ⟨hFA, hFitFA, flatCliPausedR1Base_pres G_geom S.hSlotG1 hB4 hBase1, hAdv,
        fun u hu => (hB4 _ (by omega)).trans (hM0 u hu), hSO, hSR, hSL,
        (flatSlot_unpack_pres G_geom (by decide) (by omega) S.hSlotQA hB4).trans hUnp,
        hFAd, hSite, hpQ, hLenEq, hLenLe, hPreT, hQLe, hFitQ, hIcoQ, hVal⟩
  | pausedFin _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨flatCliPausedR1Base_pres G_geom S.hSlotG1 hB4 hBody.1, hBody.2⟩
  | aborted => exact hBody

end FlatCliSpecMethods
end CliSpecAndCost

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec
