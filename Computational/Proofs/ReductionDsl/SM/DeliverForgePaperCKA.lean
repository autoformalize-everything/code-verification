/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs
public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Notation

/-!
# Costed `implECDFPaper` Engine Dispatch and `redCKAAuthDFPaperProg` Reduction

Deep-embedded `ReductionDsl` engine dispatcher `implECDFPaper` and `CostedReduction` formulation
`redCKAAuthDFPaperProg` of `DeliverForge.redCKAAuthDFPaper`.-/

public section

set_option linter.unusedSectionVars false

open ReductionDsl OracleSpec OracleComp
open scoped Computational.Proofs.ReductionDsl.Notation

/-! ## Engine dispatch -/

namespace CryptoGames.SM.Engine

open Construction CKA DeliverForge

local macro_rules
  | `(rdsl_pat| .transmit $p:term)  => `(rdsl_pat| .inl (.inl (.inl (.inl $p))))
  | `(rdsl_pat| .challenge $p:term) => `(rdsl_pat| .inl (.inl (.inl (.inr $p))))
  | `(rdsl_pat| .deliver $p:term)   => `(rdsl_pat| .inl (.inl (.inr $p)))
  | `(rdsl_pat| .inject $p:term)    => `(rdsl_pat| .inl (.inr $p))
  | `(rdsl_pat| .corrupt $p:term)   => `(rdsl_pat| .inr $p)

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "rrTy" => ckaRrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "SMQ" => ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
local notation "SMR" => ckaSMR KC Γ CCoins T I KR RSt K SS RS M E
local notation "SMQDF" => ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E
local notation "SMRDF" => ckaSMRDF KC Γ CCoins T I KR RSt K SS RS M E
local notation "SMCodec" => ckaSMCodec KC Γ CCoins T I KR RSt K SS RS M E
local notation "SMCodecDF" => ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E
local macro "vpT'" a:term:max b:term:max c:term:max d:term:max : term =>
  `(@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E $a $b $c $d)
local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)
local notation "opO" => Expr.op (O := OO)
local macro "esT'" a:term:max b:term:max c:term:max d:term:max h:term:max : term =>
  `(esTy (vpT' $a $b $c $d) $h)

/-- Costed `SM.GameState.corrAllowedPaper` expression with list-scan bound `L`. -/
@[expose] def cCorrAllowedPaperE
    {O' : Ops S} {vpT : Ty S} {Γ'} (L : ℕ) (s : Expr O' Γ' (cGsTy vpT))
    (p : Expr O' Γ' .bool) : Expr O' Γ' .bool :=
  rdslExpr =>
    letE (s, p) fun (s0, p0) =>
      !(anyB L (cGsChall s0) fun pos => boolEq (posSender pos) (otherE p0))

theorem cCorrAllowedPaperE_eval {O' : Ops S} {vpT : Ty S} {VPt : Type}
    (vpEncFn : VPt → vpT.denote) {Γ'} (L : ℕ) (s : Expr O' Γ' (cGsTy vpT))
    (p : Expr O' Γ' .bool) (ρ : Env Γ') (st : GameState VPt M (Header T × E)) (P : Party)
    (hChall : st.chall.length ≤ L)
    (hs : s.eval ρ = cGsEnc (vpT := vpT) vpEncFn st) (hp : p.eval ρ = partyEnc P) :
    (cCorrAllowedPaperE L s p).eval ρ = st.corrAllowedPaper P := by
  unfold cCorrAllowedPaperE GameState.corrAllowedPaper
  rw [letE_eval,
    show (Expr.pair s p).eval ρ = (cGsEnc (vpT := vpT) vpEncFn st, partyEnc P) by simp [Expr.eval, hs, hp]]
  have htCh : (st.chall.map posEnc).take L = st.chall.map posEnc :=
    List.take_of_length_le (by simpa using hChall)
  have hCh0 : (cGsChall (.fst (Expr.v0 (O := O')))).eval
      (Env.cons (t := .prod (cGsTy vpT) .bool) (cGsEnc (vpT := vpT) vpEncFn st, partyEnc P) ρ) =
      st.chall.map posEnc := rfl
  simp only [Expr.eval, hCh0, htCh]; congr 1; rw [any_map_eq]; congr 1; funext pos
  simp [posSender, otherE, posEnc, ← partyEnc_other, partyEnc_beq, Expr.eval, Expr.v0, Expr.v1]

@[expose] def corrECPaper
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty S}
    (hk : HooksC OO I' γvT svT ssvT rsvT hsT) (L : ℕ) (π : Policy)
    {Γ'} (es : Ex Γ' (esT' γvT svT ssvT rsvT hsT)) (p : Ex Γ' .bool) :
    Comp OO I' Γ' (.prod (.opt psTy) (esT' γvT svT ssvT rsvT hsT)) :=
  rdsl do
    (es0, p0) ← return (es, p)
    let s0 := esG es0
    let refuse := orE (esAbort es0) (orE (cGsWin s0) (!(cCorrAllowedPaperE L s0 p0)))
    if refuse then
      return (none, es0)
    else
      let s1 := cAfterCorrE L s0 p0
      if orE (leakDoomE L π s0 s1) (corrDoomE π s0 p0) then
        return (none, esSetAbort es0 true)
      else
        (optSt, h') ← hk.reveal (esH es0) s0 p0 (pGet (cGsSt s0) p0)
        match optSt with
        | none => return (none, esMk s0 h' true)
        | some st => return (some st, esMk s1 h' (esAbort es0))

@[expose] def implECPaper
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty S}
    (hk : HooksC OO I' γvT svT ssvT rsvT hsT) (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OO)
    (π : Policy) {Γ'} (es : Ex Γ' (esT' γvT svT ssvT rsvT hsT)) (q : Ex Γ' SMQ) :
    Comp OO I' Γ' (.prod SMR (esT' γvT svT ssvT rsvT hsT)) :=
  rdsl do
    (es0, q0) ← return (es, q)
    match q0 with
    | .transmit arg =>
      (r, es') ← transmitEC hk L Δ qep π es0 arg
      return (.inl (.inl (.inl (.inl r))), es')
    | .challenge arg =>
      (r, es') ← challEC hk L Δ qep cfg π es0 arg
      return (.inl (.inl (.inl (.inr r))), es')
    | .deliver arg =>
      (r, es') ← deliverEC hk L maxSkip cfg es0 arg
      return (.inl (.inl (.inr r)), es')
    | .inject arg =>
      (r, es') ← injectEC hk L Δ qep cfg es0 arg
      return (.inl (.inr r), es')
    | .corrupt arg =>
      (r, es') ← corrECPaper hk L π es0 arg
      return (.inr r, es')

/-- Six-oracle costed engine dispatcher for `DeliverForge.implEDFPaper`. -/
@[expose] def implECDFPaper
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty S}
    (hk : HooksC OO I' γvT svT ssvT rsvT hsT) (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OO)
    (π : Policy) {Γ'} (es : Ex Γ' (esT' γvT svT ssvT rsvT hsT)) (q : Ex Γ' SMQDF) :
    Comp OO I' Γ' (.prod SMRDF (esT' γvT svT ssvT rsvT hsT)) :=
  rdsl do
    (es0, q0) ← return (es, q)
    match q0 with
    | .inl qBase =>
      (r, es') ← implECPaper hk L Δ qep maxSkip cfg π es0 qBase
      return (.inl r, es')
    | .inr qDf =>
      (r, es') ← deliverForgeEC hk L Δ qep cfg es0 qDf
      return (.inr r, es')

section PaperEval

variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) (unifSpec + TSpec)}
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)} {HS : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]

local notation "ESv" =>
  EState (VP γvT.denote T svT.denote ssvT.denote rsvT.denote) M (Header T × E) HS
local notation "ET" => esT' γvT svT ssvT rsvT hsT

private theorem corrECPaper_eval (hsEncFn : HS → hsT.denote) (HBounded : HS → Prop)
    {HBoundedPost : HS → Prop} {VROk : rsvT.denote → Prop}
    (hkC : HooksC OO I' γvT svT ssvT rsvT hsT)
    (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γvT.denote svT.denote ssvT.denote rsvT.denote)
    (hHk : HooksCAgrees hsEncFn HBounded (HBoundedPost := HBoundedPost) (VROk := VROk) hkC hk)
    (L : ℕ) (π : Policy) {Γ'} (esE : Ex Γ' ET) (pE : Ex Γ' .bool) (ρ : Env Γ') (es : ESv) (P : Party)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hes : esE.eval ρ = esEnc vpTblEnc hsEncFn es) (hp : pE.eval ρ = partyEnc P) :
    (corrECPaper hkC L π esE pE).eval ρ =
      Prod.map (Option.map ckaPsEnc) (esEnc vpTblEnc hsEncFn) <$> (corrEPaper hk π P).run es := by
  unfold corrECPaper corrEPaper
  rw [eval_bind_ret, show (Expr.pair esE pE).eval ρ = (esEnc vpTblEnc hsEncFn es, partyEnc P) by simp [Expr.eval, hes, hp]]
  set ρ₁ := Env.cons (t := .prod ET .bool) (esEnc vpTblEnc hsEncFn es, partyEnc P) ρ
  have hCorrOk := cCorrAllowedPaperE_eval vpTblEnc (O' := OO) L (esG (.fst .v0)) (.snd .v0) ρ₁ es.g P
    hBound.chall_le rfl rfl
  rw [eval_ite, show (orE (esAbort (.fst (Expr.v0 (O := OO))))
      (orE (cGsWin (esG (.fst .v0))) (.not (cCorrAllowedPaperE L (esG (.fst .v0)) (.snd .v0))))).eval ρ₁ =
      (es.abort || es.g.win || !(es.g.corrAllowedPaper P)) by
    simp only [orE_eval, not_eval, hCorrOk]
    simp [ρ₁, esAbort, cGsWin, esG, esEnc, cGsEnc, Expr.eval, Expr.v0, Bool.or_assoc],
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases href : (es.abort || es.g.win || !(es.g.corrAllowedPaper P))
  · simp [ρ₁, href, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [href, Bool.false_eq_true, ↓reduceIte]
    exact corrEC_body_eval hsEncFn HBounded hkC hk hHk L π ρ es P hHB hBound

private theorem rdec_implECPaper_eval (hDefaultE : defaultE = default)
    (hsEncFn : HS → hsT.denote) (HBounded : HS → Prop) {HBoundedPost : HS → Prop}
    {VROk : rsvT.denote → Prop} (hkC : HooksC OO I' γvT svT ssvT rsvT hsT)
    (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γvT.denote svT.denote ssvT.denote rsvT.denote)
    (hHk : HooksCAgrees hsEncFn HBounded (HBoundedPost := HBoundedPost) (VROk := VROk) hkC hk)
    (L Δ qep maxSkip : ℕ) (cfgC : ConfigEC OO) (cfg : Config M) (hCfg : ConfigECAgrees cfgC cfg)
    (heqT : eqT = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·)) (π : Policy) {Γ'}
    (esE : Ex Γ' ET) (qE : Ex Γ' SMQ) (ρ : Env Γ') (es : ESv)
    (q : (SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ P t v, (es.g.st P).vR t = some v → VROk v)
    (hes : esE.eval ρ = esEnc vpTblEnc hsEncFn es) (hq : qE.eval ρ = (SMCodec).qenc q) :
    ((fun p => ((SMCodec).rdec q p.1, p.2)) <$> (implECPaper hkC L Δ qep maxSkip cfgC π esE qE).eval ρ) =
      Prod.map id (esEnc vpTblEnc hsEncFn) <$> (implEDFPaper hk Δ qep maxSkip cfg π (.inr (.inl q))).run es := by
  unfold implECPaper implEDFPaper
  rw [eval_bind_ret, show (Expr.pair esE qE).eval ρ = (esEnc vpTblEnc hsEncFn es, (SMCodec).qenc q) by simp [Expr.eval, hes, hq]]
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P <;>
    simp only [ckaSMCodec, Comp.eval, Expr.eval, Expr.v0, Env.get_cons_zero]
  all_goals first
    | rw [transmitEC_eval hDefaultE hsEncFn HBounded hkC hk hHk L Δ qep π _ _ _ es P m r hHB hBound rfl rfl]
    | rw [challEC_eval hDefaultE hsEncFn HBounded hkC hk hHk L Δ qep cfgC cfg hCfg π _ _ _ es P m₀ m₁ r hHB hBound rfl rfl]
    | rw [deliverEC_eval hsEncFn HBounded hkC hk hHk L maxSkip cfgC cfg hCfg heqT heqM heqE _ _ _ es P c hHB hBound (hVR P) rfl rfl]
    | rw [injectEC_eval hsEncFn HBounded hkC hk hHk L Δ qep cfgC cfg hCfg heqT heqE _ _ _ es P c hHB hBound (hVR P) rfl rfl]
    | rw [corrECPaper_eval hsEncFn HBounded hkC hk hHk L π _ _ _ es P hHB hBound rfl rfl]
  all_goals
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    first | rfl | (exact bind_congr fun ⟨res, _⟩ => by rcases res with _ | (_ | _) <;> rfl)

theorem rdecDF_implECDFPaper_eval (hDefaultE : defaultE = default)
    (hsEncFn : HS → hsT.denote) (HBounded : HS → Prop) {HBoundedPost : HS → Prop}
    {VROk : rsvT.denote → Prop} (hkC : HooksC OO I' γvT svT ssvT rsvT hsT)
    (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γvT.denote svT.denote ssvT.denote rsvT.denote)
    (hHk : HooksCAgrees hsEncFn HBounded (HBoundedPost := HBoundedPost) (VROk := VROk) hkC hk)
    (L Δ qep maxSkip : ℕ) (cfgC : ConfigEC OO) (cfg : Config M) (hCfg : ConfigECAgrees cfgC cfg)
    (heqT : eqT = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·)) (π : Policy) {Γ'}
    (esE : Ex Γ' ET) (qE : Ex Γ' SMQDF) (ρ : Env Γ') (es : ESv)
    (q : (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ P t v, (es.g.st P).vR t = some v → VROk v)
    (hes : esE.eval ρ = esEnc vpTblEnc hsEncFn es) (hq : qE.eval ρ = (SMCodecDF).qenc q) :
    ((fun p => ((SMCodecDF).rdec q p.1, p.2)) <$> (implECDFPaper hkC L Δ qep maxSkip cfgC π esE qE).eval ρ) =
      Prod.map id (esEnc vpTblEnc hsEncFn) <$> (implEDFPaper hk Δ qep maxSkip cfg π (.inr q)).run es := by
  unfold implECDFPaper
  rw [eval_bind_ret, show (Expr.pair esE qE).eval ρ = (esEnc vpTblEnc hsEncFn es, (SMCodecDF).qenc q) by simp [Expr.eval, hes, hq]]
  rcases q with q | ⟨P, c, c'⟩
  · simp only [ckaSMCodecDF, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
      Env.get_cons_zero, map_eq_bind_pure_comp, bind_assoc, pure_bind]
    have hSub := rdec_implECPaper_eval hDefaultE hsEncFn HBounded hkC hk hHk L Δ qep maxSkip
      cfgC cfg hCfg heqT heqM heqE π (.fst .v1) .v0
      (Env.cons (t := SMQ) ((SMCodec).qenc q)
        (Env.cons (t := .prod ET SMQDF) (esEnc vpTblEnc hsEncFn es, .inl ((SMCodec).qenc q)) ρ))
      es q hHB hBound hVR rfl rfl
    simp only [map_eq_bind_pure_comp] at hSub; exact hSub
  · simp only [ckaSMCodecDF, implEDFPaper, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero]
    rw [deliverForgeEC_eval hsEncFn HBounded hkC hk hHk L Δ qep cfgC cfg hCfg heqT heqE
      _ _ _ es P c c' hHB hBound (hVR P) rfl rfl]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    exact bind_congr fun ⟨res, _⟩ => by rcases res with _ | (_ | _) <;> rfl

end PaperEval

section PaperSupport

variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {γV σV ssV rsV HS : Type}
local notation "ES'" => EState (VP γV T σV ssV rsV) M (Header T × E) HS

private theorem corrEPaper_support (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
    (π : Policy) (es : ES') (P : Party)
    (Q : GameState (VP γV T σV ssV rsV) M (Header T × E) → Prop)
    (hSame : Q es.g) (hAfter : Q (es.g.afterCorr P)) :
    ∀ res ∈ support ((corrEPaper hk π P).run es), Q res.2.g := by
  intro ⟨out, es'⟩ hmem; unfold corrEPaper abortE at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases href : (es.abort || es.g.win || !(es.g.corrAllowedPaper P))
  · simp only [href, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hSame
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases hdoom : (π.leakDoom es.g (es.g.afterCorr P) || π.corrDoom es.g P)
    · simp only [hdoom, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩; exact hSame
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨revRes, h'⟩, _, hmem⟩ := hmem
      rcases revRes with _ | st <;>
        (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
           support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, rfl⟩)
      · exact hSame
      · exact hAfter

theorem corrEPaper_inv (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
    {L B q : ℕ} (π : Policy) (es : ES') (P : Party) (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((corrEPaper hk π P).run es), SMEngineInv L B q res.2.g :=
  corrEPaper_support hk π es P (SMEngineInv L B q) (hInv.mono (Nat.le_succ q)) (hInv.afterCorr P)

theorem corrEPaper_b_eq (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV) (π : Policy)
    (es : ES') (P : Party) :
    ∀ res ∈ support ((corrEPaper hk π P).run es), res.2.g.b = es.g.b :=
  corrEPaper_support hk π es P (fun g => g.b = es.g.b) rfl rfl

end PaperSupport

section PaperSupportDF

variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {γV σV ssV rsV HS : Type}
local notation "ES'" => EState (VP γV T σV ssV rsV) M (Header T × E) HS

theorem implEDFPaper_inv (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
    {L B q Δ qep maxSkip : ℕ} (cfg : Config M) (π : Policy) (es : ES')
    (t : (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((implEDFPaper hk Δ qep maxSkip cfg π (.inr t)).run es),
      SMEngineInv L B q res.2.g := by
  rcases t with (t4 | P) | arg
  · exact implE_inv hk cfg π es (.inl t4) hInv
  · exact corrEPaper_inv hk π es P hInv
  · exact deliverForgeE_inv hk cfg es arg hInv

theorem implEDFPaper_vrInv {VROkStep : ℕ → rsV → Prop}
    (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV) (hVRHk : HooksVRInv VROkStep hk)
    {L B q Δ qep maxSkip : ℕ} (cfg : Config M) (π : Policy) (es : ES')
    (t : (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hInv : SMEngineInv L B (q + 1) es.g) (hVR : SMVRInv VROkStep B (q + 1) es.g) :
    ∀ res ∈ support ((implEDFPaper hk Δ qep maxSkip cfg π (.inr t)).run es),
      SMVRInv VROkStep B q res.2.g := by
  have hVRQ := SMVRInv.mono (VROkStep := VROkStep) hVRHk.mono (Nat.le_succ q) hVR
  rcases t with (t4 | P) | arg
  · exact implE_vrInv hk hVRHk cfg π es (.inl t4) hInv hVR
  · exact corrEPaper_support hk π es P (SMVRInv VROkStep B q) hVRQ hVRQ
  · exact deliverForgeE_vrInv hk hVRHk cfg es arg hInv hVR

theorem implEDFPaper_b_eq (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
    {Δ qep maxSkip : ℕ} (cfg : Config M) (π : Policy) (es : ES')
    (t : (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain) :
    ∀ res ∈ support ((implEDFPaper hk Δ qep maxSkip cfg π (.inr t)).run es),
      res.2.g.b = es.g.b := by
  rcases t with (t4 | P) | arg
  · exact implE_b_eq hk cfg π es (.inl t4)
  · exact corrEPaper_b_eq hk π es P
  · exact deliverForgeE_b_eq hk cfg es arg

end PaperSupportDF

theorem simulateQ_implECDFPaper_vr_eq {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S} {HS : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hDefaultE : defaultE = default)
    (hU : ∀ n, I'.fwdU n = query (spec := unifSpec + TSpec) (.inl n))
    (hsEncFn : HS → hsT.denote) (HBounded : HS → Prop) {HBoundedPost : HS → Prop}
    {VROkStep : ℕ → rsvT.denote → Prop} (hkC : HooksC OO I' γvT svT ssvT rsvT hsT)
    (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γvT.denote svT.denote ssvT.denote rsvT.denote)
    (L B Δ qep maxSkip : ℕ)
    (hHk : HooksCAgrees hsEncFn HBounded (HBoundedPost := HBoundedPost) (VROk := VROkStep B) hkC hk)
    (hVRHk : HooksVRInv VROkStep hk)
    (cfgC : ConfigEC OO) (cfg : Config M) (hCfg : ConfigECAgrees cfgC cfg)
    (heqT : eqT = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·)) (π : Policy)
    (hHbStep : ∀ (t : (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
      (es : EState (VP γvT.denote T svT.denote ssvT.denote rsvT.denote) M (Header T × E) HS),
      HBounded es.h → SMStateBoundedEngine L es.g →
      ∀ res ∈ support ((implEDFPaper hk Δ qep maxSkip cfg π (.inr t)).run es), HBounded res.2.h) :
    ∀ {α : Type}
      {oa : OracleComp (unifSpec + SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) α}
      {qAdv : ℕ},
      oa.IsQueryBoundP
        (isGameQuery (G := SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) qAdv →
      ∀ (es : EState (VP γvT.denote T svT.denote ssvT.denote rsvT.denote) M (Header T × E) HS),
        HBounded es.h → SMEngineInv L B qAdv es.g → SMVRInv VROkStep B qAdv es.g →
        (simulateQ (handlerImpl (C := SMCodecDF)
            (implECDFPaper hkC L Δ qep maxSkip cfgC π .v0 .v1)) oa).run
          (esEnc vpTblEnc hsEncFn es) =
          (Prod.map id (esEnc vpTblEnc hsEncFn) <$>
            (simulateQ (implEDFPaper hk Δ qep maxSkip cfg π) oa).run es) ∧
        ∀ res ∈ support ((simulateQ (implEDFPaper hk Δ qep maxSkip cfg π) oa).run es),
          HBounded res.2.h ∧ SMEngineInv L B 0 res.2.g ∧ res.2.g.b = es.g.b :=
  simulateQ_smHandler_vr_eq hsEncFn HBounded L B _ _
    (fun n es => by simp [handlerImpl, hU, StateT.run_lift, map_eq_bind_pure_comp])
    (fun n es => by simp [implEDFPaper, coinsE, StateT.run_lift, map_eq_bind_pure_comp])
    (fun m t es hHB hInv hVR => by
      have hVRB : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → VROkStep B v :=
        fun P t₀ v hv => hVRHk.mono (Nat.sub_le B (m + 1)) (hVR P t₀ v hv)
      simp only [handlerImpl, StateT.run_mk,
        ← rdecDF_implECDFPaper_eval hDefaultE hsEncFn HBounded hkC hk hHk L Δ qep maxSkip
          cfgC cfg hCfg heqT heqM heqE π .v0 .v1
          (.cons (esEnc vpTblEnc hsEncFn es) (.cons ((SMCodecDF).qenc t) .nil))
          es t hHB hInv.toBoundedEngine hVRB rfl rfl,
        map_eq_bind_pure_comp, Function.comp_def])
    hHbStep
    (fun _ t es hInv => implEDFPaper_inv hk cfg π es t hInv)
    (fun _ t es hInv hVR => implEDFPaper_vrInv hk hVRHk cfg π es t hInv hVR)
    (fun t es => implEDFPaper_b_eq hk cfg π es t)

section PaperQueries

variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) (unifSpec + TSpec)}
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}

local notation "ET" => esT' γvT svT ssvT rsvT hsT

@[simp] theorem corrECPaper_queries_eq (hk : HooksC OO I' γvT svT ssvT rsvT hsT) (L : ℕ) (π : Policy) {Γ'}
    (es : Ex Γ' ET) (p : Ex Γ' .bool) (fQ : I'.Tag → ℕ) (fS : I'.smp.Samp → ℕ) :
    (corrECPaper hk L π es p).queries fQ fS = (corrEC hk L π es p).queries fQ fS := rfl

@[simp] theorem implECPaper_queries_eq (hk : HooksC OO I' γvT svT ssvT rsvT hsT)
    (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OO) (π : Policy) {Γ'}
    (es : Ex Γ' ET) (q : Ex Γ' SMQ) (fQ : I'.Tag → ℕ) (fS : I'.smp.Samp → ℕ) :
    (implECPaper hk L Δ qep maxSkip cfg π es q).queries fQ fS =
      (implEC hk L Δ qep maxSkip cfg π es q).queries fQ fS := rfl

@[simp] theorem implECDFPaper_queries_eq (hk : HooksC OO I' γvT svT ssvT rsvT hsT)
    (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OO) (π : Policy) {Γ'}
    (es : Ex Γ' ET) (q : Ex Γ' SMQDF) (fQ : I'.Tag → ℕ) (fS : I'.smp.Samp → ℕ) :
    (implECDFPaper hk L Δ qep maxSkip cfg π es q).queries fQ fS =
      (implECDF hk L Δ qep maxSkip cfg π es q).queries fQ fS := rfl

end PaperQueries

end CryptoGames.SM.Engine

namespace CryptoGames.SM.Construction

open Engine Engine.RedPRNG CKA PRFPRNG

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "rrTy" => ckaRrTy KC Γ CCoins T I KR RSt K SS RS M E

/-! ## `redCKAAuthDFPaperProg` reduction -/

section HooksCKACDFPaper

variable
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local macro "withAll" f:ident args:term:max* : term =>
  `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)
local macro "withSmps" f:ident args:term:max* : term =>
  `($f (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)

theorem runCKADFPaper_eq_bind_initCKARaw
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (Δcka qep : ℕ) (mo : Mode) (cfg : Config M) (π : Policy) (b : Bool)
    (A : DeliverForge.SchemeAdversaryDF Γ T RSt SS RS M CCoins E) :
    DeliverForge.engRunDFPaper (hooksCKA cka prng fs Δcka mo) (2 + Δcka) qep fs.maxSkip
      cfg π (initCKA cka prng fs lam mo) {} b A =
      (do
        let es₀ ← initCKARaw cka prng fs lam mo b
        let res ←
          (simulateQ
            (DeliverForge.implEDFPaper (hooksCKA cka prng fs Δcka mo)
              (2 + Δcka) qep fs.maxSkip cfg π)
            A).run es₀
        return some res) := by
  unfold DeliverForge.engRunDFPaper initCKA initCKARaw
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  refine bind_congr fun kr => ?_
  rcases mo.tL with _ | l
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
      bind_map_left]; rfl
  · simp only [StateT.run_pure, pure_bind]; rfl

/-- Costed `DeliverForge.redCKAAuthDFPaper` reduction over `SM.specDF`. -/
@[expose] def redCKAAuthDFPaperProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO II
      (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := ckaEsTy
  init := rdsl [_] do
    es ← initCKAEStateC (raw ⟨true, tL, t⟩) false
    return ((), es)
  handle := rdsl [st, q] do
    implECDFPaper (raw (hooksCKAC B Δcka ⟨true, tL, t⟩)) L (raw (2 + Δcka)) qep maxSkip
      (raw (modeCfgEC OO ⟨true, tL, t⟩)) (raw (⟨true, tL, t⟩ : Mode).policy) st q
  finish := rdsl [st, _] do
    return authOutE L (raw (2 + Δcka)) (raw (⟨true, tL, t⟩ : Mode).policy) st

private theorem ckaVpEnc_eq_vpTblEnc :
    @ckaVpEnc KC Γ CCoins T I KR RSt K SS RS M E =
      vpTblEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (I := I) (KR := KR) (RSt := RSt)
        (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
        (γvT := .opt (.base .γ)) (svT := .base .sig) (ssvT := .base .ss) (rsvT := .base .rs) := rfl

/-- Step-indexed `vR`-invariant evaluation bridge for `redCKAAuthDFPaperProg`. -/
theorem redCKAAuthDFPaperProg_eval_vr
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) {VROkStep : ℕ → RS → Prop}
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive)
    (hPrngInit : prngInit = prng.init) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive)
    (heqT : eqT = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    (hDefaultE : defaultE = default)
    (hSampKR : sampKR = ($ᵗ KR : ProbComp KR)) (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hVRHk : HooksVRInv VROkStep (hooksCKA cka prng fs Δcka ⟨true, tL, t⟩))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : DeliverForge.SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : DeliverForge.MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤ B_q) :
    (withAll redCKAAuthDFPaperProg L B Δcka qep fs.maxSkip tL t).eval (fun _ => A) () =
      DeliverForge.redCKAAuthDFPaper cka prng fs lam Δcka qep tL t A := by
  have hA' : A.IsQueryBoundP
      (isGameQuery (G := SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) qAdv :=
    hA.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [isGameQuery]
  have hHk := (withAll hooksCKAC_agrees_vr cka prng fs B Δcka ⟨true, tL, t⟩ hSend hRecv hPrngUp
    hFsInitS hFsInitR hFsSend hFsRecv heqT hSampCCoins
    (fun k => hVRHk.mono (Nat.zero_le B_q) (hInitR k)) hFsB)
  have hInit := (withAll initCKAEStateC_eval cka prng fs hInitA hInitB hPrngInit hPrngUp hFsInitS
    hFsInitR hSampKR hSampKC ⟨true, tL, t⟩ (Expr.bool (O := OO) false) (Env.cons (t := .unit) () .nil))
  unfold redCKAAuthDFPaperProg CostedReduction.eval CostedReduction.impl
    DeliverForge.redCKAAuthDFPaper DeliverForge.authSimDFPaper
  dsimp only
  rw [eval_bind, hInit, ckaVpEnc_eq_vpTblEnc, runCKADFPaper_eq_bind_initCKARaw]
  simp only [bind_map_left, eval_ret, Expr.eval, Expr.v0, Env.get_cons_zero, bind_assoc, pure_bind]
  refine OracleComp.bind_congr_of_forall_mem_support
    (initCKARaw cka prng fs lam ⟨true, tL, t⟩ false) fun es₀ hes₀ => ?_
  have ⟨hInv₀, _⟩ := initCKARaw_inv cka prng fs lam ⟨true, tL, t⟩ false hqB hB1 hBB es₀ hes₀
  have hVR₀ := initCKARaw_vrInv (B := B_q) (qAdv := qAdv) cka prng fs lam ⟨true, tL, t⟩ false
    (fun k => hVRHk.mono (Nat.zero_le _) (hInitR k)) es₀ hes₀
  have ⟨hSim, hSimInv⟩ := Engine.simulateQ_implECDFPaper_vr_eq hDefaultE (fun _ => rfl) ckaHsEnc
    (fun _ => True) (hooksCKAC B Δcka ⟨true, tL, t⟩) (hooksCKA cka prng fs Δcka ⟨true, tL, t⟩)
    L B_q (2 + Δcka) qep fs.maxSkip hHk hVRHk (modeCfgEC OO ⟨true, tL, t⟩)
    (⟨true, tL, t⟩ : Mode).cfg (modeCfgEC_agrees ⟨true, tL, t⟩) heqT heqM heqE
    (⟨true, tL, t⟩ : Mode).policy (fun _ _ _ _ _ _ => trivial) hA' es₀ trivial hInv₀ hVR₀
  dsimp only [Expr.v0] at hSim; rw [hSim, bind_map_left]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨b', es'⟩ hes' => ?_
  have hBnd' := (hSimInv (b', es') hes').2.1.toBoundedEngine
  have hOut := authOutE_eval vpTblEnc ckaHsEnc (O' := OO) L (2 + Δcka)
    (⟨true, tL, t⟩ : Mode).policy .v0
    (Env.cons (esEnc vpTblEnc ckaHsEnc es') (Env.cons (t := .bool) b' .nil))
    es' hBnd'.leaks_le hBnd'.corrs_le rfl
  dsimp only [Expr.v0] at hOut; simp only [Prod.map_apply, id_eq, hOut]; rfl

@[simp] theorem redCKAAuthDFPaperProg_totalQueries (L B Δcka qep maxSkip : ℕ)
    (tL : Option ℕ) (t q : ℕ) :
    (withAll redCKAAuthDFPaperProg L B Δcka qep maxSkip tL t).totalQueries (fun _ => 1) (fun _ => 0) q = q * 2 := by
  simp [CostedReduction.totalQueries, redCKAAuthDFPaperProg, Engine.implECDFPaper_queries_eq,
    implECDF, implEC, transmitEC, challEC, deliverEC, injectEC, corrEC, deliverForgeEC,
    vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC, hooksCKAC, Comp.queries]

/-! ### Stage-2 `(tL, par)` Bucket `redCKAAuthDFPaperBucketProg` -/

local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)
local notation "opO" => Expr.op (O := OO)

/-- Epoch admissibility predicate for `(tL, par)`-bucket paper authenticity (`Δbucket = 3 + Δcka`,
i.e., `4` at `Δcka = 1` after `B1` + `B2`): `validGuessE Δbucket tL t0` and sender parity `par`. -/
@[expose] def validGuessBucketParPaperE {S' : Sig} {O' : Ops S'} (Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (tE : Expr O' Γ' .nat) : Expr O' Γ' .bool :=
  rdslExpr =>
    validGuessE (raw Δbucket) (optNatLit (raw tL)) tE &&
      (if bool par then senderOfE tE else !(senderOfE tE))

/-- Pure `startRecv` answer expression for the Stage-2 `(tL, par)` bucket paper CKA hooks. -/
@[expose] def ckaStartRecvBucketParPaperAnsE (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Ex Γ' ckaHsTy) (tE : Ex Γ' .nat) (γvE : Ex Γ' (.opt (.base .γ)))
    (σE : Ex Γ' (.base .sig)) (tnE : Ex Γ' (.base .t)) :
    Ex Γ' (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs))))) :=
  rdslExpr =>
    letE (hE, tE, γvE, σE, tnE) fun (h0, t0, γv0, σ0, tn0) =>
      let honest :=
        match tget h0 t0 with
        | none => none
        | some (tCached, ikCached) =>
          if opO CKAOp.eqT (tCached, tn0) then some ikCached else none
      match honest with
      | none =>
        if validGuessBucketParPaperE (raw Δbucket) (raw tL) (raw par) t0 then
          match γv0 with
          | none => none
          | some γ =>
            let kOut := opO CKAOp.ckaReceive (γ, tn0)
            let pOut := opO CKAOp.prngUp (σ0, kOut.2)
            let rs := opO CKAOp.fsInitReceiver pOut.2
            some (some (some kOut.1, pOut.1, rs))
        else some none
      | some ik =>
        let pOut := opO CKAOp.prngUp (σ0, ik)
        let rs := opO CKAOp.fsInitReceiver pOut.2
        let γv' := match γv0 with | none => none | some γ => some (opO CKAOp.ckaReceive (γ, tn0)).1
        some (some (γv', pOut.1, rs))

/-- Costed CKA hooks for the Stage-2 `(tL, par)` bucket (`DeliverForge.hooksCKABucket`). -/
@[expose] def hooksCKABucketParPaperC (B Δcka Δbucket : ℕ) (tL : Option ℕ) (par : Bool) :
    HooksC OO II (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ckaHsTy where
  startSend := ckaStartSendC Δcka ⟨true, tL, 0⟩
  startRecv hE _ctxE _pE tE γvE σE tnE := rdsl do
    return (ckaStartRecvBucketParPaperAnsE Δbucket tL par hE tE γvE σE tnE, hE)
  fsSend := ckaFsSendC
  fsRecv := ckaFsRecvC B
  commit := ckaCommitC Δcka ⟨true, tL, 0⟩
  reveal := ckaRevealC

/-- Costed `ConfigEC` for the Stage-2 `(tL, par)` bucket (`DeliverForge.bucketAuthCfg`). -/
@[expose] def bucketParPaperAuthCfgEC (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) : ConfigEC OO where
  deliverWin := false
  injectFullE {_} t' := validGuessBucketParPaperE Δbucket tL par t'
  challOKE {_} _ := .bool false
  challMsgE {_} _ b m0 m1 := .ite b m1 m0

/-- Generalized Stage-2 `(tL, par)` bucket `redCKAAuthDFPaperBucket` program parameterized by
explicit bucket healing threshold `Δbucket` (`3 + Δcka` = `4` at `Δcka = 1`). -/
@[expose] def redCKAAuthDFPaperBucketProgGen (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool) :
    CostedReduction OO II
      (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := ckaBucketEsTy
  init := rdsl [_] do
    es ← initCKAEStateC (raw ⟨true, tL, 0⟩) false
    return ((), (es, none))
  handle := rdsl [st, q] do
    (es0, winEp0, q0) ← return (st.1, st.2, q)
    match q0 with
    | .inl qBase =>
      match qBase with
      | .inl (.inl (.inl (.inl x))) =>
        (p0, m0, r0) ← return x
        if orE (esAbort es0) (cGsWin (esG es0)) then
          return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
        else
          match cEpMgmtE (raw (2 + Δcka)) (raw qep) (esG es0) p0 (isSomeE r0) with
          | none => return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
          | some s1 =>
            (res, h') ← vSendC (raw (hooksCKABucketParPaperC B Δcka Δbucket tL par))
              (esH es0) s1 p0 (pGet (cGsSt s1) p0) m0 none r0
            match res with
            | none =>
              return (.inl (inl (inl (inl (inl none)))), (esMk (esG es0) h' true, winEp0))
            | some (st', ct) =>
              let recE := ((p0, pGet (cGsEpoch s1) p0, pGet (cGsIdx s1) p0 + 1), m0, ct)
              let g' := cRecordE (raw L) (raw (2 + Δcka)) s1 p0 st' recE false
              return (.inl (inl (inl (inl (inl (some ct))))), (esMk g' h' (esAbort es0), winEp0))
      | .inl (.inl (.inl (.inr _))) =>
        return (.inl (inl (inl (inl (inr none)))), (es0, winEp0))
      | .inl (.inl (.inr x)) =>
        (out, es') ← deliverEC (raw (hooksCKABucketParPaperC B Δcka Δbucket tL par))
          L maxSkip (raw (bucketParPaperAuthCfgEC Δbucket tL par)) es0 x
        return (.inl (inl (inl (inr out))), (es', winEp0))
      | .inl (.inr x) =>
        let wasWin := cGsWin (esG es0)
        (out, es') ← injectEC (raw (hooksCKABucketParPaperC B Δcka Δbucket tL par))
          L (raw (2 + Δcka)) qep (raw (bucketParPaperAuthCfgEC Δbucket tL par)) es0 x
        let winEp' := if !wasWin && cGsWin (esG es') then some x.2.1.1 else winEp0
        return (.inl (inl (inr out)), (es', winEp'))
      | .inr p0 =>
        let s0 := esG es0
        if orE (esAbort es0) (orE (cGsWin s0) (!(cCorrAllowedPaperE (raw L) s0 p0))) then
          return (.inl (inr none), (es0, winEp0))
        else
          let s1 := cAfterCorrE (raw L) s0 p0
          (res, h') ← ckaRevealC (esH es0) s0 p0 (pGet (cGsSt s0) p0)
          match res with
          | none => return (.inl (inr none), (esMk s0 h' true, winEp0))
          | some stOut =>
            return (.inl (inr (some stOut)), (esMk s1 h' (esAbort es0), winEp0))
    | .inr x =>
      let wasWin := cGsWin (esG es0)
      (out, es') ← deliverForgeEC (raw (hooksCKABucketParPaperC B Δcka Δbucket tL par))
        L (raw (2 + Δcka)) qep (raw (bucketParPaperAuthCfgEC Δbucket tL par)) es0 x
      let winEp' := if !wasWin && cGsWin (esG es') then some x.2.2.1.1 else winEp0
      return (.inr out, (es', winEp'))
  finish := rdsl [st, _] do
    (es0, winEp0) ← return (st.1, st.2)
    match winEp0 with
    | none => return false
    | some tWin =>
      return ((!(esAbort es0) && cGsWin (esG es0)) &&
        cAuthOKE (raw L) (raw (2 + Δcka)) (optNatLit (raw tL)) tWin (esG es0))

/-- **Costed Stage-2 `(tL, par)` bucket `redCKAAuthDFPaperBucket` program (`B_cka_u` for paper
authenticity over `SM.specDF`)** at `Δbucket := 3 + Δcka` (`4` when `Δcka = 1`). -/
abbrev redCKAAuthDFPaperBucketProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool) :=
  withAll redCKAAuthDFPaperBucketProgGen L B Δcka (3 + Δcka) qep maxSkip tL par

@[simp] theorem deliverForgeEC_hooksCKABucketParPaperC_queries (L B Δcka Δbucket qep : ℕ)
    (tL : Option ℕ) (par : Bool) {Γ'} (es : Ex Γ' ckaEsTy)
    (arg : Ex Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) :
    (deliverForgeEC (withSmps hooksCKABucketParPaperC B Δcka Δbucket tL par)
      L (2 + Δcka) qep (bucketParPaperAuthCfgEC Δbucket tL par) es arg).queries
      (fun _ => 1) (fun _ => 0) = 2 := by
  simp [deliverForgeEC, vRecvC, vRecvStep1C, commitEC, hooksCKABucketParPaperC, Comp.queries]

@[simp] theorem redCKAAuthDFPaperBucketProgGen_totalQueries (L B Δcka Δbucket qep maxSkip : ℕ)
    (tL : Option ℕ) (par : Bool) (q : ℕ) :
    (withAll redCKAAuthDFPaperBucketProgGen L B Δcka Δbucket qep maxSkip tL par).totalQueries
      (fun _ => 1) (fun _ => 0) q = q * 2 := by
  simp [CostedReduction.totalQueries, redCKAAuthDFPaperBucketProgGen, deliverEC,
    injectEC, deliverForgeEC, vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC,
    hooksCKABucketParPaperC, Comp.queries]

@[simp] theorem redCKAAuthDFPaperBucketProg_totalQueries (L B Δcka qep maxSkip : ℕ)
    (tL : Option ℕ) (par : Bool) (q : ℕ) :
    (withAll redCKAAuthDFPaperBucketProg L B Δcka qep maxSkip tL par).totalQueries
      (fun _ => 1) (fun _ => 0) q = q * 2 :=
  redCKAAuthDFPaperBucketProgGen_totalQueries L B Δcka (3 + Δcka) qep maxSkip tL par q

end HooksCKACDFPaper

end CryptoGames.SM.Construction
