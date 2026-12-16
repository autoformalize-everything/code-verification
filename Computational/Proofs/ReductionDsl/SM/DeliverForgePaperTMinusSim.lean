/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Notation

/-!
# Costed Off-Target Dead-Cell Triviality Handlers

Deep-embedded `ReductionDsl` expressions and handlers `cTrivialB1E`, `injectECB1`, and
`deliverForgeECB1` for `DeliverForge.trivB1`, `DeliverForge.injectEB1`, and
`DeliverForge.deliverForgeEB1`, with evaluation and engine-invariant preservation lemmas.-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ReductionDsl OracleSpec OracleComp
open scoped Computational.Proofs.ReductionDsl.Notation
open CryptoGames CryptoGames.CKA CryptoGames.PRFPRNG CryptoGames.FSAEAD CryptoGames.SM
open CryptoGames.SM.Engine CryptoGames.SM.Engine.RedPRNG CryptoGames.SM.Construction
open CryptoGames.SM.Construction.DeliverForge

namespace CryptoGames.SM.Engine

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "rrTy" => ckaRrTy KC Γ CCoins T I KR RSt K SS RS M E
local macro "vpT'" a:term:max b:term:max c:term:max d:term:max : term =>
  `(@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E $a $b $c $d)

/-- `DeliverForge.trivB1 tStar s pos` over `cGsTy vpT` with list-scan bound `L`. -/
@[expose] def cTrivialB1E
    {O' : Ops S} {vpT : Ty S} {Γ'} (L tStar : ℕ) (s : Expr O' Γ' (cGsTy vpT))
    (pos : Expr O' Γ' posTy) : Expr O' Γ' .bool :=
  rdslExpr =>
    let ep0 := posEpoch pos
    let minEp :=
      if leN (cGsEpoch s).1 (cGsEpoch s).2 then (cGsEpoch s).1 else (cGsEpoch s).2
    orE (cTrivialE L (raw 2) s pos)
      ((!(ep0 == nat tStar)) && (ep0 < minEp))

private theorem cTrivialB1E_eval {O' : Ops S} {vpT : Ty S} {VPt : Type}
    (vpEncFn : VPt → vpT.denote) {Γ'} (L tStar : ℕ) (s : Expr O' Γ' (cGsTy vpT))
    (pos : Expr O' Γ' posTy) (ρ : Env Γ') (st : GameState VPt M (Header T × E)) (pos₀ : Pos)
    (hTrans : st.trans.length ≤ L) (hComp : st.comp.dedup.length ≤ L)
    (hs : s.eval ρ = cGsEnc (vpT := vpT) vpEncFn st) (hpos : pos.eval ρ = posEnc pos₀) :
    (cTrivialB1E L tStar s pos).eval ρ = DeliverForge.trivB1 tStar st pos₀ := by
  unfold cTrivialB1E DeliverForge.trivB1
  rw [orE_eval, cTrivialE_eval vpEncFn L 2 s pos ρ st pos₀ hTrans hComp hs hpos]
  have hep0 : (posEpoch pos).eval ρ = pos₀.epoch := by simp [posEpoch, Expr.eval, hpos, posEnc]
  have hA : (Expr.fst (cGsEpoch s)).eval ρ = st.epoch .A := by simp [cGsEpoch, Expr.eval, hs, cGsEnc]
  have hB : (Expr.snd (cGsEpoch s)).eval ρ = st.epoch .B := by simp [cGsEpoch, Expr.eval, hs, cGsEnc]
  have hmin : (Expr.ite (leN (.fst (cGsEpoch s)) (.snd (cGsEpoch s)))
      (.fst (cGsEpoch s)) (.snd (cGsEpoch s))).eval ρ = min (st.epoch .A) (st.epoch .B) := by
    rw [ite_eval, leN_eval, hA, hB]; by_cases hle : st.epoch .A ≤ st.epoch .B <;> simp [hle, Nat.min_def]
  have hlt : (Expr.lt (posEpoch pos) (.ite (leN (.fst (cGsEpoch s)) (.snd (cGsEpoch s)))
      (.fst (cGsEpoch s)) (.snd (cGsEpoch s)))).eval ρ =
      decide (pos₀.epoch < min (st.epoch .A) (st.epoch .B)) := by
    change decide (_ < _) = _; rw [hep0, hmin]
  have hne : (Expr.not (.eqN (posEpoch pos) (.nat tStar))).eval ρ = (pos₀.epoch != tStar) := by
    change (!decide ((posEpoch pos).eval ρ = tStar)) = _; rw [hep0]
    by_cases heq : pos₀.epoch = tStar <;> simp [heq, bne, BEq.beq]
  congr 1
  change ((Expr.not (.eqN (posEpoch pos) (.nat tStar))).eval ρ &&
    (Expr.lt (posEpoch pos) (.ite (leN (.fst (cGsEpoch s)) (.snd (cGsEpoch s)))
      (.fst (cGsEpoch s)) (.snd (cGsEpoch s)))).eval ρ) = _
  rw [hne, hlt]

private theorem cTrivialB1E_cost_le_cTrivialE {O' : Ops S} {vpT : Ty S} {Γ'}
    (L tStar : ℕ) (s : Expr O' Γ' (cGsTy vpT)) (pos : Expr O' Γ' posTy) :
    (cTrivialB1E L tStar s pos).cost ≤
      (cTrivialE L 3 s pos).cost + 4 * s.cost + 2 * pos.cost + ReductionDsl.bits tStar + 41 := by
  have htriv : (cTrivialE L 2 s pos).cost = (cTrivialE L 3 s pos).cost := rfl
  simp only [cTrivialB1E, orE, posEpoch, leN, cGsEpoch, Expr.cost, htriv]; omega

section Dir2OffTargetHandlers

variable
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)
local macro "ET'" a:term:max b:term:max c:term:max d:term:max h:term:max : term =>
  `(esTy (vpT' $a $b $c $d) $h)

/-- Costed `DeliverForge.injectEB1` handler with list-scan bound `L`. -/
@[expose] def injectECB1
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty S} (hk : HooksC OO I' γvT svT ssvT rsvT hsT)
    (L qep tStar : ℕ) (cfg : ConfigEC OO)
    {Γ'} (es : Ex Γ' (ET' γvT svT ssvT rsvT hsT)) (arg : Ex Γ' (.prod .bool hdrCtTy)) :
    Comp OO I' Γ' (.prod (.opt rrTy) (ET' γvT svT ssvT rsvT hsT)) :=
  rdsl do
    (es0, p0, c0) ← return (es, arg)
    let s0 := esG es0
    let refuse :=
      orE (esAbort es0)
        (orE (cGsWin s0)
          (orE (isSomeE (cInTransitE L s0 (otherE p0) c0))
            (!(cSafeInjE (raw 2) s0))))
    if refuse then
      return (none, es0)
    else
      (vrRes, h') ← vRecvC hk (esH es0) s0 p0 (pGet (cGsSt s0) p0) c0 none
      match vrRes with
      | none => return (none, esMk s0 h' true)
      | some optTup =>
        match optTup with
        | none => return (some (.inl ()), esSetH es0 h')
        | some (st', t', i', m') =>
          let es3' := esSetH es0 h'
          if nat (qep + 1) < t' then
            return (some (.inl ()), es3')
          else
            let pos := (otherE p0, t', i')
            if cTrivialB1E L tStar s0 pos then
              (optAcc, es_acc) ← commitEC hk L es3' s0 p0 (pGet (cGsSt s0) p0) st' pos
              match optAcc with
              | none => return (none, es_acc)
              | some s_acc =>
                return (some (.inr (t', i', some m')), esSetG es_acc s_acc)
            else
              let g3 := if cfg.injectFullE t' then cGsSetWin s0 true else s0
              return (some (.inl ()), esSetG es3' g3)

/-- Costed `DeliverForge.deliverForgeEB1` handler with list-scan bound `L`. -/
@[expose] def deliverForgeECB1
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty S} (hk : HooksC OO I' γvT svT ssvT rsvT hsT)
    (L qep tStar : ℕ) (cfg : ConfigEC OO)
    {Γ'} (es : Ex Γ' (ET' γvT svT ssvT rsvT hsT)) (arg : Ex Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) :
    Comp OO I' Γ' (.prod (.opt rrTy) (ET' γvT svT ssvT rsvT hsT)) :=
  rdsl do
    (es0, p0, c0, c'0) ← return (es, arg)
    let s0 := esG es0
    if orE (esAbort es0) (cGsWin s0) then
      return (none, es0)
    else
      match cInTransitE L s0 (otherE p0) c0 with
      | none => return (none, es0)
      | some r1 =>
        let bad1 :=
          orE (isSomeE (cInTransitE L s0 (otherE p0) c'0))
            (orE (cCompContainsE L s0 (cRecPos r1))
              (!(hdrEqE c0 c'0)))
        if bad1 then
          return (none, es0)
        else
          (vrRes, h') ← vRecvC hk (esH es0) s0 p0 (pGet (cGsSt s0) p0) c'0 none
          match vrRes with
          | none => return (none, esMk s0 h' true)
          | some optTup =>
            match optTup with
            | none => return (some (.inl ()), esSetH es0 h')
            | some (st', t', i', m') =>
              let es4' := esSetH es0 h'
              if orE (nat (qep + 1) < t') (!(t' == posEpoch (cRecPos r1))) then
                return (some (.inl ()), es4')
              else
                let pos := (otherE p0, t', i')
                if cTrivialB1E L tStar s0 pos then
                  (optAcc, es_acc) ← commitEC hk L es4' s0 p0 (pGet (cGsSt s0) p0) st' pos
                  match optAcc with
                  | none => return (none, es_acc)
                  | some s_acc =>
                    return (some (.inr (t', i', some m')), esSetG es_acc s_acc)
                else
                  let g4 := if cfg.injectFullE t' then cGsSetWin s0 true else s0
                  return (some (.inl ()), esSetG es4' g4)

private theorem add_slack_left {a b c d : ℕ} (h : b ≤ c + d) : a + b + 1 ≤ a + c + 1 + d := by omega
private theorem max_slack_right {a b c d e : ℕ} (h : c ≤ d + e) :
    a + max b c + 1 ≤ a + max b d + 1 + e := by omega
private theorem max_slack_right_eq {a1 a2 b c d e : ℕ} (ha : a1 = a2) (h : c ≤ d + e) :
    a1 + max b c + 1 ≤ a2 + max b d + 1 + e := by omega
private theorem add_slack_first {t1 t2 c d : ℕ} (h : t1 ≤ t2 + d) :
    t1 + c + 1 ≤ t2 + c + 1 + d := by omega

section CostAndEval

variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) (unifSpec + TSpec)}
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}

local notation "ET" => ET' γvT svT ssvT rsvT hsT

theorem injectECB1_cost_le_injectEC
    (hk : HooksC OO I' γvT svT ssvT rsvT hsT) (L qep tStar : ℕ) (cfg : ConfigEC OO)
    {Γ'} (es : Ex Γ' ET) (arg : Ex Γ' (.prod .bool hdrCtTy)) :
    (injectECB1 hk L qep tStar cfg es arg).cost ≤
      (injectEC hk L 3 qep cfg es arg).cost + (ReductionDsl.bits tStar + 81) := by
  let vpT := vpT' γvT svT ssvT rsvT
  let decT : Ty S := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
  let Γ0 : List (Ty S) := .prod ET (.prod .bool hdrCtTy) :: Γ'
  let Γ1 : List (Ty S) := decT :: .opt decT :: .prod (.opt (.opt decT)) hsT :: Γ0
  have htr := cTrivialB1E_cost_le_cTrivialE (O' := OO) (vpT := vpT) L tStar (Γ' := Γ1)
    (esG (.fst .v3)) (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  have hs3 : (esG (O' := OO) (vpT := vpT) (hsT := hsT) (Γ' := Γ1) (.fst .v3)).cost = 3 := rfl
  have hpos : (Expr.pair (O := OO) (Γ := Γ1) (otherE (.fst (.snd .v3)))
      (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))).cost = 13 := rfl
  rw [hs3, hpos] at htr; dsimp only [injectECB1, injectEC, Comp.cost]
  with_reducible apply add_slack_left
  refine max_slack_right_eq (by simp [orE, cSafeInjE, healedByE, leN, Expr.cost, bits]; decide) ?_
  with_reducible apply add_slack_left
  with_reducible apply max_slack_right
  with_reducible apply max_slack_right
  with_reducible apply max_slack_right
  with_reducible apply add_slack_first
  exact Nat.le_trans htr (by omega)

theorem deliverForgeECB1_cost_le_deliverForgeEC
    (hk : HooksC OO I' γvT svT ssvT rsvT hsT) (L qep tStar : ℕ) (cfg : ConfigEC OO)
    {Γ'} (es : Ex Γ' ET) (arg : Ex Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) :
    (deliverForgeECB1 hk L qep tStar cfg es arg).cost ≤
      (deliverForgeEC hk L 3 qep cfg es arg).cost + (ReductionDsl.bits tStar + 81) := by
  let vpT := vpT' γvT svT ssvT rsvT
  let decT : Ty S := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
  let Γ0 : List (Ty S) := .prod ET (.prod .bool (.prod hdrCtTy hdrCtTy)) :: Γ'
  let Γ2 : List (Ty S) := decT :: .opt decT :: .prod (.opt (.opt decT)) hsT :: cRecTy :: Γ0
  have htr := cTrivialB1E_cost_le_cTrivialE (O' := OO) (vpT := vpT) L tStar (Γ' := Γ2)
    (esG (.fst .v4)) (.pair (otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  have hs4 : (esG (O' := OO) (vpT := vpT) (hsT := hsT) (Γ' := Γ2) (.fst .v4)).cost = 3 := rfl
  have hpos : (Expr.pair (O := OO) (Γ := Γ2) (otherE (.fst (.snd .v4)))
      (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))).cost = 13 := rfl
  rw [hs4, hpos] at htr; dsimp only [deliverForgeECB1, deliverForgeEC, Comp.cost]
  with_reducible apply add_slack_left
  with_reducible apply max_slack_right
  with_reducible apply max_slack_right
  with_reducible apply max_slack_right
  with_reducible apply add_slack_left
  with_reducible apply max_slack_right
  with_reducible apply max_slack_right
  with_reducible apply max_slack_right
  with_reducible apply add_slack_first
  exact Nat.le_trans htr (by omega)

section Eval

variable {HS : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  (hsEncFn : HS → hsT.denote) (HBounded : HS → Prop) {HBoundedPost : HS → Prop}
  {VROk : rsvT.denote → Prop}
  (hkC : HooksC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
    I' γvT svT ssvT rsvT hsT)
  (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γvT.denote svT.denote ssvT.denote rsvT.denote)
  (hHk : HooksCAgrees hsEncFn HBounded (HBoundedPost := HBoundedPost) (VROk := VROk) hkC hk)
  (L qep tStar : ℕ)
  (cfgC : ConfigEC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE))
  (cfg : Config M) (hCfg : ConfigECAgrees cfgC cfg)
  (heqT : eqT = (· == ·)) (heqE : eqE = (· == ·))
local notation "ESv" => EState (VP γvT.denote T svT.denote ssvT.denote rsvT.denote) M (Header T × E) HS

include hHk hCfg heqT heqE

theorem injectECB1_eval {Γ'} (esE : Ex Γ' ET) (argE : Ex Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ')
    (es : ESv) (P : Party) (c : Header T × E) (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ t v, (es.g.st P).vR t = some v → VROk v)
    (hes : esE.eval ρ = esEnc vpTblEnc hsEncFn es) (harg : argE.eval ρ = (partyEnc P, c)) :
    (injectECB1 hkC L qep tStar cfgC esE argE).eval ρ =
      Prod.map (Option.map smRrEnc) (esEnc vpTblEnc hsEncFn) <$>
        (DeliverForge.injectEB1 hk qep tStar cfg (P, c)).run es := by
  unfold injectECB1 DeliverForge.injectEB1
  rw [eval_bind_ret,
    show (Expr.pair esE argE).eval ρ = (esEnc vpTblEnc hsEncFn es, partyEnc P, c) by simp [Expr.eval, hes, harg]]
  set ρ₁ := Env.cons (t := .prod ET (.prod .bool hdrCtTy)) (esEnc vpTblEnc hsEncFn es, partyEnc P, c) ρ
  have hInTr := cInTransitE_eval vpTblEnc L (esG (.fst (Expr.v0 (O := OO)))) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
    ρ₁ es.g P.other heqT heqE hBound.trans_le (by simp [ρ₁, esG, esEnc, Expr.eval, Expr.v0])
    (by simp [ρ₁, otherE, partyEnc_other, Expr.eval, Expr.v0])
  have hSafeInj := cSafeInjE_eval vpTblEnc (O' := OO) 2 (esG (.fst .v0)) ρ₁ es.g
    (by simp [ρ₁, esG, esEnc, Expr.eval, Expr.v0])
  rw [eval_ite, show (orE (esAbort (.fst (Expr.v0 (O := OO)))) (orE (cGsWin (esG (.fst .v0)))
      (orE (isSomeE (cInTransitE L (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))))
        (.not (cSafeInjE 2 (esG (.fst .v0))))))).eval ρ₁ =
      (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj 2)) by
    simp only [orE_eval, isSomeE_eval, not_eval, hInTr, Option.isSome_map, hSafeInj]
    simp [ρ₁, esAbort, cGsWin, esG, esEnc, cGsEnc, Expr.eval, Expr.v0, Bool.or_assoc],
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases href : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj 2))
  · simp [ρ₁, href, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [href, Bool.false_eq_true, ↓reduceIte]
    convert recvTailC_eval hsEncFn HBounded hkC hk hHk L cfgC cfg hCfg ρ₁ es P c hHB hBound hVR
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) rfl rfl rfl
      (.fst .v1) (.fst .v2) (.fst .v3) (.fst (.snd .v3))
      (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
      (cTrivialB1E L tStar (esG (.fst .v3))
        (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
      (fun t' => qep + 1 < t') (DeliverForge.trivB1 tStar es.g)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ t' i' _ _ => cTrivialB1E_eval vpTblEnc (O' := OO) L tStar (esG (.fst .v3)) _ _ es.g
        ⟨P.other, t', i'⟩ hBound.trans_le hBound.comp_le rfl
        (by simp [ρ₁, otherE, posEnc, partyEnc_other, Expr.eval, Expr.v0, Expr.v3]))
    rename_i vr; rcases vr with _ | _ | ⟨st', t', i', m'⟩ <;> try rfl
    dsimp only; split_ifs <;> try rfl
    congr 1; funext cm; rcases cm with _ | s₁ <;> rfl

theorem deliverForgeECB1_eval {Γ'} (esE : Ex Γ' ET) (argE : Ex Γ' (.prod .bool (.prod hdrCtTy hdrCtTy)))
    (ρ : Env Γ') (es : ESv) (P : Party) (c c' : Header T × E)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ t v, (es.g.st P).vR t = some v → VROk v)
    (hes : esE.eval ρ = esEnc vpTblEnc hsEncFn es) (harg : argE.eval ρ = (partyEnc P, c, c')) :
    (deliverForgeECB1 hkC L qep tStar cfgC esE argE).eval ρ =
      Prod.map (Option.map smRrEnc) (esEnc vpTblEnc hsEncFn) <$>
        (DeliverForge.deliverForgeEB1 hk qep tStar cfg (P, c, c')).run es := by
  unfold deliverForgeECB1 DeliverForge.deliverForgeEB1
  refine (deliverForgeEC_eval_core hsEncFn HBounded hkC hk hHk L qep cfgC cfg hCfg heqT heqE
    (cTrivialB1E L tStar) (DeliverForge.trivB1 tStar)
    (fun sE posE ρ' st pos₀ hT hC hs hp => cTrivialB1E_eval vpTblEnc L tStar sE posE ρ' st pos₀ hT hC hs hp)
    esE argE ρ es P c c' hHB hBound hVR hes harg).trans ?_
  congr 1; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> try rfl
  rcases es.g.inTransit P.other c with _ | r; · rfl
  dsimp only; split_ifs <;> try rfl
  simp only [StateT.run_bind]; refine bind_congr fun ⟨vr, h'⟩ => ?_
  rcases vr with _ | _ | ⟨st', t', i', m'⟩ <;> try rfl
  dsimp only; split_ifs <;> try rfl
  simp only [StateT.run_bind]; refine bind_congr fun ⟨cm, es''⟩ => ?_; rcases cm with _ | s₁ <;> rfl

end Eval

end CostAndEval

end Dir2OffTargetHandlers

section Support

variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {γV σV ssV rsV HS : Type}
  (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)

local notation "ES'" => EState (VP γV T σV ssV rsV) M (Header T × E) HS

theorem injectEB1_support {qep tStar : ℕ} (cfg : Config M) (es : ES') (P : Party) (c : Header T × E)
    (Inv : ES' → Prop) (hInit : Inv es)
    (hSameG : ∀ {vrRes h'},
      (vrRes, h') ∈ support ((vRecv hk es.g P (es.g.st P) c none).run es.h) →
      ∀ (ab w : Bool), Inv { g := if w then { es.g with win := true } else es.g, h := h', abort := ab })
    (hCommit : ∀ {st' t' i' m' h' cmRes es''},
      (some (some (st', t', i', m')), h') ∈ support ((vRecv hk es.g P (es.g.st P) c none).run es.h) →
      (cmRes, es'') ∈ support ((commitE hk es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run { es with h := h' }) →
      match cmRes with | none => Inv es'' | some s₁ => Inv { es'' with g := s₁ }) :
    ∀ res ∈ support ((DeliverForge.injectEB1 hk qep tStar cfg (P, c)).run es), Inv res.2 := by
  intro res hmem; unfold DeliverForge.injectEB1 at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases href : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj 2))
  · simp only [href, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; exact hInit
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hmem
    exact recvTail_support hk cfg es P c (fun t' => qep + 1 < t') (DeliverForge.trivB1 tStar es.g)
      Inv hSameG hCommit res (by convert hmem using 2)

theorem deliverForgeEB1_support {qep tStar : ℕ} (cfg : Config M) (es : ES') (P : Party)
    (c c' : Header T × E) (Inv : ES' → Prop) (hInit : Inv es)
    (hSameG : ∀ {vrRes h'},
      (vrRes, h') ∈ support ((vRecv hk es.g P (es.g.st P) c' none).run es.h) →
      ∀ (ab w : Bool), Inv { g := if w then { es.g with win := true } else es.g, h := h', abort := ab })
    (hCommit : ∀ {st' t' i' m' h' cmRes es''},
      (some (some (st', t', i', m')), h') ∈ support ((vRecv hk es.g P (es.g.st P) c' none).run es.h) →
      (cmRes, es'') ∈ support ((commitE hk es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run { es with h := h' }) →
      match cmRes with | none => Inv es'' | some s₁ => Inv { es'' with g := s₁ }) :
    ∀ res ∈ support ((DeliverForge.deliverForgeEB1 hk qep tStar cfg (P, c, c')).run es), Inv res.2 :=
  deliverForgeE_support_core hk qep cfg es P c c' (DeliverForge.trivB1 tStar es.g) Inv hInit hSameG hCommit

private theorem inv_of_commit {L B q : ℕ} (es : ES') (P : Party)
    (hInv : SMEngineInv L B (q + 1) es.g) {st' t' i' h' cmRes es''}
    (hcm : (cmRes, es'') ∈ support ((commitE hk es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run { es with h := h' })) :
    SMEngineInv L B q es''.g ∧ ∀ s₁, cmRes = some s₁ → SMEngineInv L B q s₁ := by
  have hQ := hInv.mono (Nat.le_succ q)
  exact commitE_inv hk { es with h := h' } es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ hQ hQ (cmRes, es'') hcm

theorem injectEB1_inv {L B q qep tStar : ℕ} (cfg : Config M) (es : ES')
    (arg : Party × (Header T × E)) (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((DeliverForge.injectEB1 hk qep tStar cfg arg).run es),
      SMEngineInv L B q res.2.g := by
  rcases arg with ⟨P, c⟩; have hQ := hInv.mono (Nat.le_succ q)
  refine injectEB1_support hk cfg es P c (fun e => SMEngineInv L B q e.g) hQ
    (fun _ _ w => by cases w <;> [exact hQ; exact hQ.of_lists_eq rfl rfl rfl rfl rfl])
    fun {_ _ _ _ _ cmRes _} _ hcm => ?_
  have ⟨h1, h2⟩ := inv_of_commit hk es P hInv hcm; rcases cmRes with _ | s₁; exact h1; exact h2 s₁ rfl

theorem deliverForgeEB1_inv {L B q qep tStar : ℕ} (cfg : Config M) (es : ES')
    (arg : Party × (Header T × E) × (Header T × E)) (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((DeliverForge.deliverForgeEB1 hk qep tStar cfg arg).run es),
      SMEngineInv L B q res.2.g := by
  rcases arg with ⟨P, c, c'⟩; have hQ := hInv.mono (Nat.le_succ q)
  refine deliverForgeEB1_support hk cfg es P c c' (fun e => SMEngineInv L B q e.g) hQ
    (fun _ _ w => by cases w <;> [exact hQ; exact hQ.of_lists_eq rfl rfl rfl rfl rfl])
    fun {_ _ _ _ _ cmRes _} _ hcm => ?_
  have ⟨h1, h2⟩ := inv_of_commit hk es P hInv hcm; rcases cmRes with _ | s₁; exact h1; exact h2 s₁ rfl

end Support

end CryptoGames.SM.Engine
