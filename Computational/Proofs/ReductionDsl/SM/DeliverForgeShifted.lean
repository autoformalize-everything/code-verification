/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgeShifted -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.ReductionDsl.CostUB
import Computational.Proofs.SessionCostedBase
import Computational.Proofs.ReductionDsl.Notation
import Computational.Proofs.ReductionDsl.Fig8SourceCosts

/-!
# Costed Shifted Reductions for `DeliverForge`

Defines the shifted engine dispatcher `implECDFShifted` and `CostedReduction` programs
`redCKAAuthDFShiftedProg`, `redPRNGAuthDFShiftedProg`, and `redFSAuthDFShiftedProg`, with
evaluation agreement, query, and cost bounds.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ReductionDsl OracleSpec OracleComp
open scoped Computational.Proofs.ReductionDsl.Notation
open CryptoGames CryptoGames.CKA CryptoGames.PRFPRNG CryptoGames.FSAEAD CryptoGames.SM
open CryptoGames.SM.Engine CryptoGames.SM.Engine.RedPRNG CryptoGames.SM.Construction
open CryptoGames.SM.Construction.DeliverForge
open Computational.Proofs.ReductionDsl.Fig8SourceCosts

namespace CryptoGames.SM.Engine

local macro_rules
  | `(rdsl_pat| .transmit $p:term) => `(rdsl_pat| .inl (.inl (.inl (.inl $p))))
  | `(rdsl_pat| .challenge $p:term) => `(rdsl_pat| .inl (.inl (.inl (.inr $p))))
  | `(rdsl_pat| .deliver $p:term) => `(rdsl_pat| .inl (.inl (.inr $p)))
  | `(rdsl_pat| .inject $p:term) => `(rdsl_pat| .inl (.inr $p))
  | `(rdsl_pat| .corrupt $p:term) => `(rdsl_pat| .inr $p)

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "rrTy" => ckaRrTy KC Γ CCoins T I KR RSt K SS RS M E

/-! ## Shifted engine dispatch -/

@[expose] def cAfterCorrShiftedE
    {O' : Ops S} {vpT : Ty S} {Γ'} (L l : ℕ) (s : Expr O' Γ' (cGsTy vpT))
    (p : Expr O' Γ' .bool) : Expr O' Γ' (cGsTy vpT) :=
  rdslExpr =>
    letE (s, p) fun (s0, p0) =>
      let comp' :=
        foldrB L (cGsTrans s0) (cGsComp s0) fun rec_ acc =>
          if boolEq (posSender (cRecPos rec_)) (otherE p0) then
            cCompInsertE acc (cRecPos rec_)
          else
            acc
      let s1 :=
        cGsMk (cGsSt s0) (cGsB s0) (cGsWin s0) (cGsEpoch s0) (cGsIdx s0) (cGsTL s0)
          (cGsTrans s0) (cGsChall s0) comp' (cGsMaxAcc s0) (cGsLeaks s0) (cGsCorrs s0)
      let maxEp := maxN (cGsEpoch s0).1 (cGsEpoch s0).2
      let eLeak :=
        if (maxEp == nat l) && leN (pGet (cGsEpoch s0) p0 + 1) (nat l) then
          nat (l - 1)
        else
          maxEp
      let s2 := cLeakE s1 eLeak
      cGsMk (cGsSt s2) (cGsB s2) (cGsWin s2) (cGsEpoch s2) (cGsIdx s2) (cGsTL s2)
        (cGsTrans s2) (cGsChall s2) (cGsComp s2) (cGsMaxAcc s2) (cGsLeaks s2)
        (cons (p0, pGet (cGsEpoch s0) p0) (cGsCorrs s2))

theorem cAfterCorrShiftedE_eval {O' : Ops S} {vpT : Ty S} {VPt : Type}
    (vpEncFn : VPt → vpT.denote) {Γ'} (L l : ℕ) (s : Expr O' Γ' (cGsTy vpT))
    (p : Expr O' Γ' .bool) (ρ : Env Γ') (st : GameState VPt M (Header T × E)) (P : Party)
    (hTrans : st.trans.length ≤ L)
    (hCompU : ∃ U : List Pos, U.length ≤ L ∧ (∀ r ∈ st.trans, r.pos ∈ U) ∧ (∀ p ∈ st.comp, p ∈ U))
    (hs_eq : s.eval ρ = cGsEnc (vpT := vpT) vpEncFn st) (hp_eq : p.eval ρ = partyEnc P) :
    (cAfterCorrShiftedE L l s p).eval ρ =
      cGsEnc (vpT := vpT) vpEncFn (afterCorrShifted l st P) := by
  let _ := hCompU
  unfold cAfterCorrShiftedE
  rw [letE_eval]
  have h0 : (Expr.pair s p).eval ρ = (cGsEnc (vpT := vpT) vpEncFn st, partyEnc P) := by
    simp [Expr.eval, hs_eq, hp_eq]
  rw [h0]; clear h0
  set ρ₁ := Env.cons (t := .prod (cGsTy vpT) .bool) (cGsEnc (vpT := vpT) vpEncFn st, partyEnc P) ρ
  have ht : (st.trans.map cRecEnc).take L = st.trans.map cRecEnc :=
    List.take_of_length_le (by simpa using hTrans)
  have hfold := foldr_cCompInsert_map (O' := O') (.snd .v2) ρ₁ P
    (fun _ _ => rfl) st.trans st.comp
  simp only [cLeakE, maxOptE, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL,
    cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
    Expr.eval, maxN_eval, leN_eval]
  have hTr0 : ((Expr.v0 (O := O')).eval ρ₁).1.2.2.2.2.2.2.1 = st.trans.map cRecEnc := rfl
  have hCp0 : ((Expr.v0 (O := O')).eval ρ₁).1.2.2.2.2.2.2.2.2.1 = compTblEnc st.comp := rfl
  rw [hTr0, ht, hCp0, hfold]
  by_cases h1 : max (st.epoch .A) (st.epoch .B) = l
  · by_cases h2 : st.epoch P + 1 ≤ l <;>
    · cases P <;>
      · simp only [ρ₁, afterCorrShifted, GameState.leak, maxOpt, pGet, partyEnc, cGsEnc,
          compTblEnc, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
        cases st.tL <;> simp [h1, h2]
  · cases P <;>
    · simp only [ρ₁, afterCorrShifted, GameState.leak, maxOpt, pGet, partyEnc, cGsEnc,
        compTblEnc, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
      cases st.tL <;> simp [h1]

theorem afterCorrShifted_leaks_le {St Msg C : Type} {L : ℕ} (l : ℕ) {s : GameState St Msg C}
    (hBound : SMStateBoundedEngine L s) (P : Party) :
    (afterCorrShifted l s P).leaks.length ≤ L := by
  simpa [afterCorrShifted, GameState.leak] using hBound.leaks_succ_le

theorem SMEngineInv.afterCorrShifted {St Msg C : Type} {L B q : ℕ} (l : ℕ)
    {s : GameState St Msg C} (hInv : SMEngineInv L B (q + 1) s) (P : Party) :
    SMEngineInv L B q (DeliverForge.afterCorrShifted l s P) := by
  obtain ⟨U, hU, hTrU, hCpU⟩ := hInv.comp_u
  refine ⟨by simp [DeliverForge.afterCorrShifted, GameState.leak]; have := hInv.trans_le; omega,
    by simp [DeliverForge.afterCorrShifted, GameState.leak]; have := hInv.chall_le; omega,
    by simp [DeliverForge.afterCorrShifted, GameState.leak]; have := hInv.leaks_le; omega,
    by simp [DeliverForge.afterCorrShifted]; have := hInv.corrs_le; omega,
    ⟨U, by omega, hTrU, fun p hp => ?_⟩, hInv.b_succ_le, hInv.bb_le⟩
  simp only [DeliverForge.afterCorrShifted, GameState.leak, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨r, hr, rfl⟩ | hp
  · exact hTrU r (List.mem_of_mem_filter hr)
  · exact hCpU p hp

section ShiftedHandlers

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
local macro "vpT'" a:term:max b:term:max c:term:max d:term:max : term =>
  `(@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E $a $b $c $d)
local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)
local macro "ET'" a:term:max b:term:max c:term:max d:term:max h:term:max : term =>
  `(esTy (vpT' $a $b $c $d) $h)
local notation "SMQ" => ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
local notation "SMR" => ckaSMR KC Γ CCoins T I KR RSt K SS RS M E
local notation "SMQDF" => ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E
local notation "SMRDF" => ckaSMRDF KC Γ CCoins T I KR RSt K SS RS M E

@[expose] def corrECShifted
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty S} (hk : HooksC OO I' γvT svT ssvT rsvT hsT) (L l : ℕ) (π : Policy)
    {Γ'} (es : Ex Γ' (ET' γvT svT ssvT rsvT hsT)) (p : Ex Γ' .bool) :
    Comp OO I' Γ' (.prod (.opt psTy) (ET' γvT svT ssvT rsvT hsT)) :=
  rdsl do
    (es0, p0) ← return (es, p)
    let s0 := esG es0
    let refuse := orE (esAbort es0) (orE (cGsWin s0) (!(cCorrAllowedE L s0 p0)))
    if refuse then return (none, es0)
    else
      let s1 := cAfterCorrShiftedE L l s0 p0
      if orE (leakDoomE L π s0 s1) (corrDoomE π s0 p0) then return (none, esSetAbort es0 true)
      else
        (optSt, h') ← hk.reveal (esH es0) s0 p0 (pGet (cGsSt s0) p0)
        match optSt with
        | none => return (none, esMk (esG es0) h' true)
        | some st =>
          let s1_2 := cAfterCorrShiftedE L l (esG es0) p0
          return (some st, esMk s1_2 h' (esAbort es0))

@[expose] def implECShifted
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty S} (hk : HooksC OO I' γvT svT ssvT rsvT hsT)
    (L l Δ qep maxSkip : ℕ) (cfg : ConfigEC OO) (π : Policy)
    {Γ'} (es : Ex Γ' (ET' γvT svT ssvT rsvT hsT)) (q : Ex Γ' SMQ) :
    Comp OO I' Γ' (.prod SMR (ET' γvT svT ssvT rsvT hsT)) :=
  rdsl do
    (es0, q0) ← return (es, q)
    match q0 with
    | .transmit qTx => (ans, es') ← transmitEC hk L Δ qep π es0 qTx; return (inl (inl (inl (inl ans))), es')
    | .challenge qCh => (ans, es') ← challEC hk L Δ qep cfg π es0 qCh; return (inl (inl (inl (inr ans))), es')
    | .deliver qDel => (ans, es') ← deliverEC hk L maxSkip cfg es0 qDel; return (inl (inl (inr ans)), es')
    | .inject qInj => (ans, es') ← injectEC hk L Δ qep cfg es0 qInj; return (inl (inr ans), es')
    | .corrupt qCr => (ans, es') ← corrECShifted hk L l π es0 qCr; return (inr ans, es')

/-- Six-oracle costed engine dispatcher for `DeliverForge.implEDFShifted`. -/
@[expose] def implECDFShifted
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty S} (hk : HooksC OO I' γvT svT ssvT rsvT hsT)
    (L l Δ qep maxSkip : ℕ) (cfg : ConfigEC OO) (π : Policy)
    {Γ'} (es : Ex Γ' (ET' γvT svT ssvT rsvT hsT)) (q : Ex Γ' SMQDF) :
    Comp OO I' Γ' (.prod SMRDF (ET' γvT svT ssvT rsvT hsT)) :=
  rdsl do
    (es0, q0) ← return (es, q)
    match q0 with
    | .inl qBase => (ans, es') ← implECShifted hk L l Δ qep maxSkip cfg π es0 qBase; return (inl ans, es')
    | .inr qDf => (ans, es') ← deliverForgeEC hk L Δ qep cfg es0 qDf; return (inr ans, es')

local macro "supp_pure" h:ident : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at $h:ident)

theorem corrEShifted_support {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {γV σV ssV rsV HS : Type}
    (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV) (l : ℕ) (π : Policy)
    (es : EState (VP γV T σV ssV rsV) M (Header T × E) HS) (P : Party)
    (Inv : EState (VP γV T σV ssV rsV) M (Header T × E) HS → Prop)
    (hSame : ∀ ab, Inv { es with abort := ab })
    (hRev : ∀ revRes h',
      (revRes, h') ∈ support ((hk.reveal es.g P (es.g.st P)).run es.h) →
      match revRes with
      | none => Inv { es with h := h', abort := true }
      | some _ => Inv { es with g := afterCorrShifted l es.g P, h := h' }) :
    ∀ res ∈ support ((corrEShifted l hk π P).run es), Inv res.2 := by
  intro ⟨out, es'⟩ hmem; unfold corrEShifted abortE at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases href : (es.abort || es.g.win || !(es.g.corrAllowed P))
  · simp only [href, ↓reduceIte] at hmem; supp_pure hmem; rcases hmem with ⟨_, rfl⟩; exact hSame es'.abort
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases hdoom : (π.leakDoom es.g (afterCorrShifted l es.g P) || π.corrDoom es.g P)
    · simp only [hdoom, ↓reduceIte] at hmem; supp_pure hmem; rcases hmem with ⟨_, rfl⟩; exact hSame true
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨revRes, h'⟩, hrev, hmem⟩ := hmem; have hr := hRev revRes h' hrev
      rcases revRes with _ | st <;> (supp_pure hmem; rcases hmem with ⟨_, rfl⟩; exact hr)

section ShiftedSupport

variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {γV σV ssV rsV HS : Type}
local notation "ES'" => EState (VP γV T σV ssV rsV) M (Header T × E) HS

theorem implEDFShifted_inv (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
    {L B q Δ qep maxSkip : ℕ} (l : ℕ) (cfg : Config M) (π : Policy) (es : ES')
    (t : (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((implEDFShifted l hk Δ qep maxSkip cfg π (.inr t)).run es),
      SMEngineInv L B q res.2.g := by
  have hQ := hInv.mono (Nat.le_succ q)
  rcases t with ((((arg | arg) | arg) | arg) | P) | arg
  · exact transmitE_inv hk π es arg hInv
  · exact challE_inv hk cfg π es arg hInv
  · exact deliverE_inv hk cfg es arg hInv
  · exact injectE_inv hk cfg es arg hInv
  · exact corrEShifted_support hk l π es P (fun e => SMEngineInv L B q e.g)
      (fun _ => hQ) (fun revRes _ _ => by cases revRes <;> [exact hQ; exact hInv.afterCorrShifted l P])
  · exact deliverForgeE_inv hk cfg es arg hInv

theorem implEDFShifted_vrInv {VROkStep : ℕ → rsV → Prop}
    (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV) (hVRHk : HooksVRInv VROkStep hk)
    {L B q Δ qep maxSkip : ℕ} (l : ℕ) (cfg : Config M) (π : Policy) (es : ES')
    (t : (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hInv : SMEngineInv L B (q + 1) es.g) (hVR : SMVRInv VROkStep B (q + 1) es.g) :
    ∀ res ∈ support ((implEDFShifted l hk Δ qep maxSkip cfg π (.inr t)).run es),
      SMVRInv VROkStep B q res.2.g := by
  have hVRQ := SMVRInv.mono (VROkStep := VROkStep) hVRHk.mono (Nat.le_succ q) hVR
  rcases t with (q4 | P) | arg
  · exact implE_vrInv hk hVRHk cfg π es (.inl q4) hInv hVR
  · exact corrEShifted_support hk l π es P (fun e => SMVRInv VROkStep B q e.g)
      (fun _ => hVRQ) (fun revRes _ _ => by cases revRes <;> exact hVRQ)
  · exact deliverForgeE_vrInv hk hVRHk cfg es arg hInv hVR

theorem implEDFShifted_b_eq (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
    {Δ qep maxSkip : ℕ} (l : ℕ) (cfg : Config M) (π : Policy) (es : ES')
    (t : (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain) :
    ∀ res ∈ support ((implEDFShifted l hk Δ qep maxSkip cfg π (.inr t)).run es),
      res.2.g.b = es.g.b := by
  rcases t with (q4 | P) | arg
  · exact implE_b_eq hk cfg π es (.inl q4)
  · exact corrEShifted_support hk l π es P (fun e => e.g.b = es.g.b)
      (fun _ => rfl) (fun revRes _ _ => by cases revRes <;> rfl)
  · exact deliverForgeE_b_eq hk cfg es arg

end ShiftedSupport

end ShiftedHandlers

end CryptoGames.SM.Engine

namespace CryptoGames.SM.Construction

open Engine Engine.RedPRNG CKA PRFPRNG DeliverForge

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "rrTy" => ckaRrTy KC Γ CCoins T I KR RSt K SS RS M E
local macro "withAll" f:ident args:term:max* : term =>
  `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)
local macro "withOps" f:ident args:term:max* : term =>
  `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) $args*)
local macro "withSmps" f:ident args:term:max* : term =>
  `($f (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)

/-! ## Shifted reductions -/

section HooksPRNGCDFShifted

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

/-- Costed `DeliverForge.redPRNGAuthDFShifted` reduction over `SM.specDF`. -/
@[expose] def redPRNGAuthDFShiftedProg (L B Δcka qep maxSkip l tStar : ℕ) :
    CostedReduction OO II
      (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := prngEsTy
  init := rdsl [_u] do
    es ← initPRNGEStateC (raw ⟨true, some (l - 1), tStar⟩) false
    return ((), es)
  handle := rdsl [es, q] do
    implECDFShifted (hooksPRNGC B (raw ⟨true, some (l - 1), tStar⟩)) L l (raw (2 + Δcka)) qep maxSkip
      (modeCfgEC OO (raw ⟨true, some (l - 1), tStar⟩))
      (raw (⟨true, some (l - 1), tStar⟩ : Mode).policy) es q
  finish := rdsl [es, _b] do
    return authOutE L (raw (2 + Δcka)) (raw (⟨true, some (l - 1), tStar⟩ : Mode).policy) es

theorem redPRNGAuthDFShiftedProg_totalCost (L B Δcka qep maxSkip l tStar q : ℕ) :
    (withAll redPRNGAuthDFShiftedProg L B Δcka qep maxSkip l tStar).totalCost q =
      (withAll initPRNGEStateC (⟨true, some (l - 1), tStar⟩)
        (.bool false : Expr OO [.unit] .bool)).cost + 6 +
        q * ((implECDFShifted (I' := II)
          (Γ' := [prngEsTy, ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E])
          (withSmps hooksPRNGC B (⟨true, some (l - 1), tStar⟩))
          L l (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨true, some (l - 1), tStar⟩)
          (⟨true, some (l - 1), tStar⟩ : Mode).policy .v0 .v1).cost + 13) +
        (authOutE (O' := OO) L (2 + Δcka) (⟨true, some (l - 1), tStar⟩ : Mode).policy
          (Expr.v0 : Expr OO [prngEsTy, .bool] prngEsTy)).cost := by
  simp only [CostedReduction.totalCost, redPRNGAuthDFShiftedProg, prngSMCodecDF, ckaSMCodecDF,
    prngIface, Comp.cost, Expr.cost]
  have hV0 : (Expr.v0 : Expr OO [prngEsTy, .unit] prngEsTy).cost = 1 := rfl
  rw [hV0, max_eq_right (by omega)]; omega

end HooksPRNGCDFShifted

section HooksFSCDFShifted

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "esTyFS" => fsEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "FSES" =>
  EState (VP Γ T RSt (Option SS) (Option RS)) M (Header T × E) (FSState T RSt K I SS RS E)

theorem implEDFShifted_hooksFSL_eq [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L l Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (es : FSES) (q : (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hVR : ∀ P t, L ≤ t → (es.g.st P).vR t = none) :
    (DeliverForge.implEDFShifted l (hooksFSL cka prng fs L Δcka mo j) Δ qep maxSkip cfg π
        (.inr q)).run es =
      (DeliverForge.implEDFShifted l (hooksFS cka prng fs Δcka mo j)
        Δ qep maxSkip cfg π (.inr q)).run es := by
  rcases q with ((((arg | arg) | arg) | arg) | P) | arg
  · exact congrFun (congrArg (fun f => (f arg).run) (transmitE_hooksFSL_eq cka prng fs L Δ qep π Δcka mo j)) es
  · exact congrFun (congrArg (fun f => (f arg).run) (challE_hooksFSL_eq cka prng fs L Δ qep cfg π Δcka mo j)) es
  · exact congrFun (congrArg (fun f => (f arg).run) (deliverE_hooksFSL_eq cka prng fs L maxSkip cfg Δcka mo j)) es
  · exact congrFun (congrArg (fun f => (f arg).run) (injectE_hooksFSL_eq cka prng fs L Δ qep cfg Δcka mo j)) es
  · change (DeliverForge.corrEShifted l _ π P).run es = (DeliverForge.corrEShifted l _ π P).run es
    unfold DeliverForge.corrEShifted; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases href : (es.abort || es.g.win || !es.g.corrAllowed P)
    · simp [href]
    · simp only [href, Bool.false_eq_true, ↓reduceIte]
      by_cases hdoom :
        (π.leakDoom es.g (DeliverForge.afterCorrShifted l es.g P) || π.corrDoom es.g P)
      · simp [hdoom]
      · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, run_liftH_bind,
          hooksFSL_reveal_eq cka prng fs L Δcka mo j es.g P (es.g.st P) (hVR P)]
  · exact congrFun (congrArg (fun f => (f arg).run)
      (deliverForgeE_hooksFSL_eq cka prng fs L Δ qep cfg Δcka mo j)) es

theorem implEDFShifted_fs_inv [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    {L B q Δ qep maxSkip : ℕ} (l : ℕ) (cfg : Config M) (π : Policy) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (es : FSES) (q_df : (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hInv : FSEngineInv L B (q + 1) es) :
    ∀ res ∈ support
      ((DeliverForge.implEDFShifted l (hooksFS cka prng fs Δcka mo j)
        Δ qep maxSkip cfg π (.inr q_df)).run es),
      FSEngineInv L B q res.2 := by
  have hInvQ : FSEngineInv L B q es := hInv.mono (Nat.le_succ q)
  have hSmQ : SMEngineInv L B q es.g := hInv.sm.mono (Nat.le_succ q)
  rcases q_df with ((((arg | arg) | arg) | arg) | P) | arg
  · exact transmitE_fs_inv cka prng fs π Δcka mo j es arg hInv
  · exact challE_fs_inv cka prng fs cfg π Δcka mo j es arg hInv
  · exact deliverE_fs_inv cka prng fs cfg Δcka mo j es arg hInv
  · exact injectE_fs_inv cka prng fs cfg Δcka mo j es arg hInv
  · refine corrEShifted_support (hooksFS cka prng fs Δcka mo j) l π es P (FSEngineInv L B q)
      (fun _ => ⟨hSmQ, hInvQ.table_le, hInvQ.sessions_le, hInvQ.fsTrans_le,
        hInvQ.tcur_le, hInvQ.vR_none_of_gt⟩) (fun revRes h' hrev => ?_)
    have hPres := fsReveal_preserve cka prng fs Δcka mo j es.h es.g P (es.g.st P) (revRes, h') hrev
    cases revRes <;>
      exact ⟨by first | exact hSmQ | exact hInv.sm.afterCorrShifted l P,
        by dsimp only; rw [hPres.1]; exact hInvQ.table_le,
        by dsimp only; rw [hPres.2.1]; exact hInvQ.sessions_le,
        by dsimp only; rw [hPres.2.2]; exact hInvQ.fsTrans_le,
        hInvQ.tcur_le, hInvQ.vR_none_of_gt⟩
  · exact deliverForgeE_fs_inv cka prng fs cfg Δcka mo j es arg hInv

/-- Costed `DeliverForge.redFSAuthDFShifted` reduction over `SM.specDF`. -/
@[expose] def redFSAuthDFShiftedProg (L B Δcka qep maxSkip j l tStar : ℕ) :
    CostedReduction OO II
      (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := esTyFS
  init := rdsl [_u] do
    es ← initFSEStateC L (raw ⟨true, some (l - 1), tStar⟩) j false
    return ((), es)
  handle := rdsl [es, q] do
    implECDFShifted (hooksFSC L B Δcka (raw ⟨true, some (l - 1), tStar⟩) j) L l (raw (2 + Δcka)) qep maxSkip
      (modeCfgEC OO (raw ⟨true, some (l - 1), tStar⟩))
      (raw (⟨true, some (l - 1), tStar⟩ : Mode).policy) es q
  finish := rdsl [_es, _b] do
    sample (O := OO) (I := II) CKASamp.bit ()

theorem redFSAuthDFShiftedProg_totalCost (L B Δcka qep maxSkip j l tStar q : ℕ) :
    (withAll redFSAuthDFShiftedProg L B Δcka qep maxSkip j l tStar).totalCost q =
      (withAll initFSEStateC L (⟨true, some (l - 1), tStar⟩) j
        (.bool false : Expr OO [.unit] .bool)).cost + 7 +
        q * ((implECDFShifted (I' := II)
          (Γ' := [esTyFS, ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E])
          (withSmps hooksFSC L B Δcka (⟨true, some (l - 1), tStar⟩) j)
          L l (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨true, some (l - 1), tStar⟩)
          (⟨true, some (l - 1), tStar⟩ : Mode).policy .v0 .v1).cost + 13) := by
  simp only [CostedReduction.totalCost, redFSAuthDFShiftedProg, prngSMCodecDF, ckaSMCodecDF,
    fsaeadHeaderAdIface, prngSamplers, ckaSamplers, Comp.cost, Expr.cost]
  have hV0 : (Expr.v0 : Expr OO [esTyFS, .unit] esTyFS).cost = 1 := rfl
  rw [hV0, max_eq_right (by omega)]; omega

end HooksFSCDFShifted

/-! ### Shifted CKA hooks -/

@[expose, reducible] def ckaShiftedHsTy : Ty S :=
  .prod ckaHsTy (.prod (.opt (.base .γ)) (.opt (.base .γ)))

@[expose] def ckaShiftedHsEnc (s : DeliverForge.CKAStateShifted Γ T I) :
    (@ckaShiftedHsTy KC Γ CCoins T I KR RSt K SS RS M E).denote :=
  (s.base.cache, s.γPre .A, s.γPre .B)

@[expose, reducible] def ckaShiftedEsTy : Ty S :=
  esTy ckaVpTy ckaShiftedHsTy

section HooksCKACDFShifted

local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "shHs" => ckaShiftedHsTy
local notation "CG" => cGsTy ckaVpTy
local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)
local notation "opO" => Expr.op (O := OO)

@[expose] def ckaShiftedSetCache {Γ'} (hE : Ex Γ' shHs) (tE : Ex Γ' .nat)
    (vE : Ex Γ' (.opt (.prod (.base .t) (.base .i)))) : Ex Γ' shHs :=
  rdslExpr => (tset hE.1 tE vE, hE.2)

@[expose] def ckaShiftedSetΓPre {Γ'} (hE : Ex Γ' shHs) (pE : Ex Γ' .bool)
    (γE : Ex Γ' (.opt (.base .γ))) : Ex Γ' shHs :=
  rdslExpr => (hE.1, pSet hE.2 pE γE)

@[expose] def ckaShiftedStartSendC (l : ℕ) {Γ'} (hE : Ex Γ' shHs) (_ctxE : Ex Γ' CG)
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat) (γvE : Ex Γ' (.opt (.base .γ)))
    (σE : Ex Γ' (.base .sig)) (rE : Ex Γ' (.opt (.base .ccoins))) :
    Comp OO II Γ' (.prod (.opt (.prod (.opt (.base .γ)) (.prod (.base .t) (.prod (.base .sig) (.base .ss))))) shHs) :=
  rdsl do
    (h0, p0, t0, γv0, σ0, r0) ← return (hE, pE, tE, γvE, σE, rE)
    match γv0 with
    | none =>
      tiOpt ← (match r0 with
        | none =>
          if t0 == nat (l + 1) then query (I := II) CKATag.chall p0 else query (I := II) CKATag.send p0
        | some coins => query (I := II) CKATag.sendBad (p0, coins) :
          Comp OO II _ (.opt (.prod (.base .t) (.base .i))))
      match tiOpt with
      | none => return (none, h0)
      | some (T', Ik) =>
        let h1 := ckaShiftedSetCache h0 t0 (some (T', Ik))
        let pOut := opO CKAOp.prngUp (σ0, Ik)
        let ss := opO CKAOp.fsInitSender pOut.2
        if leN (nat (l + 2)) t0 then
          γOpt ← query (I := II) CKATag.corr p0
          match γOpt with
          | none => return (none, h1)
          | some γ' => return (some (some γ', T', pOut.1, ss), h1)
        else if leN (t0 + 1) (nat l) then
          γOpt ← query (I := II) CKATag.corr p0
          match γOpt with
          | none => return (none, h1)
          | some γ' => return (some (none, T', pOut.1, ss), ckaShiftedSetΓPre h1 p0 (some γ'))
        else return (some (none, T', pOut.1, ss), h1)
    | some γ =>
      coins ← (match r0 with | none => sample (I := II) CKASamp.ccoins () | some c => pure c :
        Comp OO II _ (.base .ccoins))
      let cOut := opO CKAOp.ckaSend (γ, coins)
      let T' := cOut.2.1
      let Ik := cOut.2.2
      let h1 := ckaShiftedSetCache h0 t0 (some (T', Ik))
      let pOut := opO CKAOp.prngUp (σ0, Ik)
      let ss := opO CKAOp.fsInitSender pOut.2
      return (some (some cOut.1, T', pOut.1, ss), h1)

@[expose] def ckaShiftedStartRecvC (tStar : ℕ) {Γ'} (hE : Ex Γ' shHs) (_ctxE : Ex Γ' CG)
    (_pE : Ex Γ' .bool) (tE : Ex Γ' .nat) (γvE : Ex Γ' (.opt (.base .γ)))
    (σE : Ex Γ' (.base .sig)) (tnE : Ex Γ' (.base .t)) :
    Comp OO II Γ' (.prod (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs))))) shHs) :=
  rdsl do return (ckaStartRecvAnsE (raw ⟨true, none, tStar⟩) hE.1 tE γvE σE tnE, hE)

@[expose] def ckaShiftedFsSendC {Γ'} (hE : Ex Γ' shHs) (_ctxE : Ex Γ' CG) (_pE : Ex Γ' .bool)
    (_tE : Ex Γ' .nat) (ssE : Ex Γ' (.base .ss)) (hdrE : Ex Γ' hdrTy) (mE : Ex Γ' (.base .msg))
    (_pairE : Ex Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    Comp OO II Γ' (.prod (.opt (.prod (.base .ss) (.base .ct))) shHs) :=
  rdsl do return (some (opO CKAOp.fsSend (ssE, hdrE, mE)), hE)

@[expose] def ckaShiftedFsRecvC (B : ℕ) {Γ'} (hE : Ex Γ' shHs) (_ctxE : Ex Γ' CG) (_pE : Ex Γ' .bool)
    (_tE : Ex Γ' .nat) (rsE : Ex Γ' (.base .rs)) (hdrE : Ex Γ' hdrTy) (eE : Ex Γ' (.base .ct))
    (_recE : Ex Γ' (.opt cRecTy)) :
    Comp OO II Γ' (.prod (.opt (.opt (.prod (.base .rs) (.prod .nat (.base .msg))))) shHs) :=
  rdsl do return (some (opO (CKAOp.fsReceive B) (rsE, hdrE, eE)), hE)

@[expose] def ckaShiftedCommitC (l : ℕ) {Γ'} (hE : Ex Γ' shHs) (_ctxE : Ex Γ' CG)
    (pE : Ex Γ' .bool) (oldE newE : Ex Γ' ckaVpTy) : Comp OO II Γ' (.prod (.opt ckaVpTy) shHs) :=
  rdsl do
    (h0, p0, old0, new0) ← return (hE, pE, oldE, newE)
    if lt (vpTcurNat old0) (vpTcurNat new0) && (!(isSomeE (vpΓ old0))) then
      rOpt ← query (I := II) CKATag.receive p0
      match rOpt with
      | none => return (none, h0)
      | some _ =>
        if leN (nat (l + 2)) (vpTcurNat new0) then
          γOpt ← query (I := II) CKATag.corr p0
          match γOpt with
          | none => return (none, h0)
          | some γ' => return (some (vpSetΓ new0 (some γ')), h0)
        else if leN (vpTcurNat new0 + 1) (nat l) then
          γOpt ← query (I := II) CKATag.corr p0
          match γOpt with
          | none => return (none, h0)
          | some γ' => return (some new0, ckaShiftedSetΓPre h0 p0 (some γ'))
        else return (some new0, h0)
    else return (some new0, h0)

@[expose] def ckaShiftedRevealC (l : ℕ) {Γ'} (hE : Ex Γ' shHs) (_ctxE : Ex Γ' CG)
    (pE : Ex Γ' .bool) (vpE : Ex Γ' ckaVpTy) : Comp OO II Γ' (.prod (.opt psTy) shHs) :=
  rdsl do
    (h0, p0, vp0) ← return (hE, pE, vpE)
    optΓ ← (match vpΓ vp0 with
      | none =>
        if leN (vpTcurNat vp0 + 1) (nat l) then pure (pGet h0.2 p0) else query (I := II) CKATag.corr p0
      | some γ0 => pure (some γ0) : Comp OO II _ (.opt (.base .γ)))
    match optΓ with
    | none => return (none, h0)
    | some γ => return (some (realPartyE vp0 γ (vpRoot vp0) (vpVS vp0) (vpVR vp0)), h0)

/-- Costed `HooksC` bundle for `redCKAAuthDFShifted`. -/
@[expose] def hooksCKAShiftedC (B l tStar : ℕ) :
    HooksC OO II (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ckaShiftedHsTy where
  startSend := ckaShiftedStartSendC l
  startRecv := ckaShiftedStartRecvC tStar
  fsSend := ckaShiftedFsSendC
  fsRecv := ckaShiftedFsRecvC B
  commit := ckaShiftedCommitC l
  reveal := ckaShiftedRevealC l

@[simp] theorem run_liftCShifted_bind {α β : Type}
    (x : CKA.AdversaryComp Γ CCoins T I α)
    (k : α → HM (CKA.spec Γ CCoins T I) (DeliverForge.CKAStateShifted Γ T I) β)
    (h : DeliverForge.CKAStateShifted Γ T I) :
    (DeliverForge.liftCShifted x >>= k).run h = x >>= fun a => (k a).run h := by
  simp [DeliverForge.liftCShifted, StateT.run_bind, StateT.run_lift, bind_map_left]

@[simp] theorem run_lift_bind_shifted {α β : Type}
    (x : CKA.AdversaryComp Γ CCoins T I α)
    (k : α → HM (CKA.spec Γ CCoins T I) (DeliverForge.CKAStateShifted Γ T I) β)
    (h : DeliverForge.CKAStateShifted Γ T I) :
    (StateT.lift x >>= k).run h = x >>= fun a => (k a).run h :=
  run_liftCShifted_bind x k h

private theorem caseOpt_eval {S' : Sig} {O' : Ops S'} {Γ' : List (Ty S')} {a b : Ty S'}
    (e : Expr O' Γ' (.opt a)) (n : Expr O' Γ' b) (s : Expr O' (a :: Γ') b) (ρ : Env Γ') :
    (Expr.caseOpt e n s).eval ρ =
      match e.eval ρ with
      | none => n.eval ρ
      | some x => s.eval (.cons x ρ) := rfl

@[simp] private theorem v0_eval_cons {S' : Sig} {O' : Ops S'} {Γ' : List (Ty S')} {a : Ty S'}
    (x : a.denote) (ρ : Env Γ') :
    (Expr.v0 (O := O')).eval (Env.cons x ρ) = x := rfl

private theorem ckaShiftedSetCache_eval {Γ'}
    (hE : Expr OO Γ' ckaShiftedHsTy) (tE : Expr OO Γ' .nat)
    (vE : Expr OO Γ' (.opt (.prod (.base .t) (.base .i)))) (ρ : Env Γ')
    (h : DeliverForge.CKAStateShifted Γ T I) (hh : hE.eval ρ = ckaShiftedHsEnc h) :
    (withOps ckaShiftedSetCache hE tE vE).eval ρ =
      ckaShiftedHsEnc
        { h with base :=
            { h.base with cache := Function.update h.base.cache (tE.eval ρ) (vE.eval ρ) } } := by
  unfold ckaShiftedSetCache ckaShiftedHsEnc
  rw [pair_eval, tset_eval_eq_update (.fst hE) tE vE ρ]
  simp [Expr.eval, hh, ckaShiftedHsEnc]

theorem ckaShiftedSetΓPre_eval {Γ'}
    (hE : Expr OO Γ' ckaShiftedHsTy) (pE : Expr OO Γ' .bool)
    (γE : Expr OO Γ' (.opt (.base .γ))) (ρ : Env Γ')
    (h : DeliverForge.CKAStateShifted Γ T I) (P : Party)
    (hh : hE.eval ρ = ckaShiftedHsEnc h) (hp : pE.eval ρ = partyEnc P) :
    (withOps ckaShiftedSetΓPre hE pE γE).eval ρ =
      ckaShiftedHsEnc { h with γPre := Function.update h.γPre P (γE.eval ρ) } := by
  unfold ckaShiftedSetΓPre ckaShiftedHsEnc
  have h1 : (Expr.fst hE).eval ρ = h.base.cache := by simp [Expr.eval, hh, ckaShiftedHsEnc]
  have h2 : (Expr.snd hE).eval ρ = (h.γPre .A, h.γPre .B) := by
    simp [Expr.eval, hh, ckaShiftedHsEnc]
  rw [pair_eval, h1, pSet_eval (.snd hE) pE γE ρ h.γPre P h2 hp]

section ShiftedEval
variable [DecidableEq T] [SampleableType CCoins]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
  (fs : FSAEADScheme K SS RS (Header T) M E)
local notation "shEnc" => ckaShiftedHsEnc
local notation "shSt" => DeliverForge.CKAStateShifted Γ T I
local notation "shHk" => DeliverForge.hooksCKAShifted cka prng fs
local notation "Ctx'" => Ctx (Option Γ) T RSt SS RS M E
local macro "supp_pure" h:ident : tactic =>
  `(tactic| simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq, Option.some.injEq] at $h:ident)

private theorem ckaShiftedStartSendC_eval (hSend : ckaSend = cka.send) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (l tStar : ℕ) {Γ'} (hE : Ex Γ' shHs) (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (γvE : Ex Γ' (.opt (.base .γ))) (σE : Ex Γ' (.base .sig)) (rE : Ex Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ') (h : shSt) (ctx : Ctx') (P : Party)
    (hh : hE.eval ρ = shEnc h) (hp : pE.eval ρ = partyEnc P) :
    (withSmps ckaShiftedStartSendC l hE ctxE pE tE γvE σE rE).eval ρ =
      Prod.map id shEnc <$> ((shHk l tStar).startSend ctx P (tE.eval ρ) (γvE.eval ρ) (σE.eval ρ) (rE.eval ρ)).run h := by
  dsimp only [ckaShiftedStartSendC, DeliverForge.hooksCKAShifted]; rw [eval_bind_ret]
  set t := tE.eval ρ; set γv := γvE.eval ρ; set σ := σE.eval ρ; set r := rE.eval ρ
  rw [show (Expr.pair hE (.pair pE (.pair tE (.pair γvE (.pair σE rE))))).eval ρ =
      (shEnc h, partyEnc P, t, γv, σ, r) by simp [Expr.eval, hh, hp, t, γv, σ, r]]
  set ρ₁ := Env.cons (t := .prod shHs (.prod .bool (.prod .nat
    (.prod (.opt (.base CKASort.γ)) (.prod (.base CKASort.sig) (.opt (.base CKASort.ccoins)))))))
    (shEnc h, partyEnc P, t, γv, σ, r) ρ
  rw [eval_caseOpt, show (Expr.fst (.snd (.snd (.snd (Expr.v0 (O := OO)))))).eval ρ₁ = γv from rfl]
  rcases γv with _ | γ
  · dsimp only; rw [eval_bind, eval_caseOpt,
      show (Expr.snd (.snd (.snd (.snd (.snd (Expr.v0 (O := OO))))))).eval ρ₁ = r from rfl]
    rcases r with _ | c <;>
    (dsimp only; first
      | (rw [eval_ite, show (Expr.eqN (.fst (.snd (.snd (Expr.v0 (O := OO)))))
            (.nat (l + 1))).eval ρ₁ = decide (t = l + 1) from rfl]
         by_cases hteq : t = l + 1 <;> first
           | rw [ite_eq_left (decide_eq_true hteq), ite_eq_left hteq, query_chall_eval _ ρ₁ P rfl, run_liftCShifted_bind, map_bind]
           | rw [ite_eq_right (by simp [hteq]), ite_eq_right hteq, query_send_eval _ ρ₁ P rfl, run_liftCShifted_bind, map_bind])
      | (have hbad : (Expr.pair (.fst (.snd (Expr.v1 (O := OO)))) .v0).eval (Env.cons (t := _) c ρ₁) = (partyEnc P, c) := rfl
         simp only [query_sendBad_eval _ _ P c hbad, run_liftCShifted_bind, map_bind])) <;>
    ( refine bind_congr fun ans => ?_
      rcases ans with _ | ⟨T', Ik⟩
      · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
      · simp only [eval_caseOpt, DeliverForge.cacheCShifted, StateT.run_bind, StateT.run_modify, pure_bind]
        set ρ₂ := Env.cons (t := .prod (.base CKASort.t) (.base CKASort.i)) (T', Ik)
          (Env.cons (t := .opt (.prod (.base CKASort.t) (.base CKASort.i))) (some (T', Ik)) ρ₁)
        change (Comp.ite _ _ _).eval ρ₂ = _
        rw [eval_ite, show (leN (.nat (l + 2)) (.fst (.snd (.snd (Expr.v2 (O := OO)))))).eval ρ₂ =
            decide (l + 2 ≤ t) by rw [leN_eval]; rfl]
        by_cases hfin : l + 2 ≤ t
        · simp only [hfin, decide_true, ↓reduceIte, eval_bind, run_liftCShifted_bind, map_bind]
          rw [query_corr_eval (.fst (.snd .v2)) ρ₂ P rfl]; refine bind_congr fun γ? => ?_
          rcases γ? with _ | γ'
          · simp only [eval_caseOpt, v0_eval_cons, eval_ret, pair_eval, StateT.run_pure, map_pure, Prod.map, id_eq]
            congr 2; exact ckaShiftedSetCache_eval _ _ _ _ h rfl
          · simp only [eval_caseOpt, v0_eval_cons, eval_ret, StateT.run_pure, map_pure, Prod.map, id_eq]
            set ρ₃ := Env.cons (t := .base CKASort.γ) γ' (Env.cons (t := .opt (.base CKASort.γ)) (some γ') ρ₂)
            have hC := (withOps ckaShiftedSetCache_eval (.fst .v4) (.fst (.snd (.snd .v4)))
              (.some (.pair (.fst .v2) (.snd .v2))) ρ₃ h rfl)
            simp only [pair_eval, some_eval, hC]
            simp [ρ₃, ρ₂, ρ₁, ckaOps, hPrngUp, hFsInitS, Expr.eval, Expr.v0, Expr.v2, Expr.v4]
        · simp only [hfin, decide_false, Bool.false_eq_true, ↓reduceIte, eval_ite,
            show (leN (.add (.fst (.snd (.snd (Expr.v2 (O := OO))))) (.nat 1)) (.nat l)).eval ρ₂ =
              decide (t + 1 ≤ l) by rw [leN_eval]; rfl]
          by_cases hpre : t + 1 ≤ l
          · simp only [hpre, decide_true, ↓reduceIte, eval_bind, run_liftCShifted_bind, map_bind]
            rw [query_corr_eval (.fst (.snd .v2)) ρ₂ P rfl]; refine bind_congr fun γ? => ?_
            rcases γ? with _ | γ'
            · simp only [eval_caseOpt, v0_eval_cons, eval_ret, pair_eval, StateT.run_pure, map_pure, Prod.map, id_eq]
              congr 2; exact ckaShiftedSetCache_eval _ _ _ _ h rfl
            · simp only [eval_caseOpt, v0_eval_cons, eval_ret, DeliverForge.setγPreShifted,
                StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_pure, Prod.map, id_eq]
              set ρ₃ := Env.cons (t := .base CKASort.γ) γ' (Env.cons (t := .opt (.base CKASort.γ)) (some γ') ρ₂)
              have hC := (withOps ckaShiftedSetCache_eval (.fst .v4) (.fst (.snd (.snd .v4)))
                (.some (.pair (.fst .v2) (.snd .v2))) ρ₃ h rfl)
              have hG := (withOps ckaShiftedSetΓPre_eval _ (.fst (.snd .v4)) (.some .v0) ρ₃
                { h with base := { h.base with cache := Function.update h.base.cache t (some (T', Ik)) } } P hC rfl)
              simp only [pair_eval, some_eval, hG]
              simp [ρ₃, ρ₂, ρ₁, ckaOps, hPrngUp, hFsInitS, Expr.eval, Expr.v0, Expr.v2, Expr.v4]
          · simp only [hpre, decide_false, Bool.false_eq_true, ↓reduceIte, eval_ret, StateT.run_pure, map_pure, Prod.map, id_eq]
            have hC := (withOps ckaShiftedSetCache_eval (.fst .v2) (.fst (.snd (.snd .v2)))
              (.some (.pair (.fst .v0) (.snd .v0))) ρ₂ h rfl)
            simp only [pair_eval, some_eval, hC]
            simp [ρ₂, ρ₁, ckaOps, hPrngUp, hFsInitS, Expr.eval, Expr.v0, Expr.v2])
  · dsimp only; set ρ₂ := Env.cons (t := .base CKASort.γ) γ ρ₁
    rw [eval_bind, eval_caseOpt, show (Expr.snd (.snd (.snd (.snd (.snd (Expr.v1 (O := OO))))))).eval ρ₂ = r from rfl]
    rcases r with _ | c <;>
    (first
      | (have hS : (Comp.sample (O := OO) (I := II) CKASamp.ccoins .unit).eval ρ₂ = sampleT CCoins := by
           simp only [Comp.eval, ckaIface, ckaSamplers, hSampCCoins, sampleT]
           exact Engine.liftP_eq_liftM II (fun _ => rfl) ($ᵗ CCoins)
         simp only [hS, run_lift_bind_shifted, map_bind]; refine bind_congr fun coins => ?_)
      | (simp only [eval_ret, v0_eval_cons, pure_bind]; generalize c = coins)) <;>
    ( simp only [DeliverForge.cacheCShifted, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_pure, Prod.map, id_eq]
      set ρ₃ := Env.cons (t := .base CKASort.ccoins) coins ρ₂
      have hC := (withOps ckaShiftedSetCache_eval (.fst .v2) (.fst (.snd (.snd .v2)))
        (.some (.pair (.fst (.snd (opO CKAOp.ckaSend (.pair .v1 .v0))))
          (.snd (.snd (opO CKAOp.ckaSend (.pair .v1 .v0)))))) ρ₃ h rfl)
      simp only [eval_ret, pair_eval, some_eval, hC]
      simp [ρ₃, ρ₂, ρ₁, ckaOps, hSend, hPrngUp, hFsInitS, Expr.eval, Expr.v0, Expr.v1, Expr.v2])

private theorem ckaShiftedStartRecvC_eval (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitR : fsInitReceiver = fs.initReceiver) (heqT : eqT = (· == ·)) (l tStar : ℕ)
    {Γ'} (hE : Ex Γ' shHs) (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (γvE : Ex Γ' (.opt (.base .γ))) (σE : Ex Γ' (.base .sig)) (tnE : Ex Γ' (.base .t)) (ρ : Env Γ')
    (h : shSt) (ctx : Ctx') (P : Party) (hh : hE.eval ρ = shEnc h) :
    (withSmps ckaShiftedStartRecvC tStar hE ctxE pE tE γvE σE tnE).eval ρ =
      Prod.map id shEnc <$> ((shHk l tStar).startRecv ctx P (tE.eval ρ) (γvE.eval ρ) (σE.eval ρ) (tnE.eval ρ)).run h := by
  rw [show (withSmps ckaShiftedStartRecvC tStar hE ctxE pE tE γvE σE tnE).eval ρ =
      Prod.map id (fun _ => shEnc h) <$>
        (withSmps ckaStartRecvC ⟨true, none, tStar⟩ (.fst hE) ctxE pE tE γvE σE tnE).eval ρ by
      simp [ckaShiftedStartRecvC, ckaStartRecvC, eval_ret, pair_eval, hh, map_pure, Prod.map],
    ckaStartRecvC_eval cka prng fs hRecv hPrngUp hFsInitR heqT 0 ⟨true, none, tStar⟩
      (.fst hE) ctxE pE tE γvE σE tnE ρ h.base ctx P (by simp [Expr.eval, hh, ckaShiftedHsEnc, ckaHsEnc])]
  simp only [hooksCKA, DeliverForge.hooksCKAShifted, Functor.map_map, StateT.run_bind, StateT.run_get, pure_bind]
  rcases h.base.cache (tE.eval ρ) with _ | ⟨Tc, Ik⟩
  · by_cases ht : tE.eval ρ = tStar <;> cases γvE.eval ρ <;> simp [ht, StateT.run_pure, Prod.map]
  · by_cases hEq : Tc = tnE.eval ρ
    · cases γvE.eval ρ <;> simp [hEq, StateT.run_pure, Prod.map]
    · by_cases ht : tE.eval ρ = tStar <;> cases γvE.eval ρ <;> simp [hEq, ht, StateT.run_pure, Prod.map]

private theorem ckaShiftedCommitC_eval (l tStar : ℕ) {Γ'} (hE : Ex Γ' shHs)
    (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool) (oldE newE : Ex Γ' ckaVpTy)
    (ρ : Env Γ') (h : shSt) (ctx : Ctx') (P : Party)
    (old new : VP (Option Γ) T RSt SS RS) (hh : hE.eval ρ = shEnc h) (hp : pE.eval ρ = partyEnc P)
    (hold : oldE.eval ρ = ckaVpEnc old) (hnew : newE.eval ρ = ckaVpEnc new) :
    (withSmps ckaShiftedCommitC l hE ctxE pE oldE newE).eval ρ =
      Prod.map (Option.map ckaVpEnc) shEnc <$> ((shHk l tStar).commit ctx P old new).run h := by
  unfold ckaShiftedCommitC DeliverForge.hooksCKAShifted; dsimp only
  rw [eval_bind_ret, show (Expr.pair hE (.pair pE (.pair oldE newE))).eval ρ =
      (shEnc h, partyEnc P, ckaVpEnc old, ckaVpEnc new) by simp [Expr.eval, hh, hp, hold, hnew]]
  set ρ₁ := Env.cons (t := .prod shHs (.prod .bool (.prod ckaVpTy ckaVpTy)))
    (shEnc h, partyEnc P, ckaVpEnc old, ckaVpEnc new) ρ
  rw [eval_ite, show (Expr.and (.lt (vpTcurNat (.fst (.snd (.snd (Expr.v0 (O := OO))))))
        (vpTcurNat (.snd (.snd (.snd .v0))))) (.not (isSomeE (vpΓ (.fst (.snd (.snd .v0))))))).eval ρ₁ =
      (decide (old.tcur < new.tcur) && old.γ.isNone) by
    rcases old with ⟨_, _, _, _, _ | _, _, _⟩ <;>
      (simp [ρ₁, isSomeE, vpTcurNat, vpΓ, ckaVpEnc, vpTblEnc, vpEnc, Expr.eval, Expr.v0]; try rfl)]
  by_cases hc : (decide (old.tcur < new.tcur) && old.γ.isNone) = true
  · simp only [hc, ↓reduceIte, eval_bind, run_liftCShifted_bind, map_bind]
    rw [query_receive_eval _ ρ₁ P rfl]; refine bind_congr fun rcvRes => ?_
    rcases rcvRes with _ | ⟨⟩
    · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
    · simp only [eval_caseOpt, v0_eval_cons]
      set ρ₂ := Env.cons (t := .unit) () (Env.cons (t := .opt .unit) (some ()) ρ₁)
      change (Comp.ite _ _ _).eval ρ₂ = _
      rw [eval_ite, show (leN (.nat (l + 2)) (vpTcurNat (.snd (.snd (.snd (Expr.v2 (O := OO))))))).eval ρ₂ =
        decide (l + 2 ≤ new.tcur) by rw [leN_eval]; rfl]
      by_cases hfin : l + 2 ≤ new.tcur
      · simp only [hfin, decide_true, ↓reduceIte, eval_bind, run_liftCShifted_bind, map_bind]
        rw [query_corr_eval _ ρ₂ P rfl]; refine bind_congr fun γ? => ?_
        rcases γ? with _ | γ'
        · simp [ρ₂, ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v3]
        · simp only [eval_caseOpt, v0_eval_cons, eval_ret, StateT.run_pure, map_pure, Prod.map, Option.map_some]
          set ρ₃ := Env.cons (t := .base CKASort.γ) γ' (Env.cons (t := .opt (.base CKASort.γ)) (some γ') ρ₂)
          have hS := vpSetΓ_eval (O' := OO) (.snd (.snd (.snd (Expr.v4 (O := OO))))) (.some .v0) ρ₃ new rfl
          simp only [pair_eval, some_eval, hS]; rfl
      · simp only [hfin, decide_false, Bool.false_eq_true, ↓reduceIte, eval_ite,
          show (leN (.add (vpTcurNat (.snd (.snd (.snd (Expr.v2 (O := OO)))))) (.nat 1)) (.nat l)).eval ρ₂ =
            decide (new.tcur + 1 ≤ l) by rw [leN_eval]; rfl]
        by_cases hpre : new.tcur + 1 ≤ l
        · simp only [hpre, decide_true, ↓reduceIte, eval_bind, run_liftCShifted_bind, map_bind]
          rw [query_corr_eval _ ρ₂ P rfl]; refine bind_congr fun γ? => ?_
          rcases γ? with _ | γ'
          · simp [ρ₂, ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v3]
          · simp only [eval_caseOpt, v0_eval_cons, eval_ret, DeliverForge.setγPreShifted,
              StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_pure, Prod.map, Option.map_some]
            set ρ₃ := Env.cons (t := .base CKASort.γ) γ' (Env.cons (t := .opt (.base CKASort.γ)) (some γ') ρ₂)
            have hG := (withOps ckaShiftedSetΓPre_eval (.fst .v4) (.fst (.snd .v4)) (.some .v0) ρ₃ h P rfl rfl)
            simp only [pair_eval, some_eval, hG]; rfl
        · simp [ρ₂, ρ₁, hpre, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v2]
  · simp [ρ₁, hc, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]

private theorem ckaShiftedRevealC_eval (l tStar : ℕ) {Γ'} (hE : Ex Γ' shHs)
    (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool) (vpE : Ex Γ' ckaVpTy)
    (ρ : Env Γ') (h : shSt) (ctx : Ctx') (P : Party) (vp : VP (Option Γ) T RSt SS RS)
    (hh : hE.eval ρ = shEnc h) (hp : pE.eval ρ = partyEnc P) (hvp : vpE.eval ρ = ckaVpEnc vp) :
    (withSmps ckaShiftedRevealC l hE ctxE pE vpE).eval ρ =
      Prod.map (Option.map ckaPsEnc) shEnc <$> ((shHk l tStar).reveal ctx P vp).run h := by
  unfold ckaShiftedRevealC DeliverForge.hooksCKAShifted; dsimp only
  rw [eval_bind_ret, show (Expr.pair hE (.pair pE vpE)).eval ρ = (shEnc h, partyEnc P, ckaVpEnc vp) by
      simp [Expr.eval, hh, hp, hvp]]
  set ρ₁ := Env.cons (t := .prod shHs (.prod .bool ckaVpTy)) (shEnc h, partyEnc P, ckaVpEnc vp) ρ
  have hCont (γ? : Option Γ) :
      (Comp.caseOpt (O := OO) (I := II) .v0 (.ret (.pair .none (.fst .v1)))
        (.ret (.pair (.some (realPartyE (.snd (.snd .v2)) .v0 (vpRoot (.snd (.snd .v2)))
          (vpVS (.snd (.snd .v2))) (vpVR (.snd (.snd .v2))))) (.fst .v2)))).eval
        (Env.cons (t := _) γ? ρ₁) =
      Prod.map (Option.map ckaPsEnc) shEnc <$>
        ((match γ? with | none => pure none | some γ => pure (some (realParty vp γ vp.root vp.vS vp.vR)) :
          HM (CKA.spec Γ CCoins T I) shSt _)).run h := by
    rcases γ? with _ | γ'
    · simp [ρ₁, Comp.eval, StateT.run_pure, Prod.map, Expr.eval, Expr.v0, Expr.v1]
    · simp only [eval_caseOpt, v0_eval_cons, eval_ret, StateT.run_pure, map_pure, Prod.map, Option.map_some]
      set ρ₂ := Env.cons (t := .base CKASort.γ) γ' (Env.cons (t := .opt (.base CKASort.γ)) (some γ') ρ₁)
      have hReal := realPartyE_eval (O' := OO) (.snd (.snd .v2)) .v0 (vpRoot (.snd (.snd .v2)))
        (vpVS (.snd (.snd .v2))) (vpVR (.snd (.snd .v2))) ρ₂ vp rfl
      simp only [pair_eval, some_eval, hReal]; rfl
  rw [eval_bind, eval_caseOpt, show (vpΓ (.snd (.snd (Expr.v0 (O := OO))))).eval ρ₁ = vp.γ from rfl]
  rcases vp.γ with _ | γ
  · rw [eval_ite, show (leN (.add (vpTcurNat (.snd (.snd (Expr.v0 (O := OO))))) (.nat 1)) (.nat l)).eval ρ₁ =
      decide (vp.tcur + 1 ≤ l) by rw [leN_eval]; rfl]
    by_cases hpre : vp.tcur + 1 ≤ l
    · simp only [hpre, decide_true, ↓reduceIte, eval_ret, pure_bind, StateT.run_bind, StateT.run_get]
      rw [show (pGet (.snd (.fst (Expr.v0 (O := OO)))) (.fst (.snd .v0))).eval ρ₁ = h.γPre P by
        cases P <;> simp [ρ₁, pGet, partyEnc, ckaShiftedHsEnc, Expr.eval, Expr.v0]]
      exact hCont (h.γPre P)
    · simp only [hpre, decide_false, Bool.false_eq_true, ↓reduceIte, run_liftCShifted_bind, map_bind]
      rw [query_corr_eval _ ρ₁ P rfl]; exact bind_congr hCont
  · simp only [eval_ret, some_eval, v0_eval_cons, pure_bind, StateT.run_pure]; exact hCont (some γ)

theorem hooksCKAShifted_startRecv_rs (l tStar : ℕ) {VROk : RS → Prop}
    (hInitR : ∀ k, VROk (fs.initReceiver k)) (ctx : Ctx') (P : Party)
    (t : ℕ) (γv : Option Γ) (σ : RSt) (Tn : T) (h : shSt) :
    ∀ res ∈ support (((shHk l tStar).startRecv ctx P t γv σ Tn).run h),
      ∀ γ' σ' rs, res.1 = some (some (γ', σ', rs)) → VROk rs := by
  intro ⟨ans, h'⟩ hmem γ' σ' rs hEq
  subst hEq; unfold DeliverForge.hooksCKAShifted at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem; revert hmem
  (rcases h.base.cache t with _ | ⟨Tc, Ik⟩ <;> intro hmem <;>
   try (by_cases hEq : Tc = Tn <;>
     (simp only [hEq, ↓reduceIte] at hmem
      try (supp_pure hmem; rcases hmem with ⟨⟨rfl, rfl, rfl⟩, rfl⟩; exact hInitR _)))) <;>
  ( split_ifs at hmem
    · rcases γv with _ | γ
      · supp_pure hmem; cases hmem.1
      · supp_pure hmem; rcases hmem with ⟨⟨rfl, rfl, rfl⟩, rfl⟩; exact hInitR _
    · supp_pure hmem; cases hmem.1)

theorem hooksCKAShiftedC_agrees_vr (B l tStar : ℕ) {VROk : RS → Prop}
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive) (heqT : eqT = (· == ·))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hInitR : ∀ k, VROk (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROk rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B) :
    (withOps HooksCAgrees) shEnc (fun _ => True) (HBoundedPost := fun _ => True) (VROk := VROk)
      (withSmps hooksCKAShiftedC B l tStar) (shHk l tStar) where
  hBounded_post _ _ := trivial
  startSend_eval hE ctxE pE tE γE σE rE ρ h ctx P _ hh _ hp :=
    ckaShiftedStartSendC_eval cka prng fs hSend hPrngUp hFsInitS hSampCCoins l tStar hE ctxE pE tE γE σE rE ρ h ctx P hh hp
  startSend_bounded _ _ _ _ _ _ _ _ _ _ := trivial
  startRecv_eval hE ctxE pE tE γE σE tnE ρ h ctx P _ hh _ _ :=
    ckaShiftedStartRecvC_eval cka prng fs hRecv hPrngUp hFsInitR heqT l tStar hE ctxE pE tE γE σE tnE ρ h ctx P hh
  startRecv_bounded _ _ _ _ _ _ _ _ _ _ := trivial
  startRecv_vrOk ctx P t γ σ Tn h _ := hooksCKAShifted_startRecv_rs cka prng fs l tStar hInitR ctx P t γ σ Tn h
  fsSend_eval hE _ _ _ ssE hdrE mE _ ρ h _ _ _ hh _ _ := by
    simp [hooksCKAShiftedC, ckaShiftedFsSendC, DeliverForge.hooksCKAShifted, ckaOps, hFsSend, hh, StateT.run_pure, Prod.map, Expr.eval]
  fsRecv_eval hE _ _ _ rsE hdrE eE _ ρ h _ _ _ _ hVR hh _ _ _ := by
    simp only [hooksCKAShiftedC, ckaShiftedFsRecvC, DeliverForge.hooksCKAShifted, eval_ret,
      ckaOps, hFsRecv, hh, StateT.run_pure, map_pure, Prod.map, id_eq, Expr.eval]
    congr 2; rcases hrc : fs.receive (rsE.eval ρ) (hdrE.eval ρ) (eE.eval ρ) with _ | ⟨rs', i, m⟩
    · rfl
    · simp [Nat.min_eq_left (hFsB _ _ _ _ _ _ hVR hrc)]
  fsRecv_bounded _ _ _ _ _ _ _ _ _ _ _ := trivial
  commit_eval hE ctxE pE oldE newE ρ h ctx P old new _ hh _ hp hold hnew :=
    ckaShiftedCommitC_eval cka prng fs l tStar hE ctxE pE oldE newE ρ h ctx P old new hh hp hold hnew
  reveal_eval hE ctxE pE vpE ρ h ctx P vp _ hh _ hp hvp :=
    ckaShiftedRevealC_eval cka prng fs l tStar hE ctxE pE vpE ρ h ctx P vp hh hp hvp

end ShiftedEval

@[expose] def initCKAShiftedEStateC (l : ℕ) {Γ'} (bE : Ex Γ' .bool) : Comp OO II Γ' ckaShiftedEsTy :=
  rdsl do
    b0 ← return bE
    kr ← sample (I := II) CKASamp.kr ()
    γPreAB ← (if bool (decide (1 ≤ l)) then
      do
        γA ← query (I := II) CKATag.corr (bool (partyEnc .A))
        γB ← query (I := II) CKATag.corr (bool (partyEnc .B))
        return (γA, γB)
    else
      pure (none, none))
    let out := opO CKAOp.prngUp (opO CKAOp.prngInit kr, opO CKAOp.lamI ())
    let parties := mkPartiesE none none out.1 (opO CKAOp.fsInitSender out.2) (opO CKAOp.fsInitReceiver out.2)
    let g0 := cGsInitE parties.1 parties.2 b0
    let h0 := (tconst none, γPreAB)
    return esMk g0 h0 false

@[expose] def initCKAShiftedRaw [SampleableType KR]
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (l : ℕ) (b : Bool) :
    CKA.AdversaryComp Γ CCoins T I
      (EState (VP (Option Γ) T RSt SS RS) M (Header T × E) (DeliverForge.CKAStateShifted Γ T I)) :=
  sampleT KR >>= fun kr =>
  (if 1 ≤ l then do
    let γA? ← CKA.corrQuery (State := Γ) (Coins := CCoins) (Msg := T) (CKey := I) .A
    let γB? ← CKA.corrQuery (State := Γ) (Coins := CCoins) (Msg := T) (CKey := I) .B
    pure (γA?, γB?)
   else pure (none, none)) >>= fun γPreAB =>
  let out := prng.up (prng.init kr) lam
  let (vA, vB) := mkParties (T := T) none none out.1 (fs.initSender out.2) (fs.initReceiver out.2)
  pure
    { g := { st := fun | .A => vA | .B => vB, b := b }
      h := { base := {}, γPre := fun | .A => γPreAB.1 | .B => γPreAB.2 } }

theorem initCKAShiftedEStateC_eval [SampleableType KR]
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (hPrngInit : prngInit = prng.init) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hSampKR : sampKR = ($ᵗ KR : ProbComp KR)) (l : ℕ) {Γ'} (bE : Ex Γ' .bool) (ρ : Env Γ') :
    (withAll initCKAShiftedEStateC l bE).eval ρ =
      esEnc ckaVpEnc ckaShiftedHsEnc <$> initCKAShiftedRaw prng fs lam l (bE.eval ρ) := by
  unfold initCKAShiftedEStateC initCKAShiftedRaw; rw [eval_bind_ret]
  set b := bE.eval ρ; set ρ₁ := Env.cons (t := .bool) b ρ
  rw [eval_bind, map_bind,
    show (Comp.sample (O := OO) (I := II) CKASamp.kr .unit).eval ρ₁ = sampleT KR by
      simp only [Comp.eval, ckaIface, ckaSamplers, hSampKR, sampleT]
      exact Engine.liftP_eq_liftM II (fun _ => rfl) ($ᵗ KR)]
  refine bind_congr fun kr => ?_
  set ρ₂ := Env.cons (t := .base CKASort.kr) kr ρ₁; rw [eval_bind, eval_ite, map_bind]
  have hBranch :
      (if (Expr.bool (O := OO) (decide (1 ≤ l))).eval ρ₂ then
        (Comp.bind (Comp.query (O := OO) (I := II) CKATag.corr (.bool (partyEnc .A)))
          (.bind (Comp.query (O := OO) (I := II) CKATag.corr (.bool (partyEnc .B)))
            (.ret (.pair .v1 .v0)))).eval ρ₂
       else (Comp.ret (O := OO) (I := II) (.pair .none .none)).eval ρ₂) =
      (if 1 ≤ l then do
        let γA? ← CKA.corrQuery (State := Γ) (Coins := CCoins) (Msg := T) (CKey := I) .A
        let γB? ← CKA.corrQuery (State := Γ) (Coins := CCoins) (Msg := T) (CKey := I) .B
        pure (γA?, γB?)
       else pure (none, none)) := by
    by_cases hl : 1 ≤ l
    · simp only [hl, decide_true, ↓reduceIte, Expr.eval, eval_bind]
      rw [query_corr_eval (.bool (partyEnc .A)) ρ₂ .A rfl]
      refine bind_congr fun γA? => ?_
      rw [query_corr_eval (.bool (partyEnc .B)) (Env.cons (t := .opt (.base CKASort.γ)) γA? ρ₂) .B rfl]
      simp [Expr.eval, Expr.v0, Expr.v1]
    · simp [hl, Expr.eval]
  rw [hBranch]; refine bind_congr fun ⟨γA, γB⟩ => ?_
  set ρ₃ := Env.cons (t := .prod (.opt (.base CKASort.γ)) (.opt (.base CKASort.γ))) (γA, γB) ρ₂
  change (Comp.ret _).eval ρ₃ = _; rw [eval_ret, map_pure]
  let Γ₃ : List (Ty S) := (.prod (.opt (.base CKASort.γ)) (.opt (.base CKASort.γ))) :: (.base CKASort.kr) :: .bool :: Γ'
  let prngOutE : Ex Γ₃ (.prod (.base .sig) (.base .k)) := opO CKAOp.prngUp (.pair (opO CKAOp.prngInit .v1) (opO CKAOp.lamI .unit))
  let mkPE := mkPartiesE (γvT := .opt (.base CKASort.γ)) (O' := OO) .none .none
    (.fst prngOutE) (opO CKAOp.fsInitSender (.snd prngOutE)) (opO CKAOp.fsInitReceiver (.snd prngOutE))
  set out := prng.up (prng.init kr) lam
  set pAB := mkParties (T := T) (none : Option Γ) (none : Option Γ) out.1 (fs.initSender out.2) (fs.initReceiver out.2)
  have hMkP' : mkPE.eval ρ₃ = (ckaVpEnc pAB.1, ckaVpEnc pAB.2) := by
    simpa [ρ₃, ρ₂, ρ₁, ckaOps, hPrngInit, hPrngUp, hFsInitS, hFsInitR, out, pAB, Prod.map,
      Expr.eval, Expr.v0, Expr.v1, mkPE, prngOutE] using
      mkPartiesE_eval (γvT := .opt (.base CKASort.γ)) (O' := OO) .none .none
        (.fst prngOutE) (opO CKAOp.fsInitSender (.snd prngOutE)) (opO CKAOp.fsInitReceiver (.snd prngOutE)) ρ₃
  have hGs := cGsInitE_eval ckaVpEnc (O' := OO) (.fst mkPE) (.snd mkPE) .v2 ρ₃ pAB.1 pAB.2
    (by simp [Expr.eval, hMkP']) (by simp [Expr.eval, hMkP'])
  dsimp only [mkPE, prngOutE] at hGs; simp only [esMk, pair_eval, hGs]
  simp [ρ₃, ρ₂, ρ₁, esEnc, ckaShiftedHsEnc, Expr.eval, Expr.v0, Expr.v2]; rfl

theorem initCKAShiftedRaw_inv [SampleableType KR]
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (l : ℕ) (b : Bool)
    {L B qAdv : ℕ} (hqB : qAdv ≤ B) (hB1 : B + 1 ≤ L) (hBB : B * B ≤ L * L) :
    ∀ es₀ ∈ support (initCKAShiftedRaw (Γ := Γ) (CCoins := CCoins) prng fs lam l b),
      SMEngineInv L B qAdv es₀.g ∧ es₀.g.b = b := by
  intro es₀ hmem
  unfold initCKAShiftedRaw at hmem
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
  obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := hmem
  exact ⟨(SMEngineInv.init _ b hB1 hBB).mono hqB, rfl⟩

theorem initCKAShiftedRaw_vrInv [SampleableType KR]
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (l : ℕ) (b : Bool) {VROkStep : ℕ → RS → Prop} {B qAdv : ℕ}
    (hInitR : ∀ k, VROkStep (B - qAdv) (fs.initReceiver k)) :
    ∀ es₀ ∈ support (initCKAShiftedRaw (Γ := Γ) (CCoins := CCoins) prng fs lam l b),
      SMVRInv VROkStep B qAdv es₀.g := by
  intro es₀ hmem P t v hv
  unfold initCKAShiftedRaw at hmem
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
  obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := hmem
  cases P <;> simp only [mkParties] at hv
  · split_ifs at hv; cases hv; exact hInitR _
  · cases hv

/-- Costed `DeliverForge.redCKAAuthDFShifted` reduction over `SM.specDF`. -/
@[expose] def redCKAAuthDFShiftedProg (L B qep maxSkip l tStar : ℕ) :
    CostedReduction OO II
      (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := ckaShiftedEsTy
  init := rdsl [_u] do
    es ← initCKAShiftedEStateC l false
    return ((), es)
  handle := rdsl [es, q] do
    implECDFShifted (hooksCKAShiftedC B l tStar) L l (raw 3) qep maxSkip
      (modeCfgEC OO (raw ⟨true, some (l - 1), tStar⟩))
      (raw (⟨true, some (l - 1), tStar⟩ : Mode).policy) es q
  finish := rdsl [es, _b] do
    return authOutE L (raw 3) (raw (⟨true, some (l - 1), tStar⟩ : Mode).policy) es

section ShiftedQueries
variable {Γ' : List (Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E))}

@[simp] theorem ckaShiftedStartSendC_queries (l : ℕ) (hE : Ex Γ' shHs) (ctxE : Ex Γ' CG)
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat) (γvE : Ex Γ' (.opt (.base .γ)))
    (σE : Ex Γ' (.base .sig)) (rE : Ex Γ' (.opt (.base .ccoins))) :
    (withSmps ckaShiftedStartSendC l hE ctxE pE tE γvE σE rE).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [ckaShiftedStartSendC, Comp.queries]

@[simp] theorem ckaShiftedStartRecvC_queries (tStar : ℕ) (hE : Ex Γ' shHs) (ctxE : Ex Γ' CG)
    (pE : Ex Γ' .bool) (tE : Ex Γ' .nat) (γvE : Ex Γ' (.opt (.base .γ)))
    (σE : Ex Γ' (.base .sig)) (tnE : Ex Γ' (.base .t)) :
    (withSmps ckaShiftedStartRecvC tStar hE ctxE pE tE γvE σE tnE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [ckaShiftedStartRecvC, Comp.queries]

@[simp] theorem ckaShiftedFsSendC_queries (hE : Ex Γ' shHs) (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (ssE : Ex Γ' (.base .ss)) (hdrE : Ex Γ' hdrTy) (mE : Ex Γ' (.base .msg))
    (pairE : Ex Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    (withSmps ckaShiftedFsSendC hE ctxE pE tE ssE hdrE mE pairE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [ckaShiftedFsSendC, Comp.queries]

@[simp] theorem ckaShiftedFsRecvC_queries (B : ℕ) (hE : Ex Γ' shHs) (ctxE : Ex Γ' CG) (pE : Ex Γ' .bool)
    (tE : Ex Γ' .nat) (rsE : Ex Γ' (.base .rs)) (hdrE : Ex Γ' hdrTy) (eE : Ex Γ' (.base .ct))
    (recE : Ex Γ' (.opt cRecTy)) :
    (withSmps ckaShiftedFsRecvC B hE ctxE pE tE rsE hdrE eE recE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [ckaShiftedFsRecvC, Comp.queries]

@[simp] theorem ckaShiftedCommitC_queries (l : ℕ) (hE : Ex Γ' shHs) (ctxE : Ex Γ' CG)
    (pE : Ex Γ' .bool) (oldE newE : Ex Γ' ckaVpTy) :
    (withSmps ckaShiftedCommitC l hE ctxE pE oldE newE).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [ckaShiftedCommitC, Comp.queries]

@[simp] theorem ckaShiftedRevealC_queries (l : ℕ) (hE : Ex Γ' shHs) (ctxE : Ex Γ' CG)
    (pE : Ex Γ' .bool) (vpE : Ex Γ' ckaVpTy) :
    (withSmps ckaShiftedRevealC l hE ctxE pE vpE).queries (fun _ => 1) (fun _ => 0) = 1 := by
  simp [ckaShiftedRevealC, Comp.queries]

@[simp] theorem initCKAShiftedEStateC_queries (l : ℕ) (bE : Ex Γ' .bool) :
    (withSmps initCKAShiftedEStateC l bE).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [initCKAShiftedEStateC, Comp.queries]

end ShiftedQueries

theorem redCKAAuthDFShiftedProg_totalCost (L B qep maxSkip l tStar q : ℕ) :
    (withAll redCKAAuthDFShiftedProg L B qep maxSkip l tStar).totalCost q =
      (withAll initCKAShiftedEStateC l (.bool false : Expr OO [.unit] .bool)).cost + 6 +
        q * ((implECDFShifted (I' := II)
          (Γ' := [ckaShiftedEsTy, ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E])
          (withSmps hooksCKAShiftedC B l tStar)
          L l 3 qep maxSkip (modeCfgEC OO ⟨true, some (l - 1), tStar⟩)
          (⟨true, some (l - 1), tStar⟩ : Mode).policy .v0 .v1).cost + 13) +
        (authOutE (O' := OO) L 3 (⟨true, some (l - 1), tStar⟩ : Mode).policy
          (Expr.v0 : Expr OO [ckaShiftedEsTy, .bool] ckaShiftedEsTy)).cost := by
  simp only [CostedReduction.totalCost, redCKAAuthDFShiftedProg, ckaSMCodecDF, ckaIface,
    Comp.cost, Expr.cost]
  have hV0 : (Expr.v0 : Expr OO [ckaShiftedEsTy, .unit] ckaShiftedEsTy).cost = 1 := rfl
  rw [hV0, max_eq_right (by omega)]; omega

end HooksCKACDFShifted

end CryptoGames.SM.Construction

/-! ## Cost bounds and case-split wrappers -/

namespace CryptoVerification.LibsignalSession

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession ReductionDsl

section ShiftedDeliverForgeCost

variable
  {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local macro "vpT_d" a:term:max b:term:max c:term:max d:term:max : term =>
  `(@SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E $a $b $c $d)
local notation "hdrCt_d" => CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "smqDF_d" => CKA.ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E
local macro "Ex_d" g:term:max t:term:max : term => `(Expr OO_cka $g $t)
local macro "ES_d" a:term:max b:term:max c:term:max d:term:max h:term:max : term =>
  `(SM.Engine.esTy (vpT_d $a $b $c $d) $h)
local macro "withOps_d" f:ident args:term:max* : term =>
  `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) $args*)
local macro "withAll_d" f:ident args:term:max* : term =>
  `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)

private lemma hdrEqE_cost_le {Γ'} (c₁ c₂ : Ex_d Γ' hdrCt_d) :
    (SM.Engine.hdrEqE c₁ c₂).cost ≤ c₁.cost + c₂.cost + 40 := by
  have h1 : max 1 1 = 1 := rfl; have h4 : max 1 4 = 4 := rfl
  simp only [SM.Engine.hdrEqE, SM.Engine.optTEqE, CKA.ckaOps, Expr.cost,
    v0_cost, v1_cost, h1, h4, Nat.reduceAdd]; omega

private lemma deliverForgeEC_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L qep : ℕ)
    (mo : SM.Construction.Mode) (hhk : HooksCostBounded hk H)
    {Γ'} (es : Ex_d Γ' (ES_d γvT svT ssvT rsvT hsT))
    (arg : Ex_d Γ' (.prod .bool (.prod hdrCt_d hdrCt_d))) :
    (SM.Engine.deliverForgeEC hk L 3 qep (SM.Engine.modeCfgEC OO_cka mo) es arg).cost ≤
      es.cost + arg.cost + 3 * H + 650 * L + bits qep + bits mo.tStar + 5010 := by
  have hqep1 := bits_succ_le qep; let vpT := vpT_d γvT svT ssvT rsvT
  let decT : Ty S_cka := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
  let Γ0 : List (Ty S_cka) := .prod (SM.Engine.esTy vpT hsT) (.prod .bool (.prod hdrCt_d hdrCt_d)) :: Γ'
  let Γ1 : List (Ty S_cka) := SM.Engine.cRecTy :: Γ0
  let Γ2 : List (Ty S_cka) := decT :: .opt decT :: .prod (.opt (.opt decT)) hsT :: Γ1
  have hit0 := cInTransitE_cost_le (vpT := vpT) L (Γ' := Γ0)
    (SM.Engine.esG (O' := OO_cka) (.fst .v0)) (SM.otherE (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
  have hit1 := cInTransitE_cost_le (vpT := vpT) L (Γ' := Γ1)
    (SM.Engine.esG (O' := OO_cka) (.fst .v1)) (SM.otherE (.fst (.snd .v1))) (.snd (.snd (.snd .v1)))
  have hcc1 := cCompContainsE_cost_le (O' := OO_cka) (vpT := vpT) L (Γ' := Γ1)
    (SM.Engine.esG (.fst .v1)) (SM.Engine.cRecPos .v0)
  have hhe1 := (withOps_d hdrEqE_cost_le (.fst (.snd (.snd (.v1 : Ex_d Γ1 _)))) (.snd (.snd (.snd (.v1 : Ex_d Γ1 _)))))
  have hvr := vRecvC_cost_le hk H hhk (Γ' := Γ1) (SM.Engine.esH (.fst .v1)) (SM.Engine.esG (.fst .v1)) (.fst (.snd .v1))
    (SM.pGet (SM.Engine.cGsSt (SM.Engine.esG (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd (.snd .v1))) .none
  have htr := cTrivialE_cost_le (O' := OO_cka) (vpT := vpT) L (Γ' := Γ2) (SM.Engine.esG (.fst .v4))
    (.pair (SM.otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  have hcm := commitEC_cost_le hk H L hhk (Γ' := Γ2) (SM.Engine.esSetH (.fst .v4) (.snd .v2))
    (SM.Engine.esG (.fst .v4)) (.fst (.snd .v4)) (SM.pGet (SM.Engine.cGsSt (SM.Engine.esG (.fst .v4))) (.fst (.snd .v4)))
    (.fst .v0) (.pair (SM.otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  have hij := modeCfgEC_injectFullE_cost_le (O' := OO_cka) mo (Γ' := Γ2) (.fst (.snd .v0))
  simp only [esG_cost, esH_cost, esSetH_cost, pGet_cost, cGsSt_cost, cRecPos_cost, otherE_cost,
    Expr.cost, v0_cost, v1_cost, v2_cost, v4_cost, Nat.reduceAdd] at hit0 hit1 hcc1 hhe1 hvr htr hcm hij
  simp only [SM.Engine.deliverForgeEC, SM.orE, SM.isSomeE, SM.Engine.cGsWin, SM.Engine.esMk,
    SM.posEpoch, cRecPos_cost, esG_cost, esAbort_cost, esSetH_cost, esSetG_cost, cGsSetWin_cost,
    Comp.cost, Expr.cost, v0_cost, v1_cost, v2_cost, v3_cost, v4_cost, Nat.reduceAdd]; omega

private lemma implECDF_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L qep maxSkip : ℕ)
    (mo : SM.Construction.Mode) (hhk : HooksCostBounded hk H)
    {Γ'} (es : Ex_d Γ' (ES_d γvT svT ssvT rsvT hsT)) (q : Ex_d Γ' smqDF_d) :
    (SM.Engine.implECDF hk L 3 qep maxSkip (SM.Engine.modeCfgEC OO_cka mo) mo.policy es q).cost ≤
      es.cost + q.cost + 19000 * L + L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
        3 * H + 5 * bits qep + (bits (mo.tL.getD 0) + 3) + 5 * bits mo.tStar + 11 * (maxSkip + 1) + 20050 := by
  let Γ0 : List (Ty S_cka) := .prod (ES_d γvT svT ssvT rsvT hsT) smqDF_d :: Γ'
  have himpl := implEC_cost_le hk H L qep maxSkip mo hhk
    (Γ' := CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E :: Γ0) (.fst .v1) .v0
  have hdf := deliverForgeEC_cost_le hk H L qep mo hhk
    (Γ' := .prod .bool (.prod hdrCt_d hdrCt_d) :: Γ0) (.fst .v1) .v0
  simp only [v0_cost, v1_cost, Expr.cost, Nat.reduceAdd] at himpl hdf
  simp only [SM.Engine.implECDF, Comp.cost, Expr.cost, v0_cost, Nat.reduceAdd]; omega

private lemma cAfterCorrShiftedE_cost_le_cAfterCorrE {O' : Ops S_cka} {vpT : Ty S_cka}
    (L l : ℕ) {Γ'} (s : Expr O' Γ' (SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (SM.Engine.cAfterCorrShiftedE L l s p).cost ≤
      (SM.Engine.cAfterCorrE L s p).cost + 36 * bits l + 650 := by
  have hl1 := bits_mono (Nat.sub_le l 1); have hb1 : bits 1 = 1 := rfl
  simp only [SM.Engine.cAfterCorrShiftedE, SM.Engine.cAfterCorrE, SM.Engine.cGsMk, SM.Engine.cLeakE,
    SM.maxOptE, SM.maxN, SM.leN, SM.boolEq, SM.otherE, SM.pGet, SM.Engine.cRecPos, SM.posSender,
    SM.Engine.cGsSt, SM.Engine.cGsB, SM.Engine.cGsWin, SM.Engine.cGsEpoch, SM.Engine.cGsIdx,
    SM.Engine.cGsTL, SM.Engine.cGsTrans, SM.Engine.cGsChall, SM.Engine.cGsComp, SM.Engine.cGsMaxAcc,
    SM.Engine.cGsLeaks, SM.Engine.cGsCorrs, Expr.cost, v0_cost, v1_cost, v2_cost, hb1,
    Nat.reduceAdd]; omega

private lemma corrECShifted_cost_le_corrEC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L l : ℕ) (π : SM.Engine.Policy)
    {Γ'} (es : Ex_d Γ' (ES_d γvT svT ssvT rsvT hsT)) (p : Ex_d Γ' .bool) :
    (SM.Engine.corrECShifted hk L l π es p).cost ≤
      (SM.Engine.corrEC hk L π es p).cost + 72 * bits l + 1300 := by
  let vpT := vpT_d γvT svT ssvT rsvT
  let Γ0 : List (Ty S_cka) := .prod (SM.Engine.esTy vpT hsT) .bool :: Γ'
  let psT := CKA.ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
  have hac0 := cAfterCorrShiftedE_cost_le_cAfterCorrE (O' := OO_cka) (vpT := vpT) L l
    (Γ' := Γ0) (SM.Engine.esG (.fst .v0)) (.snd .v0)
  have hac1 := cAfterCorrShiftedE_cost_le_cAfterCorrE (O' := OO_cka) (vpT := vpT) L l
    (Γ' := psT :: .prod (.opt psT) hsT :: Γ0) (SM.Engine.esG (.fst .v2)) (.snd .v2)
  simp only [SM.Engine.corrECShifted, SM.Engine.corrEC, SM.Engine.leakDoomE, SM.orE, SM.Engine.esMk,
    Comp.cost, Expr.cost]; omega

private lemma implECDFShifted_cost_le_implECDF {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L l Δ qep maxSkip : ℕ)
    (cfg : SM.Engine.ConfigEC OO_cka) (π : SM.Engine.Policy)
    {Γ'} (es : Ex_d Γ' (ES_d γvT svT ssvT rsvT hsT)) (q : Ex_d Γ' smqDF_d) :
    (SM.Engine.implECDFShifted hk L l Δ qep maxSkip cfg π es q).cost ≤
      (SM.Engine.implECDF hk L Δ qep maxSkip cfg π es q).cost + 72 * bits l + 1300 := by
  let esT := ES_d γvT svT ssvT rsvT hsT
  let smqT := CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
  have hcr := corrECShifted_cost_le_corrEC hk L l π
    (Γ' := .bool :: .prod esT smqT :: smqT :: .prod esT smqDF_d :: Γ') (.fst .v1) .v0
  simp only [SM.Engine.implECDFShifted, SM.Engine.implECDF, SM.Engine.implECShifted,
    SM.Engine.implEC, Comp.cost, Expr.cost]; omega

section HooksCKAShiftedCCost

open Computational.Proofs.GameHop.ReductionDsl.CostUB

private lemma cost_bind_ret_le_costUB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) :
    (Comp.bind (.ret e) k).cost ≤ e.cost + compCostUB k + 2 := by
  have hk := compCost_le_costUB k; simp only [Comp.cost]; omega

private lemma ret_pair_letE_cost_le_costUB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t u v : Ty S}
    (e : Expr O Γ t) (k : Expr O (t :: Γ) u) (r : Expr O Γ v) :
    (Comp.ret (I := I) (.pair (.letE e k) r)).cost ≤ e.cost + r.cost + exprCostUB k + 3 := by
  have hk := exprCost_le_costUB k; simp only [Comp.cost, Expr.cost]; omega

private lemma hooksCKAShiftedC_costBounded (B l tStar : ℕ) :
    HooksCostBounded (withAll_d SM.Construction.hooksCKAShiftedC B l tStar)
      (5 * bits l + bits tStar + (B + 1) + 2030) where
  startSend_le h ctx p t γv σ r := by
    have hl1 := bits_succ_le l
    have hl2 : bits (l + 2) ≤ bits (l + 1) + 1 := bits_succ_le (l + 1)
    have hb1 : bits 1 = 1 := rfl
    dsimp only [SM.Construction.hooksCKAShiftedC, SM.Construction.ckaShiftedStartSendC]
    refine (cost_bind_ret_le_costUB _ _).trans ?_
    simp only [SM.Construction.ckaShiftedSetCache, SM.Construction.ckaShiftedSetΓPre, SM.pSet,
      SM.leN, CKA.ckaIface, CKA.ckaSamplers, CKA.ckaOps, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
      Expr.v3, Expr.v4, dsl_cost, compCostUB, exprCostUB, hb1, Nat.reduceAdd]; omega
  startRecv_le h ctx p t γv σ tn := by
    dsimp only [SM.Construction.hooksCKAShiftedC, SM.Construction.ckaShiftedStartRecvC,
      SM.Construction.ckaStartRecvAnsE]
    refine (ret_pair_letE_cost_le_costUB _ _ _).trans ?_
    simp only [CKA.ckaOps, Expr.cost, Expr.v0, Expr.v1, Expr.v2, dsl_cost, exprCostUB,
      Nat.reduceAdd]; omega
  fsSend_le h ctx p t ss hdr m pair := by
    simp only [SM.Construction.hooksCKAShiftedC, SM.Construction.ckaShiftedFsSendC, CKA.ckaOps,
      Comp.cost, Expr.cost]; omega
  fsRecv_le h ctx p t rs hdr e rec_ := by
    have hB := bits_le_succ B
    simp only [SM.Construction.hooksCKAShiftedC, SM.Construction.ckaShiftedFsRecvC, CKA.ckaOps,
      Comp.cost, Expr.cost]; omega
  commit_le h ctx p old new := by
    have hl1 := bits_succ_le l
    have hl2 : bits (l + 2) ≤ bits (l + 1) + 1 := bits_succ_le (l + 1)
    have hb1 : bits 1 = 1 := rfl
    dsimp only [SM.Construction.hooksCKAShiftedC, SM.Construction.ckaShiftedCommitC]
    refine (cost_bind_ret_le_costUB _ _).trans ?_
    simp only [SM.Construction.ckaShiftedSetΓPre, SM.pSet, SM.isSomeE, SM.leN, SM.Engine.vpTcurNat,
      SM.Engine.vpΓ, SM.Engine.vpSetΓ, SM.Engine.vpMk, SM.Engine.vpId, SM.Engine.vpRoot,
      SM.Engine.vpVS, SM.Engine.vpVR, SM.Engine.vpTcur, CKA.ckaIface, Expr.cost, Expr.v0, Expr.v1,
      Expr.v2, Expr.v3, Expr.v4, dsl_cost, compCostUB, exprCostUB, hb1, Nat.reduceAdd]; omega
  reveal_le h ctx p vp := by
    have hb1 : bits 1 = 1 := rfl
    dsimp only [SM.Construction.hooksCKAShiftedC, SM.Construction.ckaShiftedRevealC]
    refine (cost_bind_ret_le_costUB _ _).trans ?_
    simp only [SM.Engine.realPartyE, SM.Engine.vpMk, SM.Engine.vpId, SM.Engine.vpRoot,
      SM.Engine.vpVS, SM.Engine.vpVR, SM.Engine.vpΓ, SM.Engine.vpTcur, SM.Engine.vpTcurNat,
      SM.leN, SM.pGet, CKA.ckaIface, Expr.cost, Expr.v0, Expr.v1, Expr.v2, dsl_cost, compCostUB,
      exprCostUB, hb1, Nat.reduceAdd]; omega

private lemma initCKAShiftedEStateC_cost_le (l : ℕ) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    (withAll_d SM.Construction.initCKAShiftedEStateC l bE).cost ≤ bE.cost + 800 := by
  dsimp only [SM.Construction.initCKAShiftedEStateC]
  refine (cost_bind_ret_le_costUB _ _).trans ?_
  simp only [SM.Engine.mkPartiesE, SM.Engine.cGsInitE, SM.Engine.cGsMk, SM.Engine.vpMk,
    SM.Engine.esMk, CKA.ckaIface, CKA.ckaSamplers, CKA.ckaOps, Expr.v0, Expr.v1, Expr.v2,
    dsl_cost, Nat.reduceAdd]; omega

end HooksCKAShiftedCCost

private abbrev dfStepBound (q qep : ℕ) : ℕ :=
  let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1)
  25000 * L + L * (3 * bits qep + 60) + 3 * B + 200 * bits qep + 350000

private lemma add_mul_le_ratchetCostBudget_df {q qep a b : ℕ}
    (ha : a ≤ dfStepBound q qep) (hb : b ≤ dfStepBound q qep) :
    a + q * b ≤ ratchetCostBudget q qep := by
  have hstep : a + q * b ≤ (q + 1) * dfStepBound q qep := by
    have := Nat.mul_le_mul_left q hb; rw [Nat.add_mul, Nat.one_mul]; omega
  refine hstep.trans ?_
  unfold ratchetCostBudget dfStepBound; dsimp only
  set M := maxForwardJumps + bits qep; set L := q + 1
  have hmfj : maxForwardJumps = 25000 := rfl; have hbq := one_le_bits qep
  have hB_le : L * (maxForwardJumps + 1) ≤ L * M := Nat.mul_le_mul_left L (by omega)
  have h25000L : 25000 * L ≤ L * M :=
    (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left L (by omega))
  have hL3b : L * (3 * bits qep + 60) ≤ 4 * (L * M) :=
    (Nat.mul_le_mul_left L (show 3 * bits qep + 60 ≤ 4 * M by omega)).trans_eq (by ring)
  have hb_LM : bits qep ≤ L * M :=
    (by omega : bits qep ≤ 1 * M).trans (Nat.mul_le_mul_right M (by omega))
  have h1_LM : 25001 ≤ L * M :=
    (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul (by omega) (by omega))
  exact (Nat.mul_le_mul_left (q + 1) (show _ ≤ 2 ^ 12 * (L * M) by omega)).trans_eq
    (by dsimp [L]; ring)

private abbrev dfHkBound (q qep : ℕ) : ℕ :=
  320 * (q + 1) + 10 * bits qep + (q + 1) * (maxForwardJumps + 1) + 2500

private lemma implECDF_step_slack {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (q qep : ℕ)
    (mo : SM.Construction.Mode) (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ mo.tStar)
    (hhk : HooksCostBounded hk (dfHkBound q qep)) :
    (SM.Engine.implECDF (Γ' := [ES_d γvT svT ssvT rsvT hsT, smqDF_d])
      hk (q + 1) 3 qep maxForwardJumps (SM.Engine.modeCfgEC OO_cka mo) mo.policy .v0 .v1).cost +
      72 * bits qep + 2000 + 13 ≤ dfStepBound q qep := by
  let L := q + 1; have hmfj : maxForwardJumps = 25000 := rfl
  have htStar_b := bits_le_bits_qep_add (x := mo.tStar) (qep := qep) (by omega)
  have htL_b := bits_le_bits_qep_add (x := mo.tL.getD 0) (qep := qep) (by omega)
  have himpl := implECDF_cost_le hk (dfHkBound q qep) L qep maxForwardJumps mo hhk
    (Γ' := [ES_d γvT svT ssvT rsvT hsT, smqDF_d]) .v0 .v1
  simp only [v0_cost, v1_cost] at himpl
  have hmul : L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) ≤ L * (3 * bits qep + 60) :=
    Nat.mul_le_mul_left L (by omega)
  dsimp only [L, dfStepBound, dfHkBound] at himpl hmul ⊢; omega

private lemma implECDF_step_le_dfStepBound {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (q qep : ℕ)
    (mo : SM.Construction.Mode) (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ mo.tStar)
    (hhk : HooksCostBounded hk (dfHkBound q qep)) :
    (SM.Engine.implECDF (Γ' := [ES_d γvT svT ssvT rsvT hsT, smqDF_d])
      hk (q + 1) 3 qep maxForwardJumps (SM.Engine.modeCfgEC OO_cka mo) mo.policy .v0 .v1).cost + 13 ≤
      dfStepBound q qep := by
  have := implECDF_step_slack hk q qep mo htStar htL hhk; omega

private lemma implECDFShifted_step_le_dfStepBound {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (q qep l : ℕ)
    (mo : SM.Construction.Mode) (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ mo.tStar)
    (hl : l ≤ mo.tStar) (hhk : HooksCostBounded hk (dfHkBound q qep)) :
    (SM.Engine.implECDFShifted (Γ' := [ES_d γvT svT ssvT rsvT hsT, smqDF_d])
      hk (q + 1) l 3 qep maxForwardJumps (SM.Engine.modeCfgEC OO_cka mo) mo.policy .v0 .v1).cost +
      13 ≤ dfStepBound q qep := by
  have hl_b := bits_le_bits_qep_add (x := l) (qep := qep) (by omega)
  have hsh := implECDFShifted_cost_le_implECDF hk (q + 1) l 3 qep maxForwardJumps
    (SM.Engine.modeCfgEC OO_cka mo) mo.policy (Γ' := [ES_d γvT svT ssvT rsvT hsT, smqDF_d]) .v0 .v1
  have hsl := implECDF_step_slack hk q qep mo htStar htL hhk; omega

private lemma healEpoch_le_of_getD_le {t : ℕ} {tL : Option ℕ} (htL : tL.getD 0 ≤ t) :
    healEpoch tL ≤ t + 2 := by
  rcases tL with _ | l <;> simp only [Option.getD_none, Option.getD_some, healEpoch] at htL ⊢ <;> omega

section DFProgTotalCost

local macro "Bdf" q:term:max : term => `(($q + 1) * (maxForwardJumps + 1))

private lemma authOutE_le_df {O' : Ops S_cka} {vpT hsT : Ty S_cka} (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) :
    (SM.Engine.authOutE (O' := O') (vpT := vpT) (hsT := hsT) (q + 1) 3
      (⟨true, tL, t⟩ : SM.Construction.Mode).policy (Γ' := [SM.Engine.esTy vpT hsT, .bool]) .v0).cost ≤
      100 * q + 2 * bits qep + 370 := by
  have ht_b := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have htL_b := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have hout := authOutE_cost_le (O' := O') (vpT := vpT) (hsT := hsT) (q + 1)
    (⟨true, tL, t⟩ : SM.Construction.Mode).policy (Γ' := [SM.Engine.esTy vpT hsT, .bool]) .v0
  simp only [v0_cost] at hout; change _ ≤ 1 + (bits (tL.getD 0) + 3) + bits t + 100 * (q + 1) + 255 at hout; omega

private lemma hooksPRNGC_dfHkBound (q qep t : ℕ) (tL : Option ℕ) (ht : t < qep + 2)
    (htL : tL.getD 0 ≤ t) :
    HooksCostBounded (withAll_d SM.Construction.hooksPRNGC (Bdf q) ⟨true, tL, t⟩) (dfHkBound q qep) ∧
    ((withAll_d SM.Construction.initPRNGEStateC) ⟨true, tL, t⟩ (Γ' := [.unit]) (.bool false)).cost ≤
      5 * bits qep + 935 := by
  have htL2 := healEpoch_le_of_getD_le htL; have hmfj : maxForwardJumps = 25000 := rfl
  have ht_b := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have htH_b := bits_le_bits_qep_add (x := healEpoch tL) (qep := qep) (by omega)
  have hinit : ((withAll_d SM.Construction.initPRNGEStateC) ⟨true, tL, t⟩ (Γ' := [.unit]) (.bool false)).cost ≤ _ :=
    initPRNGEStateC_cost_le ⟨true, tL, t⟩ (.bool false)
  simp only [Expr.cost, SM.Construction.Mode.tH] at hinit
  exact ⟨(hooksPRNGC_costBounded _ ⟨true, tL, t⟩).mono
    (by dsimp only [SM.Construction.Mode.tH, dfHkBound]; omega), by omega⟩

private lemma hooksFSC_dfHkBound (q qep j t : ℕ) (tL : Option ℕ) (ht : t < qep + 2)
    (htL : tL.getD 0 ≤ t) (hj : j < q) :
    HooksCostBounded (withAll_d SM.Construction.hooksFSC (q + 1) (Bdf q) 1 ⟨true, tL, t⟩ j)
      (dfHkBound q qep) ∧
    ((withAll_d SM.Construction.initFSEStateC) (q + 1) ⟨true, tL, t⟩ j (Γ' := [.unit]) (.bool false)).cost ≤
      212 * q + 5 * bits qep + 2500 := by
  have htL2 := healEpoch_le_of_getD_le htL; have hmfj : maxForwardJumps = 25000 := rfl
  have ht_b := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have htH_b := bits_le_bits_qep_add (x := healEpoch tL) (qep := qep) (by omega)
  have hinit : ((withAll_d SM.Construction.initFSEStateC) (q + 1) ⟨true, tL, t⟩ j
      (Γ' := [.unit]) (.bool false)).cost ≤ _ := initFSEStateC_cost_le (q + 1) ⟨true, tL, t⟩ j (.bool false)
  simp only [Expr.cost, SM.Construction.Mode.tH] at hinit
  exact ⟨(hooksFSC_costBounded_linear _ _ ⟨true, tL, t⟩ j).mono
    (by dsimp only [SM.Construction.Mode.tH, dfHkBound]; omega), by omega⟩

theorem redCKAAuthDFProg_totalCost_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) :
    (withAll_d SM.Construction.redCKAAuthDFProg (q + 1) (Bdf q) 1 qep maxForwardJumps tL t).totalCost q ≤
      ratchetCostBudget q qep := by
  have htL2 := healEpoch_le_of_getD_le htL; have hmfj : maxForwardJumps = 25000 := rfl
  have ht_b := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have htH_b := bits_le_bits_qep_add (x := healEpoch tL) (qep := qep) (by omega)
  have hhk : HooksCostBounded (withAll_d SM.Construction.hooksCKAC (Bdf q) 1 ⟨true, tL, t⟩) (dfHkBound q qep) :=
    (hooksCKAC_costBounded _ ⟨true, tL, t⟩).mono (by dsimp only [SM.Construction.Mode.tH, dfHkBound]; omega)
  have hout := authOutE_le_df (O' := OO_cka) (vpT := @SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
    (hsT := @SM.Construction.ckaHsTy KC Γ CCoins T I KR RSt K SS RS M E) q qep t tL ht htL
  rw [SM.Construction.redCKAAuthDFProg_totalCost, add_right_comm]
  exact add_mul_le_ratchetCostBudget_df (by dsimp only [dfStepBound, Nat.reduceAdd]; omega)
    (implECDF_step_le_dfStepBound _ q qep ⟨true, tL, t⟩ ht htL hhk)

theorem redPRNGAuthDFProg_totalCost_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) :
    (withAll_d SM.Construction.redPRNGAuthDFProg (q + 1) (Bdf q) 1 qep maxForwardJumps tL t).totalCost q ≤
      ratchetCostBudget q qep := by
  obtain ⟨hhk, hinit⟩ := hooksPRNGC_dfHkBound q qep t tL ht htL
  have hout := authOutE_le_df (O' := OO_cka) (vpT := @SM.Construction.prngVpTy KC Γ CCoins T I KR RSt K SS RS M E)
    (hsT := @SM.Construction.prngHsTy KC Γ CCoins T I KR RSt K SS RS M E) q qep t tL ht htL
  rw [SM.Construction.redPRNGAuthDFProg_totalCost, add_right_comm]
  exact add_mul_le_ratchetCostBudget_df (by dsimp only [dfStepBound, Nat.reduceAdd]; omega)
    (implECDF_step_le_dfStepBound _ q qep ⟨true, tL, t⟩ ht htL hhk)

theorem redFSAuthDFProg_totalCost_le (q qep j t : ℕ) (tL : Option ℕ) (ht : t < qep + 2)
    (htL : tL.getD 0 ≤ t) (hj : j < q) :
    (withAll_d SM.Construction.redFSAuthDFProg (q + 1) (Bdf q) 1 qep maxForwardJumps j tL t).totalCost q ≤
      ratchetCostBudget q qep := by
  obtain ⟨hhk, hinit⟩ := hooksFSC_dfHkBound q qep j t tL ht htL hj
  rw [SM.Construction.redFSAuthDFProg_totalCost]
  exact add_mul_le_ratchetCostBudget_df (by dsimp only [dfStepBound]; omega)
    (implECDF_step_le_dfStepBound _ q qep ⟨true, tL, t⟩ ht htL hhk)

theorem redCKAAuthDFShiftedProg_totalCost_le (q qep l t : ℕ) (ht : t < qep + 2) (hl : l ≤ t) :
    (withAll_d SM.Construction.redCKAAuthDFShiftedProg (q + 1) (Bdf q) qep maxForwardJumps l t).totalCost q ≤
      ratchetCostBudget q qep := by
  have hmo_tL : (some (l - 1)).getD 0 ≤ t := by dsimp; omega
  have hmfj : maxForwardJumps = 25000 := rfl
  have ht_b := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have hl_b := bits_le_bits_qep_add (x := l) (qep := qep) (by omega)
  have hhk : HooksCostBounded (withAll_d SM.Construction.hooksCKAShiftedC (Bdf q) l t) (dfHkBound q qep) :=
    (hooksCKAShiftedC_costBounded _ l t).mono (by dsimp only [dfHkBound]; omega)
  have hinit : ((withAll_d SM.Construction.initCKAShiftedEStateC) l (Γ' := [.unit]) (.bool false)).cost ≤ _ :=
    initCKAShiftedEStateC_cost_le l (.bool false)
  have hout := authOutE_le_df (O' := OO_cka) (vpT := @SM.Construction.ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E)
    (hsT := @SM.Construction.ckaShiftedHsTy KC Γ CCoins T I KR RSt K SS RS M E) q qep t (some (l - 1)) ht hmo_tL
  simp only [Expr.cost] at hinit
  rw [SM.Construction.redCKAAuthDFShiftedProg_totalCost, add_right_comm]
  exact add_mul_le_ratchetCostBudget_df (by dsimp only [dfStepBound]; omega)
    (implECDFShifted_step_le_dfStepBound _ q qep l ⟨true, some (l - 1), t⟩ ht hmo_tL hl hhk)

theorem redPRNGAuthDFShiftedProg_totalCost_le (q qep l t : ℕ) (ht : t < qep + 2) (hl : l ≤ t) :
    (withAll_d SM.Construction.redPRNGAuthDFShiftedProg (q + 1) (Bdf q) 1 qep maxForwardJumps l t).totalCost q ≤
      ratchetCostBudget q qep := by
  have hmo_tL : (some (l - 1)).getD 0 ≤ t := by dsimp; omega
  obtain ⟨hhk, hinit⟩ := hooksPRNGC_dfHkBound q qep t (some (l - 1)) ht hmo_tL
  have hout := authOutE_le_df (O' := OO_cka) (vpT := @SM.Construction.prngVpTy KC Γ CCoins T I KR RSt K SS RS M E)
    (hsT := @SM.Construction.prngHsTy KC Γ CCoins T I KR RSt K SS RS M E) q qep t (some (l - 1)) ht hmo_tL
  rw [SM.Construction.redPRNGAuthDFShiftedProg_totalCost, add_right_comm]
  exact add_mul_le_ratchetCostBudget_df (by dsimp only [dfStepBound, Nat.reduceAdd]; omega)
    (implECDFShifted_step_le_dfStepBound _ q qep l ⟨true, some (l - 1), t⟩ ht hmo_tL hl hhk)

theorem redFSAuthDFShiftedProg_totalCost_le (q qep j l t : ℕ) (ht : t < qep + 2)
    (hl : l ≤ t) (hj : j < q) :
    (withAll_d SM.Construction.redFSAuthDFShiftedProg (q + 1) (Bdf q) 1 qep maxForwardJumps j l t).totalCost q ≤
      ratchetCostBudget q qep := by
  have hmo_tL : (some (l - 1)).getD 0 ≤ t := by dsimp; omega
  obtain ⟨hhk, hinit⟩ := hooksFSC_dfHkBound q qep j t (some (l - 1)) ht hmo_tL hj
  rw [SM.Construction.redFSAuthDFShiftedProg_totalCost]
  exact add_mul_le_ratchetCostBudget_df (by dsimp only [dfStepBound]; omega)
    (implECDFShifted_step_le_dfStepBound _ q qep l ⟨true, some (l - 1), t⟩ ht hmo_tL hl hhk)

end DFProgTotalCost

end ShiftedDeliverForgeCost

end CryptoVerification.LibsignalSession
