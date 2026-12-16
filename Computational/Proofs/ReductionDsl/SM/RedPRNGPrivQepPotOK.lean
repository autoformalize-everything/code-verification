/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedPRNG -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.PotOKEngine
import Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK
import Computational.Proofs.ReductionDsl.SM.GameCosted

/-!
# Epoch-Cap Potential Query Bound for `redPRNGPrivProg`

Proves the unconditional `2 * qep + 2` PRF-PRNG query bound and combines it with
`redPRNGPrivProg_makesAtMostQueries_q3` to obtain
`min (2 + 2 * q) (min (q + 3) (2 * qep + 2))`.
-/

namespace Computational.Proofs.ReductionDsl.SM.RedPRNGPrivQepPotOK

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Ops Env Expr Comp CostedReduction isGameQuery)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CKA (CKASamp CKAOp ckaSMQ ckaHdrCtTy)
open _root_.CryptoGames.PRFPRNG (prngSig prngOps prngIface)
open _root_.CryptoGames.SM
  (Adversary MakesAtMostQueries posTy posEpoch partyEnc partyDec partyDec_partyEnc
   sendsInE otherE pGet maxN_eval orE isSomeE letE_eval pair_eval ite_eval some_eval sendsInE_eval)
open _root_.CryptoGames.SM.Engine
  (ConfigEC Policy modeCfgEC cRecTy cGsTy esG esH esAbort esMk esSetG esSetH esSetAbort
   cGsSt cGsEpoch cGsTrans cGsWin cGsB cGsMk cGsSetStP cGsSetWin cRecPos cRecCt hdrCtEqE
   cLeakE cEpMgmtE cDeleteE cAcceptE cRecordE cAfterCorrE cInTransitE privOutC
   mkPartiesE cGsInitE vpMk vpId vpTcurNat vpSetVS vpSetVR
   vSendStep1C vSendC vRecvStep1C vRecvC commitEC
   transmitEC challEC deliverEC injectEC corrEC implEC eval_bind eval_bind_ret eval_ret)
open _root_.CryptoGames.SM.Construction
  (Header PartyState Mode prngHsTy prngVpTy prngEsTy rootPRNGC rootPRNGC_queries
   prngStartSendC_queries prngFsSendC prngFsRecvC prngCommitC
   prngRevealC_queries hooksPRNGC initPRNGEStateC redPRNGPrivProg)
open Computational.Proofs.ReductionDsl.SM.PotOKEngine
  (PotOKInv potInv_ret potInv_ite potInv_caseOpt potInv_caseSum potInv_simulateQ_handlerImpl_c0
   isQueryBoundP_min ite_fst_eq pGet_eval_st pSet_eval_st
   cLeakE_st cAcceptE_st cGsSetStP_st cGsSetWin_st cRecordE_st cAfterCorrE_st
   esVpPot otherVpPot otherVpPot_add_pGet esVpPot_pSet_eq esVpPot_mk_eq)
open Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK
  (prngIface_fwdU_zero prngStartRecvC_potOKS redPRNGPrivProg_makesAtMostQueries_q3)

section PrngPrivQepPotOK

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

local notation "S" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "vpTyP" => @prngVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "esTyP" => @prngEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hsTyP" => @prngHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "P_prng" => isGameQuery (G := _root_.CryptoGames.PRFPRNG.spec RSt I K)

local syntax:max "prngs!" ident : term
local syntax:max "ckas!" ident : term
local macro_rules
  | `(prngs! $f) =>
    `($f (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))
  | `(ckas! $f) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

private abbrev vpEp (vp : (vpTyP).denote) : ℕ := vp.2.2.2.2.2.2
private abbrev gsVp (g : (cGsTy vpTyP).denote) (p : Bool) : (vpTyP).denote :=
  if p then g.1.2 else g.1.1
private abbrev gsEp (g : (cGsTy vpTyP).denote) (p : Bool) : ℕ :=
  if p then g.2.2.2.1.2 else g.2.2.2.1.1

private def prngPrivPartyCount (P : Party) (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prngPrivPartyCount P e k + (if P.sendsIn (k + 1) && decide (e < k + 1) then 1 else 0)

private theorem prngPrivPartyCount_zero_sum (qep : ℕ) :
    prngPrivPartyCount .A 0 qep + prngPrivPartyCount .B 0 qep = qep := by
  induction qep with
  | zero => rfl
  | succ k ih =>
    have hp : (if Party.A.sendsIn (k + 1) then 1 else 0) +
        (if Party.B.sendsIn (k + 1) then 1 else 0) = 1 := by simp [Party.sendsIn]; split_ifs <;> omega
    simp only [prngPrivPartyCount, Nat.zero_lt_succ, decide_true, Bool.and_true]; omega

private theorem prngPrivPartyCount_anti (P : Party) {e₁ e₂ : ℕ} (hle : e₁ ≤ e₂) (qep : ℕ) :
    prngPrivPartyCount P e₂ qep ≤ prngPrivPartyCount P e₁ qep := by
  induction qep with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [prngPrivPartyCount]; refine Nat.add_le_add ih ?_
    by_cases hk2 : e₂ < k + 1 <;> [simp [Nat.lt_of_le_of_lt hle hk2, hk2]; simp [hk2]]

private theorem prngPrivPartyCount_step (P : Party) (e qep : ℕ)
    (hs : P.sendsIn (e + 1) = true) (hle : e + 1 ≤ qep) :
    prngPrivPartyCount P (e + 1) qep + 1 ≤ prngPrivPartyCount P e qep := by
  induction qep with
  | zero => omega
  | succ k ih =>
    by_cases heq : e = k
    · subst heq; have := prngPrivPartyCount_anti P (Nat.le_succ e) e
      simp [prngPrivPartyCount, hs]; omega
    · have hlt : e + 1 ≤ k := by omega
      have := ih hlt
      have hk1 : e < k + 1 := by omega
      have hk2 : e + 1 < k + 1 := by omega
      simp only [prngPrivPartyCount, hk1, hk2, decide_true, Bool.and_true]; omega

private def prngPrivVpPot (qep : ℕ) (vp : (vpTyP).denote) : ℕ :=
  2 * prngPrivPartyCount (partyDec vp.1) (vpEp vp) qep

private abbrev prngPrivPot (qep : ℕ) (es : (esTyP).denote) : ℕ := esVpPot (prngPrivVpPot qep) es
private abbrev prngPrivOtherPot (qep : ℕ) (stAB : (vpTyP).denote × (vpTyP).denote) (p : Bool) : ℕ :=
  otherVpPot (prngPrivVpPot qep) stAB p

private def prngGsInv (g : (cGsTy vpTyP).denote) : Prop :=
  g.1.1.1 = false ∧ g.1.2.1 = true ∧
  vpEp g.1.1 ≤ g.2.2.2.1.1 ∧ vpEp g.1.2 ≤ g.2.2.2.1.2 ∧
  ∀ r ∈ g.2.2.2.2.2.2.1, r.2.2.1.1 ≤ r.1.2.1

private def prngPrivInv (es : (esTyP).denote) : Prop := es.2.2 = false → prngGsInv es.1

private theorem prngPrivInv_abort {g : (cGsTy vpTyP).denote} {h : (hsTyP).denote} :
    prngPrivInv (g, h, true) := fun hab => by cases hab

@[local simp] private theorem prngPrivInv_esSetAbort {O' : Ops S} {Γ' : List (Ty S)}
    (esE : Expr O' Γ' esTyP) (ρ : Env Γ') : prngPrivInv ((esSetAbort esE (.bool true)).eval ρ) := by
  simp [esSetAbort, letE_eval, esMk, Expr.eval]; exact prngPrivInv_abort

@[local simp] private theorem prngPrivPot_esSetAbort {O' : Ops S} {Γ' : List (Ty S)}
    (qep : ℕ) (esE : Expr O' Γ' esTyP) (ρ : Env Γ') :
    prngPrivPot qep ((esSetAbort esE (.bool true)).eval ρ) = 0 := by
  simp [prngPrivPot, esVpPot, esSetAbort, letE_eval, esMk, Expr.eval, Expr.v0]

@[local simp] private theorem prngPrivInv_esSetH {O' : Ops S} {Γ' : List (Ty S)}
    (esE : Expr O' Γ' esTyP) (hE : Expr O' Γ' hsTyP) (ρ : Env Γ') :
    prngPrivInv ((esSetH esE hE).eval ρ) ↔ prngPrivInv (esE.eval ρ) := by
  simp [prngPrivInv, esSetH, letE_eval, esMk, esG, esAbort, Expr.eval, Expr.v0]

@[local simp] private theorem prngPrivPot_esSetH {O' : Ops S} {Γ' : List (Ty S)}
    (qep : ℕ) (esE : Expr O' Γ' esTyP) (hE : Expr O' Γ' hsTyP) (ρ : Env Γ') :
    prngPrivPot qep ((esSetH esE hE).eval ρ) = prngPrivPot qep (esE.eval ρ) := by
  simp [prngPrivPot, esVpPot, esSetH, letE_eval, esMk, esG, esAbort, Expr.eval, Expr.v0]; rfl

private theorem orE_abort_false {O' : Ops S} {Γ' : List (Ty S)} {α : Ty S}
    {rhs : Expr O' (.prod esTyP α :: Γ') .bool} {es0 : (esTyP).denote} {x : α.denote}
    {ρ : Env Γ'} (h : (orE (esAbort (.fst .v0)) rhs).eval (.cons (es0, x) ρ) = false) :
    es0.2.2 = false := by
  simp only [orE, esAbort, Expr.eval, Expr.v0, Env.get_cons_zero] at h
  cases hb : es0.2.2 <;> [rfl; simp [hb] at h]

private theorem prngGsInv_pGet {g : (cGsTy vpTyP).denote} (hg : prngGsInv g) (p : Bool) :
    (gsVp g p).1 = p ∧ vpEp (gsVp g p) ≤ gsEp g p := by
  cases p <;> simp [gsVp, gsEp, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1]

private theorem prngGsInv_of_fields_eq {g₁ g₂ : (cGsTy vpTyP).denote}
    (hSt : g₁.1 = g₂.1) (hEp : g₁.2.2.2.1 = g₂.2.2.2.1)
    (hTr : ∀ r ∈ g₁.2.2.2.2.2.2.1, r ∈ g₂.2.2.2.2.2.2.1) (hg : prngGsInv g₂) : prngGsInv g₁ :=
  ⟨hSt ▸ hg.1, hSt ▸ hg.2.1, hSt ▸ hEp ▸ hg.2.2.1, hSt ▸ hEp ▸ hg.2.2.2.1,
   fun r hr => hg.2.2.2.2 r (hTr r hr)⟩

private theorem prngGsInv_pSet_ep {g' g : (cGsTy vpTyP).denote} {p : Bool} {vp' : (vpTyP).denote}
    {epA epB : ℕ} (hg : prngGsInv g)
    (hSt : g'.1 = if p then (g.1.1, vp') else (vp', g.1.2))
    (hEp : g'.2.2.2.1 = (epA, epB)) (hId : vp'.1 = p)
    (hA : if p then g.2.2.2.1.1 ≤ epA else vpEp vp' ≤ epA)
    (hB : if p then vpEp vp' ≤ epB else g.2.2.2.1.2 ≤ epB)
    (hTr : ∀ r ∈ g'.2.2.2.2.2.2.1, r.2.2.1.1 ≤ r.1.2.1) : prngGsInv g' := by
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at hSt hA hB
  · exact ⟨by simp [hSt, hId], by simp [hSt, hg.2.1], by simp [hSt, hEp, hA],
      by simp [hSt, hEp]; exact Nat.le_trans hg.2.2.2.1 hB, hTr⟩
  · exact ⟨by simp [hSt, hg.1], by simp [hSt, hId],
      by simp [hSt, hEp]; exact Nat.le_trans hg.2.2.1 hA, by simp [hSt, hEp, hB], hTr⟩

private theorem prngGsInv_ite {c : Prop} [Decidable c] {g₁ g₂ : (cGsTy vpTyP).denote}
    (h₁ : prngGsInv g₁) (h₂ : prngGsInv g₂) : prngGsInv (if c then g₁ else g₂) := by
  by_cases hc : c <;> simp [hc, h₁, h₂]

private theorem cGsSetWin_gsInv {O' : Ops S} {Γ' : List (Ty S)}
    (s : Expr O' Γ' (cGsTy vpTyP)) (w : Expr O' Γ' .bool) (ρ : Env Γ')
    (hg : prngGsInv (s.eval ρ)) : prngGsInv ((cGsSetWin s w).eval ρ) :=
  prngGsInv_of_fields_eq (by simp [cGsSetWin, letE_eval, cGsMk, cGsSt, Expr.eval, Expr.v0])
    (by simp [cGsSetWin, letE_eval, cGsMk, cGsEpoch, Expr.eval, Expr.v0])
    (fun _ hr => by simpa [cGsSetWin, letE_eval, cGsMk, cGsTrans, Expr.eval, Expr.v0] using hr) hg

private theorem cAfterCorrE_gsInv {O' : Ops S} {Γ' : List (Ty S)} (L : ℕ)
    (s : Expr O' Γ' (cGsTy vpTyP)) (p : Expr O' Γ' .bool) (ρ : Env Γ')
    (hg : prngGsInv (s.eval ρ)) : prngGsInv ((cAfterCorrE L s p).eval ρ) :=
  prngGsInv_of_fields_eq (by simp [cAfterCorrE, letE_eval, cGsMk, cGsSt, cLeakE_st, Expr.eval, Expr.v0])
    (by simp [cAfterCorrE, letE_eval, cGsMk, cGsEpoch, cLeakE, Expr.eval, Expr.v0])
    (fun _ hr => by simpa [cAfterCorrE, letE_eval, cGsMk, cGsTrans, cLeakE, Expr.eval, Expr.v0] using hr) hg

private theorem cEpMgmtE_some_priv {O' : Ops S} {Γ' : List (Ty S)} (Δ qep : ℕ)
    (s : Expr O' Γ' (cGsTy vpTyP)) (p bad : Expr O' Γ' .bool) (ρ : Env Γ')
    {s₁ : (cGsTy vpTyP).denote} (hg : prngGsInv (s.eval ρ))
    (h : (cEpMgmtE Δ qep s p bad).eval ρ = some s₁) :
    s₁.1 = (s.eval ρ).1 ∧ prngGsInv s₁ ∧ (gsVp (s.eval ρ) (p.eval ρ)).1 = p.eval ρ ∧
    vpEp (gsVp (s.eval ρ) (p.eval ρ)) ≤ gsEp s₁ (p.eval ρ) ∧
    ((partyDec (gsVp (s.eval ρ) (p.eval ρ)).1).sendsIn (vpEp (gsVp (s.eval ρ) (p.eval ρ)) + 1) = true →
      vpEp (gsVp (s.eval ρ) (p.eval ρ)) + 1 ≤ qep ∧
      vpEp (gsVp (s.eval ρ) (p.eval ρ)) + 1 ≤ gsEp s₁ (p.eval ρ)) := by
  set g := s.eval ρ; set p0 : Bool := p.eval ρ
  obtain ⟨hvpId, hvpEp⟩ := prngGsInv_pGet hg p0
  unfold cEpMgmtE at h; rw [letE_eval, pair_eval, pair_eval, ite_eval] at h
  set ρ₁ := Env.cons (t := .prod (cGsTy vpTyP) (.prod .bool .bool)) (g, p0, bad.eval ρ) ρ
  have hSends : (sendsInE (.fst (.snd (Expr.v0 (O := O'))))
      (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))).eval ρ₁ =
      (partyDec p0).sendsIn (gsEp g p0 + 1) := by
    rw [sendsInE_eval _ _ ρ₁ (partyDec p0) (by simp [ρ₁, Expr.eval, Expr.v0])]
    simp [ρ₁, pGet_eval_st, cGsEpoch, gsEp, Expr.eval, Expr.v0]; rfl
  rw [hSends] at h
  by_cases h1 : (partyDec p0).sendsIn (gsEp g p0 + 1) = true
  · simp only [h1, ↓reduceIte, ite_eval] at h
    have hlt1 : (Expr.lt (.nat qep) (.add (pGet (cGsEpoch (.fst (Expr.v0 (O := O'))))
        (.fst (.snd .v0))) (.nat 1))).eval ρ₁ = decide (qep < gsEp g p0 + 1) := by
      simp [ρ₁, pGet_eval_st, cGsEpoch, gsEp, Expr.eval, Expr.v0]; exact Iff.rfl
    rw [hlt1] at h
    by_cases h2 : qep < gsEp g p0 + 1
    · simp [h2, Expr.eval] at h
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, letE_eval, some_eval, Option.some.injEq] at h
      set s_mid := (Expr.ite _ (cLeakE _ _) (.fst .v0)).eval ρ₁
      have hmid : s_mid.1 = g.1 ∧ s_mid.2.2.2.1 = g.2.2.2.1 ∧ s_mid.2.2.2.2.2.2.1 = g.2.2.2.2.2.2.1 := by
        dsimp only [s_mid]; rw [ite_eval]; split_ifs
        · simp [ρ₁, cLeakE, letE_eval, cGsMk, cGsSt, cGsEpoch, cGsTrans, Expr.eval, Expr.v0]
        · exact ⟨rfl, rfl, rfl⟩
      have hSt : s₁.1 = g.1 := by rw [← h]; simp [cGsMk, cGsSt, Expr.eval, Expr.v0, hmid.1]
      have hEpA : s₁.2.2.2.1 = if p0 then (g.2.2.2.1.1, g.2.2.2.1.2 + 1) else (g.2.2.2.1.1 + 1, g.2.2.2.1.2) := by
        rw [← h]; cases hp0 : p0 <;>
          simp [ρ₁, hp0, cGsMk, cGsEpoch, pSet_eval_st, pGet_eval_st, Expr.eval, Expr.v0, Expr.v1, hmid.2.1]
      have hTr : s₁.2.2.2.2.2.2.1 = g.2.2.2.2.2.2.1 := by rw [← h]; simp [cGsMk, cGsTrans, Expr.eval, Expr.v0, hmid.2.2]
      have h2' : gsEp g p0 + 1 ≤ qep := Nat.le_of_not_lt h2
      refine ⟨hSt, ⟨hSt ▸ hg.1, hSt ▸ hg.2.1, ?_, ?_, fun r hr => hg.2.2.2.2 r (hTr ▸ hr)⟩, hvpId, ?_, fun _ => ?_⟩
      · rw [hSt, hEpA]; cases p0 <;> [exact Nat.le_trans hg.2.2.1 (Nat.le_succ _); exact hg.2.2.1]
      · rw [hSt, hEpA]; cases p0 <;> [exact hg.2.2.2.1; exact Nat.le_trans hg.2.2.2.1 (Nat.le_succ _)]
      · rw [gsEp, hEpA]; cases hp0 : p0 <;> (rw [hp0] at hvpEp; exact Nat.le_trans hvpEp (Nat.le_succ _))
      · rw [gsEp, hEpA]; cases hp0 : p0 <;> (simp only [gsEp, hp0, Bool.false_eq_true, ↓reduceIte] at hvpEp h2' ⊢; omega)
  · have h1f : (partyDec p0).sendsIn (gsEp g p0 + 1) = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte, ite_eval] at h
    have hlt2 : (Expr.lt (.nat qep) (pGet (cGsEpoch (.fst (Expr.v0 (O := O')))) (.fst (.snd .v0)))).eval ρ₁ =
        decide (qep < gsEp g p0) := by simp [ρ₁, pGet_eval_st, cGsEpoch, gsEp, Expr.eval, Expr.v0]; exact Iff.rfl
    rw [hlt2] at h
    by_cases h2 : qep < gsEp g p0
    · simp [h2, Expr.eval] at h
    · simp only [ρ₁, h2, decide_false, Bool.false_eq_true, ↓reduceIte, Expr.eval, Expr.v0,
        Env.get_cons_zero, Option.some.injEq] at h
      subst h; refine ⟨rfl, hg, hvpId, hvpEp, fun hsVp => ?_⟩; rw [hvpId] at hsVp
      have hne : vpEp (gsVp g p0) ≠ gsEp g p0 := fun heq => h1 (heq ▸ hsVp)
      have hlt_ep := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hvpEp hne)
      exact ⟨Nat.le_trans hlt_ep (Nat.le_of_not_lt h2), hlt_ep⟩

private theorem cRecordE_gsInv {O' : Ops S} {Γ' : List (Ty S)} (L Δ : ℕ)
    (s : Expr O' Γ' (cGsTy vpTyP)) (p : Expr O' Γ' .bool) (st' : Expr O' Γ' vpTyP)
    (r : Expr O' Γ' cRecTy) (isChall : Expr O' Γ' .bool) (ρ : Env Γ')
    (hs : prngGsInv (s.eval ρ)) (hp : (st'.eval ρ).1 = p.eval ρ)
    (hstEp : vpEp (st'.eval ρ) ≤ gsEp (s.eval ρ) (p.eval ρ))
    (hr : (r.eval ρ).2.2.1.1 ≤ (r.eval ρ).1.2.1) :
    prngGsInv ((cRecordE L Δ s p st' r isChall).eval ρ) :=
  prngGsInv_pSet_ep (epA := (s.eval ρ).2.2.2.1.1) (epB := (s.eval ρ).2.2.2.1.2)
    hs (cRecordE_st L Δ s p st' r isChall ρ)
    (by simp [cRecordE, letE_eval, cGsMk, cGsEpoch, Expr.eval, Expr.v0, Env.get_cons_zero]) hp
    (by cases hp0 : (p.eval ρ : Bool) <;> simp_all [gsEp])
    (by cases hp0 : (p.eval ρ : Bool) <;> simp_all [gsEp])
    (fun x hx => by
      simp only [cRecordE, letE_eval, cGsMk, cGsTrans, Expr.eval, Expr.v0, Env.get_cons_zero] at hx
      rcases List.mem_cons.mp hx with rfl | hmem; exacts [hr, hs.2.2.2.2 x hmem])

private theorem cInTransitE_some_priv {Γ' : List (Ty S)} (L : ℕ)
    (s : Expr OO Γ' (cGsTy vpTyP)) (qParty : Expr OO Γ' .bool) (c : Expr OO Γ' hdrCtTy)
    (ρ : Env Γ') {r1 : cRecTy.denote} (hg : prngGsInv (s.eval ρ))
    (h : (cInTransitE L s qParty c).eval ρ = some r1) : (c.eval ρ).1.1 ≤ r1.1.2.1 := by
  simp only [cInTransitE, letE_eval, cGsTrans, Expr.eval, Expr.v0, Env.get_cons_zero] at h
  have hpred := List.find?_some h
  have hrLe := hg.2.2.2.2 r1 (List.mem_of_mem_take (List.mem_of_find?_eq_some h))
  simp only [Bool.and_eq_true, hdrCtEqE, letE_eval, cRecCt, Expr.eval, Expr.v0, Expr.v1,
    Env.get_cons_zero, Env.get_cons_succ] at hpred
  exact (of_decide_eq_true hpred.2.1.1) ▸ hrLe

private theorem foldr_filter_acc_mem {α : Type} (ls : List α) (f : α → List α → Bool) {x : α}
    (hx : x ∈ ls.foldr (fun r acc => if f r acc then r :: acc else acc) []) : x ∈ ls := by
  induction ls with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.foldr_cons] at hx; split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | hmem; exacts [List.mem_cons_self, List.mem_cons_of_mem hd (ih hmem)]
    · exact List.mem_cons_of_mem hd (ih hx)

private theorem cDeleteE_trans_mem {O' : Ops S} {Γ' : List (Ty S)} (L : ℕ)
    (s : Expr O' Γ' (cGsTy vpTyP)) (pos : Expr O' Γ' posTy) (ρ : Env Γ')
    {r : cRecTy.denote} (hr : r ∈ ((cDeleteE L s pos).eval ρ).2.2.2.2.2.2.1) :
    r ∈ (s.eval ρ).2.2.2.2.2.2.1 := by
  simp only [cDeleteE, letE_eval, cGsMk, cGsTrans, Expr.eval, Expr.v0, Env.get_cons_zero] at hr
  exact List.mem_of_mem_take (foldr_filter_acc_mem _ _ hr)

local macro "ret_vac1" : tactic =>
  `(tactic| exact potInv_ret (fun _ h => by simp [Expr.eval] at h) (by simp [Expr.eval]))

local macro "ret_keep_priv" hInv:ident "," v:term : tactic =>
  `(tactic| exact potInv_ret (by simpa [Expr.eval, $v:term] using $hInv) (by simp [Expr.eval, $v:term]))

private def prngVSendPrivInv (s0 : (vpTyP).denote) (ep1 : ℕ)
    (res : (Ty.prod (.opt (.prod vpTyP hdrCtTy)) hsTyP : Ty S).denote) : Prop :=
  ∀ vp' ct, res.1 = some (vp', ct) → vp'.1 = s0.1 ∧ vpEp vp' ≤ ep1 ∧ ct.1.1 ≤ ep1

private def prngVSendPrivPost (qep m_other : ℕ)
    (res : (Ty.prod (.opt (.prod vpTyP hdrCtTy)) hsTyP : Ty S).denote) : ℕ :=
  match res.1 with | none => 0 | some (vp', _) => m_other + prngPrivVpPot qep vp'

private theorem vSendC_priv_potOKInv (B qep : ℕ) (tL : Option ℕ) (t : ℕ)
    {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTyP) (ctxE : Expr OO Γ' (cGsTy vpTyP))
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' vpTyP) (mE : Expr OO Γ' (.base .msg))
    (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m_other ep1 : ℕ)
    (hEp0 : vpEp (sE.eval ρ) ≤ ep1)
    (hSendQep : (partyDec (sE.eval ρ).1).sendsIn (vpEp (sE.eval ρ) + 1) = true →
      vpEp (sE.eval ρ) + 1 ≤ qep ∧ vpEp (sE.eval ρ) + 1 ≤ ep1) :
    PotOKInv P_prng (prngVSendPrivInv (sE.eval ρ) ep1) (prngVSendPrivPost qep m_other)
      ((vSendC (prngs! hooksPRNGC B ⟨false, tL, t⟩) hE ctxE pE sE mE pairE rE).eval ρ)
      (m_other + prngPrivVpPot qep (sE.eval ρ)) := by
  unfold vSendC vSendStep1C; rw [eval_bind_ret, eval_bind]
  refine PotOKInv.bindPot (P := P_prng)
    (Inv₁ := fun res : (Ty.prod (.opt vpTyP) hsTyP : Ty S).denote =>
      ∀ s1, res.1 = some s1 → s1.1 = (sE.eval ρ).1 ∧ vpEp s1 ≤ ep1)
    (B₁ := fun res : (Ty.prod (.opt vpTyP) hsTyP : Ty S).denote =>
      match res.1 with | none => 0 | some vp' => m_other + prngPrivVpPot qep vp') ?_ fun _ hInv1 => ?_
  · rw [eval_bind_ret]
    refine potInv_ite (P := P_prng) (fun hs => ?_) (fun _ => potInv_ret
      (fun s1 hs1 => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero, Option.some.injEq] at hs1; subst hs1; exact ⟨rfl, hEp0⟩)
      (by simp [Expr.eval, Expr.v0]))
    rw [sendsInE_eval _ _ _ (partyDec (sE.eval ρ).1) (by simp [vpId, Expr.eval, Expr.v0])] at hs
    simp only [vpTcurNat, Expr.eval, Expr.v0, Env.get_cons_zero] at hs
    obtain ⟨hqep, hep1⟩ := hSendQep hs
    have hStep := prngPrivPartyCount_step (partyDec (sE.eval ρ).1) (vpEp (sE.eval ρ)) qep hs hqep
    rw [eval_bind]
    refine PotOKInv.bindSupp (r := m_other + 2 * prngPrivPartyCount (partyDec (sE.eval ρ).1) (vpEp (sE.eval ρ) + 1) qep)
      (Comp.queryBound_eval P_prng (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) prngIface_fwdU_zero _ _)
      (fun _ _ => potInv_caseOpt (fun _ => by ret_vac1) fun _ _ => potInv_ret
        (fun s1 hs1 => by
          simp only [Expr.eval, Option.some.injEq] at hs1; subst hs1
          exact ⟨by simp [vpMk, vpId, Expr.eval, Expr.v0, Expr.v2],
            by simpa [vpMk, vpTcurNat, vpEp, Expr.eval, Expr.v0, Expr.v2] using hep1⟩)
        (by simp [prngPrivVpPot, vpMk, vpId, vpTcurNat, vpEp, Expr.eval, Expr.v0, Expr.v2]))
      (by simp only [hooksPRNGC, prngStartSendC_queries, prngPrivVpPot]; omega)
  · refine potInv_caseOpt
      (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN
                    exact potInv_ret (fun _ _ h => by simp [Expr.eval] at h) (by simp [prngVSendPrivPost, hN, Expr.eval]))
      fun s1 hS => by
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
        obtain ⟨hs1Id, hs1Ep⟩ := hInv1 s1 hS
        refine potInv_caseOpt
          (fun _ => potInv_ret
            (fun vp' ct hEq => by
              simp only [vpTcurNat, Expr.eval, Expr.v0, Env.get_cons_zero, Option.some.injEq, Prod.mk.injEq] at hEq
              rcases hEq with ⟨rfl, rfl⟩; exact ⟨hs1Id, hs1Ep, hs1Ep⟩)
            (by simp [prngVSendPrivPost, hS, Expr.eval, Expr.v0])) fun _ _ => ?_
        rw [eval_bind]; dsimp only [hooksPRNGC, prngFsSendC]; rw [eval_ret, pure_bind]
        exact potInv_caseOpt (fun hF => by simp [Expr.eval, Expr.v0] at hF) fun _ _ => potInv_ret
          (fun vp' ct hEq => by
            simp only [vpSetVS, letE_eval, vpMk, vpId, vpTcurNat, Expr.eval, Expr.v0, Expr.v3,
              Env.get_cons_zero, Env.get_cons_succ, Option.some.injEq, Prod.mk.injEq] at hEq
            rcases hEq with ⟨rfl, rfl⟩; exact ⟨hs1Id, hs1Ep, hs1Ep⟩)
          (by simp [prngVSendPrivPost, hS, prngPrivVpPot, vpSetVS, letE_eval, vpMk, vpId, vpTcurNat,
                vpEp, Expr.eval, Expr.v0, Expr.v3])

private def prngVRecvPrivInv (s0 : (vpTyP).denote) (t0 : ℕ)
    (res : (Ty.prod (.opt (.opt (.prod vpTyP (.prod .nat (.prod .nat (.base .msg)))))) hsTyP : Ty S).denote) : Prop :=
  ∀ st' t' i' m', res.1 = some (some (st', t', i', m')) →
    st'.1 = s0.1 ∧ t' = t0 ∧ vpEp s0 ≤ vpEp st' ∧ (vpEp st' = vpEp s0 ∨ vpEp st' = t0)

private def prngVRecvPrivPost (qep m_other : ℕ) (s0 : (vpTyP).denote)
    (res : (Ty.prod (.opt (.opt (.prod vpTyP (.prod .nat (.prod .nat (.base .msg)))))) hsTyP : Ty S).denote) : ℕ :=
  match res.1 with
  | none => 0 | some none => m_other + prngPrivVpPot qep s0
  | some (some (st', _, _, _)) => m_other + max (prngPrivVpPot qep s0) (prngPrivVpPot qep st')

local syntax "ret_vac4" (term),* : tactic
local macro_rules
  | `(tactic| ret_vac4) => `(tactic| exact potInv_ret (fun _ _ _ _ h => by simp [Expr.eval] at h) (by simp [prngVRecvPrivPost, Expr.eval]))
  | `(tactic| ret_vac4 $a) => `(tactic| exact potInv_ret (fun _ _ _ _ h => by simp [Expr.eval] at h) (by simp [prngVRecvPrivPost, $a:term, Expr.eval]))
  | `(tactic| ret_vac4 $a, $b) => `(tactic| exact potInv_ret (fun _ _ _ _ h => by simp [Expr.eval] at h) (by simp [prngVRecvPrivPost, $a:term, $b:term, Expr.eval]))

private theorem vRecvC_priv_potOKInv (B qep : ℕ) (tL : Option ℕ) (t : ℕ)
    {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTyP) (ctxE : Expr OO Γ' (cGsTy vpTyP))
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' vpTyP) (cE : Expr OO Γ' hdrCtTy)
    (recE : Expr OO Γ' (.opt cRecTy)) (ρ : Env Γ') (m_other : ℕ) :
    PotOKInv P_prng (prngVRecvPrivInv (sE.eval ρ) (cE.eval ρ).1.1)
      (prngVRecvPrivPost qep m_other (sE.eval ρ))
      ((vRecvC (prngs! hooksPRNGC B ⟨false, tL, t⟩) hE ctxE pE sE cE recE).eval ρ)
      (m_other + prngPrivVpPot qep (sE.eval ρ)) := by
  unfold vRecvC vRecvStep1C; rw [eval_bind_ret]
  refine potInv_ite (fun _ => by ret_vac4) fun _ => ?_
  rw [eval_bind]
  refine PotOKInv.bindPot (P := P_prng)
    (Inv₁ := fun res : (Ty.prod (.opt (.opt vpTyP)) hsTyP : Ty S).denote =>
      ∀ s1, res.1 = some (some s1) → s1.1 = (sE.eval ρ).1 ∧ vpEp (sE.eval ρ) ≤ vpEp s1 ∧
        (vpEp s1 = vpEp (sE.eval ρ) ∨ vpEp s1 = (cE.eval ρ).1.1))
    (B₁ := fun res : (Ty.prod (.opt (.opt vpTyP)) hsTyP : Ty S).denote => match res.1 with
      | none => 0 | some none => m_other + prngPrivVpPot qep (sE.eval ρ)
      | some (some s1) => m_other + max (prngPrivVpPot qep (sE.eval ρ)) (prngPrivVpPot qep s1)) ?_ fun _ hInv1 => ?_
  · rw [eval_bind_ret]
    refine potInv_ite (P := P_prng) (fun ht => ?_) (fun _ => potInv_ret
      (fun s1 hs1 => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero, Option.some.injEq] at hs1; subst hs1; exact ⟨rfl, le_rfl, Or.inl rfl⟩)
      (by simp [Expr.eval, Expr.v0]))
    have hle_c : vpEp (sE.eval ρ) ≤ (cE.eval ρ).1.1 :=
      (of_decide_eq_true ht : ((cE.eval ρ).1.1 : ℕ) = _ + 1) ▸ Nat.le_succ _
    refine potInv_caseOpt (fun _ => by ret_vac1) fun _ _ => ?_
    rw [eval_bind]
    refine PotOKInv.bindSupp ?_ (fun _ _ => potInv_caseOpt (fun _ => by ret_vac1) fun _ _ =>
      potInv_caseOpt (fun _ => by ret_vac1) fun _ _ => potInv_ret
        (fun s1 hs1 => by
          simp only [Expr.eval, Option.some.injEq] at hs1; subst hs1
          exact ⟨by simp [vpMk, vpId, Expr.eval, Expr.v0, Expr.v4],
            by simpa [vpMk, vpEp, Expr.eval, Expr.v0, Expr.v4] using hle_c,
            Or.inr (by simp [vpMk, vpEp, Expr.eval, Expr.v0, Expr.v4])⟩)
        (by have := prngPrivPartyCount_anti (partyDec (sE.eval ρ).1) hle_c qep; dsimp only [vpEp] at this
            simp only [prngPrivVpPot, vpMk, vpId, vpEp, Expr.eval, Expr.v0, Expr.v4,
              Env.get_cons_zero, Env.get_cons_succ]; omega)) (Nat.zero_add _).le
    simpa [hooksPRNGC] using (prngs! prngStartRecvC_potOKS ⟨false, tL, t⟩ _ _ _ _ _ _ _ _ 0).run pure (fun _ => by simp)
  · refine potInv_caseOpt
      (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN; ret_vac4 hN)
      fun _ hS => by
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
        refine potInv_caseOpt
          (fun hIN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hIN; ret_vac4 hS, hIN)
          fun s1 hIS => by
            simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hIS
            obtain ⟨hs1Id, hs1Le, hs1Cases⟩ := hInv1 s1 (by rw [hS, hIS])
            refine potInv_caseOpt (fun _ => by ret_vac4 hS, hIS) fun _ _ => ?_
            rw [eval_bind]; dsimp only [hooksPRNGC, prngFsRecvC]; rw [eval_ret, pure_bind]
            exact potInv_caseOpt (fun hF => by simp [Expr.eval, Expr.v0] at hF) fun _ _ =>
              potInv_caseOpt (fun _ => by ret_vac4 hS, hIS) fun _ _ => potInv_ret
                (fun st' t' i' m' hEq => by
                  simp only [vpSetVR, letE_eval, vpMk, vpId, vpTcurNat, Expr.eval, Expr.v0, Expr.v4,
                    Env.get_cons_zero, Env.get_cons_succ, Option.some.injEq, Prod.mk.injEq] at hEq
                  rcases hEq with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hs1Id, rfl, hs1Le, hs1Cases⟩)
                (by simp [prngVRecvPrivPost, hS, hIS, prngPrivVpPot, vpSetVR, letE_eval,
                      vpMk, vpId, vpTcurNat, vpEp, Expr.eval, Expr.v0, Expr.v4])

private theorem commitEC_priv_potOKInv (L B qep : ℕ) (tL : Option ℕ) (t : ℕ) {Γ' : List (Ty S)}
    (esE : Expr OO Γ' esTyP) (sE : Expr OO Γ' (cGsTy vpTyP)) (pE : Expr OO Γ' .bool)
    (oldE newE : Expr OO Γ' vpTyP) (posE : Expr OO Γ' posTy) (ρ : Env Γ')
    (hNoAbort : (esE.eval ρ).2.2 = false) (hg : prngGsInv (sE.eval ρ))
    (hNewId : (newE.eval ρ).1 = pE.eval ρ)
    (hNewEp : vpEp (newE.eval ρ) ≤ max (gsEp (sE.eval ρ) (pE.eval ρ)) (posE.eval ρ).2.1) :
    PotOKInv P_prng
      (fun res => res.2.2.2 = false ∧ res.1 ≠ none ∧ ∀ s_acc, res.1 = some s_acc → prngGsInv s_acc)
      (fun res => match res.1 with
        | none => prngPrivPot qep res.2 | some s_acc => prngPrivPot qep (s_acc, res.2.2.1, res.2.2.2))
      ((commitEC (prngs! hooksPRNGC B ⟨false, tL, t⟩) L esE sE pE oldE newE posE).eval ρ)
      (prngPrivOtherPot qep (sE.eval ρ).1 (pE.eval ρ) + prngPrivVpPot qep (newE.eval ρ)) := by
  have hsAccInv : prngGsInv ((cGsSetStP (cAcceptE L sE pE newE posE) pE newE).eval ρ) :=
    prngGsInv_pSet_ep hg
      (by cases hp : pE.eval ρ <;> simp [hp, cGsSetStP_st, cAcceptE_st])
      (show ((cGsSetStP (cAcceptE L sE pE newE posE) pE newE).eval ρ).2.2.2.1 =
          ((if (pE.eval ρ : Bool) then (sE.eval ρ).2.2.2.1.1 else max (sE.eval ρ).2.2.2.1.1 (posE.eval ρ).2.1),
           (if (pE.eval ρ : Bool) then max (sE.eval ρ).2.2.2.1.2 (posE.eval ρ).2.1 else (sE.eval ρ).2.2.2.1.2)) by
        cases hp : pE.eval ρ <;>
          simp [hp, cGsSetStP, cAcceptE, cDeleteE, letE_eval, cGsMk, cGsEpoch,
            pSet_eval_st, pGet_eval_st, posEpoch, maxN_eval, Expr.eval, Expr.v0])
      hNewId (by cases hp : pE.eval ρ <;> simp_all [gsEp]) (by cases hp : pE.eval ρ <;> simp_all [gsEp])
      (fun r hr => hg.2.2.2.2 r (cDeleteE_trans_mem L sE posE ρ
        (by simpa [cGsSetStP, cAcceptE, letE_eval, cGsMk, cGsTrans, Expr.eval, Expr.v0] using hr)))
  unfold commitEC; rw [eval_bind_ret, eval_bind]; dsimp only [hooksPRNGC, prngCommitC]
  rw [eval_ret, pure_bind]
  refine potInv_caseOpt (fun h => by simp [Expr.eval, Expr.v0] at h) fun _ hS => by
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero, Option.some.injEq] at hS; subst hS
    refine potInv_ret ⟨by simp [esMk, esAbort, Expr.eval, Expr.v2, hNoAbort],
      by simp [Expr.eval], fun s_acc hEq => by
        simp only [Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Option.some.injEq] at hEq
        have hEq' : s_acc = (cGsSetStP (cAcceptE L sE pE newE posE) pE newE).eval ρ := by
          rw [← hEq]; simp only [cGsSetStP, letE_eval, cGsMk, cGsSt, cGsB, cGsWin,
            cGsEpoch, CryptoGames.SM.Engine.cGsIdx, CryptoGames.SM.Engine.cGsTL, cGsTrans,
            CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsComp,
            CryptoGames.SM.Engine.cGsMaxAcc, CryptoGames.SM.Engine.cGsLeaks,
            CryptoGames.SM.Engine.cGsCorrs, pSet_eval_st, Expr.eval, Expr.v0,
            Env.get_cons_zero, Env.get_cons_succ]
          cases pE.eval ρ <;> rfl
        exact hEq' ▸ hsAccInv⟩ ?_
    simp only [prngPrivPot, esVpPot, esMk, esAbort, cGsSetStP_st, cAcceptE_st,
      Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, hNoAbort, Bool.false_eq_true, ↓reduceIte]
    cases _ : (pE.eval ρ : Bool) <;>
      simp only [otherVpPot, Bool.false_eq_true, ↓reduceIte] <;> [exact (Nat.add_comm _ _).le; exact le_rfl]

local macro "solve_send_record_priv" L:ident "," B:ident "," Δcka:ident "," qep:ident "," tL:ident "," t:ident ","
    esE:ident "," argE:ident "," s1:ident "," hs1:ident "," ρ:ident "," hab:ident "," hInv:ident "," badE:term : tactic =>
  `(tactic| (
    have hs1P := cEpMgmtE_some_priv (2 + $Δcka) $qep (esG (.fst .v0)) (.fst (.snd .v0)) $badE
      (.cons (($esE).eval $ρ, ($argE).eval $ρ) $ρ) (by simpa [esG, Expr.eval, Expr.v0] using $hInv $hab) $hs1
    simp only [esG, Expr.eval, Expr.v0, Env.get_cons_zero] at hs1P
    obtain ⟨hs1_st, hs1Inv, hvpId, hvpEp, hSendQep⟩ := hs1P
    rw [eval_bind]; set m_other := prngPrivOtherPot $qep ($s1).1 (($argE).eval $ρ).1
    refine (PotOKInv.bindPot (prngs! vSendC_priv_potOKInv $B $qep $tL $t (esH (.fst (Expr.v1 (O := OO)))) .v0
      (.fst (.snd .v1)) (pGet (cGsSt .v0) (.fst (.snd .v1))) _ _ _
      (.cons $s1 (.cons (($esE).eval $ρ, ($argE).eval $ρ) $ρ)) m_other (gsEp $s1 (($argE).eval $ρ).1)
      (by simpa [pGet_eval_st, cGsSt, gsVp, Expr.eval, Expr.v0, Expr.v1, hs1_st] using hvpEp)
      (by simpa [pGet_eval_st, cGsSt, gsVp, Expr.eval, Expr.v0, Expr.v1, hs1_st] using hSendQep))
      fun sendOut hSendInv => potInv_caseOpt
        (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN
                      exact potInv_ret (by simp [esMk, Expr.eval]; exact prngPrivInv_abort)
                        (by simp [prngVSendPrivPost, hN, prngPrivPot, esVpPot, esMk, Expr.eval]))
        fun stCt hS => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
          obtain ⟨hVp'Id, hVp'Ep, hCtEp⟩ := hSendInv stCt.1 stCt.2 hS
          refine potInv_ret
            (by simp only [esMk, esAbort, Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, $hab:term]
                exact fun _ => cRecordE_gsInv $L (2 + $Δcka) .v2 (.fst (.snd .v3)) (.fst .v0) _ _ _ hs1Inv
                  (by simpa [pGet_eval_st, cGsSt, gsVp, Expr.eval, Expr.v0, Expr.v1, Expr.v3,
                        Env.get_cons_zero, Env.get_cons_succ, hs1_st, hvpId] using hVp'Id)
                  (by simpa [gsEp, Expr.eval, Expr.v0, Expr.v2, Expr.v3] using hVp'Ep)
                  (by simp only [pGet_eval_st, cGsEpoch, Expr.eval]; exact hCtEp)) ?_
          simp only [prngVSendPrivPost, hS, prngPrivPot, esVpPot, esMk, esAbort, cRecordE_st,
            Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, $hab:term, Bool.false_eq_true, ↓reduceIte]
          have hEq := esVpPot_pSet_eq (prngPrivVpPot $qep) ($s1).1 (($argE).eval $ρ).1 stCt.1; dsimp only at hEq
          change (let st' := if (($argE).eval $ρ).1 then (($s1).1.1, stCt.1) else (stCt.1, ($s1).1.2)
            prngPrivVpPot $qep st'.1 + prngPrivVpPot $qep st'.2) ≤ m_other + prngPrivVpPot $qep stCt.1
          rw [hEq]).mono ?_
    simp only [pGet_eval_st, cGsSt, prngPrivPot, esVpPot, Expr.eval, Expr.v0, Expr.v1,
      Env.get_cons_zero, Env.get_cons_succ, $hab:term, Bool.false_eq_true, ↓reduceIte]
    dsimp only [m_other]; rw [hs1_st]
    rcases Bool.eq_false_or_eq_true (($argE).eval $ρ).1 with hb | hb <;>
      simp only [hb, prngPrivOtherPot, otherVpPot, Bool.false_eq_true, ↓reduceIte] <;> omega))

private theorem transmitEC_priv_potOKInv (L B Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (π : Policy)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyP)
    (argE : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    (ρ : Env Γ') (hInv : prngPrivInv (esE.eval ρ)) :
    PotOKInv P_prng (fun x => prngPrivInv x.2) (fun x => prngPrivPot qep x.2)
      ((transmitEC (prngs! hooksPRNGC B ⟨false, tL, t⟩) L (2 + Δcka) qep π esE argE).eval ρ)
      (prngPrivPot qep (esE.eval ρ)) := by
  unfold transmitEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => by ret_keep_priv hInv, Expr.v0) fun hNot => ?_
  have hab : (esE.eval ρ).2.2 = false := orE_abort_false hNot
  exact potInv_caseOpt (fun _ => by ret_keep_priv hInv, Expr.v0) fun s1 hs1 =>
    potInv_ite (fun _ => potInv_ret (by simp [Expr.eval]) (by simp [Expr.eval])) fun _ => by
      solve_send_record_priv L, B, Δcka, qep, tL, t, esE, argE, s1, hs1, ρ, hab, hInv, (isSomeE (.snd (.snd (.snd .v0))))

private theorem challEC_priv_potOKInv (L B Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (cfg : ConfigEC OO) (π : Policy) {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyP)
    (argE : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (ρ : Env Γ') (hInv : prngPrivInv (esE.eval ρ)) :
    PotOKInv P_prng (fun x => prngPrivInv x.2) (fun x => prngPrivPot qep x.2)
      ((challEC (prngs! hooksPRNGC B ⟨false, tL, t⟩) L (2 + Δcka) qep cfg π esE argE).eval ρ)
      (prngPrivPot qep (esE.eval ρ)) := by
  unfold challEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => by ret_keep_priv hInv, Expr.v0) fun hNot => ?_
  have hab : (esE.eval ρ).2.2 = false := orE_abort_false hNot
  exact potInv_caseOpt (fun _ => by ret_keep_priv hInv, Expr.v0) fun s1 hs1 =>
    potInv_ite (fun _ => by ret_keep_priv hInv, Expr.v1) fun _ =>
      potInv_ite (fun _ => potInv_ret (by simp [Expr.eval]) (by simp [Expr.eval])) fun _ => by
        solve_send_record_priv L, B, Δcka, qep, tL, t, esE, argE, s1, hs1, ρ, hab, hInv,
          (isSomeE (.snd (.snd (.snd (.snd .v0)))))

private theorem deliverEC_priv_potOKInv (L B maxSkip qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (cfg : ConfigEC OO) {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyP)
    (argE : Expr OO Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ') (hInv : prngPrivInv (esE.eval ρ)) :
    PotOKInv P_prng (fun x => prngPrivInv x.2) (fun x => prngPrivPot qep x.2)
      ((deliverEC (prngs! hooksPRNGC B ⟨false, tL, t⟩) L maxSkip cfg esE argE).eval ρ)
      (prngPrivPot qep (esE.eval ρ)) := by
  unfold deliverEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => by ret_keep_priv hInv, Expr.v0) fun hNot => ?_
  have hab : (esE.eval ρ).2.2 = false := orE_abort_false hNot
  have hg0 : prngGsInv (esE.eval ρ).1 := hInv hab
  refine potInv_caseOpt (fun _ => by ret_keep_priv hInv, Expr.v0) fun r1 hr1 => ?_
  have hcLe : (argE.eval ρ).2.1.1 ≤ r1.1.2.1 := by
    simpa [Expr.eval, Expr.v0] using cInTransitE_some_priv L (esG (.fst .v0))
      (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (.cons (esE.eval ρ, argE.eval ρ) ρ)
      (by simpa [esG, Expr.eval, Expr.v0] using hg0) hr1
  rw [eval_bind]; set m_other := prngPrivOtherPot qep (esE.eval ρ).1.1 (argE.eval ρ).1
  have hRecv := prngs! vRecvC_priv_potOKInv B qep tL t (esH (.fst (Expr.v1 (O := OO)))) (esG (.fst .v1))
    (.fst (.snd .v1)) (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd .v1)) (.some .v0)
    (.cons r1 (.cons (esE.eval ρ, argE.eval ρ) ρ)) m_other
  simp only [pGet_eval_st, cGsSt, esG, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hRecv
  change PotOKInv P_prng (prngVRecvPrivInv (gsVp (esE.eval ρ).1 (argE.eval ρ).1) (argE.eval ρ).2.1.1)
    (prngVRecvPrivPost qep m_other (gsVp (esE.eval ρ).1 (argE.eval ρ).1)) _
    (m_other + prngPrivVpPot qep (gsVp (esE.eval ρ).1 (argE.eval ρ).1)) at hRecv
  have hSum : m_other + prngPrivVpPot qep (gsVp (esE.eval ρ).1 (argE.eval ρ).1) = prngPrivPot qep (esE.eval ρ) := by
    rw [otherVpPot_add_pGet]; simp [prngPrivPot, esVpPot, hab]
  rw [← hSum]
  refine PotOKInv.bindPot hRecv fun recvOut hRecvInv => potInv_caseOpt
    (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN
                  exact potInv_ret (by simp [esMk, Expr.eval]; exact prngPrivInv_abort)
                    (by simp [prngVRecvPrivPost, hN, prngPrivPot, esVpPot, esMk, Expr.eval]))
    fun _ hS => by
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
      refine potInv_caseOpt
        (fun hIN => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hIN; subst hIN
          refine potInv_ret
            (by simp only [esMk, esAbort, esG, Expr.eval, Expr.v1, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab]
                exact fun _ => prngGsInv_ite (cGsSetWin_gsInv _ _ _ (by simpa [esG, Expr.eval, Expr.v3] using hg0)) hg0)
            (by simp only [prngVRecvPrivPost, hS, hSum, prngPrivPot, esMk, esAbort, esG, Expr.eval, Expr.v1, Expr.v2, Expr.v3,
                  Env.get_cons_zero, Env.get_cons_succ, hab]
                refine (esVpPot_mk_eq (prngPrivVpPot qep) (g2 := (esE.eval ρ).1) (h2 := (esE.eval ρ).2.1) ?_).trans_le ?_
                · exact ite_fst_eq (cGsSetWin_st _ _ _) rfl
                · simp [esVpPot, hab]))
        fun tup hIS => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hIS; subst hIS
          obtain ⟨hstId, _, _, hstCases⟩ := hRecvInv tup.1 tup.2.1 tup.2.2.1 tup.2.2.2 hS
          obtain ⟨hvpId, hvpEp⟩ := prngGsInv_pGet hg0 (argE.eval ρ).1
          rw [eval_bind]
          refine PotOKInv.bindPot ((prngs! commitEC_priv_potOKInv L B qep tL t
            (esSetH (.fst (Expr.v4 (O := OO))) (.snd .v2)) (esG (.fst .v4)) (.fst (.snd .v4))
            (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4))) (.fst .v0) (cRecPos .v3) _
            (by simp [esSetH, letE_eval, esMk, esAbort, Expr.eval, Expr.v0, Expr.v4, hab])
            (by simpa [esG, Expr.eval, Expr.v4] using hg0) (by simpa [Expr.eval, Expr.v0, Expr.v4] using hstId.trans hvpId)
            (by simp only [esG, cRecPos, gsEp, Expr.eval, Expr.v0, Expr.v3, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]
                rcases hstCases with hEq0 | hEqC <;>
                  [exact hEq0 ▸ Nat.le_trans hvpEp (Nat.le_max_left _ _); exact hEqC ▸ Nat.le_trans hcLe (Nat.le_max_right _ _)])).mono
            (by simp only [prngVRecvPrivPost, hS, esG, Expr.eval, Expr.v0, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]; omega))
            fun comOut ⟨hCAb, hCNe, hCInv⟩ => potInv_caseOpt
              (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN; exact absurd hN hCNe)
              fun s_acc hCS => by
                simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hCS
                refine potInv_ret
                  (by simp only [esSetG, letE_eval, esMk, esAbort, esH, Expr.eval, Expr.v0, Expr.v1,
                        Env.get_cons_zero, Env.get_cons_succ, hCAb]
                      exact fun _ => prngGsInv_ite (cGsSetWin_gsInv _ _ _ (hCInv s_acc hCS)) (hCInv s_acc hCS))
                  (by simp only [hCS, prngPrivPot, esSetG, letE_eval, esMk, esAbort, esH, Expr.eval, Expr.v0, Expr.v1,
                        Env.get_cons_zero, Env.get_cons_succ]
                      rw [esVpPot_mk_eq (prngPrivVpPot qep) (g2 := s_acc) (h2 := comOut.2.2.1) ?_]
                      exact ite_fst_eq (cGsSetWin_st _ _ _) rfl)

private theorem injectEC_priv_potOKInv (L B Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (cfg : ConfigEC OO) {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyP)
    (argE : Expr OO Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ') (hInv : prngPrivInv (esE.eval ρ)) :
    PotOKInv P_prng (fun x => prngPrivInv x.2) (fun x => prngPrivPot qep x.2)
      ((injectEC (prngs! hooksPRNGC B ⟨false, tL, t⟩) L (2 + Δcka) qep cfg esE argE).eval ρ)
      (prngPrivPot qep (esE.eval ρ)) := by
  unfold injectEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => by ret_keep_priv hInv, Expr.v0) fun hNot => ?_
  have hab : (esE.eval ρ).2.2 = false := orE_abort_false hNot
  have hg0 : prngGsInv (esE.eval ρ).1 := hInv hab
  rw [eval_bind]; set m_other := prngPrivOtherPot qep (esE.eval ρ).1.1 (argE.eval ρ).1
  have hRecv := prngs! vRecvC_priv_potOKInv B qep tL t (esH (.fst (Expr.v0 (O := OO)))) (esG (.fst .v0))
    (.fst (.snd .v0)) (pGet (cGsSt (esG (.fst .v0))) (.fst (.snd .v0))) (.snd (.snd .v0)) .none
    (.cons (esE.eval ρ, argE.eval ρ) ρ) m_other
  simp only [pGet_eval_st, cGsSt, esG, Expr.eval, Expr.v0, Env.get_cons_zero] at hRecv
  change PotOKInv P_prng (prngVRecvPrivInv (gsVp (esE.eval ρ).1 (argE.eval ρ).1) (argE.eval ρ).2.1.1)
    (prngVRecvPrivPost qep m_other (gsVp (esE.eval ρ).1 (argE.eval ρ).1)) _
    (m_other + prngPrivVpPot qep (gsVp (esE.eval ρ).1 (argE.eval ρ).1)) at hRecv
  have hSum : m_other + prngPrivVpPot qep (gsVp (esE.eval ρ).1 (argE.eval ρ).1) = prngPrivPot qep (esE.eval ρ) := by
    rw [otherVpPot_add_pGet]; simp [prngPrivPot, esVpPot, hab]
  rw [← hSum]
  refine PotOKInv.bindPot hRecv fun recvOut hRecvInv => potInv_caseOpt
    (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN
                  exact potInv_ret (by simp [esMk, Expr.eval]; exact prngPrivInv_abort)
                    (by simp [prngVRecvPrivPost, hN, prngPrivPot, esVpPot, esMk, Expr.eval]))
    fun _ hS => by
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
      refine potInv_caseOpt
        (fun hIN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hIN; subst hIN
                       exact potInv_ret (by simpa [Expr.eval, Expr.v2] using hInv)
                         (by simp only [prngVRecvPrivPost, hS, prngPrivPot_esSetH, Expr.eval, Expr.v2,
                               Env.get_cons_zero, Env.get_cons_succ, hSum]; exact le_rfl))
        fun tup hIS => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hIS; subst hIS
          obtain ⟨hstId, ht'Eq, _, hstCases⟩ := hRecvInv tup.1 tup.2.1 tup.2.2.1 tup.2.2.2 hS
          refine potInv_ite
            (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v3] using hInv)
              (by simp only [prngVRecvPrivPost, hS, Expr.eval, Expr.v3, Env.get_cons_zero, Env.get_cons_succ,
                    prngPrivPot_esSetH, ← hSum]; omega))
            fun _ => potInv_ite (fun _ => ?_) fun _ => potInv_ret
              (by simp only [esSetG, esSetH, letE_eval, esMk, esAbort, esG, esH, Expr.eval, Expr.v0,
                    Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab]
                  exact fun _ => prngGsInv_ite (cGsSetWin_gsInv _ _ _ (by simpa [esG, Expr.eval, Expr.v3] using hg0)) hg0)
              (by simp only [prngVRecvPrivPost, hS, prngPrivPot, esSetG, esSetH, letE_eval, esMk, esAbort, esG, esH,
                    Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab]
                  rw [esVpPot_mk_eq (prngPrivVpPot qep) (g2 := (esE.eval ρ).1) (h2 := (esE.eval ρ).2.1)
                    (ite_fst_eq (by simp [cGsSetWin_st, Expr.eval]) rfl)]
                  simp only [esVpPot, Bool.false_eq_true, ↓reduceIte]
                  have hSum' := hSum; simp only [prngPrivPot, esVpPot, hab, Bool.false_eq_true, ↓reduceIte] at hSum'; omega)
          obtain ⟨hvpId, hvpEp⟩ := prngGsInv_pGet hg0 (argE.eval ρ).1
          rw [eval_bind]
          refine PotOKInv.bindPot ((prngs! commitEC_priv_potOKInv L B qep tL t
            (esSetH (.fst (Expr.v3 (O := OO))) (.snd .v2)) (esG (.fst .v3)) (.fst (.snd .v3))
            (pGet (cGsSt (esG (.fst .v3))) (.fst (.snd .v3))) (.fst .v0)
            (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))) _
            (by simp [esSetH, letE_eval, esMk, esAbort, Expr.eval, Expr.v0, Expr.v3, hab])
            (by simpa [esG, Expr.eval, Expr.v3] using hg0) (by simpa [Expr.eval, Expr.v0, Expr.v3] using hstId.trans hvpId)
            (by simp only [esG, gsEp, Expr.eval, Expr.v0, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
                rcases hstCases with hEq0 | hEqC <;>
                  [exact hEq0 ▸ Nat.le_trans hvpEp (Nat.le_max_left _ _); exact hEqC ▸ ht'Eq ▸ Nat.le_max_right _ _])).mono
            (by simp only [prngVRecvPrivPost, hS, esG, Expr.eval, Expr.v0, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]; omega))
            fun comOut ⟨hCAb, hCNe, hCInv⟩ => potInv_caseOpt
              (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN; exact absurd hN hCNe)
              fun s_acc hCS => by
                simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hCS
                exact potInv_ret
                  (by simp only [esSetG, letE_eval, esMk, esAbort, esH, Expr.eval, Expr.v0, Expr.v1,
                        Env.get_cons_zero, Env.get_cons_succ, hCAb]; exact fun _ => hCInv s_acc hCS)
                  (by simp only [hCS, esSetG, letE_eval, esMk, esAbort, esH, Expr.eval, Expr.v0, Expr.v1,
                        Env.get_cons_zero, Env.get_cons_succ]; exact le_rfl)

private theorem corrEC_priv_potOKInv (L B qep : ℕ) (tL : Option ℕ) (t : ℕ) (π : Policy)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyP) (pE : Expr OO Γ' .bool)
    (ρ : Env Γ') (hInv : prngPrivInv (esE.eval ρ)) :
    PotOKInv P_prng (fun x => prngPrivInv x.2) (fun x => prngPrivPot qep x.2)
      ((corrEC (prngs! hooksPRNGC B ⟨false, tL, t⟩) L π esE pE).eval ρ)
      (prngPrivPot qep (esE.eval ρ)) := by
  unfold corrEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => by ret_keep_priv hInv, Expr.v0) fun hNot => ?_
  have hab : (esE.eval ρ).2.2 = false := orE_abort_false hNot
  refine potInv_ite (fun _ => potInv_ret (by simp [Expr.eval]) (by simp [Expr.eval])) fun _ => ?_
  rw [eval_bind]
  exact PotOKInv.bindSupp (r := prngPrivPot qep (esE.eval ρ))
    (Comp.queryBound_eval P_prng (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) prngIface_fwdU_zero _ _)
    (fun _ _ => potInv_caseOpt
      (fun _ => potInv_ret (by simp [esMk, Expr.eval]; exact prngPrivInv_abort)
        (by simp [prngPrivPot, esVpPot, esMk, Expr.eval]))
      fun _ _ => potInv_ret
        (by simp only [esMk, esAbort, Expr.eval, Expr.v2, Env.get_cons_succ, Env.get_cons_zero, hab]
            exact fun _ => cAfterCorrE_gsInv L (esG (.fst .v2)) (.snd .v2) _ (by simpa [esG, Expr.eval, Expr.v2] using hInv hab))
        (by simp [prngPrivPot, esVpPot, esMk, esAbort, esG, cAfterCorrE_st, Expr.eval, Expr.v2]))
    (by simp [hooksPRNGC, prngRevealC_queries])

private theorem implEC_priv_potOKInv (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ)
    (cfg : ConfigEC OO) (π : Policy) {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyP)
    (qE : Expr OO Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E)) (ρ : Env Γ')
    (hInv : prngPrivInv (esE.eval ρ)) :
    PotOKInv P_prng (fun x => prngPrivInv x.2) (fun x => prngPrivPot qep x.2)
      ((implEC (prngs! hooksPRNGC B ⟨false, tL, t⟩) L (2 + Δcka) qep maxSkip cfg π esE qE).eval ρ)
      (prngPrivPot qep (esE.eval ρ)) := by
  unfold implEC; rw [eval_bind_ret]
  have wrap : ∀ {Γ₁ : List (Ty S)} {τ₁ τ₂ : Ty S} {c : Comp OO II Γ₁ (.prod τ₁ esTyP)}
      {e : Expr OO (.prod τ₁ esTyP :: Γ₁) τ₂} {ρ₁ : Env Γ₁},
      PotOKInv P_prng (fun x => prngPrivInv x.2) (fun x => prngPrivPot qep x.2) (c.eval ρ₁) (prngPrivPot qep (esE.eval ρ)) →
      PotOKInv P_prng (fun x => prngPrivInv x.2) (fun x => prngPrivPot qep x.2)
        ((Comp.bind c (Comp.ret (.pair e (.snd .v0)))).eval ρ₁) (prngPrivPot qep (esE.eval ρ)) :=
    fun h => (eval_bind _ _ _).symm ▸ PotOKInv.bindPot h fun _ hOut =>
      potInv_ret (by simpa [Expr.eval, Expr.v0] using hOut) (by simp [Expr.eval, Expr.v0])
  exact potInv_caseSum (fun _ _ => potInv_caseSum (fun _ _ => potInv_caseSum (fun _ _ =>
    potInv_caseSum
      (fun _ _ => wrap (transmitEC_priv_potOKInv L B Δcka qep tL t π (.fst (Expr.v4 (O := OO))) .v0 _ (by simpa [Expr.eval, Expr.v4] using hInv)))
      (fun _ _ => wrap (challEC_priv_potOKInv L B Δcka qep tL t cfg π (.fst (Expr.v4 (O := OO))) .v0 _ (by simpa [Expr.eval, Expr.v4] using hInv))))
    (fun _ _ => wrap (deliverEC_priv_potOKInv L B maxSkip qep tL t cfg (.fst (Expr.v3 (O := OO))) .v0 _ (by simpa [Expr.eval, Expr.v3] using hInv))))
    (fun _ _ => wrap (injectEC_priv_potOKInv L B Δcka qep tL t cfg (.fst (Expr.v2 (O := OO))) .v0 _ (by simpa [Expr.eval, Expr.v2] using hInv))))
    (fun _ _ => wrap (corrEC_priv_potOKInv L B qep tL t π (.fst (Expr.v1 (O := OO))) .v0 _ (by simpa [Expr.eval, Expr.v1] using hInv)))

private theorem initPRNGEStateC_priv_potOKInv (qep : ℕ) (tL : Option ℕ) (t : ℕ)
    {Γ' : List (Ty S)} (bE : Expr OO Γ' .bool) (ρ : Env Γ') :
    PotOKInv P_prng prngPrivInv (prngPrivPot qep)
      ((prngs! initPRNGEStateC ⟨false, tL, t⟩ bE).eval ρ) (2 * qep + 2) := by
  unfold initPRNGEStateC; rw [eval_bind_ret, eval_bind]
  refine PotOKInv.bindSupp (m := 0) (r := 2 * qep + 2)
    ((Comp.queryBound_eval P_prng (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
      prngIface_fwdU_zero (Comp.sample (O := OO) (I := II) CKASamp.kc .unit)
      (.cons (bE.eval ρ) ρ)).mono (by simp [Comp.queries])) (fun kc _ => ?_) (Nat.zero_add _).le
  rw [eval_bind]
  refine PotOKInv.bindSupp (m := 2) (r := 2 * qep)
    ((Comp.queryBound_eval P_prng (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
      prngIface_fwdU_zero (prngs! rootPRNGC ⟨false, tL, t⟩ (.nat 0)
        (Expr.op (O := OO) CKAOp.lamI .unit) .none) (.cons kc (.cons (bE.eval ρ) ρ))).mono
      (by simp [rootPRNGC_queries])) (fun _ _ => ?_) (by omega)
  exact potInv_caseOpt
    (fun _ => potInv_ret (by simp [esMk, Expr.eval]; exact prngPrivInv_abort)
      (by simp [prngPrivPot, esVpPot, esMk, Expr.eval]))
    fun _ _ => potInv_ret
      (fun _ => by
        simp only [esMk, cGsInitE, cGsMk, mkPartiesE, vpMk, partyEnc, Expr.eval, Expr.v0, Env.get_cons_zero]
        exact ⟨rfl, rfl, le_rfl, le_rfl, fun _ hr => by simp at hr⟩)
      (by have := prngPrivPartyCount_zero_sum qep
          simp only [prngPrivPot, esVpPot, prngPrivVpPot, esMk, cGsInitE, cGsMk, mkPartiesE, vpMk,
            partyDec_partyEnc, vpEp, Expr.eval, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem redPRNGPrivProg_queries_qep (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) :
    (((ckas! redPRNGPrivProg L B Δcka qep maxSkip tL t).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (2 * qep + 2) := by
  suffices hGame : (((ckas! redPRNGPrivProg L B Δcka qep maxSkip tL t).eval (fun _ => A) ())).IsQueryBoundP
      P_prng (2 * qep + 2) from hGame.of_imp (fun x hx => by cases x <;> [cases hx; trivial])
  set R := ckas! redPRNGPrivProg L B Δcka qep maxSkip tL t
  have hInit : PotOKInv P_prng (fun as : (Ty.prod .unit esTyP : Ty S).denote => prngPrivInv as.2)
      (fun as => prngPrivPot qep as.2) (R.init.eval (Env.cons (t := .unit) () .nil)) (2 * qep + 2) := by
    dsimp only [R, redPRNGPrivProg]; rw [eval_bind]
    refine PotOKInv.bindSupp (r := 2 * qep + 2)
      (Comp.queryBound_eval P_prng (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
        prngIface_fwdU_zero _ _) (fun b0 _ => ?_) (by simp [Comp.queries])
    rw [eval_bind]
    exact PotOKInv.bindPot
      (prngs! initPRNGEStateC_priv_potOKInv qep tL t .v0 (Env.cons (t := .bool) b0 (Env.cons (t := .unit) () .nil)))
      (fun _ hEs => potInv_ret (by simpa [Expr.eval, Expr.v0] using hEs) (by simp [Expr.eval, Expr.v0]))
  unfold CostedReduction.eval CostedReduction.impl
  refine hInit.run _ fun ⟨_, s0⟩ hs0 => (potInv_simulateQ_handlerImpl_c0 prngPrivInv (prngPrivPot qep)
    (prngs! prngIface_fwdU_zero) R.handle
    (fun qv sv hsv => implEC_priv_potOKInv L B Δcka qep maxSkip tL t (modeCfgEC OO ⟨false, tL, t⟩)
      (⟨false, tL, t⟩ : Mode).policy .v0 .v1 (.cons sv (.cons qv .nil)) hsv) A hs0).run _ fun ⟨bOut, sOut⟩ _ =>
    (Comp.queryBound_eval P_prng (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
      prngIface_fwdU_zero R.finish (.cons sOut (.cons bOut .nil))).mono
      (by simp [R, redPRNGPrivProg, privOutC, Comp.queries])

/-- Combined `min (2 + 2 * q) (min (q + 3) (2 * qep + 2))` PRF-PRNG query bound for
`redPRNGPrivProg`. -/
theorem redPRNGPrivProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ)
    (A : Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) (hA : MakesAtMostQueries A q) :
    (((ckas! redPRNGPrivProg L B Δcka qep maxSkip tL t).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 + 2 * q) (min (q + 3) (2 * qep + 2))) := by
  have hMin := isQueryBoundP_min
    (ckas! redPRNGPrivProg_makesAtMostQueries_q3 L B Δcka qep maxSkip tL t q A hA)
    (ckas! redPRNGPrivProg_queries_qep L B Δcka qep maxSkip tL t A)
  rwa [Nat.min_assoc] at hMin

end PrngPrivQepPotOK

end

end Computational.Proofs.ReductionDsl.SM.RedPRNGPrivQepPotOK
