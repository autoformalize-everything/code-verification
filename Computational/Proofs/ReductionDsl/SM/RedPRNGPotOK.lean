/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedPRNG -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.PotOKEngine -- proof-setup: allow-public-import
public import Computational.Proofs.GameHop.ReductionDsl.SupportWP -- proof-setup: allow-public-import

/-!
# Potential-Based PRF-PRNG Query Bounds

Proves `min (2 + 2 * q) (q + 3)` PRF-PRNG query bounds (`PotOKSPrng`) for `hooksPRNGC`-based
reductions and `redPRNGPrivProg`.
-/

namespace Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Ops Iface Env Expr Comp GameCodec CostedReduction isGameQuery)
open _root_.Computational.Proofs.GameHop.ReductionDsl.SupportWP
  (PotOK potC_ret potC_ite potC_caseOpt potC_caseSum)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CKA (ckaHdrTy ckaHdrCtTy)
open _root_.CryptoGames.PRFPRNG (prngSig prngOps prngIface)
open _root_.CryptoGames.SM (MakesAtMostQueries posTy partyDec partyDec_partyEnc letE_eval orE_eval sendsInE_eval)
open _root_.CryptoGames.SM.Engine
  (HooksC ConfigEC Policy modeCfgEC cRecTy cGsTy esMk cGsMk cGsInitE mkPartiesE privOutC
   vpMk vpId vpTcurNat vpSetVS vpSetVR vSendStep1C vSendC vRecvStep1C vRecvC commitEC
   transmitEC challEC deliverEC injectEC eval_bind eval_bind_ret eval_ret)
open _root_.CryptoGames.SM.Construction
  (Header PartyState Mode prngHsTy prngVpTy prngEsTy prngProcessCorrC rootPRNGC rootPRNGC_queries
   prngStartSendC prngStartRecvC prngFsSendC prngFsRecvC prngCommitC prngRevealC prngRevealC_queries
   hooksPRNGC initPRNGEStateC redPRNGPrivProg redPRNGPrivProg_totalQueries)
open Computational.Proofs.ReductionDsl.SM.PotOKEngine
  (PotOKInv potInv_ret potInv_ite potInv_caseOpt potInv_comp_const isQueryBoundP_min fwdU_inl_zero
   costedReduction_potOKInv_isQueryBoundP otherVpPot otherVpPot_add_pGet esVpPot_pSet_eq esVpPot_mk_eq
   combPot combVSendPost combVRecvPost combCommitPost EngineCombSpec vpPot_of_comb
   transmitEC_comb_potOKInv challEC_comb_potOKInv deliverEC_comb_potOKInv injectEC_comb_potOKInv implEC_comb_potOKInv)

alias pGet_eval_st_prng := PotOKEngine.pGet_eval_st
alias cLeakE_st_prng := PotOKEngine.cLeakE_st
alias cEpMgmtE_some_st_prng := PotOKEngine.cEpMgmtE_some_st
alias cAcceptE_st_prng := PotOKEngine.cAcceptE_st
alias cGsSetStP_st_prng := PotOKEngine.cGsSetStP_st
alias cGsSetWin_st_prng := PotOKEngine.cGsSetWin_st
alias cRecordE_st_prng := PotOKEngine.cRecordE_st
alias cAfterCorrE_st_prng := PotOKEngine.cAfterCorrE_st
alias ite_fst_eq_prng := PotOKEngine.ite_fst_eq

structure PotOKSPrng {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {α : Type}
    (P : ι' → Prop) [DecidablePred P] (B : α → ℕ) (oa : OracleComp T' α) (n : ℕ) : Prop where
  run : PotOK P B oa n

section PotOKSPrngWrappers

variable {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {P : ι' → Prop} [DecidablePred P]

theorem PotOKSPrng.bindPot {α γ : Type} {B₁ : α → ℕ} {B₂ : γ → ℕ}
    {oa : OracleComp T' α} {f : α → OracleComp T' γ} {n : ℕ}
    (h1 : PotOKSPrng P B₁ oa n) (h2 : ∀ a, PotOKSPrng P B₂ (f a) (B₁ a)) :
    PotOKSPrng P B₂ (oa >>= f) n := ⟨PotOK.bindPot h1.run (fun a => (h2 a).run)⟩

variable {S' : Sig} {O' : Ops S'} {I' : Iface S' T'} {Γ' : List (Ty S')} {τ : Ty S'}

theorem potSPrng_ret {B : τ.denote → ℕ} {e : Expr O' Γ' τ} {ρ : Env Γ'} {n : ℕ}
    (h : B (e.eval ρ) ≤ n) : PotOKSPrng P B ((Comp.ret (I := I') e).eval ρ) n := ⟨potC_ret e ρ h⟩

theorem potSPrng_ite {B : τ.denote → ℕ} {cond : Expr O' Γ' .bool} {t f : Comp O' I' Γ' τ}
    {ρ : Env Γ'} {n : ℕ} (ht : cond.eval ρ = true → PotOKSPrng P B (t.eval ρ) n)
    (hf : cond.eval ρ = false → PotOKSPrng P B (f.eval ρ) n) :
    PotOKSPrng P B ((Comp.ite cond t f).eval ρ) n :=
  ⟨potC_ite cond t f ρ (fun h => (ht h).run) (fun h => (hf h).run)⟩

theorem potSPrng_caseOpt {α : Ty S'} {B : τ.denote → ℕ} {scrut : Expr O' Γ' (.opt α)}
    {onNone : Comp O' I' Γ' τ} {onSome : Comp O' I' (α :: Γ') τ} {ρ : Env Γ'} {n : ℕ}
    (hNone : scrut.eval ρ = none → PotOKSPrng P B (onNone.eval ρ) n)
    (hSome : ∀ v, scrut.eval ρ = some v → PotOKSPrng P B (onSome.eval (.cons v ρ)) n) :
    PotOKSPrng P B ((Comp.caseOpt scrut onNone onSome).eval ρ) n :=
  ⟨potC_caseOpt scrut onNone onSome ρ (fun h => (hNone h).run) (fun v h => (hSome v h).run)⟩

theorem potSPrng_caseSum {α β : Ty S'} {B : τ.denote → ℕ} {scrut : Expr O' Γ' (.sum α β)}
    {onInl : Comp O' I' (α :: Γ') τ} {onInr : Comp O' I' (β :: Γ') τ} {ρ : Env Γ'} {n : ℕ}
    (hInl : ∀ v, scrut.eval ρ = .inl v → PotOKSPrng P B (onInl.eval (.cons v ρ)) n)
    (hInr : ∀ v, scrut.eval ρ = .inr v → PotOKSPrng P B (onInr.eval (.cons v ρ)) n) :
    PotOKSPrng P B ((Comp.caseSum scrut onInl onInr).eval ρ) n :=
  ⟨potC_caseSum scrut onInl onInr ρ (fun v h => (hInl v h).run) (fun v h => (hInr v h).run)⟩

end PotOKSPrngWrappers

section PrngPotOK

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
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "vpTyP" => @prngVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "esTyP" => @prngEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hsTyP" => @prngHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "P_prng" => isGameQuery (G := CryptoGames.PRFPRNG.spec RSt I K)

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

@[expose] def prngReady (mo : Mode) (P : Party) (e : ℕ) : ℕ :=
  if P.sendsIn (e + 1) && decide (e + 1 ≤ mo.tStar) then 1 else 0

@[expose] def prngVpReady (mo : Mode) (vp : (vpTyP).denote) : ℕ :=
  prngReady mo (partyDec vp.1) vp.2.2.2.2.2.2

@[expose] def prngPot (mo : Mode) (es : (esTyP).denote) : ℕ :=
  if es.2.2 then 0 else prngVpReady mo es.1.1.1 + prngVpReady mo es.1.1.2

theorem prngReady_le_one (mo : Mode) (P : Party) (e : ℕ) : prngReady mo P e ≤ 1 := by
  unfold prngReady; split <;> omega

theorem party_sendsIn_succ_false (P : Party) (n : ℕ) (h : P.sendsIn n = true) :
    P.sendsIn (n + 1) = false := by cases P <;> simp [Party.sendsIn] at h ⊢ <;> omega

@[expose] def prngOtherPot (mo : Mode) (stAB : (vpTyP).denote × (vpTyP).denote) (p : Bool) : ℕ :=
  if p then prngVpReady mo stAB.1 else prngVpReady mo stAB.2

theorem prngOtherPot_add_pGet (mo : Mode) (stAB : (vpTyP).denote × (vpTyP).denote) (p : Bool) :
    prngOtherPot mo stAB p + prngVpReady mo (if p then stAB.2 else stAB.1) =
      prngVpReady mo stAB.1 + prngVpReady mo stAB.2 := otherVpPot_add_pGet (prngVpReady mo) stAB p

theorem prngPot_pSet_eq (mo : Mode) (stAB : (vpTyP).denote × (vpTyP).denote) (p : Bool)
    (vp' : (vpTyP).denote) :
    (let st' := if p then (stAB.1, vp') else (vp', stAB.2)
     prngVpReady mo st'.1 + prngVpReady mo st'.2) = prngOtherPot mo stAB p + prngVpReady mo vp' :=
  esVpPot_pSet_eq (prngVpReady mo) stAB p vp'

theorem prngIface_fwdU_zero (n : ℕ) : ((II).fwdU n).IsQueryBoundP P_prng 0 :=
  fwdU_inl_zero (fun _ => by simp [isGameQuery]) n

theorem prngPot_mk_eq (mo : Mode) {g1 g2 : (cGsTy vpTyP).denote} {h1 h2 : (hsTyP).denote}
    {ab : Bool} (hst : g1.1 = g2.1) : prngPot mo (g1, h1, ab) = prngPot mo (g2, h2, ab) :=
  esVpPot_mk_eq (prngVpReady mo) hst

theorem potSPrng_comp_const {Γ' : List (Ty S)} {τ : Ty S}
    (c : Comp OO II Γ' τ) (ρ : Env Γ') {B : τ.denote → ℕ} (r n : ℕ)
    (hB : ∀ a, B a ≤ r) (hq : c.queries (fun _ => 1) (fun _ => 0) + r ≤ n) :
    PotOKSPrng P_prng B (c.eval ρ) n :=
  ⟨(potInv_comp_const prngIface_fwdU_zero c ρ r n hB hq).toPotOK⟩

private theorem prngStartSendC_potOKS (mo : Mode) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTyP) (ctxE : Expr OO Γ' (cGsTy vpTyP))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γE : Expr OO Γ' (.base .γ))
    (σvE : Expr OO Γ' (.opt (.base .sig))) (rE : Expr OO Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ') (r : ℕ) :
    PotOKSPrng P_prng (fun _ => r) ((prngs! prngStartSendC mo hE ctxE pE tE γE σvE rE).eval ρ)
      ((if decide (tE.eval ρ ≤ mo.tStar) then 2 else 0) + r) := by
  unfold prngStartSendC; rw [eval_bind_ret, eval_bind]
  refine PotOKSPrng.bindPot
    (potSPrng_comp_const _ _ ((if decide (tE.eval ρ ≤ mo.tStar) then 2 else 0) + r) _
      (fun _ => le_rfl) (by simp [Comp.queries])) fun _ => ?_
  rw [eval_bind]; unfold rootPRNGC; rw [eval_bind_ret]
  exact PotOKSPrng.bindPot (B₁ := fun _ => r)
    (potSPrng_ite
      (fun hlt => potSPrng_comp_const _ _ r _ (fun _ => le_rfl)
        (by simp only [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hlt
            simp [Comp.queries, decide_eq_false (Nat.not_le_of_gt (of_decide_eq_true hlt))]))
      (fun hle => potSPrng_comp_const _ _ r _ (fun _ => le_rfl)
        (by simp only [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hle
            simp [prngProcessCorrC, Comp.queries, decide_eq_true (Nat.le_of_not_lt (of_decide_eq_false hle))])))
    fun _ => potSPrng_caseOpt (fun _ => potSPrng_ret le_rfl) (fun _ _ => potSPrng_ret le_rfl)

theorem prngStartRecvC_potOKS (mo : Mode) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTyP) (ctxE : Expr OO Γ' (cGsTy vpTyP))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γE : Expr OO Γ' (.base .γ))
    (σvE : Expr OO Γ' (.opt (.base .sig))) (tnE : Expr OO Γ' (.base .t))
    (ρ : Env Γ') (r : ℕ) :
    PotOKSPrng P_prng (fun _ => r) ((prngs! prngStartRecvC mo hE ctxE pE tE γE σvE tnE).eval ρ)
      ((if mo.auth && decide (tE.eval ρ = mo.tStar) then 1 else 0) + r) := by
  unfold prngStartRecvC; rw [eval_bind_ret]
  exact potSPrng_caseOpt
    (fun _ => potSPrng_ite (fun hc => by
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hc
        exact potSPrng_comp_const _ _ r _ (fun _ => le_rfl) (by simp [Comp.queries, hc]))
      (fun _ => potSPrng_ret (by omega)))
    (fun _ _ => potSPrng_ret (by omega))

structure PrngHooksSpec (B : ℕ) (mo : Mode)
    (hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTyP) : Prop where
  hStartSend : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTyP) (ctxE : Expr OO Γ' (cGsTy vpTyP))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γE : Expr OO Γ' (.base .γ))
    (σvE : Expr OO Γ' (.opt (.base .sig))) (rE : Expr OO Γ' (.opt (.base .ccoins))),
    hk.startSend hE ctxE pE tE γE σvE rE = prngs! prngStartSendC mo hE ctxE pE tE γE σvE rE
  hStartRecv : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTyP) (ctxE : Expr OO Γ' (cGsTy vpTyP))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γE : Expr OO Γ' (.base .γ))
    (σvE : Expr OO Γ' (.opt (.base .sig))) (tnE : Expr OO Γ' (.base .t)) (ρ : Env Γ') (r : ℕ),
    PotOKSPrng P_prng (fun _ => r) ((hk.startRecv hE ctxE pE tE γE σvE tnE).eval ρ)
      ((if mo.auth && decide (tE.eval ρ = mo.tStar) then 1 else 0) + r)
  hFsSend : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTyP) (ctxE : Expr OO Γ' (cGsTy vpTyP))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (ssE : Expr OO Γ' (.base .ss))
    (hdrE : Expr OO Γ' hdrTy) (mE : Expr OO Γ' (.base .msg))
    (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg)))),
    hk.fsSend hE ctxE pE tE ssE hdrE mE pairE = prngs! prngFsSendC hE ctxE pE tE ssE hdrE mE pairE
  hFsRecv : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTyP) (ctxE : Expr OO Γ' (cGsTy vpTyP))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (rsE : Expr OO Γ' (.base .rs))
    (hdrE : Expr OO Γ' hdrTy) (eE : Expr OO Γ' (.base .ct)) (recE : Expr OO Γ' (.opt cRecTy)),
    hk.fsRecv hE ctxE pE tE rsE hdrE eE recE = prngs! prngFsRecvC B hE ctxE pE tE rsE hdrE eE recE
  hCommit : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTyP) (ctxE : Expr OO Γ' (cGsTy vpTyP))
    (pE : Expr OO Γ' .bool) (oldE newE : Expr OO Γ' vpTyP),
    hk.commit hE ctxE pE oldE newE = prngs! prngCommitC hE ctxE pE oldE newE
  hReveal : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTyP) (ctxE : Expr OO Γ' (cGsTy vpTyP))
    (pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' vpTyP),
    hk.reveal hE ctxE pE vpE = prngs! prngRevealC hE ctxE pE vpE

theorem hooksPRNGC_spec (B : ℕ) (mo : Mode) : ckas! PrngHooksSpec B mo (hooksPRNGC B mo) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, prngStartRecvC_potOKS mo, fun _ _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

@[expose] def prngVRecvPost (mo : Mode) (m m_other : ℕ) (s0 : (vpTyP).denote)
    (res : (Ty.prod (.opt (.opt (.prod vpTyP (.prod .nat (.prod .nat (.base .msg)))))) hsTyP : Ty S).denote) : ℕ :=
  match res.1 with
  | none => m | some none => m + m_other + prngVpReady mo s0
  | some (some (st', _, _, _)) => m + m_other + max (prngVpReady mo s0) (prngVpReady mo st')

theorem vRecvC_potOKS {B : ℕ} {mo : Mode}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTyP}
    (hhk : PrngHooksSpec B mo hk) {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTyP)
    (ctxE : Expr OO Γ' (cGsTy vpTyP)) (pE : Expr OO Γ' .bool)
    (sE : Expr OO Γ' vpTyP) (cE : Expr OO Γ' hdrCtTy)
    (recE : Expr OO Γ' (.opt cRecTy)) (ρ : Env Γ') (m m_other : ℕ) :
    PotOKSPrng P_prng (prngVRecvPost mo m m_other (sE.eval ρ))
      ((vRecvC hk hE ctxE pE sE cE recE).eval ρ)
      (1 + m + m_other + prngVpReady mo (sE.eval ρ)) := by
  unfold vRecvC vRecvStep1C; rw [eval_bind_ret]
  refine potSPrng_ite (fun _ => potSPrng_ret (by simp [prngVRecvPost, Expr.eval])) fun hGuard => ?_
  have hNotSends : (partyDec (sE.eval ρ).1).sendsIn (cE.eval ρ).1.1 = false := by
    simp only [orE_eval, Bool.or_eq_false_iff] at hGuard
    have h1 := hGuard.1
    rw [sendsInE_eval _ _ _ (partyDec (sE.eval ρ).1) (by simp [vpId, Expr.eval, Expr.v0])] at h1
    simpa [Expr.eval, Expr.v0] using h1
  rw [eval_bind]
  refine PotOKSPrng.bindPot
    (B₁ := fun res : (Ty.prod (.opt (.opt vpTyP)) hsTyP : Ty S).denote => match res.1 with
      | none => m | some none => m + m_other + prngVpReady mo (sE.eval ρ)
      | some (some s1) => m + m_other + max (prngVpReady mo (sE.eval ρ)) (prngVpReady mo s1)) ?_ fun _ => ?_
  · rw [eval_bind_ret]
    refine potSPrng_ite (fun ht => ?_) (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0]))
    have ht' : (cE.eval ρ).1.1 = (sE.eval ρ).2.2.2.2.2.2 + 1 := of_decide_eq_true ht
    have hReady0 : prngVpReady mo (sE.eval ρ) = 0 := by rw [ht'] at hNotSends; simp [prngVpReady, prngReady, hNotSends]
    refine potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [Expr.eval])) fun _ _ => ?_
    rw [eval_bind]
    have hBud : (if mo.auth && decide ((sE.eval ρ).2.2.2.2.2.2 + 1 = mo.tStar) then 1 else 0) +
        (m + m_other + prngReady mo (partyDec (sE.eval ρ).1) ((sE.eval ρ).2.2.2.2.2.2 + 1)) ≤
        1 + m + m_other + prngVpReady mo (sE.eval ρ) := by
      by_cases hEq : ((sE.eval ρ).2.2.2.2.2.2 : ℕ) + 1 = mo.tStar
      · rw [hReady0, hEq]; cases mo.auth <;> simp [prngReady, Nat.add_assoc]
      · rw [hReady0]; have := prngReady_le_one mo (partyDec (sE.eval ρ).1) ((sE.eval ρ).2.2.2.2.2.2 + 1)
        simp only [hEq, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
    exact ⟨fun {_} k hk' => (PotOKSPrng.bindPot
      (hhk.hStartRecv _ _ _ _ _ _ _ _ (m + m_other + prngReady mo (partyDec (sE.eval ρ).1) ((sE.eval ρ).2.2.2.2.2.2 + 1)))
      fun _ => potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [Expr.eval]; omega))
        fun _ _ => potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [hReady0, Expr.eval]))
          fun _ _ => potSPrng_ret (by rw [hReady0]; simp [prngVpReady, vpMk, vpId, ht', Expr.eval, Expr.v0, Expr.v4])).run k hk' |>.mono
      (by simpa [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, ht'] using hBud)⟩
  · exact potSPrng_caseOpt
      (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN; exact potSPrng_ret (by simp [prngVRecvPost, hN, Expr.eval]))
      fun _ hS => by
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
        exact potSPrng_caseOpt
          (fun hIN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hIN; exact potSPrng_ret (by simp [prngVRecvPost, hS, hIN, Expr.eval]))
          fun _ hIS => by
            simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hIS
            refine potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [prngVRecvPost, hS, hIS, Expr.eval])) fun _ _ => ?_
            rw [hhk.hFsRecv, eval_bind]; dsimp only [prngFsRecvC]; rw [eval_ret, pure_bind]
            exact potSPrng_caseOpt (fun hF => by simp [Expr.eval, Expr.v0] at hF) fun _ _ =>
              potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [prngVRecvPost, hS, hIS, Expr.eval])) fun _ _ =>
                potSPrng_ret (by simp [prngVRecvPost, hS, hIS, prngVpReady, vpSetVR, vpMk, vpId, vpTcurNat, letE_eval, Expr.eval, Expr.v0, Expr.v4])

@[expose] def prngCommitECPost (mo : Mode) (m : ℕ)
    (res : (Ty.prod (.opt (cGsTy vpTyP)) esTyP : Ty S).denote) : ℕ :=
  match res.1 with | none => m + prngPot mo res.2 | some s_acc => m + prngPot mo (s_acc, res.2.2.1, res.2.2.2)

theorem commitEC_potOKS {B : ℕ} {mo : Mode}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTyP}
    (hhk : PrngHooksSpec B mo hk) (L : ℕ) {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyP)
    (sE : Expr OO Γ' (cGsTy vpTyP)) (pE : Expr OO Γ' .bool)
    (oldE newE : Expr OO Γ' vpTyP) (posE : Expr OO Γ' posTy) (ρ : Env Γ') (m : ℕ)
    (hNoAbort : (esE.eval ρ).2.2 = false) :
    PotOKSPrng P_prng (prngCommitECPost mo m) ((commitEC hk L esE sE pE oldE newE posE).eval ρ)
      (m + prngOtherPot mo (sE.eval ρ).1 (pE.eval ρ) + prngVpReady mo (newE.eval ρ)) := by
  unfold commitEC; rw [eval_bind_ret, hhk.hCommit, eval_bind]; dsimp only [prngCommitC]
  rw [eval_ret, pure_bind]
  refine potSPrng_caseOpt (fun hCNone => by simp [Expr.eval, Expr.v0] at hCNone) fun _ hCSome => ?_
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero, Option.some.injEq] at hCSome; subst hCSome
  refine potSPrng_ret ?_
  simp only [prngCommitECPost, prngPot, esMk, _root_.CryptoGames.SM.Engine.esAbort,
    cGsSetStP_st_prng, cAcceptE_st_prng, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero,
    Env.get_cons_succ, hNoAbort, Bool.false_eq_true, ↓reduceIte]
  cases (pE.eval ρ : Bool) <;> (simp only [prngOtherPot, ↓reduceIte, Bool.false_eq_true]; omega)

theorem PrngHooksSpec.toEngine {B : ℕ} {mo : Mode}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTyP}
    (hhk : PrngHooksSpec B mo hk) :
    EngineCombSpec P_prng hk (fun _ => True) (fun _ => 0) (prngVpReady mo) (fun _ new => prngVpReady mo new) where
  vSendC_pot hE ctxE pE sE mE pairE rE ρ m m_other _ := by
    unfold vSendC vSendStep1C; rw [eval_bind_ret, eval_bind]
    refine PotOKInv.bindPot (P := P_prng)
      (Inv₁ := fun _ : (Ty.prod (.opt vpTyP) hsTyP : Ty S).denote => True)
      (B₁ := fun res => match res.1 with | none => m | some vp' => m + m_other + prngVpReady mo vp') ?_ fun _ _ => ?_
    · rw [eval_bind_ret]
      refine potInv_ite (P := P_prng) (fun hs => ?_)
        (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
      rw [sendsInE_eval _ _ _ (partyDec (sE.eval ρ).1) (by simp [vpId, Expr.eval, Expr.v0])] at hs
      simp only [vpTcurNat, Expr.eval, Expr.v0, Env.get_cons_zero] at hs; rw [hhk.hStartSend, eval_bind]
      have hBud : (if decide ((sE.eval ρ).2.2.2.2.2.2 + 1 ≤ mo.tStar) then 2 else 0) + (m + m_other) ≤
          1 + m + 0 + m_other + prngVpReady mo (sE.eval ρ) := by
        simp only [prngVpReady, prngReady, hs, Bool.true_and]; split <;> omega
      exact (PotOKInv.bindPot (PotOKInv.ofPotOK (prngs! prngStartSendC_potOKS mo _ _ _ _ _ _ _ _ (m + m_other)).run)
        fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by simp [Expr.eval]))
          fun _ _ => potInv_ret trivial (by simp [prngVpReady, prngReady, vpMk, vpId, vpTcurNat, Expr.eval, Expr.v0, Expr.v2, party_sendsIn_succ_false _ _ hs])).mono
        (by simpa [vpTcurNat, Expr.eval, Expr.v0, Env.get_cons_zero] using hBud)
    · exact potInv_caseOpt
        (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN; exact potInv_ret (fun _ _ => trivial) (by simp [combVSendPost, hN, Expr.eval]))
        fun _ hS => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
          refine potInv_caseOpt (fun _ => potInv_ret (fun _ _ => trivial) (by simp [combVSendPost, hS, Expr.eval, Expr.v0])) fun _ _ => ?_
          rw [hhk.hFsSend, eval_bind]; dsimp only [prngFsSendC]; rw [eval_ret, pure_bind]
          exact potInv_caseOpt (fun hF => by simp [Expr.eval, Expr.v0] at hF) fun _ _ =>
            potInv_ret (fun _ _ => trivial) (by simp [combVSendPost, hS, prngVpReady, vpSetVS, vpMk, vpId, vpTcurNat, letE_eval, Expr.eval, Expr.v0, Expr.v3])
  vRecvC_pot hE ctxE pE sE cE recE ρ m m_other _ :=
    ((PotOKInv.ofPotOK (vRecvC_potOKS hhk hE ctxE pE sE cE recE ρ m m_other).run).imp (fun _ _ _ _ => trivial)
      (fun a _ => by rcases a with ⟨_ | (_ | ⟨_, _, _, _⟩), _⟩ <;> simp [prngVRecvPost, combVRecvPost])).mono (by omega)
  commitEC_pot L _ esE sE pE oldE newE posE ρ m hNoAbort _ _ _ _ :=
    ((PotOKInv.ofPotOK (commitEC_potOKS hhk L esE sE pE oldE newE posE ρ m hNoAbort).run).imp
      (fun _ _ => ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩)
      (fun a _ => by rcases a with ⟨_ | _, _⟩ <;> simp [prngCommitECPost, combCommitPost, combPot, prngPot])).mono
      (by simp [prngOtherPot, otherVpPot])
  reveal_pot hE ctxE pE vpE ρ r _ := by
    rw [hhk.hReveal]; exact potInv_comp_const prngIface_fwdU_zero _ ρ r (1 + r + 0) (fun _ => by omega) (by simp [prngRevealC_queries])

theorem transmitEC_potOKS {B : ℕ} {mo : Mode}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTyP}
    (hhk : PrngHooksSpec B mo hk) (L Δcka qep : ℕ) (π : Policy)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyP)
    (argE : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))) (ρ : Env Γ') (m : ℕ) :
    PotOKSPrng P_prng (fun x => m + prngPot mo x.2)
      ((transmitEC hk L (2 + Δcka) qep π esE argE).eval ρ) (1 + m + prngPot mo (esE.eval ρ)) :=
  ⟨(vpPot_of_comb (transmitEC_comb_potOKInv hhk.toEngine L (2 + Δcka) qep π esE argE ρ m ⟨trivial, trivial⟩)).toPotOK⟩

theorem challEC_potOKS {B : ℕ} {mo : Mode}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTyP}
    (hhk : PrngHooksSpec B mo hk) (L Δcka qep : ℕ) (cfg : ConfigEC OO) (π : Policy)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyP)
    (argE : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))) (ρ : Env Γ') (m : ℕ) :
    PotOKSPrng P_prng (fun x => m + prngPot mo x.2)
      ((challEC hk L (2 + Δcka) qep cfg π esE argE).eval ρ) (1 + m + prngPot mo (esE.eval ρ)) :=
  ⟨(vpPot_of_comb (challEC_comb_potOKInv hhk.toEngine L (2 + Δcka) qep cfg π esE argE ρ m ⟨trivial, trivial⟩)).toPotOK⟩

theorem deliverEC_potOKS {B : ℕ} {mo : Mode}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTyP}
    (hhk : PrngHooksSpec B mo hk) (L maxSkip : ℕ) (cfg : ConfigEC OO)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyP) (argE : Expr OO Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ') (m : ℕ) :
    PotOKSPrng P_prng (fun x => m + prngPot mo x.2)
      ((deliverEC hk L maxSkip cfg esE argE).eval ρ) (1 + m + prngPot mo (esE.eval ρ)) :=
  ⟨(vpPot_of_comb (deliverEC_comb_potOKInv hhk.toEngine L maxSkip cfg esE argE ρ m ⟨trivial, trivial⟩)).toPotOK⟩

theorem injectEC_potOKS {B : ℕ} {mo : Mode}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTyP}
    (hhk : PrngHooksSpec B mo hk) (L Δcka qep : ℕ) (cfg : ConfigEC OO)
    {Γ' : List (Ty S)} (esE : Expr OO Γ' esTyP) (argE : Expr OO Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ') (m : ℕ) :
    PotOKSPrng P_prng (fun x => m + prngPot mo x.2)
      ((injectEC hk L (2 + Δcka) qep cfg esE argE).eval ρ) (1 + m + prngPot mo (esE.eval ρ)) :=
  ⟨(vpPot_of_comb (injectEC_comb_potOKInv hhk.toEngine L (2 + Δcka) qep cfg esE argE ρ m ⟨trivial, trivial⟩)).toPotOK⟩

theorem initPRNGEStateC_potOKS (mo : Mode) {Γ' : List (Ty S)} (bE : Expr OO Γ' .bool)
    (ρ : Env Γ') (m : ℕ) :
    PotOKSPrng P_prng (fun es => m + prngPot mo es) ((prngs! initPRNGEStateC mo bE).eval ρ) (m + 3) := by
  unfold initPRNGEStateC; rw [eval_bind_ret, eval_bind]
  refine PotOKSPrng.bindPot (potSPrng_comp_const _ _ (m + 3) (m + 3) (fun _ => le_rfl) (by simp [Comp.queries])) fun _ => ?_
  rw [eval_bind]
  refine PotOKSPrng.bindPot (potSPrng_comp_const _ _ (m + 1) (m + 3) (fun _ => le_rfl) (by simp [rootPRNGC_queries]; omega))
    fun _ => potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [prngPot, esMk, Expr.eval])) fun _ _ => potSPrng_ret ?_
  simp only [prngPot, esMk, cGsInitE, cGsMk, mkPartiesE, vpMk, Expr.eval, Bool.false_eq_true, ↓reduceIte]
  have hB : prngReady mo Party.B 0 = 0 := by simp [prngReady, Party.sendsIn]
  simp only [prngVpReady, partyDec_partyEnc, hB, Nat.add_zero]
  exact Nat.add_le_add_left (prngReady_le_one mo _ _) m

/-- Generic `min (2 + 2 * q) (q + 3)` PRF-PRNG query bound combinator for `CostedReduction`
programs over `prngOps` and `prngIface`. -/
theorem costedReduction_makesAtMostQueries_prng
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C : GameCodec S G}
    (R : CostedReduction OO II G C .unit .unit .bool .bool)
    (pot : R.σ.denote → ℕ) (q : ℕ) (A : OracleComp (unifSpec + G) Bool)
    (hA' : A.IsQueryBoundP (isGameQuery (G := G)) q)
    (hTot : R.totalQueries (fun _ => 1) (fun _ => 0) q = 2 + q * 2)
    (hInit : PotOKSPrng P_prng (fun as : (Ty.prod .unit R.σ : Ty S).denote => q + pot as.2)
      (R.init.eval (Env.cons (t := .unit) () .nil)) (q + 3))
    (hStep : ∀ (m : ℕ) qv sv, PotOKSPrng P_prng (fun x => m + pot x.2)
      (R.handle.eval (.cons sv (.cons qv .nil))) (1 + m + pot sv))
    (hFin : R.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    (R.eval (fun _ => A) ()).IsQueryBoundP (· matches .inr _) (min (2 + 2 * q) (q + 3)) :=
  (isQueryBoundP_min
    (by have hSyn := CostedReduction.queryBound_eval R P_prng (fun _ => 1) (fun _ => 0)
          (fun _ _ _ => le_rfl) prngIface_fwdU_zero (fun _ => A) q (fun _ => hA') ()
        rwa [hTot, Nat.mul_comm] at hSyn)
    (costedReduction_potOKInv_isQueryBoundP prngIface_fwdU_zero R (fun _ => True) pot q 3 A hA'
      (PotOKInv.ofPotOK hInit.run) (fun m qv sv _ => PotOKInv.ofPotOK (hStep m qv sv).run) hFin)).of_imp
    (fun x hx => by cases x <;> [cases hx; trivial])

theorem redPRNGPrivProg_makesAtMostQueries_q3 (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ)
    (A : _root_.CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) :
    (((ckas! redPRNGPrivProg L B Δcka qep maxSkip tL t).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 + 2 * q) (q + 3)) := by
  refine costedReduction_makesAtMostQueries_prng _ (prngPot ⟨false, tL, t⟩) q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (redPRNGPrivProg_totalQueries L B Δcka qep maxSkip tL t q) ?_
    (fun m qv sv => ⟨(vpPot_of_comb (implEC_comb_potOKInv (hooksPRNGC_spec B ⟨false, tL, t⟩).toEngine
      L (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨false, tL, t⟩) (⟨false, tL, t⟩ : Mode).policy
      .v0 .v1 (.cons sv (.cons qv .nil)) m ⟨trivial, trivial⟩)).toPotOK⟩)
    (by simp [redPRNGPrivProg, privOutC, Comp.queries])
  dsimp only [redPRNGPrivProg]; rw [eval_bind]
  refine PotOKSPrng.bindPot (potSPrng_comp_const _ _ (q + 3) (q + 3) (fun _ => le_rfl) (by simp [Comp.queries])) fun b0 => ?_
  rw [eval_bind]
  exact PotOKSPrng.bindPot
    (initPRNGEStateC_potOKS ⟨false, tL, t⟩ .v0 (Env.cons (t := .bool) b0 (Env.cons (t := .unit) () .nil)) q)
    (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0]))

end PrngPotOK

end

end Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK
