/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Notation

/-!
# Shared Potential-Accounting Lemmas for PRNG `SM.Engine` Combinators

Parameterized over any hook state type `hsTy : Ty S` and any `HooksC` satisfying `HooksPotOK`,
lifting `PotOKSPrng` through `vSendStep1C`, `vSendC`, `vRecvStep1C`, `vRecvC`, `commitEC`,
`deliverEC`, `injectEC`, and `deliverForgeEC`.
-/

namespace Computational.Proofs.CryptoGames.SM.Theorem8.EnginePotOK

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Ops Iface Env Expr Comp isGameQuery)
open _root_.CryptoGames.CKA (ckaHdrCtTy)
open _root_.CryptoGames.PRFPRNG (prngSig prngOps prngIface)
open _root_.CryptoGames.SM
  (posTy partyDec sendsInE otherE pGet orE letE_eval orE_eval sendsInE_eval)
open _root_.CryptoGames.SM.Engine
  (HooksC ConfigEC cRecTy cGsTy esTy esG esH esAbort esMk esSetG esSetH
   cGsSt cRecPos vpMk vpId vpTcurNat vpΓ vpRoot vpSetVS vpSetVR
   vSendStep1C vSendC vRecvStep1C vRecvC commitEC deliverEC injectEC deliverForgeEC
   eval_bind eval_bind_ret)
open _root_.CryptoGames.SM.Construction (Header Mode prngVpTy)
open Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK
  (PotOKSPrng potSPrng_ret potSPrng_ite potSPrng_caseOpt
   prngVpReady prngReady prngReady_le_one ite_fst_eq_prng
   prngOtherPot prngOtherPot_add_pGet party_sendsIn_succ_false
   pGet_eval_st_prng cGsSetStP_st_prng cGsSetWin_st_prng cAcceptE_st_prng)

section GenericEnginePotOK

set_option linter.unusedSectionVars false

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
local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "vpT" => @prngVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtT" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "P_prng" => isGameQuery (G := _root_.CryptoGames.PRFPRNG.spec RSt I K)

/-- Potential of an `esTy prngVpTy hsTy` state (independent of `hsTy`). -/
@[expose] def esPot {hsTy : Ty S} (mo : Mode) (es : (esTy vpT hsTy).denote) : ℕ :=
  if es.2.2 then 0 else prngVpReady mo es.1.1.1 + prngVpReady mo es.1.1.2

theorem esPot_mk_eq {hsTy : Ty S} (mo : Mode)
    {g1 g2 : (@cGsTy KC Γ CCoins T I KR RSt K SS RS M E vpT).denote} {h1 h2 : hsTy.denote} {ab : Bool}
    (hst : g1.1 = g2.1) :
    esPot (hsTy := hsTy) mo (g1, h1, ab) = esPot (hsTy := hsTy) mo (g2, h2, ab) := by
  simp only [esPot, hst]

/-- Hook-level potential obligations sufficient for all `SM.Engine` combinators. -/
structure HooksPotOK (mo : Mode) {hsTy : Ty S}
    (hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTy) : Prop where
  startSend_pot : ∀ {Γ'} (hE ctxE pE tE γE σvE rE) (ρ : Env Γ') (r : ℕ),
    PotOKSPrng P_prng (fun _ => r) ((hk.startSend hE ctxE pE tE γE σvE rE).eval ρ)
      ((if decide (tE.eval ρ ≤ mo.tStar) then 2 else 0) + r)
  startRecv_pot : ∀ {Γ'} (hE ctxE pE tE γE σvE tnE) (ρ : Env Γ') (r : ℕ),
    PotOKSPrng P_prng (fun _ => r) ((hk.startRecv hE ctxE pE tE γE σvE tnE).eval ρ)
      ((if decide (tE.eval ρ = mo.tStar) then 1 else 0) + r)
  fsSend_pot : ∀ {Γ'} (hE ctxE pE tE ssE hdrE mE rE) (ρ : Env Γ') (r : ℕ),
    PotOKSPrng P_prng (fun _ => r) ((hk.fsSend hE ctxE pE tE ssE hdrE mE rE).eval ρ) r
  fsRecv_pot : ∀ {Γ'} (hE ctxE pE tE rsE hdrE eE recE) (ρ : Env Γ') (r : ℕ),
    PotOKSPrng P_prng (fun _ => r) ((hk.fsRecv hE ctxE pE tE rsE hdrE eE recE).eval ρ) r
  commit_pot : ∀ {Γ'} (hE ctxE pE oldE newE) (ρ : Env Γ') (r : ℕ),
    PotOKSPrng P_prng (fun res => r + match res.1 with | none => 0 | some v => prngVpReady mo v)
      ((hk.commit hE ctxE pE oldE newE).eval ρ) (r + prngVpReady mo (newE.eval ρ))

@[expose] def vpOptPost {hsTy : Ty S} (mo : Mode) (m m_other : ℕ)
    (res : (Ty.prod (.opt vpT) hsTy : Ty S).denote) : ℕ :=
  match res.1 with
  | none => m
  | some vp' => m + m_other + prngVpReady mo vp'

local macro "ev0" " at " h:ident : tactic =>
  `(tactic| simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at $h:ident)

theorem vSendStep1C_potOKS {mo : Mode} {hsTy : Ty S}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTy}
    (hHk : HooksPotOK mo hk) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpT))
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' vpT) (rE : Expr OO Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ') (m m_other : ℕ) :
    PotOKSPrng P_prng (vpOptPost (hsTy := hsTy) mo m m_other)
      ((vSendStep1C hk hE ctxE pE sE rE).eval ρ)
      (1 + m + m_other + prngVpReady mo (sE.eval ρ)) := by
  unfold vSendStep1C; rw [eval_bind_ret]
  refine potSPrng_ite (fun hs => ?_) (fun _ => potSPrng_ret (by simp [vpOptPost, Expr.eval, Expr.v0]))
  rw [sendsInE_eval _ _ _ (partyDec (sE.eval ρ).1) (by simp [vpId, Expr.eval, Expr.v0])] at hs
  simp only [vpTcurNat, Expr.eval, Expr.v0, Env.get_cons_zero] at hs
  rw [eval_bind]
  refine ⟨fun {_} k hk' => (PotOKSPrng.bindPot (hHk.startSend_pot _ _ _ _ _ _ _ _ (m + m_other)) fun _ => ?_).run k hk' |>.mono ?_⟩
  · refine potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [vpOptPost, Expr.eval])) fun _ _ =>
      potSPrng_ret (by simp [vpOptPost, prngVpReady, prngReady, vpMk, vpId, vpTcurNat,
        Expr.eval, Expr.v0, Expr.v2, party_sendsIn_succ_false _ _ hs])
  · simp only [vpTcurNat, Expr.eval, Expr.v0, Env.get_cons_zero, prngVpReady, prngReady, hs, Bool.true_and]
    split <;> omega

@[expose] def vSendPost {hsTy : Ty S} (mo : Mode) (m m_other : ℕ)
    (res : (Ty.prod (.opt (.prod vpT hdrCtT)) hsTy : Ty S).denote) : ℕ :=
  match res.1 with
  | none => m
  | some (vp', _) => m + m_other + prngVpReady mo vp'

theorem vSendC_potOKS {mo : Mode} {hsTy : Ty S}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTy}
    (hHk : HooksPotOK mo hk) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpT))
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' vpT) (mE : Expr OO Γ' (.base .msg))
    (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m m_other : ℕ) :
    PotOKSPrng P_prng (vSendPost (hsTy := hsTy) mo m m_other)
      ((vSendC hk hE ctxE pE sE mE pairE rE).eval ρ)
      (1 + m + m_other + prngVpReady mo (sE.eval ρ)) := by
  unfold vSendC; rw [eval_bind_ret, eval_bind]
  refine PotOKSPrng.bindPot (vSendStep1C_potOKS hHk _ _ _ _ _ _ m m_other) fun _ =>
    potSPrng_caseOpt (fun hN => by ev0 at hN; exact potSPrng_ret (by simp [vSendPost, vpOptPost, hN, Expr.eval]))
      fun s1 hS => by
        ev0 at hS
        refine potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [vSendPost, vpOptPost, hS, Expr.eval, Expr.v0]))
          fun _ _ => ?_
        rw [eval_bind]
        exact PotOKSPrng.bindPot
          (by simpa only [vpOptPost, hS] using hHk.fsSend_pot _ _ _ _ _ _ _ _ _ (m + m_other + prngVpReady mo s1))
          fun _ => potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [vSendPost, Expr.eval]; omega))
            fun _ _ => potSPrng_ret (by
              simp [vSendPost, prngVpReady, vpSetVS, vpMk, vpId, vpTcurNat, letE_eval, Expr.eval, Expr.v0, Expr.v3])

@[expose] def vRecvStep1Post {hsTy : Ty S} (mo : Mode) (m m_other : ℕ) (s0 : (vpT).denote)
    (res : (Ty.prod (.opt (.opt vpT)) hsTy : Ty S).denote) : ℕ :=
  match res.1 with
  | none => m
  | some none => m + m_other + prngVpReady mo s0
  | some (some s1) => m + m_other + max (prngVpReady mo s0) (prngVpReady mo s1)

theorem vRecvStep1C_potOKS {mo : Mode} {hsTy : Ty S}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTy}
    (hHk : HooksPotOK mo hk) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpT))
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' vpT) (cE : Expr OO Γ' hdrCtT)
    (ρ : Env Γ') (m m_other : ℕ)
    (hNotSends : (partyDec (sE.eval ρ).1).sendsIn (cE.eval ρ).1.1 = false) :
    PotOKSPrng P_prng (vRecvStep1Post (hsTy := hsTy) mo m m_other (sE.eval ρ))
      ((vRecvStep1C hk hE ctxE pE sE cE).eval ρ)
      (1 + m + m_other + prngVpReady mo (sE.eval ρ)) := by
  unfold vRecvStep1C; rw [eval_bind_ret]
  refine potSPrng_ite (fun ht => ?_) (fun _ => potSPrng_ret (by simp [vRecvStep1Post, Expr.eval, Expr.v0]))
  have ht' : (cE.eval ρ).1.1 = (sE.eval ρ).2.2.2.2.2.2 + 1 := of_decide_eq_true ht
  have hReady0 : prngVpReady mo (sE.eval ρ) = 0 := by rw [ht'] at hNotSends; simp [prngVpReady, prngReady, hNotSends]
  refine potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [vRecvStep1Post, Expr.eval])) fun _ _ => ?_
  rw [eval_bind]
  refine ⟨fun {_} k hk' => (PotOKSPrng.bindPot (hHk.startRecv_pot _ _ _ _ _ _ _ _
    (m + m_other + prngReady mo (partyDec (sE.eval ρ).1) ((sE.eval ρ).2.2.2.2.2.2 + 1))) fun _ => ?_).run k hk' |>.mono ?_⟩
  · exact potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [vRecvStep1Post, Expr.eval]; omega))
      fun _ _ => potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [vRecvStep1Post, hReady0, Expr.eval]))
        fun _ _ => potSPrng_ret (by rw [vRecvStep1Post, hReady0]; simp [prngVpReady, vpMk, vpId, ht', Expr.eval, Expr.v0, Expr.v4])
  · simp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, ht']
    by_cases hEq : ((sE.eval ρ).2.2.2.2.2.2 : ℕ) + 1 = mo.tStar
    · rw [hReady0, hEq]; simp [prngReady, Nat.add_assoc]
    · have := prngReady_le_one mo (partyDec (sE.eval ρ).1) ((sE.eval ρ).2.2.2.2.2.2 + 1)
      rw [hReady0]; simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega

@[expose] def vRecvPost {hsTy : Ty S} (mo : Mode) (m m_other : ℕ) (s0 : (vpT).denote)
    (res : (Ty.prod (.opt (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg))))))
      hsTy : Ty S).denote) : ℕ :=
  match res.1 with
  | none => m
  | some none => m + m_other + prngVpReady mo s0
  | some (some (st', _, _, _)) => m + m_other + max (prngVpReady mo s0) (prngVpReady mo st')

theorem vRecvC_potOKS {mo : Mode} {hsTy : Ty S}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTy}
    (hHk : HooksPotOK mo hk) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpT))
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' vpT) (cE : Expr OO Γ' hdrCtT)
    (recE : Expr OO Γ' (.opt (@cRecTy KC Γ CCoins T I KR RSt K SS RS M E))) (ρ : Env Γ') (m m_other : ℕ) :
    PotOKSPrng P_prng (vRecvPost (hsTy := hsTy) mo m m_other (sE.eval ρ))
      ((vRecvC hk hE ctxE pE sE cE recE).eval ρ)
      (1 + m + m_other + prngVpReady mo (sE.eval ρ)) := by
  unfold vRecvC; rw [eval_bind_ret]
  refine potSPrng_ite (fun _ => potSPrng_ret (by simp [vRecvPost, Expr.eval])) fun hGuard => ?_
  have hNotSends : (partyDec (sE.eval ρ).1).sendsIn (cE.eval ρ).1.1 = false := by
    simp only [orE_eval, Bool.or_eq_false_iff] at hGuard
    have h1 := hGuard.1
    rw [sendsInE_eval _ _ _ (partyDec (sE.eval ρ).1) (by simp [vpId, Expr.eval, Expr.v0])] at h1
    simpa [Expr.eval, Expr.v0] using h1
  rw [eval_bind]
  refine PotOKSPrng.bindPot (vRecvStep1C_potOKS hHk _ _ _ _ _ _ m m_other
    (by simpa [Expr.eval, Expr.v0, Env.get_cons_zero] using hNotSends)) fun _ =>
    potSPrng_caseOpt (fun hN => by ev0 at hN; exact potSPrng_ret (by simp [vRecvPost, vRecvStep1Post, hN, Expr.eval]))
      fun _ hS => by
        ev0 at hS
        refine potSPrng_caseOpt (fun hIN => by ev0 at hIN; exact potSPrng_ret (by simp [vRecvPost, vRecvStep1Post, hS, hIN, Expr.eval, Expr.v0]))
          fun s1 hIS => by
            ev0 at hIS
            refine potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [vRecvPost, vRecvStep1Post, hS, hIS, Expr.eval, Expr.v0]))
              fun _ _ => ?_
            rw [eval_bind]
            exact PotOKSPrng.bindPot
              (by simpa only [vRecvStep1Post, hS, hIS, Expr.eval, Expr.v0, Env.get_cons_zero] using
                hHk.fsRecv_pot _ _ _ _ _ _ _ _ _ (m + m_other + max (prngVpReady mo (sE.eval ρ)) (prngVpReady mo s1)))
              fun _ => potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [vRecvPost, Expr.eval]; omega))
                fun _ _ => potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [vRecvPost, Expr.eval]))
                  fun _ _ => potSPrng_ret (by
                    simp [vRecvPost, prngVpReady, vpSetVR, vpMk, vpId, vpTcurNat, letE_eval, Expr.eval, Expr.v0, Expr.v4])

@[expose] def commitECPost {hsTy : Ty S} (mo : Mode) (m : ℕ)
    (res : (Ty.prod (.opt (cGsTy vpT)) (esTy vpT hsTy) : Ty S).denote) : ℕ :=
  match res.1 with
  | none => m + esPot (hsTy := hsTy) mo res.2
  | some s_acc => m + esPot (hsTy := hsTy) mo (s_acc, res.2.2.1, res.2.2.2)

theorem commitEC_potOKS {mo : Mode} {hsTy : Ty S}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTy}
    (hHk : HooksPotOK mo hk) (L : ℕ) {Γ' : List (Ty S)}
    (esE : Expr OO Γ' (esTy vpT hsTy)) (sE : Expr OO Γ' (cGsTy vpT))
    (pE : Expr OO Γ' .bool) (oldE newE : Expr OO Γ' vpT) (posE : Expr OO Γ' posTy)
    (ρ : Env Γ') (m : ℕ) (hNoAbort : (esE.eval ρ).2.2 = false) :
    PotOKSPrng P_prng (commitECPost (hsTy := hsTy) mo m)
      ((commitEC hk L esE sE pE oldE newE posE).eval ρ)
      (m + prngOtherPot mo (sE.eval ρ).1 (pE.eval ρ) + prngVpReady mo (newE.eval ρ)) := by
  unfold commitEC; rw [eval_bind_ret, eval_bind]
  refine PotOKSPrng.bindPot (hHk.commit_pot _ _ _ _ _ _ (m + prngOtherPot mo (sE.eval ρ).1 (pE.eval ρ))) fun _ =>
    potSPrng_caseOpt
      (fun hN => by ev0 at hN; exact potSPrng_ret (by simp [commitECPost, esPot, esMk, hN, Expr.eval]))
      fun _ hS => by
        ev0 at hS; refine potSPrng_ret ?_
        simp only [commitECPost, esPot, esMk, esAbort, cGsSetStP_st_prng, cAcceptE_st_prng,
          Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, hNoAbort, hS,
          Bool.false_eq_true, ↓reduceIte]
        cases (pE.eval ρ : Bool) <;> (simp only [prngOtherPot, ↓reduceIte, Bool.false_eq_true]; omega)

private theorem vRecv_bind_potOKS {mo : Mode} {hsTy : Ty S}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTy}
    (hHk : HooksPotOK mo hk) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpT)) (pE : Expr OO Γ' .bool)
    (sE : Expr OO Γ' vpT) (cE : Expr OO Γ' hdrCtT)
    (recE : Expr OO Γ' (.opt (@cRecTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (ρ : Env Γ') (es0 : (esTy vpT hsTy).denote) (m : ℕ) (hab : es0.2.2 = false)
    (hsE : sE.eval ρ = if pE.eval ρ then es0.1.1.2 else es0.1.1.1)
    {β : Type} {f : _ → OracleComp (unifSpec + _root_.CryptoGames.PRFPRNG.spec RSt I K) β} {post : β → ℕ}
    (hk' : ∀ recvOut, PotOKSPrng P_prng post (f recvOut)
      (vRecvPost (hsTy := hsTy) mo m (prngOtherPot mo es0.1.1 (pE.eval ρ))
        (if pE.eval ρ then es0.1.1.2 else es0.1.1.1) recvOut)) :
    PotOKSPrng P_prng post (((vRecvC hk hE ctxE pE sE cE recE).eval ρ) >>= f)
      (1 + m + esPot (hsTy := hsTy) mo es0) := by
  have hRecv := vRecvC_potOKS hHk hE ctxE pE sE cE recE ρ m (prngOtherPot mo es0.1.1 (pE.eval ρ))
  rw [hsE] at hRecv
  have hSum : prngOtherPot mo es0.1.1 (pE.eval ρ) +
      prngVpReady mo (if pE.eval ρ then es0.1.1.2 else es0.1.1.1) = esPot (hsTy := hsTy) mo es0 := by
    rw [prngOtherPot_add_pGet]; simp [esPot, hab]
  rw [show 1 + m + esPot (hsTy := hsTy) mo es0 =
      1 + m + prngOtherPot mo es0.1.1 (pE.eval ρ) +
        prngVpReady mo (if pE.eval ρ then es0.1.1.2 else es0.1.1.1) by omega]
  exact PotOKSPrng.bindPot hRecv hk'

private theorem commit_bind_potOKS {mo : Mode} {hsTy : Ty S}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTy}
    (hHk : HooksPotOK mo hk) (L : ℕ) {Γ' : List (Ty S)}
    (esE : Expr OO Γ' (esTy vpT hsTy)) (sE : Expr OO Γ' (cGsTy vpT))
    (pE : Expr OO Γ' .bool) (oldE newE : Expr OO Γ' vpT) (posE : Expr OO Γ' posTy)
    (ρ : Env Γ') (m m_other : ℕ) (s0 : (vpT).denote) (recvOut : _)
    (hNoAbort : (esE.eval ρ).2.2 = false)
    (hmo : prngOtherPot mo (sE.eval ρ).1 (pE.eval ρ) = m_other)
    (hres : ∃ x y z, recvOut.1 = some (some (newE.eval ρ, x, y, z)))
    {β : Type} {f : _ → OracleComp (unifSpec + _root_.CryptoGames.PRFPRNG.spec RSt I K) β} {post : β → ℕ}
    (hk' : ∀ comOut, PotOKSPrng P_prng post (f comOut) (commitECPost (hsTy := hsTy) mo m comOut)) :
    PotOKSPrng P_prng post (((commitEC hk L esE sE pE oldE newE posE).eval ρ) >>= f)
      (vRecvPost (hsTy := hsTy) mo m m_other s0 recvOut) := by
  have hCom := commitEC_potOKS hHk L esE sE pE oldE newE posE ρ m hNoAbort
  rcases hres with ⟨_, _, _, hr⟩
  have hPre : m + prngOtherPot mo (sE.eval ρ).1 (pE.eval ρ) + prngVpReady mo (newE.eval ρ) ≤
      vRecvPost (hsTy := hsTy) mo m m_other s0 recvOut := by simp [vRecvPost, hr, hmo]
  exact ⟨fun {_} k hk'' => (PotOKSPrng.bindPot hCom hk').run k hk'' |>.mono hPre⟩

theorem deliverEC_potOKS {mo : Mode} {hsTy : Ty S}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTy}
    (hHk : HooksPotOK mo hk) (L maxSkip : ℕ) (cfg : ConfigEC OO) {Γ' : List (Ty S)}
    (esE : Expr OO Γ' (esTy vpT hsTy)) (argE : Expr OO Γ' (.prod .bool hdrCtT))
    (ρ : Env Γ') (m : ℕ) :
    PotOKSPrng P_prng (fun x => m + esPot (hsTy := hsTy) mo x.2)
      ((deliverEC hk L maxSkip cfg esE argE).eval ρ)
      (1 + m + esPot (hsTy := hsTy) mo (esE.eval ρ)) := by
  unfold deliverEC; rw [eval_bind_ret]
  refine potSPrng_ite (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0])) fun hNotAbWin => ?_
  have hab : (esE.eval ρ).2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0] at hNotAbWin; exact hNotAbWin.1
  refine potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0])) fun r1 _ => ?_
  rw [eval_bind]
  refine vRecv_bind_potOKS hHk _ _ _ _ _ _ _ (esE.eval ρ) m hab
    (by simp [pGet_eval_st_prng, cGsSt, esG, Expr.eval, Expr.v1]; rfl) fun recvOut =>
    potSPrng_caseOpt (fun hN => by ev0 at hN; exact potSPrng_ret (by simp [vRecvPost, hN, esPot, esMk, Expr.eval]))
      fun resInner hS => by
        ev0 at hS
        refine potSPrng_caseOpt (fun hIN => by
          ev0 at hIN; refine potSPrng_ret ?_
          simp only [vRecvPost, hS, hIN, esMk, esAbort, esG, Expr.eval, Expr.v1, Expr.v2, Expr.v3,
            Env.get_cons_zero, Env.get_cons_succ, hab]
          have hSum := prngOtherPot_add_pGet mo (esE.eval ρ).1.1 (argE.eval ρ).1
          refine (Nat.add_le_add_left (Nat.le_of_eq (esPot_mk_eq mo (g2 := (esE.eval ρ).1)
            (h2 := (esE.eval ρ).2.1) (ite_fst_eq_prng (by rw [cGsSetWin_st_prng]; rfl) rfl))) m).trans ?_
          simp only [esPot, Bool.false_eq_true, ↓reduceIte]; omega)
          fun tup hIS => by
            ev0 at hIS; rw [eval_bind]
            refine commit_bind_potOKS hHk L _ _ _ _ _ _ _
              m _ _ recvOut (by simp [esSetH, letE_eval, esMk, esAbort, Expr.eval, Expr.v0, Expr.v4, hab])
              (by simp [esG, Expr.eval, Expr.v1, Expr.v4]) ⟨tup.2.1, tup.2.2.1, tup.2.2.2, by simp [hS, hIS, Expr.eval, Expr.v0]⟩
              fun comOut => potSPrng_caseOpt
                (fun hCN => by ev0 at hCN; exact potSPrng_ret (by simp [commitECPost, hCN, Expr.eval, Expr.v0]))
                fun s_acc hCS => by
                  ev0 at hCS; refine potSPrng_ret ?_
                  simp only [commitECPost, hCS, esSetG, letE_eval, esMk, esAbort, Expr.eval,
                    Expr.v0, Expr.v1, Expr.v5, Expr.v6, Env.get_cons_zero, Env.get_cons_succ]
                  exact Nat.add_le_add_left (Nat.le_of_eq (esPot_mk_eq mo (g2 := s_acc) (h2 := comOut.2.2.1)
                    (ite_fst_eq_prng (by rw [cGsSetWin_st_prng]; rfl) rfl))) m

private theorem injRecv_potOKS {mo : Mode} {hsTy : Ty S}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTy}
    (hHk : HooksPotOK mo hk) (L : ℕ) {Γ₁ : List (Ty S)}
    (es₁ : Expr OO Γ₁ (esTy vpT hsTy)) (p₁ : Expr OO Γ₁ .bool) (c₁ : Expr OO Γ₁ hdrCtT)
    (gAb : Expr OO (.prod (.opt (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))))) hsTy :: Γ₁) (cGsTy vpT))
    (qepE trivE winE : Expr OO (.prod vpT (.prod .nat (.prod .nat (.base .msg))) ::
      .opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))) ::
      .prod (.opt (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))))) hsTy :: Γ₁) .bool)
    (es₃ : Expr OO (.prod vpT (.prod .nat (.prod .nat (.base .msg))) ::
      .opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))) ::
      .prod (.opt (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))))) hsTy :: Γ₁) (esTy vpT hsTy))
    (p₃ : Expr OO (.prod vpT (.prod .nat (.prod .nat (.base .msg))) ::
      .opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))) ::
      .prod (.opt (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))))) hsTy :: Γ₁) .bool)
    (es₂ : Expr OO (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))) ::
      .prod (.opt (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))))) hsTy :: Γ₁) (esTy vpT hsTy))
    (ρ₁ : Env Γ₁) (m : ℕ) (hab : (es₁.eval ρ₁).2.2 = false)
    (hes₂ : ∀ rO rI, es₂.eval (.cons rI (.cons rO ρ₁)) = es₁.eval ρ₁)
    (hes₃ : ∀ rO rI t, es₃.eval (.cons t (.cons rI (.cons rO ρ₁))) = es₁.eval ρ₁)
    (hp₃ : ∀ rO rI t, p₃.eval (.cons t (.cons rI (.cons rO ρ₁))) = p₁.eval ρ₁) :
    PotOKSPrng P_prng (fun x => m + esPot (hsTy := hsTy) mo x.2)
      ((Comp.bind (vRecvC hk (esH es₁) (esG es₁) p₁ (pGet (cGsSt (esG es₁)) p₁) c₁ .none)
        (.caseOpt (.fst .v0)
          (.ret (.pair .none (esMk gAb (.snd .v0) (.bool true))))
          (.caseOpt .v0
            (.ret (.pair (.some (.inl .unit)) (esSetH es₂ (.snd .v1))))
            (.ite qepE
              (.ret (.pair (.some (.inl .unit)) (esSetH es₃ (.snd .v2))))
              (.ite trivE
                (.bind (commitEC hk L (esSetH es₃ (.snd .v2)) (esG es₃) p₃ (pGet (cGsSt (esG es₃)) p₃)
                    (.fst .v0) (.pair (otherE p₃) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
                  (.caseOpt (.fst .v0)
                    (.ret (.pair .none (.snd .v0)))
                    (.ret (.pair (.some (.inr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
                      (.some (.snd (.snd (.snd .v2)))))))) (esSetG (.snd .v1) .v0)))))
                (.ret (.pair (.some (.inl .unit))
                  (esSetG (esSetH es₃ (.snd .v2))
                    (.ite winE (_root_.CryptoGames.SM.Engine.cGsSetWin (esG es₃) (.bool true)) (esG es₃)))))))))).eval ρ₁)
      (1 + m + esPot (hsTy := hsTy) mo (es₁.eval ρ₁)) := by
  rw [eval_bind]
  have hSum := prngOtherPot_add_pGet mo (es₁.eval ρ₁).1.1 (p₁.eval ρ₁)
  refine vRecv_bind_potOKS hHk _ _ _ _ _ _ ρ₁ (es₁.eval ρ₁) m hab
    (by simp [pGet_eval_st_prng, cGsSt, esG, Expr.eval]) fun recvOut =>
    potSPrng_caseOpt (fun hN => by ev0 at hN; exact potSPrng_ret (by simp [vRecvPost, hN, esPot, esMk, Expr.eval]))
      fun resInner hS => by
        ev0 at hS
        refine potSPrng_caseOpt
          (fun hIN => by
            ev0 at hIN; refine potSPrng_ret ?_
            simp only [vRecvPost, hS, hIN, esPot, esSetH, letE_eval, esMk, esAbort, esG,
              Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, hes₂, hab,
              Bool.false_eq_true, ↓reduceIte]; omega)
          fun tup hIS => by
            ev0 at hIS
            refine potSPrng_ite (fun _ => potSPrng_ret (by
              simp only [vRecvPost, hS, hIS, esPot, esSetH, letE_eval, esMk, esAbort, esG,
                Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, hes₃, hab,
                Bool.false_eq_true, ↓reduceIte]; omega))
              fun _ => potSPrng_ite (fun _ => ?_) (fun _ => by
                refine potSPrng_ret ?_
                simp only [vRecvPost, hS, hIS, esSetG, esSetH, letE_eval, esMk, esAbort, esG,
                  Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, hes₃, hab]
                refine (Nat.add_le_add_left (Nat.le_of_eq (esPot_mk_eq mo (g2 := (es₁.eval ρ₁).1)
                  (h2 := (es₁.eval ρ₁).2.1) (ite_fst_eq_prng
                    (by rw [cGsSetWin_st_prng]; simp only [Expr.eval, hes₃]) (by simp only)))) m).trans ?_
                simp only [esPot, Bool.false_eq_true, ↓reduceIte]; omega)
            rw [eval_bind]
            refine commit_bind_potOKS hHk L _ _ _ _ _ _ (.cons tup (.cons resInner (.cons recvOut ρ₁)))
              m _ _ recvOut (by simp [esSetH, letE_eval, esMk, esAbort, Expr.eval, Expr.v0, hes₃, hab])
              (by simp [esG, hes₃, hp₃]) ⟨tup.2.1, tup.2.2.1, tup.2.2.2, by simp [hS, hIS, Expr.eval, Expr.v0]⟩
              fun _ => potSPrng_caseOpt
                (fun hCN => by ev0 at hCN; exact potSPrng_ret (by simp [commitECPost, hCN, Expr.eval, Expr.v0]))
                fun _ hCS => by
                  ev0 at hCS
                  exact potSPrng_ret (by
                    simp [commitECPost, hCS, esPot, esSetG, letE_eval, esMk, esH, esAbort, Expr.eval, Expr.v0, Expr.v1])

theorem injectEC_potOKS {mo : Mode} {hsTy : Ty S}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTy}
    (hHk : HooksPotOK mo hk) (L Δ qep : ℕ) (cfg : ConfigEC OO) {Γ' : List (Ty S)}
    (esE : Expr OO Γ' (esTy vpT hsTy)) (argE : Expr OO Γ' (.prod .bool hdrCtT))
    (ρ : Env Γ') (m : ℕ) :
    PotOKSPrng P_prng (fun x => m + esPot (hsTy := hsTy) mo x.2)
      ((injectEC hk L Δ qep cfg esE argE).eval ρ)
      (1 + m + esPot (hsTy := hsTy) mo (esE.eval ρ)) := by
  unfold injectEC; rw [eval_bind_ret]
  refine potSPrng_ite (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0])) fun hNotRef => ?_
  have hab : (esE.eval ρ).2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0] at hNotRef; exact hNotRef.1
  exact injRecv_potOKS hHk L (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) _ _ _ _
    (.fst .v3) (.fst (.snd .v3)) (.fst .v2) (.cons (esE.eval ρ, argE.eval ρ) ρ) m hab
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem deliverForgeEC_potOKS {mo : Mode} {hsTy : Ty S}
    {hk : HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) hsTy}
    (hHk : HooksPotOK mo hk) (L Δ qep : ℕ) (cfg : ConfigEC OO) {Γ' : List (Ty S)}
    (esE : Expr OO Γ' (esTy vpT hsTy)) (argE : Expr OO Γ' (.prod .bool (.prod hdrCtT hdrCtT)))
    (ρ : Env Γ') (m : ℕ) :
    PotOKSPrng P_prng (fun x => m + esPot (hsTy := hsTy) mo x.2)
      ((deliverForgeEC hk L Δ qep cfg esE argE).eval ρ)
      (1 + m + esPot (hsTy := hsTy) mo (esE.eval ρ)) := by
  unfold deliverForgeEC; rw [eval_bind_ret]
  refine potSPrng_ite (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0])) fun hNotRef => ?_
  have hab : (esE.eval ρ).2.2 = false := by
    simp only [orE, esAbort, Expr.eval, Expr.v0, Env.get_cons_zero] at hNotRef
    cases h : (esE.eval ρ).2.2 <;> simp_all
  refine potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0])) fun r1 _ =>
    potSPrng_ite (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v1])) fun _ =>
      injRecv_potOKS hHk L (.fst .v1) (.fst (.snd .v1)) (.snd (.snd (.snd .v1))) _ _ _ _
        (.fst .v4) (.fst (.snd .v4)) (.fst .v3) (.cons r1 (.cons (esE.eval ρ, argE.eval ρ) ρ)) m hab
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end GenericEnginePotOK

end

end Computational.Proofs.CryptoGames.SM.Theorem8.EnginePotOK
