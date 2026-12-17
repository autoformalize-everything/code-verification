/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedCKA -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.PotOKEngine

/-!
# Potential-based CKA query bounds

Proves `min (2 * q) (q + 2)` CKA query bounds for the CKA reductions in `RedCKA` using a
two-credit party-externalization potential on encoded engine states via `PotOKEngine`.
-/

namespace Computational.Proofs.ReductionDsl.SM.RedCKAPotOK

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Expr Comp CostedReduction isGameQuery)
open _root_.CryptoGames.CKA (CKATag ckaSig ckaOps ckaIface ckaSMCodec ckaSMQ ckaHdrTy)
open _root_.CryptoGames.SM (MakesAtMostQueries isSomeE leN letE_eval pair_eval orE_eval)
open _root_.CryptoGames.SM.Engine
  (HooksC modeCfgEC cGsTy esTy esG esH esAbort esMk cAcceptE
   vpMk vpId vpTcur vpTcurNat vpΓ vpRoot vpVS vpVR vpSetΓ vpSetVS
   vSendStep1C vSendC vRecvStep1C vRecvC commitEC
   transmitEC challEC deliverEC injectEC corrEC implEC privOutC eval_bind eval_bind_ret)
open _root_.CryptoGames.SM.Construction
  (Header PartyState Mode ckaVpTy ckaHsTy ckaStartSendC ckaStartRecvC ckaFsSendC ckaFsRecvC
   ckaRevealC hooksCKAC initCKAEStateC_queries hooksCKABucketC bucketAuthCfgEC ckaBucketEsTy
   redCKAAuthBucketProg redCKAPrivProg redCKAPrivProg_totalQueries ckaStartSendUC hooksCKAUC redCKAPrivUProg)
open Computational.Proofs.ReductionDsl.SM.PotOKEngine
  (PotOKInv potInv_ret potInv_ite potInv_caseOpt potInv_caseSum potInv_comp_const
   isQueryBoundP_min fwdU_inl_zero costedReduction_potOKInv_isQueryBoundP
   pGet_eval_st cEpMgmtE_some_st cAcceptE_st cGsSetStP_st cRecordE_st cAfterCorrE_st
   esVpPot otherVpPot otherVpPot_add_pGet esVpPot_pSet_eq
   combPot combVSendPost combVRecvPost combCommitPost EngineCombSpec vpPot_of_comb
   deliverEC_comb_potOKInv injectEC_comb_potOKInv implEC_comb_potOKInv)

section CkaPotOK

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

local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "vpTyC" => @ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hsTyC" => @ckaHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "P_cka" => isGameQuery (G := CryptoGames.CKA.spec Γ CCoins T I)

local syntax:max "ckas!" ident : term
local macro_rules
  | `(ckas! $f) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

private def ckaVpPot (vp : (vpTyC).denote) : ℕ := if vp.2.2.2.2.1.isNone then 1 else 0
private def ckaCommitNeed (old _new : (vpTyC).denote) : ℕ := 1 + ckaVpPot old

private theorem ckaVpPot_le_one (vp : (vpTyC).denote) : ckaVpPot vp ≤ 1 := by unfold ckaVpPot; split <;> omega

private theorem ckaPotGen_le_two {hsTy : Ty S} (es : (esTy vpTyC hsTy).denote) : esVpPot ckaVpPot es ≤ 2 := by
  unfold esVpPot; have := ckaVpPot_le_one es.1.1.1; have := ckaVpPot_le_one es.1.1.2; split <;> omega

private theorem ckaIface_fwdU_zero (n : ℕ) : ((II).fwdU n).IsQueryBoundP P_cka 0 :=
  fwdU_inl_zero (fun _ => by simp [isGameQuery]) n

private theorem potInv_bind_cka {Γ' : List (Ty S)} {τ₁ τ₂ : Ty S} {B : τ₂.denote → ℕ}
    {m : Comp OO II Γ' τ₁} {k : Comp OO II (τ₁ :: Γ') τ₂} {env : Env Γ'} (r : ℕ) {n : ℕ}
    (hmn : m.queries (fun _ => 1) (fun _ => 0) + r ≤ n)
    (hk : ∀ x, PotOKInv P_cka (fun _ => True) B (k.eval (.cons x env)) r) :
    PotOKInv P_cka (fun _ => True) B ((Comp.bind m k).eval env) n :=
  PotOKInv.bind'
    (Comp.queryBound_eval P_cka (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) ckaIface_fwdU_zero m env) hk hmn

private def ckaStartSendPostGen {hsTy : Ty S} (m m_other : ℕ)
    (res : (Ty.prod (.opt (.prod (.opt (.base .γ)) (.prod (.base .t) (.prod (.base .sig) (.base .ss)))))
      hsTy : Ty S).denote) : ℕ :=
  match res.1 with | none => m | some (γ', _, _, _) => m + m_other + (if γ'.isNone then 1 else 0)

private def ckaVpOptPostGen {hsTy : Ty S} (m m_other : ℕ)
    (res : (Ty.prod (.opt vpTyC) hsTy : Ty S).denote) : ℕ :=
  match res.1 with | none => m | some vp' => m + m_other + ckaVpPot vp'

private theorem ckaQueryCorr_potOK {Γ' : List (Ty S)}
    (c : Comp OO II Γ' (.opt (.base .γ))) (cond : Expr OO Γ' .bool)
    {τ : Ty S} (B : τ.denote → ℕ) {onNone : Comp OO II (.opt (.base .γ) :: Γ') τ}
    {onSome : Comp OO II (.base .γ :: .opt (.base .γ) :: Γ') τ} {onElse : Comp OO II Γ' τ}
    (ρ : Env Γ') (r : ℕ) (hq : c.queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (hN : PotOKInv P_cka (fun _ => True) B (onNone.eval (.cons none ρ)) r)
    (hS : ∀ g, PotOKInv P_cka (fun _ => True) B (onSome.eval (.cons g (.cons (some g) ρ))) r)
    (hE : PotOKInv P_cka (fun _ => True) B (onElse.eval ρ) (1 + r)) :
    PotOKInv P_cka (fun _ => True) B
      ((Comp.ite cond (Comp.bind c (Comp.caseOpt .v0 onNone onSome)) onElse).eval ρ) (1 + r) :=
  potInv_ite (fun _ => potInv_bind_cka r (by omega) fun _ =>
    potInv_caseOpt
      (fun h => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at h; subst h; exact hN)
      (fun g h => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at h; subst h; exact hS g))
    (fun _ => hE)

private structure CkaHooksPotOK {hsTy : Ty S}
    (hk : HooksC OO II (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsTy) : Prop where
  startSend_pot : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpTyC))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γvE : Expr OO Γ' (.opt (.base .γ)))
    (σE : Expr OO Γ' (.base .sig)) (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m m_other : ℕ),
    PotOKInv P_cka (fun _ => True) (ckaStartSendPostGen m m_other) ((hk.startSend hE ctxE pE tE γvE σE rE).eval ρ)
      (1 + m + m_other + (if (γvE.eval ρ).isNone then 1 else 0))
  startRecv_q : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) ctxE pE tE γvE σE tnE,
    (hk.startRecv hE ctxE pE tE γvE σE tnE).queries (fun _ => 1) (fun _ => 0) = 0
  fsSend_q : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) ctxE pE tE ssE hdrE mE pairE,
    (hk.fsSend hE ctxE pE tE ssE hdrE mE pairE).queries (fun _ => 1) (fun _ => 0) = 0
  fsRecv_q : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) ctxE pE tE rsE hdrE eE recE,
    (hk.fsRecv hE ctxE pE tE rsE hdrE eE recE).queries (fun _ => 1) (fun _ => 0) = 0
  commit_pot : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpTyC))
    (pE : Expr OO Γ' .bool) (oldE newE : Expr OO Γ' vpTyC) (ρ : Env Γ') (m m_other : ℕ),
    PotOKInv P_cka (fun _ => True) (ckaVpOptPostGen m m_other) ((hk.commit hE ctxE pE oldE newE).eval ρ)
      (1 + m + m_other + ckaVpPot (oldE.eval ρ))
  reveal_q : ∀ {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) ctxE pE vpE,
    (hk.reveal hE ctxE pE vpE).queries (fun _ => 1) (fun _ => 0) ≤ 1

private theorem CkaHooksPotOK.toEngine {hsTy : Ty S}
    {hk : HooksC OO II (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsTy}
    (hhk : CkaHooksPotOK hk) :
    EngineCombSpec P_cka hk (fun _ => True) (fun _ => 0) ckaVpPot ckaCommitNeed where
  vSendC_pot hE ctxE pE sE mE pairE rE ρ m m_other _ := by
    unfold vSendC vSendStep1C; rw [eval_bind_ret, eval_bind]
    refine PotOKInv.bindPot (P := P_cka)
      (Inv₁ := fun _ : (Ty.prod (.opt vpTyC) hsTy : Ty S).denote => True)
      (B₁ := ckaVpOptPostGen m m_other) ?_ fun _ _ => ?_
    · rw [eval_bind_ret]
      refine potInv_ite (P := P_cka) (fun _ => ?_) (fun _ => potInv_ret trivial
        (by simp only [ckaVpOptPostGen, Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
      rw [eval_bind]
      exact PotOKInv.bindPot
        ((hhk.startSend_pot _ _ _ _ _ _ _ _ m m_other).mono
          (by simp only [ckaVpPot, vpΓ, Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
        fun _ _ => potInv_caseOpt
          (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN
                        exact potInv_ret trivial (by simp [ckaStartSendPostGen, ckaVpOptPostGen, hN, Expr.eval]))
          fun _ hS => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
                         exact potInv_ret trivial (by simp [ckaStartSendPostGen, ckaVpOptPostGen, ckaVpPot, vpMk, hS, Expr.eval, Expr.v0, Expr.v1])
    · exact potInv_caseOpt
        (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN
                      exact potInv_ret (fun _ _ => trivial) (by simp [ckaVpOptPostGen, combVSendPost, hN, Expr.eval]))
        fun s1 hS => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
          refine potInv_caseOpt
            (fun _ => potInv_ret (fun _ _ => trivial) (by simp [ckaVpOptPostGen, combVSendPost, hS, Expr.eval, Expr.v0, Expr.v1]))
            fun _ _ => ?_
          rw [eval_bind]
          exact PotOKInv.bindPot
            (potInv_comp_const ckaIface_fwdU_zero _ _ (m + m_other + ckaVpPot s1) _ (fun _ => le_rfl)
              (by rw [hhk.fsSend_q]; simp [ckaVpOptPostGen, hS]))
            fun _ _ => potInv_caseOpt
              (fun _ => potInv_ret (fun _ _ => trivial) (by simp only [combVSendPost, Expr.eval]; omega))
              fun _ _ => potInv_ret (fun _ _ => trivial)
                (by simp [combVSendPost, ckaVpPot, vpSetVS, vpMk, vpΓ, letE_eval, Expr.eval, Expr.v0, Expr.v3])
  vRecvC_pot hE ctxE pE sE cE recE ρ m m_other _ :=
    (potInv_comp_const ckaIface_fwdU_zero _ _ (1 + m + 0 + m_other + ckaVpPot (sE.eval ρ)) _
      (fun res => by rcases res with ⟨_ | (_ | ⟨_, _, _, _⟩), _⟩ <;> simp only [combVRecvPost, ckaCommitNeed] <;> omega)
      (by simp [vRecvC, vRecvStep1C, hhk.startRecv_q, hhk.fsRecv_q, Comp.queries])).imp
      (fun _ _ _ _ => trivial) (fun _ _ => le_rfl)
  commitEC_pot L _ esE sE pE oldE newE posE ρ m hab _ _ _ _ := by
    unfold commitEC; rw [eval_bind_ret, eval_bind]
    set m_other := otherVpPot ckaVpPot (sE.eval ρ).1 (pE.eval ρ)
    have hCom := hhk.commit_pot (esH (.fst (Expr.v0 (O := OO)))) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
      (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
      (.cons ((esE.pair ((cAcceptE L sE pE newE posE).pair (pE.pair (oldE.pair newE)))).eval ρ) ρ) m m_other
    rw [show m + 0 + m_other + ckaCommitNeed (oldE.eval ρ) (newE.eval ρ) =
        1 + m + m_other + ckaVpPot (oldE.eval ρ) by unfold ckaCommitNeed; omega]
    exact PotOKInv.bindPot hCom fun _ _ => potInv_caseOpt
      (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN
                    exact potInv_ret ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩
                      (by simp [ckaVpOptPostGen, combCommitPost, combPot, esMk, hN, Expr.eval]))
      fun new' hS => by
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS
        refine potInv_ret ⟨⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩ ?_
        simp only [ckaVpOptPostGen, combCommitPost, combPot, hS, esMk, esAbort, pair_eval,
          cGsSetStP_st, cAcceptE_st, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero,
          Env.get_cons_succ, hab, Bool.false_eq_true, ↓reduceIte]
        dsimp only [m_other]
        rcases Bool.eq_false_or_eq_true (pE.eval ρ) with hp | hp <;>
          simp only [hp, Bool.false_eq_true, ↓reduceIte, otherVpPot] <;> omega
  reveal_pot hE ctxE pE vpE ρ r _ :=
    potInv_comp_const ckaIface_fwdU_zero _ _ r (1 + r + 0) (fun _ => by omega) (by have := hhk.reveal_q hE ctxE pE vpE; omega)

local macro "cka_ss_ret" : tactic =>
  `(tactic| exact potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval]))

private theorem ckaStartSendC_potOK (Δcka : ℕ) (mo : Mode) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTyC) (ctxE : Expr OO Γ' (cGsTy vpTyC))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat) (γvE : Expr OO Γ' (.opt (.base .γ)))
    (σE : Expr OO Γ' (.base .sig)) (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m m_other : ℕ) :
    PotOKInv P_cka (fun _ => True) (ckaStartSendPostGen m m_other)
      ((ckas! ckaStartSendC Δcka mo hE ctxE pE tE γvE σE rE).eval ρ)
      (1 + m + m_other + (if (γvE.eval ρ).isNone then 1 else 0)) := by
  unfold ckaStartSendC; rw [eval_bind_ret]
  refine potInv_caseOpt (fun hN => ?_) (fun _ _ =>
    potInv_bind_cka (m + m_other) (by simp [Comp.queries]; omega) fun _ => by cka_ss_ret)
  have hγ : (γvE.eval ρ).isNone = true := by simp [Expr.eval, Expr.v0] at hN; simp [hN]
  exact potInv_bind_cka (1 + (m + m_other)) (by simp [hγ, Comp.queries]; omega) fun _ =>
    potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval]; omega)) fun _ _ =>
      ckaQueryCorr_potOK _ _ _ _ (m + m_other) (by simp [Comp.queries])
        (by cka_ss_ret) (fun _ => by cka_ss_ret) (by cka_ss_ret)

private theorem ckaCommitBody_potOK (Δcka : ℕ) (mo : Mode) {hsTy : Ty S} {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (pE : Expr OO Γ' .bool) (oldE newE : Expr OO Γ' vpTyC)
    (ρ : Env Γ') (m m_other : ℕ) :
    PotOKInv P_cka (fun _ => True) (ckaVpOptPostGen m m_other)
      ((Comp.bind (Comp.ret (I := II) (.pair hE (.pair pE (.pair oldE newE))))
        (Comp.ite (.and (.lt (vpTcurNat (.fst (.snd (.snd .v0)))) (vpTcurNat (.snd (.snd (.snd .v0)))))
            (.not (isSomeE (vpΓ (.fst (.snd (.snd .v0)))))))
          (Comp.bind (Comp.query (I := II) CKATag.receive (.fst (.snd .v0)))
            (Comp.caseOpt .v0 (Comp.ret (.pair .none (.fst .v1)))
              (Comp.ite (leN (.nat (mo.tH + Δcka)) (vpTcurNat (.snd (.snd (.snd .v2)))))
                (Comp.bind (Comp.query (I := II) CKATag.corr (.fst (.snd .v2)))
                  (Comp.caseOpt .v0 (Comp.ret (.pair .none (.fst .v3)))
                    (Comp.ret (.pair (.some (vpSetΓ (.snd (.snd (.snd .v4))) (.some .v0))) (.fst .v4)))))
                (Comp.ret (.pair (.some (.snd (.snd (.snd .v2)))) (.fst .v2))))))
          (Comp.ret (.pair (.some (.snd (.snd (.snd .v0)))) (.fst .v0))))).eval ρ)
      (1 + m + m_other + ckaVpPot (oldE.eval ρ)) := by
  rw [eval_bind_ret]
  refine potInv_ite (fun hc => ?_) (fun _ => potInv_ret trivial (by
    simp only [ckaVpOptPostGen, Expr.eval, Expr.v0, Env.get_cons_zero]; have := ckaVpPot_le_one (newE.eval ρ); omega))
  have hOld : ckaVpPot (oldE.eval ρ) = 1 := by
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero, isSomeE, vpΓ, Bool.and_eq_true, Bool.not_eq_true'] at hc
    cases hγ : (oldE.eval ρ).2.2.2.2.1 <;> simp [ckaVpPot, hγ] at hc ⊢
  exact potInv_bind_cka (1 + (m + m_other)) (by simp [hOld, Comp.queries]; omega) fun _ =>
    potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaVpOptPostGen, Expr.eval]; omega)) fun _ _ =>
      ckaQueryCorr_potOK _ _ _ _ (m + m_other) (by simp [Comp.queries])
        (potInv_ret trivial (by simp [ckaVpOptPostGen, Expr.eval]))
        (fun _ => potInv_ret trivial (by
          simp [ckaVpOptPostGen, ckaVpPot, vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat,
            letE_eval, Expr.eval, Expr.v0, Expr.v4]))
        (potInv_ret trivial (by
          simp only [ckaVpOptPostGen, Expr.eval, Expr.v2, Env.get_cons_succ, Env.get_cons_zero]
          have := ckaVpPot_le_one (newE.eval ρ); omega))

private theorem hooksCKAC_potOK (B Δcka : ℕ) (mo : Mode) : CkaHooksPotOK (ckas! hooksCKAC B Δcka mo) :=
  ⟨ckaStartSendC_potOK Δcka mo, fun _ _ _ _ _ _ _ => by simp [hooksCKAC, ckaStartRecvC, Comp.queries],
   fun _ _ _ _ _ _ _ _ => by simp [hooksCKAC, ckaFsSendC, Comp.queries],
   fun _ _ _ _ _ _ _ _ => by simp [hooksCKAC, ckaFsRecvC, Comp.queries],
   fun hE _ pE oldE newE ρ m m_other => ckaCommitBody_potOK Δcka mo hE pE oldE newE ρ m m_other,
   fun _ _ _ _ => by simp [hooksCKAC, ckaRevealC, Comp.queries]⟩

private theorem hooksCKABucketC_potOK (B Δcka : ℕ) (tL : Option ℕ) :
    CkaHooksPotOK (ckas! hooksCKABucketC B Δcka tL) :=
  ⟨ckaStartSendC_potOK Δcka ⟨true, tL, 0⟩, fun _ _ _ _ _ _ _ => by simp [hooksCKABucketC, Comp.queries],
   fun _ _ _ _ _ _ _ _ => by simp [hooksCKABucketC, ckaFsSendC, Comp.queries],
   fun _ _ _ _ _ _ _ _ => by simp [hooksCKABucketC, ckaFsRecvC, Comp.queries],
   fun hE _ pE oldE newE ρ m m_other => ckaCommitBody_potOK Δcka ⟨true, tL, 0⟩ hE pE oldE newE ρ m m_other,
   fun _ _ _ _ => by simp [hooksCKABucketC, ckaRevealC, Comp.queries]⟩

private theorem hooksCKAUC_potOK (B Δcka : ℕ) (mo : Mode) : CkaHooksPotOK (ckas! hooksCKAUC B Δcka mo) :=
  ⟨fun hE _ _ _ γvE _ _ ρ m m_other => by
    dsimp only [hooksCKAUC]; unfold ckaStartSendUC; rw [eval_bind_ret]
    refine potInv_caseOpt (fun hN => ?_) (fun _ _ =>
      potInv_bind_cka (m + m_other) (by simp [Comp.queries]; omega) fun _ =>
        potInv_bind_cka (m + m_other) (by simp [Comp.queries]) fun _ => by cka_ss_ret)
    have hγ : (γvE.eval ρ).isNone = true := by simp [Expr.eval, Expr.v0] at hN; simp [hN]
    exact potInv_bind_cka (1 + (m + m_other)) (by simp [hγ, Comp.queries]; omega) fun _ =>
      potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaStartSendPostGen, Expr.eval]; omega)) fun _ _ =>
        potInv_bind_cka (1 + (m + m_other)) (by simp [Comp.queries]) fun _ =>
          ckaQueryCorr_potOK _ _ _ _ (m + m_other) (by simp [Comp.queries])
            (by cka_ss_ret) (fun _ => by cka_ss_ret) (by cka_ss_ret),
   fun _ _ _ _ _ _ _ => by simp [hooksCKAUC, Comp.queries],
   fun _ _ _ _ _ _ _ _ => by simp [hooksCKAUC, Comp.queries],
   fun _ _ _ _ _ _ _ _ => by simp [hooksCKAUC, Comp.queries],
   fun hE _ pE oldE newE ρ m m_other => ckaCommitBody_potOK Δcka mo hE pE oldE newE ρ m m_other,
   fun _ _ _ _ => by simp [hooksCKAUC, Comp.queries]⟩

private def ckaBucketPot (st : (@ckaBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E).denote) : ℕ :=
  esVpPot ckaVpPot st.1

private theorem redCKAAuthBucketProg_handle_potOK (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ)
    (m : ℕ) (qv : (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E).denote)
    (sv : (@ckaBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E).denote) :
    PotOKInv P_cka (fun _ => True) (fun x => m + ckaBucketPot x.2)
      (((ckas! redCKAAuthBucketProg L B Δcka qep maxSkip tL).handle).eval (.cons sv (.cons qv .nil)))
      (1 + m + ckaBucketPot sv) := by
  have hEng := (ckas! hooksCKABucketC_potOK B Δcka tL).toEngine
  dsimp only [redCKAAuthBucketProg]; rw [eval_bind_ret]
  refine potInv_caseSum (fun _ _ => potInv_caseSum (fun _ _ => potInv_caseSum (fun _ _ =>
    potInv_caseSum (fun x _ => ?_) (fun _ _ => potInv_ret trivial (by
      simp only [ckaBucketPot, Expr.eval, Expr.v0, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]; omega)))
    (fun _ _ => ?_)) (fun _ _ => ?_)) (fun _ _ => ?_)
  · rw [eval_bind_ret]
    refine potInv_ite (fun _ => potInv_ret trivial (by
      simp only [ckaBucketPot, Expr.eval, Expr.v0, Expr.v5, Env.get_cons_zero, Env.get_cons_succ]; omega)) fun hNotOr => ?_
    have hab : sv.1.2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0, Expr.v5] at hNotOr; exact hNotOr.1
    refine potInv_caseOpt (fun _ => potInv_ret trivial (by
      simp only [ckaBucketPot, Expr.eval, Expr.v0, Expr.v5, Env.get_cons_zero, Env.get_cons_succ]; omega)) fun s1 hs1 => ?_
    have hs1St : s1.1 = sv.1.1.1 := cEpMgmtE_some_st (2 + Δcka) qep _ _ _ _ hs1
    rw [eval_bind]; set p0 := x.1; set m_other := otherVpPot ckaVpPot s1.1 p0
    have hPreEq : 1 + m + ckaBucketPot sv = 1 + m + 0 + m_other + ckaVpPot (if p0 then s1.1.2 else s1.1.1) := by
      have hp := otherVpPot_add_pGet ckaVpPot s1.1 p0
      simp only [ckaBucketPot, esVpPot, hab, Bool.false_eq_true, ↓reduceIte, ← hs1St]; omega
    rw [hPreEq]
    exact PotOKInv.bindPot (B₁ := combVSendPost (fun _ => 0) ckaVpPot m m_other)
      (by convert hEng.vSendC_pot _ _ _ _ _ _ _ _ m m_other trivial using 2; rw [pGet_eval_st]; rfl)
      fun _ _ => potInv_caseOpt
        (fun hN => by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hN
                      exact potInv_ret trivial (by simp [combVSendPost, ckaBucketPot, esVpPot, esMk, hN, Expr.eval]))
        fun stCt hS => by
          simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hS; refine potInv_ret trivial ?_
          simp only [combVSendPost, hS, ckaBucketPot, esVpPot, esMk, esAbort, pair_eval, cRecordE_st,
            Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab, Bool.false_eq_true, ↓reduceIte]
          have hEq := esVpPot_pSet_eq ckaVpPot s1.1 x.1 stCt.1; dsimp only [m_other, p0] at hEq ⊢
          by_cases hp : x.1 = true <;> (simp only [hp, Bool.false_eq_true, ↓reduceIte, otherVpPot]; omega)
  · exact (eval_bind _ _ _).symm ▸ PotOKInv.bindPot
      (vpPot_of_comb (deliverEC_comb_potOKInv hEng L maxSkip (bucketAuthCfgEC Δcka tL) (.fst (Expr.v3 (O := OO))) .v0 _ m ⟨trivial, trivial⟩))
      (fun _ _ => potInv_ret trivial (by simp [ckaBucketPot, Expr.eval, Expr.v0, Expr.v4]))
  · exact (eval_bind _ _ _).symm ▸ PotOKInv.bindPot
      (vpPot_of_comb (injectEC_comb_potOKInv hEng L (2 + Δcka) qep (bucketAuthCfgEC Δcka tL) (.fst (Expr.v2 (O := OO))) .v0 _ m ⟨trivial, trivial⟩))
      (fun _ _ => potInv_ret trivial (by simp [ckaBucketPot, Expr.eval, Expr.v0, Expr.v3]))
  · refine potInv_ite (fun _ => potInv_ret trivial (by
      simp only [ckaBucketPot, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; omega)) fun hNotRef => ?_
    have hab : sv.1.2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0, Expr.v1] at hNotRef; exact hNotRef.1
    exact potInv_bind_cka (m + ckaBucketPot sv) (by simp [ckaRevealC, Comp.queries]; omega) fun _ =>
      potInv_caseOpt (fun _ => potInv_ret trivial (by simp [ckaBucketPot, esVpPot, esMk, Expr.eval]))
        fun _ _ => potInv_ret trivial (by
          simp only [ckaBucketPot, esVpPot, esMk, esAbort, pair_eval, cAfterCorrE_st, esG,
            Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab, Bool.false_eq_true, ↓reduceIte]; rfl)

private theorem ckaRed_makesAtMostQueries
    (R : CostedReduction OO II
      (CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (ckaSMCodec KC Γ CCoins T I KR RSt K SS RS M E) .unit .unit .bool .bool)
    (pot : R.σ.denote → ℕ) (hPot : ∀ s, pot s ≤ 2) (q : ℕ)
    (A : CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hA : MakesAtMostQueries A q) (hTot : R.totalQueries (fun _ => 1) (fun _ => 0) q = 2 * q)
    (hInitQ : R.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hStep : ∀ (m : ℕ) qv sv, PotOKInv P_cka (fun _ => True) (fun x => m + pot x.2)
      (R.handle.eval (.cons sv (.cons qv .nil))) (1 + m + pot sv))
    (hFinQ : R.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    (R.eval (fun _ => A) ()).IsQueryBoundP (· matches .inr _) (min (2 * q) (q + 2)) := by
  have hA' : A.IsQueryBoundP (isGameQuery (G := CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) q :=
    hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl])
  exact (isQueryBoundP_min
    (by have hSyn := CostedReduction.queryBound_eval R P_cka (fun _ => 1) (fun _ => 0)
          (fun _ _ _ => le_rfl) ckaIface_fwdU_zero (fun _ => A) q (fun _ => hA') ()
        rwa [hTot] at hSyn)
    (costedReduction_potOKInv_isQueryBoundP ckaIface_fwdU_zero R (fun _ => True) pot q 2 A hA'
      (potInv_comp_const ckaIface_fwdU_zero R.init (.cons () .nil) (q + 2) (q + 2)
        (fun as => by have := hPot as.2; omega) (by omega))
      (fun m qv sv _ => hStep m qv sv) hFinQ)).of_imp (fun x hx => by cases x <;> [cases hx; trivial])

theorem redCKAAuthBucketProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (q : ℕ)
    (A : CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) (hA : MakesAtMostQueries A q) :
    (((ckas! redCKAAuthBucketProg L B Δcka qep maxSkip tL).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 * q) (q + 2)) :=
  ckaRed_makesAtMostQueries _ ckaBucketPot (fun (s : (@ckaBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E).denote) => ckaPotGen_le_two s.1) q A hA
    (by simp [CostedReduction.totalQueries, redCKAAuthBucketProg, deliverEC, injectEC,
          vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC, hooksCKABucketC, Comp.queries, Nat.mul_comm])
    (by simp [redCKAAuthBucketProg, Comp.queries])
    (redCKAAuthBucketProg_handle_potOK L B Δcka qep maxSkip tL)
    (by simp [redCKAAuthBucketProg, Comp.queries])

theorem redCKAPrivProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ)
    (A : CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) (hA : MakesAtMostQueries A q) :
    (((ckas! redCKAPrivProg L B Δcka qep maxSkip tL t).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 * q) (q + 2)) :=
  ckaRed_makesAtMostQueries _ (esVpPot ckaVpPot) ckaPotGen_le_two q A hA
    (by rw [redCKAPrivProg_totalQueries, Nat.mul_comm]) (by simp [redCKAPrivProg, Comp.queries])
    (fun m qv sv => vpPot_of_comb (implEC_comb_potOKInv (hooksCKAC_potOK B Δcka ⟨false, tL, t⟩).toEngine
      L (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨false, tL, t⟩) (⟨false, tL, t⟩ : Mode).policy
      .v0 .v1 (.cons sv (.cons qv .nil)) m ⟨trivial, trivial⟩))
    (by simp [redCKAPrivProg, privOutC, Comp.queries])

theorem redCKAPrivUProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i q : ℕ)
    (A : CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) (hA : MakesAtMostQueries A q) :
    (((ckas! redCKAPrivUProg L B Δcka qep maxSkip tL i).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 * q) (q + 2)) :=
  ckaRed_makesAtMostQueries _ (esVpPot ckaVpPot) ckaPotGen_le_two q A hA
    (by simp [CostedReduction.totalQueries, redCKAPrivUProg, privOutC, implEC, transmitEC, challEC,
          deliverEC, injectEC, corrEC, vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC,
          hooksCKAUC, ckaStartSendUC, Comp.queries, Nat.mul_comm])
    (by simp [redCKAPrivUProg, initCKAEStateC_queries, Comp.queries])
    (fun m qv sv => vpPot_of_comb (implEC_comb_potOKInv (hooksCKAUC_potOK B Δcka ⟨false, tL, i⟩).toEngine
      L (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨false, tL, i⟩) (⟨false, tL, i⟩ : Mode).policy
      .v0 .v1 (.cons sv (.cons qv .nil)) m ⟨trivial, trivial⟩))
    (by simp [redCKAPrivUProg, privOutC, Comp.queries])

end CkaPotOK

end

end Computational.Proofs.ReductionDsl.SM.RedCKAPotOK
