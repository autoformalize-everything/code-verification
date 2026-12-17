/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.PotOKEngine -- proof-setup: allow-public-import

/-!
# Hook-level potential bounds for FS-AEAD reductions

Defines the invariant-carrying potential predicate `PotOKInvFS`, the one-credit hook potential
`fsHPot`, and the virtual-party invariant `fsVpInv`, and proves potential preservation for
`hooksFSC`, `vSendC`, and `vRecvC`.
-/

namespace Computational.Proofs.ReductionDsl.SM.RedFSPotOKHooks

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Ops Env Expr Comp isGameQuery)
open _root_.CryptoGames.CKA (CKAOp ckaHdrTy ckaHdrCtTy)
open _root_.CryptoGames.PRFPRNG (prngSig prngOps fsaeadHeaderAdIface)
open _root_.CryptoGames.SM (partyDec letE_eval pair_eval ite_eval some_eval)
open _root_.CryptoGames.SM.Engine
  (cRecTy cGsTy vpVS vpVR vSendC vRecvC eval_bind eval_bind_ret)
open _root_.CryptoGames.SM.Construction
  (Header Mode fsHsTy fsVpTy fsEsTy
   fsHsSCorr fsHsExt fsHsMk fsHsSetCache fsHsSetTable fsHsSetTrans fsHsSetCountTrans
   fsHsSetSCorr fsHsSetExt lookupFC isExtE extOfE rootFSC fsStartSendC fsStartRecvC
   fsFsSendC fsFsRecvC fsCommitC rangeListC rangeListC_queries fsRevealC hooksFSC)

/-- Invariant-carrying potential predicate for `OracleComp` (alias of `PotOKEngine.PotOKInv`). -/
abbrev PotOKInvFS := @PotOKEngine.PotOKInv

alias pGet_eval_st_fs := PotOKEngine.pGet_eval_st
alias pSet_eval_st_fs := PotOKEngine.pSet_eval_st
alias cLeakE_st_fs := PotOKEngine.cLeakE_st
alias cEpMgmtE_some_st_fs := PotOKEngine.cEpMgmtE_some_st
alias cDeleteE_st_fs := PotOKEngine.cDeleteE_st
alias cAcceptE_st_fs := PotOKEngine.cAcceptE_st
alias cGsSetStP_st_fs := PotOKEngine.cGsSetStP_st
alias cGsSetWin_st_fs := PotOKEngine.cGsSetWin_st
alias cRecordE_st_fs := PotOKEngine.cRecordE_st
alias cAfterCorrE_st_fs := PotOKEngine.cAfterCorrE_st
alias ite_fst_eq_fs := PotOKEngine.ite_fst_eq
alias isQueryBoundP_min_fs := PotOKEngine.isQueryBoundP_min
alias PotOKInvFS.mono := PotOKEngine.PotOKInv.mono
alias PotOKInvFS.bindPot := PotOKEngine.PotOKInv.bindPot
alias PotOKInvFS.bind' := PotOKEngine.PotOKInv.bind'
alias potInvFS_ret := PotOKEngine.potInv_ret
alias potInvFS_ite := PotOKEngine.potInv_ite
alias potInvFS_caseOpt := PotOKEngine.potInv_caseOpt
alias potInvFS_caseSum := PotOKEngine.potInv_caseSum
alias potOKInvFS_simulateQ_handlerImpl_step1 := PotOKEngine.potInv_simulateQ_handlerImpl_step1

section FsPotOK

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
local notation "hsTy" => fsHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "vpTyFS" => fsVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "esTyFS" => fsEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "P_fs" => isGameQuery (G := CryptoGames.FSAEAD.spec SS RS (Header T) M E)

local syntax:max "fss!" ident : term
local macro_rules
  | `(fss! $f) =>
    `($f (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

/-- Per-party invariant ensuring externalized sender and receiver states at `tStar` have disjoint
party polarities. -/
@[expose] def fsVpInv (tStar : ℕ) (vp : (vpTyFS).denote) : Prop :=
  (vp.2.2.1 = some none → (partyDec vp.1).sendsIn tStar = true) ∧
  (vp.2.2.2.1 tStar = some none → (partyDec vp.1).sendsIn tStar = false)

local notation "fsVI" =>
  fsVpInv (KC := KC) (CCoins := CCoins) (I := I) (KR := KR) (K := K) (M := M) (E := E)

@[expose] def fsEsInv (tStar : ℕ) (es : (esTyFS).denote) : Prop :=
  fsVI tStar es.1.1.1 ∧ fsVI tStar es.1.1.2

/-- One-credit hook potential: `1` while neither `.cs` nor `.cr` has run, and `0` thereafter. -/
@[expose] def fsHPot (h : (hsTy).denote) : ℕ :=
  if !h.2.2.2.2.2.1 && h.2.2.2.2.2.2.isNone then 1 else 0

local notation "fsHP" => fsHPot (KC := KC) (Γ := Γ) (CCoins := CCoins) (KR := KR) (M := M)

@[expose] def fsPot (es : (esTyFS).denote) : ℕ := fsHP es.2.1

theorem fsVpInv_pGet (tStar : ℕ) (stAB : (vpTyFS).denote × (vpTyFS).denote) (p : Bool)
    (hAB : fsVpInv tStar stAB.1 ∧ fsVpInv tStar stAB.2) :
    fsVpInv tStar (if p then stAB.2 else stAB.1) := by cases p <;> simp [hAB.1, hAB.2]

private theorem fsVpInv_mk_tset (tStar : ℕ) (id0 : Bool) (σ' : RSt) (vS0 : Option (Option SS))
    (vR0 : ℕ → Option (Option RS)) (γ' : Γ) (curT0 : Option T) (tcur' t0 : ℕ) (rsv : Option RS)
    (h1 : vS0 = some none → (partyDec id0).sendsIn tStar = true)
    (h2 : vR0 tStar = some none → (partyDec id0).sendsIn tStar = false)
    (hNotSends : (partyDec id0).sendsIn t0 = false) :
    fsVI tStar (id0, σ', vS0, (fun j => if j = t0 then some rsv else vR0 j), γ', curT0, tcur') := by
  refine ⟨h1, fun hvr => ?_⟩
  by_cases hjt : tStar = t0
  · subst hjt; exact hNotSends
  · simp only [hjt, ↓reduceIte] at hvr; exact h2 hvr

@[local simp] private theorem fsHPot_setCache {O' : Ops S} {Γ' : List (Ty S)}
    (hE : Expr O' Γ' hsTy) (cE : Expr O' Γ' _) (ρ : Env Γ') :
    fsHP ((fsHsSetCache hE cE).eval ρ) = fsHP (hE.eval ρ) := rfl

@[local simp] private theorem fsHPot_setTable {O' : Ops S} {Γ' : List (Ty S)}
    (hE : Expr O' Γ' hsTy) (tblE : Expr O' Γ' _) (ρ : Env Γ') :
    fsHP ((fsHsSetTable hE tblE).eval ρ) = fsHP (hE.eval ρ) := rfl

@[local simp] private theorem fsHPot_setTrans {O' : Ops S} {Γ' : List (Ty S)}
    (hE : Expr O' Γ' hsTy) (trE : Expr O' Γ' _) (ρ : Env Γ') :
    fsHP ((fsHsSetTrans hE trE).eval ρ) = fsHP (hE.eval ρ) := rfl

@[local simp] private theorem fsHPot_setCountTrans {O' : Ops S} {Γ' : List (Ty S)}
    (hE : Expr O' Γ' hsTy) (cntE : Expr O' Γ' .nat) (trE : Expr O' Γ' _) (ρ : Env Γ') :
    fsHP ((fsHsSetCountTrans hE cntE trE).eval ρ) = fsHP (hE.eval ρ) := rfl

@[local simp] private theorem fsHPot_setSCorr_true {O' : Ops S} {Γ' : List (Ty S)}
    (hE : Expr O' Γ' hsTy) (ρ : Env Γ') :
    fsHP ((fsHsSetSCorr hE (.bool true)).eval ρ) = 0 := by simp [fsHPot, fsHsSetSCorr, fsHsMk, Expr.eval]

@[local simp] private theorem fsHPot_setExt_some {O' : Ops S} {Γ' : List (Ty S)}
    (hE : Expr O' Γ' hsTy) (exE : Expr O' Γ' (.prod (.base .ss) (.base .rs))) (ρ : Env Γ') :
    fsHP ((fsHsSetExt hE (.some exE)).eval ρ) = 0 := by simp [fsHPot, fsHsSetExt, fsHsMk, Expr.eval]

@[local simp] private theorem fsHPot_isExtE (L j : ℕ) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') :
    fsHP (((isExtE L j hE ikE).eval ρ).2) = fsHP (hE.eval ρ) := by
  unfold isExtE; simp only [letE_eval, pair_eval, ite_eval]; split_ifs <;> rfl

@[simp] theorem fsHPot_extOfE (L j : ℕ) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (sidE : Expr OO Γ' (.opt (.base .i))) (ρ : Env Γ') :
    fsHP (((extOfE L j hE sidE).eval ρ).2) = fsHP (hE.eval ρ) := by
  unfold extOfE; simp only [letE_eval, pair_eval]
  cases sidE.eval ρ <;> simp [Expr.eval, Expr.v0, Expr.v1, fsHPot_isExtE]

theorem extOfE_none_fst (L j : ℕ) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (sidE : Expr OO Γ' (.opt (.base .i))) (ρ : Env Γ')
    (hsid : sidE.eval ρ = none) : ((extOfE L j hE sidE).eval ρ).1 = false := by
  unfold extOfE; simp [Expr.eval, Expr.v0, hsid]

theorem fsIface_fwdU_zero (n : ℕ) : ((II).fwdU n).IsQueryBoundP P_fs 0 :=
  PotOKEngine.fwdU_inl_zero (fun _ => by simp [isGameQuery]) n

theorem potInvFS_comp_const {Γ' : List (Ty S)} {τ : Ty S}
    (c : Comp OO II Γ' τ) (ρ : Env Γ') {B : τ.denote → ℕ} (r n : ℕ)
    (hB : ∀ a, B a ≤ r) (hq : c.queries (fun _ => 1) (fun _ => 0) + r ≤ n) :
    PotOKInvFS P_fs (fun _ => True) B (c.eval ρ) n :=
  PotOKEngine.potInv_comp_const fsIface_fwdU_zero c ρ r n hB hq

private theorem potInvFS_bind_const {Γ' : List (Ty S)} {τ₁ τ₂ : Ty S}
    {Inv : τ₂.denote → Prop} {B : τ₂.denote → ℕ}
    {c : Comp OO II Γ' τ₁} {k : Comp OO II (τ₁ :: Γ') τ₂} {ρ : Env Γ'} (r : ℕ) {n : ℕ}
    (hq : c.queries (fun _ => 1) (fun _ => 0) + r ≤ n)
    (hk : ∀ a, PotOKInvFS P_fs Inv B (k.eval (.cons a ρ)) r) :
    PotOKInvFS P_fs Inv B ((Comp.bind c k).eval ρ) n :=
  (eval_bind _ _ _).symm ▸ PotOKInvFS.bindPot (potInvFS_comp_const c ρ r n (fun _ => le_rfl) hq) (fun a _ => hk a)

local syntax "fs_ret" (term),* : tactic
local macro_rules
  | `(tactic| fs_ret) => `(tactic| exact potInvFS_ret trivial (by simp [Expr.eval]))
  | `(tactic| fs_ret $a) => `(tactic| exact potInvFS_ret trivial (by simp [$a:term, Expr.eval]))
  | `(tactic| fs_ret $a, $b) => `(tactic| exact potInvFS_ret trivial (by simp [$a:term, $b:term, Expr.eval]))

local macro "fs_ret_o" v:term : tactic =>
  `(tactic| exact potInvFS_ret trivial (by simp only [$v:term, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; omega))

private theorem lookupFC_potOKInv (L : ℕ) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') (m : ℕ) :
    PotOKInvFS P_fs (fun _ => True) (fun x => m + fsHP x.2)
      ((fss! lookupFC L hE ikE).eval ρ) (m + fsHP (hE.eval ρ)) := by
  unfold lookupFC; rw [eval_bind_ret]
  exact potInvFS_caseOpt
    (fun _ => potInvFS_bind_const (m + fsHP (hE.eval ρ)) (by simp [Comp.queries]) fun _ => by fs_ret Expr.v0, Expr.v1)
    (fun _ _ => by fs_ret Expr.v1)

theorem rootFSC_potOKInv (L : ℕ) (mo : Mode) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (tE : Expr OO Γ' .nat)
    (ikE : Expr OO Γ' (.base .i)) (σE : Expr OO Γ' (.base .sig)) (ρ : Env Γ') (m : ℕ) :
    PotOKInvFS P_fs (fun x => x.1.2.2 ≠ none → tE.eval ρ = mo.tStar) (fun x => m + fsHP x.2)
      ((fss! rootFSC L mo hE tE ikE σE).eval ρ) (m + fsHP (hE.eval ρ)) := by
  unfold rootFSC; rw [eval_bind_ret]
  refine potInvFS_ite (fun _ => potInvFS_ret (fun h => absurd rfl h) (by simp [Expr.eval, Expr.v0]))
    (fun _ => potInvFS_ite (fun htEq => ?_) (fun _ => potInvFS_ite
      (fun _ => potInvFS_bind_const (m + fsHP (hE.eval ρ)) (by simp [Comp.queries]) fun _ =>
        potInvFS_ret (fun h => absurd rfl h) (by simp [Expr.eval, Expr.v1]))
      (fun _ => potInvFS_ret (fun h => absurd rfl h) (by simp [Expr.eval, Expr.v0]))))
  have htStar : tE.eval ρ = mo.tStar := by simpa [Expr.eval, Expr.v0, Env.get_cons_zero] using htEq
  refine potInvFS_ite
    (fun _ => potInvFS_bind_const (m + fsHP (hE.eval ρ)) (by simp [Comp.queries]) fun _ =>
      potInvFS_bind_const (m + fsHP (hE.eval ρ)) (by simp [Comp.queries]) fun _ =>
        potInvFS_ret (fun _ => htStar) (by simp [Expr.eval, Expr.v2])) fun _ => ?_
  rw [eval_bind]
  have hLk := fss! lookupFC_potOKInv L (.fst (Expr.v0 (O := OO))) (.fst (.snd (.snd .v0)))
    (.cons (hE.eval ρ, tE.eval ρ, ikE.eval ρ, σE.eval ρ) ρ) m
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hLk
  exact PotOKInvFS.bindPot hLk (fun _ _ => potInvFS_ret (fun _ => htStar) (by simp [Expr.eval, Expr.v0]))

private theorem fsStartSendC_potOKInv (L : ℕ) (mo : Mode) (j : ℕ) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ)) (σE : Expr OO Γ' (.base .sig))
    (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m : ℕ) :
    PotOKInvFS P_fs
      (fun res => ∀ tup, res.1 = some tup → tup.2.2.2 = none → tE.eval ρ = mo.tStar)
      (fun res => m + fsHP res.2)
      ((fss! fsStartSendC L mo j hE ctxE pE tE γE σE rE).eval ρ) (m + fsHP (hE.eval ρ)) := by
  unfold fsStartSendC; rw [eval_bind_ret]
  refine potInvFS_bind_const (m + fsHP (hE.eval ρ)) (by simp [Comp.queries]) fun coins => ?_
  rw [eval_bind]
  have hRoot := fss! rootFSC_potOKInv L mo (.fst (Expr.v1 (O := OO))) (.fst (.snd .v1))
    (.snd (.snd (Expr.op (O := OO) CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0))))
    (.fst (.snd (.snd (.snd .v1))))
    (.cons coins (.cons (hE.eval ρ, tE.eval ρ, γE.eval ρ, σE.eval ρ, rE.eval ρ) ρ)) m
  simp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hRoot
  refine PotOKInvFS.bindPot hRoot fun rootOut hRootInv =>
    potInvFS_ret ?_ (by simp [fsHPot_extOfE, Expr.eval, Expr.v0])
  intro tup htup hssv
  simp only [some_eval, Option.some.injEq, pair_eval, ite_eval] at htup; subst htup
  apply hRootInv; intro hsidNone
  have hextFalse := extOfE_none_fst L j (.snd (Expr.v0 (O := OO))) (.snd (.snd (.fst .v0)))
    (.cons rootOut (.cons coins (.cons ((hE.pair (tE.pair (γE.pair (σE.pair rE)))).eval ρ) ρ)))
    (by simpa [Expr.eval, Expr.v0, Env.get_cons_zero] using hsidNone)
  simp [Expr.eval, Expr.v0, Env.get_cons_zero] at hssv
  exact Bool.noConfusion (hextFalse.symm.trans hssv)

private theorem fsStartRecvC_potOKInv (L : ℕ) (mo : Mode) (j : ℕ) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (γE : Expr OO Γ' (.base .γ)) (σE : Expr OO Γ' (.base .sig))
    (tnE : Expr OO Γ' (.base .t)) (ρ : Env Γ') (m : ℕ) :
    PotOKInvFS P_fs (fun _ => True) (fun res => m + fsHP res.2)
      ((fss! fsStartRecvC L mo j hE ctxE pE tE γE σE tnE).eval ρ) (m + fsHP (hE.eval ρ)) := by
  unfold fsStartRecvC; rw [eval_bind_ret]
  refine potInvFS_caseOpt
    (fun _ => potInvFS_ite (fun _ => potInvFS_ite (fun _ => by fs_ret Expr.v0) (fun _ => ?_))
      (fun _ => by fs_ret Expr.v0))
    (fun _ _ => by fs_ret Expr.v0, Expr.v1)
  rw [eval_bind]
  have hLk := fss! lookupFC_potOKInv L (.fst (Expr.v0 (O := OO)))
    (.snd (Expr.op (O := OO) CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0)))))))
    (.cons (hE.eval ρ, tE.eval ρ, γE.eval ρ, σE.eval ρ, tnE.eval ρ) ρ) m
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hLk
  exact PotOKInvFS.bindPot hLk (fun _ _ => by fs_ret Expr.v0)

private theorem fsFsSendC_potOKInv (Δcka : ℕ) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (ssvE : Expr OO Γ' (.opt (.base .ss))) (hdrE : Expr OO Γ' hdrTy)
    (mE : Expr OO Γ' (.base .msg)) (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (ρ : Env Γ') (m : ℕ) :
    PotOKInvFS P_fs
      (fun res => ∀ vc, res.1 = some vc → vc.1 = none → ssvE.eval ρ = none)
      (fun res => m + fsHP res.2)
      ((fss! fsFsSendC Δcka hE ctxE pE tE ssvE hdrE mE pairE).eval ρ) (1 + m + fsHP (hE.eval ρ)) := by
  unfold fsFsSendC; rw [eval_bind_ret]
  refine potInvFS_caseOpt (fun hSsvNone => ?_) (fun _ _ => potInvFS_ret
    (fun vc hvc hvc1 => by simp only [some_eval, Option.some.injEq, pair_eval] at hvc; subst hvc; simp [Expr.eval] at hvc1)
    (by simp only [Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega))
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSsvNone
  refine potInvFS_caseOpt (fun hExtNone => ?_)
    (fun _ _ => potInvFS_ret (fun _ _ _ => hSsvNone) (by simp only [fsHPot_setExt_some, Expr.eval, Expr.v1, Nat.add_zero]; omega))
  simp only [fsHsExt, Expr.eval, Expr.v0, Env.get_cons_zero] at hExtNone; rw [eval_bind]
  refine PotOKInvFS.bindPot (Inv₁ := fun _ => True)
    (B₁ := fun okH => (if okH.1 then 1 else 0) + m + fsHP okH.2) ?_ fun okH _ => ?_
  · refine potInvFS_ite (fun hCond => ?_) (fun _ => by fs_ret Expr.v0)
    have hNotSC : (hE.eval ρ).2.2.2.2.2.1 = false := by
      simp only [fsHsSCorr, Expr.eval, Expr.v0, Env.get_cons_zero, Bool.and_eq_true, Bool.not_eq_true'] at hCond; exact hCond.2
    have hHPot1 : fsHP (hE.eval ρ) = 1 := by simp [fsHPot, hNotSC, hExtNone]
    exact potInvFS_bind_const (m + 1) (by simp [Comp.queries, hHPot1]; omega) fun _ =>
      potInvFS_caseOpt (fun _ => by fs_ret Expr.v1, hHPot1)
        (fun _ _ => potInvFS_ret trivial (by simp [Expr.eval, Expr.v2]; omega))
  · refine potInvFS_ite
      (fun hNotOk => potInvFS_ret (fun _ h => by simp [Expr.eval] at h) (by
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero, Bool.not_eq_true'] at hNotOk
        simp [Expr.eval, Expr.v0, hNotOk])) fun hNotNotOk => ?_
    have hOkTrue : okH.1 = true := by cases hok : okH.1 <;> [simp [Expr.eval, Expr.v0, hok] at hNotNotOk; rfl]
    exact potInvFS_bind_const (m + fsHP okH.2) (by simp [Comp.queries, hOkTrue]; omega) fun _ =>
      potInvFS_caseOpt
        (fun _ => potInvFS_ret (fun _ h => by simp [Expr.eval] at h) (by simp [Expr.eval, Expr.v1]))
        (fun _ _ => potInvFS_ret (fun _ _ _ => hSsvNone) (by simp [Expr.eval, Expr.v0, Expr.v2]))

private theorem fsFsRecvC_potOKInv (L B : ℕ) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (pE : Expr OO Γ' .bool) (tE : Expr OO Γ' .nat)
    (rsvE : Expr OO Γ' (.opt (.base .rs))) (hdrE : Expr OO Γ' hdrTy)
    (eE : Expr OO Γ' (.base .ct)) (recE : Expr OO Γ' (.opt cRecTy)) (ρ : Env Γ') (m : ℕ) :
    PotOKInvFS P_fs (fun _ => True) (fun res => m + fsHP res.2)
      ((fss! fsFsRecvC L B hE ctxE pE tE rsvE hdrE eE recE).eval ρ) (1 + m + fsHP (hE.eval ρ)) := by
  unfold fsFsRecvC; rw [eval_bind_ret]
  exact potInvFS_caseOpt
    (fun _ => potInvFS_caseOpt
      (fun _ => potInvFS_bind_const (m + fsHP (hE.eval ρ)) (by simp [Comp.queries]; omega) fun _ =>
        potInvFS_caseOpt (fun _ => by fs_ret Expr.v1)
          (fun _ _ => potInvFS_caseSum (fun _ _ => by fs_ret Expr.v3) (fun _ _ => by fs_ret Expr.v3)))
      (fun _ _ => potInvFS_caseOpt (fun _ => by fs_ret_o Expr.v1)
        (fun _ _ => potInvFS_ret trivial (by simp [Expr.eval]; omega))))
    (fun _ _ => potInvFS_caseOpt (fun _ => by fs_ret_o Expr.v1) (fun _ _ => by fs_ret_o Expr.v2))

theorem fsCommitC_potOKInv {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (pE : Expr OO Γ' .bool) (oldE newE : Expr OO Γ' vpTyFS) (ρ : Env Γ') (m : ℕ) :
    PotOKInvFS P_fs (fun res => res.1 = some (newE.eval ρ)) (fun res => m + fsHP res.2)
      ((fss! fsCommitC hE ctxE pE oldE newE).eval ρ) (m + fsHP (hE.eval ρ)) :=
  potInvFS_ret (by simp [Expr.eval]) (by simp [Expr.eval])

theorem fsRevealC_potOKInv (L : ℕ) (mo : Mode) {Γ' : List (Ty S)}
    (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' vpTyFS) (ρ : Env Γ') (m : ℕ)
    (hVp : fsVpInv mo.tStar (vpE.eval ρ)) :
    PotOKInvFS P_fs (fun _ => True) (fun res => m + fsHP res.2)
      ((fss! fsRevealC L mo hE ctxE pE vpE).eval ρ) (1 + m + fsHP (hE.eval ρ)) := by
  unfold fsRevealC; rw [eval_bind_ret, eval_bind]
  have hTail : ∀ {Γ₁ : List (Ty S)} {τ : Ty S} (rsH : Option (Option RS) × (hsTy).denote) (ρ₁ : Env Γ₁)
      (eR : Expr OO (.list .nat :: .opt (.base .rs) :: .prod (.opt (.opt (.base .rs))) hsTy :: Γ₁) τ),
      PotOKInvFS P_fs (fun _ => True) (fun res => m + fsHP res.2)
        ((Comp.caseOpt (.fst (Expr.v0 (O := OO))) (Comp.ret (.pair .none (.snd .v0)))
          (Comp.bind (rangeListC (I' := II) L) (Comp.ret (.pair (.some eR) (.snd .v2))))).eval (.cons rsH ρ₁))
        (m + fsHP rsH.2) := fun rsH _ _ =>
    potInvFS_caseOpt (fun _ => by fs_ret Expr.v0) fun _ _ =>
      potInvFS_bind_const (m + fsHP rsH.2) (by simp [rangeListC_queries]) fun _ => by fs_ret Expr.v2
  by_cases hVS : (vpE.eval ρ).2.2.1 = some none
  · have hVRNotNone : (vpE.eval ρ).2.2.2.1 mo.tStar ≠ some none := fun hVR => by
      have h1 := hVp.1 hVS; have h2 := hVp.2 hVR; rw [h1] at h2; cases h2
    refine PotOKInvFS.bindPot (Inv₁ := fun _ => True) (B₁ := fun ssH => m + fsHP ssH.2)
      (potInvFS_caseOpt (fun _ => by fs_ret_o Expr.v0) fun _ _ => potInvFS_caseOpt
        (fun _ => potInvFS_caseOpt
          (fun _ => potInvFS_bind_const (m + fsHP (hE.eval ρ)) (by simp [Comp.queries]; omega) fun _ =>
            potInvFS_caseOpt (fun _ => by fs_ret Expr.v2) (fun _ _ => by fs_ret))
          (fun _ _ => by fs_ret_o Expr.v2))
        (fun _ _ => by fs_ret_o Expr.v2))
      fun _ _ => potInvFS_caseOpt (fun _ => by fs_ret Expr.v0) fun _ _ => (eval_bind _ _ _).symm ▸
        PotOKInvFS.bindPot (Inv₁ := fun _ => True) (B₁ := fun rsH => m + fsHP rsH.2)
          (potInvFS_caseOpt (fun _ => by fs_ret Expr.v1) fun _ hrsv => potInvFS_caseOpt
            (fun h => False.elim <| by simp only [vpVR, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hrsv h; subst h; exact hVRNotNone hrsv)
            (fun _ _ => by fs_ret Expr.v3))
          (fun rsH _ => hTail rsH _ _)
  · refine PotOKInvFS.bindPot (Inv₁ := fun _ => True) (B₁ := fun ssH => 1 + m + fsHP ssH.2)
      (potInvFS_caseOpt (fun _ => by fs_ret Expr.v0) fun _ hssv => potInvFS_caseOpt
        (fun h => False.elim <| by simp only [vpVS, Expr.eval, Expr.v0, Env.get_cons_zero] at hssv h; subst h; exact hVS hssv)
        (fun _ _ => by fs_ret Expr.v2))
      fun ssH _ => potInvFS_caseOpt (fun _ => by fs_ret_o Expr.v0) fun _ _ => (eval_bind _ _ _).symm ▸
        PotOKInvFS.bindPot (Inv₁ := fun _ => True) (B₁ := fun rsH => m + fsHP rsH.2)
          (potInvFS_caseOpt (fun _ => by fs_ret_o Expr.v1) fun _ _ => potInvFS_caseOpt
            (fun _ => potInvFS_caseOpt
              (fun _ => potInvFS_ite (fun _ => by fs_ret_o Expr.v2) fun _ =>
                potInvFS_bind_const (m + fsHP ssH.2) (by simp [Comp.queries]; omega) fun _ =>
                  potInvFS_caseOpt (fun _ => by fs_ret Expr.v3) (fun _ _ => by fs_ret))
              (fun _ _ => by fs_ret_o Expr.v3))
            (fun _ _ => by fs_ret_o Expr.v3))
          (fun rsH _ => hTail rsH _ _)

theorem vSendC_hooksFSC_potOKInv (L B Δcka : ℕ) (mo : Mode) (j : ℕ)
    {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' vpTyFS) (mE : Expr OO Γ' (.base .msg))
    (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m : ℕ)
    (hs0 : fsVpInv mo.tStar (sE.eval ρ)) :
    PotOKInvFS P_fs (fun res => ∀ stCt, res.1 = some stCt → fsVpInv mo.tStar stCt.1)
      (fun res => m + fsHP res.2)
      ((vSendC (fss! hooksFSC L B Δcka mo j) hE ctxE pE sE mE pairE rE).eval ρ)
      (1 + m + fsHP (hE.eval ρ)) :=
  PotOKEngine.vSendC_hPot_of_hooks
    (fun hE ctxE pE tE γE σE rE ρ m _ hs0' hSends htE =>
      (fss! fsStartSendC_potOKInv L mo j hE ctxE pE tE γE σE rE ρ m).imp
        (fun _ hInv tup htup => ⟨fun hvS => by
            simp only [Option.some.injEq] at hvS
            have htEq := hInv tup htup hvS; rw [htE] at htEq; rwa [← htEq], hs0'.2⟩)
        (fun _ _ => le_rfl))
    (fun hE ctxE pE tE ssvE hdrE mE pairE ρ m _ hs1 hvS =>
      (fss! fsFsSendC_potOKInv Δcka hE ctxE pE tE ssvE hdrE mE pairE ρ m).imp
        (fun _ hInv vc hvc => ⟨fun hv' => by simp only [Option.some.injEq] at hv'; exact hs1.1 (by rw [hvS, hInv vc hvc hv']), hs1.2⟩)
        (fun _ _ => le_rfl))
    hE ctxE pE sE mE pairE rE ρ m hs0

theorem vRecvC_hooksFSC_potOKInv (L B Δcka : ℕ) (mo : Mode) (j : ℕ)
    {Γ' : List (Ty S)} (hE : Expr OO Γ' hsTy) (ctxE : Expr OO Γ' (cGsTy vpTyFS))
    (pE : Expr OO Γ' .bool) (sE : Expr OO Γ' vpTyFS) (cE : Expr OO Γ' hdrCtTy)
    (recE : Expr OO Γ' (.opt cRecTy)) (ρ : Env Γ') (m : ℕ) (hs0 : fsVpInv mo.tStar (sE.eval ρ)) :
    PotOKInvFS P_fs (fun res => ∀ tup, res.1 = some (some tup) → fsVpInv mo.tStar tup.1)
      (fun res => m + fsHP res.2)
      ((vRecvC (fss! hooksFSC L B Δcka mo j) hE ctxE pE sE cE recE).eval ρ)
      (1 + m + fsHP (hE.eval ρ)) :=
  PotOKEngine.vRecvC_hPot_of_hooks
    (fun hE ctxE pE tE γE σE tnE ρ m _ hs0' hNotSends =>
      (fss! fsStartRecvC_potOKInv L mo j hE ctxE pE tE γE σE tnE ρ m).imp
        (fun _ _ _ _ => fsVpInv_mk_tset mo.tStar _ _ _ _ _ _ _ _ _ hs0'.1 hs0'.2 hNotSends) (fun _ _ => le_rfl))
    (fun hE ctxE pE tE rsvE hdrE eE recE ρ m _ hs1 hNotSends =>
      (fss! fsFsRecvC_potOKInv L B hE ctxE pE tE rsvE hdrE eE recE ρ m).imp
        (fun _ _ _ _ => fsVpInv_mk_tset mo.tStar _ _ _ _ _ _ _ _ _ hs1.1 hs1.2 hNotSends) (fun _ _ => le_rfl))
    hE ctxE pE sE cE recE ρ m hs0

end FsPotOK

end

end Computational.Proofs.ReductionDsl.SM.RedFSPotOKHooks
