/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.PotOKEngine
import Computational.Proofs.ReductionDsl.SM.RedFSPotOKHooks
import Computational.Proofs.ReductionDsl.Notation

/-!
# Per-Session `min (2 * q) (q + 2)` Query Bound for `redFSAuthMultiBucketProg`

Proves `redFSAuthMultiBucketProg_sess_isQueryBoundP_gen`: per-session `min (2 * q) (q + 2)`
FS-AEAD query bound on `redFSAuthMultiBucketProg.eval` for every session index `j`.
-/

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthPotOK

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Expr Comp CostedReduction isGameQuery)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CKA (CKAOp ckaHdrTy)
open _root_.CryptoGames.PRFPRNG (FSHdrTag prngSig prngOps)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open _root_.CryptoGames.SM.Engine (cGsTy cRecTy esMk eval_bind eval_bind_ret)
open _root_.CryptoGames.SM.Construction (Header PartyState fsaeadMultiHeaderAdIface)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth
  (fsMultiBucketSessBookTy fsMultiBucketHsTy fsMultiBucketVpTy mbHsBook mbHsMk mbHsGetBookAt
   mbHsSetBookAt mbHsSetCache mbHsSetTableAt mbHsSetSessionsAt mbHsSetLfWin lookupMultiBucketFC
   regSessMultiBucketE regSessOptMultiBucketE rootFSMultiBucketAuthC fsMultiBucketAuthStartSendC
   fsMultiBucketAuthStartRecvC fsMultiBucketAuthFsSendC fsMultiBucketAuthFsRecvC
   fsMultiBucketAuthCommitC rangeListBucketC fsMultiBucketAuthRevealC hooksFSMultiBucketAuthC
   initFSMultiBucketAuthEStateC redFSAuthMultiBucketProg redFSAuthMultiBucketProg_totalQueries
   postLeakBucketE)
open Computational.Proofs.ReductionDsl.SM.PotOKEngine
  (PotOKInv potInv_ret potInv_ite potInv_caseOpt potInv_caseSum potInv_comp_const
   isQueryBoundP_min fwdU_inl_zero costedReduction_potOKInv_isQueryBoundP
   esHPot HooksTrivHPotSpec vSendC_triv_potOKInv deliverEC_hPot_potOKInv injectEC_hPot_potOKInv)

section MultiBucketPotOK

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

local syntax:max "cka!" ident : term
local syntax:max "ckas!" ident : term
local macro_rules
  | `(cka! $f) => `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE))
  | `(ckas! $f) => `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))

local notation "SP" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIM" =>
  fsaeadMultiHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E
    sampKR sampKC sampCCoins sampI sampK
local notation "mVpTy" => @fsMultiBucketVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbHsTy" => @fsMultiBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mBookTy" => @fsMultiBucketSessBookTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E

private abbrev sessPred (j : ℕ) :
    (unifSpec + OracleSpec.sigma
      (fun _ : ℕ => CryptoGames.FSAEAD.spec SS RS (Header T) M E)).Domain → Prop :=
  fun t => (match t with | .inl _ => false | .inr ⟨s, _⟩ => decide (s = j)) = true

private theorem multiIface_fwdU_zero (j n : ℕ) :
    ((IIM).fwdU n).IsQueryBoundP (sessPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E) j) 0 :=
  fwdU_inl_zero (fun _ => by simp [sessPred]) n

private theorem potInvMultiFS_zero {Γ' : List (Ty SP)} {τ : Ty SP}
    (j : ℕ) (c : Comp OO IIM Γ' τ) (ρ : Env Γ') {B : τ.denote → ℕ} (n : ℕ)
    (hB : ∀ a, B a ≤ n) (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) :
    PotOKInv (sessPred j) (fun _ => True) B (c.eval ρ) n :=
  potInv_comp_const (multiIface_fwdU_zero j) c ρ n n hB (by omega)

private theorem potInvMultiFS_query (j : ℕ) (g : (IIM).Tag) {Γ' : List (Ty SP)}
    (argE : Expr OO Γ' ((IIM).dom g)) (ρ : Env Γ') (r n : ℕ)
    (hn : (if (argE.eval ρ).1 = j then 1 else 0) + r ≤ n) :
    PotOKInv (sessPred j) (fun _ => True) (fun _ => r)
      ((Comp.query (I := IIM) g argE).eval ρ) n := by
  refine ⟨fun k hk => ?_⟩
  have hQ : ((Comp.query (I := IIM) g argE).eval ρ).IsQueryBoundP (sessPred j)
      (if (argE.eval ρ).1 = j then 1 else 0) := by
    simp only [Comp.eval, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
    cases g <;> by_cases h : (argE.eval ρ).1 = j <;> simp [sessPred, h]
  exact (isQueryBoundP_bind hQ (fun a _ => hk a trivial)).mono hn

private def bkPot (j : ℕ) (bk : ℕ → Option ((mBookTy).denote)) : ℕ :=
  match bk j with | none => 1 | some b => if b.1 then 0 else 1

private abbrev mbHPot (j : ℕ) (h : (mbHsTy).denote) : ℕ := bkPot j h.2.2.2.1

private theorem bkPot_le_one (j : ℕ) (bk : ℕ → Option ((mBookTy).denote)) : bkPot j bk ≤ 1 := by
  unfold bkPot; cases bk j with | none => exact le_rfl | some b => dsimp only; cases b.1 <;> decide

private theorem bkPot_set_true (j sIdx : ℕ) (bk : ℕ → Option ((mBookTy).denote)) (r) :
    bkPot j (fun k => if k = sIdx then some (true, r) else bk k) ≤ bkPot j bk := by
  unfold bkPot; dsimp only; by_cases hsj : j = sIdx <;> simp [hsj]

private theorem ite_eq_proj_book {α β γ δ ε ζ : Type} {c : Prop} [Decidable c]
    (x y : α × β × γ × δ × ε × ζ) {z : ε} (hx : x.2.2.2.2.1 = z) (hy : y.2.2.2.2.1 = z) :
    (if c then x else y).2.2.2.2.1 = z := by
  by_cases hc : c <;> simp [hc, hx, hy]

private theorem regSessMultiBucketE_book (L : ℕ) (gMain : Bool) (tL : Option ℕ)
    {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat)
    (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') :
    ((cka! regSessMultiBucketE L gMain tL hE tE ikE).eval ρ).2.2.2.2.1 = (hE.eval ρ).2.2.2.1 := by
  simp only [regSessMultiBucketE, mbHsSetSessionsAt, mbHsMk, mbHsBook,
    Expr.eval, Expr.v0, Env.get_cons_zero]
  exact ite_eq_proj_book _ _ rfl rfl

private theorem regSessOptMultiBucketE_book (L : ℕ) (gMain : Bool) (tL : Option ℕ)
    {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat)
    (sidE : Expr OO Γ' (.opt (.base .i))) (ρ : Env Γ') :
    ((cka! regSessOptMultiBucketE L gMain tL hE tE sidE).eval ρ).2.2.2.2.1 = (hE.eval ρ).2.2.2.1 := by
  simp only [regSessOptMultiBucketE, Expr.eval, Expr.v0, Env.get_cons_zero]
  cases h : sidE.eval ρ with
  | none => rfl
  | some ik =>
    have hSub := regSessMultiBucketE_book L gMain tL (.fst (Expr.v1 (O := OO))) (.fst (.snd .v1)) .v0
      (.cons ik (.cons ((hE.pair (tE.pair sidE)).eval ρ) ρ))
    simpa [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, h] using hSub

private theorem lookupMultiBucketFC_potOKInv (j L : ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ')
    (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((ckas! lookupMultiBucketFC L hE tE ikE).eval ρ) (m + mbHPot j (hE.eval ρ)) := by
  unfold lookupMultiBucketFC; rw [eval_bind_ret]
  refine potInv_caseOpt (fun _ => ?_) (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v1]))
  rw [eval_bind]
  exact PotOKInv.bindPot (potInvMultiFS_zero j _ _ _ (fun _ => le_rfl) rfl)
    (fun _ _ => potInv_ret trivial (by simp [mbHPot, mbHsSetTableAt, mbHsMk, mbHsBook, Expr.eval, Expr.v1]))

private theorem rootFSMultiBucketAuthC_potOKInv (j L Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (plE : Expr OO Γ' .bool)
    (ikE : Expr OO Γ' (.base .i)) (σE : Expr OO Γ' (.base .sig)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((ckas! rootFSMultiBucketAuthC L Δcka qep tL par hE tE plE ikE σE).eval ρ)
      (m + mbHPot j (hE.eval ρ)) := by
  unfold rootFSMultiBucketAuthC; rw [eval_bind_ret]
  have hSmp : ∀ {τ1 τ2 α : Ty SP} (c1 : Comp OO IIM _ τ1) (c2 : Comp OO IIM _ τ2)
      (retE : Expr OO _ (.prod α mbHsTy)),
      c1.queries (fun _ => 1) (fun _ => 0) = 0 → c2.queries (fun _ => 1) (fun _ => 0) = 0 →
      (∀ x y, mbHPot j (retE.eval (.cons y (.cons x _))).2 = mbHPot j (hE.eval ρ)) →
      PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
        ((Comp.bind c1 (Comp.bind c2 (Comp.ret retE))).eval
          (.cons ((hE.pair (tE.pair (plE.pair (ikE.pair σE)))).eval ρ) ρ))
        (m + mbHPot j (hE.eval ρ)) := fun c1 c2 retE h1 h2 hR => by
    rw [eval_bind]; refine PotOKInv.bindPot (potInvMultiFS_zero j _ _ _ (fun _ => le_rfl) h1) (fun x _ => ?_)
    rw [eval_bind]; exact PotOKInv.bindPot (potInvMultiFS_zero j _ _ _ (fun _ => le_rfl) h2)
      (fun y _ => potInv_ret trivial (by rw [hR]))
  have hLk := ckas! lookupMultiBucketFC_potOKInv j L (.fst (Expr.v0 (O := OO))) (.fst (.snd .v0))
    (.fst (.snd (.snd (.snd .v0)))) (.cons ((hE.pair (tE.pair (plE.pair (ikE.pair σE)))).eval ρ) ρ) m
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hLk
  refine potInv_ite (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0]))
    (fun _ => potInv_ite (fun _ => potInv_ite (fun _ => ?_) (fun _ => ?_))
      (fun _ => potInv_ite (fun _ => ?_) (fun _ => potInv_ite (fun _ => ?_)
        (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0])))))
  · exact hSmp _ _ _ rfl rfl fun _ _ => by simp [mbHPot, Expr.eval, Expr.v2]
  · rw [eval_bind]; exact PotOKInv.bindPot hLk (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0]))
  · exact hSmp _ _ _ rfl rfl fun _ _ => by simp [mbHPot, Expr.eval, Expr.v2]
  · rw [eval_bind]; exact PotOKInv.bindPot hLk (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0]))

private theorem potInv_cs_step {Γ' : List (Ty SP)} (j sIdx : ℕ) (h : (mbHsTy).denote) (ρ : Env Γ')
    (m : ℕ) (sE : Expr OO Γ' .nat) (hE1 : Expr OO (.opt (.base .ss) :: Γ') mbHsTy)
    (hE2 : Expr OO (.base .ss :: .opt (.base .ss) :: Γ') mbHsTy)
    (sE2 : Expr OO (.base .ss :: .opt (.base .ss) :: Γ') .nat)
    (restE : Expr OO (.base .ss :: .opt (.base .ss) :: Γ')
      (.prod .nat (.list (.prod .nat (.prod hdrTy (.base .ct))))))
    (hsE : sE.eval ρ = sIdx)
    (hhE1 : ∀ x, hE1.eval (.cons x ρ) = h)
    (hhE2 : ∀ y x, hE2.eval (.cons y (.cons x ρ)) = h)
    (hsE2 : ∀ y x, sE2.eval (.cons y (.cons x ρ)) = sIdx)
    (hf : ((match h.2.2.2.1 sIdx with | none => (false, (0, [])) | some b => b : (mBookTy).denote)).1 = false) :
    PotOKInv (sessPred j) (fun _ => True)
      (fun oh => (if oh.1 then 1 else 0) + m + mbHPot j oh.2)
      ((Comp.bind (Comp.query (I := IIM) FSHdrTag.cs (.pair sE .unit))
        (Comp.caseOpt (.v0)
          (.ret (.pair (.bool false) hE1))
          (.ret (.pair (.bool true)
            (mbHsSetBookAt hE2 sE2 (.pair (.bool true) restE)))))).eval ρ)
      (1 + m + mbHPot j h) := by
  rw [eval_bind]
  refine PotOKInv.bindPot
    (potInvMultiFS_query j _ _ _ ((if sIdx = j then 0 else 1) + m + mbHPot j h)
      (1 + m + mbHPot j h) (by simp only [Expr.eval, hsE]; split <;> omega))
    (fun _ _ => potInv_caseOpt
      (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, hhE1]))
      (fun _ _ => potInv_ret trivial ?_))
  simp only [mbHPot, mbHsSetBookAt, mbHsMk, mbHsBook, Expr.eval, hhE2, hsE2, ↓reduceIte]
  unfold bkPot; by_cases hsj : sIdx = j
  · subst hsj; cases hB : h.2.2.2.1 sIdx with
    | none => simp; omega
    | some b => simp [hB] at hf; simp [hf]; omega
  · have hjs : j ≠ sIdx := Ne.symm hsj; simp [hsj, hjs]

private theorem fsMultiBucketAuthFsSendC_potOKInv (j Δcka : ℕ) (la : Bool) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy)) (pE : Expr OO Γ' .bool)
    (tE : Expr OO Γ' .nat) (ssvE : Expr OO Γ' (.sum (.base .ss) .nat)) (hdrE : Expr OO Γ' hdrTy)
    (mE : Expr OO Γ' (.base .msg)) (pairE : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((ckas! fsMultiBucketAuthFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE).eval ρ)
      (1 + m + mbHPot j (hE.eval ρ)) := by
  unfold fsMultiBucketAuthFsSendC; rw [eval_bind_ret]
  refine potInv_caseSum
    (fun _ _ => potInv_ret trivial (by simp only [mbHPot, Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega))
    (fun sIdx _ => ?_)
  rw [eval_bind]
  refine PotOKInv.bindPot (Inv₁ := fun _ => True)
    (B₁ := fun oh => (if oh.1 then 1 else 0) + m + mbHPot j oh.2) ?_ (fun oh _ => ?_)
  · refine potInv_ite (fun hCond => ?_) (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v1]))
    have hf : ((match (hE.eval ρ).2.2.2.1 sIdx with | none => (false, (0, [])) | some b => b : (mBookTy).denote)).1 = false := by
      simp only [mbHsGetBookAt, mbHsBook, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero,
        Env.get_cons_succ, Bool.and_eq_true, Bool.not_eq_true'] at hCond
      cases hB : (hE.eval ρ).2.2.2.1 sIdx <;> simp [hB] at hCond ⊢; exact hCond.2
    refine potInv_cs_step j sIdx (hE.eval ρ) _ m .v0 (.fst .v2) (.fst .v3) .v2 _ ?_ ?_ ?_ ?_ hf
    · rfl
    · intro _; rfl
    · intro _ _; rfl
    · intro _ _; simp [Expr.eval, Expr.v2, Env.get_cons_succ]
  · refine potInv_ite
      (fun hNotOk => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNotOk ⊢; cases oh.1 <;> simp_all))
      (fun hOk => ?_)
    have hOkT : oh.1 = true := by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hOk; cases h : oh.1 <;> simp_all
    simp only [hOkT, ↓reduceIte]; rw [eval_bind]
    refine PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun _ => m + mbHPot j oh.2)
      (potInv_caseOpt (fun _ => ckas! potInvMultiFS_query j FSHdrTag.tr _ _ _ _ (by split <;> omega))
        (fun _ _ => ckas! potInvMultiFS_query j FSHdrTag.ch _ _ _ _ (by split <;> omega)))
      (fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v1])) (fun _ _ => ?_))
    refine potInv_ret trivial ?_
    simp only [mbHPot, mbHsSetBookAt, mbHsMk, mbHsBook, mbHsGetBookAt,
      Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
    unfold bkPot; dsimp only; by_cases hsj : j = sIdx
    · subst hsj; cases oh.2.2.2.2.1 j <;> simp
    · simp [hsj]

private theorem fsMultiBucketAuthFsRecvC_potOKInv (j L B : ℕ) (la : Bool) (Δcka : ℕ := 1)
    {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy)) (pE : Expr OO Γ' .bool)
    (tE : Expr OO Γ' .nat) (rsvE : Expr OO Γ' (.sum (.base .rs) .nat))
    (hdrE : Expr OO Γ' hdrTy) (eE : Expr OO Γ' (.base .ct)) (recE : Expr OO Γ' (.opt cRecTy))
    (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((fsMultiBucketAuthFsRecvC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B la Δcka hE ctxE pE tE rsvE hdrE eE recE).eval ρ)
      (1 + m + mbHPot j (hE.eval ρ)) := by
  unfold fsMultiBucketAuthFsRecvC; rw [eval_bind_ret]
  refine potInv_caseSum
    (fun _ _ => potInv_caseOpt
      (fun _ => potInv_ret trivial (by simp only [mbHPot, Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega))
      (fun _ _ => potInv_ret trivial (by simp only [mbHPot, Expr.eval, Expr.v2, Env.get_cons_succ, Env.get_cons_zero]; omega)))
    (fun sIdx _ => ?_)
  rw [eval_bind]
  refine PotOKInv.bindPot (Inv₁ := fun _ => True)
    (B₁ := fun oh => (if oh.1 then 1 else 0) + m + mbHPot j oh.2) ?_ (fun oh _ => ?_)
  · refine potInv_caseOpt
      (fun _ => potInv_ite (fun hCond => ?_) (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v1])))
      (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v2]))
    have hf : ((match (hE.eval ρ).2.2.2.1 sIdx with | none => (false, (0, [])) | some b => b : (mBookTy).denote)).1 = false := by
      simp only [mbHsGetBookAt, mbHsBook, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero,
        Env.get_cons_succ, Bool.and_eq_true, Bool.not_eq_true'] at hCond
      cases hB : (hE.eval ρ).2.2.2.1 sIdx <;> simp [hB] at hCond ⊢; exact hCond.2
    refine potInv_cs_step j sIdx (hE.eval ρ) _ m .v0 (.fst .v2) (.fst .v3) .v2 _ ?_ ?_ ?_ ?_ hf
    · rfl
    · intro _; rfl
    · intro _ _; rfl
    · intro _ _; simp [Expr.eval, Expr.v2, Env.get_cons_succ]
  · refine potInv_ite
      (fun hNotOk => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNotOk ⊢; cases oh.1 <;> simp_all))
      (fun hOk => ?_)
    have hOkT : oh.1 = true := by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hOk; cases h : oh.1 <;> simp_all
    simp only [hOkT, ↓reduceIte]; rw [eval_bind]
    refine PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun _ => m + mbHPot j oh.2)
      (potInv_caseOpt (fun _ => ckas! potInvMultiFS_query j FSHdrTag.ij _ _ _ _ (by split <;> omega))
        (fun _ _ => ckas! potInvMultiFS_query j FSHdrTag.dl _ _ _ _ (by split <;> omega)))
      (fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v1]))
        (fun _ _ => potInv_caseSum (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v3]))
          (fun _ _ => potInv_ite
            (fun _ => potInv_ret trivial (by simp [mbHPot, mbHsSetLfWin, mbHsMk, mbHsBook, Expr.eval, Expr.v3]))
            (fun _ => potInv_ret trivial ?_))))
    simp only [mbHPot, mbHsSetBookAt, mbHsMk, mbHsBook, mbHsGetBookAt,
      Expr.eval, Expr.v0, Expr.v3, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]
    unfold bkPot; dsimp only; by_cases hsj : j = sIdx
    · subst hsj; cases oh.2.2.2.2.1 j <;> simp
    · simp [hsj]

private theorem fsMultiBucketAuthRevealC_potOKInv (j L : ℕ) (gMain la : Bool) (tL : Option ℕ)
    {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' mVpTy) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((ckas! fsMultiBucketAuthRevealC L gMain la tL hE ctxE pE vpE).eval ρ)
      (1 + m + mbHPot j (hE.eval ρ)) := by
  unfold fsMultiBucketAuthRevealC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => potInv_ret trivial (by simp only [mbHPot, Expr.eval, Expr.v0, Env.get_cons_zero]; omega)) (fun _ => ?_)
  rw [eval_bind]
  refine PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun sh => m + mbHPot j sh.2) ?_ (fun sh _ => ?_)
  · refine potInv_caseOpt
      (fun _ => potInv_ret trivial (by simp only [mbHPot, Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
      (fun _ _ => potInv_caseSum
        (fun _ _ => potInv_ret trivial (by simp only [mbHPot, Expr.eval, Expr.v2, Env.get_cons_succ, Env.get_cons_zero]; omega))
        (fun sIdx _ => ?_))
    rw [eval_bind]
    refine PotOKInv.bindPot (potInvMultiFS_query j _ _ _ (m + mbHPot j (hE.eval ρ)) (1 + m + mbHPot j (hE.eval ρ)) (by split <;> omega))
      (fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v3]))
        (fun _ _ => potInv_ret trivial ?_))
    simp only [mbHPot, mbHsSetBookAt, mbHsMk, mbHsBook, Expr.eval, Expr.v2, Expr.v4,
      Env.get_cons_zero, Env.get_cons_succ]
    exact Nat.add_le_add_left (bkPot_set_true j sIdx _ _) m
  · refine potInv_caseOpt (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0])) (fun _ _ => ?_)
    rw [eval_bind]
    exact PotOKInv.bindPot
      (potInvMultiFS_zero j _ _ (m + mbHPot j sh.2) (fun _ => le_rfl) (by simp [rangeListBucketC, Comp.queries]))
      (fun _ _ => potInv_ite (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v2]))
        (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v2])))

private theorem hooksFSMultiBucketAuthC_potSpec
    (j L B Δcka qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) :
    HooksTrivHPotSpec (sessPred j) (ckas! hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la) (mbHPot j) where
  startSend hE ctxE _ tE γE σE rE ρ m := by
    unfold hooksFSMultiBucketAuthC fsMultiBucketAuthStartSendC; dsimp only; rw [eval_bind_ret, eval_bind]
    refine PotOKInv.bindPot
      (potInv_caseOpt (fun _ => potInvMultiFS_zero j _ _ _ (fun _ => le_rfl) rfl)
        (fun _ _ => potInv_ret trivial le_rfl)) (fun coins _ => ?_)
    rw [eval_bind]
    have hR := ckas! rootFSMultiBucketAuthC_potOKInv j L Δcka qep tL par (.fst (Expr.v1 (O := OO)))
      (.fst (.snd (.snd .v1))) (postLeakBucketE tL (.fst (.snd .v1)))
      (.snd (.snd (Expr.op (O := OO) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))))
      (.fst (.snd (.snd (.snd (.snd .v1)))))
      (.cons coins (.cons ((hE.pair (ctxE.pair (tE.pair (γE.pair (σE.pair rE))))).eval ρ) ρ)) m
    simp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hR
    refine PotOKInv.bindPot hR (fun rOut _ => potInv_ret trivial ?_)
    have hReg := regSessOptMultiBucketE_book L gMain tL (.snd (Expr.v0 (O := OO)))
      (.fst (.snd (.snd .v2))) (.snd (.snd (.fst .v0)))
      (.cons rOut (.cons coins (.cons ((hE.pair (ctxE.pair (tE.pair (γE.pair (σE.pair rE))))).eval ρ) ρ)))
    dsimp only [mbHPot, mbHsSetCache, mbHsMk, mbHsBook, Expr.eval, Expr.v0, Expr.v2,
      Env.get_cons_zero, Env.get_cons_succ] at hReg ⊢
    rw [hReg]
  startRecv hE ctxE _ tE γE σE tnE ρ m := by
    unfold hooksFSMultiBucketAuthC fsMultiBucketAuthStartRecvC; dsimp only; rw [eval_bind_ret]
    have hL := ckas! lookupMultiBucketFC_potOKInv j L (.fst (Expr.v0 (O := OO))) (.fst (.snd (.snd .v0)))
      (.snd (Expr.op (O := OO) CKAOp.ckaReceive (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0))))))))
      (.cons ((hE.pair (ctxE.pair (tE.pair (γE.pair (σE.pair tnE))))).eval ρ) ρ) m
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hL
    refine potInv_caseOpt (fun _ => ?_) (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v1]))
    refine potInv_ite
      (fun _ => potInv_ite (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0]))
        (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0])))
      (fun _ => potInv_ite (fun _ => potInv_ite (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0]))
        (fun _ => potInv_ite (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0]))
          (fun _ => potInv_ite (fun _ => ?_) (fun _ => ?_))))
        (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0])))
    · rw [eval_bind]
      refine PotOKInv.bindPot hL (fun lOut _ => potInv_ret trivial ?_)
      have hReg := regSessMultiBucketE_book L false tL (.snd (Expr.v0 (O := OO))) (.fst (.snd (.snd .v1)))
        (.snd (Expr.op (O := OO) CKAOp.ckaReceive (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd (.snd .v1))))))))
        (.cons lOut (.cons ((hE.pair (ctxE.pair (tE.pair (γE.pair (σE.pair tnE))))).eval ρ) ρ))
      dsimp only [mbHPot, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hReg ⊢
      rw [hReg]
    · refine potInv_ite (fun _ => ?_) (fun _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0]))
      rw [eval_bind]
      exact PotOKInv.bindPot hL (fun _ _ => potInv_ret trivial (by simp [mbHPot, Expr.eval, Expr.v0]))
  fsSend := fsMultiBucketAuthFsSendC_potOKInv j Δcka la
  fsRecv := fsMultiBucketAuthFsRecvC_potOKInv j L B la Δcka
  commit _ _ _ _ _ _ _ := by unfold hooksFSMultiBucketAuthC fsMultiBucketAuthCommitC; exact potInv_ret trivial le_rfl
  reveal := fsMultiBucketAuthRevealC_potOKInv j L gMain la tL

/-- Per-session `min (2 * q) (q + 2)` FS-AEAD query bound for `redFSAuthMultiBucketProg`. -/
public theorem redFSAuthMultiBucketProg_sess_isQueryBoundP_gen
    (L B Δcka qep maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) (j q : ℕ)
    (A : OracleComp (unifSpec + _root_.CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) Bool)
    (hA : MakesAtMostQueries A q) :
    ((ckas! redFSAuthMultiBucketProg L B Δcka qep maxSkip gMain la tL par).eval (fun _ => A) ()).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s, _⟩ => decide (s = j)) = true)
      (min (2 * q) (q + 2)) := by
  let R := ckas! redFSAuthMultiBucketProg L B Δcka qep maxSkip gMain la tL par
  have hSpec := ckas! hooksFSMultiBucketAuthC_potSpec j L B Δcka qep gMain tL par la
  have hA' : A.IsQueryBoundP (isGameQuery (G := _root_.CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) q :=
    hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl])
  refine isQueryBoundP_min
    ((CostedReduction.queryBound_eval R (sessPred j) (fun _ => 1) (fun _ => 0)
      (fun _ _ _ => le_rfl) (multiIface_fwdU_zero j) (fun _ => A) q (fun _ => hA') ()).mono
      (by have hT := ckas! redFSAuthMultiBucketProg_totalQueries L B Δcka qep maxSkip gMain la tL par q
          dsimp only [R]; omega))
    (costedReduction_potOKInv_isQueryBoundP (multiIface_fwdU_zero j) R (fun _ => True)
      (fun st => esHPot (mbHPot j) st.1) q 2 A hA' ?_ ?_ (by simp [R, redFSAuthMultiBucketProg, Comp.queries]))
  · refine potInvMultiFS_zero j _ _ (q + 2) (fun as => ?_)
      (by cases gMain <;> simp [R, redFSAuthMultiBucketProg, initFSMultiBucketAuthEStateC,
        rootFSMultiBucketAuthC, lookupMultiBucketFC, Comp.queries])
    have h1 := bkPot_le_one j as.2.1.2.1.2.2.2.1; dsimp only [esHPot, mbHPot]; omega
  · intro m qv sv _
    dsimp only [R, redFSAuthMultiBucketProg] at sv qv ⊢; rw [eval_bind_ret]
    refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
    · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
      · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
        · refine potInv_caseSum (fun _ _ => ?_)
            (fun _ _ => potInv_ret trivial (by simp only [esHPot, Expr.eval, Expr.v0, Expr.v4, Env.get_cons_succ, Env.get_cons_zero]; omega))
          rw [eval_bind_ret]
          refine potInv_ite
            (fun _ => potInv_ret trivial (by simp only [esHPot, Expr.eval, Expr.v0, Expr.v5, Env.get_cons_succ, Env.get_cons_zero]; omega))
            (fun _ => potInv_caseOpt
              (fun _ => potInv_ret trivial (by simp only [esHPot, Expr.eval, Expr.v0, Expr.v5, Env.get_cons_succ, Env.get_cons_zero]; omega))
              (fun _ _ => by
                rw [eval_bind]
                exact PotOKInv.bindPot (vSendC_triv_potOKInv hSpec _ _ _ _ _ _ _ _ m) (fun _ _ =>
                  potInv_caseOpt (fun _ => potInv_ret trivial (by simp [esHPot, esMk, Expr.eval, Expr.v0]))
                    (fun _ _ => potInv_ret trivial (by simp [esHPot, esMk, Expr.eval, Expr.v1])))))
        · rw [eval_bind]
          exact PotOKInv.bindPot
            ((deliverEC_hPot_potOKInv hSpec.toEngine L maxSkip _ _ _ _ m ⟨trivial, trivial⟩).imp (fun _ _ => trivial) (fun _ _ => le_rfl))
            (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
      · rw [eval_bind]
        exact PotOKInv.bindPot
          ((injectEC_hPot_potOKInv hSpec.toEngine L (2 + Δcka) qep _ _ _ _ m ⟨trivial, trivial⟩).imp (fun _ _ => trivial) (fun _ _ => le_rfl))
          (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
    · refine potInv_ite
        (fun _ => potInv_ret trivial (by simp only [esHPot, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega))
        (fun _ => by
          rw [eval_bind]
          exact PotOKInv.bindPot (fsMultiBucketAuthRevealC_potOKInv j L gMain la tL _ _ _ _ _ m) (fun _ _ =>
            potInv_caseOpt (fun _ => potInv_ret trivial (by simp [esHPot, esMk, Expr.eval, Expr.v0]))
              (fun _ _ => potInv_ret trivial (by simp [esHPot, esMk, Expr.eval, Expr.v1]))))

end MultiBucketPotOK

end Computational.Proofs.SessionCostedFig8.BucketFSAuthPotOK
