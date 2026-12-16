/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.PotOKEngine
import Computational.Proofs.ReductionDsl.SM.DeliverForgePotOK

/-!
# Per-session `min (2 * q) (q + 2)` FS-AEAD query bounds for multi-session `DeliverForge`

Proves per-session `IsQueryBoundP ... (min (2 * q) (q + 2))` on `redFSAuthDFMultiProg.eval` and
`redFSAuthDFMultiBucketProg.eval`, discharging the `hQ` hypothesis of
`BundlesMultiFs.compileFsMultiDFAtomic_makesAtMostQueries`.
-/

namespace Computational.Proofs.ReductionDsl.SM.DeliverForgeMultiPotOK

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Expr Comp CostedReduction GameCodec isGameQuery)
open _root_.CryptoGames.CKA (CKAOp)
open _root_.CryptoGames.PRFPRNG (prngSig prngOps)
open _root_.CryptoGames.SM.Engine (modeCfgEC cGsTy esMk eval_bind eval_bind_ret)
open _root_.CryptoGames.SM.Construction
  (Header PartyState Mode fsaeadMultiHeaderAdDFIface fsTransEntryTy
   fsMultiDFHsTy fsMultiDFVpTy fsMultiDFSessBookTy fsMultiDFBucketHsTy
   fsMultiDFHsBook fsMultiDFHsMk fsMultiDFHsGetBookAt fsMultiDFHsSetBookAt
   fsMultiDFHsSetCache fsMultiDFHsSetTable fsMultiDFHsSetSessions fsMultiDFHsSetLfWin
   lookupMultiDFFC regSessMultiDFE regSessOptMultiDFE rootFSMultiDFC
   fsMultiDFStartSendC fsMultiDFStartRecvC fsMultiDFFsSendC fsMultiDFFsRecvC
   fsMultiDFCommitC fsMultiDFRevealC hooksFSMultiDFC initFSMultiDFEStateC_queries
   redFSAuthDFMultiProg redFSAuthDFMultiProg_totalQueries rangeListC_multiDF_queries
   fsMultiDFBucketHsBook fsMultiDFBucketHsMk fsMultiDFBucketHsGetBookAt
   fsMultiDFBucketHsSetBookAt fsMultiDFBucketHsSetCache fsMultiDFBucketHsSetTableAt
   fsMultiDFBucketHsSetSessionsAt fsMultiDFBucketHsSetLfWin
   lookupMultiDFBucketFC regSessMultiDFBucketE regSessOptMultiDFBucketE rootFSMultiDFBucketC
   fsMultiDFBucketStartSendC fsMultiDFBucketStartRecvC fsMultiDFBucketFsSendC
   fsMultiDFBucketFsRecvC fsMultiDFBucketCommitC fsMultiDFBucketRevealC
   hooksFSMultiDFBucketC initFSMultiDFBucketEStateC_queries
   redFSAuthDFMultiBucketProg redFSAuthDFMultiBucketProg_totalQueries)
open Computational.Proofs.ReductionDsl.SM.PotOKEngine
  (PotOKInv potInv_ret potInv_ite potInv_caseOpt potInv_caseSum potInv_comp_const
   isQueryBoundP_min fwdU_inl_zero costedReduction_potOKInv_isQueryBoundP
   esHPot HooksTrivHPotSpec vSendC_triv_potOKInv
   hPot_of_comb deliverEC_hPot_potOKInv injectEC_hPot_potOKInv)
open Computational.Proofs.ReductionDsl.SM.DeliverForgePotOK
  (deliverForgeEC_comb_potOKInv implECDF_comb_potOKInv)

section MultiDFPotOK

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
  fsaeadMultiHeaderAdDFIface KC Γ CCoins T I KR RSt K SS RS M E
    sampKR sampKC sampCCoins sampI sampK
local notation "mVpTy" => fsMultiDFVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mHsTy" => fsMultiDFHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mBookTy" => fsMultiDFSessBookTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbHsTy" => fsMultiDFBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mRestTy" =>
  Ty.prod Ty.nat (Ty.list (fsTransEntryTy KC Γ CCoins T I KR RSt K SS RS M E))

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

private theorem potInvMultiFS_bind_zero {Γ' : List (Ty SP)} {τ₁ τ₂ : Ty SP}
    {B : τ₂.denote → ℕ} (j : ℕ) {c : Comp OO IIM Γ' τ₁} {k : Comp OO IIM (τ₁ :: Γ') τ₂}
    {ρ : Env Γ'} {n : ℕ} (hq : c.queries (fun _ => 1) (fun _ => 0) = 0)
    (hk : ∀ a, PotOKInv (sessPred j) (fun _ => True) B (k.eval (.cons a ρ)) n) :
    PotOKInv (sessPred j) (fun _ => True) B ((Comp.bind c k).eval ρ) n :=
  (eval_bind _ _ _).symm ▸
    PotOKInv.bindPot (potInvMultiFS_zero j c ρ n (fun _ => le_rfl) hq) (fun a _ => hk a)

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

private theorem costedReduction_multi_isQueryBoundP
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C : GameCodec SP G}
    (j : ℕ) (R : CostedReduction OO IIM G C .unit .unit .bool .bool)
    (pot : R.σ.denote → ℕ) (q : ℕ) (A : OracleComp (unifSpec + G) Bool)
    (hA' : A.IsQueryBoundP (isGameQuery (G := G)) q)
    (hTot : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ q * 2)
    (hInit : PotOKInv (sessPred j) (fun _ : (Ty.prod .unit R.σ : Ty SP).denote => True)
      (fun as : (Ty.prod .unit R.σ : Ty SP).denote => q + pot as.2)
      (R.init.eval (Env.cons (t := .unit) () .nil)) (q + 2))
    (hStep : ∀ (m : ℕ) qv sv, PotOKInv (sessPred j) (fun _ => True) (fun x => m + pot x.2)
      (R.handle.eval (.cons sv (.cons qv .nil))) (1 + m + pot sv))
    (hFin : R.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    (R.eval (fun _ => A) ()).IsQueryBoundP (sessPred j) (min (2 * q) (q + 2)) :=
  isQueryBoundP_min
    ((CostedReduction.queryBound_eval R (sessPred j) (fun _ => 1) (fun _ => 0)
      (fun _ _ _ => Nat.le_refl 1) (multiIface_fwdU_zero j) (fun _ => A) q (fun _ => hA') ()).mono (by omega))
    (costedReduction_potOKInv_isQueryBoundP (multiIface_fwdU_zero j) R (fun _ => True) pot q 2 A hA'
      hInit (fun m qv sv _ => hStep m qv sv) hFin)

private def bkPot (j : ℕ) (bk : ℕ → Option (mBookTy).denote) : ℕ :=
  match bk j with | none => 1 | some b => if b.1 then 0 else 1

private abbrev mHPot (j : ℕ) (h : (mHsTy).denote) : ℕ := bkPot j h.2.2.2.1
private abbrev mbHPot (j : ℕ) (h : (mbHsTy).denote) : ℕ := bkPot j h.2.2.2.1

private theorem bkPot_le_one (j : ℕ) (bk : ℕ → Option (mBookTy).denote) : bkPot j bk ≤ 1 := by
  unfold bkPot; cases bk j with | none => exact le_rfl | some b => dsimp only; cases b.1 <;> decide

private theorem bkPot_set_corr (j sIdx m : ℕ) (bk : ℕ → Option (mBookTy).denote)
    (rest : (mRestTy).denote) (hf : (match bk sIdx with | none => false | some b => b.1) = false) :
    1 + m + bkPot j (fun i => if i = sIdx then some (true, rest) else bk i) ≤
      (if sIdx = j then 0 else 1) + m + bkPot j bk := by
  by_cases hsj : sIdx = j
  · subst hsj; unfold bkPot
    cases h : bk sIdx with | none => simp; omega | some b => simp [h] at hf; simp [hf]; omega
  · have hjs : j ≠ sIdx := Ne.symm hsj; unfold bkPot; simp [hsj, hjs]

private theorem bkPot_set_same (j sIdx : ℕ) (bk : ℕ → Option (mBookTy).denote)
    (b0 : Bool) (hb : b0 = match bk sIdx with | none => false | some b => b.1) (rest : (mRestTy).denote) :
    bkPot j (fun i => if i = sIdx then some (b0, rest) else bk i) = bkPot j bk := by
  unfold bkPot; by_cases hsj : j = sIdx
  · subst hsj; rw [hb]; cases bk j <;> simp
  · simp [hsj]

private theorem bkPot_set_true_le (j sIdx : ℕ) (bk : ℕ → Option (mBookTy).denote)
    (rest : (mRestTy).denote) :
    bkPot j (fun i => if i = sIdx then some (true, rest) else bk i) ≤ bkPot j bk := by
  unfold bkPot; by_cases hsj : j = sIdx <;> simp [hsj]

private theorem ite_eq_proj_book {α β γ δ ε ζ : Type} {c : Prop} [Decidable c]
    (x y : α × β × γ × δ × ε × ζ) {z : ε} (hx : x.2.2.2.2.1 = z) (hy : y.2.2.2.2.1 = z) :
    (if c then x else y).2.2.2.2.1 = z := by by_cases hc : c <;> simp [hc, hx, hy]

local syntax "mret" (term),* : tactic
local macro_rules
  | `(tactic| mret $a) => `(tactic| exact potInv_ret trivial (by simp [$a:term, Expr.eval]))
  | `(tactic| mret $a, $b) => `(tactic| exact potInv_ret trivial (by simp [$a:term, $b:term, Expr.eval]))
  | `(tactic| mret $a, $b, $c) => `(tactic| exact potInv_ret trivial (by simp [$a:term, $b:term, $c:term, Expr.eval]))
  | `(tactic| mret $a, $b, $c, $d, $e) =>
      `(tactic| exact potInv_ret trivial (by simp [$a:term, $b:term, $c:term, $d:term, $e:term, Expr.eval]))

local syntax "mret_o" (term),* : tactic
local macro_rules
  | `(tactic| mret_o $a, $b) =>
      `(tactic| exact potInv_ret trivial (by simp only [$a:term, $b:term, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; omega))
  | `(tactic| mret_o $a, $b, $c) =>
      `(tactic| exact potInv_ret trivial (by simp only [$a:term, $b:term, $c:term, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; omega))

local macro "solve_send_step2" oh:ident "," j:term "," m:term "," hp:term : tactic =>
  `(tactic| (
    refine potInv_ite
      (fun hNotOk => potInv_ret trivial (by
        simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNotOk ⊢; cases ($oh).1 <;> simp_all))
      fun hOk => ?_
    have hOkT : ($oh).1 = true := by
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hOk; cases h : ($oh).1 <;> simp_all
    simp only [hOkT, ↓reduceIte]; rw [eval_bind]
    refine PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun _ => $m + $hp ($oh).2)
      (potInv_caseOpt (fun _ => ckas! potInvMultiFS_query $j .tr _ _ _ _ ?_)
        (fun _ _ => ckas! potInvMultiFS_query $j .ch _ _ _ _ ?_))
      (fun _ _ => potInv_caseOpt (fun _ => by mret Expr.v1)
        (fun _ _ => by mret Expr.v0, Expr.v2, Expr.v3))
    · split <;> omega
    · split <;> omega))

local macro "solve_recv_inr" j:term "," m:term "," hp:term "," h0:term "," sLf:tactic : tactic =>
  `(tactic| (
    rw [eval_bind]
    refine PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun _ => $m + $hp $h0)
      (potInv_caseOpt (fun _ => ckas! potInvMultiFS_query $j .ij _ _ _ _ ?_)
        (fun _ _ => ckas! potInvMultiFS_query $j .dl _ _ _ _ ?_))
      (fun _ _ => potInv_caseOpt (fun _ => by mret Expr.v2)
        (fun _ _ => potInv_caseSum (fun _ _ => by mret Expr.v4)
          (fun _ _ => potInv_ite (fun _ => potInv_ret trivial (by skip; $sLf))
            (fun _ => by mret Expr.v0, Expr.v3, Expr.v4))))
    · split <;> omega
    · split <;> omega))

local macro "solve_query_opt" j:term "," r:term "," hNone:tactic "," hSome:tactic : tactic =>
  `(tactic| (
    rw [eval_bind]
    refine PotOKInv.bindPot (ckas! potInvMultiFS_query $j .cs _ _ $r _ ?_)
      (fun _ _ => potInv_caseOpt (fun _ => potInv_ret trivial (by skip; $hNone))
        (fun _ _ => potInv_ret trivial (by skip; $hSome)))
    first | (split_ifs <;> omega) | (simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; split_ifs <;> omega)))

local macro "solve_start_send" j:term "," m:term "," hp:term "," hE:ident "," coins:ident "," rOut:ident "," rootThm:term "," regStep:tactic : tactic =>
  `(tactic| (
    rw [eval_bind_ret, eval_bind]
    exact PotOKInv.bindPot
      (potInv_caseOpt (fun _ => potInvMultiFS_zero $j _ _ ($m + $hp (($hE).eval _)) (fun _ => le_rfl) rfl)
        (fun _ _ => potInv_ret trivial le_rfl))
      fun $coins _ => (eval_bind _ _ _).symm ▸ PotOKInv.bindPot
        (by
          simpa [Expr.eval, Expr.v1] using $rootThm
            (.fst (Expr.v1 (O := OO))) (.fst (.snd .v1))
            (.snd (.snd (Expr.op (O := OO) CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0))))
            (.fst (.snd (.snd (.snd .v1)))) (.cons $coins (.cons _ _)) $m)
        fun $rOut _ => potInv_ret trivial (by skip; $regStep)))

local macro "solve_start_recv" hp:term "," lOut:ident "," lkThm:term "," regStep:tactic : tactic =>
  `(tactic| (
    rw [eval_bind_ret]
    exact potInv_caseOpt
      (fun _ => potInv_ite
        (fun _ => potInv_ite (fun _ => by mret $hp, Expr.v0)
          (fun _ => (eval_bind _ _ _).symm ▸ PotOKInv.bindPot
            (by simpa [Expr.eval, Expr.v0] using $lkThm)
            fun $lOut _ => potInv_ret trivial (by skip; $regStep)))
        (fun _ => by mret $hp, Expr.v0))
      (fun _ _ => by mret $hp, Expr.v1)))

/-! ### `MultiDF` (`redFSAuthDFMultiProg`) -/

@[local simp] private theorem mHPot_setBook_same (j sIdx : ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mHsTy) (sIdxE : Expr OO Γ' .nat) (restE : Expr OO Γ' mRestTy)
    (ρ : Env Γ') (hs : sIdxE.eval ρ = sIdx) :
    mHPot j ((fsMultiDFHsSetBookAt hE sIdxE (.pair (.fst (fsMultiDFHsGetBookAt hE sIdxE)) restE)).eval ρ) =
      mHPot j (hE.eval ρ) := by
  simp only [mHPot, fsMultiDFHsSetBookAt, fsMultiDFHsMk, fsMultiDFHsBook, fsMultiDFHsGetBookAt,
    Expr.eval, Expr.v0, Env.get_cons_zero, hs]
  exact bkPot_set_same j sIdx _ _ (by cases (hE.eval ρ).2.2.2.1 sIdx <;> rfl) _

private theorem regSessMultiDFE_book (L : ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mHsTy) (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') :
    ((cka! regSessMultiDFE L hE ikE).eval ρ).2.2.2.2.1 = (hE.eval ρ).2.2.2.1 := by
  simp only [regSessMultiDFE, fsMultiDFHsSetSessions, fsMultiDFHsMk, fsMultiDFHsBook,
    Expr.eval, Expr.v0, Env.get_cons_zero]; exact ite_eq_proj_book _ _ rfl rfl

private theorem regSessOptMultiDFE_book (L : ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mHsTy) (sidE : Expr OO Γ' (.opt (.base .i))) (ρ : Env Γ') :
    ((cka! regSessOptMultiDFE L hE sidE).eval ρ).2.2.2.2.1 = (hE.eval ρ).2.2.2.1 := by
  simp only [regSessOptMultiDFE, Expr.eval, Expr.v0, Env.get_cons_zero]
  cases h : sidE.eval ρ with
  | none => rfl
  | some ik =>
    simpa [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, h] using
      regSessMultiDFE_book L (.fst (Expr.v1 (O := OO))) .v0 (.cons ik (.cons ((hE.pair sidE).eval ρ) ρ))

private theorem lookupMultiDFFC_potOKInv (j L : ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mHsTy) (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mHPot j res.2)
      ((ckas! lookupMultiDFFC L hE ikE).eval ρ) (m + mHPot j (hE.eval ρ)) := by
  unfold lookupMultiDFFC; rw [eval_bind_ret]
  exact potInv_caseOpt
    (fun _ => potInvMultiFS_bind_zero j rfl fun _ => by
      mret mHPot, fsMultiDFHsSetTable, fsMultiDFHsMk, fsMultiDFHsBook, Expr.v1)
    (fun _ _ => by mret mHPot, Expr.v1)

private theorem rootFSMultiDFC_potOKInv (j L : ℕ) (mo : Mode) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mHsTy) (tE : Expr OO Γ' .nat)
    (ikE : Expr OO Γ' (.base .i)) (σE : Expr OO Γ' (.base .sig)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mHPot j res.2)
      ((ckas! rootFSMultiDFC L mo hE tE ikE σE).eval ρ) (m + mHPot j (hE.eval ρ)) := by
  unfold rootFSMultiDFC; rw [eval_bind_ret]
  exact potInv_ite (fun _ => by mret mHPot, Expr.v0)
    (fun _ => potInv_ite
      (fun _ => potInv_ite
        (fun _ => potInvMultiFS_bind_zero j rfl fun _ => potInvMultiFS_bind_zero j rfl fun _ => by mret mHPot, Expr.v2)
        (fun _ => (eval_bind _ _ _).symm ▸ PotOKInv.bindPot
          (by
            simpa [Expr.eval, Expr.v0] using ckas! lookupMultiDFFC_potOKInv j L
              (.fst (Expr.v0 (O := OO))) (.fst (.snd (.snd .v0)))
              (.cons ((hE.pair (tE.pair (ikE.pair σE))).eval ρ) ρ) m)
          (fun _ _ => by mret mHPot, Expr.v0)))
      (fun _ => potInv_ite
        (fun _ => potInvMultiFS_bind_zero j rfl fun _ => by mret mHPot, Expr.v1)
        (fun _ => by mret mHPot, Expr.v0)))

private theorem hooksFSMultiDFC_potSpec (j L B Δcka : ℕ) (mo : Mode) (la : Bool) :
    HooksTrivHPotSpec (sessPred j) (ckas! hooksFSMultiDFC L B Δcka mo la) (mHPot j) where
  startSend hE _ _ tE γE σE rE ρ m := by
    unfold hooksFSMultiDFC fsMultiDFStartSendC; dsimp only
    solve_start_send j, m, (mHPot j), hE, coins, rOut, (ckas! rootFSMultiDFC_potOKInv j L mo),
      (have hReg := regSessOptMultiDFE_book L (.snd (Expr.v0 (O := OO))) (.snd (.snd (.fst .v0)))
         (.cons rOut (.cons coins (.cons ((hE.pair (tE.pair (γE.pair (σE.pair rE)))).eval ρ) ρ)))
       dsimp only [mHPot, fsMultiDFHsSetCache, fsMultiDFHsMk, fsMultiDFHsBook, Expr.eval, Expr.v0,
         Env.get_cons_zero] at hReg ⊢; rw [hReg])
  startRecv hE _ _ tE γE σE tnE ρ m := by
    unfold hooksFSMultiDFC fsMultiDFStartRecvC; dsimp only
    solve_start_recv mHPot, lOut,
      (ckas! lookupMultiDFFC_potOKInv j L (.fst (Expr.v0 (O := OO)))
        (.snd (Expr.op (O := OO) CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0)))))))
        (.cons ((hE.pair (tE.pair (γE.pair (σE.pair tnE)))).eval ρ) ρ) m),
      (have hReg := regSessMultiDFE_book L (.snd (Expr.v0 (O := OO)))
         (.snd (Expr.op (O := OO) CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1)))))))
         (.cons lOut (.cons ((hE.pair (tE.pair (γE.pair (σE.pair tnE)))).eval ρ) ρ))
       dsimp only [mHPot, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hReg ⊢; rw [hReg])
  fsSend hE _ _ _ _ _ _ _ ρ m := by
    unfold hooksFSMultiDFC fsMultiDFFsSendC; dsimp only; rw [eval_bind_ret]
    refine potInv_caseSum (fun _ _ => by mret_o mHPot, Expr.v1)
      fun sIdx _ => (eval_bind _ _ _).symm ▸ PotOKInv.bindPot (Inv₁ := fun _ => True)
        (B₁ := fun oh => (if oh.1 then 1 else 0) + m + mHPot j oh.2)
        (potInv_ite (fun hCond => potInv_ite (fun _ => by mret mHPot, Expr.v1) fun _ => ?_)
          (fun _ => by mret mHPot, Expr.v1))
        fun oh _ => by solve_send_step2 oh, j, m, (mHPot j)
    have hCorrF : (match (hE.eval ρ).2.2.2.1 sIdx with | none => false | some b => b.1) = false := by
      simp only [fsMultiDFHsGetBookAt, fsMultiDFHsBook, Expr.eval, Expr.v0, Expr.v1,
        Env.get_cons_zero, Env.get_cons_succ, Bool.and_eq_true, Bool.not_eq_true'] at hCond
      cases hB : (hE.eval ρ).2.2.2.1 sIdx <;> simp [hB] at hCond ⊢; exact hCond.2
    solve_query_opt j, ((if sIdx = j then 0 else 1) + m + mHPot j (hE.eval ρ)),
      (simp [mHPot, Expr.eval, Expr.v2]),
      (simp only [mHPot, fsMultiDFHsSetBookAt, fsMultiDFHsMk, fsMultiDFHsBook, fsMultiDFHsGetBookAt,
        Expr.eval, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]; exact bkPot_set_corr j sIdx m _ _ hCorrF)
  fsRecv hE _ _ _ _ _ _ _ ρ m := by
    unfold hooksFSMultiDFC fsMultiDFFsRecvC; dsimp only; rw [eval_bind_ret]
    exact potInv_caseSum
      (fun _ _ => potInv_caseOpt (fun _ => by mret_o mHPot, Expr.v1) (fun _ _ => by mret_o mHPot, Expr.v2))
      fun _ _ => by solve_recv_inr j, m, (mHPot j), (hE.eval ρ),
        (simp [mHPot, fsMultiDFHsSetLfWin, fsMultiDFHsMk, fsMultiDFHsBook, Expr.eval, Expr.v4])
  commit _ _ _ _ _ _ _ := by unfold hooksFSMultiDFC fsMultiDFCommitC; dsimp only; exact potInv_ret trivial le_rfl
  reveal hE _ _ _ ρ m := by
    unfold hooksFSMultiDFC fsMultiDFRevealC; dsimp only; rw [eval_bind_ret, eval_bind]
    exact PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun sh => m + mHPot j sh.2)
      (potInv_caseOpt (fun _ => by mret_o mHPot, Expr.v0) fun _ _ => potInv_caseSum
        (fun _ _ => by mret_o mHPot, Expr.v2) fun sIdx _ => potInv_ite
          (fun _ => by mret_o mHPot, Expr.v2) fun _ => by
            solve_query_opt j, (m + mHPot j (hE.eval ρ)), (simp [mHPot, Expr.eval, Expr.v3]),
              (simp only [mHPot, fsMultiDFHsSetBookAt, fsMultiDFHsMk, fsMultiDFHsBook, Expr.eval,
                Expr.v2, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]
               exact Nat.add_le_add_left (bkPot_set_true_le j sIdx _ _) m))
      fun _ _ => potInv_caseOpt (fun _ => by mret mHPot, Expr.v0)
        fun _ _ => potInv_ite (fun _ => by mret mHPot, Expr.v1)
          fun _ => potInvMultiFS_bind_zero j (rangeListC_multiDF_queries L (fun _ => 1)) fun _ => by mret mHPot, Expr.v2

/-- Per-session `min (2 * q) (q + 2)` FS-AEAD query bound for `redFSAuthDFMultiProg`. -/
theorem redFSAuthDFMultiProg_sess_isQueryBoundP
    (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t j q : ℕ)
    (A : OracleComp (unifSpec + _root_.CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) Bool)
    (hA : A.IsQueryBoundP (· matches .inr _) q) :
    ((ckas! redFSAuthDFMultiProg L B Δcka qep maxSkip la tL t).eval (fun _ => A) ()).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s, _⟩ => decide (s = j)) = true)
      (min (2 * q) (q + 2)) :=
  costedReduction_multi_isQueryBoundP j _ (esHPot (mHPot j)) q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (redFSAuthDFMultiProg_totalQueries L B Δcka qep maxSkip la tL t q)
    (potInvMultiFS_zero j _ _ (q + 2)
      (fun as => by have := bkPot_le_one j as.2.2.1.2.2.2.1; dsimp only [esHPot, mHPot]; omega)
      (by simp [redFSAuthDFMultiProg, Comp.queries, initFSMultiDFEStateC_queries]))
    (fun m qv sv => (hPot_of_comb (implECDF_comb_potOKInv (hooksFSMultiDFC_potSpec j L B Δcka ⟨true, tL, t⟩ la).toEngine
      L (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨true, tL, t⟩) (⟨true, tL, t⟩ : Mode).policy
      .v0 .v1 (.cons sv (.cons qv .nil)) m ⟨trivial, trivial⟩)).imp (fun _ _ => trivial) (fun _ _ => le_rfl))
    (by simp [redFSAuthDFMultiProg, Comp.queries])

/-! ### `MultiDFBucket` (`redFSAuthDFMultiBucketProg`) -/

@[local simp] private theorem mbHPot_setBook_same (j sIdx : ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (sIdxE : Expr OO Γ' .nat) (restE : Expr OO Γ' mRestTy)
    (ρ : Env Γ') (hs : sIdxE.eval ρ = sIdx) :
    mbHPot j ((fsMultiDFBucketHsSetBookAt hE sIdxE (.pair (.fst (fsMultiDFBucketHsGetBookAt hE sIdxE)) restE)).eval ρ) =
      mbHPot j (hE.eval ρ) := by
  simp only [mbHPot, fsMultiDFBucketHsSetBookAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook,
    fsMultiDFBucketHsGetBookAt, Expr.eval, Expr.v0, Env.get_cons_zero, hs]
  exact bkPot_set_same j sIdx _ _ (by cases (hE.eval ρ).2.2.2.1 sIdx <;> rfl) _

private theorem regSessMultiDFBucketE_book (L : ℕ) (tL : Option ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') :
    ((cka! regSessMultiDFBucketE L tL hE tE ikE).eval ρ).2.2.2.2.1 = (hE.eval ρ).2.2.2.1 := by
  simp only [regSessMultiDFBucketE, fsMultiDFBucketHsSetSessionsAt, fsMultiDFBucketHsMk,
    fsMultiDFBucketHsBook, Expr.eval, Expr.v0, Env.get_cons_zero]; exact ite_eq_proj_book _ _ rfl rfl

private theorem regSessOptMultiDFBucketE_book (L : ℕ) (tL : Option ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (sidE : Expr OO Γ' (.opt (.base .i))) (ρ : Env Γ') :
    ((cka! regSessOptMultiDFBucketE L tL hE tE sidE).eval ρ).2.2.2.2.1 = (hE.eval ρ).2.2.2.1 := by
  simp only [regSessOptMultiDFBucketE, Expr.eval, Expr.v0, Env.get_cons_zero]
  cases h : sidE.eval ρ with
  | none => rfl
  | some ik =>
    simpa [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, h] using
      regSessMultiDFBucketE_book L tL (.fst (Expr.v1 (O := OO))) (.fst (.snd .v1)) .v0
        (.cons ik (.cons ((hE.pair (tE.pair sidE)).eval ρ) ρ))

private theorem lookupMultiDFBucketFC_potOKInv (j L : ℕ) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat) (ikE : Expr OO Γ' (.base .i)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((ckas! lookupMultiDFBucketFC L hE tE ikE).eval ρ) (m + mbHPot j (hE.eval ρ)) := by
  unfold lookupMultiDFBucketFC; rw [eval_bind_ret]
  exact potInv_caseOpt
    (fun _ => potInvMultiFS_bind_zero j rfl fun _ => by
      mret mbHPot, fsMultiDFBucketHsSetTableAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook, Expr.v1)
    (fun _ _ => by mret mbHPot, Expr.v1)

private theorem rootFSMultiDFBucketC_potOKInv (j L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ' : List (Ty SP)} (hE : Expr OO Γ' mbHsTy) (tE : Expr OO Γ' .nat)
    (ikE : Expr OO Γ' (.base .i)) (σE : Expr OO Γ' (.base .sig)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((ckas! rootFSMultiDFBucketC L Δbucket qep tL par hE tE ikE σE).eval ρ) (m + mbHPot j (hE.eval ρ)) := by
  unfold rootFSMultiDFBucketC; rw [eval_bind_ret]
  have hLk := ckas! lookupMultiDFBucketFC_potOKInv j L (.fst (Expr.v0 (O := OO))) (.fst (.snd .v0))
    (.fst (.snd (.snd .v0))) (.cons ((hE.pair (tE.pair (ikE.pair σE))).eval ρ) ρ) m
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hLk
  exact potInv_ite (fun _ => by mret mbHPot, Expr.v0)
    (fun _ => potInv_ite
      (fun _ => potInv_ite
        (fun _ => potInvMultiFS_bind_zero j rfl fun _ => potInvMultiFS_bind_zero j rfl fun _ => by mret mbHPot, Expr.v2)
        (fun _ => (eval_bind _ _ _).symm ▸ PotOKInv.bindPot hLk (fun _ _ => by mret mbHPot, Expr.v0)))
      (fun _ => potInv_ite
        (fun _ => potInvMultiFS_bind_zero j rfl fun _ => potInvMultiFS_bind_zero j rfl fun _ => by mret mbHPot, Expr.v2)
        (fun _ => potInv_ite
          (fun _ => (eval_bind _ _ _).symm ▸ PotOKInv.bindPot hLk (fun _ _ => by mret mbHPot, Expr.v0))
          (fun _ => by mret mbHPot, Expr.v0))))

private theorem fsMultiDFBucketRevealC_potOKInv (j L : ℕ) (la : Bool) {Γ' : List (Ty SP)}
    (hE : Expr OO Γ' mbHsTy) (ctxE : Expr OO Γ' (cGsTy mVpTy))
    (pE : Expr OO Γ' .bool) (vpE : Expr OO Γ' mVpTy) (ρ : Env Γ') (m : ℕ) :
    PotOKInv (sessPred j) (fun _ => True) (fun res => m + mbHPot j res.2)
      ((ckas! fsMultiDFBucketRevealC L la hE ctxE pE vpE).eval ρ) (1 + m + mbHPot j (hE.eval ρ)) := by
  unfold fsMultiDFBucketRevealC; rw [eval_bind_ret, eval_bind]
  exact PotOKInv.bindPot (Inv₁ := fun _ => True) (B₁ := fun sh => m + mbHPot j sh.2)
    (potInv_caseOpt (fun _ => by mret_o mbHPot, Expr.v0) fun _ _ => potInv_caseSum
      (fun _ _ => by mret_o mbHPot, Expr.v2) fun sIdx _ => by
        solve_query_opt j, (m + mbHPot j (hE.eval ρ)), (simp [mbHPot, Expr.eval, Expr.v3]),
          (simp only [mbHPot, fsMultiDFBucketHsSetBookAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook,
            Expr.eval, Expr.v2, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]
           exact Nat.add_le_add_left (bkPot_set_true_le j sIdx _ _) m))
    fun _ _ => potInv_caseOpt (fun _ => by mret mbHPot, Expr.v0)
      fun _ _ => potInvMultiFS_bind_zero j (rangeListC_multiDF_queries L (fun _ => 1)) fun _ =>
        potInv_ite (fun _ => by mret mbHPot, Expr.v2) (fun _ => by mret mbHPot, Expr.v2)

private theorem hooksFSMultiDFBucketC_potSpec (j L B Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    HooksTrivHPotSpec (sessPred j) (ckas! hooksFSMultiDFBucketC L B Δcka Δbucket qep tL par la) (mbHPot j) where
  startSend hE _ _ tE γE σE rE ρ m := by
    unfold hooksFSMultiDFBucketC fsMultiDFBucketStartSendC; dsimp only
    solve_start_send j, m, (mbHPot j), hE, coins, rOut, (ckas! rootFSMultiDFBucketC_potOKInv j L Δbucket qep tL par),
      (have hReg := regSessOptMultiDFBucketE_book L tL (.snd (Expr.v0 (O := OO))) (.fst (.snd .v2))
         (.snd (.snd (.fst .v0))) (.cons rOut (.cons coins (.cons ((hE.pair (tE.pair (γE.pair (σE.pair rE)))).eval ρ) ρ)))
       dsimp only [mbHPot, fsMultiDFBucketHsSetCache, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook,
         Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hReg ⊢; rw [hReg])
  startRecv hE _ _ tE γE σE tnE ρ m := by
    unfold hooksFSMultiDFBucketC fsMultiDFBucketStartRecvC; dsimp only
    solve_start_recv mbHPot, lOut,
      (ckas! lookupMultiDFBucketFC_potOKInv j L (.fst (Expr.v0 (O := OO))) (.fst (.snd .v0))
        (.snd (Expr.op (O := OO) CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0)))))))
        (.cons ((hE.pair (tE.pair (γE.pair (σE.pair tnE)))).eval ρ) ρ) m),
      (have hReg := regSessMultiDFBucketE_book L tL (.snd (Expr.v0 (O := OO))) (.fst (.snd .v1))
         (.snd (Expr.op (O := OO) CKAOp.ckaReceive (.pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd (.snd .v1)))))))
         (.cons lOut (.cons ((hE.pair (tE.pair (γE.pair (σE.pair tnE)))).eval ρ) ρ))
       dsimp only [mbHPot, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hReg ⊢; rw [hReg])
  fsSend hE _ _ _ _ _ _ _ ρ m := by
    unfold hooksFSMultiDFBucketC fsMultiDFBucketFsSendC; dsimp only; rw [eval_bind_ret]
    refine potInv_caseSum (fun _ _ => by mret_o mbHPot, Expr.v1)
      fun sIdx _ => (eval_bind _ _ _).symm ▸ PotOKInv.bindPot (Inv₁ := fun _ => True)
        (B₁ := fun oh => (if oh.1 then 1 else 0) + m + mbHPot j oh.2)
        (potInv_ite (fun hCond => ?_) (fun _ => by mret mbHPot, Expr.v1))
        fun oh _ => by solve_send_step2 oh, j, m, (mbHPot j)
    have hCorrF : (match (hE.eval ρ).2.2.2.1 sIdx with | none => false | some b => b.1) = false := by
      simp only [fsMultiDFBucketHsGetBookAt, fsMultiDFBucketHsBook, Expr.eval, Expr.v0, Expr.v1,
        Env.get_cons_zero, Env.get_cons_succ, Bool.and_eq_true, Bool.not_eq_true'] at hCond
      cases hB : (hE.eval ρ).2.2.2.1 sIdx <;> simp [hB] at hCond ⊢; exact hCond.2
    solve_query_opt j, ((if sIdx = j then 0 else 1) + m + mbHPot j (hE.eval ρ)),
      (simp [mbHPot, Expr.eval, Expr.v2]),
      (simp only [mbHPot, fsMultiDFBucketHsSetBookAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook,
        fsMultiDFBucketHsGetBookAt, Expr.eval, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
       exact bkPot_set_corr j sIdx m _ _ hCorrF)
  fsRecv hE _ _ _ _ _ _ _ ρ m := by
    unfold hooksFSMultiDFBucketC fsMultiDFBucketFsRecvC; dsimp only; rw [eval_bind_ret]
    exact potInv_caseSum
      (fun _ _ => potInv_caseOpt (fun _ => by mret_o mbHPot, Expr.v1) (fun _ _ => by mret_o mbHPot, Expr.v2))
      fun _ _ => by solve_recv_inr j, m, (mbHPot j), (hE.eval ρ),
        (simp [mbHPot, fsMultiDFBucketHsSetLfWin, fsMultiDFBucketHsMk, fsMultiDFBucketHsBook, Expr.eval, Expr.v4])
  commit _ _ _ _ _ _ _ := by unfold hooksFSMultiDFBucketC fsMultiDFBucketCommitC; dsimp only; exact potInv_ret trivial le_rfl
  reveal := fsMultiDFBucketRevealC_potOKInv j L la

/-- Per-session `min (2 * q) (q + 2)` FS-AEAD query bound for `redFSAuthDFMultiBucketProg`. -/
theorem redFSAuthDFMultiBucketProg_sess_isQueryBoundP
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) (j q : ℕ)
    (A : OracleComp (unifSpec + _root_.CryptoGames.SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) Bool)
    (hA : A.IsQueryBoundP (· matches .inr _) q) :
    ((ckas! redFSAuthDFMultiBucketProg L B Δcka Δbucket qep maxSkip la tL par).eval (fun _ => A) ()).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s, _⟩ => decide (s = j)) = true)
      (min (2 * q) (q + 2)) := by
  let R := ckas! redFSAuthDFMultiBucketProg L B Δcka Δbucket qep maxSkip la tL par
  have hSpec := ckas! hooksFSMultiDFBucketC_potSpec j L B Δcka Δbucket qep tL par la
  refine costedReduction_multi_isQueryBoundP j R (fun st => esHPot (mbHPot j) st.1) q A
    (hA.of_imp (fun x hx => by cases x <;> [cases hx; rfl]))
    (redFSAuthDFMultiBucketProg_totalQueries L B Δcka Δbucket qep maxSkip la tL par q)
    (potInvMultiFS_zero j _ _ (q + 2)
      (fun as => by have := bkPot_le_one j as.2.1.2.1.2.2.2.1; dsimp only [esHPot, mbHPot]; omega)
      (by simp [R, redFSAuthDFMultiBucketProg, Comp.queries, initFSMultiDFBucketEStateC_queries]))
    (fun m qv sv => ?_) (by simp [R, redFSAuthDFMultiBucketProg, Comp.queries])
  dsimp only [R, redFSAuthDFMultiBucketProg] at sv qv ⊢; rw [eval_bind_ret]
  refine potInv_caseSum (fun _ _ => potInv_caseSum (fun _ _ => potInv_caseSum (fun _ _ =>
    potInv_caseSum (fun _ _ => potInv_caseSum (fun _ _ => ?_) (fun _ _ => by mret_o esHPot, Expr.v0, Expr.v5))
      (fun _ _ => ?_)) (fun _ _ => ?_)) (fun _ _ => ?_)) (fun _ _ => ?_)
  · rw [eval_bind_ret]
    exact potInv_ite (fun _ => by mret_o esHPot, Expr.v0, Expr.v6) fun _ =>
      potInv_caseOpt (fun _ => by mret_o esHPot, Expr.v0, Expr.v6) fun _ _ =>
        (eval_bind _ _ _).symm ▸ PotOKInv.bindPot (vSendC_triv_potOKInv hSpec _ _ _ _ _ _ _ _ m)
          fun _ _ => potInv_caseOpt (fun _ => by mret esHPot, esMk, Expr.v0) (fun _ _ => by mret esHPot, esMk, Expr.v1)
  · exact (eval_bind _ _ _).symm ▸ PotOKInv.bindPot
      ((deliverEC_hPot_potOKInv hSpec.toEngine L maxSkip _ _ _ _ m ⟨trivial, trivial⟩).imp (fun _ _ => trivial) (fun _ _ => le_rfl))
      (fun _ _ => by mret Expr.v0)
  · exact (eval_bind _ _ _).symm ▸ PotOKInv.bindPot
      ((injectEC_hPot_potOKInv hSpec.toEngine L (2 + Δcka) qep _ _ _ _ m ⟨trivial, trivial⟩).imp (fun _ _ => trivial) (fun _ _ => le_rfl))
      (fun _ _ => by mret Expr.v0)
  · exact potInv_ite (fun _ => by mret_o esHPot, Expr.v0, Expr.v2) fun _ =>
      (eval_bind _ _ _).symm ▸ PotOKInv.bindPot (fsMultiDFBucketRevealC_potOKInv j L la _ _ _ _ _ m)
        fun _ _ => potInv_caseOpt (fun _ => by mret esHPot, esMk, Expr.v0) (fun _ _ => by mret esHPot, esMk, Expr.v1)
  · exact (eval_bind _ _ _).symm ▸ PotOKInv.bindPot
      ((hPot_of_comb (deliverForgeEC_comb_potOKInv hSpec.toEngine L (2 + Δcka) qep _ _ _ _ m ⟨trivial, trivial⟩)).imp
        (fun _ _ => trivial) (fun _ _ => le_rfl))
      (fun _ _ => by mret Expr.v0)

end MultiDFPotOK

end

end Computational.Proofs.ReductionDsl.SM.DeliverForgeMultiPotOK
