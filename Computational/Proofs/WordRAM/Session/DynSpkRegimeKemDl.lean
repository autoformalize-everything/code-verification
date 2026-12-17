/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step  -- proof-setup: allow-public-import HaltedEpoch0Step.findRevHonestWiresIdxE appears in exported theorem
public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub  -- proof-setup: allow-public-import HaltedSpkLeakProgSub.findRevHonestWiresIdxE appears in exported theorem
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub  -- proof-setup: allow-public-import kemOnDeliverPostAtomicE / kemTrackDeliverAtomicE appear in exported theorems
public import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase  -- proof-setup: allow-public-import sessionEmbed / stepKemFailDeliverE / kemOnDeliverPostE appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit  -- proof-setup: allow-public-import E0KemTrFit, E0KemDeliverPostSpec, e0Blob, CtxOK appear in exported theorems
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Mathlib.Tactic.Linarith

/-!
# Unified KemFail Deliver-Step & Honest-Wire Scan Certificates (`DynSpkRegimeKemDl`)

**Not trusted.** Unifies:
1. `ok_caseSumE`, `ok_andE`, `ok_listNthOptB_fit`, `ok_b64Take48`, `ok_bytesEq32`, `ok_eNext`.
2. Both atomic (`kemTrackDeliverAtomicE` / `kemOnDeliverPostAtomicE`) and polymorphic
   (`stepKemFailDeliverE sessionEmbed` / `kemOnDeliverPostE sessionEmbed`) deliver certificates
   via a single parameterized `ok_kemTrackDeliver_gen` / `ok_kemOnDeliverPost_gen`.
3. Honest-wire reverse scan (`fw_foldrB_mem`, `fw_findRevHonestWiresIdx_poly` covering both
   `#26` and `#27`, and `fw_findRevHonestWiresIdx_e0` for `#25`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (boolEq otherE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 Comp Env Expr Ops Ty U64 Var atomicPureOps
  atomicSessionOps atomicSig bits liftRen recvResultT)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renExpr sessPureOp
  sessSpqrKemOp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (b64Take48ToB32E
  kemCoinsT kemOnDeliverPostAtomicE kemSentEntryT kemTrackDeliverAtomicE kemTrackT listNthOptB)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemOnDeliverPostE pSet
  sessionEmbed stepKemFailDeliverE trE_c trE_e trE_sentB trE_st)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet sOpPure sOpSpqr)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftE qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bits_le_of_fits)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureOpSz)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt noSamp
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK capShp env_get_succ
  env_get_zero exprNoOp fitsW_of_lt64 ok_caseOptE ok_iteE ok_letE ok_monoB ok_noOpE ok_op_sat
  ok_pairE ok_postQ ok_pureOp ok_scalarOp ok_sndE ok_spqrAssembleMsg ok_trivE ok_unitE
  sat_capShp_of_encode_le shpEncCap)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit (E0KemDeliverPostSpec E0KemTrFit
  e0Blob e0Ctx e0KemDlB)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx dropSamplePtC_renameM_eq
  noSamp_liftE_local noSamp_renameM_local reSampC_renameM_eq spkOpDomSlope spkOpQConst)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeKemDl

/-! ## §1. Generic `caseSum` / `and` / Pure-Op / `listNthOptB` Combinators -/

section Comb

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sEmb" => sessionEmbed ℓ Pt C K Dh encPt encT decT lam

private theorem liftRe_congr_kd (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig}
    {c₁ c₂ : Comp AOps (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true)
    (h₂ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true) :
    reSampC ctx.f (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₁ h₁) =
    reSampC ctx.f (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂ h₂) := by
  subst heq; rfl

private theorem unwrap_ok_ret_qFree_kd (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} (e : Expr AOps Γ t)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (hq : qFree ctx.tbl e = true)
    (he : ctx.OK P (.ret e) Q B) : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret e) Q B := by
  have h := he; change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC (.ret e)) Q B at h
  rwa [ctx.liftReC_ret, ctx.liftReE_of_qFree e hq] at h

private theorem liftReE_push_renameM_kd (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ Δ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (hno : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
      ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e).renameM ξ) = true) :
    reSampC ctx.f (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
      ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e).renameM ξ) hno) =
      (ctx.liftReE e).renameM ξ :=
  (congrArg (reSampC ctx.f) (dropSamplePtC_renameM_eq
    (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
    (liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e)
    (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt e)
    ξ hno)).trans (reSampC_renameM_eq ctx.f _ ξ)

theorem ok_caseSumE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {a b t : Ty ASig} {P : Env Γ → Prop}
    (e : Expr AOps Γ (.sum a b)) (l : Expr AOps (a :: Γ) t) (r : Expr AOps (b :: Γ) t)
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : CtxOK ctx P (.ret e) (fun ρ v => match v with | .inl x => Qa ρ x | .inr y => Qb ρ y) Be)
    (hl : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (.ret l)
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (.ret r)
      (fun ρ' z => Q (envTl ρ') z) Bbody) :
    CtxOK ctx P (.ret (.caseSum e l r)) Q (Be + Bbody) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.caseSum e l r)) Q (Be + Bbody)
  by_cases hq : qFree ctx.tbl (.caseSum e l r) = true
  · obtain ⟨hqel, hqr⟩ := Bool.and_eq_true_iff.mp hq
    obtain ⟨hqe, hql⟩ := Bool.and_eq_true_iff.mp hqel
    rw [ctx.liftReE_of_qFree (.caseSum e l r) hq]
    have he' := unwrap_ok_ret_qFree_kd ctx e hqe he
    have hl' := unwrap_ok_ret_qFree_kd ctx l hql hl
    have hr' := unwrap_ok_ret_qFree_kd ctx r hqr hr
    refine SessOK.ret ctx.A ctx.W (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_)
    · have hef := he'.fits ρ hp hρ; have hev := exprFitsW_val w (aEnc ℓ Pt) e ρ hρ hef
      have hep := he'.post ρ hp hρ (e.eval ρ) (by simp [wireEval, gsupp])
      refine ⟨hef, ?_⟩
      cases hx : e.eval ρ <;> rw [hx] at hep hev
      · exact hl'.fits (.cons _ ρ) ⟨hp, hep⟩ ⟨hev, hρ⟩
      · exact hr'.fits (.cons _ ρ) ⟨hp, hep⟩ ⟨hev, hρ⟩
    · have hef := he'.fits ρ hp hρ; have hev := exprFitsW_val w (aEnc ℓ Pt) e ρ hρ hef
      have hep := he'.post ρ hp hρ (e.eval ρ) (by simp [wireEval, gsupp])
      dsimp only [Expr.eval]; cases hx : e.eval ρ with
      | inl a => rw [hx] at hep hev; exact hl'.post (.cons a ρ) ⟨hp, hep⟩ ⟨hev, hρ⟩ _ (by simp [wireEval, gsupp])
      | inr b => rw [hx] at hep hev; exact hr'.post (.cons b ρ) ⟨hp, hep⟩ ⟨hev, hρ⟩ _ (by simp [wireEval, gsupp])
    · have hef := he'.fits ρ hp hρ; have hev := exprFitsW_val w (aEnc ℓ Pt) e ρ hρ hef
      have hep := he'.post ρ hp hρ (e.eval ρ) (by simp [wireEval, gsupp])
      dsimp only [exprWork]; refine Nat.add_le_add (he'.dyn ρ hp hρ) ?_
      cases hx : e.eval ρ <;> rw [hx] at hep hev
      · exact hl'.dyn (.cons _ ρ) ⟨hp, hep⟩ ⟨hev, hρ⟩
      · exact hr'.dyn (.cons _ ρ) ⟨hp, hep⟩ ⟨hev, hρ⟩
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.sum a b :: Γ) u := fun ⦃_⦄ v => .succ v
    let ξ_l : ∀ ⦃u⦄, Var (a :: Γ) u → Var (a :: .sum a b :: Γ) u := liftRen ξ_wk
    let ξ_r : ∀ ⦃u⦄, Var (b :: Γ) u → Var (b :: .sum a b :: Γ) u := liftRen ξ_wk
    have hno_l : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
        ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl l).renameM ξ_l) = true :=
      (noSamp_renameM_local (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
        isSamplePt ξ_l _).trans
        (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt l)
    have hno_r : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
        ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl r).renameM ξ_r) = true :=
      (noSamp_renameM_local (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
        isSamplePt ξ_r _).trans
        (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt r)
    have hl0 : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.caseSum e l r) =
        .bind (liftE _ _ _ _ e) (.caseSum (.var .zero)
          ((liftE _ _ _ _ l).renameM ξ_l) ((liftE _ _ _ _ r).renameM ξ_r)) := by
      dsimp only [liftE, guardQ, Comp.wk1]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno_bind := hl0 ▸ noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
      isSamplePt (.caseSum e l r)
    have hle : ctx.liftReE (.caseSum e l r) =
        .bind (ctx.liftReE e) (.caseSum (.var .zero)
          (reSampC ctx.f (dropSamplePtC _ hno_l)) (reSampC ctx.f (dropSamplePtC _ hno_r))) :=
      liftRe_congr_kd ctx hl0 _ hno_bind
    rw [hle, liftReE_push_renameM_kd ctx l ξ_l hno_l, liftReE_push_renameM_kd ctx r ξ_r hno_r]
    refine (SessOK.bind he (SessOK.caseSum (e := .var .zero)
      (Qa := fun ρ' x => Qa (envTl ρ') x) (Qb := fun ρ' y => Qb (envTl ρ') y)
      (Be := 0) (Bbody := Bbody)
      (fun ρ' ⟨_, hep⟩ _ => ⟨trivial, le_rfl,
        (fun x hx => by rcases ρ' with _ | ⟨v, ρ⟩; dsimp only [Expr.eval, Env.get] at hx; subst hx; exact hep),
        (fun y hy => by rcases ρ' with _ | ⟨v, ρ⟩; dsimp only [Expr.eval, Env.get] at hy; subst hy; exact hep)⟩)
      (SessOK.renameM ξ_l hl fun ρ'' ⟨⟨hp, _⟩, hqa⟩ hρ'' => by
        rcases ρ'' with _ | ⟨x, _ | ⟨v, ρ⟩⟩
        exact ⟨.cons x ρ, ⟨hp, hqa⟩, ⟨hρ''.1, hρ''.2.2⟩, (fun ⦃_⦄ u => by cases u <;> rfl), fun _ hz => hz⟩)
      (SessOK.renameM ξ_r hr fun ρ'' ⟨⟨hp, _⟩, hqb⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨v, ρ⟩⟩
        exact ⟨.cons y ρ, ⟨hp, hqb⟩, ⟨hρ''.1, hρ''.2.2⟩, (fun ⦃_⦄ u => by cases u <;> rfl), fun _ hz => hz⟩))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_andE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (a b : Expr AOps Γ .bool)
    {Qa Qb Q : Env Γ → Bool → Prop} {Ba Bb : ℕ}
    (hqa : qFree ctx.tbl a = true) (hqb : qFree ctx.tbl b = true)
    (ha : CtxOK ctx P (.ret a) Qa Ba) (hb : CtxOK ctx P (.ret b) Qb Bb)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x → Qb ρ y → Q ρ (x && y)) :
    CtxOK ctx P (.ret (.and a b)) Q (Ba + Bb) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.and a b)) Q (Ba + Bb)
  have hq : qFree ctx.tbl (.and a b) = true := by dsimp only [qFree]; rw [hqa, hqb]; rfl
  rw [ctx.liftReE_of_qFree (.and a b) hq]
  have ha' := unwrap_ok_ret_qFree_kd ctx a hqa ha
  have hb' := unwrap_ok_ret_qFree_kd ctx b hqb hb
  exact SessOK.ret ctx.A ctx.W (fun ρ hp hρ => ⟨ha'.fits ρ hp hρ, hb'.fits ρ hp hρ⟩)
    (fun ρ hp hρ => hQ ρ _ _ hp (ha'.post ρ hp hρ (a.eval ρ) (by simp [wireEval, gsupp]))
      (hb'.post ρ hp hρ (b.eval ρ) (by simp [wireEval, gsupp])))
    (fun ρ hp hρ => by dsimp only [exprWork]; exact Nat.add_le_add (ha'.dyn ρ hp hρ) (hb'.dyn ρ hp hρ))

private theorem ok_bytesDrop32 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ (.prod .nat (B 32))) {Ba : ℕ}
    (ha : CtxOK ctx P (.ret ea) (fun _ x => Sat (aEnc ℓ Pt) (B 32) (3, 865) x.2) Ba) :
    CtxOK ctx P (.ret (sessPureOp (.bytesDrop 32) ea))
      (fun _ y => Sat (aEnc ℓ Pt) (B 32) (3, 865) y) (Ba + 2 ^ 20) :=
  ok_pureOp ctx (.bytesDrop 32) ea ha fun _ x _ hx hvx => by
    obtain ⟨_, henc⟩ := hx
    have h9 := aEnc_bytes_length ℓ Pt 32 x.2; have h9' := aEnc_bytes_length ℓ Pt 32 (x.2.drop x.1)
    have hdl : (x.2.drop x.1).length ≤ x.2.length := by rw [List.length_drop]; omega
    have henc' : (aEnc ℓ Pt (.bytes 32) x.2).length ≤ 865 := henc
    have hbits : bits x.1 ≤ w := bits_le_of_fits (by have := ctx.hw64; omega) hvx.1
    have hb0 : bits x.1 / 256 = 0 := Nat.div_eq_of_lt (by have := ctx.hw192; omega)
    have houtEnc : (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt (.bytesDrop 32) x)).length ≤ 865 := by
      change (aEnc ℓ Pt (.bytes 32) (x.2.drop x.1)).length ≤ 865; omega
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesDrop 32) x ≤ 64 := by
      change (1 + (bits x.1 / 256 + 1) + ((x.2.length + 31) / 32 + 1)) +
        (((x.2.drop x.1).length + 31) / 32 + 1) ≤ 64; omega
    have hfio : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesDrop 32) x + 1)) :=
      fitsW_of_lt64 ctx.hw64 (by
        dsimp only [opFitsK]
        have hw192 := ctx.hw192
        nlinarith)
    exact ⟨hfio, lt_of_le_of_lt houtEnc (fitsW_of_lt64 ctx.hw64 (by decide : 865 < 2 ^ 64)),
      by change 1600 * 33 + 1600 * (atomicPureOps ℓ Pt).ioW (.bytesDrop 32) x ≤ 2 ^ 20; omega,
      ⟨by show ((x.2.drop x.1).length + 32 - 1) / 32 ≤ 3; omega, houtEnc⟩⟩

private theorem ok_bytesEq32 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ (.prod (B 32) (B 32))) {Ba : ℕ}
    (ha : CtxOK ctx P (.ret ea) (fun _ x => x.1.length ≤ 96 ∧ x.2.length ≤ 96) Ba) :
    CtxOK ctx P (.ret (sessPureOp (.bytesEq 32 32) ea)) (fun _ _ => True) (Ba + 2 ^ 20) :=
  ok_pureOp ctx (.bytesEq 32 32) ea ha fun _ x _ ⟨h1, h2⟩ _ => by
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) x ≤ 64 := by
      change (1 + ((x.1.length + 31) / 32 + 1) + ((x.2.length + 31) / 32 + 1)) + 1 ≤ 64; omega
    have hfio : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) x + 1)) :=
      fitsW_of_lt64 ctx.hw64 (by
        dsimp only [opFitsK]
        have hw192 := ctx.hw192
        nlinarith)
    exact ⟨hfio, trivial,
      by change 1600 * 64 + 1600 * (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) x ≤ 2 ^ 20; omega,
      trivial⟩

private theorem ok_b64Take48 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (suf : Expr AOps Γ (B 64)) {Bs : ℕ}
    (hs : CtxOK ctx P (.ret suf) (fun _ x => (aEnc ℓ Pt (.bytes 64) x).length ≤ 2 ^ 20) Bs) :
    CtxOK ctx P (.ret (b64Take48ToB32E suf)) (fun _ y => Sat (aEnc ℓ Pt) (B 32) (3, 865) y)
      (Bs + 2 ^ 24) := by
  unfold b64Take48ToB32E sOpPure
  have hlits := ok_pairE ctx _ _
    (ok_scalarOp ctx (.u64Lit 0#64) rfl (.unit : Expr _ Γ _) (Qa := fun _ _ => True)
      (Q := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => trivial)
    (ok_pairE ctx _ _
      (ok_scalarOp ctx (.u32Lit 0#32) rfl (.unit : Expr _ Γ _) (Qa := fun _ _ => True)
        (Q := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => trivial) hs)
  have hasm := ok_spqrAssembleMsg ctx _ (ok_postQ ctx hlits (fun _ _ _ h => h.2.2) le_rfl)
  have h3 := ok_trivE ctx (P := P) (.nat 3 : Expr _ Γ .nat) (Q := fun _ _ => True) (B := 0) rfl
    fun _ _ _ => trivial
  exact ok_monoB ctx (ok_bytesDrop32 ctx _ (ok_postQ ctx (ok_pairE ctx _ _ h3 hasm)
    (fun _ _ _ h => h.2) le_rfl)) (by omega)

private theorem foldr_snd_mem {α β : Type} (g : α → β × Option α → β × Option α)
    (hg : ∀ y acc, (g y acc).2 = some y ∨ (g y acc).2 = acc.2) (z : β × Option α) :
    ∀ (l : List α) (v : α), (l.foldr g z).2 = some v → v ∈ l ∨ z.2 = some v
  | [], _, h => Or.inr h
  | a :: l, v, h => by
      rw [List.foldr_cons] at h
      rcases hg a (l.foldr g z) with h1 | h1
      · rw [h1] at h; cases h; exact Or.inl List.mem_cons_self
      · rw [h1] at h
        rcases foldr_snd_mem g hg z l v h with h2 | h2
        · exact Or.inl (List.mem_cons_of_mem a h2)
        · exact Or.inr h2

private theorem foldr_one_add_zero {α : Type} :
    ∀ l : List α, l.foldr (fun _ acc => 1 + acc) 0 = l.length
  | [] => rfl
  | _ :: l => by rw [List.foldr_cons, foldr_one_add_zero l, List.length_cons]; omega

theorem ok_listNthOptB_fit (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} {t : Ty ASig} (L : ℕ) (hLf : Fits w (L + 1))
    (xsE : Expr AOps Γ (.list t)) (jE : Expr AOps Γ .nat)
    {Qx : Env Γ → t.denote → Prop} {Bx Bj : ℕ}
    (hx : CtxOK ctx P (.ret xsE) (fun ρ xs => ∀ x ∈ xs, Qx ρ x) Bx)
    (hj : CtxOK ctx P (.ret jE) (fun _ _ => True) Bj) :
    CtxOK ctx P (.ret (listNthOptB L xsE jE))
      (fun ρ o => match o with | none => True | some x => Qx ρ x) (Bx + Bj) := by
  unfold listNthOptB eLet
  refine ok_letE ctx _ _ (ok_pairE ctx _ _ hx hj) (Bb := 0) ?_
  refine ok_noOpE ctx _ rfl fun ρ' hp _ => ?_
  rcases ρ' with _ | ⟨⟨xs, j⟩, ρ⟩; obtain ⟨_, hxs, _⟩ := hp
  have hL0 : Fits w L := lt_of_le_of_lt (Nat.le_succ L) hLf
  have h0 : Fits w 0 := fitsW_of_lt64 ctx.hw64 (by decide)
  have h1 : Fits w 1 := fitsW_of_lt64 ctx.hw64 (by decide)
  refine ⟨?_, ?_⟩
  · simp only [exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ,
      foldr_one_add_zero, true_and, and_true, hL0, h0, h1]
    refine ⟨fun j' x _ => lt_of_le_of_lt ?_ hLf, fun _ _ _ => by split <;> trivial⟩
    have := List.length_take_le L xs; simp only [List.length_drop]; omega
  · split
    · trivial
    · rename_i v heq
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ] at heq
      rcases foldr_snd_mem _ (fun y acc => by dsimp only; split <;> simp) _ _ v heq with h | h
      · exact hxs v (List.mem_of_mem_take h)
      · simp at h

private theorem vf_u64 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (v : (U64 (ℓ := ℓ) (Pt := Pt)).denote) : ValFitsW w (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) v := by
  have h : (aEnc ℓ Pt .u64 v).length = 64 := by
    change (BitCodec.encode v).length = 64; rw [encode_bv_length]
  show Fits w (aEnc ℓ Pt .u64 v).length; rw [h]; exact fitsW_of_lt64 ctx.hw64 (by decide)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sat_u64 (v : (U64 (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) (1, 64) v :=
  ⟨le_rfl, by change (BitCodec.encode v).length ≤ 64; rw [encode_bv_length]⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem len_le_96_of_sat {y : (B (ℓ := ℓ) (Pt := Pt) 32).denote}
    (h : Sat (aEnc ℓ Pt) (B 32) (3, 865) y) : y.length ≤ 96 := by
  have h9 := aEnc_bytes_length ℓ Pt 32 y; have h2 : (aEnc ℓ Pt (.bytes 32) y).length ≤ 865 := h.2
  omega

private theorem ok_eNext (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (e2 : Expr AOps Γ (U64 (ℓ := ℓ) (Pt := Pt))) {Be : ℕ}
    (he : CtxOK ctx P (.ret e2) (fun _ _ => True) Be) :
    CtxOK ctx P (.ret (sessPureOp .u64Add (.pair e2 (sessPureOp (.u64Lit 1#64) .unit))))
      (fun _ v => ValFitsW w (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) v) (Be + 2 ^ 20) :=
  ok_monoB ctx (ok_scalarOp ctx .u64Add rfl _ (ok_pairE ctx _ _ he
    (ok_scalarOp ctx (.u64Lit 1#64) rfl (.unit : Expr _ Γ _) (Qa := fun _ _ => True)
      (Q := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => trivial))
    fun _ _ _ _ => vf_u64 ctx _) (by omega)

abbrev brOutT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt (.prod (U64 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))))
    (B (ℓ := ℓ) (Pt := Pt) 32)

/-! ## §2. Unified Deliver Tracker Certificate (`atomic` + `poly`) -/

/-- Unified deliver tracker AST parameterized by pair-update expression `stUpd`. -/
private def kemTrackDeliver_gen (L : ℕ) {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (jE : Expr AOps Γ .nat)
    (stUpd : Expr AOps
      (brOutT ℓ Pt :: kemSentEntryT ℓ Pt :: .prod (kemTrackT ℓ Pt) (.prod .bool .nat) :: Γ)
      (.prod (B 32) (B 32))) : Expr AOps Γ (kemTrackT ℓ Pt) :=
  .letE (.pair trE (.pair qBE jE))
    (.caseOpt (listNthOptB L (.fst (.snd (.snd (.snd (.fst .v0))))) (.snd (.snd .v0)))
      (.fst .v0)
      (.caseOpt
        (.snd (.snd (sessSpqrKemOp .spqrBraidRecv
          (.pair (.ite (.fst (.snd .v1)) (.snd (.fst (.snd (.snd (.fst .v1)))))
            (.fst (.fst (.snd (.snd (.fst .v1))))))
            (.pair (.fst (.fst .v0)) (b64Take48ToB32E (.snd (.fst .v0))))))))
        (.fst .v1)
        (let eNext := sessPureOp .u64Add (.pair (.fst (.fst .v2)) (sessPureOp (.u64Lit 1#64) .unit))
         let adv := Expr.and
           (Expr.and (sessPureOp .u64Eq (.pair (.fst (.fst .v1)) eNext))
             (sessPureOp (.bytesEq 32 32)
               (.pair (b64Take48ToB32E (.snd (.fst .v1))) (sessPureOp (.bytesLit 32 [0#8]) .unit))))
           (.caseSum (.fst (.snd (.fst .v2))) (.bool false)
             (.caseSum .v0 (.bool false) (.bool true)))
         .pair (.ite adv eNext (.fst (.fst .v2)))
           (.pair (.ite adv (.inl .unit) (.fst (.snd (.fst .v2))))
             (.pair stUpd (.snd (.snd (.snd (.fst .v2)))))))))

private theorem ok_kemTrackDeliver_gen (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (L : ℕ) (hLf : Fits w (L + 1))
    (R : (List (kemSentEntryT ℓ Pt).denote × ((ℕ → ℕ) × (ℕ → ℕ)) ×
      Option (BitVec 512 × BitVec 256)) → Prop)
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (jE : Expr AOps Γ .nat)
    (stUpd : Expr AOps
      (brOutT ℓ Pt :: kemSentEntryT ℓ Pt :: .prod (kemTrackT ℓ Pt) (.prod .bool .nat) :: Γ)
      (.prod (B 32) (B 32)))
    (hStNoOp : exprNoOp stUpd = true)
    (hStEval : ∀ (bo : (brOutT ℓ Pt).denote) (e0 : (kemSentEntryT ℓ Pt).denote)
      (tr : (kemTrackT ℓ Pt).denote) (q : Bool) (j : ℕ) (ρ : Env Γ),
      let ρ3 := Env.cons bo (.cons e0 (.cons (tr, q, j) ρ))
      exprFitsW w (aEnc ℓ Pt) stUpd ρ3 ∧
      stUpd.eval ρ3 = if q then (tr.2.2.1.1, bo.2) else (bo.2, tr.2.2.1.2))
    {Bt Bq Bj : ℕ}
    (ht : CtxOK ctx P (.ret trE) (fun _ t =>
      (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
      (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
      (∀ e ∈ t.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧ R t.2.2.2) Bt)
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jE) (fun _ _ => True) Bj) :
    CtxOK ctx P (.ret (kemTrackDeliver_gen L trE qBE jE stUpd))
      (fun _ t => ValFitsW w (aEnc ℓ Pt) (kemTrackT ℓ Pt) t ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
        (∀ e ∈ t.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧ R t.2.2.2)
      (Bt + Bq + Bj + 2 ^ 35) := by
  unfold kemTrackDeliver_gen
  refine ok_letE ctx _ _ (ok_pairE ctx _ _ ht (ok_pairE ctx _ _ hq hj)) (Bb := 2 ^ 35) ?_ (by omega)
  refine ok_monoB ctx (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (e : (kemSentEntryT ℓ Pt).denote) =>
      (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20)
    (Be := 0 + 0) (Bbody := 2 ^ 34 + 2 ^ 25 + 2 ^ 27)
    (ok_listNthOptB_fit ctx L hLf _ _
      (ok_noOpE ctx _ (B := 0) rfl fun ρ1 hp _ => by
        rcases ρ1 with _ | ⟨⟨tr, q, j⟩, ρ⟩; obtain ⟨_, ⟨_, _, hs, _⟩, _⟩ := hp; exact ⟨trivial, hs⟩)
      (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, trivial⟩))
    (ok_noOpE ctx _ rfl fun ρ1 hp hρ1 => by
      rcases ρ1 with _ | ⟨⟨tr, q, j⟩, ρ⟩; obtain ⟨⟨_, hT, _⟩, _⟩ := hp; exact ⟨trivial, hρ1.1.1, hT⟩)
    ?_) (by omega)
  refine ok_monoB ctx (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (bo : (brOutT ℓ Pt).denote) =>
      Sat (aEnc ℓ Pt) (brOutT ℓ Pt) (capShp ℓ Pt (2 ^ 20) (brOutT ℓ Pt)) bo)
    (Be := 2 ^ 25 + 2 ^ 34) (Bbody := 2 ^ 27) ?_ ?_ ?_) (by omega)
  · refine ok_sndE ctx _ (ok_sndE ctx _ ?_)
    refine ok_postQ ctx (ok_op_sat ctx (.inr .spqrBraidRecv) (.spqr .spqrBraidRecv)
      (fun h => nomatch h) rfl rfl ((2 ^ 20 / 9 + 1, 2 ^ 20), ((1, 64), (3, 865))) _
      (Ba := 2 ^ 25) (Bq := 2 ^ 34) ?_ ?_ (fun _ _ _ _ hsat => hsat)) ?_ le_rfl
    · refine ok_monoB ctx (ok_postQ ctx (ok_pairE ctx _ _
        (ok_iteE ctx _ _ _ (Bb := 0)
          (Q := fun _ x => Sat (aEnc ℓ Pt) (B 32) (2 ^ 20 / 9 + 1, 2 ^ 20) x)
          (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, trivial⟩)
          (ok_noOpE ctx _ (B := 0) rfl fun ρ2 hp _ => by
            rcases ρ2 with _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩; obtain ⟨⟨_, ⟨_, ha2, _⟩, _⟩, _⟩ := hp
            exact ⟨trivial, sat_capShp_of_encode_le (C := 2 ^ 20) ctx.hPt768 (B 32) trivial rfl _ ha2⟩)
          (ok_noOpE ctx _ rfl fun ρ2 hp _ => by
            rcases ρ2 with _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩; obtain ⟨⟨_, ⟨ha1, _⟩, _⟩, _⟩ := hp
            exact ⟨trivial, sat_capShp_of_encode_le (C := 2 ^ 20) ctx.hPt768 (B 32) trivial rfl _ ha1⟩))
        (ok_pairE ctx _ _ (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, sat_u64 _⟩)
          (ok_b64Take48 ctx _ (ok_noOpE ctx _ (B := 0) rfl fun ρ2 hp _ => by
            rcases ρ2 with _ | ⟨_, ρ⟩; exact ⟨trivial, hp.2⟩))))
        (fun _ _ _ h => h) le_rfl) (by omega)
    · dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
        ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst,
        shpEncCap, B, U64]; omega
    · intro _ y _ hsat; rcases y with ⟨_, _, _ | x⟩; exact trivial; exact hsat.2.2
  · exact ok_noOpE ctx _ rfl fun ρ2 hp hρ2 => by
      rcases ρ2 with _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩; obtain ⟨⟨⟨_, hT, _⟩, _⟩, _⟩ := hp
      exact ⟨trivial, hρ2.2.1.1, hT⟩
  · refine ok_monoB ctx (ok_postQ ctx (ok_pairE ctx _ _
      (ok_iteE ctx _ _ _ (Bb := 2 ^ 25)
        (Q := fun _ v => ValFitsW w (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) v) ?adv
        (ok_eNext ctx _ (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, trivial⟩))
        (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, vf_u64 ctx _⟩))
      (ok_pairE ctx _ _
        (ok_iteE ctx _ _ _ (Bb := 2 ^ 25)
          (Q := fun _ v => ValFitsW w (aEnc ℓ Pt) (kemCoinsT ℓ Pt) v) ?adv
          (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, trivial⟩)
          (ok_noOpE ctx _ rfl fun ρ3 _ hρ3 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩⟩; exact ⟨trivial, hρ3.2.2.1.1.2.1⟩))
        (ok_noOpE ctx _ (B := 0) (by simp only [exprNoOp, hStNoOp]; rfl)
          (Q := fun _ v => ∀ (e : (U64 (ℓ := ℓ) (Pt := Pt)).denote) (c : (kemCoinsT ℓ Pt).denote),
            ValFitsW w (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) e →
            ValFitsW w (aEnc ℓ Pt) (kemCoinsT ℓ Pt) c →
            ValFitsW w (aEnc ℓ Pt) (kemTrackT ℓ Pt) (e, c, v) ∧
            (aEnc ℓ Pt (.bytes 32) v.1.1).length ≤ 2 ^ 20 ∧
            (aEnc ℓ Pt (.bytes 32) v.1.2).length ≤ 2 ^ 20 ∧
            (∀ e' ∈ v.2.1, (aEnc ℓ Pt (.bytes 64) e'.1.2).length ≤ 2 ^ 20) ∧ R v.2)
          fun ρ3 hp hρ3 => by
            rcases ρ3 with _ | ⟨⟨oc, nv⟩, _ | ⟨e0, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩⟩
            obtain ⟨⟨⟨_, ⟨ha1, ha2, hsent, hR⟩, _⟩, _⟩, ⟨_, _, hnv⟩⟩ := hp
            obtain ⟨_, _, ⟨hva1, hva2⟩, hvr⟩ := hρ3.2.2.1.1
            have hvn : ValFitsW w (aEnc ℓ Pt) (B 32) nv :=
              lt_of_le_of_lt hnv (fitsW_of_lt64 ctx.hw64 (by decide : (2 : ℕ) ^ 20 < 2 ^ 64))
            obtain ⟨hSF, hSE⟩ := hStEval (oc, nv) e0 tr q j ρ
            refine ⟨⟨hSF, trivial⟩, fun e c he hc => ?_⟩
            change ValFitsW w (aEnc ℓ Pt) (kemTrackT ℓ Pt)
                (e, c, stUpd.eval (.cons (oc, nv) (.cons e0 (.cons (tr, q, j) ρ))), tr.2.2.2) ∧
              (aEnc ℓ Pt (.bytes 32) (stUpd.eval (.cons (oc, nv) (.cons e0 (.cons (tr, q, j) ρ)))).1).length ≤ 2 ^ 20 ∧
              (aEnc ℓ Pt (.bytes 32) (stUpd.eval (.cons (oc, nv) (.cons e0 (.cons (tr, q, j) ρ)))).2).length ≤ 2 ^ 20 ∧ _
            rw [hSE]; cases q
            · simp only [Bool.false_eq_true, ite_false]
              exact ⟨⟨he, hc, ⟨hvn, hva2⟩, hvr⟩, hnv, ha2, hsent, hR⟩
            · simp only [ite_true]
              exact ⟨⟨he, hc, ⟨hva1, hvn⟩, hvr⟩, ha1, hnv, hsent, hR⟩)))
      (fun _ y _ h => h.2.2 y.1 y.2.1 h.1 h.2.1) le_rfl) (by omega)
    case adv =>
      refine ok_monoB ctx (ok_andE ctx _ _ (ctx.qFree_of_pure _ rfl rfl) (ctx.qFree_of_pure _ rfl rfl)
        (Qa := fun _ _ => True) (Qb := fun _ _ => True)
        (ok_andE ctx _ _ (ctx.qFree_of_pure _ rfl rfl) (ctx.qFree_of_pure _ rfl rfl)
          (Qa := fun _ _ => True) (Qb := fun _ _ => True)
          (ok_scalarOp ctx .u64Eq rfl _ (Q := fun _ _ => True) (ok_pairE ctx _ _
            (ok_noOpE ctx _ (B := 0) (Q := fun _ _ => True) rfl fun _ _ _ => ⟨trivial, trivial⟩)
            (ok_eNext ctx _ (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, trivial⟩)))
            fun _ _ _ _ => trivial)
          (ok_bytesEq32 ctx _ (ok_postQ ctx (ok_pairE ctx _ _
            (ok_b64Take48 ctx _ (ok_noOpE ctx _ (B := 0) rfl fun ρ3 hp _ => by
              rcases ρ3 with _ | ⟨_, _ | ⟨_, ρ⟩⟩; exact ⟨trivial, hp.1.2⟩))
            (ok_scalarOp ctx (.bytesLit 32 [0#8]) rfl (.unit : Expr _ _ _) (Qa := fun _ _ => True)
              (Q := fun _ v => v.length ≤ 96) (ok_unitE ctx)
              fun _ _ _ _ => by simp [AtomicPureOp.eval]))
            (fun _ _ _ h => ⟨len_le_96_of_sat h.1, h.2⟩) le_rfl))
          fun _ _ _ _ _ _ => trivial)
        (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ =>
          ⟨⟨trivial, by split <;> [exact trivial; (exact ⟨trivial, by split <;> trivial⟩)]⟩, trivial⟩)
        fun _ _ _ _ _ _ => trivial) (by omega)

theorem ok_kemTrackDeliver_core (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (L : ℕ) (hLf : Fits w (L + 1))
    (R : (List (kemSentEntryT ℓ Pt).denote × ((ℕ → ℕ) × (ℕ → ℕ)) ×
      Option (BitVec 512 × BitVec 256)) → Prop)
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (jE : Expr AOps Γ .nat)
    {Bt Bq Bj : ℕ}
    (ht : CtxOK ctx P (.ret trE) (fun _ t =>
      (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
      (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
      (∀ e ∈ t.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧ R t.2.2.2) Bt)
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jE) (fun _ _ => True) Bj) :
    CtxOK ctx P (.ret (kemTrackDeliverAtomicE L trE qBE jE))
      (fun _ t => ValFitsW w (aEnc ℓ Pt) (kemTrackT ℓ Pt) t ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
        (∀ e ∈ t.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧ R t.2.2.2)
      (Bt + Bq + Bj + 2 ^ 35) := by
  unfold kemTrackDeliverAtomicE
  exact ok_kemTrackDeliver_gen ctx L hLf R trE qBE jE
    (.pair (.ite (.fst (.snd .v2)) (.fst (.fst (.snd (.snd (.fst .v2))))) (.snd .v0))
      (.ite (.fst (.snd .v2)) (.snd .v0) (.snd (.fst (.snd (.snd (.fst .v2)))))))
    rfl (fun _ _ _ q _ _ => ⟨⟨⟨trivial, by cases q <;> trivial⟩, ⟨trivial, by cases q <;> trivial⟩⟩,
      by cases q <;> rfl⟩)
    ht hq hj

theorem ok_stepKemFailDeliverPolyE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (L N : ℕ) (hL : L < 2 ^ 40)
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (jE : Expr AOps Γ .nat)
    {Bt Bq Bj : ℕ}
    (ht : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt)
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jE) (fun _ _ => True) Bj) :
    CtxOK ctx P (.ret (stepKemFailDeliverE sEmb L trE qBE jE))
      (fun _ t => E0KemTrFit ℓ w Pt N t) (Bt + Bq + Bj + 2 ^ 35) := by
  unfold stepKemFailDeliverE sessionEmbed trE_sentB trE_st trE_e trE_c
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet
  exact ok_postQ ctx
    (ok_kemTrackDeliver_gen ctx L (fitsW_of_lt64 ctx.hw64 (by omega))
      (fun r => r.1.length ≤ N ∧ (∀ i, r.2.1.1 i ≤ N) ∧ (∀ i, r.2.1.2 i ≤ N)) trE qBE jE
      (pSet (.fst (.snd (.snd (.fst .v2)))) (.fst (.snd .v2)) (.snd .v0))
      rfl (fun _ _ _ q _ _ => ⟨⟨⟨trivial, trivial, trivial⟩,
        ⟨trivial, by cases q <;> trivial⟩, ⟨trivial, by cases q <;> trivial⟩⟩,
        by cases q <;> rfl⟩)
      (ok_postQ ctx ht (fun _ _ _ ⟨_, hlen, ha1, ha2, hsent, htA, htB⟩ =>
        ⟨ha1, ha2, hsent, hlen, htA, htB⟩) le_rfl) hq hj)
    (fun _ _ _ ⟨hvt, ha1, ha2, hsent, hlen, htA, htB⟩ => ⟨hvt, hlen, ha1, ha2, hsent, htA, htB⟩)
    le_rfl

/-- Shared `kemOnDeliverPost` wrapper parameterized by inner deliver expression `(delivE, hDeliv)`. -/
private theorem ok_kemOnDeliverPost_gen (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (N : ℕ)
    (qBE : Expr AOps Γ .bool) (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ (kemTrackT ℓ Pt))
    {Bq Bj Br Bt : ℕ}
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jOptE) (fun _ _ => True) Bj)
    (hr : CtxOK ctx P (.ret rrOptE) (fun _ _ => True) Br)
    (ht : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt)
    (delivE : ∀ {Δ : List (Ty ASig)}, Expr AOps Δ (kemTrackT ℓ Pt) → Expr AOps Δ .bool →
      Expr AOps Δ .nat → Expr AOps Δ (kemTrackT ℓ Pt))
    (hDeliv : ∀ {Δ : List (Ty ASig)} {P' : Env Δ → Prop}
      (tE : Expr AOps Δ (kemTrackT ℓ Pt)) (bE : Expr AOps Δ .bool) (jE : Expr AOps Δ .nat),
      CtxOK ctx P' (.ret tE) (fun _ t => E0KemTrFit ℓ w Pt N t) 0 →
      CtxOK ctx P' (.ret bE) (fun _ _ => True) 0 → CtxOK ctx P' (.ret jE) (fun _ _ => True) 0 →
      CtxOK ctx P' (.ret (delivE tE bE jE)) (fun _ t => E0KemTrFit ℓ w Pt N t) (0 + 0 + 0 + 2 ^ 35)) :
    CtxOK ctx P
      (.ret (.letE (.pair qBE (.pair jOptE (.pair rrOptE trE)))
        (.caseOpt (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
          (.caseSum .v0 (.snd (.snd (.snd .v2)))
            (.caseOpt (.fst (.snd .v2)) (.snd (.snd (.snd .v2)))
              (delivE (.snd (.snd (.snd .v3))) (.fst .v3) .v0))))))
      (fun _ t => E0KemTrFit ℓ w Pt N t) (Bq + Bj + Br + Bt + e0KemDlB) := by
  refine ok_letE ctx _ _ (ok_pairE ctx _ _ hq (ok_pairE ctx _ _ hj (ok_pairE ctx _ _ hr ht)))
    (Qu := fun _ t => E0KemTrFit ℓ w Pt N t) (Bb := 0 + 2 ^ 35) ?_ (by unfold e0KemDlB; omega)
  refine ok_caseOptE ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
    (Q := fun _ t => E0KemTrFit ℓ w Pt N t) (Be := 0) (Bbody := 2 ^ 35)
    (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => by split <;> trivial)
    (ok_trivE ctx _ rfl fun ρ' hp _ => by rcases ρ' with _ | ⟨⟨_, _, _, _⟩, _⟩; exact hp.1.2.2.2.2) ?_
  refine ok_monoB ctx (B := 0 + 2 ^ 35) (ok_caseSumE ctx _ _ _ (Qa := fun _ _ => True)
    (Qb := fun _ _ => True) (Q := fun _ t => E0KemTrFit ℓ w Pt N t) (Be := 0) (Bbody := 2 ^ 35)
    (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => by split <;> trivial)
    (ok_trivE ctx _ rfl fun ρ' hp _ => by
      rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩
      obtain ⟨⟨⟨_, _, _, _, hft⟩, _⟩, _⟩ := hp; exact hft) ?_) le_rfl
  refine ok_monoB ctx (B := 0 + 2 ^ 35) (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ _ => True) (Q := fun _ t => E0KemTrFit ℓ w Pt N t) (Be := 0) (Bbody := 2 ^ 35)
    (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => by split <;> trivial)
    (ok_trivE ctx _ rfl fun ρ' hp _ => by
      rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩
      obtain ⟨⟨⟨⟨_, _, _, _, hft⟩, _⟩, _⟩, _⟩ := hp; exact hft)
    (ok_monoB ctx (hDeliv _ _ _
      (ok_trivE ctx _ rfl fun ρ' hp _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩⟩
        obtain ⟨⟨⟨⟨_, _, _, _, hft⟩, _⟩, _⟩, _⟩ := hp; exact hft)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial) (ok_trivE ctx _ rfl fun _ _ _ => trivial))
      (by omega))) le_rfl

theorem ok_kemOnDeliverPost (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (L N : ℕ) (hL : L < 2 ^ 40)
    (qBE : Expr AOps Γ .bool) (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) {Bq Bj Br Bt : ℕ}
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jOptE) (fun _ _ => True) Bj)
    (hr : CtxOK ctx P (.ret rrOptE) (fun _ _ => True) Br)
    (ht : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt) :
    CtxOK ctx P (.ret (kemOnDeliverPostAtomicE L qBE jOptE rrOptE trE))
      (fun _ t => E0KemTrFit ℓ w Pt N t) (Bq + Bj + Br + Bt + e0KemDlB) :=
  ok_kemOnDeliverPost_gen ctx N qBE jOptE rrOptE trE hq hj hr ht
    (fun tE bE jE => kemTrackDeliverAtomicE L tE bE jE)
    (fun tE bE jE ht' hb' hj' => ok_postQ ctx
      (ok_kemTrackDeliver_core ctx L (fitsW_of_lt64 ctx.hw64 (by omega))
        (fun r => r.1.length ≤ N ∧ (∀ i, r.2.1.1 i ≤ N) ∧ (∀ i, r.2.1.2 i ≤ N)) tE bE jE
        (ok_postQ ctx ht' (fun _ _ _ ⟨_, hlen, ha1, ha2, hsent, htA, htB⟩ =>
          ⟨ha1, ha2, hsent, hlen, htA, htB⟩) le_rfl) hb' hj')
      (fun _ _ _ ⟨hvt, ha1, ha2, hsent, hlen, htA, htB⟩ =>
        ⟨hvt, hlen, ha1, ha2, hsent, htA, htB⟩) le_rfl)

theorem e0_kemOnDeliverPost (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    E0KemDeliverPostSpec ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam :=
  fun L N {_} {_} qBE jOptE rrOptE trE {_ _ _ _} hL _ hq hj hr ht =>
    ok_kemOnDeliverPost _ L N hL qBE jOptE rrOptE trE hq hj hr ht

theorem ok_kemOnDeliverPostPolyE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (L N : ℕ) (hL : L < 2 ^ 40)
    (qBE : Expr AOps Γ .bool) (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) {Bq Bj Br Bt : ℕ}
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jOptE) (fun _ _ => True) Bj)
    (hr : CtxOK ctx P (.ret rrOptE) (fun _ _ => True) Br)
    (ht : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt) :
    CtxOK ctx P (.ret (kemOnDeliverPostE sEmb L qBE jOptE rrOptE trE))
      (fun _ t => E0KemTrFit ℓ w Pt N t) (Bq + Bj + Br + Bt + e0KemDlB) :=
  ok_kemOnDeliverPost_gen ctx N qBE jOptE rrOptE trE hq hj hr ht
    (fun tE bE jE => stepKemFailDeliverE sEmb L tE bE jE)
    (fun tE bE jE ht' hb' hj' => ok_stepKemFailDeliverPolyE ctx L N hL tE bE jE ht' hb' hj')

/-! ## §3. Unified Honest-Wire Reverse Scan (`#25`, `#26`, and `#27`) -/

private theorem foldr_inv_suffix' {α β : Type} {Qx : α → Prop} {Inv : ℕ → β → Prop} {K_cap : ℕ}
    (f : α → β → β) (z : β) (hz : Inv 0 z)
    (hstep : ∀ m < K_cap, ∀ x, Qx x → ∀ acc, Inv m acc → Inv (m + 1) (f x acc)) :
    ∀ ys : List α, ys.length ≤ K_cap → (∀ u ∈ ys, Qx u) → Inv ys.length (ys.foldr f z)
  | [], _, _ => hz
  | y :: ys, hlen, hqx =>
      hstep ys.length (by simp only [List.length_cons] at hlen; omega) y (hqx y List.mem_cons_self) _
        (foldr_inv_suffix' f z hz hstep ys (by simp only [List.length_cons] at hlen; omega)
          fun u hu => hqx u (List.mem_cons_of_mem y hu))

private theorem foldrX_le_mem {α β : Type} (f : α → β → β) {g : α → β → ℕ}
    (Qx : α → Prop) (Bf : ℕ) (hg : ∀ x, Qx x → ∀ acc, g x acc ≤ Bf) :
    ∀ (ys : List α) (z : β), (∀ u ∈ ys, Qx u) →
      Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX f g ys z ≤ ys.length * Bf
  | [], _, _ => Nat.zero_le _
  | y :: ys, z, hqx => by
      simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX, List.length_cons, Nat.succ_mul]
      have h1 := hg y (hqx y List.mem_cons_self) (ys.foldr f z)
      have h2 := foldrX_le_mem f Qx Bf hg ys z fun u hu => hqx u (List.mem_cons_of_mem y hu)
      omega

theorem fw_foldrB_mem (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {a u : Ty ASig} (K_cap : ℕ) (hK : K_cap < 2 ^ 64)
    (l : Expr AOps Γ (.list a)) (z : Expr AOps Γ u) (fn : Expr AOps (a :: u :: Γ) u)
    (ρ : Env Γ) (Qx : a.denote → Prop) (Inv : ℕ → u.denote → Prop) {Bl Bz Bf : ℕ}
    (hl : exprFitsW w (aEnc ℓ Pt) l ρ ∧ exprWork ctx.W.f l ρ ≤ Bl ∧
      ∀ x ∈ (l.eval ρ).take K_cap, Qx x)
    (hz : exprFitsW w (aEnc ℓ Pt) z ρ ∧ exprWork ctx.W.f z ρ ≤ Bz ∧ Inv 0 (z.eval ρ))
    (hfn_work : ∀ x, Qx x → ∀ acc, exprWork ctx.W.f fn (.cons x (.cons acc ρ)) ≤ Bf)
    (hfn_step : ∀ m < K_cap, ∀ x, Qx x → ∀ acc, Inv m acc →
      exprFitsW w (aEnc ℓ Pt) fn (.cons x (.cons acc ρ)) ∧
      Inv (m + 1) (fn.eval (.cons x (.cons acc ρ)))) :
    exprFitsW w (aEnc ℓ Pt) (.foldrB K_cap l z fn) ρ ∧
      exprWork ctx.W.f (.foldrB K_cap l z fn) ρ ≤ Bl + Bz + K_cap * Bf ∧
      Inv ((l.eval ρ).take K_cap).length ((Expr.foldrB K_cap l z fn).eval ρ) := by
  have hKFit := fitsW_of_lt64 ctx.hw64 hK
  let ys := (l.eval ρ).take K_cap
  have hys_len : ys.length ≤ K_cap := List.length_take_le K_cap _
  refine ⟨⟨hKFit, hl.1, hz.1, fun j x hj => ?_⟩, ?_, ?_⟩
  · have hj_lt : j < ys.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj; cases hj
    have hdrop_len : (ys.drop (j + 1)).length < K_cap := by rw [List.length_drop]; omega
    have hacc_inv := foldr_inv_suffix' (fun y acc => fn.eval (.cons y (.cons acc ρ))) (z.eval ρ)
      hz.2.2 (fun m hm y hy acc hacc => (hfn_step m hm y hy acc hacc).2) (ys.drop (j + 1))
      (Nat.le_of_lt hdrop_len) (fun u hu => hl.2.2 u (List.mem_of_mem_drop hu))
    exact (hfn_step _ hdrop_len x (hl.2.2 x (List.mem_of_getElem? hj)) _ hacc_inv).1
  · dsimp only [exprWork]
    exact Nat.add_le_add (Nat.add_le_add hl.2.1 hz.2.1)
      ((foldrX_le_mem _ Qx Bf hfn_work ys (z.eval ρ) hl.2.2).trans (Nat.mul_le_mul_right Bf hys_len))
  · exact foldr_inv_suffix' _ (z.eval ρ) hz.2.2
      (fun m hm y hy acc hacc => (hfn_step m hm y hy acc hacc).2) ys hys_len hl.2.2

abbrev e0FindStepB (ℓ : ℕ) : ℕ := DynSpkRegimeEpoch0Kit.e0FindStepB ℓ

private theorem e0_bytesEq32_wf (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (x : ((AOps).dom (.inl (.inl (.inl (.inl (.bytesEq 32 32)))))).denote)
    (hx : (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ) :
    ctx.W.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) x ≤ e0FindStepB ℓ := by
  have h := ctx.wf_le_nonPtEq (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (by intro h; nomatch h) x
  have hc : (AOps).cost (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) = 64 := rfl
  have hs : sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) x =
      min x.1.length x.2.length / w + 1 := rfl
  rw [hc, hs] at h
  have hl := aEnc_bytes_length ℓ Pt 32 x.1
  have h1 : min x.1.length x.2.length / w ≤ x.1.length := (Nat.div_le_self _ _).trans (min_le_left _ _)
  have hlen : x.1.length ≤ e0Blob ℓ := by
    generalize (aEnc ℓ Pt (.bytes 32) x.1).length = A at hl hx; generalize x.1.length = L at hl ⊢; omega
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1600 (Nat.succ_le_succ (h1.trans hlen))) _)

private theorem e0_bytesEq32_ioFit (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) {n : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (x : ((AOps).dom (.inl (.inl (.inl (.inl (.bytesEq 32 32)))))).denote)
    (hx1 : (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ)
    (hx2 : (aEnc ℓ Pt (.bytes 32) x.2).length ≤ n) :
    Fits w (opFitsK * w * ((AOps).ioW (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) x + 1)) := by
  have hw := ctx.hw64; have hw192 := ctx.hw192
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hl1 := aEnc_bytes_length ℓ Pt 32 x.1; have hl2 := aEnc_bytes_length ℓ Pt 32 x.2
  have hio : (AOps).ioW (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) x =
      1 + ((x.1.length + 31) / 32 + 1) + ((x.2.length + 31) / 32 + 1) + 1 := rfl
  rw [hio]
  generalize (aEnc ℓ Pt (.bytes 32) x.1).length = A1 at hl1 hx1
  generalize (aEnc ℓ Pt (.bytes 32) x.2).length = A2 at hl2 hx2
  generalize x.1.length = L1 at hl1 ⊢; generalize x.2.length = L2 at hl2 ⊢
  have hb : 32 * (1 + ((L1 + 31) / 32 + 1) + ((L2 + 31) / 32 + 1) + 1 + 1) ≤ n + 10 ^ 8 := by
    dsimp only [e0Blob] at hx1; omega
  generalize 1 + ((L1 + 31) / 32 + 1) + ((L2 + 31) / 32 + 1) + 1 = io at hb ⊢
  have hm : 32 * (16 * w * (io + 1)) ≤ 16 * w * (n + 2 ^ 20) + 2 ^ 39 := by
    nlinarith [Nat.mul_le_mul_left (16 * w) hb]
  show 16 * w * (io + 1) < 2 ^ w; have hY : 16 * w * (n + 2 ^ 20) < 2 ^ w := hnW
  generalize 16 * w * (io + 1) = X at hm ⊢; generalize 16 * w * (n + 2 ^ 20) = Y at hm hY
  generalize 2 ^ w = P at hY h2pow ⊢; omega

private theorem ite_tt {c : Prop} [Decidable c] : if c then True else True := by split <;> trivial
private theorem ite_some_lt {c : Prop} [Decidable c] {m j : ℕ}
    (h : (if c then some m else none) = some j) : j < m + 1 := by split at h <;> [cases h; cases h]; omega

/-- Unified reverse-scan certificate for `HaltedSpkLeakProgSub.findRevHonestWiresIdxE`
(definitionally equal to `HaltedUniformEpoch0Init.findRevHonestWiresIdxE`, covering `#26` & `#27`). -/
theorem fw_findRevHonestWiresIdx_poly (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {q n : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool))) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) (ρ : Env Γ) {Bl Bq Bw : ℕ}
    (hl : exprFitsW w (aEnc ℓ Pt) wiresE ρ ∧ exprWork ctx.W.f wiresE ρ ≤ Bl ∧
      ∀ x ∈ wiresE.eval ρ, (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ)
    (hqB : exprFitsW w (aEnc ℓ Pt) qBE ρ ∧ exprWork ctx.W.f qBE ρ ≤ Bq)
    (hwE : exprFitsW w (aEnc ℓ Pt) wE ρ ∧ exprWork ctx.W.f wE ρ ≤ Bw ∧
      (aEnc ℓ Pt (.bytes 32) (wE.eval ρ)).length ≤ n) :
    exprFitsW w (aEnc ℓ Pt)
      (Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub.findRevHonestWiresIdxE
        C K Dh encPt encT decT lam q wiresE qBE wE) ρ ∧
    exprWork ctx.W.f
      (Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub.findRevHonestWiresIdxE
        C K Dh encPt encT decT lam q wiresE qBE wE) ρ ≤ Bl + (Bq + Bw) + q * e0FindStepB ℓ ∧
    ∀ j, (Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub.findRevHonestWiresIdxE
        C K Dh encPt encT decT lam q wiresE qBE wE).eval ρ = some j → j < q := by
  have hw := ctx.hw64; obtain ⟨hlF, hlW, hlQ⟩ := hl
  let tupT : Ty ASig := .prod (.list (.prod (B 32) .bool)) (.prod .bool (B 32))
  let bodyE : Expr AOps (.prod (B 32) .bool :: .prod (.opt .nat) .nat :: tupT :: Γ) (.prod (.opt .nat) .nat) :=
    .pair (.caseOpt (.fst .v1) (.ite (.and (sessPureOp (.bytesEq 32 32) (.pair (.fst .v0) (.snd (.snd .v2))))
        (boolEq (.snd .v0) (otherE (.fst (.snd .v2))))) (.some (.snd .v1)) .none) (.some .v0))
      (.add (.snd .v1) (.nat 1))
  change exprFitsW w (aEnc ℓ Pt) (.letE (.pair wiresE (.pair qBE wE))
    (.fst (.foldrB q (.fst .v0) (.pair .none (.nat 0)) bodyE))) ρ ∧ _
  let tup : tupT.denote := (wiresE.eval ρ, (qBE.eval ρ, wE.eval ρ))
  have H := fw_foldrB_mem ctx (a := .prod (B 32) .bool) (u := .prod (.opt .nat) .nat)
    q (by omega) (.fst .v0) (.pair .none (.nat 0)) bodyE (.cons (t := tupT) tup ρ)
    (fun x => (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ)
    (fun m (acc : Option ℕ × ℕ) => acc.2 = m ∧ ∀ j, acc.1 = some j → j < m)
    (Bl := 0) (Bz := 0) (Bf := e0FindStepB ℓ)
    ⟨trivial, le_rfl, fun x hx => hlQ x (List.mem_of_mem_take hx)⟩
    ⟨⟨trivial, fitsW_of_lt64 hw (by decide)⟩, le_rfl, rfl, fun _ hj => nomatch hj⟩
    (fun x hx ⟨o, m⟩ => by
      rcases o with _ | j
      · simp only [bodyE, exprWork, Expr.eval, Option.elim, Expr.v0, Expr.v1, Expr.v2, env_get_zero,
          env_get_succ, boolEq, otherE, Nat.zero_add, Nat.add_zero, max_self]
        exact e0_bytesEq32_wf ctx _ hx
      · simp only [bodyE, exprWork, Expr.eval, Option.elim, Expr.v0, Expr.v1, Expr.v2, env_get_zero,
          env_get_succ]; omega)
    (fun k hk x hx ⟨o, m⟩ ⟨hm, ho⟩ => by
      dsimp only at hm ho; subst hm; rcases o with _ | j
      · refine ⟨?_, rfl, fun j hj => ?_⟩
        · simp only [bodyE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ,
            boolEq, otherE]
          refine ⟨⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial,
            e0_bytesEq32_ioFit ctx hℓ hnW _ hx hwE.2.2⟩, ?_⟩, ?_⟩,
            trivial, fitsW_of_lt64 hw (by decide), fitsW_of_lt64 hw (by omega)⟩
          all_goals (try simp only [true_and])
          all_goals exact ite_tt
        · simp only [bodyE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ] at hj
          exact ite_some_lt hj
      · refine ⟨by simp only [bodyE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, env_get_zero,
            env_get_succ]; exact ⟨⟨trivial, trivial⟩, trivial, fitsW_of_lt64 hw (by decide),
            fitsW_of_lt64 hw (by omega)⟩, rfl, fun j' hj' => ?_⟩
        simp only [bodyE, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ,
          Option.some.injEq] at hj'
        cases hj'; exact Nat.lt_succ_of_lt (ho _ rfl))
  refine ⟨⟨⟨hlF, hqB.1, hwE.1⟩, H.1⟩, ?_, fun j hj =>
    lt_of_lt_of_le (H.2.2.2 j hj) (List.length_take_le _ _)⟩
  exact Nat.add_le_add (Nat.add_le_add hlW (Nat.add_le_add hqB.2 hwE.2.1)) (H.2.1.trans (by omega))

/-- Reverse-scan certificate for `HaltedEpoch0Step.findRevHonestWiresIdxE` (`#25`, `(ℕ × Option ℕ)`). -/
theorem fw_findRevHonestWiresIdx_e0 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {q n : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool))) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) (ρ : Env Γ) {Bl Bq Bw : ℕ}
    (hl : exprFitsW w (aEnc ℓ Pt) (renExpr Var.succ wiresE)
        (Env.cons (t := .prod .bool (B 32)) (qBE.eval ρ, wE.eval ρ) ρ) ∧
      exprWork ctx.W.f (renExpr Var.succ wiresE)
        (Env.cons (t := .prod .bool (B 32)) (qBE.eval ρ, wE.eval ρ) ρ) ≤ Bl ∧
      ∀ x ∈ (renExpr Var.succ wiresE).eval
        (Env.cons (t := .prod .bool (B 32)) (qBE.eval ρ, wE.eval ρ) ρ),
        (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ)
    (hqB : exprFitsW w (aEnc ℓ Pt) qBE ρ ∧ exprWork ctx.W.f qBE ρ ≤ Bq)
    (hwE : exprFitsW w (aEnc ℓ Pt) wE ρ ∧ exprWork ctx.W.f wE ρ ≤ Bw ∧
      (aEnc ℓ Pt (.bytes 32) (wE.eval ρ)).length ≤ n) :
    exprFitsW w (aEnc ℓ Pt)
      (Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step.findRevHonestWiresIdxE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        q wiresE qBE wE) ρ ∧
    exprWork ctx.W.f
      (Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step.findRevHonestWiresIdxE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        q wiresE qBE wE) ρ ≤ Bq + Bw + Bl + q * e0FindStepB ℓ ∧
    ∀ j, (Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step.findRevHonestWiresIdxE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        q wiresE qBE wE).eval ρ = some j → j < q := by
  have hw := ctx.hw64; obtain ⟨hlF, hlW, hlQ⟩ := hl
  let bodyE : Expr AOps (.prod (B 32) .bool :: .prod .nat (.opt .nat) :: .prod .bool (B 32) :: Γ)
      (.prod .nat (.opt .nat)) :=
    .pair (.add (.fst .v1) (.nat 1))
      (.caseOpt (.snd .v1)
        (.ite (.and (sessPureOp (.bytesEq 32 32) (.pair (.fst .v0) (.snd .v2)))
          (boolEq (.snd .v0) (otherE (.fst .v2)))) (.some (.fst .v1)) .none)
        (.some .v0))
  change exprFitsW w (aEnc ℓ Pt) (.letE (.pair qBE wE)
    (.snd (.foldrB q (renExpr Var.succ wiresE) (.pair (.nat 0) .none) bodyE))) ρ ∧ _
  have H := fw_foldrB_mem ctx (a := .prod (B 32) .bool) (u := .prod .nat (.opt .nat))
    q (by omega) (renExpr Var.succ wiresE) (.pair (.nat 0) .none) bodyE
    (Env.cons (t := .prod .bool (B 32)) (qBE.eval ρ, wE.eval ρ) ρ)
    (fun x => (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ)
    (fun m (acc : ℕ × Option ℕ) => acc.1 = m ∧ ∀ j, acc.2 = some j → j < m)
    (Bl := Bl) (Bz := 0) (Bf := e0FindStepB ℓ)
    ⟨hlF, hlW, fun x hx => hlQ x (List.mem_of_mem_take hx)⟩
    ⟨⟨fitsW_of_lt64 hw (by decide), trivial⟩, le_rfl, rfl, fun _ hj => nomatch hj⟩
    (fun x hx ⟨m, o⟩ => by
      rcases o with _ | j
      · simp only [bodyE, exprWork, Expr.eval, Option.elim, Expr.v0, Expr.v1, Expr.v2, env_get_zero,
          env_get_succ, boolEq, otherE, Nat.zero_add, Nat.add_zero, max_self]
        exact e0_bytesEq32_wf ctx _ hx
      · simp only [bodyE, exprWork, Expr.eval, Option.elim, Expr.v0, Expr.v1, env_get_zero,
          env_get_succ]; omega)
    (fun k hk x hx ⟨m, o⟩ ⟨hm, ho⟩ => by
      dsimp only at hm ho; subst hm; rcases o with _ | j
      · refine ⟨?_, rfl, fun j hj => ?_⟩
        · simp only [bodyE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ,
            boolEq, otherE]
          refine ⟨⟨trivial, fitsW_of_lt64 hw (by decide), fitsW_of_lt64 hw (by omega)⟩,
            trivial, ⟨⟨⟨trivial, trivial⟩, trivial,
              e0_bytesEq32_ioFit ctx hℓ hnW _ hx hwE.2.2⟩, ?_⟩, ?_⟩
          all_goals (try simp only [true_and])
          all_goals exact ite_tt
        · simp only [bodyE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ] at hj
          exact ite_some_lt hj
      · refine ⟨by simp only [bodyE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, env_get_zero,
            env_get_succ]; exact ⟨⟨trivial, fitsW_of_lt64 hw (by decide),
            fitsW_of_lt64 hw (by omega)⟩, trivial, trivial⟩, rfl, fun j' hj' => ?_⟩
        simp only [bodyE, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ,
          Option.some.injEq] at hj'
        cases hj'; exact Nat.lt_succ_of_lt (ho _ rfl))
  refine ⟨⟨⟨hqB.1, hwE.1⟩, H.1⟩, ?_, fun j hj =>
    lt_of_lt_of_le (H.2.2.2 j hj) (List.length_take_le _ _)⟩
  have h2 := H.2.1; have := hqB.2; have := hwE.2.1
  change exprWork ctx.W.f qBE ρ + exprWork ctx.W.f wE ρ +
      exprWork ctx.W.f (.foldrB q (renExpr Var.succ wiresE) (.pair (.nat 0) .none) bodyE)
        (Env.cons (t := .prod .bool (B 32)) (qBE.eval ρ, wE.eval ρ) ρ) ≤ _
  omega

end Comb

end Computational.Proofs.WordRAM.Session.DynSpkRegimeKemDl
