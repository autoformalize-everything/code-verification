/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost  -- proof-setup: allow-public-import stepKemFailSendAtomicC appears in exported theorem
public import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase  -- proof-setup: allow-public-import sessionEmbed, nextKemCandC, stepPostKemSendE, stepKemFailSendPairC, stepKemFailSendC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit  -- proof-setup: allow-public-import E0KemTrFit, SpkLiftCtx, CtxOK, e0Ctx appear in exported theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Mathlib.Tactic.Linarith

/-!
# Unified KemFail Braid-Tracker Send-Step Certificates (`SpkLeakSendKem`)

**Not trusted.** Unifies both polymorphic (`KemFailTrackDslBase` at `sessionEmbed`, used by
`#27` `spkLeakRed` and Hop-2) and atomic (`KemFailRedSendCorrCost`, used by `#25` `epoch0Red`
and `#26` `uniformStartRed`) send-step certificates via `PSetSpec` and parameterized
`issue1275FixEs` / `honestExchangeFails` / `nextKemCand` / `stepPostKemSendE` combinators.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes coinBytes_length)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp Env Expr Ops Ty U32 U64 atomicPureOps
  atomicSessionOps atomicSig bits)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessPureOp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (boolEqE boolOrE
  bytes2EqLitE ekSideIsAE encRandBvE honestExchangeFailsC isHeaderReceivedV1E isKeysUnsampledV1E
  issue1275FixEsC issue1275ScanStepE kemCoinsT kemSentEntryT kemTrackT nextKemCandC nextKemCoinsE
  pGet pSet sessionEmbed stepKemFailSendC stepKemFailSendPairC stepPostKemSendE swapChunk64StepC
  swapPairsStep64E trCandIsSomeE trE_c trE_cand trE_e trE_sendCtr trE_sentB trE_st trMk)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftE qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt noSamp
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK capShp envHd_cons envTl_cons
  exprFitsW_of_trivFits exprTrivFits exprWork_sessPureOp_le fw_scalarPureOp ok_bind ok_caseOpt
  ok_caseOptE ok_caseSum ok_ite ok_iter_pure ok_letE ok_monoB ok_op_sat ok_pairE ok_postQ ok_pureE
  ok_sndE ok_trivE sat_capShp_of_encode_le shpEncCap)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit (E0KemTrFit e0Ctx)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx noPtEqE noSamp_liftE_local
  spkOpDomSlope spkOpQConst spkPureOnlyE)

namespace Computational.Proofs.WordRAM.Session.SpkLeakSendKem

private theorem bits_4096_le : bits 4096 ≤ 13 := by decide

private theorem nat_io_le_one {ℓ : ℕ} {Pt : Type} {n : ℕ} (hn : n ≤ 4096) :
    (Ty.nat : Ty (atomicSig ℓ Pt)).io n ≤ 1 := by
  have hb : bits n ≤ 13 := (bits_mono hn).trans bits_4096_le
  show bits n / 256 + 1 ≤ 1; omega

theorem fits_of_lt64 {w x : ℕ} (hw : 64 ≤ w) (h : x < 2 ^ 64) : Fits w x :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw)

section BasicExprHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "embS" => sessionEmbed ℓ Pt C K Dh encPt encT decT lam

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
theorem eval_pGet_false {O' : Ops ASig} {Γ : List (Ty ASig)} {t : Ty ASig}
    (m : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) (ρ : Env Γ) (hp : p.eval ρ = false) :
    (pGet m p).eval ρ = (m.eval ρ).1 := by
  change (if p.eval ρ = true then (m.eval ρ).2 else (m.eval ρ).1) = (m.eval ρ).1; rw [hp]; rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
theorem eval_pGet_true {O' : Ops ASig} {Γ : List (Ty ASig)} {t : Ty ASig}
    (m : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) (ρ : Env Γ) (hp : p.eval ρ = true) :
    (pGet m p).eval ρ = (m.eval ρ).2 := by
  change (if p.eval ρ = true then (m.eval ρ).2 else (m.eval ρ).1) = (m.eval ρ).2; rw [hp]; rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
theorem eval_pSet_false {O' : Ops ASig} {Γ : List (Ty ASig)} {t : Ty ASig}
    (m : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) (v : Expr O' Γ t) (ρ : Env Γ)
    (hp : p.eval ρ = false) : (pSet m p v).eval ρ = (v.eval ρ, (m.eval ρ).2) := by
  dsimp only [pSet, Expr.eval, Expr.v0, Env.get]; rw [hp]; rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
theorem eval_pSet_true {O' : Ops ASig} {Γ : List (Ty ASig)} {t : Ty ASig}
    (m : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) (v : Expr O' Γ t) (ρ : Env Γ)
    (hp : p.eval ρ = true) : (pSet m p v).eval ρ = ((m.eval ρ).1, v.eval ρ) := by
  dsimp only [pSet, Expr.eval, Expr.v0, Env.get]; rw [hp]; rfl

omit [BitCodec Pt] in
private theorem eval_pureE {Γ : List (Ty ASig)} (op : AtomicPureOp)
    (ea : Expr AOps Γ ((atomicPureOps ℓ Pt).dom op)) (ρ : Env Γ) :
    ((embS).pureE op ea).eval ρ = AtomicPureOp.eval ℓ Pt op (ea.eval ρ) := rfl

theorem fw_pSet {Γ : List (Ty ASig)} {t : Ty ASig}
    (m : Expr AOps Γ (.prod t t)) (p : Expr AOps Γ .bool) (v : Expr AOps Γ t) (ρ : Env Γ)
    (hm : exprFitsW w (aEnc ℓ Pt) m ρ) (hp : exprFitsW w (aEnc ℓ Pt) p ρ)
    (hv : exprFitsW w (aEnc ℓ Pt) v ρ) : exprFitsW w (aEnc ℓ Pt) (pSet m p v) ρ := by
  unfold pSet
  exact ⟨⟨hm, hp, hv⟩, ⟨trivial, by split <;> trivial⟩, ⟨trivial, by split <;> trivial⟩⟩

/-- Pair-get/set specialization unifying `KemFailTrackDslBase.{pGet,pSet}` and `CryptoGames.SM.{pGet,pSet}`. -/
private structure PairOpsSpec (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) where
  getFn : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)},
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod t t) →
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool →
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t
  get_false : ∀ {Γ t} (m : Expr _ Γ (.prod t t)) p (ρ : Env Γ),
    p.eval ρ = false → (getFn m p).eval ρ = (m.eval ρ).1
  get_true : ∀ {Γ t} (m : Expr _ Γ (.prod t t)) p (ρ : Env Γ),
    p.eval ρ = true → (getFn m p).eval ρ = (m.eval ρ).2
  get_triv : ∀ {Γ t} (m : Expr _ Γ (.prod t t)) p,
    exprTrivFits m = true → exprTrivFits p = true → exprTrivFits (getFn m p) = true
  get_work : ∀ {Γ t}
    (f : (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) →
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → ℕ)
    (m : Expr _ Γ (.prod t t)) p (ρ : Env Γ),
    exprWork f m ρ = 0 → exprWork f p ρ = 0 → exprWork f (getFn m p) ρ = 0
  get_noPtEq : ∀ {Γ t} (m : Expr _ Γ (.prod t t)) p,
    noPtEqE m = true → noPtEqE p = true → noPtEqE (getFn m p) = true
  get_pureOnly : ∀ {Γ t} (m : Expr _ Γ (.prod t t)) p,
    spkPureOnlyE m = true → spkPureOnlyE p = true → spkPureOnlyE (getFn m p) = true
  setFn : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)},
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod t t) →
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool →
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t →
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod t t)
  set_false : ∀ {Γ t} (m : Expr _ Γ (.prod t t)) p v (ρ : Env Γ),
    p.eval ρ = false → (setFn m p v).eval ρ = (v.eval ρ, (m.eval ρ).2)
  set_true : ∀ {Γ t} (m : Expr _ Γ (.prod t t)) p v (ρ : Env Γ),
    p.eval ρ = true → (setFn m p v).eval ρ = ((m.eval ρ).1, v.eval ρ)
  set_fits : ∀ {Γ t} (m : Expr _ Γ (.prod t t)) p v (ρ : Env Γ),
    exprFitsW w (aEnc ℓ Pt) m ρ → exprFitsW w (aEnc ℓ Pt) p ρ →
    exprFitsW w (aEnc ℓ Pt) v ρ → exprFitsW w (aEnc ℓ Pt) (setFn m p v) ρ
  set_work_le : ∀ {Γ t}
    (f : (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) →
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → ℕ)
    (m : Expr _ Γ (.prod t t)) p v (ρ : Env Γ),
    exprWork f (setFn m p v) ρ ≤ exprWork f m ρ + exprWork f p ρ + exprWork f v ρ
  set_noPtEq : ∀ {Γ t} (m : Expr _ Γ (.prod t t)) p v,
    noPtEqE m = true → noPtEqE p = true → noPtEqE v = true → noPtEqE (setFn m p v) = true
  set_pureOnly : ∀ {Γ t} (m : Expr _ Γ (.prod t t)) p v,
    spkPureOnlyE m = true → spkPureOnlyE p = true → spkPureOnlyE v = true →
    spkPureOnlyE (setFn m p v) = true

private def pairOps_poly : PairOpsSpec ℓ w Pt C K Dh encPt encT decT lam where
  getFn := pGet
  get_false := eval_pGet_false
  get_true := eval_pGet_true
  get_triv _ _ hm hp := by simp only [pGet, exprTrivFits, hm, hp, Bool.and_self]
  get_work _ _ _ _ hm hp := by simp only [pGet, exprWork, hm, hp, Nat.zero_add, max_self]
  get_noPtEq _ _ hm hp := by simp only [pGet, noPtEqE, hm, hp, Bool.and_self]
  get_pureOnly _ _ hm hp := by simp only [pGet, spkPureOnlyE, hm, hp, Bool.and_self]
  setFn := pSet
  set_false := eval_pSet_false
  set_true := eval_pSet_true
  set_fits := fw_pSet
  set_work_le _ _ _ _ _ := by dsimp only [pSet, exprWork, Expr.v0]; omega
  set_noPtEq _ _ _ hm hp hv := by simp only [pSet, noPtEqE, hm, hp, hv, Bool.and_self]; rfl
  set_pureOnly _ _ _ hm hp hv := by simp only [pSet, spkPureOnlyE, hm, hp, hv, Bool.and_self]; rfl

private def pairOps_sm : PairOpsSpec ℓ w Pt C K Dh encPt encT decT lam where
  getFn := CryptoGames.SM.pGet
  get_false _ p _ hp := by change (if p.eval _ = true then _ else _) = _; rw [hp]; rfl
  get_true _ p _ hp := by change (if p.eval _ = true then _ else _) = _; rw [hp]; rfl
  get_triv _ _ hm hp := by simp only [CryptoGames.SM.pGet, exprTrivFits, hm, hp, Bool.and_self]; rfl
  get_work _ _ _ _ hm hp := by
    simp only [CryptoGames.SM.pGet, exprWork, Expr.v0, hm, hp, Nat.zero_add, max_self]
  get_noPtEq _ _ hm hp := by simp only [CryptoGames.SM.pGet, noPtEqE, hm, hp, Bool.and_self]; rfl
  get_pureOnly _ _ hm hp := by simp only [CryptoGames.SM.pGet, spkPureOnlyE, hm, hp, Bool.and_self]; rfl
  setFn := CryptoGames.SM.pSet
  set_false _ p _ _ hp := by change (if p.eval _ = true then _ else _) = _; rw [hp]; rfl
  set_true _ p _ _ hp := by change (if p.eval _ = true then _ else _) = _; rw [hp]; rfl
  set_fits m p v ρ hm hp hv := by
    unfold CryptoGames.SM.pSet
    refine ⟨⟨hm, hp, hv⟩, trivial, ?_⟩
    cases (Expr.fst (O := AOps) (.snd .v0)).eval (Env.cons ((m.pair (p.pair v)).eval ρ) ρ) <;>
      exact ⟨trivial, trivial⟩
  set_work_le _ _ _ _ _ := by dsimp only [CryptoGames.SM.pSet, exprWork, Expr.v0]; omega
  set_noPtEq _ _ _ hm hp hv := by
    simp only [CryptoGames.SM.pSet, noPtEqE, hm, hp, hv, Bool.and_self]; rfl
  set_pureOnly _ _ _ hm hp hv := by
    simp only [CryptoGames.SM.pSet, spkPureOnlyE, hm, hp, hv, Bool.and_self]; rfl

end BasicExprHelpers

section PureHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "embS" => sessionEmbed ℓ Pt C K Dh encPt encT decT lam

private theorem liftRe_congr_send (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig}
    {c₁ c₂ : Comp AOps (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true)
    (h₂ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true) :
    reSampC ctx.f (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₁ h₁) =
    reSampC ctx.f (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂ h₂) := by
  subst heq; rfl

theorem ok_notE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (ea : Expr AOps Γ .bool) {Q : Env Γ → Bool → Prop} {Ba : ℕ}
    (ha : CtxOK ctx P (.ret ea) (fun ρ b => Q ρ (!b)) Ba) :
    CtxOK ctx P (.ret (.not ea)) Q Ba := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.not ea)) Q Ba
  by_cases hq : qFree ctx.tbl (.not ea) = true
  · rw [ctx.liftReE_of_qFree (.not ea) hq]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) (fun ρ b => Q ρ (!b)) Ba := by
      unfold CtxOK SpkLiftCtx.OK at ha; rwa [ctx.liftReC_ret, ctx.liftReE_of_qFree ea hq] at ha
    exact SessOK.ret ctx.A ctx.W (fun ρ hp hρ => ha'.fits ρ hp hρ)
      (fun ρ hp hρ => ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp]))
      (fun ρ hp hρ => ha'.dyn ρ hp hρ)
  · simp only [Bool.not_eq_true] at hq
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.not ea) =
        .bind (liftE _ _ _ _ ea) (.ret (.not (.var .zero))) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    have hno2 : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
        (.bind (liftE _ _ _ _ ea) (.ret (.not (.var .zero)))) = true :=
      hl ▸ noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.not ea)
    dsimp only [SpkLiftCtx.liftReE]
    rw [liftRe_congr_send ctx hl _ hno2]
    exact (SessOK.bind ha (SessOK.ret ctx.A ctx.W (e := .not (.var .zero)) (B := 0)
      (fun _ _ _ => trivial) (fun ρ' ⟨_, hq0⟩ _ => by rcases ρ' with _ | ⟨_, _⟩; exact hq0)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem valFitsW_bytes (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (k : ℕ+) (bs : Bytes) (hl : bs.length < 2 ^ 58) : ValFitsW w (aEnc ℓ Pt) (B k) bs := by
  show (aEnc ℓ Pt (.bytes k) bs).length < 2 ^ w
  rw [aEnc_bytes_length]; exact fits_of_lt64 ctx.hw64 (by omega)

private theorem fw_pureOp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (op : AtomicPureOp) (ea : Expr AOps Γ ((atomicPureOps ℓ Pt).dom op))
    (ρ : Env Γ) {Cmax IOmax B : ℕ}
    (hfa : exprFitsW w (aEnc ℓ Pt) ea ρ)
    (hvc : ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod op)
      (AtomicPureOp.eval ℓ Pt op (ea.eval ρ)))
    (hcost : AtomicPureOp.cost ℓ op ≤ Cmax) (hio : (atomicPureOps ℓ Pt).ioW op (ea.eval ρ) ≤ IOmax)
    (hIO64 : 16 * 192 * (IOmax + 1) < 2 ^ 64) (hB : 1600 * Cmax + 1600 * IOmax ≤ B) :
    exprFitsW w (aEnc ℓ Pt) ((embS).pureE op ea) ρ ∧
      exprWork ctx.W.f ((embS).pureE op ea) ρ ≤ exprWork ctx.W.f ea ρ + B := by
  have hwf := exprWork_sessPureOp_le ctx op ea ρ
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 16 ctx.hw192) (Nat.add_le_add_right hio 1)
  have hfio : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW op (ea.eval ρ) + 1)) :=
    fits_of_lt64 ctx.hw64 (by dsimp only [opFitsK]; omega)
  exact ⟨⟨hfa, hvc, hfio⟩, by dsimp only [sessionEmbed, sessPureOp] at hwf ⊢; omega⟩

theorem fw_bytesTakeK_wide (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (m k : ℕ+) (hm : m.val ≤ 4096) (hk : k.val ≤ 4096)
    (ea : Expr AOps Γ (B m)) (ρ : Env Γ)
    (hfa : exprFitsW w (aEnc ℓ Pt) ea ρ) (hlen : (ea.eval ρ).length ≤ 2 ^ 20) :
    exprFitsW w (aEnc ℓ Pt) ((embS).pureE (.bytesTakeK m k) ea) ρ ∧
      exprWork ctx.W.f ((embS).pureE (.bytesTakeK m k) ea) ρ ≤ exprWork ctx.W.f ea ρ + 2 ^ 27 :=
  have htk : ((ea.eval ρ).take k.val).length ≤ 4096 := (List.length_take_le _ _).trans hk
  fw_pureOp ctx (.bytesTakeK m k) ea ρ (Cmax := 8192) (IOmax := 2 ^ 15 + 140)
    hfa (valFitsW_bytes ctx k ((ea.eval ρ).take k.val) (by omega))
    (by dsimp only [AtomicPureOp.cost]; omega)
    (by change (((ea.eval ρ).length + 31) / 32 + 1) +
          ((((ea.eval ρ).take k.val).length + 31) / 32 + 1) ≤ _; omega)
    (by norm_num) (by norm_num)

theorem fw_bytesTakeK_4096 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (m k : ℕ+) (hmk : m.val + k.val ≤ 4200)
    (ea : Expr AOps Γ (B m)) (ρ : Env Γ)
    (hfa : exprFitsW w (aEnc ℓ Pt) ea ρ) (hlen : (ea.eval ρ).length ≤ 4096) :
    exprFitsW w (aEnc ℓ Pt) ((embS).pureE (.bytesTakeK m k) ea) ρ ∧
      exprWork ctx.W.f ((embS).pureE (.bytesTakeK m k) ea) ρ ≤
        exprWork ctx.W.f ea ρ + 7200000 :=
  have htk : ((ea.eval ρ).take k.val).length ≤ 4200 := (List.length_take_le _ _).trans (by omega)
  fw_pureOp ctx (.bytesTakeK m k) ea ρ (Cmax := 4200) (IOmax := 265)
    hfa (valFitsW_bytes ctx k ((ea.eval ρ).take k.val) (by omega))
    (by dsimp only [AtomicPureOp.cost]; omega)
    (by change (((ea.eval ρ).length + 31) / 32 + 1) +
          ((((ea.eval ρ).take k.val).length + 31) / 32 + 1) ≤ _; omega)
    (by norm_num) (by norm_num)

theorem fw_bytesDropK_wide (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (m : ℕ+) (hm : m.val ≤ 4096)
    (ea : Expr AOps Γ (.prod .nat (B m))) (ρ : Env Γ)
    (hfa : exprFitsW w (aEnc ℓ Pt) ea ρ) (hd : (ea.eval ρ).1 ≤ 4096)
    (hlen : (ea.eval ρ).2.length ≤ 2 ^ 17) :
    exprFitsW w (aEnc ℓ Pt) ((embS).pureE (.bytesDrop m) ea) ρ ∧
      exprWork ctx.W.f ((embS).pureE (.bytesDrop m) ea) ρ ≤ exprWork ctx.W.f ea ρ + 2 ^ 25 :=
  have hdr : ((ea.eval ρ).2.drop (ea.eval ρ).1).length ≤ 2 ^ 17 := by rw [List.length_drop]; omega
  have hnat := nat_io_le_one (ℓ := ℓ) (Pt := Pt) hd
  fw_pureOp ctx (.bytesDrop m) ea ρ (Cmax := 4097) (IOmax := 8200)
    hfa (valFitsW_bytes ctx m ((ea.eval ρ).2.drop (ea.eval ρ).1) (by omega))
    (by dsimp only [AtomicPureOp.cost]; omega)
    (by change (1 + (Ty.nat : Ty ASig).io (ea.eval ρ).1 + (((ea.eval ρ).2.length + 31) / 32 + 1)) +
          ((((ea.eval ρ).2.drop (ea.eval ρ).1).length + 31) / 32 + 1) ≤ _; omega)
    (by norm_num) (by norm_num)

theorem fw_bytesDropK_4096 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (m : ℕ+) (hm : m.val ≤ 2080)
    (ea : Expr AOps Γ (.prod .nat (B m))) (ρ : Env Γ)
    (hfa : exprFitsW w (aEnc ℓ Pt) ea ρ) (hd : (ea.eval ρ).1 ≤ 4096)
    (hlen : (ea.eval ρ).2.length ≤ 4096) :
    exprFitsW w (aEnc ℓ Pt) ((embS).pureE (.bytesDrop m) ea) ρ ∧
      exprWork ctx.W.f ((embS).pureE (.bytesDrop m) ea) ρ ≤ exprWork ctx.W.f ea ρ + 4000000 :=
  have hdr : ((ea.eval ρ).2.drop (ea.eval ρ).1).length ≤ 4096 := by rw [List.length_drop]; omega
  have hnat := nat_io_le_one (ℓ := ℓ) (Pt := Pt) hd
  fw_pureOp ctx (.bytesDrop m) ea ρ (Cmax := 2081) (IOmax := 260)
    hfa (valFitsW_bytes ctx m ((ea.eval ρ).2.drop (ea.eval ρ).1) (by omega))
    (by dsimp only [AtomicPureOp.cost]; omega)
    (by change (1 + (Ty.nat : Ty ASig).io (ea.eval ρ).1 + (((ea.eval ρ).2.length + 31) / 32 + 1)) +
          ((((ea.eval ρ).2.drop (ea.eval ρ).1).length + 31) / 32 + 1) ≤ _; omega)
    (by norm_num) (by norm_num)

theorem fw_bytesCatK (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (m n : ℕ+) (hmn : m.val + n.val ≤ 2112)
    (ea : Expr AOps Γ (.prod (B m) (B n))) (ρ : Env Γ) (hfa : exprFitsW w (aEnc ℓ Pt) ea ρ)
    (hl1 : (ea.eval ρ).1.length ≤ 2048) (hl2 : (ea.eval ρ).2.length ≤ 64) :
    exprFitsW w (aEnc ℓ Pt) ((embS).pureE (.bytesCat m n) ea) ρ ∧
      exprWork ctx.W.f ((embS).pureE (.bytesCat m n) ea) ρ ≤ exprWork ctx.W.f ea ρ + 4000000 :=
  have hcat : ((ea.eval ρ).1 ++ (ea.eval ρ).2).length ≤ 2112 := by rw [List.length_append]; omega
  fw_pureOp ctx (.bytesCat m n) ea ρ (Cmax := 2112) (IOmax := 140)
    hfa (valFitsW_bytes ctx (m + n) ((ea.eval ρ).1 ++ (ea.eval ρ).2) (by omega))
    (by dsimp only [AtomicPureOp.cost]; omega)
    (by change (1 + (((ea.eval ρ).1.length + 31) / 32 + 1) +
          (((ea.eval ρ).2.length + 31) / 32 + 1)) +
          ((((ea.eval ρ).1 ++ (ea.eval ρ).2).length + 31) / 32 + 1) ≤ _; omega)
    (by norm_num) (by norm_num)

theorem fw_bytesLenK (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (m : ℕ+) (hm : m.val ≤ 4096)
    (ea : Expr AOps Γ (B m)) (ρ : Env Γ) (hfa : exprFitsW w (aEnc ℓ Pt) ea ρ)
    (hlen : (ea.eval ρ).length ≤ 4096) :
    exprFitsW w (aEnc ℓ Pt) ((embS).pureE (.bytesLen m) ea) ρ ∧
      exprWork ctx.W.f ((embS).pureE (.bytesLen m) ea) ρ ≤ exprWork ctx.W.f ea ρ + 500000 :=
  have hnat := nat_io_le_one (ℓ := ℓ) (Pt := Pt) hlen
  have hbm : bits m.val ≤ 13 := (bits_mono hm).trans bits_4096_le
  fw_pureOp ctx (.bytesLen m) ea ρ (Cmax := 150) (IOmax := 135)
    hfa (by show (ea.eval ρ).length < 2 ^ w; exact fits_of_lt64 ctx.hw64 (by omega))
    (by dsimp only [AtomicPureOp.cost]; omega)
    (by change (((ea.eval ρ).length + 31) / 32 + 1) +
          (Ty.nat : Ty ASig).io (ea.eval ρ).length ≤ _; omega)
    (by norm_num) (by norm_num)

theorem fw_bytesEqK (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (m n : ℕ+) (hm : m.val ≤ 64) (hn : n.val ≤ 64)
    (ea : Expr AOps Γ (.prod (B m) (B n))) (ρ : Env Γ) (hfa : exprFitsW w (aEnc ℓ Pt) ea ρ)
    (hl1 : (ea.eval ρ).1.length ≤ 64) (hl2 : (ea.eval ρ).2.length ≤ 64) :
    exprFitsW w (aEnc ℓ Pt) ((embS).pureE (.bytesEq m n) ea) ρ ∧
      exprWork ctx.W.f ((embS).pureE (.bytesEq m n) ea) ρ ≤ exprWork ctx.W.f ea ρ + 2 ^ 19 :=
  fw_pureOp ctx (.bytesEq m n) ea ρ (Cmax := 128) (IOmax := 12)
    hfa trivial (by dsimp only [AtomicPureOp.cost]; omega)
    (by change (1 + (((ea.eval ρ).1.length + 31) / 32 + 1) +
          (((ea.eval ρ).2.length + 31) / 32 + 1)) + 1 ≤ _; omega)
    (by norm_num) (by norm_num)

theorem fw_bytesLitNil (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (m : ℕ+) (hm : m.val ≤ 2048) {Γ : List (Ty ASig)} (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) ((embS).pureE (Γ := Γ) (.bytesLit m []) .unit) ρ ∧
      exprWork ctx.W.f ((embS).pureE (Γ := Γ) (.bytesLit m []) .unit) ρ ≤ 2 ^ 22 := by
  have h := fw_pureOp ctx (.bytesLit m []) (.unit (Γ := Γ)) ρ (Cmax := 2048) (IOmax := 2)
    (B := 2 ^ 22) trivial (valFitsW_bytes ctx m [] (by decide))
    (by dsimp only [AtomicPureOp.cost]; omega)
    (by change 1 + ((([] : Bytes).length + 31) / 32 + 1) ≤ 2; norm_num)
    (by norm_num) (by norm_num)
  exact ⟨h.1, by simpa [exprWork] using h.2⟩

theorem fw_encRandBvE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (rqE : Expr AOps Γ BV512) (ρ : Env Γ)
    (hfa : exprFitsW w (aEnc ℓ Pt) rqE ρ) :
    exprFitsW w (aEnc ℓ Pt) (encRandBvE embS rqE) ρ ∧
      exprWork ctx.W.f (encRandBvE embS rqE) ρ ≤ exprWork ctx.W.f rqE ρ + 2 ^ 24 := by
  unfold encRandBvE
  have h1 := fw_pureOp ctx .bv512ToBytes64 rqE ρ (Cmax := 64) (IOmax := 5) (B := 2 ^ 18) hfa
    (valFitsW_bytes ctx 64 _ (by
      rw [show (AtomicPureOp.eval ℓ Pt .bv512ToBytes64 (rqE.eval ρ)).length = 64 from
        coinBytes_length _]; norm_num)) le_rfl
    (by change 2 + (((AtomicPureOp.eval ℓ Pt .bv512ToBytes64 (rqE.eval ρ)).length + 31) / 32 + 1) ≤ 5
        rw [show (AtomicPureOp.eval ℓ Pt .bv512ToBytes64 (rqE.eval ρ)).length = 64 from
          coinBytes_length _]) (by norm_num) (by norm_num)
  have htk := fw_bytesTakeK_4096 ctx 64 32 (by decide) ((embS).pureE .bv512ToBytes64 rqE) ρ h1.1
    (by show (coinBytes (rqE.eval ρ)).length ≤ 4096; rw [coinBytes_length]; norm_num)
  set e2 := (embS).pureE (.bytesTakeK 64 32) ((embS).pureE .bv512ToBytes64 rqE)
  have hlen32 : (e2.eval ρ).length ≤ 32 := List.length_take_le _ _
  have h3 := fw_pureOp ctx .bytesToBv256 e2 ρ (Cmax := 32) (IOmax := 4) (B := 2 ^ 17) htk.1
    (by show (BitCodec.encode _).length < 2 ^ w; rw [encode_bv_length]
        exact fits_of_lt64 ctx.hw64 (by norm_num)) le_rfl
    (by change (((e2.eval ρ).length + 31) / 32 + 1) + 1 ≤ 4; omega) (by norm_num) (by norm_num)
  exact ⟨h3.1, by omega⟩

theorem fw_bytes2EqLitE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (x : Expr AOps Γ (B 2)) (b0 b1 : BitVec 8) (ρ : Env Γ)
    (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) (hfx : exprFitsW w (aEnc ℓ Pt) x ρ)
    (hlx : (x.eval ρ).length ≤ 2) :
    exprFitsW w (aEnc ℓ Pt) (bytes2EqLitE embS x b0 b1) ρ ∧
      exprWork ctx.W.f (bytes2EqLitE embS x b0 b1) ρ ≤ exprWork ctx.W.f x ρ + 2 ^ 20 := by
  unfold bytes2EqLitE
  have hlit := fw_scalarPureOp ctx (.bytesLit 2 [b0, b1]) rfl .unit ρ hρ trivial
  have heq := fw_bytesEqK ctx 2 2 (by decide) (by decide)
    (.pair x ((embS).pureE (.bytesLit 2 [b0, b1]) .unit)) ρ ⟨hfx, hlit.1⟩
    (hlx.trans (by norm_num)) (by show ([b0, b1] : Bytes).length ≤ 64; norm_num)
  have hwp : exprWork ctx.W.f (.pair x ((embS).pureE (.bytesLit 2 [b0, b1]) .unit)) ρ =
      exprWork ctx.W.f x ρ + exprWork ctx.W.f ((embS).pureE (.bytesLit 2 [b0, b1]) .unit) ρ := rfl
  have hwu : exprWork ctx.W.f (Expr.unit (O := AOps) (Γ := Γ)) ρ = 0 := rfl
  dsimp only [sessionEmbed, sessPureOp] at hlit heq hwp ⊢; exact ⟨heq.1, by omega⟩

theorem fw_boolOrE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (a b : Expr AOps Γ .bool) (ρ : Env Γ) {Ba Bb : ℕ}
    (ha : exprFitsW w (aEnc ℓ Pt) a ρ ∧ exprWork ctx.W.f a ρ ≤ Ba)
    (hb : exprFitsW w (aEnc ℓ Pt) b ρ ∧ exprWork ctx.W.f b ρ ≤ Bb) :
    exprFitsW w (aEnc ℓ Pt) (boolOrE a b) ρ ∧ exprWork ctx.W.f (boolOrE a b) ρ ≤ Ba + Bb := by
  unfold boolOrE
  refine ⟨⟨ha.1, by cases a.eval ρ <;> [exact hb.1; exact trivial]⟩, ?_⟩
  dsimp only [exprWork]; cases a.eval ρ <;> omega

theorem fw_tagByteTestE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (v1E : Expr AOps Γ (B 32)) (tag : BitVec 8) (ρ : Env Γ)
    (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) (hfv : exprFitsW w (aEnc ℓ Pt) v1E ρ)
    (hlv : (v1E.eval ρ).length ≤ 2 ^ 20) :
    exprFitsW w (aEnc ℓ Pt) ((embS).pureE (.bytesEq 1 1)
      (.pair ((embS).pureE (.bytesTakeK 32 1) v1E) ((embS).pureE (.bytesLit 1 [tag]) .unit))) ρ ∧
    exprWork ctx.W.f ((embS).pureE (.bytesEq 1 1)
      (.pair ((embS).pureE (.bytesTakeK 32 1) v1E) ((embS).pureE (.bytesLit 1 [tag]) .unit))) ρ ≤
      exprWork ctx.W.f v1E ρ + 2 ^ 28 := by
  have htk := fw_bytesTakeK_wide ctx 32 1 (by decide) (by decide) v1E ρ hfv hlv
  have hlit := fw_scalarPureOp ctx (.bytesLit 1 [tag]) rfl .unit ρ hρ trivial
  have heq := fw_bytesEqK ctx 1 1 (by decide) (by decide)
    (.pair ((embS).pureE (.bytesTakeK 32 1) v1E) ((embS).pureE (.bytesLit 1 [tag]) .unit)) ρ
    ⟨htk.1, hlit.1⟩ ((List.length_take_le _ _).trans (by decide))
    (by show ([tag] : Bytes).length ≤ 64; norm_num)
  have hwp : exprWork ctx.W.f (.pair ((embS).pureE (.bytesTakeK 32 1) v1E)
      ((embS).pureE (.bytesLit 1 [tag]) .unit)) ρ =
      exprWork ctx.W.f ((embS).pureE (.bytesTakeK 32 1) v1E) ρ +
      exprWork ctx.W.f ((embS).pureE (.bytesLit 1 [tag]) .unit) ρ := rfl
  have hwu : exprWork ctx.W.f (Expr.unit (O := AOps) (Γ := Γ)) ρ = 0 := rfl
  dsimp only [sessionEmbed, sessPureOp] at htk hlit heq hwp ⊢; exact ⟨heq.1, by omega⟩

end PureHelpers

section KemCerts

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "embS" => sessionEmbed ℓ Pt C K Dh encPt encT decT lam

theorem fw_issue1275ScanStepE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (rem : Bytes) (optB : Option Bool) (ρ1 : Env Γ)
    (hρ : EnvFitsW w (aEnc ℓ Pt) (Env.cons (t := .prod (B 512) (.opt .bool)) (rem, optB) ρ1))
    (hrem : rem.length ≤ 512) :
    let scanT : Ty ASig := .prod (B 512) (.opt .bool)
    let ρ0 := Env.cons (t := scanT) (rem, optB) ρ1
    let stepE := issue1275ScanStepE embS (Γ := Γ)
    exprFitsW w (aEnc ℓ Pt) stepE ρ0 ∧ exprWork ctx.W.f stepE ρ0 ≤ 2 ^ 24 ∧
      (stepE.eval ρ0).1.length ≤ 512 := by
  intro scanT ρ0 stepE; dsimp only [stepE]; unfold issue1275ScanStepE
  cases optB with
  | some _ => exact ⟨⟨trivial, trivial⟩, Nat.zero_le _, hrem⟩
  | none =>
    let ρs0 := Env.cons (t := scanT) (rem, (none : Option Bool)) ρ1
    have hlen := fw_bytesLenK ctx 512 (by decide) (.fst .v0) ρs0 trivial
      (by show rem.length ≤ 4096; omega)
    let condE : Expr AOps (scanT :: Γ) .bool :=
      .lt (.nat 1) ((embS).pureE (.bytesLen 512) (.fst .v0))
    have htk2 := fw_bytesTakeK_4096 ctx 512 2 (by decide) (.fst .v0) ρs0 trivial
      (by show rem.length ≤ 4096; omega)
    let takeE : Expr AOps (scanT :: Γ) (B 2) := (embS).pureE (.bytesTakeK 512 2) (.fst .v0)
    let p2 : Bytes := takeE.eval ρs0
    have hp2L : p2.length ≤ 2 := by
      rw [show p2 = rem.take 2 by change takeE.eval ρs0 = _; rw [eval_pureE]; rfl]
      exact List.length_take_le _ _
    let ρ2 := Env.cons (t := B 2) p2 ρs0
    have hρ2 : EnvFitsW w (aEnc ℓ Pt) ρ2 := ⟨exprFitsW_val w (aEnc ℓ Pt) takeE ρs0 hρ htk2.1, hρ⟩
    have hcont := fw_boolOrE ctx _ _ ρ2
      (fw_bytes2EqLitE ctx .v0 0x00#8 0x00#8 ρ2 hρ2 trivial hp2L)
      (fw_bytes2EqLitE ctx .v0 0xff#8 0xff#8 ρ2 hρ2 trivial hp2L)
    have hflip := fw_boolOrE ctx _ _ ρ2
      (fw_bytes2EqLitE ctx .v0 0x00#8 0x01#8 ρ2 hρ2 trivial hp2L)
      (fw_boolOrE ctx _ _ ρ2 (fw_bytes2EqLitE ctx .v0 0x00#8 0x02#8 ρ2 hρ2 trivial hp2L)
        (fw_bytes2EqLitE ctx .v0 0xff#8 0xfe#8 ρ2 hρ2 trivial hp2L))
    have hdr2 := fw_bytesDropK_4096 ctx 512 (by decide)
      (.pair (.nat 2) (.fst .v1) : Expr AOps _ (.prod .nat (B 512))) ρ2
      ⟨fits_of_lt64 ctx.hw64 (by norm_num), trivial⟩ (by show (2 : ℕ) ≤ 4096; norm_num)
      (by show rem.length ≤ 4096; omega)
    have hwv0 : exprWork ctx.W.f (.v0 : Expr AOps (B 2 :: scanT :: Γ) (B 2)) ρ2 = 0 := rfl
    have hw0 : exprWork ctx.W.f (Expr.fst (O := AOps) (Γ := scanT :: Γ) .v0) ρs0 = 0 := rfl
    have hwp : exprWork ctx.W.f
        (Expr.pair (O := AOps) (Γ := B 2 :: scanT :: Γ) (.nat 2) (.fst .v1)) ρ2 = 0 := rfl
    have hc_opt : (Expr.snd (O := AOps) (Γ := scanT :: Γ) .v0).eval ρs0 = none := rfl
    refine ⟨⟨trivial, ?_⟩, ?_, ?_⟩
    · rw [hc_opt]; refine ⟨⟨fits_of_lt64 ctx.hw64 (by norm_num), hlen.1⟩, ?_⟩
      cases condE.eval ρs0
      · exact ⟨trivial, trivial⟩
      · refine ⟨htk2.1, hcont.1, ?_⟩
        cases (boolOrE (bytes2EqLitE embS .v0 0x00#8 0x00#8)
          (bytes2EqLitE embS .v0 0xff#8 0xff#8)).eval ρ2
        · exact ⟨trivial, hflip.1⟩
        · exact ⟨hdr2.1, trivial⟩
    · have hwsome : exprWork ctx.W.f (Expr.some (O := AOps)
          (boolOrE (bytes2EqLitE embS .v0 0x00#8 0x01#8)
            (boolOrE (bytes2EqLitE embS .v0 0x00#8 0x02#8)
              (bytes2EqLitE embS .v0 0xff#8 0xfe#8)))) ρ2 =
          exprWork ctx.W.f (boolOrE (bytes2EqLitE embS .v0 0x00#8 0x01#8)
            (boolOrE (bytes2EqLitE embS .v0 0x00#8 0x02#8)
              (bytes2EqLitE embS .v0 0xff#8 0xfe#8))) ρ2 := rfl
      change 0 + Option.elim ((Expr.snd (O := AOps) .v0).eval ρs0)
        ((0 + exprWork ctx.W.f ((embS).pureE (.bytesLen 512) (.fst .v0)) ρs0) +
          max (exprWork ctx.W.f takeE ρs0 + (exprWork ctx.W.f _ ρ2 +
            max (exprWork ctx.W.f ((embS).pureE (.bytesDrop 512) (.pair (.nat 2) (.fst .v1))) ρ2 + 0)
              (0 + exprWork ctx.W.f _ ρ2))) (0 + 0)) _ ≤ 2 ^ 24
      rw [hc_opt]; dsimp only [Option.elim]; rw [hwsome]
      dsimp only [takeE, sessionEmbed, sessPureOp] at hlen htk2 hdr2 hcont hflip ⊢; omega
    · let dropE : Expr AOps (B 2 :: scanT :: Γ) (B 512) :=
        (embS).pureE (.bytesDrop 512) (.pair (.nat 2) (.fst .v1))
      let contE : Expr AOps (B 2 :: scanT :: Γ) .bool :=
        boolOrE (bytes2EqLitE embS .v0 0x00#8 0x00#8) (bytes2EqLitE embS .v0 0xff#8 0xff#8)
      let flipE : Expr AOps (B 2 :: scanT :: Γ) .bool :=
        boolOrE (bytes2EqLitE embS .v0 0x00#8 0x01#8)
          (boolOrE (bytes2EqLitE embS .v0 0x00#8 0x02#8) (bytes2EqLitE embS .v0 0xff#8 0xfe#8))
      change (match (Expr.snd (O := AOps) .v0).eval ρs0 with
        | none => if condE.eval ρs0 = true then
            if contE.eval ρ2 = true then (dropE.eval ρ2, (none : Option Bool))
            else (rem, some (flipE.eval ρ2))
          else (rem, some false)
        | some b => (Env.cons b ρs0).get (.succ .zero)).1.length ≤ 512
      rw [hc_opt]
      cases condE.eval ρs0
      · exact hrem
      · dsimp only
        cases contE.eval ρ2
        · exact hrem
        · dsimp only [dropE]; rw [eval_pureE]; show (rem.drop 2).length ≤ 512
          rw [List.length_drop]; omega

/-- Generic 2-byte pair-swap step parameterized by chunk cap `m ≤ 2048` (`m = 64` or `m = 2048`). -/
private def swapPairsStepGen (m : ℕ+) {Γ : List (Ty ASig)} :
    Expr AOps (.prod (B m) (B m) :: Γ) (.prod (B m) (B m)) :=
  let rem : Expr AOps _ (B m) := .fst .v0
  let acc : Expr AOps _ (B m) := .snd .v0
  let cond := Expr.lt (.nat 1) ((embS).pureE (.bytesLen m) rem)
  let b0 := (embS).pureE (.bytesTakeK m 1) rem
  let b1 := (embS).pureE (.bytesTakeK m 1) ((embS).pureE (.bytesDrop m) (.pair (.nat 1) rem))
  let sw := (embS).pureE (.bytesCat 1 1) (.pair b1 b0)
  let rem' := (embS).pureE (.bytesDrop m) (.pair (.nat 2) rem)
  let acc' := (embS).pureE (.bytesTakeK (m + (1 + 1)) m)
    ((embS).pureE (.bytesCat m (1 + 1)) (.pair acc sw))
  .ite cond (.pair rem' acc') .v0

private theorem fw_swapPairsStepGen (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (m : ℕ+) (hm : m.val ≤ 2048) {Γ : List (Ty ASig)} (rem acc : Bytes) (ρ1 : Env Γ)
    (hrem : rem.length ≤ m.val) (hacc : acc.length ≤ m.val) :
    let swapT : Ty ASig := .prod (B m) (B m)
    let ρw := Env.cons (t := swapT) (rem, acc) ρ1
    let stepE := swapPairsStepGen ℓ Pt C K Dh encPt encT decT lam m (Γ := Γ)
    exprFitsW w (aEnc ℓ Pt) stepE ρw ∧ exprWork ctx.W.f stepE ρw ≤ 39000000 ∧
      (stepE.eval ρw).1.length ≤ m.val ∧ (stepE.eval ρw).2.length ≤ m.val := by
  intro swapT ρw stepE; dsimp only [stepE]; unfold swapPairsStepGen
  let remE : Expr AOps (swapT :: Γ) (B m) := .fst .v0
  let accE : Expr AOps (swapT :: Γ) (B m) := .snd .v0
  have hlen := fw_bytesLenK ctx m (by omega) remE ρw trivial (by show rem.length ≤ 4096; omega)
  let condE : Expr AOps (swapT :: Γ) .bool := .lt (.nat 1) ((embS).pureE (.bytesLen m) remE)
  let b0E : Expr AOps (swapT :: Γ) (B 1) := (embS).pureE (.bytesTakeK m 1) remE
  have hb0 := fw_bytesTakeK_4096 ctx m 1 (by change m.val + 1 ≤ 4200; omega) remE ρw trivial
    (by show rem.length ≤ 4096; omega)
  let dr1E : Expr AOps (swapT :: Γ) (B m) := (embS).pureE (.bytesDrop m) (.pair (.nat 1) remE)
  have hdr1 := fw_bytesDropK_4096 ctx m (by omega) (.pair (.nat 1) remE) ρw
    ⟨fits_of_lt64 ctx.hw64 (by norm_num), trivial⟩ (by show (1 : ℕ) ≤ 4096; norm_num)
    (by show rem.length ≤ 4096; omega)
  let b1E : Expr AOps (swapT :: Γ) (B 1) := (embS).pureE (.bytesTakeK m 1) dr1E
  have hb1 := fw_bytesTakeK_4096 ctx m 1 (by change m.val + 1 ≤ 4200; omega) dr1E ρw hdr1.1
    (by dsimp only [dr1E]; rw [eval_pureE]; show (rem.drop 1).length ≤ 4096
        rw [List.length_drop]; omega)
  let swE : Expr AOps (swapT :: Γ) (B (1 + 1)) := (embS).pureE (.bytesCat 1 1) (.pair b1E b0E)
  have hb1L : (b1E.eval ρw).length ≤ 1 := by dsimp only [b1E]; rw [eval_pureE]; exact List.length_take_le 1 _
  have hb0L : (b0E.eval ρw).length ≤ 1 := by dsimp only [b0E]; rw [eval_pureE]; exact List.length_take_le 1 _
  have hsw := fw_bytesCatK ctx 1 1 (by decide) (.pair b1E b0E) ρw ⟨hb1.1, hb0.1⟩
    (hb1L.trans (by decide)) (hb0L.trans (by decide))
  have hswL : (swE.eval ρw).length ≤ 2 := by
    change (b1E.eval ρw ++ b0E.eval ρw).length ≤ 2; rw [List.length_append]; omega
  let dr2E : Expr AOps (swapT :: Γ) (B m) := (embS).pureE (.bytesDrop m) (.pair (.nat 2) remE)
  have hdr2 := fw_bytesDropK_4096 ctx m (by omega) (.pair (.nat 2) remE) ρw
    ⟨fits_of_lt64 ctx.hw64 (by norm_num), trivial⟩ (by show (2 : ℕ) ≤ 4096; norm_num)
    (by show rem.length ≤ 4096; omega)
  let catAE : Expr AOps (swapT :: Γ) (B (m + (1 + 1))) :=
    (embS).pureE (.bytesCat m (1 + 1)) (.pair accE swE)
  have hcatA := fw_bytesCatK ctx m (1 + 1) (by change m.val + 2 ≤ 2112; omega) (.pair accE swE) ρw
    ⟨trivial, hsw.1⟩ (by show acc.length ≤ 2048; omega) (hswL.trans (by decide))
  let acc'E : Expr AOps (swapT :: Γ) (B m) := (embS).pureE (.bytesTakeK (m + (1 + 1)) m) catAE
  have hacc' := fw_bytesTakeK_4096 ctx (m + (1 + 1)) m
    (by change (m.val + 2) + m.val ≤ 4200; omega) catAE ρw hcatA.1
    (by change (acc ++ swE.eval ρw).length ≤ 4096; rw [List.length_append]; omega)
  refine ⟨⟨⟨fits_of_lt64 ctx.hw64 (by norm_num), hlen.1⟩,
    by cases condE.eval ρw; exact trivial; exact ⟨hdr2.1, hacc'.1⟩⟩, ?_, ?_⟩
  · have hw0a : exprWork ctx.W.f remE ρw = 0 := rfl
    have hw0p1 : exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 1) remE) ρw = 0 := rfl
    have hw0p2 : exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 2) remE) ρw = 0 := rfl
    have hwp_sw : exprWork ctx.W.f (Expr.pair (O := AOps) b1E b0E) ρw =
        exprWork ctx.W.f b1E ρw + exprWork ctx.W.f b0E ρw := rfl
    have hwp_cat : exprWork ctx.W.f (Expr.pair (O := AOps) accE swE) ρw =
        0 + exprWork ctx.W.f swE ρw := rfl
    change (0 + exprWork ctx.W.f ((embS).pureE (.bytesLen m) remE) ρw) +
        max (exprWork ctx.W.f dr2E ρw + exprWork ctx.W.f acc'E ρw) 0 ≤ 39000000
    have : exprWork ctx.W.f dr2E ρw + exprWork ctx.W.f acc'E ρw ≤ 38000000 := by
      linarith [hdr2.2, hacc'.2, hcatA.2, hsw.2, hb1.2, hdr1.2, hb0.2, hw0p2, hwp_cat, hwp_sw,
        hw0p1, hw0a]
    linarith [hlen.2, hw0a, Nat.max_le.mpr ⟨this, Nat.zero_le _⟩]
  · change (if condE.eval ρw = true then (dr2E.eval ρw, acc'E.eval ρw) else (rem, acc)).1.length ≤
        m.val ∧
      (if condE.eval ρw = true then (dr2E.eval ρw, acc'E.eval ρw) else (rem, acc)).2.length ≤ m.val
    cases condE.eval ρw
    · exact ⟨hrem, hacc⟩
    · exact ⟨by dsimp only [dr2E]; rw [eval_pureE]; show (rem.drop 2).length ≤ m.val
                rw [List.length_drop]; omega,
             by dsimp only [acc'E]; rw [eval_pureE]; exact List.length_take_le m.val _⟩

private theorem ok_swapChunk64StepC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env (.prod (B 2048) (B 2048) :: Γ) → Prop}
    (hP : ∀ ρ, P ρ → (envHd ρ).1.length ≤ 2048 ∧ (envHd ρ).2.length ≤ 2048) :
    CtxOK ctx P (swapChunk64StepC embS (I := withAtomicSmp ctx.I₀))
      (fun _ (y : Bytes × Bytes) => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048) 1290000000 := by
  unfold swapChunk64StepC
  let swap64T : Ty ASig := .prod (B 64) (B 64)
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 500000) (Bbody := 1289500000) ?_ ?_
    (ok_trivE ctx _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hP _ hp.1) (by omega)
  · refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
    have hlen2 := hP ρ hp; rcases ρ with _ | ⟨⟨rem, acc⟩, ρ0⟩
    have hlen := fw_bytesLenK ctx 2048 (by decide) (.fst .v0) (.cons (rem, acc) ρ0) trivial
      (hlen2.1.trans (by norm_num))
    have hw0 : exprWork ctx.W.f (Expr.fst (O := AOps) .v0)
        (Env.cons (t := .prod (B 2048) (B 2048)) (rem, acc) ρ0) = 0 := rfl
    exact ⟨⟨fits_of_lt64 ctx.hw64 (by norm_num), hlen.1⟩,
      by change 0 + exprWork ctx.W.f _ _ ≤ 500000; omega, by split <;> trivial⟩
  · refine ok_bind ctx (Qa := fun _ (p : swap64T.denote) => p.1.length ≤ 64 ∧ p.2.length ≤ 64)
      (Bc := 2 ^ 24 + 32 * 39000000) (Bk := 16000000) ?_ ?_ (by omega)
    · refine ok_iter_pure ctx 32 _ _
        (fun _ _ (p : swap64T.denote) => p.1.length ≤ 64 ∧ p.2.length ≤ 64)
        (Be := 2 ^ 24) (Bb := 39000000) (by norm_num) (ctx.qFree_of_pure _ rfl rfl) ?_
        (fun _ _ => ok_pureE ctx _ rfl rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨⟨rem64, acc64⟩, ρ1⟩
          exact fw_swapPairsStepGen ℓ w Pt C K Dh encPt encT decT lam ctx 64 (by decide)
            rem64 acc64 ρ1 hp.2.1 hp.2.2)
      refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
      have hlen2 := hP ρ hp.1; rcases ρ with _ | ⟨⟨rem, acc⟩, ρ0⟩
      let ρo := Env.cons (t := .prod (B 2048) (B 2048)) (rem, acc) ρ0
      have htk := fw_bytesTakeK_4096 ctx 2048 64 (by decide) (.fst .v0) ρo trivial
        (hlen2.1.trans (by norm_num))
      have hlit := fw_bytesLitNil ctx 64 (by decide) ρo
      have hw0 : exprWork ctx.W.f (Expr.fst (O := AOps) .v0) ρo = 0 := rfl
      exact ⟨⟨htk.1, hlit.1⟩, by change exprWork ctx.W.f _ ρo + exprWork ctx.W.f _ ρo ≤ 2 ^ 24; omega,
        List.length_take_le _ _, by show ([] : Bytes).length ≤ 64; decide⟩
    · refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
      have hlen2 := hP (envTl ρ) hp.1.1; rcases ρ with _ | ⟨⟨r64, chunkSw⟩, _ | ⟨⟨remO, accO⟩, ρ0⟩⟩
      let ρc := Env.cons (t := swap64T) (r64, chunkSw)
        (Env.cons (t := .prod (B 2048) (B 2048)) (remO, accO) ρ0)
      have hdr := fw_bytesDropK_4096 ctx 2048 (by decide) (.pair (.nat 64) (.fst .v1)) ρc
        ⟨fits_of_lt64 ctx.hw64 (by norm_num), trivial⟩ (by show (64 : ℕ) ≤ 4096; norm_num)
        (hlen2.1.trans (by norm_num))
      have hcat := fw_bytesCatK ctx 2048 64 (by decide) (.pair (.snd .v1) (.snd .v0)) ρc
        ⟨trivial, trivial⟩ hlen2.2 hp.2.2
      have htk := fw_bytesTakeK_4096 ctx (2048 + 64) 2048 (by decide)
        ((embS).pureE (.bytesCat 2048 64) (.pair (.snd .v1) (.snd .v0))) ρc hcat.1
        (by change (accO ++ chunkSw).length ≤ 4096
            have h1 : accO.length ≤ 2048 := hlen2.2; have h2 : chunkSw.length ≤ 64 := hp.2.2
            rw [List.length_append]; omega)
      have hw_p1 : exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 64) (.fst .v1)) ρc = 0 := rfl
      have hw_p2 : exprWork ctx.W.f (Expr.pair (O := AOps) (.snd .v1) (.snd .v0)) ρc = 0 := rfl
      exact ⟨⟨hdr.1, htk.1⟩, by change exprWork ctx.W.f _ ρc + exprWork ctx.W.f _ ρc ≤ 16000000; omega,
        by change (((embS).pureE (.bytesDrop 2048) (.pair (.nat 64) (.fst .v1))).eval ρc).length ≤ 2048
           rw [eval_pureE]; show (remO.drop 64).length ≤ 2048
           have h1 : remO.length ≤ 2048 := hlen2.1; rw [List.length_drop]; omega,
        List.length_take_le 2048 _⟩

/-- Shared `issue1275FixEs` certificate parameterized by swap iteration `(nIter, swapStep)` and
tail-recombination expression `tailE` (covers both poly chunked-64 and atomic 1024-step). -/
private theorem ok_issue1275FixEs_gen (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (esE : Expr AOps Γ (B 2080)) {Ba : ℕ}
    (hes : CtxOK ctx P (.ret esE) (fun _ es => (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17) Ba)
    (nIter Bstep : ℕ) (hnIter : nIter < 2 ^ 40) (hBtot : 2 ^ 28 + nIter * Bstep ≤ 41600000000)
    (swapStep : Comp AOps (withAtomicSmp ctx.I₀)
      (.prod (B 2048) (B 2048) :: .prod (B 512) (.opt .bool) :: B 2080 :: Γ)
      (.prod (B 2048) (B 2048)))
    (hSwap : ∀ (P' : Env (.prod (B 2048) (B 2048) :: .prod (B 512) (.opt .bool) :: B 2080 :: Γ) → Prop),
      (∀ ρ, P' ρ → (envHd ρ).1.length ≤ 2048 ∧ (envHd ρ).2.length ≤ 2048) →
      CtxOK ctx P' swapStep (fun _ y => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048) Bstep)
    (tailE : Expr AOps (.prod (B 2048) (B 2048) :: .prod (B 512) (.opt .bool) :: B 2080 :: Γ)
      (B 2080))
    (hTail : ∀ (P' : Env (.prod (B 2048) (B 2048) :: .prod (B 512) (.opt .bool) :: B 2080 :: Γ) → Prop),
      (∀ ρ, P' ρ → (envHd ρ).2.length ≤ 2048 ∧
        (aEnc ℓ Pt (.bytes 2080) (envHd (envTl (envTl ρ)))).length ≤ 2 ^ 17) →
      CtxOK ctx P' (.ret tailE) (fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 17) (2 ^ 28)) :
    let scanT : Ty ASig := .prod (B 512) (.opt .bool)
    let errSlice : Expr AOps (B 2080 :: Γ) (B 512) :=
      (embS).pureE (.bytesTakeK 2080 512) ((embS).pureE (.bytesDrop 2080) (.pair (.nat 1536) .v0))
    let initSwap : Expr AOps (scanT :: B 2080 :: Γ) (.prod (B 2048) (B 2048)) :=
      .pair ((embS).pureE (.bytesTakeK 2080 2048) .v1) ((embS).pureE (.bytesLit 2048 []) .unit)
    CtxOK ctx P
      (.bind (.ret esE)
        (.bind (.iter 256 (.pair errSlice .none) (.ret (issue1275ScanStepE embS)))
          (.ite (.caseOpt (.snd .v0) (.bool false) .v0)
            (.bind (.iter nIter initSwap swapStep) (.ret tailE))
            (.ret .v1))))
      (fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 17) (Ba + 46500000000) := by
  intro scanT errSlice initSwap
  let swapT : Ty ASig := .prod (B 2048) (B 2048)
  refine ok_bind ctx
    (Qa := fun _ (es : (B (ℓ := ℓ) (Pt := Pt) 2080).denote) =>
      (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17)
    (Bc := Ba) (Bk := 46500000000) hes ?_ (by omega)
  refine ok_bind ctx (Qa := fun _ (p : scanT.denote) => p.1.length ≤ 512)
    (Bc := 2 ^ 28 + 256 * 2 ^ 24) (Bk := 41900000000) ?_ ?_ (by omega)
  · refine ok_iter_pure ctx 256 _ _ (fun _ _ (p : scanT.denote) => p.1.length ≤ 512)
      (Be := 2 ^ 28) (Bb := 2 ^ 24) (by norm_num) (ctx.qFree_of_pure _ rfl rfl) ?_
      (fun _ _ => ok_pureE ctx _ rfl rfl fun ρ hp hρ => by
        rcases ρ with _ | ⟨⟨rem, optB⟩, ρ1⟩
        exact fw_issue1275ScanStepE ℓ w Pt C K Dh encPt encT decT lam ctx rem optB ρ1 hρ hp.2)
    refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
    rcases ρ with _ | ⟨es, ρ0⟩; let ρe := Env.cons (t := B 2080) es ρ0
    have hesL : es.length ≤ 2 ^ 17 := by
      have := aEnc_bytes_length ℓ Pt 2080 es; have : (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17 := hp.2; omega
    have hdr := fw_bytesDropK_wide ctx 2080 (by decide)
      (.pair (.nat 1536) .v0 : Expr AOps _ (.prod .nat (B 2080))) ρe
      ⟨fits_of_lt64 ctx.hw64 (by norm_num), trivial⟩ (by show (1536 : ℕ) ≤ 4096; norm_num) hesL
    have htk := fw_bytesTakeK_wide ctx 2080 512 (by decide) (by decide)
      ((embS).pureE (.bytesDrop 2080) (.pair (.nat 1536) .v0)) ρe hdr.1
      (by rw [eval_pureE]; show (es.drop 1536).length ≤ 2 ^ 20; rw [List.length_drop]; omega)
    have hw0 : exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 1536) .v0) ρe = 0 := rfl
    exact ⟨⟨htk.1, trivial⟩,
      by change exprWork ctx.W.f _ ρe + 0 ≤ 2 ^ 28; linarith [htk.2, hdr.2, hw0],
      List.length_take_le _ _⟩
  · refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
      (Bb := 0) (Bbody := 41900000000) (ok_trivE ctx _ rfl fun _ _ _ => by split <;> trivial) ?_
      (ok_trivE ctx _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.1.2) (by omega)
    refine ok_bind ctx (Qa := fun _ (p : swapT.denote) => p.1.length ≤ 2048 ∧ p.2.length ≤ 2048)
      (Bc := 2 ^ 28 + nIter * Bstep) (Bk := 2 ^ 28) ?_
      (hTail _ fun ρ hp => by rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hp.2.2, hp.1.1.1.2⟩)
      (by omega)
    refine ok_iter_pure ctx nIter _ _
      (fun _ _ (p : swapT.denote) => p.1.length ≤ 2048 ∧ p.2.length ≤ 2048)
      (Be := 2 ^ 28) (Bb := Bstep) (by omega) (ctx.qFree_of_pure _ rfl rfl) ?_
      (fun _ _ => hSwap _ fun _ hp => hp.2)
    refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
    rcases ρ with _ | ⟨sc, _ | ⟨es, ρ0⟩⟩; let ρi := Env.cons (t := scanT) sc (.cons (t := B 2080) es ρ0)
    have hesL : es.length ≤ 2 ^ 20 := by
      have := aEnc_bytes_length ℓ Pt 2080 es; have : (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17 := hp.1.1.2; omega
    have htk := fw_bytesTakeK_wide ctx 2080 2048 (by decide) (by decide) .v1 ρi trivial hesL
    have hlit := fw_bytesLitNil ctx 2048 (by decide) (Γ := scanT :: B 2080 :: Γ) ρi
    have hwv1 : exprWork ctx.W.f (.v1 : Expr AOps (scanT :: B 2080 :: Γ) (B 2080)) ρi = 0 := rfl
    exact ⟨⟨htk.1, hlit.1⟩, by change exprWork ctx.W.f _ ρi + exprWork ctx.W.f _ ρi ≤ 2 ^ 28; omega,
      List.length_take_le _ _, by show ([] : Bytes).length ≤ 2048; decide⟩

private theorem fw_fixEs_tailCat (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (rem2 acc2 : Bytes) (sc : Bytes × Option Bool) (es : Bytes) (ρ0 : Env Γ)
    (hacc2 : acc2.length ≤ 2048) (hes : (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17) :
    let scanT : Ty ASig := .prod (B 512) (.opt .bool)
    let swapT : Ty ASig := .prod (B 2048) (B 2048)
    let ρt := Env.cons (t := swapT) (rem2, acc2) (.cons (t := scanT) sc (.cons (t := B 2080) es ρ0))
    let tail32E : Expr AOps (swapT :: scanT :: B 2080 :: Γ) (B 32) :=
      (embS).pureE (.bytesTakeK 2080 32) ((embS).pureE (.bytesDrop 2080) (.pair (.nat 2048) .v2))
    let catE : Expr AOps (swapT :: scanT :: B 2080 :: Γ) (B (2048 + 32)) :=
      (embS).pureE (.bytesCat 2048 32) (.pair (.snd .v0) tail32E)
    exprFitsW w (aEnc ℓ Pt) catE ρt ∧ exprWork ctx.W.f catE ρt ≤ 2 ^ 27 + 2 ^ 26 ∧
      (catE.eval ρt).length ≤ 2080 := by
  intro scanT swapT ρt tail32E catE
  have hesL : es.length ≤ 2 ^ 17 := by have := aEnc_bytes_length ℓ Pt 2080 es; omega
  let dropTailE : Expr AOps (swapT :: scanT :: B 2080 :: Γ) (B 2080) :=
    (embS).pureE (.bytesDrop 2080) (.pair (.nat 2048) .v2)
  have hdr := fw_bytesDropK_wide ctx 2080 (by decide)
    (.pair (.nat 2048) .v2 : Expr AOps _ (.prod .nat (B 2080))) ρt
    ⟨fits_of_lt64 ctx.hw64 (by norm_num), trivial⟩ (by show (2048 : ℕ) ≤ 4096; norm_num) hesL
  have htk := fw_bytesTakeK_wide ctx 2080 32 (by decide) (by decide) dropTailE ρt hdr.1
    (by dsimp only [dropTailE]; rw [eval_pureE]; show (es.drop 2048).length ≤ 2 ^ 20
        rw [List.length_drop]; omega)
  have htailL : (tail32E.eval ρt).length ≤ 32 := by
    change (((embS).pureE (.bytesTakeK 2080 32) dropTailE).eval ρt).length ≤ 32
    rw [eval_pureE]; exact List.length_take_le 32 _
  have hcat := fw_bytesCatK ctx 2048 32 (by decide) (.pair (.snd .v0) tail32E) ρt
    ⟨trivial, htk.1⟩ hacc2 (htailL.trans (by decide))
  have hw1 : exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 2048) .v2) ρt = 0 := rfl
  have hw2 : exprWork ctx.W.f (Expr.pair (O := AOps) (.snd .v0) tail32E) ρt =
      0 + exprWork ctx.W.f tail32E ρt := rfl
  refine ⟨hcat.1, by linarith [hcat.2, htk.2, hdr.2, hw1, hw2], ?_⟩
  change (acc2 ++ tail32E.eval ρt).length ≤ 2080; rw [List.length_append]; omega

theorem ok_issue1275FixEsC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (esE : Expr AOps Γ (B 2080)) {Ba : ℕ}
    (hes : CtxOK ctx P (.ret esE) (fun _ es => (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17) Ba) :
    CtxOK ctx P (issue1275FixEsC embS (I := withAtomicSmp ctx.I₀) esE)
      (fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 17) (Ba + 46500000000) := by
  unfold issue1275FixEsC
  refine ok_issue1275FixEs_gen ℓ w Pt C K Dh encPt encT decT lam ctx esE hes 32 1290000000
    (by norm_num) (by norm_num) _ (fun _ hP => ok_swapChunk64StepC ℓ w Pt C K Dh encPt encT decT lam ctx hP)
    _ (fun P' hP' => ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_)
  have h := hP' ρ hp; rcases ρ with _ | ⟨⟨rem2, acc2⟩, _ | ⟨sc, _ | ⟨es, ρ0⟩⟩⟩
  have hcat := fw_fixEs_tailCat ℓ w Pt C K Dh encPt encT decT lam ctx rem2 acc2 sc es ρ0 h.1 h.2
  have htkOut := fw_bytesTakeK_4096 ctx (2048 + 32) 2080 (by decide) _ _ hcat.1
    (hcat.2.2.trans (by decide))
  refine ⟨htkOut.1, by linarith [htkOut.2, hcat.2.1], ?_⟩
  rw [eval_pureE, aEnc_bytes_length]; dsimp only [AtomicPureOp.eval]
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (List.length_take_le _ _)) 1) (by decide)

private theorem ok_issue1275FixEsAtomicC
    (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (esE : Expr AOps Γ (B 2080)) {Ba : ℕ}
    (hes : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret esE)
      (fun _ es => (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17) Ba) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost.issue1275FixEsC
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) esE)
      (fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 17) (Ba + 46500000000) := by
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  unfold Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost.issue1275FixEsC
  refine ok_issue1275FixEs_gen ℓ w Pt C K Dh encPt encT decT lam ctx esE hes 1024 39000000
    (by norm_num) (by norm_num) _
    (fun P' hP' => ok_pureE ctx _ rfl rfl fun ρ hp _ => by
      have h := hP' ρ hp; rcases ρ with _ | ⟨⟨rem, acc⟩, ρ1⟩
      exact fw_swapPairsStepGen ℓ w Pt C K Dh encPt encT decT lam ctx 2048 le_rfl rem acc ρ1 h.1 h.2)
    _ (fun P' hP' => ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_)
  have h := hP' ρ hp; rcases ρ with _ | ⟨⟨rem2, acc2⟩, _ | ⟨sc, _ | ⟨es, ρ0⟩⟩⟩
  have hcat := fw_fixEs_tailCat ℓ w Pt C K Dh encPt encT decT lam ctx rem2 acc2 sc es ρ0 h.1 h.2
  refine ⟨hcat.1, hcat.2.1.trans (by norm_num), ?_⟩
  rw [aEnc_bytes_length]; exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hcat.2.2) 1) (by decide)

/-- Shared `honestExchangeFails` certificate parameterized by `(fixEsC, hFixEs)`. -/
private theorem ok_honestExchangeFails_gen (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (seedE : Expr AOps Γ BV512) (randE : Expr AOps Γ BV256) {Ba Bb : ℕ}
    (hseed : CtxOK ctx P (.ret seedE) (fun _ _ => True) Ba)
    (hrand : CtxOK ctx P (.ret randE) (fun _ _ => True) Bb)
    (fixEsC : ∀ {Δ : List (Ty ASig)}, Expr AOps Δ (B 2080) →
      Comp AOps (withAtomicSmp ctx.I₀) Δ (B 2080))
    (hFixEs : ∀ {Δ : List (Ty ASig)} {P' : Env Δ → Prop} {Bf : ℕ} (esE : Expr AOps Δ (B 2080)),
      CtxOK ctx P' (.ret esE) (fun _ es => (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17) Bf →
      CtxOK ctx P' (fixEsC esE) (fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 17)
        (Bf + 46500000000)) :
    CtxOK ctx P
      (.bind (.ret (.pair ((embS).spqrE .kem768FromSeed seedE) randE))
        (.caseOpt ((embS).spqrE .kem768Encaps1 (.pair (.fst (.fst .v0)) (.snd .v0)))
          (.ret (.bool true))
          (.ite (.not ((embS).spqrE .kem768ValidPk (.pair (.fst (.fst .v1)) (.fst (.snd (.fst .v1))))))
            (.ret (.bool true))
            (.bind (fixEsC (.fst (.snd .v0)))
              (.ret (.caseOpt ((embS).spqrE .kem768Encaps2 (.pair .v0 (.fst (.snd (.fst .v2)))))
                (.bool true)
                (.caseOpt ((embS).spqrE .kem768Decaps
                    (.pair (.snd (.snd (.fst .v3))) (.pair (.fst .v2) .v0)))
                  (.bool true)
                  (.not ((embS).pureE .bv256Eq (.pair .v0 (.snd (.snd .v3))))))))))))
      (fun _ _ => True) (Ba + Bb + 53500000000) := by
  let seedOutT : Ty ASig := .prod (B 64) (.prod (B 1152) (B 2400))
  let enc1OutT : Ty ASig := .prod (B 960) (.prod (B 2080) BV256)
  refine ok_bind ctx
    (Qa := fun _ (v : seedOutT.denote × BitVec 256) =>
      Sat (aEnc ℓ Pt) seedOutT (capShp ℓ Pt (2 ^ 17) seedOutT) v.1)
    (Bc := (Ba + 1200000000) + Bb) (Bk := 52300000000)
    (ok_postQ ctx (ok_pairE ctx _ _
      (ok_op_sat ctx (.inr .kem768FromSeed) (.spqr .kem768FromSeed) (fun h => nomatch h) rfl rfl
        (2, 512) seedE (Ba := Ba) (Bq := 1200000000)
        (ok_postQ ctx hseed (fun _ (v : BitVec 512) _ _ =>
          ⟨le_rfl, by show (BitCodec.encode v).length ≤ 512; rw [encode_bitVec_length]⟩) le_rfl)
        (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
              ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst,
              shpEncCap, BV512]; omega)
        (fun _ _ _ _ hsat => hsat)) hrand) (fun _ _ _ h => h.1) le_rfl) ?_ (by omega)
  refine ok_caseOpt ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : enc1OutT.denote) =>
      Sat (aEnc ℓ Pt) enc1OutT (capShp ℓ Pt (2 ^ 17) enc1OutT) v)
    (Be := 1200000000) (Bbody := 51100000000)
    (ok_postQ ctx (ok_op_sat ctx (.inr .kem768Encaps1) (.spqr .kem768Encaps1) (fun h => nomatch h)
      rfl rfl (capShp ℓ Pt (2 ^ 17) (B 64), (1, 256)) _ (Ba := 0) (Bq := 1200000000)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨⟨⟨_, _⟩, rnd⟩, _⟩
        exact ⟨hp.2.1, le_rfl, by show (BitCodec.encode rnd).length ≤ 256; rw [encode_bitVec_length]⟩)
      (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
            ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst,
            shpEncCap, capShp, B, BV256]; omega)
      (fun _ _ _ _ hsat => hsat)) (fun _ y _ hy => by cases y <;> exact hy) le_rfl)
    (ok_trivE ctx _ rfl fun _ _ _ => trivial) ?_ (by omega)
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 1200000000) (Bbody := 49900000000)
    (ok_notE ctx _ (ok_op_sat ctx (.inr .kem768ValidPk) (.spqr .kem768ValidPk) (fun h => nomatch h)
      rfl rfl (capShp ℓ Pt (2 ^ 17) (B 64), capShp ℓ Pt (2 ^ 17) (B 1152)) _ (Ba := 0)
      (Bq := 1200000000)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨⟨⟨_, _, _⟩, _⟩, _⟩⟩; exact ⟨hp.1.2.1, hp.1.2.2.1⟩)
      (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
            ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst,
            shpEncCap, capShp, B]; omega)
      (fun _ y _ _ _ => by cases y <;> trivial)))
    (ok_trivE ctx _ rfl fun _ _ _ => trivial) ?_ (by omega)
  refine ok_bind ctx
    (Qa := fun _ (es' : (B (ℓ := ℓ) (Pt := Pt) 2080).denote) =>
      (aEnc ℓ Pt (.bytes 2080) es').length ≤ 2 ^ 17)
    (Bc := 0 + 46500000000) (Bk := 3000000000)
    (hFixEs _ (ok_trivE ctx _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩; exact hp.1.2.2.1.2)) ?_ (by omega)
  refine ok_monoB ctx (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ ct2 => Sat (aEnc ℓ Pt) (B 128) (capShp ℓ Pt (2 ^ 17) (B 128)) ct2)
    (Be := 1200000000) (Bbody := 1200000000 + 2 ^ 20)
    (ok_postQ ctx (ok_op_sat ctx (.inr .kem768Encaps2) (.spqr .kem768Encaps2) (fun h => nomatch h)
      rfl rfl (capShp ℓ Pt (2 ^ 17) (B 2080), capShp ℓ Pt (2 ^ 17) (B 1152)) _ (Ba := 0)
      (Bq := 1200000000)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨es', _ | ⟨_, _ | ⟨⟨⟨_, _, _⟩, _⟩, _⟩⟩⟩
        exact ⟨sat_capShp_of_encode_le hPt768 (B 2080) ⟨⟩ rfl es' hp.2, hp.1.1.1.2.2.1⟩)
      (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
            ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst,
            shpEncCap, capShp, B]; omega)
      (fun _ _ _ _ hsat => hsat)) (fun _ y _ hy => by cases y <;> exact hy) le_rfl)
    (ok_trivE ctx _ rfl fun _ _ _ => trivial)
    (ok_caseOptE ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
      (Be := 1200000000) (Bbody := 2 ^ 20)
      (ok_postQ ctx (ok_op_sat ctx (.inr .kem768Decaps) (.spqr .kem768Decaps) (fun h => nomatch h)
        rfl rfl (capShp ℓ Pt (2 ^ 17) (B 2400),
          (capShp ℓ Pt (2 ^ 17) (B 960), capShp ℓ Pt (2 ^ 17) (B 128))) _ (Ba := 0)
        (Bq := 1200000000)
        (ok_trivE ctx _ rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨_, _, _⟩, _⟩, _⟩⟩⟩⟩
          exact ⟨hp.1.1.1.1.2.2.2, hp.1.1.1.2.1, hp.2⟩)
        (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
              ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst,
              shpEncCap, capShp, B]; omega)
        (fun _ _ _ _ _ => trivial)) (fun _ y _ _ => by cases y <;> trivial) le_rfl)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial)
      (ok_pureE ctx _ rfl rfl fun ρ _ hρ => by
        have hsc := fw_scalarPureOp ctx .bv256Eq rfl (.pair .v0 (.snd (.snd .v3))) ρ hρ ⟨trivial, trivial⟩
        have hw0 : exprWork ctx.W.f (.pair .v0 (.snd (.snd .v3)) : Expr AOps _ (.prod BV256 BV256)) ρ = 0 := rfl
        rw [hw0] at hsc; exact ⟨hsc.1, hsc.2.trans (by norm_num), trivial⟩))) (by omega)

theorem ok_honestExchangeFailsC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (seedE : Expr AOps Γ BV512) (randE : Expr AOps Γ BV256) {Ba Bb : ℕ}
    (hseed : CtxOK ctx P (.ret seedE) (fun _ _ => True) Ba)
    (hrand : CtxOK ctx P (.ret randE) (fun _ _ => True) Bb) :
    CtxOK ctx P (honestExchangeFailsC embS (I := withAtomicSmp ctx.I₀) seedE randE)
      (fun _ _ => True) (Ba + Bb + 53500000000) :=
  ok_honestExchangeFails_gen ℓ w Pt C K Dh encPt encT decT lam ctx hPt768 seedE randE hseed hrand
    (fun esE => issue1275FixEsC embS esE)
    (fun esE hes => ok_issue1275FixEsC ℓ w Pt C K Dh encPt encT decT lam ctx esE hes)

/-- Shared `nextKemCand` certificate parameterized by `(ps, honestFailC, hHonestFail)`. -/
private theorem ok_nextKemCand_gen (ps : PairOpsSpec ℓ w Pt C K Dh encPt encT decT lam)
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    {Ba Bb Bc : ℕ}
    (htr : CtxOK ctx P (.ret trE)
      (fun _ t => (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20) Ba)
    (hqB : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bb)
    (hrq : CtxOK ctx P (.ret rqE) (fun _ _ => True) Bc)
    (honestFailC : ∀ {Δ : List (Ty ASig)}, Expr AOps Δ BV512 → Expr AOps Δ BV256 →
      Comp AOps (withAtomicSmp ctx.I₀) Δ .bool)
    (hHonestFail : ∀ {Δ : List (Ty ASig)} {P' : Env Δ → Prop} {Bs Br : ℕ}
      (sE : Expr AOps Δ BV512) (rE : Expr AOps Δ BV256),
      CtxOK ctx P' (.ret sE) (fun _ _ => True) Bs → CtxOK ctx P' (.ret rE) (fun _ _ => True) Br →
      CtxOK ctx P' (honestFailC sE rE) (fun _ _ => True) (Bs + Br + 53500000000)) :
    CtxOK ctx P
      (.bind (.ret (.pair trE (.pair qBE rqE)))
        (let tr0 : Expr AOps _ (kemTrackT ℓ Pt) := .fst .v0
         let q0 : Expr AOps _ .bool := .fst (.snd .v0)
         .caseOpt (trE_cand tr0)
           (let v1Q := ps.getFn (trE_st tr0) q0
            let cond := Expr.and (boolEqE (ekSideIsAE embS (trE_e tr0)) q0)
              (isHeaderReceivedV1E embS v1Q)
            .ite cond
              (.caseSum (trE_c tr0) (.ret .none)
                (.caseSum .v0
                  (.bind (honestFailC .v0 (encRandBvE embS (.snd (.snd .v2))))
                    (.ret (.ite .v0 (.some (.pair .v1 (encRandBvE embS (.snd (.snd .v3))))) .none)))
                  (.ret .none)))
              (.ret .none))
           (.ret (.some .v0))))
      (fun _ _ => True) (Ba + Bb + Bc + 55000000000) := by
  let candInT : Ty ASig := .prod (kemTrackT ℓ Pt) (.prod .bool BV512)
  refine ok_bind ctx
    (Qa := fun _ (v : (kemTrackT ℓ Pt).denote × (Bool × BitVec 512)) =>
      (aEnc ℓ Pt (.bytes 32) v.1.2.2.1.1).length ≤ 2 ^ 20 ∧
      (aEnc ℓ Pt (.bytes 32) v.1.2.2.1.2).length ≤ 2 ^ 20)
    (Bc := Ba + (Bb + Bc)) (Bk := 55000000000)
    (ok_postQ ctx (ok_pairE ctx _ _ htr (ok_pairE ctx _ _ hqB hrq)) (fun _ _ _ h => h.1) le_rfl)
    ?_ (by omega)
  refine ok_caseOpt ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
    (Be := 0) (Bbody := 55000000000) (ok_trivE ctx _ rfl fun _ _ _ => by split <;> trivial) ?_
    (ok_trivE ctx _ rfl fun _ _ _ => trivial) (by omega)
  have hCondNoPt : noPtEqE (Expr.and (boolEqE (ekSideIsAE embS (trE_e (.fst .v0))) (.fst (.snd .v0)))
      (isHeaderReceivedV1E embS (ps.getFn (trE_st (.fst .v0)) (.fst (.snd .v0)))) :
      Expr AOps (candInT :: Γ) .bool) = true := by
    have h1 : noPtEqE (boolEqE (ekSideIsAE embS (trE_e (.fst .v0))) (.fst (.snd .v0)) :
        Expr AOps (candInT :: Γ) .bool) = true := rfl
    have hG := ps.get_noPtEq (trE_st (.fst .v0) : Expr AOps (candInT :: Γ) _) (.fst (.snd .v0)) rfl rfl
    have h2 : ∀ (e : Expr AOps (candInT :: Γ) (B 32)), noPtEqE e = true →
        noPtEqE (isHeaderReceivedV1E embS e) = true := fun e he => by
      change (true && ((true && noPtEqE e) && (true && true))) = true; rw [he]; rfl
    exact Bool.and_eq_true_iff.mpr ⟨h1, h2 _ hG⟩
  have hCondPure : spkPureOnlyE (Expr.and (boolEqE (ekSideIsAE embS (trE_e (.fst .v0))) (.fst (.snd .v0)))
      (isHeaderReceivedV1E embS (ps.getFn (trE_st (.fst .v0)) (.fst (.snd .v0)))) :
      Expr AOps (candInT :: Γ) .bool) = true := by
    have h1 : spkPureOnlyE (boolEqE (ekSideIsAE embS (trE_e (.fst .v0))) (.fst (.snd .v0)) :
        Expr AOps (candInT :: Γ) .bool) = true := rfl
    have hG := ps.get_pureOnly (trE_st (.fst .v0) : Expr AOps (candInT :: Γ) _) (.fst (.snd .v0)) rfl rfl
    have h2 : ∀ (e : Expr AOps (candInT :: Γ) (B 32)), spkPureOnlyE e = true →
        spkPureOnlyE (isHeaderReceivedV1E embS e) = true := fun e he => by
      change (true && ((true && spkPureOnlyE e) && (true && true))) = true; rw [he]; rfl
    exact Bool.and_eq_true_iff.mpr ⟨h1, h2 _ hG⟩
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 2 ^ 29) (Bbody := 54000000000)
    (ok_pureE ctx _ hCondNoPt hCondPure fun ρ hp hρ => by
      rcases ρ with _ | ⟨⟨t, qb, rq⟩, ρ0⟩; set ρc := Env.cons (t := candInT) (t, (qb, rq)) ρ0
      have hv1L : ((ps.getFn (trE_st (.fst .v0)) (.fst (.snd .v0))).eval ρc).length ≤ 2 ^ 20 := by
        cases qb
        · rw [ps.get_false _ _ _ rfl]; have := aEnc_bytes_length ℓ Pt 32 t.2.2.1.1
          have : (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 := hp.1.2.1
          change t.2.2.1.1.length ≤ 2 ^ 20; omega
        · rw [ps.get_true _ _ _ rfl]; have := aEnc_bytes_length ℓ Pt 32 t.2.2.1.2
          have : (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 := hp.1.2.2
          change t.2.2.1.2.length ≤ 2 ^ 20; omega
      have hu64 := fw_scalarPureOp ctx .u64ToNat rfl (trE_e (.fst .v0)) ρc hρ trivial
      have hhdr := fw_tagByteTestE ctx (ps.getFn (trE_st (.fst .v0)) (.fst (.snd .v0))) 0x3a#8 ρc hρ
        (exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) _ (ps.get_triv _ _ rfl rfl) ρc) hv1L
      have hw1 : exprWork ctx.W.f (trE_e (O := AOps) (.fst .v0)) ρc = 0 := rfl
      have hw2 : exprWork ctx.W.f (ps.getFn (trE_st (.fst .v0)) (.fst (.snd .v0))) ρc = 0 :=
        ps.get_work ctx.W.f _ _ ρc rfl rfl
      refine ⟨⟨⟨⟨⟨fits_of_lt64 ctx.hw64 (by norm_num), hu64.1⟩,
        fits_of_lt64 ctx.hw64 (by norm_num)⟩, by split <;> trivial⟩, hhdr.1⟩, ?_,
        by split <;> trivial⟩
      change (exprWork ctx.W.f ((embS).pureE .u64ToNat (trE_e (.fst .v0))) ρc + 0 + max 0 0) +
        exprWork ctx.W.f (isHeaderReceivedV1E embS (ps.getFn (trE_st (.fst .v0)) (.fst (.snd .v0)))) ρc ≤
          2 ^ 29
      unfold isHeaderReceivedV1E
      exact le_trans (Nat.add_le_add (by show exprWork ctx.W.f (sessPureOp .u64ToNat _) ρc + 0 + 0 ≤ _
                                         exact hu64.2) hhdr.2) (by rw [hw1, hw2]; norm_num))
    ?_ (ok_trivE ctx _ rfl fun _ _ _ => trivial) (by omega)
  refine ok_caseSum ctx _ _ _ (Qa := fun _ _ => True) (Qb := fun _ _ => True)
    (Be := 0) (Bbody := 54000000000) (ok_trivE ctx _ rfl fun _ _ _ => by split <;> trivial)
    (ok_trivE ctx _ rfl fun _ _ _ => trivial) ?_ (by omega)
  refine ok_caseSum ctx _ _ _ (Qa := fun _ _ => True) (Qb := fun _ _ => True)
    (Be := 0) (Bbody := 54000000000) (ok_trivE ctx _ rfl fun _ _ _ => by split <;> trivial) ?_
    (ok_trivE ctx _ rfl fun _ _ _ => trivial) (by omega)
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 0 + 2 ^ 24 + 53500000000) (Bk := 2 ^ 24)
    (hHonestFail .v0 _ (ok_trivE ctx _ rfl fun _ _ _ => trivial)
      (ok_pureE ctx _ rfl rfl fun ρ _ _ => by
        have hr := fw_encRandBvE ctx (.snd (.snd .v2)) ρ trivial
        have hw0 : exprWork ctx.W.f (Expr.snd (O := AOps) (.snd .v2)) ρ = 0 := rfl
        exact ⟨hr.1, by omega, trivial⟩))
    (ok_pureE ctx _ rfl rfl fun ρ _ _ => by
      have hr := fw_encRandBvE ctx (.snd (.snd .v3)) ρ trivial
      have hw0 : exprWork ctx.W.f (Expr.snd (O := AOps) (.snd .v3)) ρ = 0 := rfl
      exact ⟨⟨trivial, by split; exact ⟨trivial, hr.1⟩; exact trivial⟩,
        by dsimp only [exprWork, Expr.v0, Expr.v1]; omega, trivial⟩) (by omega)

theorem ok_nextKemCandC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    {Ba Bb Bc : ℕ}
    (htr : CtxOK ctx P (.ret trE)
      (fun _ t => (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20) Ba)
    (hqB : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bb)
    (hrq : CtxOK ctx P (.ret rqE) (fun _ _ => True) Bc) :
    CtxOK ctx P (nextKemCandC embS (I := withAtomicSmp ctx.I₀) trE qBE rqE)
      (fun _ _ => True) (Ba + Bb + Bc + 55000000000) :=
  ok_nextKemCand_gen ℓ w Pt C K Dh encPt encT decT lam pairOps_poly ctx trE qBE rqE htr hqB hrq
    (fun sE rE => honestExchangeFailsC embS sE rE)
    (fun sE rE hs hr => ok_honestExchangeFailsC ℓ w Pt C K Dh encPt encT decT lam ctx hPt768 sE rE hs hr)

private theorem fw_nextKemCoinsE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (c : (kemCoinsT ℓ Pt).denote) (v1Q : Bytes) (rq : BitVec 512)
    (cE : Expr AOps Γ (kemCoinsT ℓ Pt)) (v1QE : Expr AOps Γ (B 32)) (rqE : Expr AOps Γ BV512)
    (ρ : Env Γ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ)
    (hc_eq : cE.eval ρ = c) (hv_eq : v1QE.eval ρ = v1Q) (hr_eq : rqE.eval ρ = rq)
    (hfc : exprFitsW w (aEnc ℓ Pt) cE ρ) (hfv : exprFitsW w (aEnc ℓ Pt) v1QE ρ)
    (hfr : exprFitsW w (aEnc ℓ Pt) rqE ρ)
    (hwc : exprWork ctx.W.f cE ρ = 0) (hwv : exprWork ctx.W.f v1QE ρ = 0)
    (hwr : exprWork ctx.W.f rqE ρ = 0)
    (hcV : ValFitsW w (aEnc ℓ Pt) (kemCoinsT ℓ Pt) c) (hvV : ValFitsW w (aEnc ℓ Pt) (B 32) v1Q)
    (hrV : ValFitsW w (aEnc ℓ Pt) BV512 rq) (hvL : v1Q.length ≤ 2 ^ 20) :
    exprFitsW w (aEnc ℓ Pt) (nextKemCoinsE embS cE v1QE rqE) ρ ∧
      exprWork ctx.W.f (nextKemCoinsE embS cE v1QE rqE) ρ ≤ 2 ^ 30 := by
  unfold nextKemCoinsE
  let tupTy : Ty ASig := .prod (kemCoinsT ℓ Pt) (.prod (B 32) BV512)
  let argC : Expr AOps Γ tupTy := .pair cE (.pair v1QE rqE)
  let tupC : tupTy.denote := (c, (v1Q, rq))
  have harg_eq : argC.eval ρ = tupC := by
    change (cE.eval ρ, (v1QE.eval ρ, rqE.eval ρ)) = _; rw [hc_eq, hv_eq, hr_eq]
  have hwArg : exprWork ctx.W.f argC ρ = 0 := by
    change exprWork ctx.W.f cE ρ + (exprWork ctx.W.f v1QE ρ + exprWork ctx.W.f rqE ρ) = 0
    rw [hwc, hwv, hwr]
  have hc0_eval : (Expr.fst (O := AOps) (Γ := tupTy :: Γ) .v0).eval
      (Env.cons (t := tupTy) tupC ρ) = c := rfl
  cases hc0 : c with
  | inl u =>
    let ρc1 := Env.cons (t := .unit) u (.cons (t := tupTy) tupC ρ)
    have hku := fw_tagByteTestE ctx (.fst (.snd .v1)) 0x0a#8 ρc1
      ⟨trivial, ⟨hcV, hvV, hrV⟩, hρ⟩ trivial hvL
    have hwv1 : exprWork ctx.W.f (Expr.fst (O := AOps) (.snd .v1)) ρc1 = 0 := rfl
    refine ⟨⟨⟨hfc, hfv, hfr⟩, ?_⟩, ?_⟩
    · rw [harg_eq]; refine ⟨trivial, ?_⟩; rw [hc0_eval, hc0]
      exact ⟨hku.1, by cases (isKeysUnsampledV1E embS (.fst (.snd .v1))).eval ρc1 <;> trivial⟩
    · change exprWork ctx.W.f argC ρ + exprWork ctx.W.f _ (Env.cons (argC.eval ρ) ρ) ≤ 2 ^ 30
      rw [hwArg, harg_eq]; dsimp only [exprWork]; rw [hc0_eval, hc0]
      dsimp only [Sum.elim, exprWork, Expr.v0, Expr.v1, Expr.v2]; unfold isKeysUnsampledV1E
      dsimp only [ρc1, Expr.v0, Expr.v1, Expr.v2] at hku hwv1 ⊢; omega
  | inr s2 =>
    have hs2_eval : (.v0 : Expr AOps (.sum BV512 (.prod BV512 BV256) :: tupTy :: Γ) _).eval
        (Env.cons s2 (Env.cons (t := tupTy) tupC ρ)) = s2 := rfl
    cases s2 with
    | inl seed =>
      let ρc2 := Env.cons (t := BV512) seed
        (.cons (t := .sum BV512 (.prod BV512 BV256)) (.inl seed) (.cons (t := tupTy) tupC ρ))
      have hseedV : ValFitsW w (aEnc ℓ Pt) BV512 seed := by have hv := hcV; rw [hc0] at hv; exact hv
      have hhr := fw_tagByteTestE ctx (.fst (.snd .v2)) 0x3a#8 ρc2
        ⟨hseedV, hseedV, ⟨hcV, hvV, hrV⟩, hρ⟩ trivial hvL
      have her := fw_encRandBvE ctx (.snd (.snd .v2)) ρc2 trivial
      have hwv1 : exprWork ctx.W.f (Expr.fst (O := AOps) (.snd .v2)) ρc2 = 0 := rfl
      have hwv2 : exprWork ctx.W.f (Expr.snd (O := AOps) (.snd .v2)) ρc2 = 0 := rfl
      refine ⟨⟨⟨hfc, hfv, hfr⟩, ?_⟩, ?_⟩
      · rw [harg_eq]; refine ⟨trivial, ?_⟩; rw [hc0_eval, hc0]; refine ⟨trivial, ?_⟩; rw [hs2_eval]
        exact ⟨hhr.1, by cases (isHeaderReceivedV1E embS (.fst (.snd .v2))).eval ρc2
                         exact trivial; exact ⟨trivial, her.1⟩⟩
      · change exprWork ctx.W.f argC ρ + exprWork ctx.W.f _ (Env.cons (argC.eval ρ) ρ) ≤ 2 ^ 30
        rw [hwArg, harg_eq]; dsimp only [exprWork]; rw [hc0_eval, hc0]
        dsimp only [Sum.elim, exprWork]; rw [hs2_eval]
        dsimp only [Sum.elim, exprWork, Expr.v0, Expr.v1, Expr.v2]; unfold isHeaderReceivedV1E
        dsimp only [ρc2, Expr.v0, Expr.v1, Expr.v2] at hhr her hwv1 hwv2 ⊢; omega
    | inr sp =>
      refine ⟨⟨⟨hfc, hfv, hfr⟩, by
        rw [harg_eq]; refine ⟨trivial, ?_⟩; rw [hc0_eval, hc0]; refine ⟨trivial, ?_⟩
        rw [hs2_eval]; exact trivial⟩, ?_⟩
      change exprWork ctx.W.f argC ρ + exprWork ctx.W.f _ (Env.cons (argC.eval ρ) ρ) ≤ 2 ^ 30
      rw [hwArg, harg_eq]; dsimp only [exprWork]; rw [hc0_eval, hc0]
      dsimp only [Sum.elim, exprWork]; rw [hs2_eval]
      dsimp only [Sum.elim, exprWork, Expr.v0, Expr.v1, Expr.v2]; omega

/-- Unified `stepPostKemSendE` AST parameterized by `PairOpsSpec` (def-eq to both
`KemFailTrackDslBase.stepPostKemSendE embS` and `KemFailRedSendCorrCost.stepPostKemSendE`). -/
private def stepPostKemSendE_gen (ps : PairOpsSpec ℓ w Pt C K Dh encPt encT decT lam) (q : ℕ)
    {Γ : List (Ty ASig)} (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) (candE : Expr AOps Γ (.opt (.prod BV512 BV256))) :
    Expr AOps Γ (.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)) :=
  .letE (.pair trE (.pair qBE (.pair rqE candE)))
    (let tr0 : Expr AOps _ (kemTrackT ℓ Pt) := .fst .v0
     let q0 : Expr AOps _ .bool := .fst (.snd .v0)
     let rq0 : Expr AOps _ BV512 := .fst (.snd (.snd .v0))
     let cand0 : Expr AOps _ (.opt (.prod BV512 BV256)) := .snd (.snd (.snd .v0))
     let v1Q := ps.getFn (trE_st tr0) q0
     let trCandOnly := trMk (trE_e tr0) (trE_c tr0) (trE_st tr0)
       (trE_sentB tr0) (trE_sendCtr tr0) cand0
     .caseOpt (.snd ((embS).spqrE .spqrBraidSend (.pair v1Q rq0)))
       (.pair trCandOnly trCandOnly)
       (let tr1 : Expr AOps _ (kemTrackT ℓ Pt) := .fst .v1
        let q1 : Expr AOps _ .bool := .fst (.snd .v1)
        let rq1 : Expr AOps _ BV512 := .fst (.snd (.snd .v1))
        let cand1 : Expr AOps _ (.opt (.prod BV512 BV256)) := .snd (.snd (.snd .v1))
        let epIdx := Expr.sub ((embS).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1)
        let ctrTblQ := ps.getFn (trE_sendCtr tr1) q1
        let n1 := Expr.add (.tget ctrTblQ epIdx) (.nat 1)
        let newEntry : Expr AOps _ (kemSentEntryT ℓ Pt) :=
          .pair (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))) ((embS).pureE .u32OfNat n1)
        let sentB' := Expr.appendL (q + 1) (trE_sentB tr1) (.cons newEntry .nil)
        let sendCtr' := ps.setFn (trE_sendCtr tr1) q1 (.tset ctrTblQ epIdx n1)
        let st' := ps.setFn (trE_st tr1) q1 (.fst .v0)
        let c' := nextKemCoinsE embS (trE_c tr1) (ps.getFn (trE_st tr1) q1) rq1
        let trFull := trMk (trE_e tr1) c' st' sentB' sendCtr' cand1
        let trCandOnly1 := trMk (trE_e tr1) (trE_c tr1) (trE_st tr1)
          (trE_sentB tr1) (trE_sendCtr tr1) cand1
        .pair trFull trCandOnly1))

/-- Core certificate for `stepPostKemSendE_gen ps` over any `SpkLiftCtx`. -/
private theorem ok_stepPostKemSendE_gen (ps : PairOpsSpec ℓ w Pt C K Dh encPt encT decT lam)
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {L N : ℕ} (hLf : Fits w (L + 1)) (hNf : Fits w (N + 1))
    (Qlen Qlen' : List (kemSentEntryT ℓ Pt).denote → Prop)
    (hQlen_keep : ∀ xs, Qlen xs → Qlen' xs)
    (hQlen_push : ∀ xs x, Qlen xs → Qlen' ((xs ++ [x]).take (L + 1)))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) (candE : Expr AOps Γ (.opt (.prod BV512 BV256)))
    {Ba Bb Bc Bd : ℕ}
    (htr : CtxOK ctx P (.ret trE) (fun _ t =>
      Qlen t.2.2.2.1 ∧ (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
      (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
      (∀ e ∈ t.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
      (∀ i, t.2.2.2.2.1.1 i ≤ N) ∧ (∀ i, t.2.2.2.2.1.2 i ≤ N)) Ba)
    (hqB : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bb)
    (hrq : CtxOK ctx P (.ret rqE) (fun _ _ => True) Bc)
    (hcand : CtxOK ctx P (.ret candE) (fun _ _ => True) Bd) :
    CtxOK ctx P (.ret (stepPostKemSendE_gen ℓ w Pt C K Dh encPt encT decT lam ps L trE qBE rqE candE))
      (fun _ (out : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote) =>
        (ValFitsW w (aEnc ℓ Pt) (kemTrackT ℓ Pt) out.1 ∧ Qlen' out.1.2.2.2.1 ∧
          (aEnc ℓ Pt (.bytes 32) out.1.2.2.1.1).length ≤ 2 ^ 20 ∧
          (aEnc ℓ Pt (.bytes 32) out.1.2.2.1.2).length ≤ 2 ^ 20 ∧
          (∀ e ∈ out.1.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
          (∀ i, out.1.2.2.2.2.1.1 i ≤ N + 1) ∧ (∀ i, out.1.2.2.2.2.1.2 i ≤ N + 1)) ∧
        (ValFitsW w (aEnc ℓ Pt) (kemTrackT ℓ Pt) out.2 ∧ Qlen' out.2.2.2.2.1 ∧
          (aEnc ℓ Pt (.bytes 32) out.2.2.2.1.1).length ≤ 2 ^ 20 ∧
          (aEnc ℓ Pt (.bytes 32) out.2.2.2.1.2).length ≤ 2 ^ 20 ∧
          (∀ e ∈ out.2.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
          (∀ i, out.2.2.2.2.2.1.1 i ≤ N + 1) ∧ (∀ i, out.2.2.2.2.2.1.2 i ≤ N + 1)))
      (Ba + Bb + Bc + Bd + 10500000000) := by
  unfold stepPostKemSendE_gen
  let inT : Ty ASig := .prod (kemTrackT ℓ Pt) (.prod .bool (.prod BV512 (.opt (.prod BV512 BV256))))
  let braidOutT : Ty ASig := .prod (B 32) (.prod U64 (.prod (.opt (.prod U64 BV256)) (B 64)))
  let eBraidIn : Expr AOps (inT :: Γ) (.prod (B 32) BV512) :=
    .pair (ps.getFn (trE_st (.fst .v0)) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
  refine ok_letE ctx _ _
    (Qa := fun _ (v : inT.denote) =>
      Qlen v.1.2.2.2.1 ∧ (aEnc ℓ Pt (.bytes 32) v.1.2.2.1.1).length ≤ 2 ^ 20 ∧
      (aEnc ℓ Pt (.bytes 32) v.1.2.2.1.2).length ≤ 2 ^ 20 ∧
      (∀ e ∈ v.1.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
      (∀ i, v.1.2.2.2.2.1.1 i ≤ N) ∧ (∀ i, v.1.2.2.2.2.1.2 i ≤ N))
    (Ba := Ba + (Bb + (Bc + Bd))) (Bb := 10500000000)
    (ok_postQ ctx (ok_pairE ctx _ _ htr (ok_pairE ctx _ _ hqB (ok_pairE ctx _ _ hrq hcand)))
      (fun _ _ _ h => h.1) le_rfl) ?_ (by omega)
  refine ok_monoB ctx (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (bo : braidOutT.denote) =>
      Sat (aEnc ℓ Pt) braidOutT (capShp ℓ Pt (2 ^ 20) braidOutT) bo)
    (Be := 9000000000) (Bbody := 1500000000)
    (ok_sndE ctx _ (ok_postQ ctx (ok_op_sat ctx (.inr .spqrBraidSend) (.spqr .spqrBraidSend)
      (fun h => nomatch h) rfl rfl (capShp ℓ Pt (2 ^ 20) (B 32), (2, 512)) eBraidIn
      (Ba := 0) (Bq := 9000000000)
      (ok_trivE ctx eBraidIn (by
          have hG := ps.get_triv (trE_st (.fst .v0) : Expr AOps (inT :: Γ) _) (.fst (.snd .v0)) rfl rfl
          dsimp only [eBraidIn]; simp only [exprTrivFits, hG]; rfl)
        fun ρ hp _ => by
        rcases ρ with _ | ⟨⟨t, qb, rq, _⟩, _⟩
        refine ⟨?_, le_rfl, by show (BitCodec.encode rq).length ≤ 512; rw [encode_bitVec_length]⟩
        change Sat _ _ _ ((ps.getFn (trE_st (.fst .v0)) (.fst (.snd .v0))).eval _)
        cases qb
        · rw [ps.get_false _ _ _ rfl]
          exact sat_capShp_of_encode_le hPt768 (B 32) ⟨⟩ rfl t.2.2.1.1 hp.2.2.1
        · rw [ps.get_true _ _ _ rfl]
          exact sat_capShp_of_encode_le hPt768 (B 32) ⟨⟩ rfl t.2.2.1.2 hp.2.2.2.1)
      (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
            ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst,
            shpEncCap, capShp, B, BV512]; omega)
      (fun _ _ _ _ hsat => hsat))
      (fun _ y _ hy => by rcases y with ⟨_, _ | bo⟩ <;> [exact trivial; exact hy.2]) le_rfl))
    ?_ ?_) (by omega)
  · refine ok_trivE ctx _ rfl fun ρ hp hρ => ?_
    rcases ρ with _ | ⟨⟨t, _, _, cand⟩, _⟩; obtain ⟨hsb, hb1, hb2, hsfx, hc1, hc2⟩ := hp.1.2
    have hvt := hρ.1.1
    have htrC : ValFitsW w (aEnc ℓ Pt) (kemTrackT ℓ Pt)
        (t.1, (t.2.1, (t.2.2.1, (t.2.2.2.1, (t.2.2.2.2.1, cand))))) ∧
        Qlen' t.2.2.2.1 ∧ (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
        (∀ e ∈ t.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
        (∀ i, t.2.2.2.2.1.1 i ≤ N + 1) ∧ (∀ i, t.2.2.2.2.1.2 i ≤ N + 1) :=
      ⟨⟨hvt.1, hvt.2.1, hvt.2.2.1, hvt.2.2.2.1, hvt.2.2.2.2.1, hρ.1.2.2.2⟩,
        hQlen_keep _ hsb, hb1, hb2, hsfx, fun i => (hc1 i).trans (Nat.le_succ N),
        fun i => (hc2 i).trans (Nat.le_succ N)⟩
    exact ⟨htrC, htrC⟩
  · have hBodyNoPt : noPtEqE
      (let tr1 : Expr AOps (braidOutT :: inT :: Γ) (kemTrackT ℓ Pt) := .fst .v1
       let q1 : Expr AOps _ .bool := .fst (.snd .v1)
       let rq1 : Expr AOps _ BV512 := .fst (.snd (.snd .v1))
       let cand1 : Expr AOps _ (.opt (.prod BV512 BV256)) := .snd (.snd (.snd .v1))
       let epIdx := Expr.sub ((embS).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1)
       let ctrTblQ := ps.getFn (trE_sendCtr tr1) q1
       let n1 := Expr.add (.tget ctrTblQ epIdx) (.nat 1)
       let newEntry : Expr AOps _ (kemSentEntryT ℓ Pt) :=
         .pair (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))) ((embS).pureE .u32OfNat n1)
       let sentB' := Expr.appendL (L + 1) (trE_sentB tr1) (.cons newEntry .nil)
       let sendCtr' := ps.setFn (trE_sendCtr tr1) q1 (.tset ctrTblQ epIdx n1)
       let st' := ps.setFn (trE_st tr1) q1 (.fst .v0)
       let c' := nextKemCoinsE embS (trE_c tr1) (ps.getFn (trE_st tr1) q1) rq1
       let trFull := trMk (trE_e tr1) c' st' sentB' sendCtr' cand1
       let trCandOnly1 := trMk (trE_e tr1) (trE_c tr1) (trE_st tr1)
         (trE_sentB tr1) (trE_sendCtr tr1) cand1
       .pair trFull trCandOnly1) = true := by
      dsimp only
      have hG1 := ps.get_noPtEq (trE_st (.fst .v1) : Expr AOps (braidOutT :: inT :: Γ) _) (.fst (.snd .v1)) rfl rfl
      have hG2 := ps.get_noPtEq (trE_sendCtr (.fst .v1) : Expr AOps (braidOutT :: inT :: Γ) _) (.fst (.snd .v1)) rfl rfl
      have hS1 := ps.set_noPtEq (trE_st (.fst .v1) : Expr AOps (braidOutT :: inT :: Γ) _) (.fst (.snd .v1)) (.fst .v0) rfl rfl rfl
      have hS2 := ps.set_noPtEq (trE_sendCtr (.fst .v1) : Expr AOps (braidOutT :: inT :: Γ) _) (.fst (.snd .v1))
        (.tset (ps.getFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
          (.sub ((embS).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1))
          (.add (.tget (ps.getFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
            (.sub ((embS).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1))) (.nat 1)))
        rfl rfl (by simp only [noPtEqE, hG2, Bool.and_true]; rfl)
      simp only [noPtEqE, trMk, nextKemCoinsE, isKeysUnsampledV1E, isHeaderReceivedV1E,
        encRandBvE, hG1, hG2, hS1, hS2, Bool.and_true]; rfl
    have hBodyPure : spkPureOnlyE
      (let tr1 : Expr AOps (braidOutT :: inT :: Γ) (kemTrackT ℓ Pt) := .fst .v1
       let q1 : Expr AOps _ .bool := .fst (.snd .v1)
       let rq1 : Expr AOps _ BV512 := .fst (.snd (.snd .v1))
       let cand1 : Expr AOps _ (.opt (.prod BV512 BV256)) := .snd (.snd (.snd .v1))
       let epIdx := Expr.sub ((embS).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1)
       let ctrTblQ := ps.getFn (trE_sendCtr tr1) q1
       let n1 := Expr.add (.tget ctrTblQ epIdx) (.nat 1)
       let newEntry : Expr AOps _ (kemSentEntryT ℓ Pt) :=
         .pair (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))) ((embS).pureE .u32OfNat n1)
       let sentB' := Expr.appendL (L + 1) (trE_sentB tr1) (.cons newEntry .nil)
       let sendCtr' := ps.setFn (trE_sendCtr tr1) q1 (.tset ctrTblQ epIdx n1)
       let st' := ps.setFn (trE_st tr1) q1 (.fst .v0)
       let c' := nextKemCoinsE embS (trE_c tr1) (ps.getFn (trE_st tr1) q1) rq1
       let trFull := trMk (trE_e tr1) c' st' sentB' sendCtr' cand1
       let trCandOnly1 := trMk (trE_e tr1) (trE_c tr1) (trE_st tr1)
         (trE_sentB tr1) (trE_sendCtr tr1) cand1
       .pair trFull trCandOnly1) = true := by
      dsimp only
      have hG1 := ps.get_pureOnly (trE_st (.fst .v1) : Expr AOps (braidOutT :: inT :: Γ) _) (.fst (.snd .v1)) rfl rfl
      have hG2 := ps.get_pureOnly (trE_sendCtr (.fst .v1) : Expr AOps (braidOutT :: inT :: Γ) _) (.fst (.snd .v1)) rfl rfl
      have hS1 := ps.set_pureOnly (trE_st (.fst .v1) : Expr AOps (braidOutT :: inT :: Γ) _) (.fst (.snd .v1)) (.fst .v0) rfl rfl rfl
      have hS2 := ps.set_pureOnly (trE_sendCtr (.fst .v1) : Expr AOps (braidOutT :: inT :: Γ) _) (.fst (.snd .v1))
        (.tset (ps.getFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
          (.sub ((embS).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1))
          (.add (.tget (ps.getFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1)))
            (.sub ((embS).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1))) (.nat 1)))
        rfl rfl (by simp only [spkPureOnlyE, hG2, Bool.and_true]; rfl)
      simp only [spkPureOnlyE, trMk, nextKemCoinsE, isKeysUnsampledV1E, isHeaderReceivedV1E,
        encRandBvE, hG1, hG2, hS1, hS2, Bool.and_true]; rfl
    refine ok_pureE ctx _ hBodyNoPt hBodyPure fun ρ hp hρ => ?_
    rcases ρ with _ | ⟨⟨newV1, msgEp, ctOpt, sfx⟩, _ | ⟨⟨t, qb, rq, cand⟩, ρ0⟩⟩
    obtain ⟨hsb, hb1, hb2, hsfx, hc1, hc2⟩ := (by have h := hp.1.2; rwa [envTl_cons, envHd_cons] at h :
      Qlen t.2.2.2.1 ∧ (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
      (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
      (∀ e ∈ t.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
      (∀ i, t.2.2.2.2.1.1 i ≤ N) ∧ (∀ i, t.2.2.2.2.1.2 i ≤ N))
    have hbo : Sat (aEnc ℓ Pt) braidOutT (capShp ℓ Pt (2 ^ 20) braidOutT)
        (newV1, (msgEp, (ctOpt, sfx))) := by have h := hp.2; rwa [envHd_cons] at h
    have hvt := hρ.2.1.1
    let ρs := Env.cons (t := braidOutT) (newV1, (msgEp, (ctOpt, sfx)))
      (Env.cons (t := inT) (t, (qb, (rq, cand))) ρ0)
    have hv1QL : ((ps.getFn (trE_st (.fst .v1)) (.fst (.snd .v1))).eval ρs).length ≤ 2 ^ 20 := by
      cases qb
      · rw [ps.get_false _ _ _ rfl]; have := aEnc_bytes_length ℓ Pt 32 t.2.2.1.1
        change t.2.2.1.1.length ≤ 2 ^ 20; omega
      · rw [ps.get_true _ _ _ rfl]; have := aEnc_bytes_length ℓ Pt 32 t.2.2.1.2
        change t.2.2.1.2.length ≤ 2 ^ 20; omega
    have hepU64 := fw_scalarPureOp ctx .u64ToNat rfl (.fst (.snd .v0)) ρs hρ trivial
    let epIdxE : Expr AOps (braidOutT :: inT :: Γ) .nat :=
      .sub ((embS).pureE .u64ToNat (.fst (.snd .v0))) (.nat 1)
    have hepIdxF : exprFitsW w (aEnc ℓ Pt) epIdxE ρs :=
      ⟨hepU64.1, fits_of_lt64 ctx.hw64 (by norm_num)⟩
    let kVal : ℕ := (ps.getFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))).eval ρs (epIdxE.eval ρs)
    have hctrLe : kVal ≤ N := by
      dsimp only [kVal]
      cases qb <;> [rw [ps.get_false _ _ _ rfl]; rw [ps.get_true _ _ _ rfl]] <;>
        [exact hc1 _; exact hc2 _]
    have hctrTblF : exprFitsW w (aEnc ℓ Pt)
        (ps.getFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))) ρs :=
      exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) _ (ps.get_triv _ _ rfl rfl) ρs
    let n1E : Expr AOps (braidOutT :: inT :: Γ) .nat :=
      .add (.tget (ps.getFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))) epIdxE) (.nat 1)
    have hn1F : exprFitsW w (aEnc ℓ Pt) n1E ρs :=
      ⟨⟨hctrTblF, hepIdxF⟩, fits_of_lt64 ctx.hw64 (by norm_num),
        lt_of_le_of_lt (Nat.add_le_add_right hctrLe 1) hNf⟩
    have hctrBv := fw_scalarPureOp ctx .u32OfNat rfl n1E ρs hρ hn1F
    let sentBE : Expr AOps (braidOutT :: inT :: Γ) (.list (kemSentEntryT ℓ Pt)) :=
      .appendL (L + 1) (trE_sentB (.fst .v1))
        (.cons (.pair (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))) ((embS).pureE .u32OfNat n1E))
          .nil)
    let sendCtrE : Expr AOps (braidOutT :: inT :: Γ) (.prod (.tbl .nat) (.tbl .nat)) :=
      ps.setFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))
        (.tset (ps.getFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))) epIdxE n1E)
    let stE : Expr AOps (braidOutT :: inT :: Γ) (.prod (B 32) (B 32)) :=
      ps.setFn (trE_st (.fst .v1)) (.fst (.snd .v1)) (.fst .v0)
    let c'E : Expr AOps (braidOutT :: inT :: Γ) (kemCoinsT ℓ Pt) :=
      nextKemCoinsE embS (trE_c (.fst .v1)) (ps.getFn (trE_st (.fst .v1)) (.fst (.snd .v1)))
        (.fst (.snd (.snd .v1)))
    have hc'FW := fw_nextKemCoinsE ℓ w Pt C K Dh encPt encT decT lam ctx t.2.1
      ((ps.getFn (trE_st (.fst .v1)) (.fst (.snd .v1))).eval ρs) rq
      (trE_c (.fst .v1)) (ps.getFn (trE_st (.fst .v1)) (.fst (.snd .v1))) (.fst (.snd (.snd .v1)))
      ρs hρ rfl rfl rfl trivial
      (exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) _ (ps.get_triv _ _ rfl rfl) ρs) trivial
      rfl (ps.get_work ctx.W.f _ _ ρs rfl rfl) rfl hvt.2.1
      (by cases qb <;> [rw [ps.get_false _ _ _ rfl]; rw [ps.get_true _ _ _ rfl]] <;>
            [exact hvt.2.2.1.1; exact hvt.2.2.1.2])
      hρ.2.1.2.2.1 hv1QL
    let trCandE : Expr AOps (braidOutT :: inT :: Γ) (kemTrackT ℓ Pt) :=
      trMk (O := AOps) (trE_e (.fst .v1)) (trE_c (.fst .v1)) (trE_st (.fst .v1))
        (trE_sentB (.fst .v1)) (trE_sendCtr (.fst .v1)) (.snd (.snd (.snd .v1)))
    let trFullE : Expr AOps (braidOutT :: inT :: Γ) (kemTrackT ℓ Pt) :=
      trMk (O := AOps) (trE_e (.fst .v1)) c'E stE sentBE sendCtrE (.snd (.snd (.snd .v1)))
    have hfullF : exprFitsW w (aEnc ℓ Pt) (.pair trFullE trCandE) ρs :=
      ⟨⟨trivial, hc'FW.1, ps.set_fits _ _ _ ρs trivial trivial trivial,
        ⟨hLf, trivial, ⟨⟨⟨trivial, trivial⟩, hctrBv.1⟩, trivial,
          fits_of_lt64 ctx.hw64 (by show ([] : List _).length + 1 < 2 ^ 64; norm_num)⟩⟩,
        ps.set_fits _ _ _ ρs trivial trivial ⟨hctrTblF, hepIdxF, hn1F⟩, trivial⟩,
       exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) trCandE rfl ρs⟩
    have hvalOut := exprFitsW_val w (aEnc ℓ Pt) (.pair trFullE trCandE) ρs hρ hfullF
    refine ⟨hfullF, ?_, ?_, hvalOut.2, hQlen_keep _ hsb, hb1, hb2, hsfx,
        fun i => (hc1 i).trans (Nat.le_succ N), fun i => (hc2 i).trans (Nat.le_succ N)⟩
    · have hc'W : exprWork ctx.W.f c'E ρs ≤ 2 ^ 30 := hc'FW.2
      have hepW := hepU64.2; have hctrW := hctrBv.2
      have hw_pget2 : exprWork ctx.W.f (Expr.fst (O := AOps) (.snd .v0)) ρs = 0 := rfl
      have hw_ctrGet : exprWork ctx.W.f (ps.getFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))) ρs = 0 :=
        ps.get_work ctx.W.f _ _ ρs rfl rfl
      have hw_st : exprWork ctx.W.f stE ρs ≤ 0 :=
        (ps.set_work_le ctx.W.f _ _ _ ρs).trans (by change 0 + 0 + 0 ≤ 0; rfl)
      have hw_trCand : exprWork ctx.W.f trCandE ρs = 0 := rfl
      have hw_n1 : exprWork ctx.W.f n1E ρs =
          exprWork ctx.W.f (sessPureOp .u64ToNat (.fst (.snd .v0))) ρs := by
        dsimp only [n1E, epIdxE, sessionEmbed, exprWork]; rw [hw_ctrGet]; omega
      have hw_epIdx : exprWork ctx.W.f epIdxE ρs =
          exprWork ctx.W.f (sessPureOp .u64ToNat (.fst (.snd .v0))) ρs := by
        dsimp only [epIdxE, sessionEmbed, exprWork]; omega
      have hw_ctr : exprWork ctx.W.f sendCtrE ρs ≤ exprWork ctx.W.f epIdxE ρs +
          exprWork ctx.W.f n1E ρs :=
        (ps.set_work_le ctx.W.f _ _ _ ρs).trans (by
          change exprWork ctx.W.f (trE_sendCtr (.fst .v1)) ρs +
              exprWork ctx.W.f (.fst (.snd .v1)) ρs +
              (exprWork ctx.W.f (ps.getFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))) ρs +
                exprWork ctx.W.f epIdxE ρs + exprWork ctx.W.f n1E ρs) ≤ _
          rw [hw_ctrGet]; dsimp only [trE_sendCtr, exprWork, Expr.v1]; omega)
      have hw_sentB : exprWork ctx.W.f sentBE ρs = exprWork ctx.W.f (sessPureOp .u32OfNat n1E) ρs := by
        dsimp only [sentBE, trE_sentB, sessionEmbed, exprWork, Expr.v0, Expr.v1]; omega
      have hw_pair : exprWork ctx.W.f (.pair trFullE trCandE) ρs =
          (0 + (exprWork ctx.W.f c'E ρs + (exprWork ctx.W.f stE ρs +
            (exprWork ctx.W.f sentBE ρs + (exprWork ctx.W.f sendCtrE ρs + 0))))) +
          exprWork ctx.W.f trCandE ρs := rfl
      change exprWork ctx.W.f (.pair trFullE trCandE) ρs ≤ 1500000000
      rw [hw_pair, hw_sentB, hw_trCand]; rw [hw_n1] at hctrW hw_ctr; rw [hw_epIdx] at hw_ctr
      rw [hw_pget2] at hepW; omega
    · refine ⟨hvalOut.1, hQlen_push _ _ hsb, ?_, ?_, ?_, ?_, ?_⟩
      · change (aEnc ℓ Pt (.bytes 32) (stE.eval ρs).1).length ≤ 2 ^ 20
        cases qb <;> [rw [ps.set_false _ _ _ _ rfl]; rw [ps.set_true _ _ _ _ rfl]] <;>
          [exact hbo.1.2; exact hb1]
      · change (aEnc ℓ Pt (.bytes 32) (stE.eval ρs).2).length ≤ 2 ^ 20
        cases qb <;> [rw [ps.set_false _ _ _ _ rfl]; rw [ps.set_true _ _ _ _ rfl]] <;>
          [exact hb2; exact hbo.1.2]
      · intro e he; change e ∈ sentBE.eval ρs at he
        dsimp only [sentBE, trE_sentB, Expr.eval, Expr.v0, Expr.v1, Env.get, ρs] at he
        rcases List.mem_append.mp (List.mem_of_mem_take he) with he0 | he1
        · exact hsfx e he0
        · rw [List.mem_singleton] at he1; subst he1; exact hbo.2.2.2.2
      · intro i; change (sendCtrE.eval ρs).1 i ≤ N + 1
        cases qb
        · rw [ps.set_false _ _ _ _ rfl]
          change (if i = epIdxE.eval ρs then n1E.eval ρs
            else (ps.getFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))).eval ρs i) ≤ N + 1
          split; · show kVal + 1 ≤ N + 1; omega
          · rw [ps.get_false _ _ _ rfl]; exact (hc1 i).trans (Nat.le_succ N)
        · rw [ps.set_true _ _ _ _ rfl]; exact (hc1 i).trans (Nat.le_succ N)
      · intro i; change (sendCtrE.eval ρs).2 i ≤ N + 1
        cases qb
        · rw [ps.set_false _ _ _ _ rfl]; exact (hc2 i).trans (Nat.le_succ N)
        · rw [ps.set_true _ _ _ _ rfl]
          change (if i = epIdxE.eval ρs then n1E.eval ρs
            else (ps.getFn (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))).eval ρs i) ≤ N + 1
          split; · show kVal + 1 ≤ N + 1; omega
          · rw [ps.get_true _ _ _ rfl]; exact (hc2 i).trans (Nat.le_succ N)

theorem ok_stepPostKemSendE_core (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {L N : ℕ} (hLf : Fits w (L + 1)) (hNf : Fits w (N + 1))
    (Qlen Qlen' : List (kemSentEntryT ℓ Pt).denote → Prop)
    (hQlen_keep : ∀ xs, Qlen xs → Qlen' xs)
    (hQlen_push : ∀ xs x, Qlen xs → Qlen' ((xs ++ [x]).take (L + 1)))
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) (candE : Expr AOps Γ (.opt (.prod BV512 BV256)))
    {Ba Bb Bc Bd : ℕ}
    (htr : CtxOK ctx P (.ret trE) (fun _ t =>
      Qlen t.2.2.2.1 ∧ (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
      (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
      (∀ e ∈ t.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
      (∀ i, t.2.2.2.2.1.1 i ≤ N) ∧ (∀ i, t.2.2.2.2.1.2 i ≤ N)) Ba)
    (hqB : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bb)
    (hrq : CtxOK ctx P (.ret rqE) (fun _ _ => True) Bc)
    (hcand : CtxOK ctx P (.ret candE) (fun _ _ => True) Bd) :
    CtxOK ctx P (.ret (stepPostKemSendE embS L trE qBE rqE candE))
      (fun _ (out : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote) =>
        (ValFitsW w (aEnc ℓ Pt) (kemTrackT ℓ Pt) out.1 ∧ Qlen' out.1.2.2.2.1 ∧
          (aEnc ℓ Pt (.bytes 32) out.1.2.2.1.1).length ≤ 2 ^ 20 ∧
          (aEnc ℓ Pt (.bytes 32) out.1.2.2.1.2).length ≤ 2 ^ 20 ∧
          (∀ e ∈ out.1.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
          (∀ i, out.1.2.2.2.2.1.1 i ≤ N + 1) ∧ (∀ i, out.1.2.2.2.2.1.2 i ≤ N + 1)) ∧
        (ValFitsW w (aEnc ℓ Pt) (kemTrackT ℓ Pt) out.2 ∧ Qlen' out.2.2.2.2.1 ∧
          (aEnc ℓ Pt (.bytes 32) out.2.2.2.1.1).length ≤ 2 ^ 20 ∧
          (aEnc ℓ Pt (.bytes 32) out.2.2.2.1.2).length ≤ 2 ^ 20 ∧
          (∀ e ∈ out.2.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
          (∀ i, out.2.2.2.2.2.1.1 i ≤ N + 1) ∧ (∀ i, out.2.2.2.2.2.1.2 i ≤ N + 1)))
      (Ba + Bb + Bc + Bd + 10500000000) :=
  ok_stepPostKemSendE_gen ℓ w Pt C K Dh encPt encT decT lam pairOps_poly ctx hPt768 hLf hNf
    Qlen Qlen' hQlen_keep hQlen_push trE qBE rqE candE htr hqB hrq hcand

private theorem ok_stepPostKemSendE_e0Fit (ps : PairOpsSpec ℓ w Pt C K Dh encPt encT decT lam)
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {L N : ℕ} (hL : L < 2 ^ 40) (hN : N < 2 ^ 40)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) (candE : Expr AOps Γ (.opt (.prod BV512 BV256)))
    {Ba Bb Bc Bd : ℕ}
    (htr : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Ba)
    (hqB : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bb)
    (hrq : CtxOK ctx P (.ret rqE) (fun _ _ => True) Bc)
    (hcand : CtxOK ctx P (.ret candE) (fun _ _ => True) Bd) :
    CtxOK ctx P (.ret (stepPostKemSendE_gen ℓ w Pt C K Dh encPt encT decT lam ps L trE qBE rqE candE))
      (fun _ (out : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote) =>
        E0KemTrFit ℓ w Pt (N + 1) out.1 ∧ E0KemTrFit ℓ w Pt (N + 1) out.2)
      (Ba + Bb + Bc + Bd + 10500000000) :=
  ok_postQ ctx (ok_stepPostKemSendE_gen ℓ w Pt C K Dh encPt encT decT lam ps ctx hPt768
    (fits_of_lt64 ctx.hw64 (by omega)) (fits_of_lt64 ctx.hw64 (by omega))
    (fun xs => xs.length ≤ N) (fun xs => xs.length ≤ N + 1) (fun _ h => h.trans (Nat.le_succ N))
    (fun xs x h => (List.length_take_le' _ _).trans (by rw [List.length_append, List.length_singleton]; omega))
    trE qBE rqE candE
    (ok_postQ ctx htr (fun _ _ _ ⟨_, hlen, hb1, hb2, hsfx, hc1, hc2⟩ =>
      ⟨hlen, hb1, hb2, hsfx, hc1, hc2⟩) le_rfl) hqB hrq hcand)
    (fun _ _ _ ⟨h1, h2⟩ => ⟨h1, h2⟩) le_rfl

private theorem ok_stepKemFailSendPair_gen (ps : PairOpsSpec ℓ w Pt C K Dh encPt encT decT lam)
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (L N : ℕ) {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    {Bt Bq Br : ℕ} (hL : L < 2 ^ 40) (hN : N < 2 ^ 40)
    (htr : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt)
    (hqB : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hrq : CtxOK ctx P (.ret rqE) (fun _ _ => True) Br)
    (candC : ∀ {Δ : List (Ty ASig)}, Expr AOps Δ (kemTrackT ℓ Pt) → Expr AOps Δ .bool →
      Expr AOps Δ BV512 → Comp AOps (withAtomicSmp ctx.I₀) Δ (.opt (.prod BV512 BV256)))
    (hCand : ∀ {Δ : List (Ty ASig)} {P' : Env Δ → Prop} {Ba Bb Bc : ℕ}
      (tE : Expr AOps Δ (kemTrackT ℓ Pt)) (bE : Expr AOps Δ .bool) (rE : Expr AOps Δ BV512),
      CtxOK ctx P' (.ret tE) (fun _ t => (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20) Ba →
      CtxOK ctx P' (.ret bE) (fun _ _ => True) Bb → CtxOK ctx P' (.ret rE) (fun _ _ => True) Bc →
      CtxOK ctx P' (candC tE bE rE) (fun _ _ => True) (Ba + Bb + Bc + 55000000000)) :
    CtxOK ctx P
      (.bind (.ret (.pair trE (.pair qBE rqE)))
        (.bind (candC (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
          (.ret (stepPostKemSendE_gen ℓ w Pt C K Dh encPt encT decT lam ps L
            (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0))))
      (fun _ (out : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote) =>
        E0KemTrFit ℓ w Pt (N + 1) out.1 ∧ E0KemTrFit ℓ w Pt (N + 1) out.2)
      (Bt + Bq + Br + 2 ^ 36) := by
  refine ok_bind ctx
    (Qa := fun _ (v : (kemTrackT ℓ Pt).denote × (Bool × BitVec 512)) => E0KemTrFit ℓ w Pt N v.1)
    (Bc := Bt + (Bq + Br)) (Bk := 2 ^ 36)
    (ok_postQ ctx (ok_pairE ctx _ _ htr (ok_pairE ctx _ _ hqB hrq)) (fun _ _ _ h => h.1) le_rfl)
    ?_ (by omega)
  exact ok_bind ctx (Qa := fun _ (_ : Option (BitVec 512 × BitVec 256)) => True)
    (Bc := 0 + 0 + 0 + 55000000000) (Bk := 0 + 0 + 0 + 0 + 10500000000)
    (hCand (Δ := .prod (kemTrackT ℓ Pt) (.prod .bool BV512) :: Γ)
      (P' := fun ρ' => P (envTl ρ') ∧ E0KemTrFit ℓ w Pt N (envHd ρ').1)
      (Ba := 0) (Bb := 0) (Bc := 0) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
      (ok_trivE ctx _ (B := 0) rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩)
      (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
      (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial))
    (ok_stepPostKemSendE_e0Fit ℓ w Pt C K Dh encPt encT decT lam ps ctx hPt768 hL hN
      (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0
      (ok_trivE ctx _ (B := 0) rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp.1.2)
      (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
      (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
      (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)) (by omega)

theorem ok_stepKemFailSendPairC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (L N : ℕ) {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    {Bt Bq Br : ℕ} (hL : L < 2 ^ 40) (hN : N < 2 ^ 40)
    (htr : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt)
    (hqB : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hrq : CtxOK ctx P (.ret rqE) (fun _ _ => True) Br) :
    CtxOK ctx P (stepKemFailSendPairC embS L (I := withAtomicSmp ctx.I₀) trE qBE rqE)
      (fun _ (out : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote) =>
        E0KemTrFit ℓ w Pt (N + 1) out.1 ∧ E0KemTrFit ℓ w Pt (N + 1) out.2)
      (Bt + Bq + Br + 2 ^ 36) :=
  ok_stepKemFailSendPair_gen ℓ w Pt C K Dh encPt encT decT lam pairOps_poly ctx hPt768 L N
    trE qBE rqE hL hN htr hqB hrq (fun t b r => nextKemCandC embS t b r)
    (fun t b r ht hb hr => ok_nextKemCandC ℓ w Pt C K Dh encPt encT decT lam ctx hPt768 t b r ht hb hr)

theorem ok_stepKemFailSendC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (L N : ℕ) {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    {Bt Bq Br : ℕ} (hL : L < 2 ^ 40) (hN : N < 2 ^ 40)
    (htr : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt)
    (hqB : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hrq : CtxOK ctx P (.ret rqE) (fun _ _ => True) Br) :
    CtxOK ctx P (stepKemFailSendC embS L (I := withAtomicSmp ctx.I₀) trE qBE rqE)
      (fun _ (out : Bool × (kemTrackT ℓ Pt).denote) => E0KemTrFit ℓ w Pt (N + 1) out.2)
      (Bt + Bq + Br + 2 ^ 36) := by
  unfold stepKemFailSendC
  exact ok_bind ctx
    (Qa := fun _ (p : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote) =>
      E0KemTrFit ℓ w Pt (N + 1) p.1 ∧ E0KemTrFit ℓ w Pt (N + 1) p.2)
    (Bc := Bt + Bq + Br + 2 ^ 36) (Bk := 0)
    (ok_stepKemFailSendPairC ℓ w Pt C K Dh encPt encT decT lam ctx hPt768 L N trE qBE rqE hL hN htr hqB hrq)
    (ok_trivE ctx _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨trF, trC⟩, ρ0⟩
      change E0KemTrFit ℓ w Pt (N + 1)
        (if (trCandIsSomeE (O := AOps) (.fst .v0)).eval (Env.cons (trF, trC) ρ0) = true
         then (true, trC) else (false, trF)).2
      cases (trCandIsSomeE (O := AOps) (.fst .v0)).eval (Env.cons (trF, trC) ρ0) <;>
        [exact hp.2.1; exact hp.2.2]) (by omega)

/-- Atomic KemFail braid-tracker send-step certificate (`#25` `epoch0Red` & `#26` `uniformStartRed`). -/
theorem ok_stepKemFailSendAtomicC (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (L N : ℕ) {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    {Bt Bq Br : ℕ} (hL : L < 2 ^ 40) (hN : N < 2 ^ 40)
    (htr : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret trE)
      (fun _ t => E0KemTrFit ℓ w Pt N t) Bt)
    (hqB : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret qBE)
      (fun _ _ => True) Bq)
    (hrq : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret rqE)
      (fun _ _ => True) Br) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost.stepKemFailSendAtomicC
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        L trE qBE rqE)
      (fun _ (out : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote) =>
        E0KemTrFit ℓ w Pt (N + 1) out.1 ∧ E0KemTrFit ℓ w Pt (N + 1) out.2)
      (Bt + Bq + Br + 2 ^ 36) := by
  unfold Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost.stepKemFailSendAtomicC
    Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost.stepPostKemSendE
  refine ok_stepKemFailSendPair_gen ℓ w Pt C K Dh encPt encT decT lam pairOps_sm
    (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) hPt768 L N trE qBE rqE hL hN
    htr hqB hrq
    (fun t b r =>
      Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost.nextKemCandAtomicC t b r)
    (fun t b r ht hb hr => ?_)
  unfold Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost.nextKemCandAtomicC
  refine ok_nextKemCand_gen ℓ w Pt C K Dh encPt encT decT lam pairOps_sm
    (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) t b r ht hb hr
    (fun sE rE =>
      Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost.honestExchangeFailsAtomicC sE rE)
    (fun sE rE hs hr' => ?_)
  unfold Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost.honestExchangeFailsAtomicC
  exact ok_honestExchangeFails_gen ℓ w Pt C K Dh encPt encT decT lam
    (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) hPt768 sE rE hs hr'
    (fun esE =>
      Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost.issue1275FixEsC esE)
    (fun esE hes =>
      ok_issue1275FixEsAtomicC ℓ w Pt C K Dh encPt encT decT lam hLaw hWin hPt768 hCapFit esE hes)

end KemCerts

end Computational.Proofs.WordRAM.Session.SpkLeakSendKem
