/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import ProofLib.Solvers

/-!
# Unified Kind In-Transit / Inject `KCOK` & `KindReach` Core (`CompRegimeKindReachKCOK`)

Untrusted, proofs only. Consolidates shared deliver/inject `KCOK` bounds (`DlRecOK`, `dlCB`/`dlCBw`,
`DlGateOK`, `ijArmKCOK3_of`) and `KindReach` init/mirror/cap lemmas.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (KeyIndQuery QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.SM (boolEq healedByE isSomeE leN minN orE otherE pGet posSender)
open CryptoVerification.E2E.Costed (BV256 GhostStT PlainT e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B Comp Env Expr Ty atomicE2EOps
  atomicPureOps atomicSig e2eKeyIndTargetIface keyIndQT keyIndQdec keyIndRT keyIndRdec)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drIjArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (bytesEqE e2eGsEpoch e2eGsSt e2eGsTL
  e2eGsTrans e2eGsTy e2eInTransitE e2eRecCt e2eRecPos e2eRecTy e2eSafeInjE ratchetKeyAdmissibleE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (e2eDlArgT e2eR1T e2eR2T e2eR3T
  e2eTTop gsAtomicTy haltedDrIjArmC ijCoreUnlifted runLiftedIjCore wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy emptyDrvStateAtomicE initKindC
  liftLet1E mirrorClampedBodyE mirrorClampedE)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat Shp aExpr aExpr_sound
  sat_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genOpHooks overrideHooks)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra blobEqExtra_le_min
  encode_listBitVec8_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred
  shortAnsAt_kindWire_iff)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (DrReceiveKCOK GsTransWF
  IjArmKCOK3 KEOK.struct ijAcc_keok_gen ijTriv_keok sat_shpOf shpOf)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (GsWFW bLen drOO
  get_wk6Ren)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (ArmShpIn3 gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (env_eta_cons)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core (mirBody_eval_rest
  mirBody_sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCallExc
  compPureGateHooks compPureGateHooks_sound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp KCOK.bind
  KCOK.conseq KCOK.renComp KCOK.ret KCOK.sample_bv256 isPure_liftE2E liftPureAtomicExpr
  liftPureAtomicOp mkPureOp pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
  (haltedPureKindRedSat_phases_eq_lowerKindC lowerKindC lowerKindC_bind lowerKindC_ret
    lowerKindC_sample_pure lowerKindE_pure pureifyExpr_eval rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.caseOpt KEOK.pure KEOK.tabledOp KindReach ghostSnapWFW_mono kindSessHShp_le
  kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface hwPos)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  sessExcB sessPureHooks sessPureHooks_sound)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

export Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (haltedStepCtx)

/-! ## §1. In-Transit Walk `KCOK` Helpers & Curve-Check Leaf -/

theorem rk_isSome {S : Setup} {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    (modelRawTbl ℓ Pt (keyIndSpec S) MP
      (Sum.inl (Sum.inr _root_.ReductionDsl.AtomicCurveCheckOp.checkRatchetKeyOnCurve) :
        (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)).isSome = true := rfl

section Core
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "KC" => KCOK S ℓ w cap MP hWin qc Q_dom
local notation "aE" => aEnc ℓ Pt
local notation "lT" => liftTy (Pt := Pt)
local notation "lΓ" => liftCtx (Pt := Pt)
local notation "LE" => liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
  (decT := MP.sp.decT) (encT := MP.sp.encT)
local notation "TR" => (fun _ _ => True)
local notation "kT" => KEOK.struct (Q := TR) (B := 0) _ rfl (fun _ _ => trivial)
local notation "kSt" => KEOK.struct (B := 0) _ rfl

@[expose] def DlRecOK (R : ℕ) (gs : (gsAtomicTy ℓ Pt).denote) : Prop :=
  ∀ r ∈ gs.2.2.2.2.2.2.1, r.2.2.1.length ≤ R

@[expose] def dlCB (R : ℕ) : ℕ := 35 + 13 * ((9 * R + 1) / 64)
@[expose] def dlCBw (w R : ℕ) : ℕ := 35 + 13 * ((9 * R + 1) / w)

theorem dlCBw_le_dlCB {w : ℕ} (R : ℕ) (hw : 64 ≤ w) : dlCBw w R ≤ dlCB R := by
  have := Nat.div_le_div_left hw (by decide : 0 < 64) (a := 9 * R + 1)
  bound_solve [dlCBw, dlCB]

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
theorem inTransit_mem {Γ : List (Ty (e2eSig ℓ))}
    (q : ℕ) (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (qPE : Expr (drOO ℓ MP) Γ .bool)
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (ρ : Env (lΓ Γ)) {r : (lT (e2eRecTy ℓ)).denote}
    (hr : (LE (e2eInTransitE q sE qPE cE)).eval ρ = some r) :
    r ∈ ((LE sE).eval ρ).2.2.2.2.2.2.1 := by
  dsimp only [e2eInTransitE, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, liftVar, Env.get] at hr
  exact List.mem_of_mem_take (List.mem_of_find?_eq_some hr)

theorem keok_liftPure_aExpr_dyn (L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt))
    (hH : H.Sound aE) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (lΓ Γ) → Prop} (ε : Env (lΓ Γ) → AEnv (lΓ Γ))
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) (hp : ExprOps IsInlE2EOp e)
    {Q : Env (lΓ Γ) → (lT t).denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → EnvFitsW w aE ρ → EnvSat aE (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → EnvFitsW w aE ρ →
      (aExpr w (compPureGateHooks w L G Nb K H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).2)
    (hdyn : ∀ ρ, P ρ → EnvFitsW w aE ρ →
      exprWork (rkPureOpW ℓ Pt w) (liftPureAtomicExpr (Pt := Pt) e hp) ρ ≤ B)
    (hpost : ∀ ρ, P ρ → EnvFitsW w aE ρ →
      Sat aE (lT t)
        (aExpr w (compPureGateHooks w L G Nb K H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).1
        ((liftPureAtomicExpr (Pt := Pt) e hp).eval ρ) → Q ρ ((LE e).eval ρ)) :
    KE P (LE e) Q B := by
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  have hs := fun ρ h0 hρ =>
    aExpr_sound w aE _ (compPureGateHooks_sound w L G Nb K H hH) _ (ε ρ) ρ (henv ρ h0 hρ) (hok ρ h0 hρ)
  exact KEOK.pure (LE e) hp' (fun ρ h0 hρ => by rw [heq]; exact (hs ρ h0 hρ).1)
    (fun ρ h0 hρ => hpost ρ h0 hρ (hs ρ h0 hρ).2) (fun ρ h0 hρ => by rw [heq]; exact hdyn ρ h0 hρ)

theorem loopX_le_of_mem {α : Type} (K c : ℕ) (xs : List α) (f : α → ℕ) (hf : ∀ x ∈ xs, f x ≤ c) :
    loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum :=
    List.sum_le_sum (fun x hx => hf x (List.mem_of_mem_take hx))
  have hlen : (xs.take K).length ≤ K := List.length_take_le K xs
  generalize xs.take K = ys at h1 hlen ⊢
  have h2 : (ys.map (fun _ => c)).sum = ys.length * c := by list_sum_solve
  exact (h2 ▸ h1).trans (Nat.mul_le_mul_right c hlen)

theorem blobEq_rec_le_w (R : ℕ) (a b : List (BitVec 8)) (ha : a.length ≤ R) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ dlCBw w R := by
  rw [encode_listBitVec8_length a, encode_listBitVec8_length b]
  have h1 := blobEqExtra_le_min w (9 * a.length + 1) (9 * b.length + 1)
  have h2 : min (9 * a.length + 1) (9 * b.length + 1) / w ≤ (9 * R + 1) / w :=
    Nat.div_le_div_right ((Nat.min_le_left _ _).trans (by omega))
  bound_solve [dlCBw]

theorem blobEq_rec_le (R : ℕ) (hw : 64 ≤ w) (a b : List (BitVec 8)) (ha : a.length ≤ R) :
    blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ dlCB R :=
  (blobEq_rec_le_w R a b ha).trans (dlCBw_le_dlCB R hw)

omit [DecidableEq Pt] [Zero Pt] in
theorem ghostSnap_pGet {k : ℕ} (gs : (gsAtomicTy ℓ Pt).denote) (b : Bool) (h : GsWFW k gs) :
    GhostSnapWFW k (if b = true then gs.1.2 else gs.1.1) := by
  cases b <;> [exact h.1; exact h.2]

@[expose] def DlGateOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (w L Wc : ℕ) :
    Prop :=
  ∀ c : (atomicSig ℓ Pt).den (.bytes 32), bLen ℓ Pt c ≤ Wc →
    Fits w (opFitsK * w * ((sessPureHooks ℓ Pt).opIo (.bytesEq 32 32)
        ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) +
      2 ^ w * compPureCallExc L 0 3839 0 (sessPureHooks ℓ Pt) (.bytesEq 32 32)
        ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) + 1))

omit [DecidableEq Pt] [Zero Pt] in
theorem dlGate_opIo_le (c : (atomicSig ℓ Pt).den (.bytes 32)) :
    (sessPureHooks ℓ Pt).opIo (.bytesEq 32 32)
        ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) ≤
      2 * (2 * ℓ + 2 ^ 21) + 2 * AtomicSort.blocks ℓ Pt (.bytes 32) c + 4 := by
  simp only [sessPureHooks, overrideHooks, genOpHooks, fitB, AtomicPureOp.dom, AtomicPureOp.cod,
    AtomicPureOp.cost, Ty.ioCap, B, atomicSig, AtomicSort.ioCap, ite_self, PNat.val_ofNat]
  bound_solve

theorem dlGateOK_of_fits (w Wc : ℕ) (hF : Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23))) :
    DlGateOK ℓ Pt w (2 * ℓ + 2 ^ 22) Wc := by
  intro c hc
  have hexc : compPureCallExc (2 * ℓ + 2 ^ 22) 0 3839 0 (sessPureHooks ℓ Pt) (.bytesEq 32 32)
      ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) = 0 := by
    simp only [compPureCallExc, sessExcB]; omega
  have hio := dlGate_opIo_le (ℓ := ℓ) (Pt := Pt) c
  have hl := aEnc_bytes_length ℓ Pt 32 c
  have hblk : AtomicSort.blocks ℓ Pt (.bytes 32) c = (c.length + 32 - 1) / 32 := rfl
  simp only [bLen] at hc
  rw [hexc, Nat.mul_zero, Nat.add_zero]
  have h1 : (sessPureHooks ℓ Pt).opIo (.bytesEq 32 32)
      ((2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25), (AtomicSort.blocks ℓ Pt (.bytes 32) c, bLen ℓ Pt c)) + 1 ≤
      Wc + 4 * ℓ + 2 ^ 23 := by omega
  exact Nat.lt_of_le_of_lt (by simp only [opFitsK]; exact Nat.mul_le_mul_left _ h1) hF

/-! ## §2. Inject Arm `KCOK` (`ijArmKCOK3_of`) -/

omit [DecidableEq Pt] in
theorem ijRk_keok (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (Wc BRk : ℕ)
    (hqRk : ∀ x : (B 32).denote, (aE (.bytes 32) x).length ≤ Wc →
      qc.XQ (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x + 6 ≤ BRk ∧
        Q_dom (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (lΓ Γ) → Prop}
    (c : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (CryptoVerification.E2E.Costed.B 32))
    {Bc : ℕ} (hc : KE P (LE c) (fun _ x => (aE (.bytes 32) x).length ≤ Wc) Bc) :
    KE P (LE (ratchetKeyAdmissibleE c)) TR (Bc + BRk + 0) :=
  have : Inhabited Pt := ⟨0⟩
  KEOK.tabledOp hWin hℓ hcap _ (rk_isSome MP) rfl (LE c) hc
    (fun _ x _ hx => hqRk x hx) (fun _ _ _ _ _ _ _ hy _ => ⟨hy, trivial, Nat.zero_le _⟩)

abbrev ijCtx (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]

@[expose] def IjCorePre (K u Wc R : ℕ) (ρ6 : Env (ijCtx ℓ Pt)) : Prop :=
  (Sat aE _ (gsShpK ℓ Pt K) (envHd (envTl (envTl (envTl (envTl ρ6))))).1 ∧
    GsWFW u (envHd (envTl (envTl (envTl (envTl ρ6))))).1 ∧ bLen ℓ Pt (envHd ρ6).2 ≤ Wc ∧
    DlRecOK R (envHd (envTl (envTl (envTl (envTl ρ6))))).1) ∧
  Sat aE _ (gsShpK ℓ Pt K) (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1

@[expose] def ijEps6 (k : ℕ) (ρ6 : Env (ijCtx ℓ Pt)) : AEnv (ijCtx ℓ Pt) :=
  .cons (shpOf aE _ (envHd ρ6))
    (.cons (shpOf aE _ (envHd (envTl ρ6)))
      (.cons (shpOf aE _ (envHd (envTl (envTl ρ6))))
        (.cons (shpOf aE _ (envHd (envTl (envTl (envTl ρ6)))))
          (.cons (gsShpK ℓ Pt k, shpOf aE _ (envHd (envTl (envTl (envTl (envTl ρ6))))).2)
            (.cons (gsShpK ℓ Pt k,
                shpOf aE _ (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2) .nil)))))

omit [DecidableEq Pt] [Zero Pt] in
theorem envSat_ijEps6 (K u Wc R : ℕ) (ρ6 : Env (ijCtx ℓ Pt)) (h : IjCorePre K u Wc R ρ6) :
    EnvSat aE (ijEps6 K ρ6) ρ6 := by
  match ρ6, h with
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨⟨h4, _, _⟩, h5⟩ =>
    exact ⟨sat_shpOf _ _ _ rfl, sat_shpOf _ _ _ rfl, sat_shpOf _ _ _ rfl, sat_shpOf _ _ _ rfl,
      ⟨h4, sat_shpOf _ _ _ rfl⟩, ⟨h5, sat_shpOf _ _ _ rfl⟩, trivial⟩

omit [DecidableEq Pt] [Zero Pt] in
theorem keok_orE {Γ : List (Ty (e2eSig ℓ))} {P : Env (lΓ Γ) → Prop}
    (a b : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    {Qa Qb : Env (lΓ Γ) → Bool → Prop} {Ba Bb : ℕ}
    (ha : KE P (LE a) Qa Ba) (hb : KE P (LE b) Qb Bb) :
    KE P (LE (orE a b)) TR (Ba + Bb) := by
  simp only [orE, liftE2EExpr]
  exact Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.KEOK.ite
    (Qa := TR) (Q := TR) ha (KEOK.struct _ rfl fun _ _ => trivial) hb
    fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩

abbrev ijRefCtx (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [.prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem opt_elim_zero {α : Type} (o : Option α) : o.elim (0 : ℕ) (fun _ => 0) = 0 := by
  cases o <;> rfl

omit [DecidableEq Pt] [Zero Pt] in
private theorem kBind0 {Γ a b B} {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop}
    {Q : Env Γ → b.denote → Prop} {e : Expr KO Γ a} {k : Comp KO KI (a :: Γ) b}
    (he : KE P e Qa 0)
    (hk : KC (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k (fun ρ' y => Q (envTl ρ') y) B) :
    KC P (.bind (.ret e) k) Q B :=
  KCOK.conseq (KCOK.bind (KCOK.ret he) hk) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))

theorem ijCore_kcok (K u q qep Wc L R : ℕ) (Bdr : ℕ → ℕ) (BRk : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (hqRk : ∀ x : (B 32).denote, (aE (.bytes 32) x).length ≤ Wc →
      qc.XQ (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x + 6 ≤ BRk ∧
        Q_dom (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (huK : u ≤ K) (hFq : Fits w (q + qep + K + 2 ^ 33)) (hu144 : u + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 2 * ℓ + 2 ^ 23))) (hgate : DlGateOK ℓ Pt w L Wc)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr) :
    KC (IjCorePre K u Wc R)
      (liftE2ECoinComp KI rfl (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
      TR (q * dlCB R + BRk + 6 + Bdr Wc) := by
  have hw64 : 64 ≤ w := (ramWordWindow_ge64 hWin).1
  have hFu : Fits w (u + 1) := by clear hDr hqRk hgate; bound_solve [Fits]
  have hFc64 : Fits w (16 * w * (Wc + 64)) := by clear hDr hqRk hgate; bound_solve [Fits]
  simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine KCOK.conseq (KCOK.bind (Bc := 0) (Qb := TR)
      (Qa := fun _ (x : (lT (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ))).denote) =>
        Sat aE (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧
          bLen ℓ Pt x.2.2 ≤ Wc ∧ DlRecOK R x.1)
      (KCOK.ret (KEOK.struct _ rfl fun
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨⟨h4, hW, hc, hR⟩, _⟩ =>
          ⟨h4, hW, hc, hR⟩))
      (KCOK.ite (Bb := 0 + (q * dlCB R + 0 + (0 + (0 + BRk + 0)))) (Qb := TR) (Q := TR)
        ?rfc (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
        (KCOK.bind (KCOK.sample_bv256 hWin)
          (KCOK.bind (Bc := Bdr Wc)
            (Qa := fun _ (y : Option (lT (.prod GhostStT (.prod .nat (.prod .nat PlainT)))).denote) =>
              ∀ v, y = some v → GhostSnapWFW (u + 1) v.1 ∧ v.2.1 ≤ u + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
            ?drc
            (KCOK.caseOpt (Q := TR)
              (Qe := fun _ (y : Option (lT (.prod GhostStT (.prod .nat (.prod .nat PlainT)))).denote) =>
                ∀ v, y = some v → GhostSnapWFW (u + 1) v.1 ∧ v.2.1 ≤ u + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
              (KEOK.struct (B := 0) _ rfl fun ρ hp v h => by rw [env_eta_cons ρ] at h; exact hp.2 v h)
              (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
              (KCOK.ite (Bb := 0) (Qb := TR) (Q := TR) ?ltc (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
                (KCOK.ite (Bb := 0) (Qb := TR) (Q := TR) ?triv (KCOK.ret (B := 0) ?acc)
                  (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)))))))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)
  case drc =>
    refine KCOK.conseq (hDr u Wc hFu hu144 hFc64
      [BV256, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ] _
      (.pair (pGet (e2eGsSt (.fst .v1)) (.fst (.snd .v1))) (.pair (.snd (.snd .v1)) .v0)) 0
      (KEOK.struct _ rfl fun ρ hp => match ρ, hp with
        | .cons _ (.cons _ _), ⟨⟨⟨_, _, hW, hc, _⟩, _⟩, _⟩ => ⟨ghostSnap_pGet _ _ hW, hc⟩))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  case rfc =>
    have hF33 : Fits w (K + 2 ^ 33) := by clear hDr hqRk hgate; bound_solve [Fits]
    let ε : Env (lΓ (ijRefCtx ℓ)) → AEnv (lΓ (ijRefCtx ℓ)) := fun ρ =>
      .cons (gsShpK ℓ Pt K, shpOf aE _ (envHd ρ).2) (ijEps6 K (envTl ρ))
    have hEin : ∀ (ρ : Env (lΓ (ijRefCtx ℓ))),
        (IjCorePre K u Wc R (envTl ρ) ∧ Sat aE (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) (envHd ρ).1 ∧
          GsWFW u (envHd ρ).1 ∧ bLen ℓ Pt (envHd ρ).2.2 ≤ Wc ∧ DlRecOK R (envHd ρ).1) →
        EnvSat aE (ε ρ) ρ :=
      fun | .cons _ ρ6, ⟨h, hg, _⟩ => ⟨⟨hg, sat_shpOf _ _ _ rfl⟩, envSat_ijEps6 K u Wc R ρ6 h⟩
    refine keok_orE (Pt := Pt) (Γ := ijRefCtx ℓ) (Qa := TR) (Qb := TR) (Ba := 0) _ _ kT
      (keok_orE (Pt := Pt) (Γ := ijRefCtx ℓ) (Qa := TR) (Qb := TR) _ _ ?intr
        (keok_orE (Pt := Pt) (Γ := ijRefCtx ℓ) (Qa := TR) (Qb := TR) _ _ ?sinj ?rkc))
    case sinj =>
      refine CompRegimeKindCore.KEOK.not (Qa := TR) (Q := TR)
        (keok_liftPure_aExpr_dyn (Q := TR) (B := 0) L 0 3839 0 (sessPureHooks ℓ Pt)
          (sessPureHooks_sound ℓ Pt hPt) (Γ := ijRefCtx ℓ) ε (e2eSafeInjE (2 + 1) (.fst .v0))
          (by simp only [ExprOps, e2eSafeInjE, healedByE, minN, leN, e2eGsTL, e2eGsEpoch, Expr.v0, Expr.v1, and_self])
          (fun ρ hp _ => hEin ρ hp) ?_ ?_ (fun _ _ _ _ => trivial))
        fun _ _ _ _ => trivial
      · intro ρ _ _
        dsimp only [e2eSafeInjE, healedByE, minN, leN, e2eGsTL, e2eGsEpoch, Expr.v0, Expr.v1,
          liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, aExpr, AEnv.get, ε, ijEps6, gsShpK,
          kindUniformShp, liftVar, liftTy]
        simp only [AEnv.get_zero]; simp only [Fits] at hF33 ⊢; and_intros <;> first | trivial | omega
      · intro ρ _ _
        dsimp only [e2eSafeInjE, healedByE, minN, leN, e2eGsTL, e2eGsEpoch, Expr.v0, Expr.v1,
          liftPureAtomicExpr, liftPureAtomicOp, mkPureOp]
        simp only [exprWork, Nat.add_zero, max_self, opt_elim_zero, le_refl]
    case rkc =>
      exact CompRegimeKindCore.KEOK.not (Qa := TR) (Q := TR)
        (ijRk_keok (Γ := ijRefCtx ℓ) hℓ hcap Wc BRk hqRk _
          (KEOK.struct (Γ := lΓ (ijRefCtx ℓ)) _ rfl fun | .cons _ _, h => h.2.2.2.1))
        fun _ _ _ _ => trivial
    case intr =>
      simp only [isSomeE, liftE2EExpr]
      refine KEOK.caseOpt (Qe := TR) (Q := TR) (Bbody := 0)
        (keok_liftPure_aExpr_dyn L 0 3839 0 (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt)
          (Γ := ijRefCtx ℓ) ε (e2eInTransitE q (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)))
          (by simp only [ExprOps, IsInlE2EOp, boolEq, otherE, posSender, e2eRecPos, e2eRecCt,
            e2eGsTrans, e2eInTransitE, bytesEqE, Expr.v0, Expr.v1, e2ePureOp, and_self])
          (fun ρ hp _ => hEin ρ hp) ?_ ?_ (fun _ _ _ _ => trivial)) kT kT
      · intro ρ hp _
        dsimp only [boolEq, otherE, posSender, e2eRecPos, e2eRecCt, e2eGsTrans, e2eInTransitE,
          bytesEqE, Expr.v0, Expr.v1, e2ePureOp, liftPureAtomicExpr, liftPureAtomicOp, mkPureOp,
          aExpr, AEnv.get, ε, ijEps6, gsShpK, kindUniformShp, liftVar, liftTy]
        refine ⟨⟨trivial, trivial, trivial⟩, by clear hDr hqRk hgate; bound_solve [Fits], trivial,
          ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, ?_⟩
        simp only [compPureGateHooks]
        match ρ, hp with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))))), ⟨_, _, _, hc, _⟩ =>
          simp only [AEnv.get_zero, AEnv.get_succ]; dsimp only [envHd, envTl, shpOf]; exact hgate _ hc
      · intro ρ hp _
        match ρ, hp with
        | .cons x _, ⟨_, _, _, _, hR⟩ =>
          dsimp only [boolEq, otherE, posSender, e2eRecPos, e2eRecCt, e2eGsTrans, e2eInTransitE,
            bytesEqE, Expr.v0, Expr.v1, e2ePureOp, liftPureAtomicExpr, liftPureAtomicOp, mkPureOp]
          simp only [exprWork, Nat.zero_add, Nat.add_zero]
          dsimp only [Expr.eval, liftVar, Env.get]
          refine loopX_le_of_mem q (dlCB R) _ _ fun r hr => ?_
          have hb := blobEq_rec_le R hw64 r.2.2.1 x.2.2 (hR r hr)
          dsimp only [rkPureOpW]; rwa [max_self, Nat.zero_add]
  case ltc =>
    have hp : ExprOps IsInlE2EOp (O := drOO ℓ MP)
        (Γ := [.prod GhostStT (.prod .nat (.prod .nat PlainT)),
          .opt (.prod GhostStT (.prod .nat (.prod .nat PlainT))),
          BV256, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
        (.lt (.nat (qep + 1)) (.fst (.snd .v0))) := by simp only [ExprOps, Expr.v0, and_self]
    have hp' := isPure_liftE2E (Pt := Pt) _ hp
    have heq := pureifyExpr_liftE2EExpr (Pt := Pt) _ hp hp'
    have hFq1 : Fits w (qep + 1) := by simp only [Fits] at hFq ⊢; omega
    exact KEOK.pure (Q := TR) (B := 0) _ hp'
      (fun _ _ _ => by rw [heq]; simp only [liftPureAtomicExpr, Expr.v0, exprFitsW]; exact ⟨hFq1, trivial⟩)
      (fun _ _ _ => trivial)
      (fun _ _ _ => by rw [heq]; simp only [liftPureAtomicExpr, Expr.v0, exprWork]; omega)
  case triv =>
    exact ijTriv_keok K q qep hPt hFq fun _ h =>
      ⟨h.1.1.1.1.1.2.1, (h.1.2 _ rfl).2.1.trans (Nat.succ_le_succ huK), (h.1.2 _ rfl).2.2⟩
  case acc =>
    exact ijAcc_keok_gen K q hPt (by clear hDr hqRk hgate; bound_solve [Fits]) .zero (.succ (.succ (.succ .zero)))
      fun ρ h => by
        have hg := h.1.1.1.1.1.1.2.1
        match ρ, hg with | .cons _ (.cons _ (.cons _ (.cons _ _))), hg => exact hg

theorem runLiftedIjCore_kcok (K u q qep Wc L R : ℕ) (Bdr : ℕ → ℕ) (BRk : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (hqRk : ∀ x : (B 32).denote, (aE (.bytes 32) x).length ≤ Wc →
      qc.XQ (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x + 6 ≤ BRk ∧
        Q_dom (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (huK : u ≤ K) (hFq : Fits w (q + qep + K + 2 ^ 33)) (hu144 : u + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 2 * ℓ + 2 ^ 23))) (hgate : DlGateOK ℓ Pt w L Wc)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {ijArgE : Expr KO Γ (.prod .bool (B 32))} {B0 : ℕ}
    (hgs : KE P (.pair gsE ijArgE)
      (fun _ x => (Sat aE (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧
        DlRecOK R x.1) ∧ bLen ℓ Pt x.2.2 ≤ Wc) B0) :
    KC P (runLiftedIjCore KI rfl q qep gsE ijArgE) TR (B0 + (q * dlCB R + BRk + 6 + Bdr Wc)) := by
  unfold runLiftedIjCore
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod .bool (B 32))).denote) =>
      (Sat aE (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧ DlRecOK R x.1) ∧ bLen ℓ Pt x.2.2 ≤ Wc)
    (KCOK.ret hgs) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h) le_rfl
  refine kBind0 (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat aE (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧ DlRecOK R x.1)
    (kSt fun | .cons _ _, ⟨_, hx⟩ => hx.1) ?_
  refine kBind0 (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat aE (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧ DlRecOK R x.1)
    (kSt fun | .cons _ _, ⟨_, hx⟩ => hx) ?_
  iterate 3 refine kBind0 (Qa := TR) kT ?_
  refine kBind0 (Qa := fun _ (x : (Ty.prod .bool (B 32)).denote) => bLen ℓ Pt x.2 ≤ Wc)
    (kSt fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))), ⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => hx.2) ?_
  refine KCOK.renComp wk6Ren (ijCore_kcok K u q qep Wc L R Bdr BRk hℓ hcap hqRk hPt huK hFq hu144 hFc hgate hDr) fun ρ' h hf => ?_
  match ρ', h, hf with
  | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
      ⟨⟨⟨⟨⟨⟨⟨_, _⟩, h2⟩, h3⟩, _⟩, _⟩, _⟩, hb⟩, hf =>
    exact ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))),
      ⟨⟨h3.1, h3.2.1, hb, h3.2.2⟩, h2.1⟩,
      ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, trivial⟩,
      get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

theorem ijArmKCOK3_of (Bdr BRk : ℕ → ℕ) (hℓ : ℓ < 10 ^ 6)
    (hqRk : ∀ Wc (x : (B 32).denote), (aE (.bytes 32) x).length ≤ Wc →
      qc.XQ (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x + 6 ≤ BRk Wc ∧
        Q_dom (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr) :
    IjArmKCOK3 S ℓ Pt MP w hWin cap qc Q_dom
      (fun ℓ' q _ Wc => q * dlCB (2 * ℓ' + 130000) + BRk Wc + 6 + Bdr Wc) := by
  intro K u k_sh q qep Wc hcap huK _ hu144 hFq hFc Γ P gsE shE argE Bin hin
  have hFc2 : Fits w (16 * w * (Wc + 2 * ℓ + 2 ^ 23)) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by bound_solve)) hFc
  unfold haltedDrIjArmC
  refine KCOK.conseq (KCOK.bind (Qb := TR)
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool (B 32)))).denote) =>
      ArmShpIn3 ℓ K u k_sh x.1 x.2.1 ∧ (aE (.bytes 32) x.2.2.2).length ≤ Wc ∧ GsTransWF ℓ x.1)
    (KCOK.ret hin)
    (KCOK.bind (Qa := TR) (Qb := TR)
      (runLiftedIjCore_kcok K u q qep Wc (2 * ℓ + 2 ^ 22) (2 * ℓ + 130000) Bdr (BRk Wc) hℓ
        (by omega) (hqRk Wc) hPt huK hFq hu144 hFc2 (dlGateOK_of_fits (ℓ := ℓ) (Pt := Pt) w Wc hFc) hDr
        (B0 := 0) (kSt fun | .cons _ _, ⟨_, hx⟩ => ⟨⟨hx.1.1.1, hx.1.1.2, hx.2.2⟩, hx.2.1⟩))
      (KCOK.ret kT)))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by dsimp only; omega)
end Core

/-! ## §3. `KindReach` Core Caps, Init & Mirror Preservation -/

theorem KindReach.prin_pk_le {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart qTot m : ℕ}
    {Pt : Type} [BitCodec Pt] {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReach S ℓ nIO b qStart qTot m s) :
    ∀ x ∈ s.1.1.1,
      List.length (α := UInt8) x.2 ≤ 2 ^ 14 ∧ List.length (α := UInt8) x.2 ≤ 14563 := by
  intro x hx
  have hbits : (aEnc ℓ Pt (.pbytes 32) x.2).length ≤ 2 ^ 17 := (h.2.1.1.1.2 x hx).2.2
  rw [aEnc_pbytes_length ℓ Pt 32 x.2] at hbits
  bound_solve

theorem compKindAnsPred_keyInd_encode_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (kqV : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) (krV : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote)
    (hA : compKindAnsPred S ℓ Pt MP w hw (2 ^ 17) (.inl (.inr (.inr .keyInd))) kqV krV) :
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) krV)).length ≤ 2 ^ 17 :=
  (shortAnsAt_kindWire_iff S ℓ Pt (fun _ => 2 ^ 17)
    ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inr (.inr .keyInd))) kqV)
    ((compKindBij S ℓ Pt MP w hw).ansFwd (.inl (.inr (.inr .keyInd))) kqV krV)).1 hA

theorem bhDomain_ki_encode_le {S : Setup} {ℓ nIO : ℕ} (kq : KeyIndQuery S)
    (hQ : (BitCodec.encode (.inl (.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO) :
    (BitCodec.encode kq).length ≤ nIO := by
  change (false :: false :: BitCodec.encode kq).length ≤ nIO at hQ
  list_solve

private theorem satNil {S₀ : _root_.ReductionDsl.Sig}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {t : Ty S₀} {s : Shp (.list t)} :
    Sat enc (.list t) s [] :=
  ⟨Nat.zero_le _, fun _ hx => absurd hx List.not_mem_nil⟩

private theorem mem_gsupp_wireEval_bind {S₀ : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S₀ T} {A : AnsPred I} {Γ t₁ t₂}
    {c₁ : Comp O I Γ t₁} {c₂ : Comp O I (t₁ :: Γ) t₂} {ρ : Env Γ} {y : t₂.denote}
    (h : y ∈ gsupp I A (wireEval (.bind c₁ c₂) ρ)) :
    ∃ x ∈ gsupp I A (wireEval c₁ ρ), y ∈ gsupp I A (wireEval c₂ (.cons x ρ)) :=
  mem_gsupp_bind h

private theorem mem_gsupp_wireEval_ret {S₀ : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface S₀ T} {A : AnsPred I} {Γ t} {e : Expr O Γ t}
    {ρ : Env Γ} {y : t.denote} (h : y ∈ gsupp I A (wireEval (.ret e) ρ)) : y = e.eval ρ :=
  mem_gsupp_pure h

private theorem haltedPureKindRedSat_init_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    @Eq (Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w (hwPos hWin))
        [.unit] (.prod .unit (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))))
      (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).init
      (lowerKindC S ℓ MP w (hwPos hWin)
        (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil))))) :=
  (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP qep w hWin b qStart qDR qInst).1

section
attribute [local irreducible] wireEval

theorem kindReach_init_holds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst qTot : ℕ)
    (A : AnsPred (compKindIface S ℓ Pt MP w (hwPos hWin))) :
    let J := compKindIface S ℓ Pt MP w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
    ∀ v ∈ gsupp J A (wireEval Rk.init (.cons () .nil)),
      KindReach S ℓ nIO b qStart qTot qTot v.2 := by
  intro J Rk v hv
  let hw := hwPos hWin
  let v' : Unit × ((drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) := v
  have hv' : v' ∈ gsupp J A (wireEval
      (lowerKindC S ℓ MP w hw
        (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil))) :
          Comp _ _ [.unit] (.prod .unit (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))))
      (.cons () .nil)) := by
    rw [← haltedPureKindRedSat_init_eq S ℓ MP qep w hWin b qStart qDR qInst]; exact hv
  change KindReach S ℓ nIO b qStart qTot qTot v'.2
  rw [lowerKindC_bind, initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ MP w hw _ .unit (by trivial), lowerKindC_ret,
    lowerKindE_pure S ℓ MP w hw _ (by simp [ExprOps, emptyDrvStateAtomicE]),
    lowerKindC_ret, lowerKindE_pure S ℓ MP w hw _ (by trivial)] at hv'
  obtain ⟨_, hdrv, hvRet⟩ := mem_gsupp_wireEval_bind hv'
  obtain ⟨_, _, hdrvRet⟩ := mem_gsupp_wireEval_bind hdrv
  rw [mem_gsupp_wireEval_ret hdrvRet] at hvRet; rw [mem_gsupp_wireEval_ret hvRet]
  erw [pureifyExpr_eval, pureifyExpr_eval]
  simp only [emptyDrvStateAtomicE, Expr.eval, Env.get]
  exact ⟨le_rfl,
    ⟨⟨satNil, satNil, satNil, satNil⟩, satNil, ⟨satNil, satNil⟩, satNil, satNil,
      ⟨trivial, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil⟩,
      trivial, trivial⟩,
    fun _ hd => absurd hd List.not_mem_nil,
    ⟨Nat.zero_le _, fun _ hx => absurd hx List.not_mem_nil⟩,
    fun _ hsh => absurd hsh List.not_mem_nil⟩

end

theorem kindReach_mirror_holds {Pt : Type} [BitCodec Pt]
    {S : Setup} (hS : SetupFits32 S) {ℓ nIO : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget) (qStart qTot m : ℕ)
    {t2 : Ty (atomicSig ℓ Pt)} {Γ0 : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: keyIndQT (ℓ := ℓ) (Pt := Pt) S :: t2 ::
      .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0))
    (hm : m < qTot)
    (hR : KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ .zero)))))
    (hq : (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ nIO)
    (hr : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get .zero))).length ≤ 2 ^ 17) :
    KindReach S ℓ nIO b qStart qTot m
      ((mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) (.fst .v3) .v1 .v0).eval ρ,
       (ρ.get (.succ (.succ (.succ .zero)))).2) := by
  let b_on := onlineClampedBudget b
  let k := qTot - (m + 1)
  let s := ρ.get (.succ (.succ (.succ .zero)))
  have hev : (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) b_on (.fst .v3) .v1 .v0).eval ρ =
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (mirrorClampedBodyE (ℓ := ℓ) S b_on)).eval
        (Env.cons (s.1, (ρ.get (.succ .zero), ρ.get .zero)) Env.nil) := by
    simp only [mirrorClampedE, liftLet1E, Expr.eval]; exact Expr.wkTop1_eval _ _ _
  rw [hev]
  obtain ⟨_, hdrv, hgs, hsh, htr⟩ := hR
  have hsat := mirBody_sat (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S hS b_on nIO
    (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1) k
    (Env.cons (s.1, (ρ.get (.succ .zero), ρ.get .zero)) Env.nil) hdrv hq hr
  rw [← show qTot - m = k + 1 by dsimp only [k]; omega] at hsat
  have hrest := mirBody_eval_rest (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S b_on
    (Env.cons (s.1, (ρ.get (.succ .zero), ρ.get .zero)) Env.nil)
  have hk_le : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  exact ⟨by omega, hsat,
    fun d hd gs hgs0 => let hd' : d ∈ s.1.2.2.2.1 := hrest ▸ hd
      ⟨ghostSnapWFW_mono hk_le (hgs d hd' gs hgs0).1, ghostSnapWFW_mono hk_le (hgs d hd' gs hgs0).2⟩,
    sat_mono (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) _ _ _ ⟨min_le_min_left _ hk_le, kindSessHShp_le ℓ hk_le⟩ hsh,
    htr⟩

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK
