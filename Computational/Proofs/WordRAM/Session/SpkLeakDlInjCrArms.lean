/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit  -- proof-setup: allow-public-import SpkLeakCrArmCert, SpkLeakDlArmCert, SpkLeakIjArmCert, e0FindStepB, e0IjRefuseB, e0IjScanB appear in public arm certs and budgets
public import Computational.Proofs.WordRAM.Session.SpkLeakSimReach  -- proof-setup: allow-public-import compatibility re-export of SpkLeakSimReach namespace for downstream callers
public import Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm  -- proof-setup: allow-public-import compatibility re-export of SpkEpoch0DlArm namespace for downstream callers
public import Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse  -- proof-setup: allow-public-import compatibility re-export of SpkEpoch0InjRefuse namespace for downstream callers
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.DynSpkRegimeKemDl
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith

/-!
# `Session/SpkLeakDlInjCrArms`

**Not trusted.** Arm 2 (`.dl`), Arm 3 (`.ij`), and Arm 4 (`.cr`) `SessOK` certificates for ledger
leaf `#27` (`SESS-SPK-3`, `v1SpkHaltedTier1.spkLeakRed`) over `spkPtPrfLiftCtx`, delegating the
shared corrupt skeleton to `SpkEpoch0CorrArm.e0CrArm_gen` and the reverse wire scan / KemFail
deliver tracker steps to `DynSpkRegimeKemDl`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (boolEq orE otherE pGet posEq posEpoch posIdx posSender posTy sendsInE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (B BV256 Comp Env Expr GhostStT Ty atomicSessionOps atomicSig extractPtPrfIface
  recvResultT)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eChallContainsE
  e2eCompContainsE e2eCorrAllowedE e2eCorrOKE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch
  e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSetWin e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin
  e2eInTransitE e2eInWindowE e2eRecPos e2eRecTy e2eTrivialE recvResultAccE recvResultRejE smRCorrE
  smRRecvE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 liftCompCoins
  liftCtx liftExpr liftTy wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (smRATy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (findRevHonestWiresIdxE
  spkDlArmHaltedC spkHaltedStTy)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemOnDeliverPostE
  kemSessionTrackT kemTrackT sessionEmbed stepKemFailDeliverE)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (dlPostE2EE dlPreE2EE
  ijPostE2EE ijPreE2EE spkDlArmC spkIjArmC)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW env_get_zero
  exprFitsW_of_trivFits exprWork_le_zero_of_noOp ok_bind ok_caseOptE ok_caseSum ok_iteE ok_letE
  ok_monoB ok_noOpE ok_pairE ok_postQ ok_pureE ok_trivE)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_receiveSpkAtomicC)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit (E0GsFit E0KemTrFit E0RecFit
  E0RespFit E0TrackFit SpkLeakCrArmCert SpkLeakDlArmCert SpkLeakIjArmCert e0Blob e0CrArm_gen
  e0FindStepB e0Grow e0IjRefuseB e0IjRefuseCondE e0IjRefuse_ok e0IjScanB e0IjScanB_le e0KemDlB
  e0KemTrFit_of_trackFit e0TrackFit_blob e0TrackFit_post e0_inTransit_mem eval_liftExpr_pair
  exprConstMax exprFitsW_of_shapeOK fw_e2eAcceptE fw_e2eTrivialA fw_inTransitScan spkCrA spkCtx)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx smRBits_length_le_spkSessRespCap)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

local macro "sl_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, smRCorrE, smRRecvE, recvResultRejE,
    recvResultAccE, e2eGsWin, e2eGsSt, e2eGsSetWin, e2eGsMk, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eGsTL,
    e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, e2eCorrAllowedE,
    e2eCorrOKE, e2eInWindowE, e2eCompContainsE, e2eChallContainsE, e2eRecPos,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecComp, sendsInE, posEq, posEpoch,
    posSender, posIdx, pGet, orE, otherE, boolEq, max_le_iff, Nat.zero_le, true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

local macro "sl_fit" h:term : term =>
  `(exprFitsW_of_shapeOK _ _ rfl (fits_le40 $h (by sl_cmax)) _)

/-! ## §1. Arm 4 (`spkLeakCrArm_cert`) & Delegated Reverse-Scan / KemFail Deliver Steps -/

section Delegated

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sEmb" => sessionEmbed ℓ Pt C K Dh encPt encT decT lam

/-- **Arm 4 certificate** (`spkCrA` / `drCrArmC`) for `#27`: 100% op-free (`Barm = 0`). -/
theorem spkLeakCrArm_cert (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) {q : ℕ} (hq : q < 2 ^ 40) :
    SpkLeakCrArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q 0 :=
  fun _ _ _ hN _ =>
    let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    e0CrArm_gen ctx (Bref := 0) hN (fun _ hP => hP) _
      (ok_noOpE ctx _ rfl fun _ _ _ => ⟨sl_fit ctx.hw64, by split <;> trivial⟩) le_rfl

/-- Word fit + `n`-free work + bound for `HaltedSpkLeakProgSub.findRevHonestWiresIdxE`. -/
theorem fw_spkFindRevHonestWiresIdxE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {q n : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool))) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) (ρ : Env Γ) {Bl Bq Bw : ℕ}
    (hl : exprFitsW w (aEnc ℓ Pt) wiresE ρ ∧ exprWork ctx.W.f wiresE ρ ≤ Bl ∧
      ∀ x ∈ wiresE.eval ρ, (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ)
    (hqB : exprFitsW w (aEnc ℓ Pt) qBE ρ ∧ exprWork ctx.W.f qBE ρ ≤ Bq)
    (hwE : exprFitsW w (aEnc ℓ Pt) wE ρ ∧ exprWork ctx.W.f wE ρ ≤ Bw ∧
      (aEnc ℓ Pt (.bytes 32) (wE.eval ρ)).length ≤ n) :
    exprFitsW w (aEnc ℓ Pt) (findRevHonestWiresIdxE C K Dh encPt encT decT lam q wiresE qBE wE) ρ ∧
    exprWork ctx.W.f (findRevHonestWiresIdxE C K Dh encPt encT decT lam q wiresE qBE wE) ρ ≤
      Bl + (Bq + Bw) + q * e0FindStepB ℓ ∧
    ∀ j, (findRevHonestWiresIdxE C K Dh encPt encT decT lam q wiresE qBE wE).eval ρ = some j →
      j < q :=
  DynSpkRegimeKemDl.fw_findRevHonestWiresIdx_poly ctx hq hℓ hnW wiresE qBE wE ρ hl hqB hwE

/-- `stepKemFailDeliverE sEmb` preserves `E0KemTrFit N` within `Bt + Bq + Bj + 2 ^ 35`. -/
theorem ok_stepKemFailDeliverPolyE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (L N : ℕ) (hL : L < 2 ^ 40)
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (jE : Expr AOps Γ .nat)
    {Bt Bq Bj : ℕ}
    (ht : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt)
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jE) (fun _ _ => True) Bj) :
    CtxOK ctx P (.ret (stepKemFailDeliverE sEmb L trE qBE jE))
      (fun _ t => E0KemTrFit ℓ w Pt N t) (Bt + Bq + Bj + 2 ^ 35) :=
  DynSpkRegimeKemDl.ok_stepKemFailDeliverPolyE ctx L N hL trE qBE jE ht hq hj

/-- `kemOnDeliverPostE sEmb` preserves `E0KemTrFit N` within `Bq + Bj + Br + Bt + e0KemDlB`. -/
theorem ok_kemOnDeliverPostPolyE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (L N : ℕ) (hL : L < 2 ^ 40)
    (qBE : Expr AOps Γ .bool) (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) {Bq Bj Br Bt : ℕ}
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jOptE) (fun _ _ => True) Bj)
    (hr : CtxOK ctx P (.ret rrOptE) (fun _ _ => True) Br)
    (ht : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt) :
    CtxOK ctx P (.ret (kemOnDeliverPostE sEmb L qBE jOptE rrOptE trE))
      (fun _ t => E0KemTrFit ℓ w Pt N t) (Bq + Bj + Br + Bt + e0KemDlB) :=
  DynSpkRegimeKemDl.ok_kemOnDeliverPostPolyE ctx L N hL qBE jOptE rrOptE trE hq hj hr ht

end Delegated

/-! ## §2. Shared Receive-Arm Skeleton (`ok_spkRecvArm`) & Arm 2/3 Certificates -/

section RecvArms

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

private abbrev recvInT (ℓ : ℕ) : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
  .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))

private abbrev recvQuadT (ℓ : ℕ) : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
  .prod CryptoVerification.E2E.Costed.GhostStT
    (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))

private abbrev recvSumL (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))

private abbrev recvOutT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))

private abbrev recvRootT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))

/-- Unified `SessOK` combinator for `spkDlArmC` and `spkIjArmC` (`pre → draw256 → receiveSpkAtomicC
→ post`). -/
private theorem ok_spkRecvArm {n e N Bpre : ℕ} (he1 : 1 ≤ e) (hN : N < 2 ^ 40) (he : e ≤ N)
    (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    {midE2E postInT : Ty ESig}
    (Qmid : (liftTy (Pt := Pt) midE2E).denote → Prop)
    (Qpost : (liftTy (Pt := Pt) postInT).denote → Prop)
    (preE : Expr EOps [recvInT ℓ] (.sum (.prod (CryptoVerification.E2E.Costed.smRT
        CryptoVerification.E2E.Costed.GhostStT) (e2eGsTy ℓ)) midE2E))
    (postE : Expr EOps [postInT] (.prod (CryptoVerification.E2E.Costed.smRT
        CryptoVerification.E2E.Costed.GhostStT) (e2eGsTy ℓ)))
    (stE : Expr AOps [BV256, liftTy (Pt := Pt) midE2E, recvRootT ℓ Pt] GhostStT)
    (hstTriv : Computational.Proofs.WordRAM.Session.SpkDrSimCombinators.exprTrivFits stE = true)
    (hstOK : ∀ (r : BV256.denote) (y : (liftTy (Pt := Pt) midE2E).denote) (v0 : (recvRootT ℓ Pt).denote),
      Qmid y → GhostSnapTightW ℓ Pt e (stE.eval (.cons r (.cons y (.cons v0 .nil)))))
    (postArgE : Expr AOps [liftTy (Pt := Pt) (drRecvOutT ℓ), BV256, liftTy (Pt := Pt) midE2E,
        recvRootT ℓ Pt] (liftTy (Pt := Pt) postInT))
    (hpaTriv : Computational.Proofs.WordRAM.Session.SpkDrSimCombinators.exprTrivFits postArgE = true)
    (hpaOK : ∀ (out : (liftTy (Pt := Pt) (drRecvOutT ℓ)).denote) (r : BV256.denote)
        (y : (liftTy (Pt := Pt) midE2E).denote) (v0 : (recvRootT ℓ Pt).denote),
      E0GsFit ℓ Pt e N v0.2.1 → Qmid y →
      (∀ v, out = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32) →
      Qpost (postArgE.eval (.cons out (.cons r (.cons y (.cons v0 .nil))))))
    (hPre : CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (recvInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (.ret (LE preE))
      (fun _ => Sum.elim (fun x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2) Qmid) Bpre)
    (hPost : CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun ρ => Qpost (envHd ρ)) (.ret (LE postE))
      (fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2) 0) :
    CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [recvRootT ℓ Pt]) =>
        E0GsFit ℓ Pt e N (envHd ρ).2.1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (.caseSum (.letE (.snd .v0) (wk1Expr (LE preE)))
        (.ret (.pair (.fst .v0) (.pair (.fst .v1) (.snd .v0))))
        (.bind atomicDraw256
          (.bind (Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs.receiveSpkAtomicC
              (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
              (lam := lam) (.fst .v2) stE (.snd (.snd (.snd .v2))) .v0)
            (.ret (.letE postArgE
              (.letE (wk1Expr (LE postE))
                (.pair (.fst .v0) (.pair (.fst .v5) (.snd .v0)))))))))
      (fun _ (y : (recvOutT ℓ Pt).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Bpre + (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))) := by
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := ctx.hw64
  have hepFit1 : Fits w (e + 1) := fits_le40 hw64 (by omega)
  have hep144 : e + 1 ≤ 2 ^ 144 := by
    have : (2 : ℕ) ^ 40 ≤ 2 ^ 144 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have hWFit : Fits w (16 * w * (n + 64)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  dsimp only [atomicDraw256]
  refine ok_caseSum ctx (a := recvSumL ℓ Pt) (b := liftTy (Pt := Pt) midE2E) (t := recvOutT ℓ Pt)
    _ _ _ (Qa := fun _ x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2)
    (Qb := fun _ y => Qmid y) (Be := Bpre) (Bbody := 6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))
    ?_ ?_ ?_ (by omega)
  · refine ok_letE ctx (Γ := [recvRootT ℓ Pt]) (a := liftTy (Pt := Pt) (recvInT ℓ))
      (u := .sum (recvSumL ℓ Pt) (liftTy (Pt := Pt) midE2E)) _ _
      (Qa := fun _ u => E0GsFit ℓ Pt e N u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n)
      (Ba := 0) (Bb := Bpre) (B := Bpre)
      (ok_trivE ctx (.snd .v0) rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP)
      (ctx.ok_wk1Comp (a := liftTy (Pt := Pt) (recvInT ℓ)) (.ret (LE preE))
        (P := fun u => E0GsFit ℓ Pt e N u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n)
        (Q := fun _ => Sum.elim (fun x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2) Qmid)
        (SessOK.conseq hPre (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
          (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ v _ hy => by rcases v with _ | _ <;> exact hy)) (by omega)
  · exact ok_monoB ctx (ok_trivE ctx _ (B := 0) rfl fun ρ' hP _ => by
      rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP.2) (Nat.zero_le _)
  · refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6)
      (Bk := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36) ctx.ok_draw256 ?_ (by omega)
    refine ok_bind ctx
      (Qa := fun _ (out : (liftTy (Pt := Pt) (drRecvOutT ℓ)).denote) =>
        ∀ v, out = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Bc := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36) (Bk := 0)
      (ok_receiveSpkAtomicC hLaw hWin hPt768 hCapFit he1 hepFit1 hep144 hWFit
        (.fst .v2) stE (.snd (.snd (.snd .v2))) .v0 (Bs := 0) (Bg := 0) (Bc := 0) (Brc := 0)
        (ok_trivE ctx _ rfl fun _ _ _ => trivial)
        (ok_trivE ctx stE hstTriv fun ρ hP _ => by
          rcases ρ with _ | ⟨r, _ | ⟨y, _ | ⟨v0, _ | _⟩⟩⟩; exact hstOK r y v0 hP.1.2)
        (ok_trivE ctx _ rfl fun ρ hP _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hP.1.1.2)
        (ok_trivE ctx _ rfl fun _ _ _ => trivial)) ?_ (by omega)
    refine ok_letE ctx (a := liftTy (Pt := Pt) postInT) (u := recvOutT ℓ Pt) _ _
      (Qa := fun _ u => Qpost u)
      (Qu := fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (ok_trivE ctx postArgE hpaTriv fun ρ hP _ => by
        rcases ρ with _ | ⟨out, _ | ⟨r, _ | ⟨y, _ | ⟨v0, _ | _⟩⟩⟩⟩
        exact hpaOK out r y v0 hP.1.1.1.1 hP.1.1.2 hP.2) ?_ le_rfl
    exact ok_letE ctx (a := recvSumL ℓ Pt) (u := recvOutT ℓ Pt) _ _
      (Qa := fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
      (Qu := fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (ctx.ok_wk1Comp (a := liftTy (Pt := Pt) postInT) (.ret (LE postE))
        (P := Qpost) (Q := fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
        (SessOK.conseq hPost (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
          (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ _ _ hy => hy))
      (ok_trivE ctx _ rfl fun ρ' hP _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩; exact hP.2) le_rfl

/-- Inner budget of `spkDlArmC`: in-transit scan + coin + `receiveSpkAtomicC`. -/
abbrev spkLeakDlInB (n q : ℕ) : ℕ := e0IjScanB ℓ q + (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))

/-- Total per-call budget of `spkDlArmHaltedC`. -/
abbrev spkLeakDlB (n q : ℕ) : ℕ := q * e0FindStepB ℓ + spkLeakDlInB ℓ n q + e0KemDlB

/-- `spkLeakDlB ℓ n q ≤ spkSessXS ℓ q n` once `1 ≤ q`. -/
theorem spkLeakDlB_le_XS {n q : ℕ} (hq1 : 1 ≤ q) (hℓ : ℓ < 10 ^ 6) :
    spkLeakDlB ℓ n q ≤ spkSessXS ℓ q n := by
  have hs := e0IjScanB_le ℓ (q := q) hℓ
  have hf : q * e0FindStepB ℓ ≤ q * 2 ^ 38 :=
    Nat.mul_le_mul_left q (by simp only [e0FindStepB, e0Blob]; omega)
  calc spkLeakDlB ℓ n q
      ≤ q * 2 ^ 38 + (2 ^ 29 * q + (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))) + e0KemDlB :=
        Nat.add_le_add_right (Nat.add_le_add hf (Nat.add_le_add_right hs _)) _
    _ ≤ spkSessXS ℓ q n := by clear hf hs; unfold e0KemDlB spkSessXS; omega

/-- Total per-call budget of `spkIjArmC`: `e0IjRefuseB ℓ n q` + coin + `receiveSpkAtomicC`. -/
abbrev spkLeakIjB (n q : ℕ) : ℕ := e0IjRefuseB ℓ n q + (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))

/-- `spkLeakIjB ℓ n q ≤ spkSessXS ℓ q n` once `1 ≤ q`. -/
theorem spkLeakIjB_le_XS {n q : ℕ} (hq1 : 1 ≤ q) (hℓ : ℓ < 10 ^ 6) :
    spkLeakIjB ℓ n q ≤ spkSessXS ℓ q n := by
  have hs := e0IjScanB_le ℓ (q := q) hℓ
  show e0IjScanB ℓ q + (97 * n + 2 ^ 21) + (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)) ≤
    640 * n + 2 ^ 17 * ℓ + 2 ^ 39 * (q + 1)
  generalize e0IjScanB ℓ q = S at hs ⊢; omega

private abbrev dlPostInT (ℓ : ℕ) : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
  .prod (recvInT ℓ) (.prod posTy (drRecvOutT ℓ))

private abbrev ijPostInT (ℓ : ℕ) : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
  .prod (recvInT ℓ) (drRecvOutT ℓ)

variable {ℓ w Pt C K Dh encPt encT decT lam} in
private theorem ok_dlPreE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {n q e N : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK ctx
      (fun (ρ : Env [liftTy (Pt := Pt) (recvInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (.ret (LE (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      (fun _ => Sum.elim
        (fun x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2)
        (fun y => GhostSnapTightW ℓ Pt e y.1 ∧ y.2.2.1 ≤ N ∧ y.2.2.2 ≤ N)) (e0IjScanB ℓ q) := by
  have hw64 := ctx.hw64; have hw192 := ctx.hw192
  dsimp only [dlPreE2EE, liftExpr]
  refine ok_monoB ctx (B := 0 + (e0IjScanB ℓ q + 0)) (ok_iteE ctx _ _ _
    (Bb := 0) (Bbody := e0IjScanB ℓ q + 0)
    (ok_noOpE ctx _ rfl fun _ _ _ => ⟨sl_fit hw64, trivial⟩)
    (ok_monoB ctx (ok_noOpE ctx _ (B := 0) rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩
      exact ⟨sl_fit hw64, fun t => smRBits_length_le_spkSessRespCap hw192 t _
        ⟨trivial, trivial, trivial⟩ (by intro _ h; cases h) (by intro _ h; cases h),
        hP.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩) (Nat.zero_le _))
    (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
      (Qa := fun _ (r : (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote) => E0RecFit ℓ Pt N r)
      (Be := e0IjScanB ℓ q) (Bbody := 0) ?_ ?_ ?_)) (by omega)
  · refine ok_pureE ctx _ rfl rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    obtain ⟨⟨_, _, _, _, _, _, _, _, hTrans, _⟩, hcl⟩ := hP
    have hs := fw_inTransitScan ctx hq hℓ hnW (Bg := 0) (Bp := 0) (Bc := 0)
      (Γ := [recvInT ℓ]) (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (.cons (g, p, c) ρ0)
      ⟨sl_fit hw64, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨sl_fit hw64, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨sl_fit hw64, exprWork_le_zero_of_noOp _ _ rfl _⟩ (fun r hr => (hTrans r hr).2.2.2) hcl
    refine ⟨hs.1, hs.2.trans (by omega), ?_⟩
    split
    · trivial
    · rename_i r hr
      exact hTrans r (e0_inTransit_mem q (Γ := [recvInT ℓ]) (.fst .v0)
        (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (.cons (g, p, c) ρ0) r hr)
  · exact ok_noOpE ctx _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩
      exact ⟨sl_fit hw64, fun t => smRBits_length_le_spkSessRespCap hw192 t _
        ⟨trivial, trivial, trivial⟩ (by intro _ h; cases h) (by intro _ h; cases h),
        hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩
  · exact ok_noOpE ctx _ rfl fun ρ' hP _ => by
      rcases ρ' with _ | ⟨_, _ | ⟨⟨_, p, _⟩, _⟩⟩
      exact ⟨sl_fit hw64, by cases p <;> [exact hP.1.1.1; exact hP.1.1.2.1], hP.2.1, hP.2.2.1⟩

variable {ℓ w Pt C K Dh encPt encT decT lam} in
private theorem ok_dlPostE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {q e N : ℕ} (hq : q < 2 ^ 40) :
    CtxOK ctx
      (fun (ρ : Env [liftTy (Pt := Pt) (dlPostInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1.1 ∧ (envHd ρ).2.1.2.1 ≤ N ∧ (envHd ρ).2.1.2.2 ≤ N ∧
        ∀ v, (envHd ρ).2.2 = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (.ret (LE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      (fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2) 0 := by
  have hw64 := ctx.hw64; have hw192 := ctx.hw192
  have hEq : LE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) =
      .caseOpt (LE (.snd (.snd .v0) : Expr EOps [dlPostInT ℓ] _))
        (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some recvResultRejE)) (.fst (.fst .v0)) : Expr EOps [dlPostInT ℓ] _))
        (.pair (LE (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.ite (e2eChallContainsE q (.fst (.fst .v1)) (.fst (.snd .v1))) .none
                (.some (.snd (.snd (.snd .v0))))))) : Expr EOps [recvQuadT ℓ, dlPostInT ℓ] _))
          (LE (e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0)
            (.fst (.snd .v1)) : Expr EOps [recvQuadT ℓ, dlPostInT ℓ] _))) := rfl
  rw [hEq]
  refine ok_monoB ctx (B := 0 + 0) (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (recvQuadT ℓ)).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Be := 0) (Bbody := 0) ?_ ?_ ?_) le_rfl
  · refine ok_trivE ctx _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨u, ρ0⟩
      have hv : (LE (.snd (.snd .v0) : Expr EOps [dlPostInT ℓ] _)).eval (.cons u ρ0) = u.2.2 := by
        simp only [liftExpr, Expr.v0,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
          env_get_zero]
      rw [hv]; cases ho : u.2.2 with | none => trivial | some v => exact hP.2.2.2 v ho
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨⟨_, _, _⟩, _, _⟩, _⟩
      exact ⟨sl_fit hw64, fun t => smRBits_length_le_spkSessRespCap hw192 t _
        ⟨trivial, trivial, trivial⟩ (by intro _ h; cases h) (by intro _ h; cases h),
        hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩
  · refine ok_noOpE ctx _ rfl fun ρ' hP hρ' => ?_
    rcases ρ' with _ | ⟨v, _ | ⟨u, ρ0⟩⟩
    obtain ⟨⟨hG, hpe, hpi, -⟩, hv⟩ := hP
    have hfr := exprFitsW_of_shapeOK (w := w) (aEnc ℓ Pt)
      (LE (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
        (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
          (.ite (e2eChallContainsE q (.fst (.fst .v1)) (.fst (.snd .v1))) .none
            (.some (.snd (.snd (.snd .v0))))))) : Expr EOps [recvQuadT ℓ, dlPostInT ℓ] _))
      rfl (fits_le40 hw64 (by sl_cmax)) (.cons v (.cons u ρ0))
    have hacc := fw_e2eAcceptE ctx (Γ := [recvQuadT ℓ, dlPostInT ℓ]) q (by omega)
      (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0) (.fst (.snd .v1))
      (.cons v (.cons u ρ0)) (sl_fit hw64) (sl_fit hw64) (sl_fit hw64) (sl_fit hw64)
      (Nat.le_succ e) hG hv.1 hpe (hpi.trans (Nat.le_add_right _ _))
    exact ⟨⟨hfr, hacc.1⟩, fun t => smRBits_length_le_spkSessRespCap hw192 t _
        (exprFitsW_val w (aEnc ℓ Pt) _ _ hρ' hfr) (by intro _ h; cases h) (by intro _ h; cases h),
      hacc.2.mono le_rfl (Nat.le_add_right N e0Grow)⟩

/-- Closed 1-variable `SessOK` certificate for `spkDlArmC`. -/
theorem ok_spkDlArmC {n q e N : ℕ} (he1 : 1 ≤ e) (hN : N < 2 ^ 40) (he : e ≤ N)
    (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))]) =>
        E0GsFit ℓ Pt e N (envHd ρ).2.1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (spkDlArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2) (spkLeakDlInB ℓ n q) := by
  dsimp only [spkDlArmC]
  exact ok_spkRecvArm ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam he1 hN he hnW
    (midE2E := .prod CryptoVerification.E2E.Costed.GhostStT posTy) (postInT := dlPostInT ℓ)
    (fun y => GhostSnapTightW ℓ Pt e y.1 ∧ y.2.2.1 ≤ N ∧ y.2.2.2 ≤ N)
    (fun u => E0GsFit ℓ Pt e N u.1.1 ∧ u.2.1.2.1 ≤ N ∧ u.2.1.2.2 ≤ N ∧
      ∀ v, u.2.2 = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (dlPreE2EE q) (dlPostE2EE q) (.fst .v1) rfl
    (fun _ _ _ hy => by dsimp only [Expr.eval, Expr.v1, Env.get]; exact hy.1)
    (.pair (.snd .v3) (.pair (.snd .v2) .v0)) rfl
    (fun _ _ _ _ hg hy ho => by dsimp only [Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get]; exact ⟨hg, hy.2.1, hy.2.2, ho⟩)
    (ok_dlPreE2EE (e := e) (N := N) (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) hq hℓ hnW)
    (ok_dlPostE2EE (e := e) (N := N) (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) hq)

/-- **Arm 2 certificate** (`spkDlArmHaltedC`) for `#27` at budget `spkLeakDlB ℓ n q`. -/
theorem spkLeakDlArm_cert {n q : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    SpkLeakDlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q
      (spkLeakDlB ℓ n q) := by
  intro e N he1 hN he
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := ctx.hw64
  dsimp only [spkDlArmHaltedC]
  refine ok_bind ctx (Qa := fun _ (j : Option ℕ) => ∀ i, j = some i → i < q)
    (Bc := 0 + (0 + 0) + q * e0FindStepB ℓ) (Bk := spkLeakDlInB ℓ n q + e0KemDlB)
    (ok_pureE ctx _ rfl rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨v, ρ0⟩
      exact fw_spkFindRevHonestWiresIdxE ctx (q := q) (n := n) hq hℓ hnW (Bl := 0) (Bq := 0)
        (Bw := 0) (.snd (.snd (.fst .v0))) (.fst (.snd .v0)) (.snd (.snd .v0)) (.cons v ρ0)
        ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _,
          e0TrackFit_blob hp.1.2⟩
        ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _⟩
        ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _, hp.2⟩)
    ?_ (by simp only [spkLeakDlB]; omega)
  refine ok_bind ctx
    (Qa := fun _ (u : (recvRootT ℓ Pt).denote) =>
      E0GsFit ℓ Pt e N u.2.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2.2).length ≤ n)
    (Bc := 0) (Bk := spkLeakDlInB ℓ n q + e0KemDlB)
    (ok_trivE ctx _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.1.1.1, hp.1.2⟩)
    ?_ (by omega)
  refine ok_bind ctx
    (Qa := fun _ (y : (recvOutT ℓ Pt).denote) =>
      E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
    (Bc := spkLeakDlInB ℓ n q) (Bk := e0KemDlB)
    (ctx.ok_wk1Comp (a := recvRootT ℓ Pt) (spkDlArmC C K Dh encPt encT decT lam q)
      (P := fun u => E0GsFit ℓ Pt e N u.2.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2.2).length ≤ n)
      (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (SessOK.conseq (ok_spkDlArmC ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
          he1 hN he hq hℓ hnW)
        (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
      (fun _ hp => hp.2) (fun _ _ _ hy => hy)) ?_ le_rfl
  exact ok_postQ (B' := e0KemDlB) ctx
    (ok_pairE ctx _ _
      (ok_trivE ctx _ (B := 0) (Q := fun _ x => E0RespFit ℓ Pt x) rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _⟩; exact hp.2.1)
      (ok_pairE ctx _ _
        (ok_trivE ctx _ (B := 0) (Q := fun _ (x : (Ty.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
          E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2) rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2.2)
        (ok_pairE ctx _ _
          (ok_kemOnDeliverPostPolyE ctx q N hq _ _ _ _ (Bq := 0) (Bj := 0) (Br := 0) (Bt := 0)
            (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
            (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
            (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
            (ok_trivE ctx _ (B := 0) rfl fun ρ hp _ => by
              rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
              exact e0KemTrFit_of_trackFit hp.1.1.1.1.2))
          (ok_trivE ctx _ (B := 0)
            (Q := fun _ ws => ∃ tr : (kemSessionTrackT ℓ Pt).denote,
              SpkEpoch0SimReach.E0TrackFit ℓ Pt w N tr ∧ ws = tr.2) rfl
            fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨_, hp.1.1.1.1.2, rfl⟩))))
    (fun _ _ _ ⟨hr, hg, hk, _, htr, hws⟩ =>
      ⟨hr, hg, (e0TrackFit_post htr hk hws).mono (Nat.le_add_right N e0Grow)⟩) (by omega)

variable {ℓ w Pt C K Dh encPt encT decT lam} in
private theorem ok_ijPreE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {n q e N : ℕ} (hN : N < 2 ^ 40) (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK ctx
      (fun (ρ : Env [liftTy (Pt := Pt) (recvInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (.ret (LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1))))
      (fun _ => Sum.elim
        (fun x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2)
        (fun stP => GhostSnapTightW ℓ Pt e stP)) (e0IjRefuseB ℓ n q) := by
  have hw64 := ctx.hw64; have hw192 := ctx.hw192
  have hEq : LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1)) =
      .ite (LE (SpkEpoch0InjRefuse.e0IjRefuseCondE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
          (encT := encT) (decT := decT) q (2 + 1) []))
        (LE (.inl (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) .none)
          (.fst .v0)) : Expr EOps [recvInT ℓ] _))
        (LE (.inr (pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0))) : Expr EOps [recvInT ℓ] _)) := rfl
  rw [hEq]
  refine ok_monoB ctx (B := e0IjRefuseB ℓ n q + 0) (ok_iteE ctx _ _ _
    (Bb := e0IjRefuseB ℓ n q) (Bbody := 0)
    (e0IjRefuse_ok ctx (n := n) (q := q) (Δ := 2 + 1) (e := e) (N := N) (Γ := [])
      hq hℓ hnW hN (by norm_num) fun _ h => h)
    (ok_noOpE ctx _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩
      exact ⟨sl_fit hw64, fun t => smRBits_length_le_spkSessRespCap hw192 t _
        ⟨trivial, trivial, trivial⟩ (by intro _ h; cases h) (by intro _ h; cases h),
        hP.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩)
    (ok_noOpE ctx _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨_, p, _⟩, _⟩
      exact ⟨sl_fit hw64, by cases p <;> [exact hP.1.1; exact hP.1.2.1]⟩)) (by omega)

omit [BitCodec Pt] [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
private theorem setWin_rest {Γ : List (Ty ESig)} (s : Expr EOps Γ (e2eGsTy ℓ))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ((LE (e2eGsSetWin s (.bool true))).eval ρ).1 = ((LE s).eval ρ).1 ∧
    ((LE (e2eGsSetWin s (.bool true))).eval ρ).2.2.2 = ((LE s).eval ρ).2.2.2 :=
  ⟨rfl, rfl⟩

variable {ℓ w Pt C K Dh encPt encT decT lam} in
private theorem ok_ijPostE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {q qep e N : ℕ} (hN : N < 2 ^ 40) (he : e ≤ N) (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) :
    CtxOK ctx
      (fun (ρ : Env [liftTy (Pt := Pt) (ijPostInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1.1 ∧
        ∀ v, (envHd ρ).2 = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (.ret (LE (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep)))
      (fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2) 0 := by
  have hw64 := ctx.hw64; have hw192 := ctx.hw192
  have hEq : LE (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep) =
      .caseOpt (LE (.snd .v0 : Expr EOps [ijPostInT ℓ] _))
        (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some recvResultRejE)) (.fst (.fst .v0)) : Expr EOps [ijPostInT ℓ] _))
        (.ite (LE (.lt (.nat (qep + 1)) (.fst (.snd .v0)) : Expr EOps [recvQuadT ℓ, ijPostInT ℓ] _))
          (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
              (.some recvResultRejE)) (.fst (.fst .v1)) : Expr EOps [recvQuadT ℓ, ijPostInT ℓ] _))
          (.ite (LE (e2eTrivialE q (2 + 1) (.fst (.fst .v1))
              (.pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
              : Expr EOps [recvQuadT ℓ, ijPostInT ℓ] _))
            (.pair (LE (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
                (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
                  (.some (.snd (.snd (.snd .v0)))))) : Expr EOps [recvQuadT ℓ, ijPostInT ℓ] _))
              (LE (e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0)
                (.pair (otherE (.fst (.snd (.fst .v1))))
                  (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
                : Expr EOps [recvQuadT ℓ, ijPostInT ℓ] _)))
            (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
                (.some recvResultRejE)) (e2eGsSetWin (.fst (.fst .v1)) (.bool true))
                : Expr EOps [recvQuadT ℓ, ijPostInT ℓ] _)))) := rfl
  rw [hEq]
  refine ok_monoB ctx (B := 0 + 0) (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (recvQuadT ℓ)).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Be := 0) (Bbody := 0) ?_ ?_ ?_) le_rfl
  · refine ok_trivE ctx _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨u, ρ0⟩
      have hv : (LE (.snd .v0 : Expr EOps [ijPostInT ℓ] _)).eval (.cons u ρ0) = u.2 := by
        simp only [liftExpr, Expr.v0,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
          env_get_zero]
      rw [hv]; cases ho : u.2 with | none => trivial | some v => exact hP.2 v ho
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨⟨_, _, _⟩, _⟩, _⟩
      exact ⟨sl_fit hw64, fun t => smRBits_length_le_spkSessRespCap hw192 t _
        ⟨trivial, trivial, trivial⟩ (by intro _ h; cases h) (by intro _ h; cases h),
        hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩
  · refine ok_monoB ctx (B := 0 + 0) (ok_iteE ctx _ _ _ (Bb := 0) (Bbody := 0)
      (ok_noOpE ctx _ rfl fun _ _ _ => ⟨sl_fit hw64, trivial⟩)
      (ok_noOpE ctx _ rfl fun ρ' hP _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨_, _, _⟩, _⟩, _⟩⟩
        exact ⟨sl_fit hw64, fun t => smRBits_length_le_spkSessRespCap hw192 t _
          ⟨trivial, trivial, trivial⟩ (by intro _ h; cases h) (by intro _ h; cases h),
          hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩)
      (ok_monoB ctx (B := 0 + 0) (ok_iteE ctx _ _ _ (Bb := 0) (Bbody := 0) ?_ ?_ ?_) le_rfl)) le_rfl
    · refine ok_noOpE ctx _ rfl fun ρ' hP _ => ⟨?_, trivial⟩
      rcases ρ' with _ | ⟨v, _ | ⟨u, ρ0⟩⟩
      exact fw_e2eTrivialA (Γ := [recvQuadT ℓ, ijPostInT ℓ]) hw64 q (2 + 1) (by omega)
        (by norm_num) (.fst (.fst .v1))
        (.pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
        (.cons v (.cons u ρ0)) trivial (sl_fit hw64)
        (fun t ht => (hP.1.1.2.2.2.2.2.2.1 t ht).trans (Nat.le_of_lt hN))
    · refine ok_noOpE ctx _ rfl fun ρ' hP hEnv => ?_
      rcases ρ' with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨u, ρ0⟩⟩
      have hAcc := fw_e2eAcceptE ctx (Γ := [recvQuadT ℓ, ijPostInT ℓ]) q (by omega)
        (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0)
        (.pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
        (.cons (st', t', i', m') (.cons u ρ0)) trivial trivial trivial (sl_fit hw64)
        (Nat.le_succ e) (hP.1.1.mono le_rfl (by omega)) hP.2.1
        (hP.2.2.1.trans (Nat.add_le_add_right he 1)) (hP.2.2.2.trans (Nat.le_add_left _ _))
      exact ⟨⟨sl_fit hw64, hAcc.1⟩,
        fun t => smRBits_length_le_spkSessRespCap hw192 t _
          ⟨trivial, ⟨hEnv.1.2.1, hEnv.1.2.2.1, hEnv.1.2.2.2⟩, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h),
        hAcc.2.mono le_rfl (by simp only [e0Grow]; omega)⟩
    · refine ok_noOpE ctx _ rfl fun ρ' hP _ => ⟨sl_fit hw64, ?_⟩
      rcases ρ' with _ | ⟨v, _ | ⟨u, ρ0⟩⟩
      rw [eval_liftExpr_pair]
      have hG' : E0GsFit ℓ Pt (e + 1) (N + e0Grow) u.1.1 :=
        hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)
      have hW := setWin_rest (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := [recvQuadT ℓ, ijPostInT ℓ])
        (.fst (.fst .v1)) (.cons v (.cons u ρ0))
      refine ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h), ?_⟩
      unfold E0GsFit at hG' ⊢
      rw [hW.1, hW.2]; exact hG'

/-- **Arm 3 certificate** (`spkIjArmC`) for `#27` at budget `spkLeakIjB ℓ n q`. -/
theorem spkLeakIjArm_cert {n q qep : ℕ} (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    SpkLeakIjArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep
      (spkLeakIjB ℓ n q) := by
  intro e N he1 hN he
  dsimp only [spkIjArmC]
  exact ok_spkRecvArm ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam he1 hN he hnW
    (midE2E := CryptoVerification.E2E.Costed.GhostStT) (postInT := ijPostInT ℓ)
    (fun stP => GhostSnapTightW ℓ Pt e stP)
    (fun u => E0GsFit ℓ Pt e N u.1.1 ∧
      ∀ v, u.2 = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (ijPreE2EE q (2 + 1)) (ijPostE2EE q (2 + 1) qep) .v1 rfl
    (fun _ _ _ hy => by dsimp only [Expr.eval, Expr.v1, Env.get]; exact hy)
    (.pair (.snd .v3) .v0) rfl
    (fun _ _ _ _ hg _ ho => by dsimp only [Expr.eval, Expr.v0, Expr.v3, Env.get]; exact ⟨hg, ho⟩)
    (ok_ijPreE2EE (e := e) (N := N) (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      hN (by omega) hℓ hnW)
    (ok_ijPostE2EE (e := e) (N := N) (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      hN he hq hqep)

end RecvArms

end Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms
