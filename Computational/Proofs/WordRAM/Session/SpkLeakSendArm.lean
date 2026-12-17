/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit  -- proof-setup: allow-public-import SpkLeakSendArmCert and e0SendB appear in the public statement of spkLeakSendArm_cert
public import Computational.Proofs.WordRAM.Session.SpkLeakSimReach  -- proof-setup: allow-public-import compatibility re-export of SpkLeakSimReach namespace for downstream callers
public import Computational.Proofs.WordRAM.Session.SpkEpoch0SendArm  -- proof-setup: allow-public-import compatibility re-export of SpkEpoch0SendArm namespace for downstream callers
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.ChainLink
import Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkDrSimDrSend
import Computational.Proofs.WordRAM.Session.SpkDrSimSpqr
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms
import Computational.Proofs.WordRAM.Session.SpkLeakSendKem
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# `Session/SpkLeakSendArm`

**Not trusted.** Send/challenge-arm certificate `SpkLeakSendArmCert` for ledger leaf `#27`
(`SESS-SPK-3`, `v1SpkHaltedTier1.spkLeakRed`) over `spkCtx` (`spkPtPrfLiftCtx`):

* Discharges `spkSendOrChallHaltedC` (`sendGate1E2EE` → `e2eSamIfNec512C` → `sendGate2E2EE` →
  `stepKemFailSendC` → `sendPrepInE2EE` → `drSendC` → `sendPostE2EE` + honest-wire `.cons`) within
  `e0SendB ℓ = 16384 * ℓ + 7 * 2 ^ 36` (`≤ spkSessXS ℓ q n` via `SpkEpoch0SendArm.e0SendB_le_XS`).
* Instantiates unconditional Regime A (`w = 64, ℓ = 999999, n = 2 ^ 20, q = 100, qep = 104`) and
  Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130, q = 2 ^ 30, qep = 2 ^ 30 + 4`) witnesses on
  `Pt = BitVec 256` with zero `n ≤ ramWireMax` assumption.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq healedByE leN maxN maxOptE orE pGet pSet posEpoch posEq posIdx
  posSender posTy sendsInE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (e2eOps e2eSig smRT)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV256 BV512 Env Expr GhostStT PlainT Ty atomicSessionOps atomicSig
  extractPtPrfIface)
open Computational.Proofs.E2E.Dsl.DrSessionSim (e2eSamIfNec512C)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eCompContainsE e2eEpMgmtE e2eGsB
  e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt
  e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eRecComp e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eSafeChE
  e2eSendOKE smRWireE)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  coinE2ESamplers liftCompCoins liftCtx liftExpr liftTy wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (smRATy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (sendGate1E2EE
  sendGate2E2EE sendOrChallArgT sendPostE2EE sendPrepInE2EE spkHaltedStTy spkSendOrChallHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT sessionEmbed
  stepKemFailSendC)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0 (e0Fit_e2eRecordE fits_e2eRecordE
  fw_e2eEpMgmtE fw_e2eSafeChE)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW
  exprFitsW_of_trivFits ok_bind ok_caseOpt ok_ite ok_letE ok_noOpE ok_trivE)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (ok_drSendC)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (coinE2ECompLift)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit (E0GsFit E0KemTrFit E0RespFit
  E0TrackFit SpkLeakSendArmCert SpkLeakStFit SpkSendReqOK e0Blob e0Grow e0KemTrFit_mono
  e0KemTrFit_of_trackFit e0SendB e0SendB_le_XS e0TrackFit_cons e0TrackFit_swap e0_capFit
  exprConstMax exprFitsW_of_shapeOK ij_eval_liftExpr_pair spkCtx spkLeakRed_tightRuntime_of_arms)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_hnW_of_widthOK)
open Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms (spkLeakCrArm_cert spkLeakDlArm_cert
  spkLeakDlB_le_XS spkLeakIjArm_cert spkLeakIjB_le_XS)
open Computational.Proofs.WordRAM.Session.SpkLeakSendKem (ok_stepKemFailSendC)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessBaseTightRuntimeBounds SpkLiftCtx
  smRBits_length_le_spkSessRespCap)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkLeakSendArm

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

private theorem fits_le41 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 41) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

local macro "sl_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, smRWireE,
    e2eGsWin, e2eGsSt, e2eGsMk, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eSendOKE,
    e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    e2eCompContainsE, e2eRecPos, posEq, posEpoch, pGet, orE, boolEq,
    posSender, posIdx, pSet, e2eRecMk, e2eRecMsg, e2eRecCt, e2eRecComp,
    maxOptE, maxN, leN, healedByE, sendsInE, max_le_iff, Nat.zero_le, true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

/-! ## §1. Sub-combinator Certificates (`e2eSamIfNec512C`, `sendGate2E2EE`, `sendPostE2EE`) -/

private abbrev gate2InTy (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (e2eGsTy ℓ) (.prod .bool (.prod .bool .bool))

private abbrev postInTy (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (e2eGsTy ℓ)
    (.prod (e2eGsTy ℓ)
      (.prod .bool
        (.prod .bool
          (.prod CryptoVerification.E2E.Costed.PlainT
            (.prod CryptoVerification.E2E.Costed.PlainT
              (.prod CryptoVerification.E2E.Costed.GhostStT
                (CryptoVerification.E2E.Costed.B 32)))))))

section SubCerts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PrfI" => extractPtPrfIface ℓ Pt
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

private theorem ok_e2eSamIfNec512 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) :
    CtxOK ctx (fun (_ : Env [.opt BV512]) => True)
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := withAtomicSmp ctx.I₀) rfl
        (e2eSamIfNec512C
          (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (withAtomicSmp ctx.I₀))
          (.v0 : Expr EOps [.opt CryptoVerification.E2E.Costed.BV512]
            (.opt CryptoVerification.E2E.Costed.BV512))))
      (fun _ _ => True) 6 := by
  dsimp only [e2eSamIfNec512C, liftCompCoins]
  exact ok_caseOpt ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 6)
    (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, by split <;> trivial⟩)
    (ok_bind ctx (Qa := fun _ _ => True) (Bc := 6) (Bk := 0) ctx.ok_draw512
      (ok_noOpE ctx _ rfl fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩) (by omega))
    (ok_noOpE ctx _ rfl fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩) (by omega)

private theorem ok_sendGate2 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {qep e N : ℕ} (hqep : qep < 2 ^ 39) (hN : N < 2 ^ 40) :
    CtxOK ctx
      (fun (ρ : Env [liftTy (Pt := Pt) (gate2InTy ℓ)]) => E0GsFit ℓ Pt e N (ρ.get .zero).1)
      (.ret (LE (sendGate2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) qep)))
      (fun _ (y : Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) =>
        ∀ g1, y = some g1 → E0GsFit ℓ Pt e (N + 1) g1) 0 := by
  have hw64 := ctx.hw64
  refine ok_noOpE ctx _ rfl fun ρ hG _ => ?_
  rcases ρ with _ | ⟨⟨gs, ic, p, bad⟩, _ | _⟩
  let ρ0' : Env (liftCtx (Pt := Pt) [gate2InTy ℓ]) := .cons (gs, (ic, (p, bad))) .nil
  let epBaseE : Expr EOps [gate2InTy ℓ] (.opt (e2eGsTy ℓ)) :=
    e2eEpMgmtE 3 qep (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
  have hep := fw_e2eEpMgmtE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
    (encPt := encPt) (lam := lam) hw64 (Γ := [gate2InTy ℓ]) 3 qep (by norm_num) hqep
    (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))) ρ0'
    (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sl_cmax)) _)
    (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sl_cmax)) _)
    (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sl_cmax)) _) hN hG
  unfold sendGate2E2EE
  refine ⟨⟨hep.1, ?_⟩, ?_⟩
  · cases hEv : (LE epBaseE).eval ρ0' with
    | none => exact trivial
    | some g1 =>
      have hG1 : E0GsFit ℓ Pt e (N + 1) g1 := hep.2 g1 hEv
      let ρ1' : Env (liftCtx (Pt := Pt) [e2eGsTy ℓ, gate2InTy ℓ]) := .cons g1 ρ0'
      have hsc := fw_e2eSafeChE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
        (encPt := encPt) (lam := lam) hw64 (Γ := [e2eGsTy ℓ, gate2InTy ℓ]) 3 (by norm_num)
        .v0 (.fst (.snd (.snd .v1))) ρ1'
        (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sl_cmax)) _)
        (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sl_cmax)) _)
        (fun t ht => (hG1.2.2.2.2.2.2.1 t ht).trans hN)
      refine ⟨⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sl_cmax)) _, hsc⟩, ?_⟩
      split <;> trivial
  · intro g1 hy
    dsimp only [liftExpr, Expr.eval] at hy
    cases hEv : (LE epBaseE).eval ρ0' with
    | none =>
      dsimp only [epBaseE, ρ0'] at hEv
      rw [hEv] at hy; cases hy
    | some s1 =>
      have hG1 : E0GsFit ℓ Pt e (N + 1) s1 := hep.2 s1 hEv
      dsimp only [epBaseE, ρ0'] at hEv
      rw [hEv] at hy
      dsimp only [Option.elim] at hy
      have hite : ∀ (b : Bool) (x : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote),
          (if b = true then none else some x) = some g1 → g1 = x := by
        intro b x hb; cases b <;> cases hb; rfl
      rw [hite _ _ hy]
      exact hG1

private theorem ok_sendPost (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {q e N : ℕ} (hq : q < 2 ^ 39) (hN : N < 2 ^ 40) :
    CtxOK ctx
      (fun (ρ : Env [liftTy (Pt := Pt) (postInTy ℓ)]) =>
        E0GsFit ℓ Pt e (N + 1) (ρ.get .zero).2.1 ∧
        GhostSnapTightW ℓ Pt (e + 1) (ρ.get .zero).2.2.2.2.2.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) (ρ.get .zero).2.2.2.2.2.2.2).length ≤ 18 * ℓ + 2 ^ 20)
      (.ret (LE (sendPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      (fun ρ (out : (liftTy (Pt := Pt) (.prod (smRT CryptoVerification.E2E.Costed.GhostStT)
          (e2eGsTy ℓ))).denote) =>
        out.1 = (some (ρ.get .zero).2.2.2.2.2.2.2, (none, none)) ∧
        (aEnc ℓ Pt (.bytes 32) (ρ.get .zero).2.2.2.2.2.2.2).length ≤ 18 * ℓ + 2 ^ 20 ∧
        E0GsFit ℓ Pt (e + 1) (N + e0Grow) out.2) 0 := by
  have hw64 := ctx.hw64
  refine ok_noOpE ctx _ rfl fun ρ hP _ => ?_
  rcases ρ with _ | ⟨⟨gs0, s1, ic, p, m0, m1, st', ct'⟩, _ | _⟩
  obtain ⟨hS1, hst, hct⟩ := hP
  have hG1 : E0GsFit ℓ Pt (e + 1) (N + 1) s1 := hS1.mono (Nat.le_succ e) le_rfl
  have h1 : @LE.le ℕ _ s1.2.2.2.1.1 (N + 1) := hS1.2.2.1
  have h2 : @LE.le ℕ _ s1.2.2.2.1.2 (N + 1) := hS1.2.2.2.1
  have h3 : @LE.le ℕ _ s1.2.2.2.2.1.1 (N + 1) := hS1.2.2.2.2.1
  have h4 : @LE.le ℕ _ s1.2.2.2.2.1.2 (N + 1) := hS1.2.2.2.2.2.1
  let ρ0' : Env (liftCtx (Pt := Pt) [postInTy ℓ]) :=
    .cons (gs0, (s1, (ic, (p, (m0, (m1, (st', ct'))))))) .nil
  let s1E : Expr EOps [postInTy ℓ] (e2eGsTy ℓ) := .fst (.snd .v0)
  let pE : Expr EOps [postInTy ℓ] .bool := .fst (.snd (.snd (.snd .v0)))
  let posE : Expr EOps [postInTy ℓ] posTy :=
    .pair pE (.pair (pGet (e2eGsEpoch s1E) pE) (.add (pGet (e2eGsIdx s1E) pE) (.nat 1)))
  let mSendE : Expr EOps [postInTy ℓ] CryptoVerification.E2E.Costed.PlainT :=
    .ite (.and (.fst (.snd (.snd .v0))) (e2eGsB (.fst .v0)))
      (.fst (.snd (.snd (.snd (.snd (.snd .v0))))))
      (.fst (.snd (.snd (.snd (.snd .v0)))))
  have hposF : exprFitsW w (aEnc ℓ Pt) (LE posE) ρ0' :=
    ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by dsimp only [pE]; sl_cmax)) _,
      exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by dsimp only [s1E, pE]; sl_cmax)) _,
      exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by dsimp only [s1E, pE]; sl_cmax)) _,
      fits_le41 hw64 (by norm_num),
      by
        cases p
        · exact fits_le41 hw64 (Nat.le_trans (Nat.add_le_add_right h3 1) (by omega))
        · exact fits_le41 hw64 (Nat.le_trans (Nat.add_le_add_right h4 1) (by omega))⟩
  have hmSendF : exprFitsW w (aEnc ℓ Pt) (LE mSendE) ρ0' :=
    exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by dsimp only [mSendE]; sl_cmax)) _
  have hmBlob : (aEnc ℓ Pt .plain ((LE mSendE).eval ρ0')).length ≤ e0Blob ℓ := by
    change (BitCodec.encode ((LE mSendE).eval ρ0')).length ≤ e0Blob ℓ
    rw [encode_plain_len]; simp only [e0Blob]; omega
  have hcBlob : (aEnc ℓ Pt (.bytes 32) ct').length ≤ e0Blob ℓ :=
    le_trans hct (by simp only [e0Blob]; omega)
  unfold sendPostE2EE
  refine ⟨⟨⟨trivial, trivial,
    exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sl_cmax)) _⟩,
    fits_e2eRecordE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
      (encPt := encPt) (lam := lam) hw64 (Γ := [postInTy ℓ]) q 3 hq (by norm_num)
      s1E pE (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) posE mSendE
      (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) (.fst (.snd (.snd .v0))) ρ0'
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by dsimp only [s1E]; sl_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by dsimp only [pE]; sl_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sl_cmax)) _)
      hposF hmSendF
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sl_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le41 hw64 (by sl_cmax)) _)
      (N := N + 1) (by omega) hG1⟩, ?_⟩
  rw [ij_eval_liftExpr_pair]
  refine ⟨rfl, hct,
    E0GsFit.mono (Pt := Pt) le_rfl (show N + 1 + 1 ≤ N + e0Grow by simp only [e0Grow]; omega) ?_⟩
  exact e0Fit_e2eRecordE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
    (encPt := encPt) (lam := lam) (Γ := [postInTy ℓ]) q 3
    s1E pE (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) posE mSendE
    (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) (.fst (.snd (.snd .v0))) ρ0'
    (N := N + 1) hG1 hst
    (by cases p; exacts [Nat.le_succ_of_le h1, Nat.le_succ_of_le h2])
    (by cases p; exacts [Nat.succ_le_succ h3, Nat.succ_le_succ h4]) hmBlob hcBlob

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem noneAns_respFit (hw192 : w ≤ 192) :
    E0RespFit ℓ Pt (none, (none, none)) :=
  fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
    (by intro _ h; cases h) (by intro _ h; cases h)

end SubCerts

/-! ## §2. Main Send/Challenge Arm Certificate `spkLeakSendArm_cert` -/

private abbrev spkSendRootT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)

private abbrev spkAfterKemEnvT (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  [.prod .bool (kemTrackT ℓ Pt), liftTy (Pt := Pt) (e2eGsTy ℓ), .prod BV512 .bool, .opt BV512,
   spkSendRootT ℓ Pt]

section MainCert

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PrfI" => extractPtPrfIface ℓ Pt
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

private theorem spkLeakSend_afterKem {q e N : ℕ} (hq : q < 2 ^ 39) (hN : N < 2 ^ 40) (he : e ≤ N)
    {P : Env (spkAfterKemEnvT ℓ Pt) → Prop}
    (hP_st : ∀ ρ, P ρ → SpkLeakStFit ℓ Pt w e N (envHd (envTl (envTl (envTl (envTl ρ))))).1)
    (hP_s1 : ∀ ρ, P ρ → E0GsFit ℓ Pt e (N + 1) (envHd (envTl ρ)))
    (hP_tr : ∀ ρ, P ρ → E0KemTrFit ℓ w Pt (N + 1) (envHd ρ).2) :
    let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
    let noneAns {Γ : List (Ty ASig)} : Expr AOps Γ (smRATy ℓ Pt) :=
      .pair .none (.pair .none .none)
    let stH4 : Expr AOps (spkAfterKemEnvT ℓ Pt) _ := .fst .v4
    let base4 := Expr.fst stH4
    let gs4 := Expr.snd base4
    let wires4 := Expr.snd (.snd stH4)
    let arg4 : Expr AOps (spkAfterKemEnvT ℓ Pt) _ := .snd .v4
    let isChall4 := Expr.fst arg4
    let p4 := Expr.fst (.snd arg4)
    let m0_4 := Expr.fst (.snd (.snd arg4))
    let m1_4 := Expr.fst (.snd (.snd (.snd arg4)))
    let prepInA : Expr AOps _ (.prod GhostStT PlainT) :=
      .letE (.pair gs4 (.pair .v1 (.pair isChall4 (.pair p4 (.pair m0_4 m1_4)))))
        (wk1Expr (LE (sendPrepInE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
    CtxOK ctx P
      (.ite (.fst .v0)
        (.ret (.pair noneAns (.pair base4 (.pair (.snd .v0) wires4))))
        (.bind (.ret (.pair (.fst prepInA) (.pair (.snd prepInA) (.fst .v2))))
          (.bind
            (wk1Comp (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh)
              (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
              (drSendC hooks (coinE2EIface PrfI)
                (.v0 : Expr EOps
                  [.prod CryptoVerification.E2E.Costed.GhostStT
                    (.prod CryptoVerification.E2E.Costed.PlainT
                      CryptoVerification.E2E.Costed.BV512)] _))))
            (let vRoot6 : Expr AOps _ (spkSendRootT ℓ Pt) :=
               .var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
             let stH6 := Expr.fst vRoot6
             let gs6 := Expr.snd (.fst stH6)
             let arg6 := Expr.snd vRoot6
             let isChall6 := Expr.fst arg6
             let p6 := Expr.fst (.snd arg6)
             let m0_6 := Expr.fst (.snd (.snd arg6))
             let m1_6 := Expr.fst (.snd (.snd (.snd arg6)))
             let postA := .letE
               (.pair gs6 (.pair .v3 (.pair isChall6 (.pair p6 (.pair m0_6 (.pair m1_6 .v0))))))
               (wk1Expr (LE (sendPostE2EE (ℓ := ℓ) (C := C) (K := K)
                 (decT := decT) (encT := encT) q)))
             let vRoot7 : Expr AOps _ (spkSendRootT ℓ Pt) :=
               .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
             let stH7 := Expr.fst vRoot7
             let s7 := Expr.fst (.fst stH7)
             let wires7 := Expr.snd (.snd stH7)
             let p7 := Expr.fst (.snd (.snd vRoot7))
             .ret (.letE postA
               (.pair (.fst .v0)
                 (.pair (.pair s7 (.snd .v0))
                   (.pair (.snd .v3) (.cons (.pair (.snd .v1) p7) wires7)))))))))
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e + 1) (N + e0Grow) y.2)
      (16384 * ℓ + 5 * 2 ^ 36) := by
  intro ctx hooks noneAns stH4 base4 gs4 wires4 arg4 isChall4 p4 m0_4 m1_4 prepInA
  have hw64 := ctx.hw64
  have hw192 := ctx.hw192
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 16384 * ℓ + 5 * 2 ^ 36)
    (ok_trivE ctx _ rfl fun _ _ _ => by split <;> trivial) ?_ ?_ (by omega)
  · -- halted = true: no wire emitted, tracker replaced by `trOut`
    refine ok_trivE ctx _ rfl fun ρ hp _ => ?_
    have hst := hP_st ρ hp.1
    have htr := hP_tr ρ hp.1
    rcases ρ with _ | ⟨⟨_, trOut⟩, _ | ⟨s1, _ | ⟨_, _ | ⟨_, _ | ⟨⟨st0, req0⟩, _⟩⟩⟩⟩⟩
    exact ⟨noneAns_respFit hw192,
      hst.1.mono (Nat.le_succ e) (by simp only [e0Grow]; omega),
      e0TrackFit_swap hst.2 (e0KemTrFit_mono (by simp only [e0Grow]; omega) htr)
        (by simp only [e0Grow]; omega)⟩
  · -- halted = false: prepare DR input, run `drSendC`, then `sendPostE2EE` + wire `.cons`
    let drInT : Ty ESig := .prod CryptoVerification.E2E.Costed.GhostStT
      (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)
    let drOutT : Ty ESig :=
      .prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32)
    refine ok_bind ctx
      (Qa := fun _ (x : (liftTy (Pt := Pt) drInT).denote) => GhostSnapTightW ℓ Pt e x.1)
      (Bc := 0) (Bk := 16384 * ℓ + 5 * 2 ^ 36)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        have hs1 := hP_s1 ρ hp.1
        rcases ρ with _ | ⟨_, _ | ⟨s1, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, p, _⟩, _⟩⟩⟩⟩⟩
        change GhostSnapTightW ℓ Pt e (if p = true then s1.1.2 else s1.1.1)
        cases p
        · exact hs1.1
        · exact hs1.2.1)
      ?_ (by omega)
    refine ok_bind ctx
      (Qa := fun _ (out : (GhostStT (ℓ := ℓ) (Pt := Pt)).denote × Bytes) =>
        GhostSnapTightW ℓ Pt (e + 1) out.1 ∧
        (aEnc ℓ Pt (.bytes 32) out.2).length ≤ 18 * ℓ + 2 ^ 20)
      (Bc := 0 + 16384 * ℓ + 5 * 2 ^ 36) (Bk := 0)
      (ctx.ok_wk1Comp (a := liftTy (Pt := Pt) drInT) _
        (P := fun (x : (GhostStT (ℓ := ℓ) (Pt := Pt)).denote × _) => GhostSnapTightW ℓ Pt e x.1)
        (Q := fun _ (out : (GhostStT (ℓ := ℓ) (Pt := Pt)).denote × Bytes) =>
          GhostSnapTightW ℓ Pt (e + 1) out.1 ∧
          (aEnc ℓ Pt (.bytes 32) out.2).length ≤ 18 * ℓ + 2 ^ 20)
        (SessOK.conseq
          (ok_drSendC ctx (epMax := e) (fits_le40 hw64 (by omega)) (by omega)
            (coinE2ECompLift PrfI rfl) (Γ := [drInT]) .v0
            (ok_trivE (B := 0) ctx _ rfl fun ρ0 hp0 _ => hp0))
          (fun ρ0 hp0 => by rcases ρ0 with _ | ⟨_, _ | _⟩; exact hp0)
          (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ _ _ hy => hy))
      ?_ (by omega)
    let drOutHdCt
        (ρ : Env (liftTy (Pt := Pt) drOutT :: liftTy (Pt := Pt) drInT :: spkAfterKemEnvT ℓ Pt)) :
        Bytes :=
      @Prod.snd (GhostStT (ℓ := ℓ) (Pt := Pt)).denote Bytes (envHd ρ)
    refine ok_letE ctx _ _
      (Qa := fun ρ (post : (liftTy (Pt := Pt)
          (.prod (smRT CryptoVerification.E2E.Costed.GhostStT) (e2eGsTy ℓ))).denote) =>
        post.1 = (some (drOutHdCt ρ), (none, none)) ∧
        (aEnc ℓ Pt (.bytes 32) (drOutHdCt ρ)).length ≤ 18 * ℓ + 2 ^ 20 ∧
        E0GsFit ℓ Pt (e + 1) (N + e0Grow) post.2)
      (Ba := 0) (Bb := 0) ?_ ?_ (by omega)
    · refine ok_letE ctx _ _
        (Qa := fun ρ (a : (liftTy (Pt := Pt) (postInTy ℓ)).denote) =>
          a.2.2.2.2.2.2.2 = drOutHdCt ρ ∧
          E0GsFit ℓ Pt e (N + 1) a.2.1 ∧
          GhostSnapTightW ℓ Pt (e + 1) a.2.2.2.2.2.2.1 ∧
          (aEnc ℓ Pt (.bytes 32) a.2.2.2.2.2.2.2).length ≤ 18 * ℓ + 2 ^ 20)
        (Ba := 0) (Bb := 0)
        (ok_trivE ctx _ rfl fun ρ hp _ => by
          have hs1 := hP_s1 (envTl (envTl ρ)) hp.1.1.1
          rcases ρ with _ | ⟨⟨st', ct'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨s1, _ | ⟨_, _ | ⟨_, _ |
            ⟨⟨⟨_, gs0⟩, _, _, _, _, _⟩, _⟩⟩⟩⟩⟩⟩⟩
          exact ⟨rfl, hs1, hp.2.1, hp.2.2⟩)
        (ctx.ok_wk1Comp (a := liftTy (Pt := Pt) (postInTy ℓ))
          (.ret (LE (sendPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
          (P := fun a => E0GsFit ℓ Pt e (N + 1) a.2.1 ∧
            GhostSnapTightW ℓ Pt (e + 1) a.2.2.2.2.2.2.1 ∧
            (aEnc ℓ Pt (.bytes 32) a.2.2.2.2.2.2.2).length ≤ 18 * ℓ + 2 ^ 20)
          (Q := fun a out =>
            out.1 = (some a.2.2.2.2.2.2.2, (none, none)) ∧
            (aEnc ℓ Pt (.bytes 32) a.2.2.2.2.2.2.2).length ≤ 18 * ℓ + 2 ^ 20 ∧
            E0GsFit ℓ Pt (e + 1) (N + e0Grow) out.2)
          (ok_sendPost ctx hq hN)
          (fun _ hp' => hp'.2.2)
          (fun _ _ hp' hout => ⟨by rw [hout.1, hp'.2.1], by rw [← hp'.2.1]; exact hout.2.1,
            hout.2.2⟩))
        (by omega)
    · refine ok_noOpE ctx _ rfl fun ρ hp hρ => ?_
      have hst := hP_st (envTl (envTl (envTl ρ))) hp.1.1.1.1
      have htr := hP_tr (envTl (envTl (envTl ρ))) hp.1.1.1.1
      rcases ρ with _ | ⟨⟨respOut, gsOut⟩, _ | ⟨⟨st', ct'⟩, _ | ⟨_, _ | ⟨⟨_, trOut⟩, _ |
        ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨⟨s0, gs0⟩, tr0, hwL⟩, ic, p, m0, m1, optR⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
      obtain ⟨hrespEq, hctLen, hgsOut⟩ := hp.2
      have hlenN : hwL.length ≤ N := hst.2.2.2.1
      have hlenFit : Fits w (hwL.length + 1) :=
        fits_le40 hw64 ((Nat.add_le_add_right hlenN 1).trans (by omega))
      have hctFit : Fits w (aEnc ℓ Pt (.bytes 32) ct').length := hρ.2.1.2
      refine ⟨⟨exprFitsW_of_trivFits hw64 _ _ rfl _,
        ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprFitsW_of_trivFits hw64 _ _ rfl _⟩,
        exprFitsW_of_trivFits hw64 _ _ rfl _,
        ⟨⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprFitsW_of_trivFits hw64 _ _ rfl _⟩,
          exprFitsW_of_trivFits hw64 _ _ rfl _, hlenFit⟩⟩, ?_, hgsOut,
        e0TrackFit_cons hst.2 (e0KemTrFit_mono (by simp only [e0Grow]; omega) htr)
          (by simp only [e0Grow]; omega) hctFit
          (le_trans hctLen (by simp only [e0Blob]; omega)) hlenFit⟩
      change respOut = (some ct', (none, none)) at hrespEq
      change E0RespFit ℓ Pt respOut
      rw [hrespEq]
      intro t
      refine smRBits_length_le_spkSessRespCap hw192 t _ ⟨hctFit, trivial, trivial⟩ ?_
        (by intro _ h; cases h)
      intro wire hw
      have hctEq : wire = ct' := (Option.some.inj hw).symm
      have hctLen' : (aEnc ℓ Pt (.bytes 32) ct').length ≤ 18 * ℓ + 2 ^ 20 := hctLen
      have hraw := aEnc_bytes_length ℓ Pt 32 ct'
      rw [hctEq]
      omega

variable (q qep : ℕ)

/-- **`#27` send/challenge-arm certificate (`spkSendOrChallHaltedC`)** over `spkCtx` within
`e0SendB ℓ = 16384 * ℓ + 7 * 2 ^ 36` (`≤ spkSessXS ℓ q n` via `e0SendB_le_XS`). -/
theorem spkLeakSendArm_cert {n : ℕ} (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) :
    SpkLeakSendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      n q qep (e0SendB ℓ) := by
  intro e N _he1 hN he
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw192 := ctx.hw192
  dsimp only [spkSendOrChallHaltedC]
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 6 + (2 ^ 36 + (16384 * ℓ + 5 * 2 ^ 36)))
    (ok_trivE ctx _ rfl fun _ _ _ => by split <;> trivial)
    (ok_trivE ctx _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨st0, _⟩, _⟩
      exact ⟨noneAns_respFit hw192, hp.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩)
    ?_ (by unfold e0SendB; omega)
  refine ok_bind ctx
    (Qa := fun _ (_ : Option (BitVec 512)) => True)
    (Bc := 0) (Bk := 6 + (2 ^ 36 + (16384 * ℓ + 5 * 2 ^ 36)))
    (ok_trivE ctx _ rfl fun _ _ _ => trivial) ?_ (by omega)
  refine ok_bind ctx
    (Qa := fun _ (_ : BitVec 512 × Bool) => True)
    (Bc := 6) (Bk := 2 ^ 36 + (16384 * ℓ + 5 * 2 ^ 36))
    (ctx.ok_wk1Comp (a := .opt BV512) _
      (P := fun _ => True) (Q := fun _ _ => True)
      (ok_e2eSamIfNec512 ctx) (fun _ _ => trivial) (fun _ _ _ _ => trivial))
    ?_ (by omega)
  refine ok_caseOpt ctx _ _ _
    (Pn := fun _ => True)
    (Qa := fun _ (s1 : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) => E0GsFit ℓ Pt e (N + 1) s1)
    (Be := 0) (Bbody := 2 ^ 36 + (16384 * ℓ + 5 * 2 ^ 36))
    (ok_letE ctx _ _
      (Qa := fun _ (a : (liftTy (Pt := Pt) (gate2InTy ℓ)).denote) => E0GsFit ℓ Pt e N a.1)
      (Ba := 0) (Bb := 0)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨st0, _⟩, _⟩⟩⟩
        exact hp.1.1.1.1.1)
      (ctx.ok_wk1Comp (a := liftTy (Pt := Pt) (gate2InTy ℓ))
        (.ret (LE (sendGate2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) qep)))
        (P := fun a => E0GsFit ℓ Pt e N a.1)
        (Q := fun _ y => ∀ g1, y = some g1 → E0GsFit ℓ Pt e (N + 1) g1)
        (ok_sendGate2 ctx hqep hN)
        (fun _ hp' => hp'.2)
        (fun _ y _ hy => by cases y with | none => exact trivial | some g1 => exact hy g1 rfl))
      (by omega))
    (ok_trivE ctx _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨st0, _⟩, _⟩⟩⟩
      exact ⟨noneAns_respFit hw192,
        hp.1.1.1.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩)
    ?_ (by omega)
  refine ok_bind ctx
    (Qa := fun _ (out : Bool × (kemTrackT ℓ Pt).denote) => E0KemTrFit ℓ w Pt (N + 1) out.2)
    (Bc := 0 + 0 + 0 + 2 ^ 36) (Bk := 16384 * ℓ + 5 * 2 ^ 36)
    (ok_stepKemFailSendC (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) ctx hPt768 q N
      (.fst (.snd (.fst .v3))) (.fst (.snd (.snd .v3))) (.fst .v1)
      (Bt := 0) (Bq := 0) (Br := 0) (by omega) hN
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨st0, _⟩, _⟩⟩⟩⟩
        exact e0KemTrFit_of_trackFit hp.1.1.1.1.1.2)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial))
    (spkLeakSend_afterKem ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hq hN he (fun _ hp => hp.1.1.1.1.1.1) (fun _ hp => hp.1.2) (fun _ hp => hp.2))
    (by omega)

end MainCert

/-! ## §3. Zero-Residual Leaf `#27` Assembly (`v1SpkHaltedTier1_spkLeakRed_tightRuntime_lam`) -/

/-- **General-`lam` `#27` (`SESS-SPK-3`)**: `SessBaseTightRuntimeBounds` on
`(v1SpkHaltedTier1 …).spkLeakRed` with **zero residual hypotheses**. -/
noncomputable def v1SpkHaltedTier1_spkLeakRed_tightRuntime_lam {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (_hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    SessBaseTightRuntimeBounds n q hLaw hWin
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spkLeakRed :=
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
    obtain ⟨k, hk, hEq⟩ := hPtFixed
    exact fun p => (hEq p).trans_le (hk.trans (by decide))
  have hCapFit := e0_capFit ℓ w hWin.1 hℓ
  have hnW := e0_hnW_of_widthOK hℓ hq32 hW
  have hq39 : q < 2 ^ 39 := by omega
  have hqep39 : min qep (q + 4) < 2 ^ 39 := by omega
  spkLeakRed_tightRuntime_of_arms ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    idA idB hℓ hq32 hW
    (spkLeakSendArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      q (min qep (q + 4)) hq39 hqep39)
    (spkLeakDlArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (by omega) hℓ hnW)
    (spkLeakIjArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hq39 hqep39 hℓ hnW)
    (spkLeakCrArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega))
    (fun hq1 =>
      ⟨e0SendB_le_XS ℓ hq1 hℓ, spkLeakDlB_le_XS ℓ hq1 hℓ, spkLeakIjB_le_XS ℓ hq1 hℓ,
        Nat.zero_le _⟩)

end Computational.Proofs.WordRAM.Session.SpkLeakSendArm
