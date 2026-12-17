/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping  -- proof-setup: allow-public-import e2eGsTy, e2eRecTy, e2eInTransitE, e2eAcceptE appear in exported SessOK theorems
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import liftExpr, liftCompCoins appear in exported SessOK theorems
public import Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg  -- proof-setup: allow-public-import epoch0IjArmC refuse condition appears in exported SessOK theorems
public import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog  -- proof-setup: allow-public-import epoch0DistinguisherProgHaltedReal, initEpoch0GsTrackC, epoch0OracleStepTrackC appear in exported theorems
public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg  -- proof-setup: allow-public-import spkLeakRedHaltedTier1, spkInitHaltedC, spkStepHaltedC, spkHaltedStTy appear in exported theorems
public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs  -- proof-setup: allow-public-import spkIjArmC, spkInitArgT, spkInitGsE2EE appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChainLink  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped, v1SpkHaltedTier1 appear in exported S5 theorems
public import Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv  -- proof-setup: allow-public-import GhostSnapTightW, CtxOK combinators appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.SpkDrSimDrSend  -- proof-setup: allow-public-import ok_checkRatchetKeyOnCurve appears in exported refuse certificates
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import SpkLiftCtx, SessCoinTightRuntimeBounds, SessBaseTightRuntimeBounds appear in exported theorems
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith

/-!
# Unified Epoch-0 & `spkLeakRed` Reachability, Bookkeeping, & Arm Kit (`DynSpkRegimeEpoch0Kit`)

**Not trusted.** Consolidates 9 internal split modules (`SpkEpoch0{SimReach,Step,SendArm,
GsBookkeeping,InjRefuse,DlArm,InjArm,CorrArm}` and `SpkLeakSimReach`) under their original
namespaces with shared helpers, eliminating repeated boilerplate across `#25`, `#26`, and `#27`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq healedByE isSomeE leN maxN maxOptE minN orE otherE pGet posEpoch
  posEq posIdx posSender posTy)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Costed (smQT)
open CryptoVerification.E2E.RAM (SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp Env Expr GhostStT Iface Ops PlainT Sig Ty U32
  U64 U8 Var atomicPureOps atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec
  extractPtPrfIface)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (bytesEqE e2eAcceptE
  e2eAfterCorrAllowedE e2eCompContainsE e2eDeleteE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs
  e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin
  e2eInTransitE e2eLeakE e2eRecCt e2eRecPos e2eRecTy e2eSafeInjE e2eTrivialE ratchetKeyAdmissibleE
  smRCorrE smRRecvE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eLet)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 coinE2EIface
  liftCompCoins liftCtx liftExpr liftTy liftVar sessGroupOp sessPureOp sessSpqrKemOp
  zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted
  initEpoch0GsTrackC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (call1C dlArmTrackC
  epoch0HaltedFinishE epoch0HaltedStTy epoch0OracleStepTrackC kemSessionTrackT smRATy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (sendOrChallArgT
  spkDlArmHaltedC spkHaltedStTy spkInitHaltedC spkSendOrChallHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (spkIjArmC spkInitArgT
  spkInitGsE2EE)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftE qFree withOpQ)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_spkLeakRed qepClamp)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW gsupp opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt noSamp
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (smQT_natLeavesFit
  smQenc_layEnc_len_le valFitsW_of_natLeavesFit)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW capShp
  env_get_zero exprFitsW_of_trivFits exprNoOp exprNoOp_of_trivFits exprTrivFits
  exprTrivFits_liftExpr exprWork_le_zero_of_noOp fitsW_of_lt64 fw_foldrB ok_bind ok_caseOptE
  ok_caseSum ok_ite ok_iteE ok_letE ok_monoB ok_noOpE ok_op_sat ok_pairE ok_postQ ok_pureE
  ok_pureOp ok_scalarOp ok_sndE ok_trivE ok_unitE shpEncCap)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_idKeyPairLitE ok_initFixedSpkAliceE
  ok_initFixedSpkBobE ok_spkInitAliceE2EE)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (lExprDr ok_checkRatchetKeyOnCurve
  ok_ptDh ok_rootExpandPrg)
open Computational.Proofs.WordRAM.Session.SpkExtCode (v1SessionRedsHaltedClamped_epoch0Red)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
  (v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit
   v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessBaseTightRuntimeBounds
  SessCoinTightRuntimeBounds SpkLiftCtx noSamp_liftE_local renComp_eq_renameM
  sessBaseTightRuntimeBounds_of_sessOK sessCoinTightRuntimeBounds_of_sessOK
  smRBits_length_le_spkSessRespCap spkCoinLiftCtx spkOpDomSlope spkOpQConst spkPtPrfLiftCtx
  spkPtPrfLiftCtx_ok_ptPrfQuery)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXF spkSessXI
  spkSessXS)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

private theorem fits_le41 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 41) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

private theorem fits_of_le {w a b : ℕ} (h : Fits w a) (hle : b ≤ a) : Fits w b :=
  lt_of_le_of_lt hle h

/-! ## §1. `SpkEpoch0SimReach` — Structural Invariants, Contracts, & `#25` S5 Assembly -/

section Fit

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

abbrev e0Blob (ℓ : ℕ) : ℕ := 64 * ℓ + 2 ^ 25

@[expose] def E0RecFit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (N : ℕ)
    (r : (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote) : Prop :=
  r.1.2.1 ≤ N ∧ r.1.2.2 ≤ N ∧
    (aEnc ℓ Pt .plain r.2.1).length ≤ e0Blob ℓ ∧
    (aEnc ℓ Pt (.bytes 32) r.2.2.1).length ≤ e0Blob ℓ

@[expose] def E0GsFit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (epMax N : ℕ)
    (g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) : Prop :=
  GhostSnapTightW ℓ Pt epMax g.1.1 ∧ GhostSnapTightW ℓ Pt epMax g.1.2 ∧
  g.2.2.2.1.1 ≤ N ∧ g.2.2.2.1.2 ≤ N ∧ g.2.2.2.2.1.1 ≤ N ∧ g.2.2.2.2.1.2 ≤ N ∧
  (∀ t, g.2.2.2.2.2.1 = some t → t ≤ N) ∧
  g.2.2.2.2.2.2.1.length ≤ N ∧ (∀ r ∈ g.2.2.2.2.2.2.1, E0RecFit ℓ Pt N r) ∧
  g.2.2.2.2.2.2.2.1.length ≤ N ∧ (∀ p ∈ g.2.2.2.2.2.2.2.1, p.2.1 ≤ N ∧ p.2.2 ≤ N) ∧
  g.2.2.2.2.2.2.2.2.1.length ≤ N ∧ (∀ p ∈ g.2.2.2.2.2.2.2.2.1, p.2.1 ≤ N ∧ p.2.2 ≤ N) ∧
  (∀ i, g.2.2.2.2.2.2.2.2.2.1.1 i ≤ N + 2 ^ 32) ∧ (∀ i, g.2.2.2.2.2.2.2.2.2.1.2 i ≤ N + 2 ^ 32) ∧
  g.2.2.2.2.2.2.2.2.2.2.1.length ≤ N ∧ (∀ n ∈ g.2.2.2.2.2.2.2.2.2.2.1, n ≤ N) ∧
  g.2.2.2.2.2.2.2.2.2.2.2.length ≤ N ∧ (∀ pe ∈ g.2.2.2.2.2.2.2.2.2.2.2, pe.2 ≤ N)

theorem E0GsFit.mono {epMax₁ epMax₂ N₁ N₂ : ℕ} (hep : epMax₁ ≤ epMax₂) (hN : N₁ ≤ N₂)
    {g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote} (h : E0GsFit ℓ Pt epMax₁ N₁ g) :
    E0GsFit ℓ Pt epMax₂ N₂ g := by
  obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨hA.mono hep, hB.mono hep, h1.trans hN, h2.trans hN, h3.trans hN, h4.trans hN,
    fun t ht => (h5 t ht).trans hN, h6.trans hN,
    fun r hr => let ⟨r1, r2, r3, r4⟩ := h7 r hr; ⟨r1.trans hN, r2.trans hN, r3, r4⟩,
    h8.trans hN, fun p hp => ⟨(h9 p hp).1.trans hN, (h9 p hp).2.trans hN⟩,
    h10.trans hN, fun p hp => ⟨(h11 p hp).1.trans hN, (h11 p hp).2.trans hN⟩,
    fun i => (h12 i).trans (Nat.add_le_add_right hN _),
    fun i => (h13 i).trans (Nat.add_le_add_right hN _), h14.trans hN,
    fun n hn => (h15 n hn).trans hN, h16.trans hN, fun pe hpe => (h17 pe hpe).trans hN⟩

@[expose] def E0TrackFit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w N : ℕ)
    (tr : (kemSessionTrackT ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (kemSessionTrackT ℓ Pt) tr ∧
    tr.1.2.2.2.1.length ≤ N ∧ tr.2.length ≤ N ∧
    (aEnc ℓ Pt (.bytes 32) tr.1.2.2.1.1).length ≤ 2 ^ 20 ∧
    (aEnc ℓ Pt (.bytes 32) tr.1.2.2.1.2).length ≤ 2 ^ 20 ∧
    (∀ e ∈ tr.1.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
    (∀ x ∈ tr.2, (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ) ∧
    (∀ i, tr.1.2.2.2.2.1.1 i ≤ N) ∧ (∀ i, tr.1.2.2.2.2.1.2 i ≤ N)

theorem E0TrackFit.mono {w N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {tr : (kemSessionTrackT ℓ Pt).denote}
    (h : E0TrackFit ℓ Pt w N₁ tr) : E0TrackFit ℓ Pt w N₂ tr :=
  let ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ⟨h0, h1.trans hN, h2.trans hN, h3, h4, h5, h6, fun i => (h7 i).trans hN, fun i => (h8 i).trans hN⟩

@[expose] def E0StFit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w e N : ℕ)
    (s : (epoch0HaltedStTy ℓ Pt).denote) : Prop :=
  E0GsFit ℓ Pt e N s.1 ∧ E0TrackFit ℓ Pt w N s.2

theorem E0StFit.mono {w e₁ e₂ N₁ N₂ : ℕ} (he : e₁ ≤ e₂) (hN : N₁ ≤ N₂)
    {s : (epoch0HaltedStTy ℓ Pt).denote} (h : E0StFit ℓ Pt w e₁ N₁ s) :
    E0StFit ℓ Pt w e₂ N₂ s := ⟨h.1.mono he hN, h.2.mono hN⟩

@[expose] def E0RespFit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (r : (smRATy ℓ Pt).denote) : Prop :=
  ∀ t : (SessG ℓ).Domain, (smRBits (Pt := Pt) t r).length ≤ spkSessRespCap ℓ

abbrev e0Grow : ℕ := 4
abbrev e0Base : ℕ := 8
abbrev e0Cap (j : ℕ) : ℕ := e0Base + e0Grow * j

@[expose] def E0Reach (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w q : ℕ) {α : Type} (_x : α) (k : ℕ)
    (s : (epoch0HaltedStTy ℓ Pt).denote) : Prop :=
  k ≤ q ∧ E0StFit ℓ Pt w (q - k) (e0Cap (q - k)) s

end Fit

section Certs

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

noncomputable abbrev e0Ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam :=
  spkCoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam

local notation "ECtx" => e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam

@[expose] def E0GsArmCert {argT : Ty (atomicSig ℓ Pt)}
    (cArm : Comp AOps (coinOnlyIface ℓ Pt) [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) argT]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))))
    (ArgOK : argT.denote → Prop) (B : ℕ) : Prop :=
  ∀ e N, N < 2 ^ 40 → e ≤ N →
    CtxOK ECtx (fun (ρ : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) argT]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ ArgOK (envHd ρ).2) cArm
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2) B

abbrev e0TopT : Ty (atomicSig ℓ Pt) := .prod (epoch0HaltedStTy ℓ Pt) (liftTy (Pt := Pt) smQT)
abbrev e0R1T : Ty (atomicSig ℓ Pt) := .sum (.prod .bool (.prod (PlainT (ℓ := ℓ) (Pt := Pt))
    (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (.opt BV512))))
  (.sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool))
abbrev e0R2T : Ty (atomicSig ℓ Pt) := .sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool)
abbrev e0DlEnvT : List (Ty (atomicSig ℓ Pt)) :=
  [.prod .bool (B 32), e0R2T ℓ Pt, e0R1T ℓ Pt, e0TopT ℓ Pt,
    epoch0HaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT]

@[expose] def E0DlArmCert (n q B : ℕ) : Prop :=
  ∀ e N, N < 2 ^ 40 → e ≤ N →
    CtxOK ECtx (Γ := e0DlEnvT ℓ Pt)
      (fun (ρ : Env (e0DlEnvT ℓ Pt)) => E0StFit ℓ Pt w e N (envHd (envTl (envTl (envTl ρ)))).1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2).length ≤ n)
      (dlArmTrackC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) q (.fst .v3) .v0)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (epoch0HaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2) B

@[expose] def E0InitCert (idA idB : IdentityKey) (n q : ℕ) : Prop :=
  ∀ x : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))).denote,
    CtxOK ECtx (fun ρ => ρ.get .zero = x)
      (initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) idA idB)
      (fun _ (v : (Ty.prod .unit (epoch0HaltedStTy ℓ Pt)).denote) => E0Reach ℓ Pt w q x q v.2)
      (spkSessXI ℓ q n)

@[expose] def E0StepCert (n q qep : ℕ) : Prop :=
  ∀ (x : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))).denote)
    (k : ℕ) (t : (SessG ℓ).Domain), k < q → (BitCodec.encode t).length ≤ n →
    CtxOK ECtx
      (fun ρ => E0Reach ℓ Pt w q x (k + 1) (ρ.get .zero) ∧
        ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
      (epoch0OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) qep
        (Γ := [epoch0HaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT]) .v0 .v1)
      (fun _ (v : (Ty.prod (smRATy ℓ Pt) (epoch0HaltedStTy ℓ Pt)).denote) =>
        (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ E0Reach ℓ Pt w q x k v.2)
      (spkSessXS ℓ q n)

@[expose] def E0FinCert (n q : ℕ) : Prop :=
  ∀ (x : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))).denote)
    (k : ℕ) (b : Bool), k ≤ q →
    CtxOK ECtx (fun ρ => E0Reach ℓ Pt w q x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
      (.ret (epoch0HaltedFinishE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q))
      (fun _ _ => True) (spkSessXF ℓ q n)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem e0StFit_valFitsW {e N : ℕ} (hCF : Fits w (64 * ℓ + 2 ^ 26)) (hw64 : 64 ≤ w)
    (hN : N + 2 ^ 32 < 2 ^ 64) {s : (epoch0HaltedStTy ℓ Pt).denote} (h : E0StFit ℓ Pt w e N s) :
    ValFitsW w (aEnc ℓ Pt) (epoch0HaltedStTy ℓ Pt) s := by
  have h2 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hfN : ∀ m, m ≤ N + 2 ^ 32 → Fits w m := fun m hm => by show m < 2 ^ w; omega
  have hfN' : ∀ m, m ≤ N → Fits w m := fun m hm => hfN m (by omega)
  have hblob : ∀ m, m ≤ e0Blob ℓ → Fits w m := fun m hm => by
    have hc : 64 * ℓ + 2 ^ 26 < 2 ^ w := hCF; show m < 2 ^ w; simp only [e0Blob] at hm; omega
  have hgh : ∀ g, GhostSnapTightW ℓ Pt e g →
      ValFitsW w (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) g := fun g hg =>
    hfN _ (by change (BitCodec.encode g).length ≤ N + 2 ^ 32; have := hg.1.2.2.2.2; omega)
  rcases s with ⟨⟨⟨gA, gB⟩, b1, b2, ⟨n1, n2⟩, ⟨n3, n4⟩, ot, recs, ps1, ps2, ⟨m1, m2⟩, ns, pes⟩, tr⟩
  obtain ⟨⟨hA, hB, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩, hT⟩ := h
  refine ⟨⟨⟨hgh _ hA, hgh _ hB⟩, trivial, trivial, ⟨hfN' _ h1, hfN' _ h2'⟩,
    ⟨hfN' _ h3, hfN' _ h4⟩, ?_, ⟨hfN' _ h6, fun r hr => ?_⟩, ⟨hfN' _ h8, fun p hp => ?_⟩,
    ⟨hfN' _ h10, fun p hp => ?_⟩, ⟨fun i _ => hfN _ (h12 i), fun i _ => hfN _ (h13 i)⟩,
    ⟨hfN' _ h14, fun m hm => hfN' _ (h15 m hm)⟩,
    ⟨hfN' _ h16, fun pe hpe => ⟨trivial, hfN' _ (h17 pe hpe)⟩⟩⟩, hT.1⟩
  · cases ot with | none => trivial | some t => exact hfN' _ (h5 t rfl)
  · obtain ⟨r1, r2, r3, r4⟩ := h7 r hr; exact ⟨⟨trivial, hfN' _ r1, hfN' _ r2⟩, hblob _ r3, hblob _ r4, trivial⟩
  · exact ⟨trivial, hfN' _ (h9 p hp).1, hfN' _ (h9 p hp).2⟩
  · exact ⟨trivial, hfN' _ (h11 p hp).1, hfN' _ (h11 p hp).2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem e0Reach_valFitsW {q : ℕ} (hCF : Fits w (64 * ℓ + 2 ^ 26)) (hw64 : 64 ≤ w)
    (hq : q < 2 ^ 31) {α : Type} (x : α) (k : ℕ) {s : (epoch0HaltedStTy ℓ Pt).denote}
    (h : E0Reach ℓ Pt w q x k s) : ValFitsW w (aEnc ℓ Pt) (epoch0HaltedStTy ℓ Pt) s :=
  e0StFit_valFitsW ℓ w Pt hCF hw64 (by change 8 + 4 * (q - k) + 2 ^ 32 < 2 ^ 64; omega) h.2

omit [DecidableEq Pt] [SampleableType Pt] in
theorem e0_qenc_valFitsW {n qep q : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (SessG ℓ).Domain) (ht : (BitCodec.encode t).length ≤ n) :
    ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) := by
  have hH := sessionRAMTimeMax_fits_headroom64 hw64 hW
  have hn4 : (BitCodec.encode t).length + 4 < 2 ^ w := by
    have : n + 4 ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
      have h1 : 1 ≤ 2048 * (w + 1) * (q + 3) := Nat.succ_le_of_lt (by positivity)
      nlinarith
    omega
  exact valFitsW_of_natLeavesFit _ (adm_noTbl _ rfl) _
    (smQT_natLeavesFit (ℓ := ℓ) (w := w) (Pt := Pt) _)
    (lt_of_le_of_lt (smQenc_layEnc_len_le t) hn4)

theorem e0_capFit (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) : Fits w (64 * ℓ + 2 ^ 26) := by
  have h2 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  show 64 * ℓ + 2 ^ 26 < 2 ^ w; omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem e0_bv256_fit (hw64 : 64 ≤ w) (v : BitVec 256) :
    ValFitsW w (aEnc ℓ Pt) (BV256 (ℓ := ℓ) (Pt := Pt)) v := by
  show (BitCodec.encode v).length < 2 ^ w; rw [encode_bitVec_length]
  exact lt_of_lt_of_le (by norm_num : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem exprTrivFits_renExpr_aops {S : Sig} {O : Ops S} {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    exprTrivFits (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr f e) =
      exprTrivFits e := by
  induction e generalizing Γ₂ <;>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      exprTrivFits, *]

omit [BitCodec Pt] [SampleableType Pt] in
theorem exprTrivFits_epoch0HaltedFinishE {q : ℕ} (hq : q < 2 ^ 64) :
    exprTrivFits (epoch0HaltedFinishE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q) = true := by
  unfold epoch0HaltedFinishE; rw [exprTrivFits, exprTrivFits_renExpr_aops]
  refine Bool.and_eq_true_iff.mpr ⟨rfl, exprTrivFits_liftExpr _ ?_⟩
  unfold Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg.epoch0FinishE
    orE e2eGsMaxAcc e2eGsWin e2eGsCorrs
  simp only [exprTrivFits, decide_eq_true hq, Bool.and_true, Bool.true_and]; rfl

theorem e0FinCert {n q : ℕ} (hq : q < 2 ^ 64) :
    E0FinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q :=
  fun _ _ _ _ => ok_trivE _ _ (exprTrivFits_epoch0HaltedFinishE ℓ Pt C K Dh encPt encT decT lam hq)
    fun _ _ _ => trivial

theorem e0_ok_trivFit (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr AOps Γ t) (h : exprTrivFits e = true) :
    CtxOK ctx P (.ret e) (fun ρ v => v = e.eval ρ ∧ ValFitsW w (aEnc ℓ Pt) t v) 0 :=
  ok_trivE ctx e h fun ρ _ hρ =>
    ⟨rfl, exprFitsW_val w (aEnc ℓ Pt) e ρ hρ (exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) e h ρ)⟩

theorem e0_ok_initBraid (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (isAlice : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (pqE : Expr AOps Γ BV256) (hpq : exprTrivFits pqE = true) :
    CtxOK ctx P
      (.ret (Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.initV1BraidStAtomicE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        isAlice pqE))
      (fun _ v => ValFitsW w (aEnc ℓ Pt) (B 32) v ∧ (aEnc ℓ Pt (.bytes 32) v).length ≤ 2 ^ 20)
      (2 ^ 35) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw64
  have hw192 := ctx.hw192
  have hfin : ∀ v : (B (ℓ := ℓ) (Pt := Pt) 32).denote,
      Sat (aEnc ℓ Pt) (B 32) (capShp ℓ Pt (2 ^ 20) (B 32)) v →
      ValFitsW w (aEnc ℓ Pt) (B 32) v ∧ (aEnc ℓ Pt (.bytes 32) v).length ≤ 2 ^ 20 := fun v hv =>
    ⟨lt_of_le_of_lt hv.2 (lt_of_lt_of_le (show (2 : ℕ) ^ 20 < 2 ^ 64 by norm_num) h2pow), hv.2⟩
  have hlit : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {P' : Env Γ' → Prop},
      CtxOK ctx P' (.ret (sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.bytesLit 32 []) .unit))
        (fun _ v => ValFitsW w (aEnc ℓ Pt) (B 32) v ∧ (aEnc ℓ Pt (.bytes 32) v).length ≤ 2 ^ 20)
        (2 ^ 20) := fun {_ _} =>
    ok_monoB ctx (ok_scalarOp ctx (.bytesLit 32 []) rfl .unit (ok_unitE ctx) fun _ _ _ _ => by
      have hl : (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt (.bytesLit 32 []) ())).length = 1 := by
        rw [aEnc_bytes_length]; rfl
      exact ⟨by show (aEnc ℓ Pt (.bytes 32) _).length < 2 ^ w; rw [hl]; exact lt_of_lt_of_le (by norm_num) h2pow,
        by rw [hl]; norm_num⟩) (by norm_num)
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.initV1BraidStAtomicE,
    sessSpqrKemOp]
  refine ok_monoB ctx (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ v => Sat (aEnc ℓ Pt) (.opt (B 32)) (capShp ℓ Pt (2 ^ 20) (.opt (B 32))) v)
    (Be := 2 ^ 21 + 2 ^ 34) (Bbody := 2 ^ 20) ?_ hlit ?_) (by norm_num)
  · refine ok_sndE ctx _ (ok_postQ ctx (ok_op_sat ctx (.inr .spqrNegotiateInit)
      (.spqr .spqrNegotiateInit) (fun h => nomatch h) rfl rfl ((1, 8), ((1, 32), (2, 577))) _
      (Ba := 2 ^ 21) (Bq := 2 ^ 34) ?_ ?_ (fun _ _ _ _ hsat => hsat)) ?_ le_rfl)
    · refine ok_postQ ctx (ok_pairE ctx _ _
        (ok_scalarOp ctx (.u8Lit 1#8) rfl .unit (ok_unitE ctx)
          (Q := fun _ v => Sat (aEnc ℓ Pt) U8 (1, 8) v) fun _ _ _ _ =>
            ⟨le_rfl, by change (BitCodec.encode (1#8)).length ≤ 8; rw [encode_bv_length]⟩)
        (ok_pairE ctx _ _
          (ok_scalarOp ctx (.u32Lit (if isAlice then 0#32 else 1#32)) rfl .unit (ok_unitE ctx)
            (Q := fun _ v => Sat (aEnc ℓ Pt) U32 (1, 32) v) fun _ _ _ _ =>
              ⟨le_rfl, by change (BitCodec.encode _).length ≤ 32; rw [encode_bv_length]⟩)
          (ok_pureOp ctx .bv256ToBytes32 pqE (Bp := 2 ^ 16) (Ba := 0)
            (Q := fun _ v => Sat (aEnc ℓ Pt) (B 32) (2, 577) v)
            (ok_trivE ctx pqE hpq (Q := fun _ _ => True) fun _ _ _ => trivial)
            fun _ x _ _ _ => ?_)))
        (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2⟩) (by norm_num)
      have hlen : (AtomicPureOp.eval ℓ Pt .bv256ToBytes32 x).length = 32 := by
        change (CryptoGames.HMAC.keyToBytes32 x).length = 32; simp [CryptoGames.HMAC.keyToBytes32]
      have hio : (atomicPureOps ℓ Pt).ioW .bv256ToBytes32 x = 3 := by
        change 1 + (((AtomicPureOp.eval ℓ Pt .bv256ToBytes32 x).length + 31) / 32 + 1) = 3; rw [hlen]
      refine ⟨?_, ?_, by rw [hio]; show 1600 * 32 + 1600 * 3 ≤ 2 ^ 16; norm_num,
        ⟨by dsimp only [atomicSig, ReductionDsl.AtomicSort.blocks]; rw [hlen]; decide,
         by show (aEnc ℓ Pt (.bytes 32) _).length ≤ 577; rw [aEnc_bytes_length, hlen]; norm_num⟩⟩
      · rw [hio]; show 16 * w * (3 + 1) < 2 ^ w
        exact lt_of_le_of_lt (by omega : 16 * w * (3 + 1) ≤ 16 * 192 * 4)
          (lt_of_lt_of_le (by norm_num) h2pow)
      · show (aEnc ℓ Pt (.bytes 32) _).length < 2 ^ w; rw [aEnc_bytes_length, hlen]
        exact lt_of_lt_of_le (by norm_num) h2pow
    · dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
        ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst,
        shpEncCap, B, U8, U32]; omega
    · rintro _ ⟨_, _ | v⟩ _ hsat; exact trivial; exact hsat.2
  · refine ok_monoB ctx (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
      (Qa := fun _ v => Sat (aEnc ℓ Pt) (B 32) (capShp ℓ Pt (2 ^ 20) (B 32)) v)
      (Be := 0) (Bbody := 2 ^ 20) (ok_trivE ctx _ rfl fun ρ hp _ => ?_) hlit
      (ok_trivE ctx _ rfl fun ρ hp _ => ?_)) (by norm_num)
    · rcases ρ with _ | ⟨_ | _, _⟩; exact trivial; exact hp.2
    · rcases ρ with _ | ⟨_, _⟩; exact hfin _ hp.2

theorem e0_ok_initTrack (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (pqE : Expr AOps Γ BV256) (hpq : exprTrivFits pqE = true) :
    CtxOK ctx P
      (.ret (Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.initKemTrackAtomicE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        pqE))
      (fun _ t => ValFitsW w (aEnc ℓ Pt)
          (Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.kemTrackT ℓ Pt) t ∧
        t.2.2.2.1 = [] ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
        (∀ i, t.2.2.2.2.1.1 i = 0) ∧ (∀ i, t.2.2.2.2.1.2 i = 0))
      (2 ^ 37) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw64
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.initKemTrackAtomicE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet]
  refine ok_letE ctx _ _ (Qa := fun _ _ => True) (Ba := 0) (Bb := 2 ^ 37)
    (ok_trivE ctx _ hpq fun _ _ _ => trivial) ?_
  refine ok_postQ ctx (ok_pairE ctx _ _
      (ok_scalarOp ctx (.u64Lit 1#64) rfl .unit (ok_unitE ctx)
        (Q := fun _ v => ValFitsW w (aEnc ℓ Pt) U64 v) fun _ _ _ _ =>
          lt_of_lt_of_le (by show (BitCodec.encode (1#64)).length < 2 ^ 64
                             rw [encode_bv_length]; norm_num) h2pow)
      (ok_pairE ctx _ _ (e0_ok_trivFit (ctx := ctx) (e := _) (h := rfl))
        (ok_pairE ctx _ _
          (ok_pairE ctx _ _ (e0_ok_initBraid (ctx := ctx) (isAlice := true) (pqE := _) (hpq := rfl))
            (e0_ok_initBraid (ctx := ctx) (isAlice := false) (pqE := _) (hpq := rfl)))
          (e0_ok_trivFit (ctx := ctx) (e := _) (h := rfl)))))
    (fun _ _ _ h => ⟨⟨h.1, h.2.1.2, ⟨h.2.2.1.1.1, h.2.2.1.2.1⟩, h.2.2.2.2⟩,
      by rw [h.2.2.2.1]; rfl, h.2.2.1.1.2, h.2.2.1.2.2,
      fun _ => by rw [h.2.2.2.1]; rfl, fun _ => by rw [h.2.2.2.1]; rfl⟩) (by norm_num)

theorem e0_ok_initGs (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (idA idB : IdentityKey)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (argE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)) .bool)))
    (harg : exprTrivFits argE = true) :
    CtxOK ctx P
      (.ret (lExprDr (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.initFixedSpkGsE
        (idKeyPairLitE (C := C) (K := K) (decT := decT) (encT := encT) idA idB) argE)))
      (fun _ g => E0GsFit ℓ Pt 0 8 g) (2 ^ 36 + 2 ^ 35 + 2 ^ 23) := by
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.initFixedSpkGsE, eLet, lExprDr, liftExpr]
  refine ok_letE ctx _ _ (Qa := fun _ _ => True) (Ba := 2 ^ 21) (Bb := 2 ^ 36 + 2 ^ 35 + 2 ^ 22)
    (ok_postQ ctx (ok_pairE ctx _ _ (ok_idKeyPairLitE ctx idA idB)
      (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ (exprTrivFits_liftExpr _ harg)
        fun _ _ _ => trivial)) (fun _ _ _ _ => trivial) (by omega))
    (ok_postQ ctx (ok_pairE ctx _ _
      (ok_pairE ctx _ _
        (ok_initFixedSpkAliceE (epMax := 0) (Γ := _ :: Γ) ctx (by decide) _ _
          (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
          (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial))
        (ok_initFixedSpkBobE (epMax := 0) (Γ := _ :: Γ) ctx (by decide) _ _
          (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
          (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)))
      (ok_trivE (B := 0) (Q := fun _ r => ∀ gA gB, GhostSnapTightW ℓ Pt 0 gA →
          GhostSnapTightW ℓ Pt 0 gB → E0GsFit ℓ Pt 0 8 ((gA, gB), r)) ctx _ rfl
        fun _ _ _ gA gB hA hB => by
          refine ⟨hA, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals first | exact Nat.zero_le _ | (intro _ hx; cases hx) | (intro _; exact Nat.zero_le _)))
      (fun _ y _ h => h.2 y.1.1 y.1.2 h.1.1 h.1.2) (by omega)) (by omega)

theorem e0InitCert (idA idB : IdentityKey) {n q : ℕ} :
    E0InitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB n q := by
  intro x
  refine ok_bind ECtx (Qa := fun _ (v : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
      (BV256 (ℓ := ℓ) (Pt := Pt))).denote) => E0GsFit ℓ Pt 0 8 v.1)
    (Bc := 2 ^ 37) (Bk := 2 ^ 37) ?_ ?_ (by unfold spkSessXI; omega)
  · dsimp only [Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog.initEpoch0GsWithPqrE2EC,
      liftCompCoins]
    refine ok_bind _ (Qa := fun _ _ => True) (Bc := 6) (Bk := 24 + (2 ^ 36 + 2 ^ 35 + 2 ^ 23)) (ECtx).ok_drawBool ?_
    refine ok_bind _ (Qa := fun _ _ => True) (Bc := 6) (Bk := 18 + (2 ^ 36 + 2 ^ 35 + 2 ^ 23)) (ECtx).ok_draw256 ?_
    refine ok_bind _ (Qa := fun _ _ => True) (Bc := 6) (Bk := 12 + (2 ^ 36 + 2 ^ 35 + 2 ^ 23)) (ECtx).ok_draw256 ?_
    refine ok_bind _ (Qa := fun _ _ => True) (Bc := 6) (Bk := 6 + (2 ^ 36 + 2 ^ 35 + 2 ^ 23)) (ECtx).ok_draw256 ?_
    refine ok_bind _ (Qa := fun _ _ => True) (Bc := 6) (Bk := 2 ^ 36 + 2 ^ 35 + 2 ^ 23) (ECtx).ok_draw256 ?_
    refine ok_postQ _ (ok_pairE _ _ _
      (e0_ok_initGs (ctx := _) (idA := idA) (idB := idB)
        (Γ := [CryptoVerification.E2E.Costed.BV256, CryptoVerification.E2E.Costed.BV256,
          CryptoVerification.E2E.Costed.BV256, CryptoVerification.E2E.Costed.BV256, .bool,
          .prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256])
        (argE := _) (harg := rfl))
      (ok_trivE (B := 0) (Q := fun _ _ => True) _ _ rfl fun _ _ _ => trivial))
      (fun _ _ _ h => h.1) (by omega)
  · refine ok_postQ _ (ok_pairE _ _ _ (ok_unitE _)
      (ok_pairE _ _ _
        (ok_trivE (B := 0) (Q := fun _ g => E0GsFit ℓ Pt 0 8 g) _ _ rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨v, _⟩; exact hp.2)
        (ok_pairE _ _ _ (e0_ok_initTrack (ctx := _) (pqE := _) (hpq := rfl))
          (e0_ok_trivFit (ctx := _) (e := _) (h := rfl)))))
      (fun _ _ _ h => by
        refine ⟨le_rfl, ?_⟩; rw [Nat.sub_self]
        obtain ⟨_, hg, ⟨hv, hs, hA, hB, hz1, hz2⟩, hh, hhv⟩ := h
        exact ⟨hg, ⟨hv, hhv⟩, (by rw [hs]; exact Nat.zero_le _), (by rw [hh]; exact Nat.zero_le _),
          hA, hB, fun _ he => (by rw [hs] at he; cases he), fun _ hz => (by rw [hh] at hz; cases hz),
          fun _ => (by rw [hz1]; exact Nat.zero_le _), fun _ => (by rw [hz2]; exact Nat.zero_le _)⟩)
      (by norm_num)

def epoch0Red_tightRuntime_of_certs (idA idB : IdentityKey) {n qep q : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hInit : E0InitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB n q)
    (hStep : E0StepCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q (min qep (q + 4)))
    (hFin : E0FinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).epoch0Red := by
  have hOps := v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
    C K idA idB Dh encPt encT decT lam qep q
  rw [v1SessionRedsHaltedClamped_epoch0Red] at hOps ⊢
  unfold epoch0DistinguisherProgHalted at hOps ⊢; simp only [hℓ, ↓reduceIte] at hOps ⊢
  unfold qepClamp at hOps ⊢
  exact sessCoinTightRuntimeBounds_of_sessOK hLaw hWin
    (fun (x : (Ty.prod BV256 BV256).denote) =>
      (⟨e0_bv256_fit ℓ w Pt hWin.1 x.1, e0_bv256_fit ℓ w Pt hWin.1 x.2⟩ :
        ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) x))
    (fun t ht => e0_qenc_valFitsW ℓ w Pt hWin.1 hW t ht) _ hOps (E0Reach ℓ Pt w q)
    (fun x k _ _ hR => e0Reach_valFitsW ℓ w Pt hCapFit hWin.1 (by omega) x k hR) hInit hStep hFin

@[expose] def E0KemTrFit (N : ℕ)
    (t : (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemTrackT
      ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt)
      (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemTrackT ℓ Pt) t ∧
    t.2.2.2.1.length ≤ N ∧
    (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
    (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
    (∀ e ∈ t.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
    (∀ i, t.2.2.2.2.1.1 i ≤ N) ∧ (∀ i, t.2.2.2.2.1.2 i ≤ N)

abbrev e0KemDlB : ℕ := 2 ^ 36

@[expose] def E0KemDeliverPostSpec : Prop :=
  ∀ (L N : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (qBE : Expr AOps Γ .bool) (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ
      (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemTrackT ℓ Pt))
    {Bq Bj Br Bt : ℕ}, L < 2 ^ 40 → N < 2 ^ 40 →
    CtxOK ECtx P (.ret qBE) (fun _ _ => True) Bq →
    CtxOK ECtx P (.ret jOptE) (fun _ _ => True) Bj →
    CtxOK ECtx P (.ret rrOptE) (fun _ _ => True) Br →
    CtxOK ECtx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt →
    CtxOK ECtx P (.ret (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemOnDeliverPostAtomicE
        L qBE jOptE rrOptE trE))
      (fun _ t => E0KemTrFit ℓ w Pt N t) (Bq + Bj + Br + Bt + e0KemDlB)

end Certs

/-! ## §2. `SpkEpoch0Step` & `SpkEpoch0SendArm` — `call1C`, `qenc` Bounds, & Send Tracker Fit -/

theorem e0_ok_call1C {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₀ outT : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) [t₀] outT)
    (arg : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t₀)
    {P : Env Γ → Prop} {Pa : t₀.denote → Prop} {Qc : t₀.denote → outT.denote → Prop}
    {Q : Env Γ → outT.denote → Prop} {Ba Bc : ℕ}
    (ha : CtxOK ctx P (.ret arg) (fun _ v => Pa v) Ba)
    (hc : CtxOK ctx (fun ρ₀ => Pa (envHd ρ₀)) c (fun ρ₀ y => Qc (envHd ρ₀) y) Bc)
    (hQ : ∀ ρ a y, P ρ → Pa a → Qc a y → Q ρ y) :
    CtxOK ctx P (call1C c arg) Q (Ba + Bc) := by
  unfold call1C
  refine ok_bind ctx (Qa := fun _ v => Pa v) (Qb := Q) (Bk := Bc) ha ?_ le_rfl
  rw [renComp_eq_renameM]
  exact ctx.ok_renameM _ hc fun ρ' hp' hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, hp'.2, ⟨hρ'.1, trivial⟩,
      (fun ⦃_⦄ v => by rcases v with _ | v'; rfl; exact nomatch v'),
      fun y hy => hQ ρ x y hp'.1 hp'.2 hy⟩

section Qenc

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem e0_qenc_tr (t : (SessG ℓ).Domain)
    {a : (Ty.prod .bool (.prod PlainT (.opt BV512)) : Ty (atomicSig ℓ Pt)).denote}
    (h : (e2eSessionCodec ℓ Pt).qenc t = .inl a) :
    (aEnc ℓ Pt .plain a.2.1).length ≤ (BitCodec.encode t).length := by
  rcases t with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;> cases h
  change (BitCodec.encode m).length ≤ (false :: false :: false :: false ::
    (BitCodec.encode p ++ (BitCodec.encode m ++ BitCodec.encode r))).length
  simp only [List.length_cons, List.length_append]; omega

theorem e0_qenc_ch (t : (SessG ℓ).Domain)
    {a : (Ty.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))) : Ty (atomicSig ℓ Pt)).denote}
    (h : (e2eSessionCodec ℓ Pt).qenc t = .inr (.inl a)) :
    (aEnc ℓ Pt .plain a.2.1).length ≤ (BitCodec.encode t).length ∧
      (aEnc ℓ Pt .plain a.2.2.1).length ≤ (BitCodec.encode t).length := by
  rcases t with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;> cases h
  change (BitCodec.encode m0).length ≤ (false :: false :: false :: true ::
      (BitCodec.encode p ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r)))).length ∧
    (BitCodec.encode m1).length ≤ (false :: false :: false :: true ::
      (BitCodec.encode p ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r)))).length
  simp only [List.length_cons, List.length_append]; omega

theorem e0_qenc_dl (t : (SessG ℓ).Domain) {a : (Ty.prod .bool (B 32) : Ty (atomicSig ℓ Pt)).denote}
    (h : (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inl a))) :
    (aEnc ℓ Pt (.bytes 32) a.2).length ≤ (BitCodec.encode t).length := by
  rcases t with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;> cases h
  change (BitCodec.encode c).length ≤ (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length
  simp only [List.length_cons, List.length_append]; omega

theorem e0_qenc_ij (t : (SessG ℓ).Domain) {a : (Ty.prod .bool (B 32) : Ty (atomicSig ℓ Pt)).denote}
    (h : (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inl a)))) :
    (aEnc ℓ Pt (.bytes 32) a.2).length ≤ (BitCodec.encode t).length := by
  rcases t with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;> cases h
  change (BitCodec.encode c).length ≤ (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length
  simp only [List.length_cons, List.length_append]; omega

end Qenc

section SendFit

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]

theorem e0KemTrFit_mono {N N' : ℕ} (hN : N ≤ N')
    {t : (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemTrackT
      ℓ Pt).denote} (h : E0KemTrFit ℓ w Pt N t) : E0KemTrFit ℓ w Pt N' t :=
  let ⟨hv, h1, h2, h3, h4, h5, h6⟩ := h
  ⟨hv, h1.trans hN, h2, h3, h4, fun i => (h5 i).trans hN, fun i => (h6 i).trans hN⟩

theorem e0TrackFit_swap {N N' : ℕ} {tr : (kemSessionTrackT ℓ Pt).denote}
    {k : (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemTrackT
      ℓ Pt).denote} (h : E0TrackFit ℓ Pt w N tr) (hk : E0KemTrFit ℓ w Pt N' k) (hN : N ≤ N') :
    E0TrackFit ℓ Pt w N' (k, tr.2) :=
  let ⟨hv, _, h2, _, _, _, h6, _, _⟩ := h
  let ⟨hkv, hk1, hk2, hk3, hk4, hk5, hk6⟩ := hk
  ⟨⟨hkv, hv.2⟩, hk1, h2.trans hN, hk2, hk3, hk4, h6, hk5, hk6⟩

theorem e0TrackFit_cons {N N' : ℕ} {tr : (kemSessionTrackT ℓ Pt).denote}
    {k : (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemTrackT
      ℓ Pt).denote} {ct : (atomicSig ℓ Pt).den (.bytes 32)} {b : Bool}
    (h : E0TrackFit ℓ Pt w N tr) (hk : E0KemTrFit ℓ w Pt N' k) (hN : N + 1 ≤ N')
    (hct : Fits w (aEnc ℓ Pt (.bytes 32) ct).length)
    (hblob : (aEnc ℓ Pt (.bytes 32) ct).length ≤ e0Blob ℓ) (hlen : Fits w (tr.2.length + 1)) :
    E0TrackFit ℓ Pt w N' (k, (ct, b) :: tr.2) := by
  obtain ⟨hv, -, h2, -, -, -, h6, -, -⟩ := h
  obtain ⟨hkv, hk1, hk2, hk3, hk4, hk5, hk6⟩ := hk
  refine ⟨⟨hkv, hlen, fun x hx => ?_⟩, hk1, by simp only [List.length_cons]; omega,
    hk2, hk3, hk4, fun x hx => ?_, hk5, hk6⟩
  · rcases List.mem_cons.1 hx with rfl | hx; exact ⟨hct, trivial⟩; exact hv.2.2 x hx
  · rcases List.mem_cons.1 hx with rfl | hx; exact hblob; exact h6 x hx

end SendFit

abbrev e0SendB (ℓ : ℕ) : ℕ := 16384 * ℓ + 7 * 2 ^ 36

theorem e0SendB_le_XS (ℓ : ℕ) {n q : ℕ} (hq1 : 1 ≤ q) (hℓ : ℓ < 10 ^ 6) :
    e0SendB ℓ ≤ spkSessXS ℓ q n := by unfold e0SendB spkSessXS; omega

/-! ## §3. `SpkEpoch0GsBookkeeping` — Op-Free `e2eGsTy` Filter/Delete/Accept -/

section GsBook

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

theorem fw_filterFoldr (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} (Kc : ℕ) (hK : Kc < 2 ^ 64)
    (l : Expr AOps Γ (.list a)) (c : Expr AOps (a :: .list a :: Γ) .bool)
    (ρ : Env Γ) (hl : exprFitsW w (aEnc ℓ Pt) l ρ) (hc : exprTrivFits c = true)
    (R : a.denote → Prop) (hR : ∀ x ∈ (l.eval ρ).take Kc, R x) :
    exprFitsW w (aEnc ℓ Pt) (.foldrB Kc l .nil (.ite (.not c) (.cons .v0 .v1) .v1)) ρ ∧
      ((Expr.foldrB Kc l .nil (.ite (.not c) (.cons .v0 .v1) .v1)).eval ρ).length ≤
        (l.eval ρ).length ∧
      ∀ y ∈ (Expr.foldrB Kc l .nil (.ite (.not c) (.cons .v0 .v1) .v1)).eval ρ, R y := by
  have hw := ctx.hw64
  have hnoF : exprNoOp (Expr.ite (.not c) (.cons (Expr.v0 (O := AOps)) .v1) .v1) = true := by
    simp only [exprNoOp, exprNoOp_of_trivFits c hc, Bool.and_eq_true, true_and]; and_intros <;> rfl
  obtain ⟨hf, -, hinv⟩ := fw_foldrB ctx Kc hK l .nil (.ite (.not c) (.cons .v0 .v1) .v1) ρ R
    (fun m (acc : (Ty.list a).denote) => acc.length ≤ m ∧ ∀ y ∈ acc, R y)
    (Bl := exprWork ctx.W.f l ρ) (Bz := 0) (Bf := 0) ⟨hl, le_rfl, hR⟩
    ⟨trivial, le_rfl, by simp [Expr.eval]⟩ (fun _ _ => exprWork_le_zero_of_noOp ctx.W.f _ hnoF _)
    (fun m hm x hx acc hacc => by
      have hcf := exprFitsW_of_trivFits hw (aEnc ℓ Pt) c hc (.cons x (.cons acc ρ))
      have hfit : Fits w (acc.length + 1) := fitsW_of_lt64 hw (by omega)
      cases hcv : c.eval (.cons x (.cons acc ρ)) with
      | false =>
        refine ⟨⟨hcf, ?_⟩, ?_⟩
        · simp only [Expr.eval, hcv, Bool.not_false, ite_true]; exact ⟨trivial, trivial, hfit⟩
        · simp only [Expr.eval, hcv, Bool.not_false, ite_true, Expr.v0, Expr.v1, Env.get,
            List.length_cons, List.mem_cons]
          exact ⟨by omega, fun y hy => hy.elim (fun h => h ▸ hx) (hacc.2 y)⟩
      | true =>
        refine ⟨⟨hcf, ?_⟩, ?_⟩
        · simp only [Expr.eval, hcv, Bool.not_true, Bool.false_eq_true, ite_false]; trivial
        · simp only [Expr.eval, hcv, Bool.not_true, Bool.false_eq_true, ite_false, Expr.v1, Env.get]
          exact ⟨by omega, hacc.2⟩)
  exact ⟨hf, hinv.1.trans (List.length_take_le' _ _), hinv.2⟩

theorem fw_e2eDeleteE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} (q : ℕ) (hq : q < 2 ^ 64)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (pos : Expr EOps Γ posTy) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hpos : exprFitsW w (aEnc ℓ Pt) (LE pos) ρ)
    {e N : ℕ} (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eDeleteE q s pos)) ρ ∧
      E0GsFit ℓ Pt e N ((LE (e2eDeleteE q s pos)).eval ρ) := by
  have hw := ctx.hw64
  obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hg
  have hT := fw_filterFoldr ctx q hq
    (LE (e2eGsTrans (.fst .v0) : Expr EOps (.prod (e2eGsTy ℓ) posTy :: Γ) _))
    (LE (posEq (e2eRecPos .v0) (.snd .v2) :
      Expr EOps (e2eRecTy ℓ :: .list (e2eRecTy ℓ) :: .prod (e2eGsTy ℓ) posTy :: Γ) .bool))
    (Env.cons ((LE s).eval ρ, (LE pos).eval ρ) ρ)
    (exprFitsW_of_trivFits hw _ _ (exprTrivFits_liftExpr _ rfl) _)
    (exprTrivFits_liftExpr _ rfl) (E0RecFit ℓ Pt N) (fun x hx => h7 x (List.mem_of_mem_take hx))
  have hC := fw_filterFoldr ctx q hq
    (LE (e2eGsChall (.fst .v0) : Expr EOps (.prod (e2eGsTy ℓ) posTy :: Γ) _))
    (LE (posEq .v0 (.snd .v2) :
      Expr EOps (posTy :: .list posTy :: .prod (e2eGsTy ℓ) posTy :: Γ) .bool))
    (Env.cons ((LE s).eval ρ, (LE pos).eval ρ) ρ)
    (exprFitsW_of_trivFits hw _ _ (exprTrivFits_liftExpr _ rfl) _)
    (exprTrivFits_liftExpr _ rfl) (fun p => p.2.1 ≤ N ∧ p.2.2 ≤ N)
    (fun x hx => h9 x (List.mem_of_mem_take hx))
  have hCm := fw_filterFoldr ctx q hq
    (LE (e2eGsComp (.fst .v0) : Expr EOps (.prod (e2eGsTy ℓ) posTy :: Γ) _))
    (LE (posEq .v0 (.snd .v2) :
      Expr EOps (posTy :: .list posTy :: .prod (e2eGsTy ℓ) posTy :: Γ) .bool))
    (Env.cons ((LE s).eval ρ, (LE pos).eval ρ) ρ)
    (exprFitsW_of_trivFits hw _ _ (exprTrivFits_liftExpr _ rfl) _)
    (exprTrivFits_liftExpr _ rfl) (fun p => p.2.1 ≤ N ∧ p.2.2 ≤ N)
    (fun x hx => h11 x (List.mem_of_mem_take hx))
  refine ⟨⟨⟨hs, hpos⟩, trivial, trivial, trivial, trivial, trivial, trivial, hT.1, hC.1, hCm.1,
    trivial, trivial, trivial⟩, ?_⟩
  simp only [Expr.eval] at hT hC hCm
  simp only [e2eDeleteE, liftExpr, Expr.eval, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
    e2eGsIdx, e2eGsTL, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, liftVar, Env.get]
  exact ⟨hA, hB, h1, h2, h3, h4, h5, le_trans hT.2.1 h6, hT.2.2, le_trans hC.2.1 h8, hC.2.2,
    le_trans hCm.2.1 h10, hCm.2.2, h12, h13, h14, h15, h16, h17⟩

theorem e0_tblUpd_le {c b : Prop} [Decidable c] [Decidable b] {f g : ℕ → ℕ} {M a v j : ℕ}
    (hf : ∀ i, f i ≤ M) (hg : ∀ i, g i ≤ M) (hv : v ≤ M) :
    (if j = a then (if b then v else (if c then f else g) a) else (if c then f else g) j) ≤ M := by
  split_ifs <;> first | exact hv | exact hf _ | exact hg _

theorem fw_e2eAcceptE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} (q : ℕ) (hq : q < 2 ^ 64)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p : Expr EOps Γ .bool)
    (st' : Expr EOps Γ CryptoVerification.E2E.Costed.GhostStT)
    (pos : Expr EOps Γ posTy) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ)
    (hst : exprFitsW w (aEnc ℓ Pt) (LE st') ρ) (hpos : exprFitsW w (aEnc ℓ Pt) (LE pos) ρ)
    {e e' N : ℕ} (hee : e ≤ e') (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ))
    (hstv : GhostSnapTightW ℓ Pt e' ((LE st').eval ρ))
    (hpe : ((LE pos).eval ρ).2.1 ≤ N) (hpi : ((LE pos).eval ρ).2.2 ≤ N + 2 ^ 32) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eAcceptE q s p st' pos)) ρ ∧
      E0GsFit ℓ Pt e' N ((LE (e2eAcceptE q s p st' pos)).eval ρ) := by
  have hw := ctx.hw64
  obtain ⟨hdF, hdG⟩ := fw_e2eDeleteE ctx q hq s pos ρ hs hpos hg
  refine ⟨⟨⟨hdF, hp, hst, hpos⟩, exprFitsW_of_trivFits hw _ _ (exprTrivFits_liftExpr _ rfl) _⟩, ?_⟩
  unfold e2eAcceptE; simp only [liftExpr, Expr.eval]
  generalize (LE (e2eDeleteE q s pos)).eval ρ = D at hdG ⊢
  generalize (LE st').eval ρ = sv at hstv ⊢
  generalize (LE pos).eval ρ = ps at hpe hpi ⊢
  generalize hpv : (LE p).eval ρ = pv
  simp only [_root_.CryptoGames.SM.pSet, pGet, maxN, leN, _root_.CryptoGames.SM.maxAccSet,
    _root_.CryptoGames.SM.maxAccGet, posEpoch, posIdx, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
    e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
    e2eGsCorrs, Expr.v0, liftVar, Env.get, liftExpr, Expr.eval]
  obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hdG
  cases pv
  · simp only [env_get_zero, Bool.false_eq_true, ite_false]
    have h12' := h12 ps.2.1
    refine ⟨hstv, hB.mono hee, ?_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, h13, h14, h15,
      h16, h17⟩
    · (try dsimp only); split <;> omega
    · intro j; exact e0_tblUpd_le h13 h12 hpi
  · simp only [env_get_zero, ite_true]
    have h13' := h13 ps.2.1
    refine ⟨hA.mono hee, hstv, h1, ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, h14, h15,
      h16, h17⟩
    · (try dsimp only); split <;> omega
    · intro j; exact e0_tblUpd_le h13 h12 hpi

end GsBook

/-! ## §4. `SpkEpoch0InjRefuse` — Shape-OK Fits, `ok_notE`, In-Transit Scan, & Inject Refuse -/

section Shape

variable {S : Sig} {O : Ops S}

@[expose] def exprShapeOK : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil | _, _, .nat _ => true
  | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a
  | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => exprShapeOK a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .take a b | _, _, .tget a b | _, _, .letE a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => exprShapeOK a && exprShapeOK b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => (exprShapeOK a && exprShapeOK b) && exprShapeOK c
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ | _, _, .op _ _ => false

@[expose] def exprConstMax : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => 0
  | _, _, .nat n => n
  | _, _, .divK k a | _, _, .modK k a | _, _, .mulK k a => max k (exprConstMax a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => exprConstMax a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b | _, _, .cons a b =>
      max (exprConstMax a) (exprConstMax b)
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      max K (max (exprConstMax a) (exprConstMax b))
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      max (max (exprConstMax a) (exprConstMax b)) (exprConstMax c)
  | _, _, .foldrB K a b c => max K (max (max (exprConstMax a) (exprConstMax b)) (exprConstMax c))
  | _, _, .op _ a => exprConstMax a

theorem exprNoOp_of_shapeOK :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprShapeOK e = true → exprNoOp e = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _ | _, _, .nil, _
  | _, _, .nat _, _ => rfl
  | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h
  | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      exprNoOp_of_shapeOK a h
  | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .take a b, h | _, _, .tget a b, h | _, _, .letE a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨exprNoOp_of_shapeOK a ha, exprNoOp_of_shapeOK b hb⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .tset a b c, h | _, _, .foldrB _ a b c, h => by
      obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      exact Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨exprNoOp_of_shapeOK a ha, exprNoOp_of_shapeOK b hb⟩,
         exprNoOp_of_shapeOK c hc⟩
  | _, _, .add _ _, h | _, _, .mulK _ _, h | _, _, .cons _ _, h | _, _, .op _ _, h =>
      Bool.noConfusion h

theorem exprFitsW_of_shapeOK {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprShapeOK e = true → Fits w (exprConstMax e) → ∀ (ρ : Env Γ), exprFitsW w enc e ρ
  | _, _, .var _, _, _, _ | _, _, .unit, _, _, _ | _, _, .bool _, _, _, _
  | _, _, .none, _, _, _ | _, _, .nil, _, _, _ => by simp only [exprFitsW]
  | _, _, .nat _, _, hc, _ => by simp only [exprFitsW]; exact hc
  | _, _, .divK _ a, h, hc, ρ | _, _, .modK _ a, h, hc, ρ => by
      simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        exprFitsW_of_shapeOK enc a h (fits_of_le hc (le_max_right _ _)) ρ⟩
  | _, _, .not a, h, hc, ρ | _, _, .fst a, h, hc, ρ | _, _, .snd a, h, hc, ρ
  | _, _, .inl a, h, hc, ρ | _, _, .inr a, h, hc, ρ | _, _, .some a, h, hc, ρ
  | _, _, .len a, h, hc, ρ | _, _, .tconst a, h, hc, ρ => by
      simp only [exprFitsW]; exact exprFitsW_of_shapeOK enc a h hc ρ
  | _, _, .sub a b, h, hc, ρ | _, _, .lt a b, h, hc, ρ | _, _, .eqN a b, h, hc, ρ
  | _, _, .and a b, h, hc, ρ | _, _, .pair a b, h, hc, ρ | _, _, .take a b, h, hc, ρ
  | _, _, .tget a b, h, hc, ρ => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h; simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨exprFitsW_of_shapeOK enc a ha (fits_of_le hc (le_max_left _ _)) ρ,
        exprFitsW_of_shapeOK enc b hb (fits_of_le hc (le_max_right _ _)) ρ⟩
  | _, _, .letE a b, h, hc, ρ => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h; simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨exprFitsW_of_shapeOK enc a ha (fits_of_le hc (le_max_left _ _)) ρ,
        exprFitsW_of_shapeOK enc b hb (fits_of_le hc (le_max_right _ _)) _⟩
  | _, _, .appendL _ a b, h, hc, ρ => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h; simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        exprFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ,
        exprFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) ρ⟩
  | _, _, .findB _ l p, h, hc, ρ | _, _, .anyB _ l p, h, hc, ρ | _, _, .mapB _ l p, h, hc, ρ => by
      obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.mp h; simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        exprFitsW_of_shapeOK enc l hl (fits_of_le hc (by omega)) ρ,
        fun _ _ => exprFitsW_of_shapeOK enc p hp (fits_of_le hc (by omega)) _⟩
  | _, _, .ite a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, exprConstMax] at hc ⊢
      refine ⟨exprFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ, ?_⟩
      cases a.eval ρ <;>
        [exact exprFitsW_of_shapeOK enc c hc' (fits_of_le hc (by omega)) ρ;
         exact exprFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) ρ]
  | _, _, .caseOpt a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, exprConstMax] at hc ⊢
      refine ⟨exprFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ, ?_⟩
      cases a.eval ρ with
      | none => exact exprFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) ρ
      | some _ => exact exprFitsW_of_shapeOK enc c hc' (fits_of_le hc (by omega)) _
  | _, _, .caseSum a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, exprConstMax] at hc ⊢
      refine ⟨exprFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ, ?_⟩
      cases a.eval ρ with
      | inl _ => exact exprFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) _
      | inr _ => exact exprFitsW_of_shapeOK enc c hc' (fits_of_le hc (by omega)) _
  | _, _, .tset a b c, h, hc, ρ => by
      obtain ⟨hab, hc'⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨exprFitsW_of_shapeOK enc a ha (fits_of_le hc (by omega)) ρ,
        exprFitsW_of_shapeOK enc b hb (fits_of_le hc (by omega)) ρ,
        exprFitsW_of_shapeOK enc c hc' (fits_of_le hc (by omega)) ρ⟩
  | _, _, .foldrB _ l z f, h, hc, ρ => by
      obtain ⟨hlz, hf⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨hl, hz⟩ := Bool.and_eq_true_iff.mp hlz
      simp only [exprFitsW, exprConstMax] at hc ⊢
      exact ⟨fits_of_le hc (le_max_left _ _),
        exprFitsW_of_shapeOK enc l hl (fits_of_le hc (by omega)) ρ,
        exprFitsW_of_shapeOK enc z hz (fits_of_le hc (by omega)) ρ,
        fun _ _ _ => exprFitsW_of_shapeOK enc f hf (fits_of_le hc (by omega)) _⟩
  | _, _, .add _ _, h, _, _ | _, _, .mulK _ _, h, _, _ | _, _, .cons _ _, h, _, _
  | _, _, .op _ _, h, _, _ => Bool.noConfusion h

end Shape

theorem loopX_le_mul_mem {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs.take K, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum :=
    List.sum_le_sum fun x hx => hf x hx
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  exact (h1.trans h2.le).trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

theorem ok_notE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    {Q : Env Γ → Bool → Prop} {Ba : ℕ}
    (ha : CtxOK ctx P (.ret ea) (fun ρ b => Q ρ (!b)) Ba) :
    CtxOK ctx P (.ret (.not ea)) Q Ba := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.not ea)) Q Ba
  by_cases hq : qFree ctx.tbl (.not ea) = true
  · rw [ctx.liftReE_of_qFree (.not ea) hq]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) (fun ρ b => Q ρ (!b)) Ba := by
      have h := ha; change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC (.ret ea)) _ Ba at h
      rwa [ctx.liftReC_ret, ctx.liftReE_of_qFree ea hq] at h
    exact SessOK.ret ctx.A ctx.W (fun ρ hp hρ => ha'.fits ρ hp hρ)
      (fun ρ hp hρ => ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp]))
      (fun ρ hp hρ => ha'.dyn ρ hp hρ)
  · simp only [Bool.not_eq_true] at hq
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.not ea) =
        .bind (liftE _ _ _ _ ea) (.ret (.not (.var .zero))) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    have hEq : ctx.liftReE (.not ea) = reSampC ctx.f
        (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
          (.bind (liftE _ _ _ _ ea) (.ret (.not (.var .zero))))
          (hl ▸ noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (.not ea))) := by
      dsimp only [SpkLiftCtx.liftReE]; generalize_proofs h1 h2; revert h1; rw [hl]; intro _; rfl
    rw [hEq]
    exact (SessOK.bind ha (SessOK.ret ctx.A ctx.W (e := .not (.var .zero)) (B := 0)
      (fun _ _ _ => trivial) (fun ρ' ⟨_, hq0⟩ _ => by rcases ρ' with _ | ⟨_, _⟩; exact hq0)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

section Refuse

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "L" e => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) e

abbrev e0IjScanB (q : ℕ) : ℕ := q * (2 ^ 8 * ℓ + 2 ^ 28)
abbrev e0IjRefuseB (n q : ℕ) : ℕ := e0IjScanB ℓ q + (97 * n + 2 ^ 21)

theorem e0IjScanB_le {q : ℕ} (hℓ : ℓ < 10 ^ 6) : e0IjScanB ℓ q ≤ 2 ^ 29 * q := by
  unfold e0IjScanB
  exact (Nat.mul_le_mul_left q (by omega : 2 ^ 8 * ℓ + 2 ^ 28 ≤ 2 ^ 29)).trans_eq (Nat.mul_comm _ _)

variable {ℓ w Pt C K Dh encPt encT decT lam} in
theorem fw_inTransitScan (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {n q : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (pE : Expr EOps Γ .bool) (cE : Expr EOps Γ (.base (.bytes 32)))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {Bg Bp Bc : ℕ}
    (hg : exprFitsW w (aEnc ℓ Pt) (L gsE) ρ ∧ exprWork ctx.W.f (L gsE) ρ ≤ Bg)
    (hp : exprFitsW w (aEnc ℓ Pt) (L pE) ρ ∧ exprWork ctx.W.f (L pE) ρ ≤ Bp)
    (hc : exprFitsW w (aEnc ℓ Pt) (L cE) ρ ∧ exprWork ctx.W.f (L cE) ρ ≤ Bc)
    (hrec : ∀ r ∈ ((L gsE).eval ρ).2.2.2.2.2.2.1, (aEnc ℓ Pt (.bytes 32) r.2.2.1).length ≤ e0Blob ℓ)
    (hcl : (aEnc ℓ Pt (.bytes 32) ((L cE).eval ρ)).length ≤ n) :
    exprFitsW w (aEnc ℓ Pt) (L (e2eInTransitE q gsE pE cE)) ρ ∧
      exprWork ctx.W.f (L (e2eInTransitE q gsE pE cE)) ρ ≤ Bg + Bp + Bc + e0IjScanB ℓ q := by
  have hw64 := ctx.hw64
  have hent : ∀ x ∈ ((L gsE).eval ρ).2.2.2.2.2.2.1,
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 32 32)
        (x.2.2.1, (L cE).eval ρ) + 1)) ∧
      ctx.W.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (x.2.2.1, (L cE).eval ρ) ≤
        2 ^ 8 * ℓ + 2 ^ 28 := by
    intro x hx; have hxl := hrec x hx; rw [aEnc_bytes_length] at hxl hcl
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (x.2.2.1, (L cE).eval ρ) + 1 ≤ n + 2 ^ 20 := by
      change (1 + ((x.2.2.1.length + 31) / 32 + 1) + ((((L cE).eval ρ).length + 31) / 32 + 1)) + 1 + 1 ≤ _
      simp only [e0Blob] at hxl; omega
    refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ hio) hnW, ?_⟩
    have h1 := ctx.wf_le_nonPtEq (.inl (.inl (.inl (.inl (.bytesEq 32 32)))))
      (by intro h; nomatch h) (x.2.2.1, (L cE).eval ρ)
    have hcost : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost
        (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) = 64 := rfl
    have hsz : Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessPureOpSz ℓ Pt
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        w (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (x.2.2.1, (L cE).eval ρ) =
        min x.2.2.1.length ((L cE).eval ρ).length / w + 1 := rfl
    rw [hcost, hsz] at h1
    have hm : min x.2.2.1.length ((L cE).eval ρ).length / w ≤ x.2.2.1.length / 64 :=
      (Nat.div_le_div_left hw64 (by norm_num)).trans' (Nat.div_le_div_right (min_le_left _ _))
    simp only [e0Blob] at hxl
    generalize min x.2.2.1.length ((L cE).eval ρ).length / w = b at h1 hm
    generalize x.2.2.1.length = a at hm hxl
    have ha : a ≤ 8 * ℓ + 2 ^ 22 := by omega
    have hb : b ≤ ℓ / 8 + 2 ^ 16 := by omega
    have h2 : 1600 * b ≤ 200 * ℓ + 1600 * 2 ^ 16 := by omega
    exact h1.trans (by omega)
  refine ⟨⟨⟨hg.1, hp.1, hc.1⟩, fits_le40 hw64 hq.le, by simp only [e2eGsTrans, liftExpr, exprFitsW, Expr.v0],
      fun x hx => ?_⟩, ?_⟩
  · obtain ⟨hfio, _⟩ := hent x (List.mem_of_mem_take hx)
    simp only [bytesEqE, e2eRecCt, e2eRecPos, boolEq, posSender, liftExpr, exprFitsW]
    exact ⟨⟨trivial, by split <;> trivial⟩, ⟨trivial, trivial⟩, trivial, hfio⟩
  · simp only [e2eInTransitE, e2eGsTrans, bytesEqE, e2eRecCt, e2eRecPos, boolEq, posSender,
      liftExpr, exprWork, Expr.v0, Expr.v1, zero_add, add_zero, max_self]
    refine le_trans (Nat.add_le_add (Nat.add_le_add hg.2 (Nat.add_le_add hp.2 hc.2))
      (loopX_le_mul_mem q (2 ^ 8 * ℓ + 2 ^ 28) _ fun x hx =>
        (Nat.add_le_add (exprWork_le_zero_of_noOp _ _ rfl _)
          (hent x (List.mem_of_mem_take hx)).2).trans_eq (zero_add _)))
      (by simp only [e0IjScanB]; omega)

theorem fw_isSome {S : Sig} {O : Ops S} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {opX : (o : O.Op) → (O.dom o).denote → ℕ} {Γ : List (Ty S)} {τ : Ty S}
    (a : Expr O Γ (.opt τ)) (ρ : Env Γ) {Ba : ℕ}
    (ha : exprFitsW w enc a ρ ∧ exprWork opX a ρ ≤ Ba) :
    exprFitsW w enc (.caseOpt a (.bool false) (.bool true)) ρ ∧
      exprWork opX (.caseOpt a (.bool false) (.bool true)) ρ ≤ Ba :=
  ⟨⟨ha.1, by split <;> trivial⟩, by
    have := ha.2; simp only [exprWork]; cases a.eval ρ <;> simp only [Option.elim] <;> omega⟩

local macro "e0_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, smRRecvE, e2eGsWin, e2eGsEpoch,
    e2eGsTrans, e2eGsTL, boolEq, posSender, otherE, e2eRecPos, orE, max_le_iff, Nat.zero_le,
    true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

abbrev e0IjXT : Ty ESig :=
  ReductionDsl.Ty.prod (e2eGsTy ℓ) (ReductionDsl.Ty.prod .bool (.base (.bytes 32)))
local notation "XT" => e0IjXT ℓ

abbrev e0IjRefuseCondE (q Δ : ℕ) (Γ : List (Ty ESig)) : Expr EOps (XT :: Γ) .bool :=
  orE (e2eGsWin (.fst .v0))
    (orE (isSomeE (e2eInTransitE q (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))))
      (orE (.not (e2eSafeInjE Δ (.fst .v0))) (.not (ratchetKeyAdmissibleE (.snd (.snd .v0))))))

variable {ℓ w Pt C K Dh encPt encT decT lam} in
theorem e0IjRefuse_ok (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {n q Δ e N : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (hN : N < 2 ^ 40) (hΔ : Δ < 2 ^ 40) {Γ : List (Ty ESig)}
    {P : Env (liftTy (Pt := Pt) XT :: liftCtx (Pt := Pt) Γ) → Prop}
    (hP : ∀ ρ, P ρ → E0GsFit ℓ Pt e N (envHd ρ).1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n) :
    CtxOK ctx P (.ret (L (e0IjRefuseCondE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT)
      (decT := decT) (q := q) (Δ := Δ) (Γ := Γ)))) (fun _ _ => True) (e0IjRefuseB ℓ n q) := by
  have hw64 := ctx.hw64
  refine ok_monoB ctx (B := 0 + (e0IjScanB ℓ q + (0 + (0 + (97 * n + 2 ^ 21))))) ?_
    (by simp only [e0IjRefuseB]; omega)
  refine ok_iteE ctx _ _ _
    (ok_noOpE ctx _ rfl fun _ _ _ => ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _, trivial⟩)
    (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, trivial⟩) ?_
  refine ok_iteE ctx _ _ _ ?_ (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, trivial⟩) ?_
  · refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
    obtain ⟨hG, hcl⟩ := hP ρ hp; rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    have hs := fw_isSome _ _ (fw_inTransitScan ctx hq hℓ hnW (Bg := 0) (Bp := 0) (Bc := 0)
      (Γ := XT :: Γ) (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (Env.cons (g, p, c) ρ0)
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      (fun r hr => (hG.2.2.2.2.2.2.2.2.1 r hr).2.2.2) hcl)
    exact ⟨hs.1, hs.2.trans (by omega), trivial⟩
  · refine ok_iteE ctx _ _ _ ?_ (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, trivial⟩) ?_
    · refine ok_noOpE ctx _ rfl fun ρ hp _ => ⟨?_, trivial⟩
      obtain ⟨hG, -⟩ := hP ρ hp; rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
      simp only [e2eSafeInjE, healedByE, minN, leN, e2eGsTL, e2eGsEpoch, liftExpr, exprFitsW,
        Expr.v0, Expr.v1, true_and, and_true]
      refine ⟨by split <;> trivial, ?_⟩
      split
      · trivial
      · rename_i x hx
        exact ⟨fitsW_of_lt64 hw64 (by omega),
          fitsW_of_lt64 hw64 (Nat.lt_of_le_of_lt (Nat.add_le_add_right (hG.2.2.2.2.2.2.1 x hx) Δ) (by omega))⟩
    · refine ok_notE ctx _ (Q := fun _ _ => True)
        (ok_monoB ctx (ok_checkRatchetKeyOnCurve ctx (W_c := n) (Ba := 0) _
          (ok_noOpE ctx _ rfl fun ρ hp _ =>
            ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _,
             by have h := (hP ρ hp).2; rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩; exact h⟩)) (by omega))

variable {ℓ w Pt C K Dh encPt encT decT lam} in
theorem e0IjRefuseBranch_ok (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {e N : ℕ} {Γ : List (Ty ESig)}
    {P : Env (liftTy (Pt := Pt) XT :: liftCtx (Pt := Pt) Γ) → Prop}
    (hP : ∀ ρ, P ρ → E0GsFit ℓ Pt e N (envHd ρ).1) :
    CtxOK ctx P (.ret (L (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) .none)
        (.fst .v0) : Expr EOps (XT :: Γ) _)))
      (fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2) 0 := by
  have hw64 := ctx.hw64; have hw192 := ctx.hw192
  refine ok_noOpE ctx _ rfl fun ρ hp _ =>
    ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by e0_cmax)) _,
     fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
       (fun _ h => nomatch h) (fun _ h => nomatch h),
     by have h := hP ρ hp; rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩
        exact h.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩

end Refuse

/-! ## §5. `SpkEpoch0DlArm`, `SpkEpoch0InjArm`, & `SpkEpoch0CorrArm` -/

abbrev e0FindStepB (ℓ : ℕ) : ℕ := 1600 * 64 + 1600 * (e0Blob ℓ + 1)

theorem e0_inTransit_mem {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (q : ℕ) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (gsE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (e2eGsTy ℓ))
    (pE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .bool)
    (cE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
      (CryptoVerification.E2E.Costed.B 32))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (r : (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote)
    (h : (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (e2eInTransitE q gsE pE cE)).eval ρ = some r) :
    r ∈ ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) gsE).eval ρ).2.2.2.2.2.2.1 := by
  simp only [e2eInTransitE, e2eGsTrans, liftExpr, Expr.eval, Expr.v0] at h
  exact List.mem_of_mem_take (List.mem_of_find?_eq_some h)

section DlFit

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]

theorem e0TrackFit_blob {N : ℕ} {tr : (kemSessionTrackT ℓ Pt).denote}
    (h : E0TrackFit ℓ Pt w N tr) : ∀ x ∈ tr.2, (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ :=
  h.2.2.2.2.2.2.1

theorem e0KemTrFit_of_trackFit {N : ℕ} {tr : (kemSessionTrackT ℓ Pt).denote}
    (h : E0TrackFit ℓ Pt w N tr) : E0KemTrFit ℓ w Pt N tr.1 :=
  let ⟨hv, h1, _, h3, h4, h5, _, h7, h8⟩ := h
  ⟨hv.1, h1, h3, h4, h5, h7, h8⟩

theorem e0TrackFit_post {N : ℕ} {tr tr' : (kemSessionTrackT ℓ Pt).denote}
    (h : E0TrackFit ℓ Pt w N tr) (hk : E0KemTrFit ℓ w Pt N tr'.1) (hw : tr'.2 = tr.2) :
    E0TrackFit ℓ Pt w N tr' := by
  obtain ⟨hv, -, h2, -, -, -, h6, -, -⟩ := h
  obtain ⟨hkv, hk1, hk2, hk3, hk4, hk5, hk6⟩ := hk
  refine ⟨⟨hkv, ?_⟩, hk1, ?_, hk2, hk3, hk4, ?_, hk5, hk6⟩ <;> rw [hw]
  · exact hv.2
  · exact h2
  · exact h6

end DlFit

abbrev e0IjElseB (ℓ n : ℕ) : ℕ := 6 + (330 * n + 8192 * ℓ + 8 * 2 ^ 36)

section InjHelpers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

theorem ij_eval_liftExpr_pair {Γ : List (Ty ESig)} {t u : Ty ESig}
    (a : Expr EOps Γ t) (b : Expr EOps Γ u) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (LE (.pair a b)).eval ρ = ((LE a).eval ρ, (LE b).eval ρ) := rfl

local macro "ij_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, e2eGsEpoch, e2eGsTL, e2eGsTrans, e2eGsComp,
    e2eCompContainsE, e2eRecPos, posEq, posEpoch, pGet, orE, boolEq, posSender, posIdx,
    max_le_iff, Nat.zero_le, true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

theorem fw_e2eTrivialA [BitCodec Pt] {w : ℕ} (hw64 : 64 ≤ w) {Γ : List (Ty ESig)}
    (q Δ : ℕ) (hq : q ≤ 2 ^ 39) (hΔ : Δ ≤ 2 ^ 39)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (pos : Expr EOps Γ posTy) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hpos : exprFitsW w (aEnc ℓ Pt) (LE pos) ρ)
    (htL : ∀ t, ((LE s).eval ρ).2.2.2.2.2.1 = some t → t ≤ 2 ^ 40) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eTrivialE q Δ s pos)) ρ := by
  unfold e2eTrivialE orE healedByE leN
  refine ⟨⟨hs, hpos⟩, exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _, ?_⟩
  split
  · trivial
  refine ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _,
    ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _,
      exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by ij_cmax)) _⟩, trivial, ?_⟩
  split
  · trivial
  · rename_i x hx
    exact ⟨trivial, trivial, fits_le41 hw64 (by omega),
      fits_le41 hw64 (le_trans (Nat.add_le_add (htL x hx) hΔ) (by norm_num))⟩

end InjHelpers

private theorem pGet_evalB {S' : Sig} {O' : Ops S'} {Γ : List (Ty S')} {t : Ty S'}
    (m : Expr O' Γ (.prod t t)) (b : Expr O' Γ .bool) (ρ : Env Γ) :
    (pGet m b).eval ρ = if b.eval ρ then (m.eval ρ).2 else (m.eval ρ).1 := rfl

private theorem fw_maxN {S' : Sig} {O' : Ops S'} {w : ℕ} {enc : (b : S'.Base) → S'.den b → List Bool}
    {Γ : List (Ty S')} (a b : Expr O' Γ .nat) (ρ : Env Γ) :
    exprFitsW w enc (maxN a b) ρ ↔ exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ := by
  simp only [maxN, leN, exprFitsW, Expr.v0, and_true, ite_self]

private theorem fw_maxOptE {S' : Sig} {O' : Ops S'} {w : ℕ}
    {enc : (b : S'.Base) → S'.den b → List Bool}
    {Γ : List (Ty S')} (a : Expr O' Γ (.opt .nat)) (b : Expr O' Γ .nat) (ρ : Env Γ) :
    exprFitsW w enc (maxOptE a b) ρ ↔ exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ := by
  simp only [maxOptE, exprFitsW, fw_maxN, Expr.v0, Expr.v1, and_true, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, by split <;> trivial⟩⟩

private theorem fw_pGet {S' : Sig} {O' : Ops S'} {w : ℕ} {enc : (b : S'.Base) → S'.den b → List Bool}
    {Γ : List (Ty S')} {t : Ty S'} (m : Expr O' Γ (.prod t t)) (b : Expr O' Γ .bool) (ρ : Env Γ) :
    exprFitsW w enc (pGet m b) ρ ↔ exprFitsW w enc m ρ ∧ exprFitsW w enc b ρ := by
  simp only [pGet, exprFitsW, Expr.v0, and_true, ite_self]

private theorem maxOpt_le {tL : Option ℕ} {x N : ℕ} (htL : ∀ t, tL = some t → t ≤ N) (hx : x ≤ N) :
    CryptoGames.SM.maxOpt tL x ≤ N := by
  cases tL with | none => exact hx | some l => exact max_le (htL l rfl) hx

section Helpers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

theorem eval_liftExpr_pair {Γ : List (Ty ESig)} {t u : Ty ESig}
    (a : Expr EOps Γ t) (b : Expr EOps Γ u) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (LE (.pair a b)).eval ρ = ((LE a).eval ρ, (LE b).eval ρ) := rfl

private theorem eval_afterCorrA [BitCodec Pt]
    (ρ0 : Env (liftCtx (Pt := Pt) [.prod (e2eGsTy ℓ) .bool]))
    (g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) (p : Bool) :
    (LE (e2eAfterCorrAllowedE (ℓ := ℓ)
        (.fst (Expr.v0 (Γ := [.prod (e2eGsTy ℓ) .bool]) (t := .prod (e2eGsTy ℓ) .bool)))
        (.snd .v0))).eval (Env.cons (g, p) ρ0) =
    (g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1,
      some (CryptoGames.SM.maxOpt g.2.2.2.2.2.1 (max g.2.2.2.1.1 g.2.2.2.1.2)),
      g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.1,
      CryptoGames.SM.maxOpt g.2.2.2.2.2.1 (max g.2.2.2.1.1 g.2.2.2.1.2) :: g.2.2.2.2.2.2.2.2.2.2.1,
      (p, if p then g.2.2.2.1.2 else g.2.2.2.1.1) :: g.2.2.2.2.2.2.2.2.2.2.2) := by
  have h1 : ∀ {Γ} (a b : Expr EOps Γ .nat), LE (maxN a b) = maxN (LE a) (LE b) := fun _ _ => rfl
  have h2 : ∀ {Γ} (a : Expr EOps Γ (.opt .nat)) (b : Expr EOps Γ .nat),
      LE (maxOptE a b) = maxOptE (LE a) (LE b) := fun _ _ => rfl
  have h3 : ∀ {Γ t} (m : Expr EOps Γ (.prod t t)) (b : Expr EOps Γ .bool),
      LE (pGet m b) = pGet (LE m) (LE b) := fun _ _ => rfl
  simp only [e2eAfterCorrAllowedE, e2eLeakE, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
    e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    liftExpr, h1, h2, h3, Expr.v0, Expr.v1, liftVar]
  simp only [Expr.eval, CryptoGames.SM.maxOptE_eval, CryptoGames.SM.maxN_eval, pGet_evalB]; rfl

private theorem fw_afterCorrA [BitCodec Pt] {w : ℕ}
    (ρ0 : Env (liftCtx (Pt := Pt) [.prod (e2eGsTy ℓ) .bool]))
    (g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) (p : Bool)
    (hlk : Fits w (g.2.2.2.2.2.2.2.2.2.2.1.length + 1))
    (hcr : Fits w (g.2.2.2.2.2.2.2.2.2.2.2.length + 1)) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eAfterCorrAllowedE (ℓ := ℓ)
        (.fst (Expr.v0 (Γ := [.prod (e2eGsTy ℓ) .bool]) (t := .prod (e2eGsTy ℓ) .bool)))
        (.snd .v0))) (Env.cons (g, p) ρ0) := by
  have h1 : ∀ {Γ} (a b : Expr EOps Γ .nat), LE (maxN a b) = maxN (LE a) (LE b) := fun _ _ => rfl
  have h2 : ∀ {Γ} (a : Expr EOps Γ (.opt .nat)) (b : Expr EOps Γ .nat),
      LE (maxOptE a b) = maxOptE (LE a) (LE b) := fun _ _ => rfl
  have h3 : ∀ {Γ t} (m : Expr EOps Γ (.prod t t)) (b : Expr EOps Γ .bool),
      LE (pGet m b) = pGet (LE m) (LE b) := fun _ _ => rfl
  simp only [e2eAfterCorrAllowedE, e2eLeakE, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
    e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    liftExpr, h1, h2, h3, Expr.v0, Expr.v1, liftVar, exprFitsW, fw_maxN, fw_maxOptE, fw_pGet,
    and_true, true_and]
  exact ⟨hlk, hcr⟩

end Helpers

theorem e0CrAccept_ok {ℓ w e N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {P : Env (liftCtx (Pt := Pt) [.prod (e2eGsTy ℓ) .bool, .prod (e2eGsTy ℓ) .bool]) → Prop}
    (hN : N < 2 ^ 40) (hG_of : ∀ ρ, P ρ → E0GsFit ℓ Pt e N (envHd ρ).1) :
    CtxOK ctx P
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam)
        (.pair (smRCorrE (.some (pGet (e2eGsSt
          (.fst (Expr.v0 (Γ := [.prod (e2eGsTy ℓ) .bool]) (t := .prod (e2eGsTy ℓ) .bool))))
          (.snd .v0))))
          (e2eAfterCorrAllowedE (.fst .v0) (.snd .v0)))))
      (fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2) 0 := by
  have hw64 := ctx.hw64; have hw192 := ctx.hw192
  refine ok_noOpE ctx _ rfl fun ρ hP hEnv => ?_
  rcases ρ with _ | ⟨⟨g, p⟩, ρ0⟩
  have hG : E0GsFit ℓ Pt e N g := hG_of _ hP
  obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hG
  have h1n : @LE.le ℕ _ g.2.2.2.1.1 N := h1; have h2n : @LE.le ℕ _ g.2.2.2.1.2 N := h2
  have h3n : @LE.le ℕ _ g.2.2.2.2.1.1 N := h3; have h4n : @LE.le ℕ _ g.2.2.2.2.1.2 N := h4
  refine ⟨⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by
      simp only [exprConstMax, liftExpr, Expr.v0, smRCorrE, e2eGsSt, pGet, max_le_iff,
        Nat.zero_le, and_self])) _,
    fw_afterCorrA ρ0 g p (fits_le40 hw64 (by omega)) (fits_le40 hw64 (by omega))⟩, ?_⟩
  rw [eval_liftExpr_pair, eval_afterCorrA]
  refine ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _
      ⟨trivial, trivial, by cases p; exact hEnv.1.1.1.1; exact hEnv.1.1.1.2⟩
      (fun _ h => nomatch h) (fun _ hg' => by cases hg'; cases p; exact hA.1.2.2.2.2; exact hB.1.2.2.2.2),
    ?_⟩
  have hmx := maxOpt_le h5 (max_le h1n h2n)
  dsimp only [E0GsFit, e0Grow]
  refine ⟨hA.mono (by omega), hB.mono (by omega), Nat.le_trans h1n (by omega),
    Nat.le_trans h2n (by omega), Nat.le_trans h3n (by omega), Nat.le_trans h4n (by omega),
    fun _ ht => by cases ht; exact Nat.le_trans hmx (by omega), by omega,
    fun r hr => let ⟨r1, r2, r3, r4⟩ := h7 r hr; ⟨Nat.le_trans r1 (by omega), Nat.le_trans r2 (by omega), r3, r4⟩,
    by omega, fun p' hp' => ⟨Nat.le_trans (h9 p' hp').1 (by omega), Nat.le_trans (h9 p' hp').2 (by omega)⟩,
    by omega, fun p' hp' => ⟨Nat.le_trans (h11 p' hp').1 (by omega), Nat.le_trans (h11 p' hp').2 (by omega)⟩,
    fun i => Nat.le_trans (h12 i) (Nat.add_le_add_right (Nat.le_add_right N 4) _),
    fun i => Nat.le_trans (h13 i) (Nat.add_le_add_right (Nat.le_add_right N 4) _),
    by simp only [List.length_cons]; omega,
    fun n hn => by rcases List.mem_cons.mp hn with rfl | hn; exact Nat.le_trans hmx (by omega); exact Nat.le_trans (h15 n hn) (by omega),
    by simp only [List.length_cons]; omega,
    fun pe hpe => by
      rcases List.mem_cons.mp hpe with rfl | hpe
      · cases p; exact Nat.le_trans h1n (by omega); exact Nat.le_trans h2n (by omega)
      · exact Nat.le_trans (h17 pe hpe) (by omega)⟩

theorem e0CrArm_gen {ℓ w e N Bref B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool] → Prop}
    (hN : N < 2 ^ 40) (hG : ∀ ρ, P ρ → E0GsFit ℓ Pt e N (envHd ρ).1)
    (refE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT)
      [.prod (e2eGsTy ℓ) .bool, .prod (e2eGsTy ℓ) .bool] .bool)
    (hRef : CtxOK ctx
      (fun (ρ : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool,
          .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool]) =>
        P (.cons (envHd (envTl ρ)) .nil) ∧ E0GsFit ℓ Pt e N (envHd ρ).1)
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) refE))
      (fun _ b => if b = true then True else True) Bref) (hB : Bref ≤ B) :
    CtxOK ctx P
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := withAtomicSmp ctx.I₀) rfl
        (.bind (.ret (.pair (.fst .v0) (.snd .v0)))
          (.ite refE (.ret (.pair (smRCorrE .none) (.fst .v0)))
            (.ret (.pair (smRCorrE (.some (pGet (e2eGsSt (.fst .v0)) (.snd .v0))))
              (e2eAfterCorrAllowedE (.fst .v0) (.snd .v0)))))))
      (fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2) B := by
  have hw64 := ctx.hw64; have hw192 := ctx.hw192; dsimp only [liftCompCoins]
  refine ok_bind ctx
    (Qa := fun _ (v : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) .bool)).denote) => E0GsFit ℓ Pt e N v.1)
    (Bc := 0) (Bk := Bref)
    (ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨trivial, trivial⟩,
      by have := hG ρ hP; rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact this⟩)
    (ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
      (Bb := Bref) (Bbody := 0)
      (hRef.conseq (fun ρ hP => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩; exact hP)
        (fun _ _ _ h => h) le_rfl)
      (ok_noOpE ctx _ rfl fun ρ hP _ => ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by
          simp only [exprConstMax, liftExpr, Expr.v0, smRCorrE, max_le_iff, Nat.zero_le, and_self])) _,
        by rcases ρ with _ | ⟨⟨_, _⟩, _⟩
           exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
             (fun _ h => nomatch h) (fun _ h => nomatch h), hP.1.2.mono (by omega) (by omega)⟩⟩)
      (e0CrAccept_ok ctx hN fun _ hP => hP.1.2) (by omega))
    (by omega)

/-! ## §6. `SpkLeakSimReach` — `#27` (`spkLeakRed`) Invariants, Contracts, & 4-Arm Dispatcher -/

section Fit

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

@[expose] def SpkLeakStFit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w e N : ℕ)
    (st : (spkHaltedStTy ℓ Pt).denote) : Prop :=
  E0GsFit ℓ Pt e N st.1.2 ∧ E0TrackFit ℓ Pt w N st.2

theorem SpkLeakStFit.mono {w e₁ e₂ N₁ N₂ : ℕ} (he : e₁ ≤ e₂) (hN : N₁ ≤ N₂)
    {st : (spkHaltedStTy ℓ Pt).denote} (h : SpkLeakStFit ℓ Pt w e₁ N₁ st) :
    SpkLeakStFit ℓ Pt w e₂ N₂ st := ⟨h.1.mono he hN, h.2.mono hN⟩

@[expose] def SpkLeakReach (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w q : ℕ) (_x : BitVec 256) (k : ℕ)
    (st : (spkHaltedStTy ℓ Pt).denote) : Prop :=
  k ≤ q ∧ SpkLeakStFit ℓ Pt w ((q - k) + 1) (e0Cap (q - k)) st

@[expose] def SpkSendReqOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (n : ℕ)
    (r : (sendOrChallArgT ℓ Pt).denote) : Prop :=
  (aEnc ℓ Pt .plain r.2.2.1).length ≤ n ∧ (aEnc ℓ Pt .plain r.2.2.2.1).length ≤ n

theorem spkLeakStFit_valFitsW {w e N : ℕ} (hCF : Fits w (64 * ℓ + 2 ^ 26)) (hw64 : 64 ≤ w)
    (hN : N + 2 ^ 32 < 2 ^ 64) {st : (spkHaltedStTy ℓ Pt).denote}
    (h : SpkLeakStFit ℓ Pt w e N st) : ValFitsW w (aEnc ℓ Pt) (spkHaltedStTy ℓ Pt) st :=
  let hst := e0StFit_valFitsW ℓ w Pt hCF hw64 hN (s := (st.1.2, st.2)) ⟨h.1, h.2⟩
  ⟨⟨e0_bv256_fit ℓ w Pt hw64 st.1.1, hst.1⟩, hst.2⟩

theorem spkLeakReach_valFitsW {w q : ℕ} (hCF : Fits w (64 * ℓ + 2 ^ 26)) (hw64 : 64 ≤ w)
    (hq : q < 2 ^ 31) (x : BitVec 256) (k : ℕ) {st : (spkHaltedStTy ℓ Pt).denote}
    (h : SpkLeakReach ℓ Pt w q x k st) : ValFitsW w (aEnc ℓ Pt) (spkHaltedStTy ℓ Pt) st :=
  spkLeakStFit_valFitsW hCF hw64 (by change 8 + 4 * (q - k) + 2 ^ 32 < 2 ^ 64; omega) h.2

end Fit

section GenericInit

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem ok_ptBase (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    CtxOK ctx P (.ret (sessGroupOp .ptBase .unit)) (fun _ _ => True) (2 ^ 21) :=
  ok_monoB ctx (ok_op_sat ctx (.inl (.inl (.inr .ptBase))) (.grp .ptBase) (fun h => nomatch h)
    rfl rfl () .unit (Ba := 0) (Bq := 2 ^ 21) (ok_unitE ctx)
    (by dsimp only [atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicGroupOps,
          ReductionDsl.AtomicGroupOp.dom, Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst, shpEncCap]
        omega)
    (fun _ _ _ _ _ => trivial)) (by omega)

theorem ok_spkInitGs (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (idA idB : IdentityKey) :
    CtxOK ctx (fun (_ : Env [liftTy (Pt := Pt) (spkInitArgT ℓ)]) => True)
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam)
        (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))
      (fun _ g => E0GsFit ℓ Pt 1 8 g) (2 ^ 36 + 2 ^ 24) := by
  dsimp only [spkInitGsE2EE, liftExpr, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  refine ok_postQ (B' := 2 ^ 36 + 2 ^ 24) ctx (ok_pairE ctx _ _
    (ok_pairE ctx _ _
      (ok_spkInitAliceE2EE (epMax := 1) (Γ := [spkInitArgT ℓ]) ctx (by decide) _ _
        (ok_idKeyPairLitE (Γ := [spkInitArgT ℓ]) ctx idA idB)
        (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial))
      (ok_initFixedSpkBobE (epMax := 1) (Γ := [spkInitArgT ℓ]) ctx (by decide) _ _
        (ok_idKeyPairLitE (Γ := [spkInitArgT ℓ]) ctx idA idB)
        (ok_postQ (B' := 2 ^ 20) ctx (ok_pairE ctx _ _
          (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
          (ok_pairE ctx _ _
            (ok_pairE ctx _ _
              (ok_scalarOp ctx (.bv256Lit 0) rfl .unit (Q := fun _ _ => True) (Ba := 0)
                (ok_unitE ctx) fun _ _ _ _ => trivial)
              (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial))
            (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)))
          (fun _ _ _ _ => trivial) (by omega))))
    (ok_trivE (B := 0) (Q := fun _ r => ∀ gA gB, GhostSnapTightW ℓ Pt 1 gA →
        GhostSnapTightW ℓ Pt 1 gB → E0GsFit ℓ Pt 1 8 ((gA, gB), r))
      ctx _ rfl fun _ _ _ gA gB hA hB => by
        refine ⟨hA, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals first | exact Nat.zero_le _ | (intro _ hx; cases hx) | (intro _; exact Nat.zero_le _)))
    (fun _ y _ h => h.2 y.1.1 y.1.2 h.1.1 h.1.2) (by norm_num)

end GenericInit

section CertsAndProofs

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PrfI" => extractPtPrfIface ℓ Pt

noncomputable abbrev spkCtx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam :=
  spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam

local notation "SCtx" => spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam

@[expose] def SpkLeakInitCert (idA idB : IdentityKey) (n q : ℕ) : Prop :=
  ∀ x : BitVec 256, CtxOK SCtx (fun ρ => ρ.get .zero = x)
    (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam)
    (fun _ (v : (Ty.prod .unit (spkHaltedStTy ℓ Pt)).denote) => SpkLeakReach ℓ Pt w q x q v.2)
    (spkSessXI ℓ q n)

@[expose] def SpkLeakFinCert (idA idB : IdentityKey) (n q qep : ℕ) : Prop :=
  ∀ (x : BitVec 256) (k : ℕ) (b : Bool), k ≤ q →
    CtxOK SCtx (fun ρ => SpkLeakReach ℓ Pt w q x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
      (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep).finish
      (fun _ _ => True) (spkSessXF ℓ q n)

@[expose] def SpkLeakSendArmCert (n q qep Barm : ℕ) : Prop :=
  ∀ e N, 1 ≤ e → N < 2 ^ 40 → e ≤ N →
    CtxOK SCtx (fun (ρ : Env [.prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)]) =>
        SpkLeakStFit ℓ Pt w e N (envHd ρ).1 ∧ SpkSendReqOK ℓ Pt n (envHd ρ).2)
      (spkSendOrChallHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e + 1) (N + e0Grow) y.2) Barm

@[expose] def SpkLeakDlArmCert (n q Barm : ℕ) : Prop :=
  ∀ e N, 1 ≤ e → N < 2 ^ 40 → e ≤ N →
    CtxOK SCtx (fun (ρ : Env [.prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))]) =>
        SpkLeakStFit ℓ Pt w e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (spkDlArmHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e + 1) (N + e0Grow) y.2) Barm

@[expose] def SpkLeakIjArmCert (n q qep Barm : ℕ) : Prop :=
  ∀ e N, 1 ≤ e → N < 2 ^ 40 → e ≤ N →
    CtxOK SCtx (fun (ρ : Env [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))]) =>
        E0GsFit ℓ Pt e N (envHd ρ).2.1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (spkIjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2) Barm

noncomputable abbrev spkCrA (q : ℕ) :
    Comp AOps PrfI [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (I' := PrfI) rfl
    (drCrArmC (C := C) (K := K) (decT := decT) (encT := encT) (I := coinE2EIface PrfI) q
      (Γ := [.prod (e2eGsTy ℓ) .bool]) (.fst .v0) (.snd .v0))

@[expose] def SpkLeakCrArmCert (q Barm : ℕ) : Prop :=
  ∀ e N, 1 ≤ e → N < 2 ^ 40 → e ≤ N →
    CtxOK SCtx (fun (ρ : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool]) => E0GsFit ℓ Pt e N (envHd ρ).1)
      (spkCrA ℓ Pt C K Dh encPt encT decT lam q)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2) Barm

@[expose] def SpkLeakStepCert (n q qep : ℕ) : Prop :=
  ∀ (x : BitVec 256) (k : ℕ) (t : (SessG ℓ).Domain), k < q → (BitCodec.encode t).length ≤ n →
    CtxOK SCtx
      (fun ρ => SpkLeakReach ℓ Pt w q x (k + 1) (ρ.get .zero) ∧
        ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
      (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep)
      (fun _ (v : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote) =>
        (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ SpkLeakReach ℓ Pt w q x k v.2)
      (spkSessXS ℓ q n)

theorem spkLeakInitCert (idA idB : IdentityKey) {n q : ℕ} :
    SpkLeakInitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB n q := by
  intro x; let ctx := SCtx; dsimp only [spkInitHaltedC, atomicDraw256]
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6) (Bk := 2 ^ 38 - 6) ctx.ok_drawBool ?_
    (by unfold spkSessXI; omega)
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6) (Bk := 2 ^ 38 - 12) ctx.ok_draw256 ?_ (by omega)
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6) (Bk := 2 ^ 38 - 18) ctx.ok_draw256 ?_ (by omega)
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6) (Bk := 2 ^ 38 - 24) ctx.ok_draw256 ?_ (by omega)
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := (0 + (0 + 2 ^ 21 + 2 ^ 21) + 2 ^ 21) + 2 ^ 26)
    (Bk := 2 ^ 36 + 2 ^ 37 + 2 ^ 26)
    (spkPtPrfLiftCtx_ok_ptPrfQuery hLaw hWin hPt768 hCapFit _
      (ok_ptDh ctx _ (ok_postQ ctx (ok_pairE ctx _ _
        (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
        (ok_ptDh ctx _ (ok_postQ ctx (ok_pairE ctx _ _
          (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial) (ok_ptBase ctx))
          (fun _ _ _ _ => trivial) le_rfl)))
        (fun _ _ _ _ => trivial) le_rfl))) ?_ (by norm_num)
  refine ok_postQ (B' := 2 ^ 36 + 2 ^ 37 + 2 ^ 26) ctx (ok_pairE ctx _ _ (ok_unitE ctx)
    (ok_pairE ctx _ _
      (ok_pairE ctx _ _ (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
        (ok_letE ctx _ _ (Qa := fun _ _ => True) (Qu := fun _ g => E0GsFit ℓ Pt 1 8 g)
          (Ba := 2 ^ 22) (Bb := 2 ^ 36 + 2 ^ 24) (B := 2 ^ 36 + 2 ^ 25)
          (ok_postQ (B' := 2 ^ 22) ctx (ok_pairE ctx _ _
            (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
            (ok_pairE ctx _ _
              (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
              (ok_pairE ctx _ _
                (ok_rootExpandPrg ctx _
                  (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial))
                (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial))))
            (fun _ _ _ _ => trivial) (by omega))
          (ctx.ok_wk1Comp (.ret (liftExpr (spkInitGsE2EE idA idB))) (P := fun _ => True)
            (Q := fun _ g => E0GsFit ℓ Pt 1 8 g) (ok_spkInitGs ctx idA idB)
            (fun _ _ => trivial) (fun _ _ _ h => h)) (by norm_num)))
      (ok_pairE ctx _ _ (e0_ok_initTrack (ctx := ctx) (pqE := .v1) (hpq := rfl))
        (e0_ok_trivFit (ctx := ctx) (e := .nil) (h := rfl)))))
    (fun _ _ _ h => by
      refine ⟨le_rfl, ?_⟩; rw [Nat.sub_self]
      obtain ⟨_, ⟨_, hg⟩, ⟨hv, hs, hA, hB, hz1, hz2⟩, hh, hhv⟩ := h
      exact ⟨hg, ⟨hv, hhv⟩, (by rw [hs]; exact Nat.zero_le _), (by rw [hh]; exact Nat.zero_le _),
        hA, hB, fun _ he => (by rw [hs] at he; cases he), fun _ hz => (by rw [hh] at hz; cases hz),
        fun _ => (by rw [hz1]; exact Nat.zero_le _), fun _ => (by rw [hz2]; exact Nat.zero_le _)⟩)
    (by norm_num)

theorem spkLeakFinCert (idA idB : IdentityKey) {n q qep : ℕ} :
    SpkLeakFinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB n q qep :=
  fun _ _ _ _ => ok_trivE _ _ rfl fun _ _ _ => trivial

theorem SpkLeakSendArmCert.mono {n q qep Barm Barm' : ℕ}
    (h : SpkLeakSendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep Barm)
    (hB : Barm ≤ Barm') :
    SpkLeakSendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep Barm' :=
  fun e N he1 hN he => ok_monoB _ (h e N he1 hN he) hB

theorem SpkLeakDlArmCert.mono {n q Barm Barm' : ℕ}
    (h : SpkLeakDlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q Barm)
    (hB : Barm ≤ Barm') :
    SpkLeakDlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q Barm' :=
  fun e N he1 hN he => ok_monoB _ (h e N he1 hN he) hB

theorem SpkLeakIjArmCert.mono {n q qep Barm Barm' : ℕ}
    (h : SpkLeakIjArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep Barm)
    (hB : Barm ≤ Barm') :
    SpkLeakIjArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep Barm' :=
  fun e N he1 hN he => ok_monoB _ (h e N he1 hN he) hB

theorem SpkLeakCrArmCert.mono {q Barm Barm' : ℕ}
    (h : SpkLeakCrArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q Barm)
    (hB : Barm ≤ Barm') :
    SpkLeakCrArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q Barm' :=
  fun e N he1 hN he => ok_monoB _ (h e N he1 hN he) hB

theorem spkLeakStepCert_of_armBudgets {n q qep Bs Bd Bi Bc : ℕ} (hq : q < 2 ^ 31)
    (hSend : SpkLeakSendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep Bs)
    (hDl : SpkLeakDlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q Bd)
    (hIj : SpkLeakIjArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep Bi)
    (hCr : SpkLeakCrArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q Bc)
    (hB : 1 ≤ q → Bs ≤ spkSessXS ℓ q n ∧ Bd ≤ spkSessXS ℓ q n ∧ Bi ≤ spkSessXS ℓ q n ∧
      Bc ≤ spkSessXS ℓ q n) :
    SpkLeakStepCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep := by
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · intro _ _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  obtain ⟨h1, h2, h3, h4⟩ := hB hq1
  have hSend' := hSend.mono ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam h1
  have hDl' := hDl.mono ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam h2
  have hIj' := hIj.mono ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam h3
  have hCr' := hCr.mono ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam h4
  let Barm := spkSessXS ℓ q n
  intro x k t hk ht; let ctx := SCtx
  let e0 := (q - (k + 1)) + 1; let N0 := e0Cap (q - (k + 1))
  have he1 : 1 ≤ e0 := Nat.succ_pos _
  have hN : N0 < 2 ^ 40 := by change 8 + 4 * (q - (k + 1)) < 2 ^ 40; omega
  have he : e0 ≤ N0 := by change (q - (k + 1)) + 1 ≤ 8 + 4 * (q - (k + 1)); omega
  have hpost : ∀ (y : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote),
      E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + e0Grow) y.2 →
      (smRBits t y.1).length ≤ spkSessRespCap ℓ ∧ SpkLeakReach ℓ Pt w q x k y.2 := fun y h => by
    have he_eq : e0 + 1 = (q - k) + 1 := by dsimp only [e0]; omega
    have hN_eq : N0 + e0Grow = e0Cap (q - k) := by change 8 + 4 * (q - (k + 1)) + 4 = 8 + 4 * (q - k); omega
    rw [he_eq, hN_eq] at h; exact ⟨h.1 t, by omega, h.2⟩
  dsimp only [spkStepHaltedC]
  refine ok_caseSum ctx _ _ _ (Qa := fun _ a => SpkSendReqOK ℓ Pt n a)
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr b)) (Be := 0) (Bbody := Barm)
    (ok_trivE ctx _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨st, _ | ⟨qq, _⟩⟩; have hqenc : qq = (e2eSessionCodec ℓ Pt).qenc t := hp.2
      rcases hqq : qq with trA | (chA | restB) <;> rw [hqq] at hqenc
      · have htr := (e0_qenc_tr t hqenc.symm).trans ht; exact ⟨htr, htr⟩
      · have hch := e0_qenc_ch t hqenc.symm; exact ⟨hch.1.trans ht, hch.2.trans ht⟩
      · exact hqenc.symm)
    (ok_bind ctx (Qa := fun _ (v : (Ty.prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)).denote) =>
        SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ SpkSendReqOK ℓ Pt n v.2) (Bc := 0) (Bk := Barm)
      (ok_trivE ctx _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hp.1.1.2, hp.2⟩)
      (ctx.ok_wk1Comp (a := .prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt))
        (spkSendOrChallHaltedC C K Dh encPt encT decT lam q qep)
        (P := fun v => SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ SpkSendReqOK ℓ Pt n v.2)
        (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + e0Grow) y.2)
        (SessOK.conseq (hSend' e0 N0 he1 hN he) (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
          (fun _ _ _ hy => hy) le_rfl) (fun _ hp => hp.2) (fun _ y _ hy => hpost y hy)) (by omega))
    ?_ (by omega)
  refine ok_caseSum ctx _ _ _
    (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inl a)))
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr b))) (Be := 0) (Bbody := Barm)
    (ok_trivE ctx _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_ | _, _⟩ <;> exact hp.2)
    (ok_bind ctx (Qa := fun _ (v : (Ty.prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))).denote) =>
        SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n) (Bc := 0) (Bk := Barm)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
        exact ⟨hp.1.1.1.2, (e0_qenc_dl t hp.2).trans ht⟩)
      (ctx.ok_wk1Comp (a := .prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32)))
        (spkDlArmHaltedC C K Dh encPt encT decT lam q)
        (P := fun v => SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
        (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + e0Grow) y.2)
        (SessOK.conseq (hDl' e0 N0 he1 hN he) (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
          (fun _ _ _ hy => hy) le_rfl) (fun _ hp => hp.2) (fun _ y _ hy => hpost y hy)) (by omega))
    ?_ (by omega)
  refine ok_caseSum ctx _ _ _
    (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inl a))))
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inr b))))
    (Be := 0) (Bbody := Barm)
    (ok_trivE ctx _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_ | _, _⟩ <;> exact hp.2) ?_ ?_ (by omega)
  · refine ok_bind ctx
      (Qa := fun _ (v : (Ty.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))).denote) =>
        E0GsFit ℓ Pt e0 N0 v.2.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2.2).length ≤ n) (Bc := 0) (Bk := Barm)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
        exact ⟨hp.1.1.1.1.2.1, (e0_qenc_ij t hp.2).trans ht⟩)
      (ok_bind ctx (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
          E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2.2) (Bc := Barm) (Bk := 0)
        (ctx.ok_wk1Comp (a := .prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))))
          (spkIjArmC C K Dh encPt encT decT lam q qep)
          (P := fun v => E0GsFit ℓ Pt e0 N0 v.2.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2.2).length ≤ n)
          (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2.2)
          (SessOK.conseq (hIj' e0 N0 he1 hN he) (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
            (fun _ _ _ hy => hy) le_rfl) (fun _ hp => hp.2) (fun _ _ _ hy => hy))
        (ok_trivE ctx _ rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
          exact hpost _ ⟨hp.2.1, hp.2.2, hp.1.1.1.1.1.1.2.2.mono (Nat.le_add_right _ _)⟩)
        (by omega)) (by omega)
  · refine ok_bind ctx
      (Qa := fun _ (v : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool).denote) => E0GsFit ℓ Pt e0 N0 v.1)
      (Bc := 0) (Bk := Barm)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hp.1.1.1.1.2.1)
      (ok_bind ctx (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
          E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2) (Bc := Barm) (Bk := 0)
        (ctx.ok_wk1Comp (a := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool)
          (spkCrA ℓ Pt C K Dh encPt encT decT lam q)
          (P := fun v => E0GsFit ℓ Pt e0 N0 v.1)
          (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2)
          (SessOK.conseq (hCr' e0 N0 he1 hN he) (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
            (fun _ _ _ hy => hy) le_rfl) (fun _ hp => hp.2) (fun _ _ _ hy => hy))
        (ok_trivE ctx _ rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
          exact hpost _ ⟨hp.2.1, hp.2.2, hp.1.1.1.1.1.1.2.2.mono (Nat.le_add_right _ _)⟩)
        (by omega)) (by omega)

def spkLeakRed_tightRuntime_of_arms (idA idB : IdentityKey) {n qep q Bs Bd Bi Bc : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hSend : SpkLeakSendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q (min qep (q + 4)) Bs)
    (hDl : SpkLeakDlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q Bd)
    (hIj : SpkLeakIjArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q (min qep (q + 4)) Bi)
    (hCr : SpkLeakCrArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q Bc)
    (hB : 1 ≤ q → Bs ≤ spkSessXS ℓ q n ∧ Bd ≤ spkSessXS ℓ q n ∧ Bi ≤ spkSessXS ℓ q n ∧
      Bc ≤ spkSessXS ℓ q n) :
    SessBaseTightRuntimeBounds n q hLaw hWin
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spkLeakRed := by
  have hOps := v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
    C K idA idB Dh encPt encT decT lam qep q
  dsimp only [v1SpkHaltedTier1] at hOps ⊢; rw [mkSpkCostedRedsHalted_spkLeakRed] at hOps ⊢
  unfold spkLeakRedHaltedTier1 at hOps ⊢; simp only [hℓ, ↓reduceIte] at hOps ⊢
  unfold qepClamp at hOps ⊢
  exact sessBaseTightRuntimeBounds_of_sessOK hLaw hWin
    (fun x => e0_bv256_fit ℓ w Pt hWin.1 x) (fun t ht => e0_qenc_valFitsW ℓ w Pt hWin.1 hW t ht)
    _ hOps (SpkLeakReach ℓ Pt w q)
    (fun x k _ _ hR => spkLeakReach_valFitsW hCapFit hWin.1 (by omega) x k hR)
    (spkLeakInitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB)
    (spkLeakStepCert_of_armBudgets ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (by omega) hSend hDl hIj hCr hB)
    (spkLeakFinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB)

end CertsAndProofs

end Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit
