/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg  -- proof-setup: allow-public-import hop2InitBodyTrackC, hop2InitPrfTrackC, and hop2HaltedStTy appear in exported Hop-2 init/finish theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit  -- proof-setup: allow-public-import SpkLiftCtx, Sat, and aEnc appear in exported Hop-2 invariants and theorems
public import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators  -- proof-setup: allow-public-import GhostSnapTightW appears in exported Hop2GsCoreInv and Hop-2 init theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2PureKit  -- proof-setup: allow-public-import pure expression and ghost-state helpers used across Hop-2 step modules
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp Env Expr GhostStT IdKey Iface Ops PK PlainT
  PtT Sig Ty Var atomicPureOps atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec
  extractPtPrfBaseIface extractPtPrfIface smQT)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (drReceiveAtomicC
  drSendAtomicC liftCtx liftExpr liftTy renComp sessGroupOp sessPureOp sessSpqrKemOp wk1Comp
  wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2HaltedStTy
  hop2InitBodyTrackC hop2InitPrfTrackC hstBase hstMk)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initV1BraidStAtomicE kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (Hop2Mode auxBad auxMk
  compCoinToPrf draw256Coin drawBoolCoin hop2AuxTy hop2ChallTy hop2InitAliceE2EE hop2InitArgT
  hop2InitGsE2EE prfOracleMode prgCoinMode sGroupOp sPureOp stAux stMk)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (GhostSnapTightW)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (noPtEqE_liftExpr noPtEqE_renameM
  ok_extractPrfTag ok_ghostStateJoin ok_ptBase ok_ptDh ok_sessionKeyPairGen ok_spqrNegotiateInit
  ok_spqrV1InitOp wk1Expr_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_bool ok_caseOptE
  ok_consE ok_fstE ok_nat ok_nil ok_none ok_pureOpE ok_sndE ok_unit ok_var)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2LiftCtx hop2CoinLiftCtx
  hop2PtPrfLiftCtx noPtEqC)
open Computational.Proofs.WordRAM.Session.SpkHop2PureKit (isNoGrowFixedPureE liftExpr_e2eCryptoOp
  liftExpr_e2ePureOp liftExpr_none liftExpr_pair ok_eval20 ok_letE_lift ok_noGrowFixedPureE
  ok_noGrowPow ok_pairE_lift ok_someE_lift ok_trivial20 sat_ghostJoinPartsShpW_of_invs)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx noPtEqE
  spkPtPrfLiftCtx_ok_ptPrfQuery)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessXF spkSessXI)

namespace Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK

/-! ## §1. Width Helpers, Coin Embedding, & `Hop2ModeCerts` -/

section ModeCertsAndHelpers

theorem fits_of_lt64 {w : ℕ} (hw64 : 64 ≤ w) (k : ℕ) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)

/-- Embed any `coinOnlyIface ℓ Pt` computation into `withAtomicSmp I₀`. -/
@[expose] def embedAtomicSmp {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι₀ : Type} {T₀ : OracleSpec ι₀} (I₀ : Iface (atomicSig ℓ Pt) T₀) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Comp O (coinOnlyIface ℓ Pt) Γ t → Comp O (withAtomicSmp I₀) Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (embedAtomicSmp I₀ c) (embedAtomicSmp I₀ k)
  | _, _, .sample u e => Comp.sample (I := withAtomicSmp I₀) u e
  | _, _, .query q _ => Empty.elim q
  | _, _, .ite b ct cf => .ite b (embedAtomicSmp I₀ ct) (embedAtomicSmp I₀ cf)
  | _, _, .caseOpt e cn cs => .caseOpt e (embedAtomicSmp I₀ cn) (embedAtomicSmp I₀ cs)
  | _, _, .caseSum e cl cr => .caseSum e (embedAtomicSmp I₀ cl) (embedAtomicSmp I₀ cr)
  | _, _, .iter n e body => .iter n e (embedAtomicSmp I₀ body)
  | _, _, .findM K l p => .findM K l (embedAtomicSmp I₀ p)
  | _, _, .anyM K l p => .anyM K l (embedAtomicSmp I₀ p)
  | _, _, .mapM K l f => .mapM K l (embedAtomicSmp I₀ f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (embedAtomicSmp I₀ p) mk
  | _, _, .foldM K l z f => .foldM K l z (embedAtomicSmp I₀ f)

theorem embedAtomicSmp_empty_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (coinOnlyIface ℓ Pt) Γ t), embedAtomicSmp (coinOnlyIface ℓ Pt) c = c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query q _ => Empty.elim q
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [embedAtomicSmp]; rw [embedAtomicSmp_empty_eq c, embedAtomicSmp_empty_eq k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [embedAtomicSmp]; rw [embedAtomicSmp_empty_eq b]

theorem embedAtomicSmp_prf_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (coinOnlyIface ℓ Pt) Γ t),
      embedAtomicSmp (extractPtPrfBaseIface ℓ Pt) c = compCoinToPrf c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query q _ => Empty.elim q
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [embedAtomicSmp, compCoinToPrf]
      rw [embedAtomicSmp_prf_eq c, embedAtomicSmp_prf_eq k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [embedAtomicSmp, compCoinToPrf]; rw [embedAtomicSmp_prf_eq b]

private theorem embedAtomicSmp_renComp {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι₀ : Type} {T₀ : OracleSpec ι₀} (I₀ : Iface (atomicSig ℓ Pt) T₀) :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O (coinOnlyIface ℓ Pt) Γ t),
      embedAtomicSmp I₀ (renComp ξ c) = renComp ξ (embedAtomicSmp I₀ c)
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, _, .query q _ => Empty.elim q
  | _, _, _, _, .bind c k | _, _, _, _, .ite _ c k | _, _, _, _, .caseOpt _ c k
  | _, _, _, _, .caseSum _ c k => by
      dsimp only [renComp, embedAtomicSmp]
      rw [embedAtomicSmp_renComp I₀ _ c, embedAtomicSmp_renComp I₀ _ k]
  | _, _, _, _, .iter _ _ b | _, _, _, _, .findM _ _ b | _, _, _, _, .anyM _ _ b
  | _, _, _, _, .mapM _ _ b | _, _, _, _, .consumeFirstM _ _ b _ | _, _, _, _, .foldM _ _ _ b => by
      dsimp only [renComp, embedAtomicSmp]; rw [embedAtomicSmp_renComp I₀ _ b]

theorem embedAtomicSmp_wk1Comp {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι₀ : Type} {T₀ : OracleSpec ι₀} (I₀ : Iface (atomicSig ℓ Pt) T₀)
    {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp O (coinOnlyIface ℓ Pt) [a] b) :
    embedAtomicSmp I₀ (wk1Comp (Γ := Γ) c) = wk1Comp (Γ := Γ) (embedAtomicSmp I₀ c) :=
  embedAtomicSmp_renComp I₀ _ c

/-- Mode-generic `Hop2LiftCtx` certificates covering both `prgCoinMode` (`#28`) and `prfOracleMode`
(`#29`). -/
structure Hop2ModeCerts {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (withAtomicSmp hctx.base.I₀)) : Prop where
  embedCoin_eq : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t),
    M.embedCoin c = embedAtomicSmp hctx.base.I₀ c
  embedCoin_drSendAtomicC : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod GhostStT (.prod PlainT BV512))),
    M.embedCoin (drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt) inpE) =
    drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (withAtomicSmp hctx.base.I₀) inpE
  embedCoin_drReceiveAtomicC : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod GhostStT (.prod (B 32) BV256))),
    M.embedCoin (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt) inpE) =
    drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (withAtomicSmp hctx.base.I₀) inpE
  ok_stepC : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (c1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV256)
    (qE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PtT)
    (_ : noPtEqE c1E = true) (_ : noPtEqE qE = true) {B1 Bq : ℕ},
    hctx.base.OK P (.ret c1E) (fun _ _ => True) B1 →
    hctx.base.OK P (.ret qE) (fun _ _ => True) Bq →
    hctx.OK P (M.stepC c1E qE) (fun _ _ => True) (B1 + Bq + 2 ^ 27)

/-- `Hop2ModeCerts` instance for `#28` (`hop2CoinLiftCtx` + `prgCoinMode`). -/
theorem hop2PrgModeCerts {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Hop2ModeCerts (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      prgCoinMode := by
  refine ⟨fun c => (embedAtomicSmp_empty_eq c).symm, fun _ => rfl, fun _ => rfl, ?_⟩
  intro Γ P c1E qE hno1 hnoq B1 Bq hc1 hq
  let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hno : noPtEqC (prgCoinMode.stepC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) c1E qE) = true := by
    dsimp only [prgCoinMode, noPtEqC, sGroupOp, sessGroupOp, noPtEqE]; rw [hno1, hnoq]; rfl
  exact hctx.of_noPtEqC hno ((ok_extractPrfTag hctx.base (.pair c1E qE)
    ((SpkLiftCtx.ok_pairE hctx.base c1E qE hc1 hq).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))

private theorem compCoinToPrf_drSendAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod GhostStT (.prod PlainT BV512))) :
    compCoinToPrf (drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt) inpE) =
    drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (extractPtPrfIface ℓ Pt) inpE := rfl

private theorem compCoinToPrf_drReceiveAtomicC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod GhostStT (.prod (B 32) BV256))) :
    compCoinToPrf (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt) inpE) =
    drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (extractPtPrfIface ℓ Pt) inpE := rfl

/-- `Hop2ModeCerts` instance for `#29` (`hop2PtPrfLiftCtx` + `prfOracleMode`). -/
theorem hop2PrfModeCerts {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Hop2ModeCerts (hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      prfOracleMode := by
  refine ⟨fun c => (embedAtomicSmp_prf_eq c).symm,
    fun inpE => compCoinToPrf_drSendAtomicC inpE,
    fun inpE => compCoinToPrf_drReceiveAtomicC inpE, ?_⟩
  intro Γ P c1E qE _ hnoq B1 Bq _ hq
  exact (hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).of_noPtEqC
    hnoq ((spkPtPrfLiftCtx_ok_ptPrfQuery hLaw hWin hPt768 hCapFit qE hq).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))

/-- Extract all Word-RAM width and epoch arithmetic fits from `RAMWordWindow` + `RAMWidthOK`. -/
theorem hop2_fits_bundle {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6) :
    Fits w (2 * q + 32) ∧ 2 * q + 32 ≤ 2 ^ 144 ∧ Fits w (64 * ℓ + 2 ^ 26) ∧
    Fits w (256 * n + 512 * ℓ + 2 ^ 24) ∧ Fits w (qepClamp qep q + 2) ∧ Fits w n := by
  have h64 := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
  have h50_lt : 2 ^ 50 * (q + 2) < 2 ^ w :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) h64
  have h2q : 2 * q + 32 ≤ 2 ^ 50 * (q + 2) := by
    have : 32 ≤ 2 ^ 50 := by decide
    nlinarith
  have h2q_fit : Fits w (2 * q + 32) := lt_of_le_of_lt h2q h50_lt
  have h2q_144 : 2 * q + 32 ≤ 2 ^ 144 := by
    have hpow : 2 ^ w ≤ 2 ^ 50 * 2 ^ 142 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hWin.2
    have hlt142 : q + 2 < 2 ^ 142 := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h50_lt hpow)
    have h144 : 2 ^ 142 * 4 = 2 ^ 144 := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← Nat.pow_add]
    have : 32 ≤ 2 ^ 142 := by decide
    nlinarith
  have hCap_le : 64 * ℓ + 2 ^ 26 ≤ 2 ^ 50 * (q + 2) := by
    have : 64 * 10 ^ 6 + 2 ^ 26 ≤ 2 ^ 50 := by decide
    nlinarith
  have hWire_le : 256 * n + 512 * ℓ + 2 ^ 24 ≤
      2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) := by
    have h1 : 512 * ℓ + 2 ^ 24 ≤ 2 ^ 50 * (q + 2) := by
      have : 512 * 10 ^ 6 + 2 ^ 24 ≤ 2 ^ 50 := by decide
      nlinarith
    have h2 : 256 * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
      have hm1 : 2048 ≤ 2048 * (w + 1) := Nat.le_mul_of_pos_right 2048 (Nat.succ_pos w)
      have hm2 : 2048 ≤ 2048 * (w + 1) * (q + 3) := hm1.trans (Nat.le_mul_of_pos_right _ (by omega))
      nlinarith
    omega
  have hqep : qepClamp qep q + 2 ≤ 2 * q + 32 := by unfold qepClamp; omega
  exact ⟨h2q_fit, h2q_144, lt_of_le_of_lt hCap_le h50_lt, lt_of_le_of_lt hWire_le h64,
    lt_of_le_of_lt hqep h2q_fit, lt_of_le_of_lt (by omega) (lt_of_le_of_lt hWire_le h64)⟩

/-- `ValFitsW` on `(e2eSessionCodec ℓ Pt).qenc t` plus wire bit-length bound `≤ n` on `.dl`/`.ij`. -/
theorem valFitsW_smQT {ℓ w n : ℕ} (Pt : Type) [BitCodec Pt]
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hnFit : Fits w n)
    (t : (SessG ℓ).Domain) (ht : (BitCodec.encode t).length ≤ n) :
    ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) ∧
    (∀ pB c, (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inl (pB, c))) →
      (aEnc ℓ Pt (.bytes 32) c).length ≤ n) ∧
    (∀ pB c, (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inl (pB, c)))) →
      (aEnc ℓ Pt (.bytes 32) c).length ≤ n) := by
  have hPF : ∀ m : Plain ℓ, ValFitsW w (aEnc ℓ Pt) PlainT m := fun m => by
    change Fits w (BitCodec.encode m).length; rw [encode_plain_len]; exact fits_of_lt64 hw64 _ (by omega)
  have hOF : ∀ r : Option (BitVec 512), ValFitsW w (aEnc ℓ Pt) (.opt BV512) r
    | none => trivial
    | some v => by change Fits w (BitCodec.encode v).length; rw [encode_bv_length]; exact fits_of_lt64 hw64 _ (by decide)
  rcases t with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p)
  · exact ⟨⟨trivial, hPF m, hOF r⟩, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · exact ⟨⟨trivial, hPF m0, hPF m1, hOF r⟩, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · have hcLen : (aEnc ℓ Pt (.bytes 32) c).length ≤ n := by
      change (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n at ht
      simp only [List.length_cons, List.length_append] at ht
      change (BitCodec.encode c).length ≤ n; omega
    exact ⟨⟨trivial, lt_of_le_of_lt hcLen hnFit⟩,
      (fun _ _ h => by cases h; exact hcLen), (fun _ _ h => nomatch h)⟩
  · have hcLen : (aEnc ℓ Pt (.bytes 32) c).length ≤ n := by
      change (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n at ht
      simp only [List.length_cons, List.length_append] at ht
      change (BitCodec.encode c).length ≤ n; omega
    exact ⟨⟨trivial, lt_of_le_of_lt hcLen hnFit⟩,
      (fun _ _ h => nomatch h), (fun _ _ h => by cases h; exact hcLen)⟩
  · exact ⟨trivial, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

end ModeCertsAndHelpers

/-! ## §2. `Hop2Reach` State Invariant & Monotonicity -/

section Hop2ReachDefs

@[expose] def Hop2GsCoreInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (gs : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) : Prop :=
  GhostSnapTightW ℓ Pt (2 * done + 2) gs.1.1 ∧
  GhostSnapTightW ℓ Pt (2 * done + 2) gs.1.2 ∧
  gs.2.2.2.1.1 ≤ 2 * done + 2 ∧ gs.2.2.2.1.2 ≤ 2 * done + 2 ∧
  gs.2.2.2.2.1.1 ≤ done ∧ gs.2.2.2.2.1.2 ≤ done ∧
  (∀ m, gs.2.2.2.2.2.1 = some m → m ≤ 2 * done + 2) ∧
  gs.2.2.2.2.2.2.1.length ≤ done ∧
  (∀ r ∈ gs.2.2.2.2.2.2.1,
    r.1.2.1 ≤ 2 * done + 2 ∧ (aEnc ℓ Pt (.bytes 32) r.2.2.1).length ≤ 18 * ℓ + 2 ^ 20) ∧
  gs.2.2.2.2.2.2.2.1.length ≤ done ∧ gs.2.2.2.2.2.2.2.2.1.length ≤ done ∧
  gs.2.2.2.2.2.2.2.2.2.2.1.length ≤ done ∧ gs.2.2.2.2.2.2.2.2.2.2.2.length ≤ done

@[expose] def Hop2AuxCoreInv {ℓ : ℕ} {Pt : Type} (done : ℕ)
    (aux : (hop2AuxTy ℓ Pt).denote) : Prop :=
  aux.1.length ≤ done ∧ aux.2.1.length ≤ done + 1 ∧
  (∀ j, aux.2.2.1.1 = some j → j ≤ 2 * done + 1) ∧
  (∀ j, aux.2.2.1.2 = some j → j ≤ 2 * done + 1)

@[expose] def Hop2TrCoreInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (tr : (kemTrackT ℓ Pt).denote) : Prop :=
  (aEnc ℓ Pt (.bytes 32) tr.2.2.1.1).length ≤ 2 ^ 20 ∧
  (aEnc ℓ Pt (.bytes 32) tr.2.2.1.2).length ≤ 2 ^ 20 ∧
  (∀ e ∈ tr.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
  (∀ i, tr.2.2.2.2.1.1 i ≤ done ∧ tr.2.2.2.2.1.2 i ≤ done)

@[expose] def Hop2WiresCoreInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (wires : List (Bytes × Bool)) : Prop :=
  wires.length ≤ done ∧
  (∀ wp ∈ wires, (aEnc ℓ Pt (.bytes 32) wp.1).length ≤ 18 * ℓ + 2 ^ 20)

@[expose] def Hop2CoreInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (st : (hop2HaltedStTy ℓ Pt).denote) : Prop :=
  Hop2GsCoreInv ℓ Pt done st.1.2.1 ∧ Hop2AuxCoreInv done st.1.2.2.1 ∧
  Hop2TrCoreInv ℓ Pt done st.2.1 ∧ Hop2WiresCoreInv ℓ Pt done st.2.2

@[expose] def Hop2Reach (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (q rem : ℕ)
    (st : (hop2HaltedStTy ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (hop2HaltedStTy ℓ Pt) st ∧ Hop2CoreInv ℓ Pt (q - rem) st

theorem hop2GsCoreInv_mono {ℓ d₁ d₂ : ℕ} {Pt : Type} [BitCodec Pt] (hd : d₁ ≤ d₂)
    {gs : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote}
    (h : Hop2GsCoreInv ℓ Pt d₁ gs) : Hop2GsCoreInv ℓ Pt d₂ gs := by
  have hd2 : 2 * d₁ + 2 ≤ 2 * d₂ + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd) 2
  obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := h
  exact ⟨GhostSnapTightW.mono hd2 hgA, GhostSnapTightW.mono hd2 hgB,
    hepA.trans hd2, hepB.trans hd2, hiA.trans hd, hiB.trans hd,
    (fun m hm => (htL m hm).trans hd2), htrL.trans hd,
    (fun r hr => ⟨(htrB r hr).1.trans hd2, (htrB r hr).2⟩),
    hchL.trans hd, hcoL.trans hd, hlkL.trans hd, hcrL.trans hd⟩

theorem hop2AuxCoreInv_mono {ℓ d₁ d₂ : ℕ} {Pt : Type} (hd : d₁ ≤ d₂)
    {aux : (hop2AuxTy ℓ Pt).denote} (h : Hop2AuxCoreInv d₁ aux) : Hop2AuxCoreInv d₂ aux :=
  have hd1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd) 1
  ⟨h.1.trans hd, h.2.1.trans (Nat.add_le_add_right hd 1),
    (fun j hj => (h.2.2.1 j hj).trans hd1), fun j hj => (h.2.2.2 j hj).trans hd1⟩

theorem hop2TrCoreInv_mono {ℓ d₁ d₂ : ℕ} {Pt : Type} [BitCodec Pt] (hd : d₁ ≤ d₂)
    {tr : (kemTrackT ℓ Pt).denote} (h : Hop2TrCoreInv ℓ Pt d₁ tr) : Hop2TrCoreInv ℓ Pt d₂ tr :=
  ⟨h.1, h.2.1, h.2.2.1, fun i => ⟨(h.2.2.2 i).1.trans hd, (h.2.2.2 i).2.trans hd⟩⟩

theorem hop2WiresCoreInv_mono {ℓ d₁ d₂ : ℕ} {Pt : Type} [BitCodec Pt] (hd : d₁ ≤ d₂)
    {wires : List (Bytes × Bool)} (h : Hop2WiresCoreInv ℓ Pt d₁ wires) : Hop2WiresCoreInv ℓ Pt d₂ wires :=
  ⟨h.1.trans hd, h.2⟩

theorem hop2CoreInv_mono {ℓ d₁ d₂ : ℕ} {Pt : Type} [BitCodec Pt] (hd : d₁ ≤ d₂)
    {st : (hop2HaltedStTy ℓ Pt).denote} (h : Hop2CoreInv ℓ Pt d₁ st) : Hop2CoreInv ℓ Pt d₂ st :=
  ⟨hop2GsCoreInv_mono hd h.1, hop2AuxCoreInv_mono hd h.2.1,
    hop2TrCoreInv_mono hd h.2.2.1, hop2WiresCoreInv_mono hd h.2.2.2⟩

end Hop2ReachDefs

/-! ## §3. Finish & Init `SessOK` Certificates -/

section InitAndFinishOK

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

theorem ok_with_valFitsW (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop}
    {c : Comp AOps (withAtomicSmp hctx.base.I₀) Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : hctx.OK P c Q B) :
    hctx.OK P c (fun ρ y => ValFitsW w (aEnc ℓ Pt) t y ∧ Q ρ y) B :=
  { fits := h.fits
    post := fun ρ hp hρ y hy =>
      ⟨compFitsW_val w (aEnc ℓ Pt) hctx.base.A (hctx.liftUqC c) ρ hρ (h.fits ρ hp hρ) y hy,
       h.post ρ hp hρ y hy⟩
    dyn := h.dyn }

private theorem ok_drawBool_embed (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} :
    hctx.OK P (embedAtomicSmp hctx.base.I₀
        (drawBoolCoin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (fun _ _ => True) 16 := by
  dsimp only [drawBoolCoin, embedAtomicSmp]
  exact hctx.of_noPtEqC rfl ((hctx.base.ok_drawBool (P := P)).conseq (B' := 16) (fun _ h => h) (fun _ _ _ h => h) (by decide))

theorem ok_draw256_embed (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} :
    hctx.OK P (embedAtomicSmp hctx.base.I₀
        (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (fun _ _ => True) 16 := by
  dsimp only [draw256Coin,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.atomicDraw256, embedAtomicSmp]
  exact hctx.of_noPtEqC rfl ((hctx.base.ok_draw256 (P := P)).conseq (B' := 16) (fun _ h => h) (fun _ _ _ h => h) (by decide))

theorem ok_hop2Finish (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam) (q n : ℕ)
    {P : Env [hop2HaltedStTy ℓ Pt, .bool] → Prop} :
    hctx.OK P (.ret (auxBad (stAux C K Dh encPt encT decT lam (hstBase C K Dh encPt encT decT lam .v0))))
      (fun _ _ => True) (spkSessXF ℓ q n) :=
  hctx.of_noPtEqC rfl ((ok_trivial20 hctx.base (P := P) _ rfl rfl).conseq (fun _ h => h) (fun _ _ _ h => h)
    (by dsimp only [spkSessXF]; omega))

private theorem ok_spqrInit_sat (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (arg : Expr EOps Γ (.prod .bool CryptoVerification.E2E.Costed.BV256))
    (hng : isNoGrowFixedPureE (LE arg) = true := by rfl)
    (hBp : Computational.Proofs.WordRAM.Session.SpkHop2PureKit.fpcPowLe 20 (LE arg) = true := by rfl) :
    ctx.OK P (.ret (LE (e2eCryptoOp .spqrV1InitOp arg)))
      (fun _ raw => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) raw) (2 ^ 20 + 2 ^ 31) := by
  rw [liftExpr_e2eCryptoOp]
  exact (ok_spqrV1InitOp ctx (LE arg) (ok_trivial20 ctx (LE arg) hng hBp)).conseq (fun _ h => h)
    (fun _ raw _ hlen => by
      have := aEnc_bytes_length ℓ Pt 32 raw
      exact ⟨by show (raw.length + 31) / 32 ≤ 11000; omega, hlen.trans (by decide)⟩) le_rfl

private theorem ok_hop2InitAliceE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr EOps Γ (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (keysE : Expr EOps Γ (.prod CryptoVerification.E2E.Costed.BV256
      (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
        (.prod CryptoVerification.E2E.Costed.BV256
          (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)))))
    {Bids Bkeys : ℕ}
    (hids : ctx.OK P (.ret (LE idsE)) (fun _ _ => True) Bids)
    (hkeys : ctx.OK P (.ret (LE keysE)) (fun _ _ => True) Bkeys) :
    ctx.OK P (.ret (LE (hop2InitAliceE2EE (C := C) (K := K) (decT := decT) (encT := encT) idsE keysE)))
      (fun _ g => GhostSnapTightW ℓ Pt 0 g) (Bids + Bkeys + 2 ^ 34 + 2 ^ 33) := by
  unfold hop2InitAliceE2EE
  refine ok_letE_lift (Be := Bids + Bkeys + 25600) ctx (.pair idsE keysE) _ (by omega)
    (ok_pairE_lift ctx idsE keysE hids hkeys) ?_
  rw [liftExpr_e2ePureOp]
  refine (ok_ghostStateJoin (Ba := 2 ^ 33) (epMax := 0) ctx (by decide) _
    (Qp := fun _ p => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) p.2.2.2.2.2.2.2.2.2.2.2) ?_).conseq
    (fun _ h => h) (fun _ _ _ ⟨hwf, _, heq, hpq⟩ => ⟨hwf, heq ▸ hpq⟩) (by omega)
  have hf1 := fits_of_lt64 ctx.hw64 1 (by decide)
  let tIds : Ty ESig := .prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey
  let tKeys : Ty ESig :=
    .prod CryptoVerification.E2E.Costed.BV256
      (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
        (.prod CryptoVerification.E2E.Costed.BV256
          (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)))
  let Γ1 : List (Ty ESig) := .prod tIds tKeys :: Γ
  have hspk : ∀ {P0 : Env (liftCtx (Pt := Pt) Γ1) → Prop}, ctx.OK P0
      (.ret (LE (.fst (e2eCryptoOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT)
        (encT := encT) (Γ := Γ1) .sessionKeyPairGen (.fst (.snd .v0)))))) (fun _ _ => True) (2 ^ 23) := by
    intro P0; change ctx.OK P0 (.ret (.fst (LE (e2eCryptoOp .sessionKeyPairGen (.fst (.snd .v0)))))) _ _
    rw [liftExpr_e2eCryptoOp]
    exact (ok_fstE ctx _ (ok_sessionKeyPairGen ctx _ (ok_trivial20 ctx _ rfl rfl))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hkpA : ∀ {P0 : Env (liftCtx (Pt := Pt) Γ1) → Prop}, ctx.OK P0
      (.ret (LE (e2eCryptoOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT)
        (encT := encT) (Γ := Γ1) .sessionKeyPairGen (.fst (.snd (.snd (.snd (.snd .v0))))))))
      (fun _ _ => True) (2 ^ 23) := by
    intro P0; rw [liftExpr_e2eCryptoOp]
    exact (ok_sessionKeyPairGen ctx _ (ok_trivial20 ctx _ rfl rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hcEps : ∀ {P0 : Env (liftCtx (Pt := Pt) Γ1) → Prop},
      ctx.OK P0 (.ret (LE ((.cons (.nat 0) .nil) : Expr EOps Γ1 (.list .nat))))
        (fun _ (xs : List ℕ) => xs.length ≤ 5 ∧ ∀ e ∈ xs, e ≤ 0) (2 ^ 10) := fun {P0} => by
    change ctx.OK P0 (.ret (.cons (.nat 0) .nil)) _ _
    exact (ok_consE ctx (.nat 0) .nil (ok_nat ctx 0 (fits_of_lt64 ctx.hw64 0 (by decide))) (ok_nil ctx)
      (fun _ _ _ h => h ▸ hf1)).conseq (fun _ h => h)
      (fun _ _ _ ⟨_, _, hxs, hx, hnil⟩ => by
        subst hxs hx hnil; exact ⟨by simp, fun e he => by simp at he; omega⟩) (by omega)
  have hrcs : ∀ {P0 : Env (liftCtx (Pt := Pt) Γ1) → Prop},
      ctx.OK P0 (.ret (LE ((.cons (.pair (.fst (e2eCryptoOp .sessionKeyPairGen (.fst (.snd .v0))))
      (.pair (.some (.pair (.fst (.snd (.snd (.snd .v0)))) (e2ePureOp (.u32Lit 0#32) .unit)))
        (.nil : Expr EOps _ (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32))))) .nil) : Expr EOps Γ1 _)))
        (fun _ (xs : List (ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) =>
          xs.length ≤ 5 ∧ ∀ rc ∈ xs, rc.2.2.length ≤ 2000) (2 ^ 24) := fun {P0} => by
    change ctx.OK P0 (.ret (.cons (LE _) .nil)) _ _
    exact (ok_consE ctx _ .nil (ok_pairE_lift ctx _ _ hspk (ok_eval20 ctx _ rfl rfl)) (ok_nil ctx)
      (fun _ _ _ h => h ▸ hf1)).conseq (fun _ h => h)
      (fun _ _ _ ⟨_, _, hxs, ⟨_, hx2⟩, hnil⟩ => by
        subst hxs hnil; refine ⟨by simp, fun rc hrc => ?_⟩
        rcases List.mem_cons.mp hrc with rfl | hmem; exact hx2 ▸ Nat.zero_le 2000; exact nomatch hmem) (by omega)
  exact (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl) (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
    (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl) (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
      (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl) (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
        (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl) (ok_pairE_lift ctx _ _ (ok_eval20 ctx _ rfl rfl)
          (ok_pairE_lift ctx _ _ hcEps
            (ok_pairE_lift ctx _ _ ((ok_someE_lift ctx _ (ok_pairE_lift ctx _ _ hkpA (ok_trivial20 ctx _ rfl rfl))).conseq
              (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
              (ok_pairE_lift ctx _ _ hrcs (ok_spqrInit_sat ctx _)))))))))))).conseq
    (fun _ h => h)
    (fun _ p _ ⟨_, _, _, _, _, _, _, hep0, ⟨hcL, hcE⟩, _, ⟨hrL, hrE⟩, hpqS⟩ =>
      ⟨sat_ghostJoinPartsShpW_of_invs p (hep0 ▸ le_rfl) hcL hcE hrL hrE hpqS, hpqS⟩) (by omega)

/-- `ctx.OK` for lifted `initFixedSpkBobE` (`≤ Bids + Bkeys + 2 ^ 34`), producing `GhostSnapTightW ℓ Pt 0`. -/
theorem ok_initFixedSpkBobE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr EOps Γ (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey))
    (keysE : Expr EOps Γ (.prod CryptoVerification.E2E.Costed.BV256
      (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
        CryptoVerification.E2E.Costed.BV256)))
    {Bids Bkeys : ℕ}
    (hids : ctx.OK P (.ret (LE idsE)) (fun _ _ => True) Bids)
    (hkeys : ctx.OK P (.ret (LE keysE)) (fun _ _ => True) Bkeys) :
    ctx.OK P (.ret (LE (initFixedSpkBobE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
        (decT := decT) (encT := encT) idsE keysE)))
      (fun _ (g : GhostState Bytes) => GhostSnapTightW ℓ Pt 0 g) (Bids + Bkeys + 2 ^ 34) := by
  unfold initFixedSpkBobE
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk]
  refine ok_letE_lift (Be := Bids + Bkeys + 25600) ctx (.pair idsE keysE) _ (by omega)
    (ok_pairE_lift ctx idsE keysE hids hkeys) ?_
  refine ok_letE_lift (Be := 2 ^ 20 + 2 ^ 21) ctx (e2eCryptoOp .sessionKeyPairGen (.fst (.snd .v0))) _ (by omega)
    (by rw [liftExpr_e2eCryptoOp]; exact ok_sessionKeyPairGen ctx _ (ok_trivial20 ctx _ rfl rfl)) ?_
  refine ok_letE_lift (Be := 2 ^ 20 + 2 ^ 31) ctx
    (e2eCryptoOp .spqrV1InitOp (.pair (.bool false) (.snd (.snd (.snd (.var (.succ .zero))))))) _
    (by omega) (ok_spqrInit_sat ctx (.pair (.bool false) (.snd (.snd (.snd (.var (.succ .zero))))))) ?_
  rw [liftExpr_e2ePureOp]
  refine (ok_ghostStateJoin (Ba := 2 ^ 25) (epMax := 0) ctx (by decide) _
    (Qp := fun _ p => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) p.2.2.2.2.2.2.2.2.2.2.2) ?_).conseq
    (fun _ h => h) (fun _ _ _ ⟨hwf, _, heq, hpq⟩ => ⟨hwf, heq ▸ hpq⟩) (by omega)
  have hpqVar : ∀ {Γ' : List (Ty ESig)} {P0 : Env (liftCtx (Pt := Pt) (CryptoVerification.E2E.Costed.B 32 :: Γ')) → Prop},
      ctx.OK P0 (.ret (LE (.var .zero : Expr EOps (CryptoVerification.E2E.Costed.B 32 :: Γ') _)))
        (fun ρ raw => raw = envHd ρ) (2 ^ 10) := fun {_} {_} =>
    (ok_var ctx .zero).conseq (fun _ h => h) (fun ρ _ _ hx => by rcases ρ with _ | ⟨_, _⟩; exact hx) (by decide)
  exact (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl) (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
    (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl) (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
      (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl) (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
        (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl) (ok_pairE_lift ctx _ _ (ok_eval20 ctx _ rfl rfl)
          (ok_pairE_lift ctx _ _ (ok_eval20 ctx _ rfl rfl) (ok_pairE_lift ctx _ _ (ok_trivial20 ctx _ rfl rfl)
            (ok_pairE_lift ctx _ _ (ok_eval20 ctx _ rfl rfl) hpqVar))))))))))).conseq
    (fun _ h => h)
    (fun ρ p ⟨_, hpq⟩ ⟨_, _, _, _, _, _, _, hep0, hc0, _, hr0, hpq0⟩ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; rw [← hpq0] at hpq
      exact ⟨sat_ghostJoinPartsShpW_of_invs p (hep0 ▸ le_rfl) (hc0 ▸ Nat.zero_le 5)
        (fun _ h => nomatch (hc0 ▸ h)) (hr0 ▸ Nat.zero_le 5) (fun _ h => nomatch (hr0 ▸ h)) hpq, hpq⟩)
    (by omega)

private theorem ok_hop2InitGsE2EE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (idA idB : IdentityKey) :
    ctx.OK (fun _ : Env [liftTy (Pt := Pt) (hop2InitArgT ℓ)] => True)
      (.ret (LE (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))
      (fun _ gs => Hop2GsCoreInv ℓ Pt 0 gs) (2 ^ 35 + 2 ^ 34) := by
  unfold hop2InitGsE2EE
  let Ptop : Env [liftTy (Pt := Pt) (hop2InitArgT ℓ)] → Prop := fun _ => True
  have hid1 : ∀ ik : IdentityKey, ctx.OK Ptop (.ret (LE
      (idKeyLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := [hop2InitArgT ℓ]) ik)))
      (fun _ _ => True) (2 ^ 23) := fun ik => by
    let bs := CryptoVerification.E2E.toU8 ik.publicKey.bytes.toList
    have hbs : bs.length = 32 := by simp [bs, CryptoVerification.E2E.toU8]
    have hpb : ctx.OK Ptop (.ret (sessPureOp (.pbytesLit 32 bs) .unit)) (fun _ x => x.length = 32) (2 ^ 22) :=
      ok_noGrowFixedPureE ctx _
        (by dsimp only [sessPureOp, isNoGrowFixedPureE,
              Computational.Proofs.WordRAM.Session.SpkHop2PureKit.isFixedPureOpSession,
              Computational.Proofs.WordRAM.Session.SpkHop2PureKit.isFixedIoPureOp]; rw [hbs]; rfl)
        (fun _ _ _ => hbs)
        (by dsimp only [sessPureOp, Expr.cost, AtomicPureOp.cost, atomicSessionOps,
              ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps, Ops.sum, Sum.elim, atomicPureOps]
            have h32 : ((32 : ℕ+) : ℕ) = 32 := rfl; rw [h32, hbs]; decide)
    dsimp only [idKeyLitE, e2ePureOp, liftExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
    exact (ok_pureOpE (Bp := 2 ^ 20) ctx .idKeyOfPbytes _ hpb
      (fun _ _ _ _ => by change Fits w (BitCodec.encode _).length; rw [encode_identityKey_len]; exact fits_of_lt64 ctx.hw64 _ (by decide))
      (fun _ x _ hx => by show Fits w (opFitsK * w * ((((x.length + 31) / 32 + 1) + 2) + 1))
                          have := ctx.hw192; exact fits_of_lt64 ctx.hw64 _ (by dsimp only [opFitsK]; rw [hx]; omega))
      (fun _ x _ hx => by show 1600 * (33 + (((x.length + 31) / 32 + 1) + 2)) ≤ 2 ^ 20; rw [hx]; decide)
      (fun _ _ _ _ => trivial)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hids : ctx.OK Ptop (.ret (LE
      (idKeyPairLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := [hop2InitArgT ℓ]) idA idB)))
      (fun _ _ => True) (2 ^ 25) := by
    dsimp only [idKeyPairLitE]; rw [liftExpr_pair]
    exact (ctx.ok_pairE _ _ (hid1 idA) (hid1 idB)).conseq (B' := 2 ^ 25) (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)
  let kBE : Expr EOps [hop2InitArgT ℓ] _ :=
    .pair (.fst (.snd .v0))
      (.pair (.pair (e2ePureOp (.bv256Lit 0) .unit) (.fst (.snd (.snd (.snd .v0)))))
        (.snd (.snd (.snd (.snd (.snd .v0))))))
  have hAB : ctx.OK Ptop (.ret (LE ((.pair
      (hop2InitAliceE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (idKeyPairLitE idA idB) (.snd .v0))
      (initFixedSpkBobE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (idKeyPairLitE idA idB) kBE)) :
      Expr EOps [hop2InitArgT ℓ] _)))
      (fun _ ab => GhostSnapTightW ℓ Pt 0 ab.1 ∧ GhostSnapTightW ℓ Pt 0 ab.2) (2 ^ 35 + 2 ^ 33 + 2 ^ 28) := by
    rw [liftExpr_pair]
    exact (ctx.ok_pairE _ _
      (ok_hop2InitAliceE2EE (Γ := [hop2InitArgT ℓ]) (P := Ptop) ctx (idKeyPairLitE idA idB) (.snd .v0)
        hids (ok_trivial20 (P := Ptop) ctx _ rfl rfl))
      (ok_initFixedSpkBobE (Γ := [hop2InitArgT ℓ]) (P := Ptop) ctx (idKeyPairLitE idA idB) kBE
        hids (ok_trivial20 (P := Ptop) ctx _ rfl rfl))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by decide)
  simp only [liftExpr_pair, liftExpr_none]
  have h00 : ctx.OK Ptop (.ret (.pair (.nat 0) (.nat 0))) (fun _ p => p = (0, 0)) (2 ^ 16) :=
    let h0 := ok_nat (P := Ptop) ctx 0 (fits_of_lt64 ctx.hw64 0 (by decide))
    (ctx.ok_pairE _ _ h0 h0).conseq (fun _ h => h) (fun _ _ _ ⟨h1, h2⟩ => Prod.ext h1 h2) (by decide)
  exact (ctx.ok_pairE _ _ hAB (ctx.ok_pairE _ _ (ok_trivial20 (P := Ptop) ctx _ rfl rfl)
    (ctx.ok_pairE _ _ (ok_bool (P := Ptop) ctx false) (ctx.ok_pairE _ _ h00 (ctx.ok_pairE _ _ h00
      (ctx.ok_pairE _ _ (ok_none (P := Ptop) ctx) (ctx.ok_pairE _ _ (ok_nil (P := Ptop) ctx)
        (ctx.ok_pairE _ _ (ok_nil (P := Ptop) ctx) (ctx.ok_pairE _ _ (ok_nil (P := Ptop) ctx)
          (ctx.ok_pairE _ _ (ok_trivial20 (P := Ptop) ctx _ rfl rfl)
            (ctx.ok_pairE _ _ (ok_nil (P := Ptop) ctx) (ok_nil (P := Ptop) ctx)))))))))))).conseq
    (fun _ h => h)
    (fun _ _ _ ⟨⟨hgA, hgB⟩, _, _, he0, hi0, htl, htr, hch, hco, _, hlk, hcr⟩ => by
      refine ⟨GhostSnapTightW.mono (Nat.zero_le _) hgA, GhostSnapTightW.mono (Nat.zero_le _) hgB, ?_⟩
      rw [he0, hi0, htl, htr, hch, hco, hlk, hcr]
      exact ⟨Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, (fun _ h => nomatch h), le_rfl,
        (fun _ h => nomatch h), le_rfl, le_rfl, le_rfl, le_rfl⟩) (by decide)

private theorem ok_initV1BraidStAtomicE_v0 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (isAlice : Bool) {Δ : List (Ty ASig)} {P : Env (BV256 :: Δ) → Prop} :
    ctx.OK P (.ret (initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) isAlice (.var .zero)))
      (fun _ out => (aEnc ℓ Pt (.bytes 32) out).length ≤ 2 ^ 20) (2 ^ 34 + 2 ^ 24) := by
  unfold initV1BraidStAtomicE
  have harg : ctx.OK P (.ret (.pair (sessPureOp (.u8Lit 1#8) .unit)
      (.pair (sessPureOp (.u32Lit (if isAlice then 0#32 else 1#32)) .unit)
        (sessPureOp .bv256ToBytes32 (.var .zero)))))
      (fun _ x => (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ 1024) (2 ^ 22) :=
    ok_noGrowPow ctx 22 _ (by cases isAlice <;> rfl) (fun ρ _ _ => by
      rcases ρ with _ | ⟨kv, _⟩
      change (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt .bv256ToBytes32 kv)).length ≤ 1024
      rw [aEnc_bytes_length]; simp [AtomicPureOp.eval, CryptoGames.HMAC.keyToBytes32]) (by cases isAlice <;> rfl)
  have hempty : ∀ {Γ'} {P0 : Env Γ' → Prop}, ctx.OK P0 (.ret (sessPureOp (.bytesLit 32 []) .unit))
      (fun _ out => (aEnc ℓ Pt (.bytes 32) out).length ≤ 2 ^ 20) (2 ^ 21) := fun {_} {_} =>
    ok_noGrowPow ctx 21 _ rfl (fun _ _ _ => by change (aEnc ℓ Pt (.bytes 32) []).length ≤ 2 ^ 20; rw [aEnc_bytes_length]; decide) rfl
  refine (ok_caseOptE (Bbody := 2 ^ 22)
    (Qe := fun _ (y : Option (Option Bytes)) => ∀ opt2, y = some opt2 → ∀ bs, opt2 = some bs → (aEnc ℓ Pt (.bytes 32) bs).length ≤ 2 ^ 20)
    ctx _ _ _
    ((ok_sndE ctx _ (ok_spqrNegotiateInit ctx _ harg)).conseq (fun _ h => h)
      (fun _ y _ ⟨p, hp, hlen⟩ => by
        subst hp; change (BitCodec.encode p.1 ++ BitCodec.encode p.2).length ≤ 2 ^ 20 at hlen
        rw [List.length_append, encode_bool_length] at hlen
        rcases hp2 : p.2 with _ | (_ | bs)
        · exact fun _ h => nomatch h
        · exact fun _ h _ h' => by cases h; exact nomatch h'
        · intro _ h _ h'; cases h; cases h'; rw [hp2] at hlen
          change 1 + (true :: true :: aEnc ℓ Pt (.bytes 32) bs).length ≤ 2 ^ 20 at hlen
          simp only [List.length_cons] at hlen; omega) le_rfl)
    (hempty.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
    ((ok_caseOptE (Bbody := 2 ^ 21)
      (Qe := fun _ (opt2 : Option Bytes) => ∀ bs, opt2 = some bs → (aEnc ℓ Pt (.bytes 32) bs).length ≤ 2 ^ 20)
      ctx (.var .zero) _ (.var .zero)
      ((ok_var ctx .zero).conseq (fun _ h => h) (fun ρ _ ⟨_, hq⟩ hx => by rcases ρ with _ | ⟨hd, _⟩; exact hx ▸ hq hd rfl) le_rfl)
      hempty
      ((ok_var ctx .zero).conseq (fun _ h => h) (fun ρ _ ⟨_, hq⟩ hx => by rcases ρ with _ | ⟨hd, _⟩; exact hx ▸ hq hd rfl) (by omega))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem ok_initKemTrackAtomicE_v1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ0 : List (Ty ASig)} {P : Env (BV256 :: BV256 :: Γ0) → Prop} :
    ctx.OK P (.ret (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) .v1))
      (fun _ tr => Hop2TrCoreInv ℓ Pt 0 tr) (2 ^ 35 + 2 ^ 26) := by
  dsimp only [initKemTrackAtomicE, Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet]
  refine (SpkLiftCtx.ok_letE (Bb := 2 ^ 35 + 2 ^ 25 + 2 ^ 24)
    ctx (.v1 : Expr AOps (BV256 :: BV256 :: Γ0) BV256) _ (ok_trivial20 ctx _ rfl rfl) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SpkLiftCtx.ok_pairE ctx _ _ (ok_trivial20 ctx _ rfl rfl)
    (SpkLiftCtx.ok_pairE ctx _ _ (ok_trivial20 ctx _ rfl rfl)
      (SpkLiftCtx.ok_pairE ctx _ _ (SpkLiftCtx.ok_pairE ctx _ _ (ok_initV1BraidStAtomicE_v0 ctx true)
        (ok_initV1BraidStAtomicE_v0 ctx false)) (ok_eval20 ctx _ rfl rfl)))).conseq
    (fun _ h => h)
    (fun _ _ _ ⟨_, _, ⟨hA, hB⟩, hrest⟩ => by
      refine ⟨hA, hB, ?_, ?_⟩
      · intro e he; rw [hrest] at he; exact nomatch he
      · intro i; rw [hrest]; exact ⟨le_rfl, le_rfl⟩)
    (by omega)

/-- Mode-generic `hctx.OK` for `embedAtomicSmp hctx.base.I₀ (hop2InitBodyTrackC … j)`. -/
theorem ok_hop2InitBodyTrackC_tight (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (idA idB : IdentityKey) (q j : ℕ) {P : Env [.prod BV256 (hop2ChallTy ℓ Pt)] → Prop} :
    hctx.OK P (embedAtomicSmp hctx.base.I₀
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j))
      (fun _ v => Hop2Reach ℓ w Pt q q v.2) (2 ^ 37) := by
  suffices hcore : hctx.OK P (embedAtomicSmp hctx.base.I₀
      (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j))
      (fun _ v => Hop2CoreInv ℓ Pt 0 v.2) (2 ^ 37) by
    exact (ok_with_valFitsW hctx hcore).conseq (fun _ h => h)
      (fun _ _ _ ⟨hfit, hinv⟩ => ⟨hfit.2, by simpa only [Nat.sub_self] using hinv⟩) le_rfl
  dsimp only [hop2InitBodyTrackC, embedAtomicSmp]
  let Γ6 : List (Ty ASig) := [BV256, BV256, BV256, BV256, BV256, .bool, .prod BV256 (hop2ChallTy ℓ Pt)]
  let ck1E : Expr AOps Γ6 BV256 := if j = 0 then .snd (.snd .v6) else .v0
  let initArgE : Expr AOps Γ6 _ :=
    .pair .v5 (.pair .v3 (.pair (.pair (sPureOp (.bv256Lit 0) .unit) ck1E) (.pair .v4 (.pair .v2 .v1))))
  let gsE : Expr AOps Γ6 _ := .letE initArgE (wk1Expr (LE (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))
  let i0E : Expr AOps Γ6 PtT := sGroupOp .ptDh (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))
  let auxE : Expr AOps Γ6 (hop2AuxTy ℓ Pt) :=
    auxMk .nil (.cons (.pair (.pair (.nat 0) i0E) ck1E) .nil)
      (.pair (.some (.nat 1)) (.some (.nat 0))) (.pair .v2 .v3) (.bool false)
  let retE : Expr AOps Γ6 (.prod .unit (hop2HaltedStTy ℓ Pt)) :=
    .pair .unit (hstMk C K Dh encPt encT decT lam
      (stMk C K Dh encPt encT decT lam (.fst .v6) gsE auxE (.snd .v6))
      (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) .v1)
      .nil)
  have hck1_pure : isNoGrowFixedPureE ck1E = true ∧ 32768 * ck1E.cost ≤ 2 ^ 20 := by
    dsimp only [ck1E]; split_ifs <;> exact ⟨rfl, by dsimp only [Expr.v0, Expr.v6, Expr.cost]; decide⟩
  have hinitArg : ∀ {P0 : Env Γ6 → Prop}, hctx.base.OK P0 (.ret initArgE) (fun _ _ => True) (2 ^ 21) := fun {_} =>
    ok_noGrowFixedPureE hctx.base initArgE (by dsimp only [initArgE, ck1E]; split_ifs <;> rfl)
      (fun _ _ _ => trivial) (by
        dsimp only [initArgE, ck1E]; split_ifs <;>
        · dsimp only [sPureOp, sessPureOp, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
            Expr.v6, Expr.cost, AtomicPureOp.cost, atomicSessionOps, ReductionDsl.atomicFig8Ops,
            ReductionDsl.atomicFsOps, Ops.sum, Sum.elim, atomicPureOps]; decide)
  have hgs0 : ∀ {P0 : Env Γ6 → Prop}, hctx.base.OK P0 (.ret gsE) (fun _ gs => Hop2GsCoreInv ℓ Pt 0 gs)
      (2 ^ 35 + 2 ^ 34 + 2 ^ 22) := fun {_} =>
    (SpkLiftCtx.ok_letE hctx.base initArgE _ hinitArg
      (Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt.ok_wk1Expr hctx.base
        (P := fun _ => True) (Q := fun _ (gs : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) => Hop2GsCoreInv ℓ Pt 0 gs) _
        (ok_hop2InitGsE2EE hctx.base idA idB) (fun _ _ => trivial) (fun _ _ _ h => h))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hi0 : ∀ {P0 : Env Γ6 → Prop}, hctx.base.OK P0 (.ret i0E) (fun _ _ => True) (2 ^ 24) := fun {_} =>
    (ok_ptDh hctx.base (.pair .v3 _) ((SpkLiftCtx.ok_pairE hctx.base .v3 _ (ok_trivial20 hctx.base .v3 rfl rfl)
      (ok_ptDh hctx.base (.pair .v2 _) ((SpkLiftCtx.ok_pairE hctx.base .v2 _ (ok_trivial20 hctx.base .v2 rfl rfl)
        (ok_ptBase hctx.base)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have haux0 : ∀ {P0 : Env Γ6 → Prop}, hctx.base.OK P0 (.ret auxE) (fun _ aux => Hop2AuxCoreInv 0 aux) (2 ^ 25) := fun {P0} => by
    dsimp only [auxE, auxMk]
    have hmade := ok_consE hctx.base _ .nil
      (SpkLiftCtx.ok_pairE hctx.base _ _ (SpkLiftCtx.ok_pairE hctx.base _ _
        (ok_nat hctx.base 0 (fits_of_lt64 hctx.base.hw64 0 (by decide))) hi0)
        (ok_noGrowFixedPureE (P := P0) (Q := fun _ _ => True) (B := 2 ^ 20) hctx.base ck1E
          hck1_pure.1 (fun _ _ _ => trivial) hck1_pure.2))
      (ok_nil hctx.base) (fun _ _ _ h => h ▸ fits_of_lt64 hctx.base.hw64 1 (by decide))
    exact (SpkLiftCtx.ok_pairE hctx.base _ _ (ok_nil hctx.base)
      (SpkLiftCtx.ok_pairE hctx.base _ _ hmade (ok_eval20 hctx.base (P := P0) _ rfl rfl))).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨hlz, ⟨_, _, hxs, _, hnil⟩, htl⟩ =>
        ⟨hlz ▸ le_rfl, by rw [hxs, hnil]; exact le_rfl,
          (fun _ hj0 => by rw [htl] at hj0; cases hj0; exact le_rfl),
          fun _ hj0 => by rw [htl] at hj0; cases hj0; exact Nat.zero_le 1⟩) (by omega)
  have hno_ret : noPtEqE retE = true := by
    have hno_arg : noPtEqE initArgE = true := by dsimp only [initArgE, ck1E]; split_ifs <;> rfl
    have hno_ck1 : noPtEqE ck1E = true := by dsimp only [ck1E]; split_ifs <;> rfl
    have hno_gs : noPtEqE (wk1Expr (Γ := Γ6) (LE (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB))) = true := by
      rw [wk1Expr_eq_renameM, noPtEqE_renameM]; exact noPtEqE_liftExpr _
    dsimp only [retE, gsE, auxE, i0E, hstMk, stMk, auxMk, initKemTrackAtomicE, initV1BraidStAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet,
      sGroupOp, sessGroupOp, sPureOp, sessPureOp, sessSpqrKemOp, noPtEqE]
    rw [hno_arg, hno_gs, hno_ck1]; rfl
  have hinner : ∀ {P6 : Env Γ6 → Prop}, hctx.OK P6 (.ret retE) (fun _ v => Hop2CoreInv ℓ Pt 0 v.2) (2 ^ 36 + 2 ^ 35) := fun {_} =>
    hctx.of_noPtEqC hno_ret
      ((SpkLiftCtx.ok_pairE hctx.base _ _ (ok_unit hctx.base)
        (SpkLiftCtx.ok_pairE hctx.base _ _
          (SpkLiftCtx.ok_pairE hctx.base _ _ (ok_trivial20 hctx.base (.fst .v6) rfl rfl)
            (SpkLiftCtx.ok_pairE hctx.base _ _ hgs0
              (SpkLiftCtx.ok_pairE hctx.base _ _ haux0 (ok_trivial20 hctx.base (.snd .v6) rfl rfl))))
          (SpkLiftCtx.ok_pairE hctx.base _ _ (ok_initKemTrackAtomicE_v1 hctx.base) (ok_nil hctx.base)))).conseq
        (fun _ h => h)
        (fun _ _ _ ⟨_, ⟨_, hgs, haux, _⟩, htr, hwires⟩ =>
          ⟨hgs, haux, htr, hwires ▸ le_rfl, fun _ h => nomatch (hwires ▸ h)⟩) (by omega))
  exact (hctx.ok_bind (ok_drawBool_embed hctx) (hctx.ok_bind (ok_draw256_embed hctx)
    (hctx.ok_bind (ok_draw256_embed hctx) (hctx.ok_bind (ok_draw256_embed hctx)
      (hctx.ok_bind (ok_draw256_embed hctx) (hctx.ok_bind (ok_draw256_embed hctx) hinner)))))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_hop2InitBodyTrackC (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (idA idB : IdentityKey) (q n j : ℕ) {P : Env [.prod BV256 (hop2ChallTy ℓ Pt)] → Prop} :
    hctx.OK P (embedAtomicSmp hctx.base.I₀
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j))
      (fun _ v => Hop2Reach ℓ w Pt q q v.2) (spkSessXI ℓ q n) :=
  (ok_hop2InitBodyTrackC_tight hctx idA idB q j).conseq (fun _ h => h) (fun _ _ _ h => h)
    (by dsimp only [spkSessXI]; omega)

end InitAndFinishOK

/-- `hctx.OK` for `#29`'s `hop2InitPrfTrackC` (`≤ spkSessXI ℓ q n`). -/
theorem ok_hop2InitPrfTrackC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q n j : ℕ) {P : Env [BV256] → Prop} :
    let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    hctx.OK P (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j)
      (fun _ v => Hop2Reach ℓ w Pt q q v.2) (spkSessXI ℓ q n) := by
  intro hctx; dsimp only [hop2InitPrfTrackC]
  rw [← embedAtomicSmp_prf_eq]; dsimp only [embedAtomicSmp]; rw [embedAtomicSmp_wk1Comp]
  exact (hctx.ok_bind (ok_draw256_embed hctx) (hctx.ok_bind (ok_draw256_embed hctx)
    (hctx.ok_bind (hctx.of_noPtEqC rfl (ok_trivial20 hctx.base (.pair .v2 (.pair .v1 .v0)) rfl rfl))
      (hctx.ok_wk1Comp (P := fun _ => True)
        (Q := fun _ (v : Unit × (hop2HaltedStTy ℓ Pt).denote) => Hop2Reach ℓ w Pt q q v.2) _
        (ok_hop2InitBodyTrackC_tight hctx idA idB q j) (fun _ _ => trivial) (fun _ _ _ h => h))))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [spkSessXI]; omega)

end Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK
