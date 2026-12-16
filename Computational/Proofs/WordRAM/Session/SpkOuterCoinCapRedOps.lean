/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChainLink  -- proof-setup: allow-public-import v1SpkHaltedTier1 and v1SessionRedsHaltedClamped appear in exported RedOps/size/cost/query theorems
public import Computational.Proofs.WordRAM.Session.SpkWidthCapOps  -- proof-setup: allow-public-import spkCapOpB and spkPureCapB appear in exported RedOps theorems
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import sessSmallHmacOpB appears in exported spkCapOpB_imp_sessSmallHmacOpB
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Session.AutoSessRestE2EOps
import Computational.Proofs.WordRAM.Session.AutoSessRestOps
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SpkExtCode

/-!
# Width-Capped Operator Coverage for SPK & OuterCoin (`Session/SpkOuterCoinCapRedOps`)

**Not trusted.** Proves width-capped `RedOps (fun o => spkCapOpB o = true)` on all five `SessG ℓ`
reductions (`epoch0Red`, `uniformStartRed`, `spkLeakRed`, `hop2PrgRedK`, `hop2PrfRedK`) and their
dynamic-identity wrappers, plus `reSamp_liftSessCoinBaseRed_capOps` and
`spkCapOpB_imp_sessSmallHmacOpB`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes spkSwapHybridCount toU8 v1SessionRedsHaltedClamped)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops Sig Ty Var
  atomicSessionOps atomicSig coinOnlyIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface emptyE2EIface
  liftCompCoins liftCompEmpty liftExpr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (spkHop2PrfProgHaltedTier1
  spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2StepTrackC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog (uniformStartRedHalted)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (Hop2Mode compCoinToPrf
  prfOracleMode prgCoinMode)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_hop2PrfRedK_of_lt
  mkSpkCostedRedsHalted_hop2PrgRedK_of_lt mkSpkCostedRedsHalted_spkLeakRed qepClamp)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampR)
open Computational.Proofs.WordRAM.Session.AutoSessRestE2EOps (compOps_atomicDraw256
  compOps_drReceiveC compOps_drSendC compOps_liftCompCoins_of compOps_liftCompEmpty_of
  compOps_renComp compOps_spqrRecvComp compOps_spqrSendComp compOps_wk1Comp e2eCapOpB e2ePureCapB
  exprOps_expectedAddrsE exprOps_liftExpr_of_spkPure exprOps_renExpr exprOps_sendAddrsE
  exprOps_wk1Expr)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynEpoch0Red dynHop2PrfRedKTier1
  dynHop2PrgRedKTier1 dynSpkLeakRedTier1 dynUniformStartRed redOps_dynPatchInitOnlyRed)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (sessSmallHmacOpB)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb dropSamplePtC isSamplePt
  liftSessCoinBaseRed noSamp ptStblC sessCoinBaseIface sessTblC withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkExtCode (sessLiftOpPred
  v1SessionRedsHaltedClamped_epoch0Red v1SessionRedsHaltedClamped_uniformStartRed)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (Hop2PrfWidthCapOps Hop2PrgWidthCapOps
  SpkLeakWidthCapOps spkCapOpB spkPureCapB)

namespace Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps

/-! ## §1. Local Bridge Hooks & `dropSamplePtC` / `reSampR` Preservation -/

section CapBridge

private theorem compOps_compCoinToPrf {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O0 : Ops (atomicSig ℓ Pt)} (P : O0.Op → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O0 (coinOnlyIface ℓ Pt) Γ t),
      CompOps P c → CompOps P (compCoinToPrf c)
  | _, _, .ret _, h | _, _, .sample _ _, h => h
  | _, _, .query g _, _ => g.elim
  | _, _, .bind c k, h => ⟨compOps_compCoinToPrf P c h.1, compOps_compCoinToPrf P k h.2⟩
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h =>
      ⟨h.1, compOps_compCoinToPrf P c h.2.1, compOps_compCoinToPrf P d h.2.2⟩
  | _, _, .iter _ _ body, h | _, _, .findM _ _ body, h | _, _, .anyM _ _ body, h
  | _, _, .mapM _ _ body, h => ⟨h.1, compOps_compCoinToPrf P body h.2⟩
  | _, _, .consumeFirstM _ _ p _, h => ⟨h.1, compOps_compCoinToPrf P p h.2.1, h.2.2⟩
  | _, _, .foldM _ _ _ f, h => ⟨h.1, h.2.1, compOps_compCoinToPrf P f h.2.2⟩

private theorem exprOps_idKeyLitE {ℓ : ℕ} {Pt : Type} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (ik : IdentityKey) :
    ExprOps (fun o => e2eCapOpB o = true)
      (idKeyLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ) ik) := by
  have hlen : (toU8 ik.publicKey.bytes.toList).length = 32 := by simp [toU8]
  exact ⟨rfl, by simp [e2eCapOpB, e2ePureCapB, compLitK, hlen], trivial⟩

private theorem exprOps_idKeyPairLitE {ℓ : ℕ} {Pt : Type} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (idA idB : IdentityKey) :
    ExprOps (fun o => e2eCapOpB o = true)
      (idKeyPairLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ) idA idB) :=
  ⟨exprOps_idKeyLitE idA, exprOps_idKeyLitE idB⟩

theorem compOps_dropSamplePtC_coin_cap {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O' : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (P : O'.Op → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O' (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h)
  | _, _, .ret _, _, hc | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, hc => by
      rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact hc | exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨compOps_dropSamplePtC_coin_cap P c h.1 hc.1,
        compOps_dropSamplePtC_coin_cap P k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨hc.1, compOps_dropSamplePtC_coin_cap P c h.1 hc.2.1,
        compOps_dropSamplePtC_coin_cap P d h.2 hc.2.2⟩
  | _, _, .iter _ _ body, h, hc | _, _, .findM _ _ body, h, hc | _, _, .anyM _ _ body, h, hc
  | _, _, .mapM _ _ body, h, hc => ⟨hc.1, compOps_dropSamplePtC_coin_cap P body h hc.2⟩
  | _, _, .consumeFirstM _ _ p _, h, hc => ⟨hc.1, compOps_dropSamplePtC_coin_cap P p h hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ f, h, hc => ⟨hc.1, hc.2.1, compOps_dropSamplePtC_coin_cap P f h hc.2.2⟩

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem exprOps_liftExpr_spk {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    (he : ExprOps (fun o => e2eCapOpB o = true) e) :
    ExprOps (fun o => spkCapOpB o = true)
      (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) e) :=
  exprOps_liftExpr_of_spkPure (fun o => spkCapOpB o = true) (fun _ h => h)
    (fun s hs => by cases s <;> first | rfl | exact decide_eq_true hs)
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ e he

private theorem compOps_liftCompEmpty_spk {ι : Type} {T : OracleSpec ι}
    {I' : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I') Γ t)
    (hc : CompOps (fun o => e2eCapOpB o = true) c) :
    CompOps (fun o => spkCapOpB o = true)
      (liftCompEmpty (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := I') c) :=
  compOps_liftCompEmpty_of (fun o => spkCapOpB o = true) (fun e he => exprOps_liftExpr_spk e he) c hc

private theorem compOps_liftCompCoins_spk [SampleableType Pt] {ι : Type} {T : OracleSpec ι}
    {I' : Iface (atomicSig ℓ Pt) T} (hsmp : I'.smp = ReductionDsl.atomicSamplers ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface I') Γ t)
    (hc : CompOps (fun o => e2eCapOpB o = true) c) :
    CompOps (fun o => spkCapOpB o = true)
      (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := I') hsmp c) :=
  compOps_liftCompCoins_of hsmp (fun o => spkCapOpB o = true)
    (fun e he => exprOps_liftExpr_spk e he) c hc

local macro "cap_ops" : tactic =>
  `(tactic| auto_ops [exprOps_liftExpr_spk, compOps_liftCompEmpty_spk,
    compOps_liftCompCoins_spk, exprOps_idKeyLitE, exprOps_idKeyPairLitE, compOps_atomicDraw256,
    exprOps_renExpr, compOps_renComp, exprOps_wk1Expr, compOps_wk1Comp,
    exprOps_sendAddrsE, exprOps_expectedAddrsE, compOps_spqrSendComp, compOps_spqrRecvComp,
    compOps_drSendC, compOps_drReceiveC])

/-- **`reSampR` + `liftSessCoinBaseRed` maps `RedOps spkCapOpB` to `sessLiftOpPred spkPureCapB`.** -/
theorem reSamp_liftSessCoinBaseRed_capOps [SampleableType Pt]
    (f : SampFn (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => spkCapOpB o = true) R) :
    RedOps (sessLiftOpPred (fun o => spkPureCapB o = true))
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)) := by
  let P_pure : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    sessLiftOpPred (fun o => spkPureCapB o = true)
  have hPost : TblPostOps P_pure (sessTblC ℓ Pt C K Dh encPt encT decT lam) := by
    rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o) ho
    · exact nomatch ho
    all_goals trivial
  have hOr : ∀ o, spkCapOpB o = true →
      (sessTblC ℓ Pt C K Dh encPt encT decT lam o).isSome = true ∨ P_pure o := by
    rintro ((((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _) hQ
    · exact Or.inr hQ
    all_goals exact Or.inl rfl
  have hlift := fun {Γ t} (c : Comp _ (coinOnlyIface ℓ Pt) Γ t) hc =>
    compOps_liftC (I := coinOnlyIface ℓ Pt) (Emb := coinEmb (sessPrimSpec ℓ Pt))
      (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam) (stbl := ptStblC ℓ Pt)
      hPost c (CompOps.mono hOr c hc)
  have hb : RedOps P_pure (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R) :=
    ⟨compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.init h.1),
      compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.handle h.2.1),
      compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.finish h.2.2)⟩
  exact ⟨(compOps_reSampC f P_pure _).mpr hb.1, (compOps_reSampC f P_pure _).mpr hb.2.1,
    (compOps_reSampC f P_pure _).mpr hb.2.2⟩

end CapBridge

/-! ## §2. Unconditional `RedOps spkCapOpB` for All 5 `SessG ℓ` Reductions -/

section AllFive

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local macro "cap_ops" : tactic =>
  `(tactic| auto_ops [exprOps_liftExpr_spk, compOps_liftCompEmpty_spk,
    compOps_liftCompCoins_spk, exprOps_idKeyLitE, exprOps_idKeyPairLitE, compOps_atomicDraw256,
    exprOps_renExpr, compOps_renComp, exprOps_wk1Expr, compOps_wk1Comp,
    exprOps_sendAddrsE, exprOps_expectedAddrsE, compOps_spqrSendComp, compOps_spqrRecvComp,
    compOps_drSendC, compOps_drReceiveC])

theorem v1SessionRedsHaltedClamped_epoch0Red_capOps
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => spkCapOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).epoch0Red := by
  rw [v1SessionRedsHaltedClamped_epoch0Red]; unfold epoch0DistinguisherProgHalted
  split_ifs <;> cap_ops

theorem v1SessionRedsHaltedClamped_uniformStartRed_capOps
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => spkCapOpB o = true)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).uniformStartRed := by
  rw [v1SessionRedsHaltedClamped_uniformStartRed]; unfold uniformStartRedHalted
  split_ifs <;> cap_ops

theorem v1SpkHaltedTier1_spkLeakRed_capOps
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => spkCapOpB o = true)
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spkLeakRed := by
  dsimp only [v1SpkHaltedTier1]; rw [mkSpkCostedRedsHalted_spkLeakRed]; unfold spkLeakRedHaltedTier1
  split_ifs <;> cap_ops

private theorem compOps_hop2StepTrackC
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I)
    (hEmbed : ∀ {Γ t} (c : Comp _ (coinOnlyIface ℓ Pt) Γ t),
      CompOps (fun o => spkCapOpB o = true) c →
      CompOps (fun o => spkCapOpB o = true) (M.embedCoin c))
    (hStep : ∀ {Γ} (c1E : Expr _ Γ _) (qE : Expr _ Γ _),
      ExprOps (fun o => spkCapOpB o = true) c1E → ExprOps (fun o => spkCapOpB o = true) qE →
      CompOps (fun o => spkCapOpB o = true) (M.stepC c1E qE))
    (q qep k : ℕ) :
    CompOps (fun o => spkCapOpB o = true) (hop2StepTrackC C K Dh encPt encT decT lam M q qep k) := by
  auto_ops [hEmbed, hStep, exprOps_liftExpr_spk, compOps_liftCompEmpty_spk,
    compOps_liftCompCoins_spk, exprOps_idKeyLitE, exprOps_idKeyPairLitE, compOps_atomicDraw256,
    exprOps_renExpr, compOps_renComp, exprOps_wk1Expr, compOps_wk1Comp,
    exprOps_sendAddrsE, exprOps_expectedAddrsE, compOps_spqrSendComp, compOps_spqrRecvComp,
    compOps_drSendC, compOps_drReceiveC]

theorem v1SpkHaltedTier1_hop2PrgRedK_capOps
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    RedOps (fun o => spkCapOpB o = true)
      ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrgRedK k) := by
  dsimp only [v1SpkHaltedTier1]; rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk]
  unfold spkHop2PrgProgHaltedTier1
  split_ifs
  · refine ⟨?_, compOps_hop2StepTrackC C K Dh encPt encT decT lam prgCoinMode
        (fun _ h => h) (fun _ _ h1 h2 => by auto_ops [h1, h2]) q (qepClamp qep q) k, ?_⟩ <;>
      cap_ops
  · auto_ops

theorem v1SpkHaltedTier1_hop2PrfRedK_capOps
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    RedOps (fun o => spkCapOpB o = true)
      ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrfRedK k) := by
  dsimp only [v1SpkHaltedTier1]; rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk]
  unfold spkHop2PrfProgHaltedTier1
  split_ifs
  · refine ⟨?_, compOps_hop2StepTrackC C K Dh encPt encT decT lam prfOracleMode
        (fun c hc => compOps_compCoinToPrf _ c hc)
        (fun _ _ _ h2 => by auto_ops [h2]) q (qepClamp qep q) k, ?_⟩ <;>
      cap_ops
  · auto_ops

end AllFive

/-! ## §3. Dynamic-Identity Wrappers (`dynPatchInitOnlyRed`) & `sessSmallHmacOpB` Bridge -/

section DynWrappers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]

theorem pureOpLiftSession_ops_spkCapOpB (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (p : AtomicPureOp) (hp : p = .idKeySerialize ∨ p = .bytesCat 33 33) :
    ExprOps (fun o => spkCapOpB o = true)
      ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
        (Γ := [p.dom ℓ Pt]) p (.var .zero)) := by
  rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩

theorem dynEpoch0Red_capOps [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => spkCapOpB o = true)
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_spkCapOpB C K Dh encPt encT decT lam)
    (v1SessionRedsHaltedClamped_epoch0Red_capOps C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q)

theorem dynUniformStartRed_capOps [SampleableType Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    RedOps (fun o => spkCapOpB o = true)
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_spkCapOpB C K Dh encPt encT decT lam)
    (v1SessionRedsHaltedClamped_uniformStartRed_capOps C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q)

theorem spkLeak_widthCapOps : SpkLeakWidthCapOps := fun _ _ _ _ _ C K Dh encPt encT decT lam qep q =>
  redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_spkCapOpB C K Dh encPt encT decT lam)
    (v1SpkHaltedTier1_spkLeakRed_capOps C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)

theorem hop2Prg_widthCapOps : Hop2PrgWidthCapOps := by
  intro ℓ Pt _ _ _ C K Dh encPt encT decT lam qep q k hk
  have h0 := v1SpkHaltedTier1_hop2PrgRedK_capOps (ℓ := ℓ) (Pt := Pt) C K
    defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hk
  dsimp only [v1SpkHaltedTier1] at h0
  rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk] at h0
  exact redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_spkCapOpB C K Dh encPt encT decT lam) h0

theorem hop2Prf_widthCapOps : Hop2PrfWidthCapOps := by
  intro ℓ Pt _ _ _ C K Dh encPt encT decT lam qep q k hk
  have h0 := v1SpkHaltedTier1_hop2PrfRedK_capOps (ℓ := ℓ) (Pt := Pt) C K
    defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hk
  dsimp only [v1SpkHaltedTier1] at h0
  rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk] at h0
  exact redOps_dynPatchInitOnlyRed _ (pureOpLiftSession_ops_spkCapOpB C K Dh encPt encT decT lam) h0

theorem spkCapOpB_imp_sessSmallHmacOpB {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) (ho : spkCapOpB o = true) :
    sessSmallHmacOpB o = true := by
  rcases o with (((p | (_ | o)) | _) | _) | _
  · rfl
  · rfl
  · cases o <;> first | rfl | exact ho
  all_goals rfl

end DynWrappers

end Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
