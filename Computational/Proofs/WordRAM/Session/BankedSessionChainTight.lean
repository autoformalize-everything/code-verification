/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
public import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink -- proof-setup: allow-public-import PrefixSessMPrimRAMWithinSlack and SessionPrefixChainInLeafClassesSlack appear in public #67 Slack theorems
public import Computational.Proofs.WordRAM.Session.AbstractBridge -- proof-setup: allow-public-import SessionRAMLinkWAbs and sessAbstractLeafPredsEqOn appear in public #61 tight family theorems
public import Computational.Proofs.WordRAM.Session.BankedSessionChain -- proof-setup: allow-public-import PrimCapGuard, SessionChainEnv, and witSessAdv appear in public #61/#67 tight chain theorems and witnesses
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynSessionRAMFamilyTight, dynHop2CoinParamsTight, and dynHop2PtPrfParamsTight appear in public #61/#67 tight chain theorems
import Computational.Proofs.WordRAM.Session.DynSessionLinkClosed

/-!
# Tight Dynamic Session Chain Wrappers & `nAns_sess` Monotonicity (`BankedSessionChainTight`)

**Not trusted.** Glue layer atop `BankedSessionChain` and `DynSpkOuterCoinTight`: `§1` covariant
`nAns_sess` monotonicity (`sessionRedsPhaseSpecs_of_gameAnsBound_zero`), `§2` `#61` tight L2
`SessionSecureAbstract` closers, and `§3` `#67` tight prefix chain closers (standard and Slack).
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (Bytes SessAdv)
open CryptoVerification.E2E.Abstract (ModelPrimBundle SessAdvA SessGA SessPrimBundle
  SessionGroupAndKemOK SessionSecureAbstract SessionSecureAbstractAt evalSessInSecs
  sessGameAnsBudget sessionAnsSlack sessionDescH sessionGameAnsBound sessionIOBound
  sessionPrimCap sessionTimeH)
open CryptoVerification.E2E.RAM (PrefixCtx PtPrfG SessG SessPrimArgs SessionRAMReds
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits GameAdvRAMWithinAt LawfulBitCodec OracleRAMTransducer
  OracleRangeCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (extractPtPrfBaseIface)
open SessionPrim (sessPrimSpec)
open SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (sessMPrimLeafPredsEqOn)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink (PrefixSessMPrimRAMWithinSlack
  SessionPrefixChainInLeafClassesSlack)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (PrefixSessMPrimRAMWithin
  SessMixMapsPurePreds SessionPrefixChainInLeafClasses)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (ramPhaseHaltsStepAt_mono)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessLeafPreds SessMapsPurePreds
  sessionAdvantageMixAvgGMW_toMaps_pure_le)
open Computational.Proofs.WordRAM.Session.AbstractBridge (allGameQueriesFit_of_gameAdvRAMWithinAt
  ramWidthOK_sessionRAMTimeMax_of_timeH sessAbstractLeafPredsEqOn
  sessLeafPredsBounded_evalSessInSecs_eqOn sessionBoundScalar_eq_sessionAbstractBound
  session_bias_le_GMW_of_agreeW_honestCoins slotMultiWireAnsFit toScalarVals)
open Computational.Proofs.WordRAM.Session.BankedSessionChain (PrimCapGuard SessEntryPhaseSpecsAt
  SessGroupCtx SessionChainEnv sessGameAnsBudget_le_gameAnsBound sessGameAnsBudget_pos
  sessMapsPurePreds_of_phaseSpecs_reloc_ansBudget sessMixMapsPurePreds_of_phaseSpecs)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec SessCoin1Spec
  SessionRedsPhaseSpecs sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionLinkClosed (exists_tightSessionRAMLinkWAbs_slotProps)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMFamilyTight
  dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW Classes WFits)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)

namespace Computational.Proofs.WordRAM.Session.BankedSessionChainTight

/-! ## §1. Covariant `nAns_sess` Monotonicity & `sessionAnsSlack` / `sessionGameAnsBound ℓ qep 0` Bridges -/

section AnsSessMonotonicity

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]

/-- Covariant upward monotonicity of `SessAdv1Spec` in `ansG_in`. -/
theorem sessAdv1Spec_mono_ansIn
    {ιG ιW : Type} {G_in : OracleSpec ιG} {G_out : OracleSpec ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in₁ ansG_in₂ : G_in.Domain → ℕ} {n_in : ℕ} {ansG_out : G_out.Domain → ℕ} {n_out : ℕ}
    {In aIn : Type} [BitCodec In] [BitCodec aIn] {dA : aIn} {paMode : PassAInMode}
    {w n_red qF qOut c_map tBudget : ℕ} {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {R : OracleRAMTransducer} {qPredIn : G_in.Domain → Prop} {qPredOut : G_out.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hMono : ∀ gq, ansG_in₁ gq ≤ ansG_in₂ gq)
    (h : SessAdv1Spec ℓ Pt G_in G_out ansG_in₁ n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut ansPredIn bPrim) :
    SessAdv1Spec ℓ Pt G_in G_out ansG_in₂ n_in ansG_out n_out In aIn dA paMode
      w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut ansPredIn bPrim :=
  { h with
    hPhases := by
      obtain ⟨tI, tS, tF, QI, QS, QF, Inv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hPh⟩ := h.hPhases
      refine ⟨tI, tS, tF, QI, QS, QF, Inv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, fun x hx => ?_⟩
      obtain ⟨hI, hS, hF⟩ := hPh x hx
      exact ⟨hI, fun f sn hInv gq hqP hgq =>
        let ⟨hHS, hCS, hQS⟩ := hS f sn hInv gq hqP hgq
        ⟨ramPhaseHaltsStepAt_mono hHS le_rfl le_rfl le_rfl (fun _ hs => hs)
          (fun _ _ ⟨hL, hE, hR⟩ => ⟨hL.trans (hMono gq), hE, hR⟩), hCS, hQS⟩, hF⟩ }

/-- Covariant upward monotonicity of `SessCoin1Spec` in `ansG_in`. -/
theorem sessCoin1Spec_mono_ansIn
    {ιG : Type} {G_in : OracleSpec ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    {ansG_in₁ ansG_in₂ : G_in.Domain → ℕ} {n_in : ℕ} {In : Type} [BitCodec In]
    {w n_red qF c_map tBudget : ℕ} {R : OracleRAMTransducer} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hMono : ∀ gq, ansG_in₁ gq ≤ ansG_in₂ gq)
    (h : SessCoin1Spec ℓ Pt G_in ansG_in₁ n_in In w n_red qF c_map tBudget R
      qPredIn ansPredIn bPrim) :
    SessCoin1Spec ℓ Pt G_in ansG_in₂ n_in In w n_red qF c_map tBudget R
      qPredIn ansPredIn bPrim :=
  { h with
    hPhases := by
      obtain ⟨tI, tS, tF, QI, QS, QF, Inv, h1, h2, h3, h4, h5, h6, h7, h8, h9, hPh⟩ := h.hPhases
      refine ⟨tI, tS, tF, QI, QS, QF, Inv, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun x hx => ?_⟩
      obtain ⟨hI, hS, hF⟩ := hPh x hx
      exact ⟨hI, fun f sn hInv gq hqP hgq =>
        let ⟨hHS, hCS, hQS⟩ := hS f sn hInv gq hqP hgq
        ⟨ramPhaseHaltsStepAt_mono hHS le_rfl le_rfl le_rfl (fun _ hs => hs)
          (fun _ _ ⟨hL, hE, hR⟩ => ⟨hL.trans (hMono gq), hE, hR⟩), hCS, hQS⟩, hF⟩ }

/-- **Upward `nAns_sess`-monotonicity across all 34 reductions of `SessionRedsPhaseSpecs`**
(acting on the 7 `SessG ℓ`-input transducers `spkLeakRed`, `hop2PrgRedK`, `hop2PrfRedK`,
`simFig8`, `simDeliverForge`, `epoch0Red`, and `uniformStartRed`). -/
theorem sessionRedsPhaseSpecs_mono_ansSess
    {w n_red qep q : ℕ} {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {D : SessionRAMReds} {nAns₁ nAns₂ : ℕ} {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hLe : nAns₁ ≤ nAns₂)
    (h : SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D nAns₁ bPrim) :
    SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D nAns₂ bPrim :=
  { h with
    spkLeakRed := sessAdv1Spec_mono_ansIn (fun _ => hLe) h.spkLeakRed
    hop2PrgRedK := fun j hj => sessCoin1Spec_mono_ansIn (fun _ => hLe) (h.hop2PrgRedK j hj)
    hop2PrfRedK := fun j hj => sessAdv1Spec_mono_ansIn (fun _ => hLe) (h.hop2PrfRedK j hj)
    simFig8 := sessAdv1Spec_mono_ansIn (fun _ => hLe) h.simFig8
    simDeliverForge := sessAdv1Spec_mono_ansIn (fun _ => hLe) h.simDeliverForge
    epoch0Red := sessCoin1Spec_mono_ansIn (fun _ => hLe) h.epoch0Red
    uniformStartRed := sessCoin1Spec_mono_ansIn (fun _ => hLe) h.uniformStartRed }

omit [BitCodec Pt] [Inhabited Pt] in
@[simp] theorem sessionGameAnsBound_zero_eq_ansSlack (ℓ qep : ℕ) :
    sessionGameAnsBound ℓ qep 0 = sessionAnsSlack ℓ qep :=
  Nat.zero_add _

omit [BitCodec Pt] [Inhabited Pt] in
theorem sessionGameAnsBound_zero_le (ℓ qep n : ℕ) :
    sessionGameAnsBound ℓ qep 0 ≤ sessionGameAnsBound ℓ qep n :=
  Nat.add_le_add_right (Nat.zero_le n) _

/-- Lift `SessionRedsPhaseSpecs` from `sessionGameAnsBound ℓ qep 0` (`= sessionAnsSlack ℓ qep`) to
any `sessionGameAnsBound ℓ qep n_ans` (`#61` `n_ans = n_red` and `#67` `n_ans = n`). -/
theorem sessionRedsPhaseSpecs_of_gameAnsBound_zero
    {w n_red qep q : ℕ} {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    {D : SessionRAMReds} {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (n_ans : ℕ)
    (h : SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D (sessionGameAnsBound ℓ qep 0) bPrim) :
    SessionRedsPhaseSpecs ℓ Pt w n_red qep q primImpl D (sessionGameAnsBound ℓ qep n_ans) bPrim :=
  sessionRedsPhaseSpecs_mono_ansSess (sessionGameAnsBound_zero_le ℓ qep n_ans) h

end AnsSessMonotonicity


/-! ## §2. `#61 SESS-CHAIN-1` Tight L2 Chain & `SessionSecureAbstract` Closers -/

section TightL2Chain

/-- Parameter-family signature for `hop2PrgF` in tight dynamic session chains. -/
@[expose, reducible] def Hop2PrgParamFn (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] :=
  (w n : ℕ) → RAMWordWindow w →
    (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam

/-- Parameter-family signature for `hop2PrfF` in tight dynamic session chains. -/
@[expose, reducible] def Hop2PrfParamFn (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] :=
  (w n : ℕ) → RAMWordWindow w →
    (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
    (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
    (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)

/-- Default tight `hop2PrgF` parameter family. -/
@[expose, reducible] def defaultHop2PrgF (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] :
    Hop2PrgParamFn ℓ Pt :=
  fun w n hWin C K Dh encPt encT decT lam qep q =>
    dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n qep q

/-- Default tight `hop2PrfF` parameter family. -/
@[expose, reducible] def defaultHop2PrfF (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] :
    Hop2PrfParamFn ℓ Pt :=
  fun w n hWin C K Dh encPt encT decT lam qep q =>
    dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n qep q

/-- Shared `PrimCapGuard` hypothesis shape for tight `#61` chain closers. -/
@[expose, reducible] def TightPrimCapGuardHyp (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] : Prop :=
  SessGroupCtx ℓ Pt fun C K Dh encPt encT decT _ _ =>
    ∀ (w : ℕ), RAMWordWindow w → PrimCapGuard ℓ Pt ⟨C, K, Dh, encPt, encT, decT, 0⟩ w

/-- Shared `SessionRedsPhaseSpecs` hypothesis shape parameterized by answer-bound schedule `nAnsFn`. -/
@[expose, reducible] def TightPhaseSpecsAtHyp (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hop2PrgF : Hop2PrgParamFn ℓ Pt) (hop2PrfF : Hop2PrfParamFn ℓ Pt)
    (xSFig8 : ℕ → ℕ → ℕ) (nAnsFn : ℕ → ℕ → ℕ) : Prop :=
  SessGroupCtx ℓ Pt fun C K Dh encPt encT decT _ _ =>
    ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
    ∀ (w n T_A : ℕ) (hWin : RAMWordWindow w), sessionWireMin ≤ n →
      RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n) →
      SessionRedsPhaseSpecs ℓ Pt w n qep q (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
        (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
          n qep q (hop2PrgF w n hWin C K Dh encPt encT decT 0 qep q)
          (hop2PrfF w n hWin C K Dh encPt encT decT 0 qep q) (xSFig8 n q))
        (nAnsFn qep n)

/-- Shared `SessEntryPhaseSpecsAt` hypothesis shape for tight `#61` chain closers. -/
@[expose, reducible] def TightEntrySpecsHyp (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hop2PrgF : Hop2PrgParamFn ℓ Pt) (hop2PrfF : Hop2PrfParamFn ℓ Pt)
    (xSFig8 : ℕ → ℕ → ℕ) : Prop :=
  SessGroupCtx ℓ Pt fun C K Dh encPt encT decT _ _ =>
    ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
    ∀ (w n T_A : ℕ) (hWin : RAMWordWindow w), sessionWireMin ≤ n →
      RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) (sessionIOBound ℓ qep n) →
      SessEntryPhaseSpecsAt ℓ Pt w n qep q (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
        (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
          n qep q (hop2PrgF w n hWin C K Dh encPt encT decT 0 qep q)
          (hop2PrfF w n hWin C K Dh encPt encT decT 0 qep q) (xSFig8 n q))
        (sessGameAnsBudget ℓ qep)

section TightL2Theorems

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

/-- **Tight counterpart of `DynSessionChainInLeafClasses`** (`DynSessionSlices.lean:331`), stating
L2 `SessMapsPurePreds` directly on `dynSessionMapsAt … (dynSessionRAMRedsTight …)`. -/
@[expose] def DynSessionChainTightInLeafClasses (D_sess ℓ : ℕ)
    (hop2PrgF : Hop2PrgParamFn ℓ Pt := defaultHop2PrgF ℓ Pt)
    (hop2PrfF : Hop2PrfParamFn ℓ Pt := defaultHop2PrfF ℓ Pt)
    (xSFig8 : ℕ → ℕ → ℕ := dynFig8XS ℓ) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (s : BitVec 256) (δ_dh : ℝ≥0∞),
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n T_A D_A : ℕ),
    let nIO := sessionIOBound ℓ qep n
    ∀ (hWin : RAMWordWindow w), sessionWireMin ≤ n →
    RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) nIO → Fits w D_A →
    ∀ (A : SessAdvA ℓ), MakesAtMostQueries A q →
      GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n (sessGameAnsBudget ℓ qep) T_A q D_A A →
      let T_H := sessionTimeH ℓ qep q T_A n
      let D_H := sessionDescH D_sess D_A
      let sP : SessPrimBundle ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) n qep q
        (hop2PrgF w n hWin C K Dh encPt encT decT 0 qep q)
        (hop2PrfF w n hWin C K Dh encPt encT decT 0 qep q) (xSFig8 n q)
      SessMapsPurePreds idA idB qep q s
        (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
        (dynSessionMapsAt P_args w q qep idA idB R_dyn) A

/-- Alias matching `DynSessionSpkCoinAgree.DynSessionChainInLeafClassesTight`. -/
abbrev DynSessionChainInLeafClassesTight := @DynSessionChainTightInLeafClasses

/-- **Direct `#61 SESS-CHAIN-1` Tight Closer (`dynSessionChainTight_of_phaseSpecs`):**
proves `DynSessionChainTightInLeafClasses sessionAdviceBudget ℓ hop2PrgF hop2PrfF xSFig8` from
`SessionRedsPhaseSpecs` on `dynSessionRAMRedsTight` + `PrimCapGuard`. -/
theorem dynSessionChainTight_of_phaseSpecs {ℓ : ℕ}
    (hop2PrgF : Hop2PrgParamFn ℓ Pt := defaultHop2PrgF ℓ Pt)
    (hop2PrfF : Hop2PrfParamFn ℓ Pt := defaultHop2PrfF ℓ Pt)
    (xSFig8 : ℕ → ℕ → ℕ := dynFig8XS ℓ)
    (hGuard : TightPrimCapGuardHyp ℓ Pt)
    (hPhaseSpecs : TightPhaseSpecsAtHyp ℓ Pt hop2PrgF hop2PrfF xSFig8 (sessionGameAnsBound ℓ))
    (hEntrySpecs : TightEntrySpecsHyp ℓ Pt hop2PrgF hop2PrfF xSFig8) :
    DynSessionChainTightInLeafClasses (2 ^ 60) ℓ hop2PrgF hop2PrfF xSFig8 := by
  intro hLawPt hPtFixed C K Dh encPt encT decT idA idB s δ_dh hOK qep q hq32
    w n T_A D_A _nIO hWin hnMin hW hFitsDA A hAq hARAM
  obtain ⟨kPt, hk512, hkEq⟩ := hPtFixed
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hkEq p).le.trans hk512
  have hSp := hPhaseSpecs hLawPt ⟨kPt, hk512, hkEq⟩ C K Dh encPt encT decT δ_dh hOK qep q hq32
    w n T_A hWin hnMin hW
  have hEn := hEntrySpecs hLawPt ⟨kPt, hk512, hkEq⟩ C K Dh encPt encT decT δ_dh hOK qep q hq32
    w n T_A hWin hnMin hW
  exact sessMapsPurePreds_of_phaseSpecs_reloc_ansBudget
    (Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy.SessRelocBudget.ofSessChainBudget
      .legacy60)
    hLawPt hPtLe ⟨C, K, Dh, encPt, encT, decT, 0⟩ idA idB s
    (sessGameAnsBudget ℓ qep) (sessGameAnsBudget_pos ℓ qep)
    (sessGameAnsBudget_le_gameAnsBound hOK.plain_bound qep n)
    (hGuard hLawPt ⟨kPt, hk512, hkEq⟩ C K Dh encPt encT decT δ_dh hOK w hWin)
    hWin hOK.plain_bound hq32 hnMin hW hFitsDA hAq hARAM hSp hEn
    (Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy.SessRedsRelocCapsAt.ofPhaseSpecs hSp)

/-- Variant of `dynSessionChainTight_of_phaseSpecs` consuming `SessionRedsPhaseSpecs` at
`nAns_sess := sessionGameAnsBound ℓ qep 0` (`= sessionAnsSlack ℓ qep`). -/
theorem dynSessionChainTight_of_phaseSpecs_zero {ℓ : ℕ}
    (hop2PrgF : Hop2PrgParamFn ℓ Pt := defaultHop2PrgF ℓ Pt)
    (hop2PrfF : Hop2PrfParamFn ℓ Pt := defaultHop2PrfF ℓ Pt)
    (xSFig8 : ℕ → ℕ → ℕ := dynFig8XS ℓ)
    (hGuard : TightPrimCapGuardHyp ℓ Pt)
    (hPhaseSpecsZero :
      TightPhaseSpecsAtHyp ℓ Pt hop2PrgF hop2PrfF xSFig8 (fun qep _ => sessionGameAnsBound ℓ qep 0))
    (hEntrySpecs : TightEntrySpecsHyp ℓ Pt hop2PrgF hop2PrfF xSFig8) :
    DynSessionChainTightInLeafClasses (2 ^ 60) ℓ hop2PrgF hop2PrfF xSFig8 :=
  dynSessionChainTight_of_phaseSpecs hop2PrgF hop2PrfF xSFig8 hGuard
    (fun hLawPt hPtF C K Dh encPt encT decT δ_dh hOK qep q hq32 w n T_A hWin hnMin hW =>
      sessionRedsPhaseSpecs_of_gameAnsBound_zero n
        (hPhaseSpecsZero hLawPt hPtF C K Dh encPt encT decT δ_dh hOK qep q hq32 w n T_A hWin
          hnMin hW))
    hEntrySpecs

/-- **Direct `#61 SESS-CHAIN-1` (`SessionSecureAbstract ℓ`) Closer on `dynSessionRAMFamilyTight`
from exposed `DynSessionChainTightInLeafClasses` (`sessionSecureAbstract_of_tightLink_and_dynChain`):**
bypasses non-exposed `AbstractBridge.SessionChainInLeafClasses` and combines `SessionRAMLinkWAbs`
on `dynSessionRAMFamilyTight` with `DynSessionChainTightInLeafClasses` via
`dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt`. -/
theorem sessionSecureAbstract_of_tightLink_and_dynChain {ℓ : ℕ}
    (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
    (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ)
    (hop2PrgF : Hop2PrgParamFn ℓ Pt := defaultHop2PrgF ℓ Pt)
    (hop2PrfF : Hop2PrfParamFn ℓ Pt := defaultHop2PrfF ℓ Pt)
    (xSFig8 : ℕ → ℕ → ℕ := dynFig8XS ℓ)
    (hLink :
      ℓ < 10 ^ 6 → LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w), sessionWireMin ≤ n →
        SessionRAMLinkWAbs ℓ w n (WF w n)
          (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n
            (hop2PrgF w n hWin) (hop2PrfF w n hWin) (xSFig8 n)) (Kc w n) ∧
        (∀ C qep q, slotMultiWireAnsFit ℓ (WF w n C qep q).slot) ∧
        (∀ C qep q X, (Kc w n C qep q).slot X →
          ∃ X₀, AdvEqW (WF w n C qep q).slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀))
    (hDyn : ℓ < 10 ^ 6 → DynSessionChainTightInLeafClasses (2 ^ 60) ℓ hop2PrgF hop2PrfF xSFig8) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 60) ℓ := by
  intro hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh δ_spqr hOK hSpqr qep q hq32
    w n T_A D_A _nIO hWin hnMin hW hFitsDA A hAq hHC hARAM
  have hℓ : ℓ < 10 ^ 6 := hOK.plain_bound
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk512, hk⟩ := hPtFixed; exact fun p => (hk p).le.trans hk512
  obtain ⟨hL, hSlotWF, hKcSlot⟩ := hLink hℓ hLaw hPtFixed w n hWin hnMin
  have hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n :=
    ramWidthOK_sessionRAMTimeMax_of_timeH hW
  have hAfit := allGameQueriesFit_of_gameAdvRAMWithinAt hARAM
  let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
  let R₀ := dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n
    (hop2PrgF w n hWin) (hop2PrfF w n hWin) (xSFig8 n) C K idA idB Dh encPt encT decT 0 qep q
  have hInjEncT : Function.Injective encT := fun a b hab =>
    Option.some.inj ((hOK.dec_enc a).symm.trans (hab ▸ hOK.dec_enc b))
  have hBias := session_bias_le_GMW_of_agreeW_honestCoins ℓ n C K Dh encPt encT decT
    hOK.encaps1_total hOK.sym_roundtrip hOK.plain_bound hOK.dh_commutes hOK.x25519_realizes
    hOK.dec_enc hOK.enc_ne_dummy hOK.dh_zero hOK.dh_ker_uniform qep q hq32 δ_dh δ_spqr
    hOK.dh_base_coll hSpqr (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A)
    (fun _ _ => hAq) (fun _ _ => hHC) (WF w n C qep q) (hSlotWF C qep q) (Kc w n C qep q)
    (hKcSlot C qep q) (fun _ => R₀.toMaps P_args w q qep)
    (fun _ _ => hL.congr C K idA idB Dh encPt encT decT qep q hℓ hq32 hWRAM)
    (fun _ _ => hL.agree C K idA idB Dh encPt encT decT qep q hInjEncT hℓ hq32 hWRAM)
    (fun _ _ => hL.pres C K idA idB Dh encPt encT decT qep q hℓ hq32 hWRAM)
    (hL.refuse C qep q) (fun _ _ => hL.adv C qep q A hAq hAfit)
  simp only [pure_bind] at hBias
  have hPure0 := hDyn hℓ hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh hOK qep q hq32
    w n T_A D_A hWin hnMin hW hFitsDA A hAq hARAM
  let sP : SessPrimBundle ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
  let T_H := sessionTimeH ℓ qep q T_A n
  let D_H := sessionDescH (2 ^ 60) D_A
  let cPrim := sessionPrimCap ℓ qep q
  have hMapsEq := dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt hWin.1 n C K idA idB Dh
    encPt encT decT 0 qep q (hop2PrgF w n hWin) (hop2PrfF w n hWin) (xSFig8 n)
  have hPure : SessMapsPurePreds idA idB qep q s
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q cPrim) (R₀.toMaps P_args w q qep) A := by
    rw [show R₀.toMaps P_args w q qep = _ from hMapsEq]; exact hPure0
  have hCollapse := sessionAdvantageMixAvgGMW_toMaps_pure_le C Dh encPt encT R₀ P_args w qep q
    δ_dh idA idB s A (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q cPrim)
    (toScalarVals (evalSessInSecs ℓ Pt sP qep q w T_H D_H cPrim)) hPure
    (sessLeafPredsBounded_evalSessInSecs_eqOn ℓ Pt hPtLe sP qep q w T_H D_H cPrim)
  rw [sessionBoundScalar_eq_sessionAbstractBound] at hCollapse
  exact hBias.trans (add_le_add hCollapse le_rfl)

end TightL2Theorems

end TightL2Chain


/-! ## §3. `#67 COMP-SESS-1` Tight Prefix Chain (`SessionPrefixChainInLeafClasses` & `hSessFam`) Closers -/

section TightPrefixChain

/-- Shared prefix-within predicate signature unifying `PrefixSessMPrimRAMWithin` and
`PrefixSessMPrimRAMWithinSlack`. -/
@[expose, reducible] def PrefixWithinPred (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :=
  ModelPrimBundle ℓ Pt → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    {St : Type} → ProbComp (PrefixCtx × St) → (PrefixCtx × St → SessAdv ℓ) → Prop

/-- Shared prefix-model universal quantifier over `(P, C, K, Dh, encPt, encT, decT, qep, q, qInst, w, n, ...)`
used by both `PrefixDynMapsTightHyp` and `PrefixEnvTightHyp`. -/
abbrev PrefixModelCtx {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ)
    (PrefWithin : PrefixWithinPred Pt ℓ)
    (K_out : Primitives → Crypto → MlKem → DHFun (BitVec 256) Pt →
      (Pt → Bytes) → (Pt → PublicKey) → (PublicKey → Option Pt) →
      ℕ → ℕ → ℕ → (w : ℕ) → ℕ → ℕ → ℕ → ℕ → RAMWordWindow w →
      (St : Type) → ProbComp (PrefixCtx × St) → (PrefixCtx × St → SessAdv ℓ) → Prop) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P → SpqrOutBounded P →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n T_ki D_B c_pref : ℕ),
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    ∀ (hWin : RAMWordWindow w), sessionWireMin ≤ n →
    RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO → Fits w D_B →
    ∀ {St : Type} (oa_ram : ProbComp (PrefixCtx × St)) (A_sm_ram : PrefixCtx × St → SessAdv ℓ),
      PrefWithin ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ w nIO nAns T_ki D_B q c_pref oa_ram A_sm_ram →
      K_out P C K Dh encPt encT decT qep q qInst w n T_ki D_B c_pref hWin St oa_ram A_sm_ram

section TightPrefixDecls

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

/-- Shared `hDyn` hypothesis shape for tight `#67` prefix chain closers (both standard and Slack). -/
abbrev PrefixDynMapsTightHyp (D_sess ℓ : ℕ)
    (PrefWithin : PrefixWithinPred Pt ℓ)
    (hop2PrgF : Hop2PrgParamFn ℓ Pt) (hop2PrfF : Hop2PrfParamFn ℓ Pt)
    (xSFig8 : ℕ → ℕ → ℕ) : Prop :=
  PrefixModelCtx ℓ PrefWithin fun P C K Dh encPt encT decT qep q qInst w n T_ki D_B c_pref hWin
      _St oa_ram A_sm_ram =>
    let nIO := sessionIOBound ℓ qep n
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let T_H := sessionTimeH ℓ qep qInst T_ki n
    let D_H := sessionDescH D_sess D_B
    let c_H := c_pref + sessionPrimCap ℓ qep qInst
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w
      (pos_of_ramWordWindow hWin) nIO qep q
      (hop2PrgF w nIO hWin C K Dh encPt encT decT 0 qep q)
      (hop2PrfF w nIO hWin C K Dh encPt encT decT 0 qep q) (xSFig8 nIO q)
    SessMixMapsPurePreds oa_ram (fun o => o.1.1) (fun o => o.1.2.1) qep q (fun o => o.1.2.2)
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T_H D_H q c_H)
      (fun o => dynSessionMapsAt P_args w q qep o.1.1 o.1.2.1 R_dyn) A_sm_ram ∧
    ∃ (WF : Crypto → ℕ → ℕ → WFits Pt ℓ) (Kc : Crypto → ℕ → ℕ → Classes Pt ℓ),
      SessionRAMLinkWAbs ℓ w nIO WF
        (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) nIO
          (hop2PrgF w nIO hWin) (hop2PrfF w nIO hWin) (xSFig8 nIO)) Kc ∧
      slotMultiWireAnsFit ℓ (WF C qep q).slot ∧
      ∀ X, (Kc C qep q).slot X →
        ∃ X₀, AdvEqW (WF C qep q).slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ nIO) X₀

private theorem dynSessionRAMFamilyTight_toMaps_fun_eq {ℓ w nIO qep q : ℕ}
    (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hop2PrgF : Hop2PrgParamFn ℓ Pt) (hop2PrfF : Hop2PrfParamFn ℓ Pt) (xSFig8 : ℕ → ℕ → ℕ)
    {St : Type} :
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    (fun o : PrefixCtx × St =>
      ((dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) nIO
          (hop2PrgF w nIO hWin) (hop2PrfF w nIO hWin) (xSFig8 nIO))
        C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep q).toMaps P_args w q qep) =
    (fun o : PrefixCtx × St =>
      dynSessionMapsAt P_args w q qep o.1.1 o.1.2.1
        (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
          nIO qep q (hop2PrgF w nIO hWin C K Dh encPt encT decT 0 qep q)
          (hop2PrfF w nIO hWin C K Dh encPt encT decT 0 qep q) (xSFig8 nIO q))) := by
  funext o
  exact dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt hWin.1 nIO
    C K o.1.1 o.1.2.1 Dh encPt encT decT 0 qep q
    (hop2PrgF w nIO hWin) (hop2PrfF w nIO hWin) (xSFig8 nIO)

/-- Shared `SessionPrefixChainInLeafClasses*` closer on `dynSessionRAMFamilyTight`. -/
theorem sessionPrefixChainInLeafClasses_tight_of_dynMaps (D_sess ℓ : ℕ)
    (hop2PrgF : Hop2PrgParamFn ℓ Pt := defaultHop2PrgF ℓ Pt)
    (hop2PrfF : Hop2PrfParamFn ℓ Pt := defaultHop2PrfF ℓ Pt)
    (xSFig8 : ℕ → ℕ → ℕ := dynFig8XS ℓ)
    (hDyn : PrefixDynMapsTightHyp D_sess ℓ (PrefixSessMPrimRAMWithin ℓ) hop2PrgF hop2PrfF xSFig8) :
    SessionPrefixChainInLeafClasses D_sess ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n
        (hop2PrgF w n hWin) (hop2PrfF w n hWin) (xSFig8 n)) := by
  intro hLaw hPtF P C K Dh encPt encT decT δ_dh hP hSpqr hOK qep q qInst hqI hq32
    w n T_ki D_B c_p _ _ hWin hnM hW hFD _ oa A hPr _ _ _ _ _
  rw [dynSessionRAMFamilyTight_toMaps_fun_eq hWin C K Dh encPt encT decT hop2PrgF hop2PrfF xSFig8]
  exact hDyn hLaw hPtF P C K Dh encPt encT decT δ_dh hP hSpqr hOK qep q qInst hqI hq32
    w n T_ki D_B c_p hWin hnM hW hFD oa A hPr

/-- Slack-aware counterpart of `sessionPrefixChainInLeafClasses_tight_of_dynMaps`. -/
theorem sessionPrefixChainInLeafClassesSlack_tight_of_dynMaps (D_sess ℓ : ℕ)
    (hop2PrgF : Hop2PrgParamFn ℓ Pt := defaultHop2PrgF ℓ Pt)
    (hop2PrfF : Hop2PrfParamFn ℓ Pt := defaultHop2PrfF ℓ Pt)
    (xSFig8 : ℕ → ℕ → ℕ := dynFig8XS ℓ)
    (hDyn : PrefixDynMapsTightHyp D_sess ℓ (PrefixSessMPrimRAMWithinSlack ℓ) hop2PrgF hop2PrfF xSFig8) :
    SessionPrefixChainInLeafClassesSlack D_sess ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n
        (hop2PrgF w n hWin) (hop2PrfF w n hWin) (xSFig8 n)) := by
  intro hLaw hPtF P C K Dh encPt encT decT δ_dh hP hSpqr hOK qep q qInst hqI hq32
    w n T_ki D_B c_p _ _ hWin hnM hW hFD _ oa A hPr _ _ _ _ _
  rw [dynSessionRAMFamilyTight_toMaps_fun_eq hWin C K Dh encPt encT decT hop2PrgF hop2PrfF xSFig8]
  exact hDyn hLaw hPtF P C K Dh encPt encT decT δ_dh hP hSpqr hOK qep q qInst hqI hq32
    w n T_ki D_B c_p hWin hnM hW hFD oa A hPr

/-- Packaged `SessionChainEnv` witness over an arbitrary ambient primitive spec `S₀` (typically
`MPrimGA ℓ Pt` in `#67`), avoiding raw existential `Type` binders for downstream callers. -/
structure PrefixSessionChainEnvPkg {ℓ : ℕ} (P_args : SessPrimArgs ℓ Pt)
    (w n qep q qInst T_ki D_B c_pref n_red nAns_sess : ℕ) {Y : Type}
    (oa_ext : ProbComp Y) (idA_ext idB_ext : Y → IdentityKey) (s_ext : Y → BitVec 256)
    (A_ext : Y → SessAdv ℓ) (P_leaf : SessLeafPreds Pt ℓ)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) where
  {ι₀ Ctx : Type}
  S₀ : OracleSpec.{0, 0} ι₀
  [domCodec : BitCodec S₀.Domain]
  [pairCodec : BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  bS₀ : S₀.Domain → ℕ
  ambImpl : QueryImpl S₀ ProbComp
  c_exec : ℕ
  r_A : ℕ
  env :
    @SessionChainEnv ℓ Pt _ _ _ _ _ ι₀ Ctx Y S₀ domCodec pairCodec bS₀ P_args ambImpl
      w n qep q qInst T_ki D_B c_exec c_pref n_red nAns_sess r_A
      oa_ext idA_ext idB_ext s_ext A_ext P_leaf bPrim
  hAnsEq : env.ansSess = fun _ => nAns_sess

/-- Shared `hEnv` hypothesis shape for tight `#67` prefix chain closers (both standard and Slack). -/
abbrev PrefixEnvTightHyp (ℓ : ℕ) (PrefWithin : PrefixWithinPred Pt ℓ)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) : Prop :=
  PrefixModelCtx ℓ PrefWithin fun P C K Dh encPt encT decT qep q qInst w n T_ki D_B c_pref _
      _St oa_ram A_sm_ram =>
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let T_H := sessionTimeH ℓ qep qInst T_ki n
    let D_H := sessionDescH (2 ^ 60) D_B
    let c_H := c_pref + sessionPrimCap ℓ qep qInst
    Nonempty (PrefixSessionChainEnvPkg P_args w n qep q qInst T_ki D_B c_pref nIO nAns
      oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_ram
      (sessMPrimLeafPredsEqOn ℓ Pt MP w T_H D_H q c_H) bPrim)

/-- Shared `hPhaseSpecsZero` hypothesis shape for tight `#67` prefix chain closers. -/
abbrev PrefixPhaseSpecsZeroTightHyp (ℓ : ℕ)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) : Prop :=
  SessGroupCtx ℓ Pt fun C K Dh encPt encT decT _ _ =>
    ∀ (qep q qInst : ℕ), q ≤ qInst → 2 * (q + 1) + 25002 < 2 ^ 32 →
    ∀ (w n T_ki : ℕ) (hWin : RAMWordWindow w),
      let nIO := sessionIOBound ℓ qep n
      sessionWireMin ≤ n → RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) nIO →
      SessionRedsPhaseSpecs ℓ Pt w nIO qep q (SessPrimArgs.mk C K Dh encPt encT decT 0).impl
        (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin)
          nIO qep q)
        (sessionGameAnsBound ℓ qep 0) bPrim

private theorem prefixDynMapsTightHyp_of_env_and_phaseSpecs {ℓ : ℕ}
    (PrefWithin : PrefixWithinPred Pt ℓ) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hEnv : PrefixEnvTightHyp ℓ PrefWithin bPrim)
    (hPhaseSpecsZero : PrefixPhaseSpecsZeroTightHyp ℓ bPrim) :
    PrefixDynMapsTightHyp (2 ^ 60) ℓ PrefWithin
      (defaultHop2PrgF ℓ Pt) (defaultHop2PrfF ℓ Pt) (dynFig8XS ℓ) := by
  intro hLaw hPtF P C K Dh encPt encT decT δ_dh hP hSpqr hOK qep q qInst hqInst hq32
    w n T_ki D_B c_pref nAns nIO hWin hnMin hW hFitD St oa_ram A_sm_ram hPref
    _nIO' MP P_args T_H D_H c_H R_dyn
  obtain ⟨pkg⟩ := hEnv hLaw hPtF P C K Dh encPt encT decT δ_dh hP hSpqr hOK qep q qInst hqInst hq32
    w n T_ki D_B c_pref hWin hnMin hW hFitD oa_ram A_sm_ram hPref
  have hSpecs : SessionRedsPhaseSpecs ℓ Pt w nIO qep q P_args.impl R_dyn nAns bPrim := by
    dsimp only [nAns, nIO, P_args, R_dyn]
    exact sessionRedsPhaseSpecs_of_gameAnsBound_zero n
      (hPhaseSpecsZero hLaw hPtF C K Dh encPt encT decT δ_dh hOK qep q qInst hqInst hq32
        w n T_ki hWin hnMin hW)
  refine ⟨@sessMixMapsPurePreds_of_phaseSpecs ℓ Pt _ _ _ _ _ pkg.ι₀ pkg.Ctx (PrefixCtx × St)
    pkg.S₀ pkg.domCodec pkg.pairCodec pkg.bS₀ P_args pkg.ambImpl
    w n qep q qInst T_ki D_B pkg.c_exec c_pref nIO nAns pkg.r_A
    oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2) A_sm_ram
    (sessMPrimLeafPredsEqOn ℓ Pt MP w T_H D_H q c_H) bPrim pkg.env R_dyn hSpecs pkg.hAnsEq, ?_⟩
  have hnMinIO : sessionWireMin ≤ nIO :=
    hnMin.trans (by dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound; omega)
  obtain ⟨WF, Kc, hL, hSlotWF, hKcSlot⟩ :=
    exists_tightSessionRAMLinkWAbs_slotProps hOK.plain_bound hLaw hPtF hWin hnMinIO
  exact ⟨WF, Kc, hL, hSlotWF C qep q, hKcSlot C qep q⟩

/-- **Master `#67` `SessionPrefixChainInLeafClasses` Closer on `dynSessionRAMFamilyTight`
(`sessionPrefixChainInLeafClasses_tight_of_env_and_phaseSpecs`):**
combines any `PrefixSessMPrimRAMWithin → SessionChainEnv` builder (at
`n_red = sessionIOBound ℓ qep n`, `nAns_sess = sessionGameAnsBound ℓ qep n`) with
`SessionRedsPhaseSpecs` on `dynSessionRAMRedsTight` at `n_red = sessionIOBound ℓ qep n` and
`nAns_sess = sessionGameAnsBound ℓ qep 0` (`= sessionAnsSlack ℓ qep`). -/
theorem sessionPrefixChainInLeafClasses_tight_of_env_and_phaseSpecs {ℓ : ℕ}
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hEnv : PrefixEnvTightHyp ℓ (PrefixSessMPrimRAMWithin ℓ) bPrim)
    (hPhaseSpecsZero : PrefixPhaseSpecsZeroTightHyp ℓ bPrim) :
    SessionPrefixChainInLeafClasses (2 ^ 60) ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainInLeafClasses_tight_of_dynMaps (2 ^ 60) ℓ
    (hDyn := prefixDynMapsTightHyp_of_env_and_phaseSpecs
      (PrefixSessMPrimRAMWithin ℓ) bPrim hEnv hPhaseSpecsZero)

/-- Slack-aware variant of `sessionPrefixChainInLeafClasses_tight_of_env_and_phaseSpecs` for
`BankedPrefixLink.SessionPrefixChainInLeafClassesSlack`. -/
theorem sessionPrefixChainInLeafClassesSlack_tight_of_env_and_phaseSpecs {ℓ : ℕ}
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hEnv : PrefixEnvTightHyp ℓ (PrefixSessMPrimRAMWithinSlack ℓ) bPrim)
    (hPhaseSpecsZero : PrefixPhaseSpecsZeroTightHyp ℓ bPrim) :
    SessionPrefixChainInLeafClassesSlack (2 ^ 60) ℓ
      (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) :=
  sessionPrefixChainInLeafClassesSlack_tight_of_dynMaps (2 ^ 60) ℓ
    (hDyn := prefixDynMapsTightHyp_of_env_and_phaseSpecs
      (PrefixSessMPrimRAMWithinSlack ℓ) bPrim hEnv hPhaseSpecsZero)

end TightPrefixDecls

end TightPrefixChain

end Computational.Proofs.WordRAM.Session.BankedSessionChainTight
