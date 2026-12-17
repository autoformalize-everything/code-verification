/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK  -- proof-setup: allow-public-import BaseSampBounds and RouterMacroCerts types appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstOK appears in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSessOK  -- proof-setup: allow-public-import SubstOK appears in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge  -- proof-setup: allow-public-import SlotHybCallOK appears in exported signatures
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.AutoSessRestRouter
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.LiftReTabledSOK

/-!
# SR-10 Router Step Regime Functor — Part A (`EncDec`, `Receive`, `Cr`/`Cs`/`Tr`/`Ch`)

**Not trusted.** Compact unified certificates for `hybSampIdeal`, `encIdxBody`,
`decIdxBody`, `receiveBody`, and 1-stage `real`/`slot` `Cr`/`Cs`/`Tr`/`Ch` steps,
parameterized over `AutoSessRestHybJudge.HybJudge` and shared `KCtx`/`KQCtx` bundles.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Costed (bt fsSig fsStateSampleSort)
open CryptoGames.FSAEAD.Thm5.Costed (aeadDecE aeadEncE challengeBody corruptSenderBody
  decIdxBody encIdxBody genUpToBody hsB hsChalls hsCorrAt hsCorrKey hsEnded hsInTransit
  hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped hsTy hsWin mkHS orE
  prependNewSkippedBody receiveBody skippedContainsE skippedRemoveE stTy transmitBody
  withSkippedE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.OTCCA.Costed (OtccaTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (BV256 Comp Env Expr Iface OTCCATag Ops PlainT Sig Ty UniformSamplerTag
  Var atomicFig8Ops atomicSessionOps atomicSig coinOnlyBaseIface fig8PubAdT fsRecvStT
  fsSendStT fsaeadHeaderIface lctT slotAdT slotOtccaTargetIface unifSamplers wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsA

open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy multiMacroBundle
  prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compWkTop1 compilePureComp
  compilePureExpr mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadRDecExpr aeadREncExpr chainGenExpr
  clampedProtoSignalCodec eqPlainExpr sampleIdealComp)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envSwapFst2 evalEnvMap
  exprWk1 hybSessStTy liftBaseSamp liftEnvFst liftFsCoinComp liftFsExpr liftFsSlotComp
  liftSlotHybStep realChStep realCrStep realCsStep realTrStep renId1 renSwap2
  saltSlotStAtomTy slotChStep slotCrStep slotCsStep slotOtccaImpl slotSessStTy slotTrStep
  substQueryComp)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge (HybExprOK HybJudge
  RealHybOK SlotHybCallOK SlotHybOK realHybIface realHybJudge slotHybCallOK_of_real
  slotHybIface slotHybJudge)
open Computational.Proofs.WordRAM.Session.AutoSessRestRouter (SessOK.liftReE_substWire
  substOK_of_real_coinComp)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_bind)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_renameM)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget HybSessInv
  RouterHooks SaltSlotInv SlotSessInv SessOK.liftRe_renId1 fig8PubAdShp
  le_maxWNat_of_fits maxWNat slotAdShp wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (AeadKDecSessOK
  HybHsAtomTy SessOK.liftRe_ret_pure SessOK.shieldB ShieldLe aeadRDecExpr_of_kd_sessOK
  aeadRDecOfKdBudget exprFitsW_of_pureBoundE slotOtccaAsymBudget slotOtccaAsymDomSat
  slotOtccaImpl_asym_sessOK_le slotOtccaImpl_of_kd_sessOK_le slotOtccaOfKdBudget)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen (HybSessInv.mono HybSrcOps
  HybSrcTy KcSlotInv SessOK.liftCallC_real SubstOK.liftCallC_slot
  corruptSenderBody_real_sessOK_le env_cons_eta genUpToBody_real_sessOK_le genUpToBudget
  hybSessInv_of_withKc kcSlotInv_of_hybSessInv multiMacroBundle_noMLoops
  prependNewSkippedBody_real_sessOK pureBoundE_liftFsExpr_compilePureExpr senderKeyBudget)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst (aeadREncBudget
  aeadREncExpr_sessOK_le comp_renameM_comp_eq compilePureExpr_multi_eq_prgZero envTopFst
  liftFsCoinComp_renameM_eq liftFsSlotComp_renameM_eq noMLoopsB sampleIdealBudget
  sampleIdealComp_sessOK_le substQueryComp_renameM_eq)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftReE_pair
  SubstOK.queryE SubstOK.retE)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (BaseSampBounds
  SessOK.liftPureOp SessOK.liftReE_caseOpt)

section HybMonadicSubroutines

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) w hw0))}
  {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt) w hw0))}

/-! ### 1. Public Budget Definitions (Re-exported by `RouterQuerySessOK`) -/

/-- Closed `0 * capQ` budget for `encIdxBody` on `real` sessions. -/
@[expose] def encIdxRealBudget (capK Bs128 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  sampleIdealBudget (w := w) capK Bs128 opW + aeadREncBudget (idOf := idOf) (w := w) capK opW

/-- Closed `0 * capQ` budget for `encIdxBody` on `slot` sessions. -/
@[expose] def encIdxSlotBudget (capK uMax qR Bs128 Bs256 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  slotOtccaAsymBudget (idOf := idOf) (w := w) capK capK uMax qR Bs128 Bs256 opW .enc +
    sampleIdealBudget (w := w) capK Bs128 opW +
    aeadREncBudget (idOf := idOf) (w := w) capK opW

/-- Closed `Bkd`-parameterized budget for `decIdxBody` on `slot` sessions. -/
@[expose] def decIdxSlotOfKdBudget (capK capQ uMax qR Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  max (slotOtccaOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW .dec)
    (aeadRDecOfKdBudget (w := w) capQ Bkd opW)

/-- Closed `Bkd`-parameterized budget for `receiveBody` on `real` sessions. -/
@[expose] def receiveRealOfKdBudget (capK capQ Bs256 Bkd : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  genUpToBudget (w := w) capK Bs256 opW + aeadRDecOfKdBudget (w := w) capQ Bkd opW

/-- Closed `Bkd`-parameterized budget for `receiveBody` on `slot` sessions. -/
@[expose] def receiveSlotOfKdBudget (capK capQ uMax qR Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  genUpToBudget (w := w) capK Bs256 opW +
    decIdxSlotOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW

/-- Closed `0 * capQ` budget for `realTrStep` / `realChStep`. -/
@[expose] def realTrStepBudget (capK Bs128 Bs256 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  genUpToBudget (w := w) capK Bs256 opW +
    encIdxRealBudget (idOf := idOf) (w := w) capK Bs128 opW

/-- Closed `0 * capQ` budget for `slotTrStep` / `slotChStep`. -/
@[expose] def slotTrStepBudget (capK uMax qR Bs128 Bs256 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  genUpToBudget (w := w) capK Bs256 opW +
    encIdxSlotBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW

/-! ### 2. Shared Context Bundles, Notations, `Env` Eta, & Arithmetic Helpers -/

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "I0" => fsaeadHeaderIface ℓ Pt
local notation "SOF" => SessOK w (aEnc ℓ Pt) Af Wdf
local notation "LRc" => liftReC C K Dh encPt encT decT lam I0 hw0
local notation "LRe" => liftReE C K Dh encPt encT decT lam I0 hw0
local notation "HOps" => HybSrcOps ℓ Pt C encT idOf
local notation "Ae" => lAeadR C clampedProtoSignalCodec ℓ encT idOf
local notation "ChG" => lChainPRG C.F
local notation "M0" => prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
local notation "Mm" => multiMacroBundle (Pt := Pt) C ℓ encT idOf
local notation "SatPl(" K ")" => Sat (aEnc ℓ Pt) PlainT (K + 2, K)
local notation "SatOPl(" K ")" => Sat (aEnc ℓ Pt) (Ty.opt PlainT) (K + 2, K)
local notation "SatAd(" K ")" => Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp K (maxWNat w))
local notation "SatCt(" K ")" => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp K)
local notation "SatLct(" K ")" => Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp K)
local notation "SatBV(" K ")" => Sat (aEnc ℓ Pt) BV256 (K + 2, K)
local notation "HInv(" K ", " u ")" => HybSessInv K u (maxWNat w)
local notation "SInv(" K ", " u ")" => SlotSessInv K u (maxWNat w)

abbrev tblSaltInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (K u maxW : ℕ)
    (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) : Prop :=
  ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) K u maxW (tbl idx)

local notation "TInv(" K ", " u ")" => tblSaltInv (ℓ := ℓ) (Pt := Pt) K u (maxWNat w)

/-- Shared single-cap router soundness bundle (internal to StepsA/StepsB). -/
structure KCtx (capK uMax qR j Bbool Bs128 Bs256 : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : Prop where
  hBK : FsMultiRouterBudget w capK uMax ℓ qR j
  hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf
  hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256

/-- Shared asymmetric `(capK, capQ, Bkd)` router soundness bundle (internal to StepsA/StepsB). -/
structure KQCtx (capK capQ uMax qR j Bbool Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : Prop
    extends KCtx (Af := Af) (Wdf := Wdf) capK uMax qR j Bbool Bs128 Bs256 opW where
  hKQ : capK ≤ capQ
  hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j
  hHQ : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) capQ (maxWNat w) opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf
  hKd : AeadKDecSessOK idOf I0 hw0 Af Wdf capK capQ Bkd

/-- Common arithmetic `Fits` bounds derived once from `FsMultiRouterBudget` and `u ≤ uMax`. -/
structure BudgetFits (w u uMax qR : ℕ) : Prop where
  h1w : Fits w 1
  h2w : Fits w 2
  hMfj : Fits w maxForwardJumps
  hLim : Fits w ((u + 1) * (maxForwardJumps + 1))
  hLim1 : Fits w ((u + 1) * (maxForwardJumps + 1) + 1)
  hU1 : Fits w (u + 1)
  hUMax : uMax ≤ maxWNat w
  hMfj2 : u * (maxForwardJumps + 1) + maxForwardJumps + 2 < 2 ^ w

theorem budgetFits_of_router {capK u uMax qR j : ℕ}
    (hu : u ≤ uMax) (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) :
    BudgetFits w u uMax qR := by
  have hNat : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 _) hBK.fits_qSim)
  have h2w : Fits w 2 :=
    lt_of_le_of_lt (by decide : 2 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 _) hBK.fits_qSim)
  have hMfj : Fits w maxForwardJumps := by
    have : maxForwardJumps + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) :=
      Nat.le_mul_of_pos_left (maxForwardJumps + 1) (Nat.succ_pos uMax)
    show maxForwardJumps < 2 ^ w; omega
  have hLimLe := Nat.mul_le_mul_right (maxForwardJumps + 1) (Nat.add_le_add_right hu 1)
  have hLim : Fits w ((u + 1) * (maxForwardJumps + 1)) := by
    show (u + 1) * (maxForwardJumps + 1) < 2 ^ w; omega
  have hLim1 : Fits w ((u + 1) * (maxForwardJumps + 1) + 1) := by
    show (u + 1) * (maxForwardJumps + 1) + 1 < 2 ^ w; omega
  have hU1 : Fits w (u + 1) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hLim
  have hUMax : uMax ≤ maxWNat w := by
    unfold maxWNat
    have : uMax + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) :=
      Nat.le_mul_of_pos_right (uMax + 1) (Nat.succ_pos maxForwardJumps)
    omega
  have hMfj2 : u * (maxForwardJumps + 1) + maxForwardJumps + 2 < 2 ^ w := by
    have h1 := Nat.mul_le_mul_right (maxForwardJumps + 1) hu
    have h2 : uMax * (maxForwardJumps + 1) + maxForwardJumps + 2 ≤
        (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 := by rw [Nat.succ_mul]; omega
    exact lt_of_le_of_lt (by omega) hNat
  exact ⟨h1w, h2w, hMfj, hLim, hLim1, hU1, hUMax, hMfj2⟩

theorem env1_eta {S : Sig} {a : Ty S} (ρ : Env [a]) : ρ = .cons (envHd ρ) .nil := by
  cases ρ with | cons _ r => cases r; rfl

theorem env2_eta {S : Sig} {a b : Ty S} (ρ : Env [a, b]) :
    ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ)) .nil) := by
  cases ρ with | cons _ r => cases r with | cons _ r2 => cases r2; rfl

theorem env3_eta {S : Sig} {a b c : Ty S} (ρ : Env [a, b, c]) :
    ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ)) (.cons (envHd (envTl (envTl ρ))) .nil)) := by
  cases ρ with | cons _ r => cases r with | cons _ r2 => cases r2 with | cons _ r3 => cases r3; rfl

theorem env4_eta {S : Sig} {a b c d : Ty S} (ρ : Env [a, b, c, d]) :
    ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ))
      (.cons (envHd (envTl (envTl ρ))) (.cons (envHd (envTl (envTl (envTl ρ)))) .nil))) := by
  cases ρ with | cons _ r => cases r with | cons _ r2 =>
  cases r2 with | cons _ r3 => cases r3 with | cons _ r4 => cases r4; rfl

theorem env5_eta {S : Sig} {a b c d e : Ty S} (ρ : Env [a, b, c, d, e]) :
    ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ)) (.cons (envHd (envTl (envTl ρ)))
      (.cons (envHd (envTl (envTl (envTl ρ))))
        (.cons (envHd (envTl (envTl (envTl (envTl ρ))))) .nil)))) := by
  cases ρ with | cons _ r => cases r with | cons _ r2 => cases r2 with | cons _ r3 =>
  cases r3 with | cons _ r4 => cases r4 with | cons _ r5 => cases r5; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hybSessInv_of_withSkipped {K u maxNat : ℕ} {s : (hybSessStTy ℓ Pt).denote}
    {sk : ℕ → Bool} (hs : HybSessInv K u maxNat s)
    (hsk : ∀ idx, sk idx = true → idx ≤ u * (maxForwardJumps + 1)) :
    HybSessInv K u maxNat ((s.1.1, (s.1.2.1, (s.1.2.2.1, (s.1.2.2.2.1, sk)))), s.2) :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hsk, hs.2.2.2.2.2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hybSessInv_of_flags_recvIdx {K v maxNat rIdxNew : ℕ}
    {en' wn' lf' : Bool} {s' : (hybSessStTy ℓ Pt).denote}
    (hs' : HybSessInv K v maxNat s') (hrNew : rIdxNew ≤ v * (maxForwardJumps + 1)) :
    HybSessInv K v maxNat
      ((((s'.1.1.1.1, (s'.1.1.1.2.1, rIdxNew)), (en', (wn', lf'))), s'.1.2), s'.2) :=
  ⟨hs'.1, hs'.2.1, hrNew, hs'.2.2.2⟩

private theorem compWkTop1_eq_renId1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {a t : Ty S} (c : Comp O I [a] t) :
    compWkTop1 (Γ := Γ) c = c.renameM renId1 :=
  (comp_renameM_comp_eq _ (fun ⦃_⦄ v => v) _ (fun _ _ => rfl) c).symm.trans
    (comp_renameM_comp_eq _ (fun ⦃_⦄ v => v) renId1
      (fun _ v => by cases v with | zero => rfl | succ w => cases w) c)

theorem sessOK_of_comp_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → a.denote → Prop} {B : ℕ}
    {c₁ c₂ : Comp FOps (withAtomicSmp I0) Γ a}
    (h : SOF P (LRc c₂) Q B) (hc : c₁ = c₂) : SOF P (LRc c₁) Q B :=
  hc ▸ h

private theorem substOK_of_comp_eq {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a rStTy : Ty (atomicSig ℓ Pt)}
    {qImpl : ∀ (g : OTCCATag), Comp FOps (withAtomicSmp I0)
      [(slotOtccaTargetIface ℓ Pt).dom g, rStTy]
      (.prod ((slotOtccaTargetIface ℓ Pt).cod g) rStTy)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (a.prod rStTy).denote → Prop} {B : ℕ}
    {c₁ c₂ : Comp FOps (slotOtccaTargetIface ℓ Pt) Γ a}
    (h : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr P c₂ Q B)
    (hc : c₁ = c₂) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr P c₁ Q B :=
  hc ▸ h

private theorem slotHyb_ret_pure {qImpl : (g : OTCCATag) → Comp FOps (withAtomicSmp I0)
      [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
      (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt)))}
    {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) u → Expr FOps Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) u), isWireOnly (envMap v) = true)
    {rExpr : Expr FOps Δ (.tbl (saltSlotStAtomTy ℓ Pt))} (hr : isWireOnly rExpr = true)
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {Q : (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) t).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    (a : Expr HOps Γ t) (hpb : RouterQuerySessOKAsym.pureBoundE a = some 0)
    (ha : ∀ ρ s, P ρ s → Q ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr M0 a)).eval ρ) s) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr
      (fun ρ => P (evalEnvMap envMap ρ) (rExpr.eval ρ))
      (.ret (liftFsExpr (compilePureExpr Mm a))) (fun _ xr => Q xr.1 xr.2) 0 := by
  refine SubstOK.retE ?_; rw [compilePureExpr_multi_eq_prgZero]
  let σr : ∀ ⦃u⦄, Var [.tbl (saltSlotStAtomTy ℓ Pt)] u → Expr FOps Δ u | _, .zero => rExpr
  have hσr : ∀ ⦃u⦄ (v : Var [.tbl (saltSlotStAtomTy ℓ Pt)] u), isWireOnly (σr v) = true | _, .zero => hr
  exact (SessOK.liftReE_pair
    (Qa := fun ρ x => x = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr M0 a)).eval (evalEnvMap envMap ρ))
    (Qb := fun ρ y => y = rExpr.eval ρ) _ _
    (SessOK.liftReE_substWire (I := I0) envMap henv
      (SessOK.liftRe_ret_pure (P := fun _ => True)
        (Q := fun ρ x => x = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
          (compilePureExpr M0 a)).eval ρ) _ (pureBoundE_liftFsExpr_compilePureExpr M0 a hpb)
        (Nat.two_pow_pos w) fun _ _ _ => rfl) (fun _ _ => trivial) (fun _ _ _ h => h))
    (SessOK.liftReE_substWire (I := I0) σr hσr
      (SessOK.liftRe_ret_pure (P := fun _ => True) (Q := fun ρ y => y = envHd ρ)
        (.var .zero) rfl (Nat.two_pow_pos w) fun ρ _ _ => by rcases ρ with _ | ⟨_, _ | _⟩; rfl)
      (fun _ _ => trivial) (fun _ _ _ h => h))).conseq
    (fun _ h => h) (fun ρ xr hp hq => by rw [hq.1, hq.2]; exact ha _ _ hp) (Nat.add_zero 0).le

private theorem hybSampIdeal_real_hybOK {Γ : List (HybSrcTy ℓ Pt)} {capK Bideal : ℕ}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → PUnit → Prop}
    (a : Expr HOps Γ (.prod .nat (bt .ad)))
    (hIdeal : SOF (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ))
      (LRc (liftFsCoinComp (sampleIdealComp ℓ Pt C encT
        (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
      (fun _ ct => SatCt(capK) ct) Bideal)
    (ha : SOF (fun ρ => P ρ PUnit.unit) (LRe (liftFsExpr (compilePureExpr M0 a)))
      (fun _ ad => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) ad) 0) :
    RealHybOK (idOf := idOf) Af Wdf P
      (Comp.sample (I := realHybIface ℓ Pt C encT) (Sum.inl (Sum.inr ())) a)
      (fun _ ct _ => SatCt(capK) ct) Bideal := by
  have heq : liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureComp M0 (Comp.sample (I := realHybIface ℓ Pt C encT) (Sum.inl (Sum.inr ())) a)) =
      .bind (.ret (liftFsExpr (compilePureExpr M0 a)))
        ((liftFsCoinComp (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))).renameM renId1) :=
    congrArg (Comp.bind (.ret (liftFsExpr (compilePureExpr M0 a))))
      ((congrArg (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam))
          (compWkTop1_eq_renId1 (Γ := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) _)).trans
        (liftFsCoinComp_renameM_eq (Dh := Dh) (encPt := encPt) (lam := lam)
          (renId1 (Γ := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ)) _))
  exact sessOK_of_comp_eq ((SessOK.liftRe_bind (Qb := fun _ ct => SatCt(capK) ct) ha
    ((SessOK.liftRe_renId1 (Q := fun _ ct => SatCt(capK) ct) hIdeal).conseq
      (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le) heq

private theorem hybSampIdeal_slot_hybOK {qImpl : (g : OTCCATag) → Comp FOps (withAtomicSmp I0)
      [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
      (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt)))}
    {Γ : List (HybSrcTy ℓ Pt)} {capK Bideal : ℕ}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {Pextra : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    (a : Expr HOps Γ (.prod .nat (bt .ad)))
    (hIdeal : SOF (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ))
      (LRc (liftFsCoinComp (sampleIdealComp ℓ Pt C encT
        (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
      (fun _ ct => SatCt(capK) ct) Bideal)
    (ha : ∀ ρ s, P ρ s → Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w))
      ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0 a)).eval ρ) ∧ Pextra s)
    (hpb : RouterQuerySessOKAsym.pureBoundE a = some 0) :
    SlotHybOK (idOf := idOf) Af Wdf qImpl P
      (Comp.sample (I := slotHybIface ℓ Pt C encT) (Sum.inl ()) a)
      (fun _ ct s' => SatCt(capK) ct ∧ Pextra s') Bideal := by
  intro Δ envMap henv rExpr hr
  have heq : liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureComp Mm (Comp.sample (I := slotHybIface ℓ Pt C encT) (Sum.inl ()) a)) =
      .bind (.ret (liftFsExpr (compilePureExpr Mm a)))
        ((liftFsSlotComp (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))).renameM renId1) :=
    congrArg (Comp.bind (.ret (liftFsExpr (compilePureExpr Mm a))))
      ((congrArg (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam))
          (compWkTop1_eq_renId1 (Γ := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) _)).trans
        (liftFsSlotComp_renameM_eq (Dh := Dh) (encPt := encPt) (lam := lam)
          (renId1 (Γ := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ)) _))
  have hRet := slotHyb_ret_pure (K := K) (decT := decT) (hw0 := hw0) (Af := Af) (Wdf := Wdf)
    (idOf := idOf) (qImpl := qImpl) (P := P)
    (Q := fun ad s => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) ad ∧ Pextra s)
    henv hr a hpb ha
  let σ0 : ∀ ⦃u⦄, Var [slotAdT] u → Expr FOps (.prod slotAdT (.tbl (saltSlotStAtomTy ℓ Pt)) :: Δ) u :=
    fun ⦃_⦄ v => liftEnvFst envMap (renId1 v)
  have hσ0 : ∀ ⦃u⦄ (v : Var [slotAdT] u), isWireOnly (σ0 v) = true
    | _, .zero => rfl
  have hSubEq := substQueryComp_renameM_eq (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := withAtomicSmp I0)
    (fun s {_} e => liftBaseSamp s e) qImpl renId1 (liftEnvFst envMap) σ0 (.snd (.var .zero))
    (fun _ _ => rfl) (liftFsSlotComp (sampleIdealComp ℓ Pt C encT
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))) rfl
  have hSub := (substOK_of_real_coinComp (qImpl := qImpl) σ0 hσ0 (.snd (.var .zero)) rfl rfl hIdeal Pextra).conseq
    (P' := fun ρ : Env (.prod slotAdT (.tbl (saltSlotStAtomTy ℓ Pt)) :: Δ) =>
      P (evalEnvMap envMap (envTl ρ)) (rExpr.eval (envTl ρ)) ∧
      (Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).1 ∧ Pextra (envHd ρ).2))
    (fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) (fun _ _ _ h => h) le_rfl
  exact substOK_of_comp_eq ((SubstOK.bind
    (fun _ adr => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) adr.1 ∧ Pextra adr.2)
    hRet (SubstOK.direct (sessOK_of_comp_eq hSub.sessOK hSubEq))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le) heq

private theorem slotHyb_otcca_bind (g : OTCCATag)
    {qImpl : (g : OTCCATag) → Comp FOps (withAtomicSmp I0)
      [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
      (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt)))}
    {Γ : List (HybSrcTy ℓ Pt)} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) u → Expr FOps Δ u}
    {rExpr : Expr FOps Δ (.tbl (saltSlotStAtomTy ℓ Pt))}
    {P' : Env Δ → Prop}
    {DomP : ((slotOtccaTargetIface ℓ Pt).dom g).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {CodQ : ((slotOtccaTargetIface ℓ Pt).cod g).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {Bq : ℕ} {e : Expr FOps (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) ((slotOtccaTargetIface ℓ Pt).dom g)}
    (hRet : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr P' (.ret e) (fun _ xr => DomP xr.1 xr.2) 0)
    (hQImpl : SOF (fun ρ : Env [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)] =>
        DomP (envHd ρ) (envHd (envTl ρ))) (LRc (qImpl g)) (fun _ r => CodQ r.1 r.2) Bq) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr P'
      (.bind (.ret e) (.query g (.var .zero))) (fun _ yr => CodQ yr.1 yr.2) Bq := by
  have hQ := (SubstOK.queryE (I := I0) (enc := aEnc ℓ Pt) (A := Af) (Wd := Wdf)
    (I₁ := slotOtccaTargetIface ℓ Pt) (mapSamp := fun s {_} e => liftBaseSamp s e)
    (qImpl := qImpl) (envMap := liftEnvFst envMap) (rExpr := .snd (.var .zero))
    g (Be := 0) (Bq := Bq) (e := .var .zero) DomP (fun _ _ r => CodQ r.1 r.2)
    (SessOK.liftRe_ret_pure
      (P := fun ρ : Env (.prod ((slotOtccaTargetIface ℓ Pt).dom g) (.tbl (saltSlotStAtomTy ℓ Pt)) :: Δ) =>
        P' (envTl ρ) ∧ DomP (envHd ρ).1 (envHd ρ).2)
      (.pair (.fst (.var .zero)) (.snd (.var .zero))) rfl
      (Nat.two_pow_pos w) fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2)
    hQImpl (fun _ _ _ _ _ _ hy => hy)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  exact (SubstOK.bind (fun _ xr => DomP xr.1 xr.2) hRet hQ).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

private theorem hybOtccaEnc_slot_hybOK
    {qImpl : (g : OTCCATag) → Comp FOps (withAtomicSmp I0)
      [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
      (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt)))}
    {Γ : List (HybSrcTy ℓ Pt)}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {DomP : ((slotOtccaTargetIface ℓ Pt).dom .enc).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {CodQ : ((slotOtccaTargetIface ℓ Pt).cod .enc).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {Bq : ℕ}
    (a : Expr HOps Γ ((slotHybIface ℓ Pt C encT).dom .enc))
    (hQImpl : SOF (fun ρ : Env [(slotOtccaTargetIface ℓ Pt).dom .enc, .tbl (saltSlotStAtomTy ℓ Pt)] =>
        DomP (envHd ρ) (envHd (envTl ρ))) (LRc (qImpl .enc)) (fun _ r => CodQ r.1 r.2) Bq)
    (hpb : RouterQuerySessOKAsym.pureBoundE a = some 0)
    (ha : ∀ ρ s, P ρ s →
      DomP ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0 a)).eval ρ) s) :
    SlotHybOK (idOf := idOf) Af Wdf qImpl P
      (Comp.query (I := slotHybIface ℓ Pt C encT) .enc a) (fun _ y s' => CodQ y s') Bq :=
  fun _ _ henv _ hr =>
    slotHyb_otcca_bind .enc
      (slotHyb_ret_pure (K := K) (decT := decT) (hw0 := hw0) (Af := Af) (Wdf := Wdf)
        (idOf := idOf) (qImpl := qImpl) (P := P) (Q := DomP) henv hr a hpb ha) hQImpl

private theorem hybOtccaDec_slot_hybOK
    {qImpl : (g : OTCCATag) → Comp FOps (withAtomicSmp I0)
      [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
      (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt)))}
    {Γ : List (HybSrcTy ℓ Pt)}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {DomP : ((slotOtccaTargetIface ℓ Pt).dom .dec).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {CodQ : ((slotOtccaTargetIface ℓ Pt).cod .dec).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {Bq : ℕ}
    (a : Expr HOps Γ ((slotHybIface ℓ Pt C encT).dom .dec))
    (hQImpl : SOF (fun ρ : Env [(slotOtccaTargetIface ℓ Pt).dom .dec, .tbl (saltSlotStAtomTy ℓ Pt)] =>
        DomP (envHd ρ) (envHd (envTl ρ))) (LRc (qImpl .dec)) (fun _ r => CodQ r.1 r.2) Bq)
    (hpb : RouterQuerySessOKAsym.pureBoundE a = some 0)
    (ha : ∀ ρ s, P ρ s →
      DomP ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0 a)).eval ρ) s) :
    SlotHybOK (idOf := idOf) Af Wdf qImpl P
      (Comp.query (I := slotHybIface ℓ Pt C encT) .dec a) (fun _ y s' => CodQ y s') Bq :=
  fun _ _ henv _ hr =>
    slotHyb_otcca_bind .dec
      (slotHyb_ret_pure (K := K) (decT := decT) (hw0 := hw0) (Af := Af) (Wdf := Wdf)
        (idOf := idOf) (qImpl := qImpl) (P := P) (Q := DomP) henv hr a hpb ha) hQImpl

/-! ### 3. `encIdxBody` & `decIdxBody` (`real` & `slot`) -/

section
attribute [local irreducible] aeadREncExpr aeadRDecExpr eqPlainExpr chainGenExpr sampleIdealComp
  slotOtccaImpl

private abbrev sIdealR {Γ'} (a : Expr HOps Γ' (.prod .nat (bt .ad))) :
    Comp HOps (realHybIface ℓ Pt C encT) Γ' (bt .ct) :=
  Comp.sample (I := realHybIface ℓ Pt C encT) (Sum.inl (Sum.inr ())) a

private abbrev sIdealS {Γ'} (a : Expr HOps Γ' (.prod .nat (bt .ad))) :
    Comp HOps (slotHybIface ℓ Pt C encT) Γ' (bt .ct) :=
  Comp.sample (I := slotHybIface ℓ Pt C encT) (Sum.inl ()) a

private abbrev sEncS {Γ'} (iam : Expr HOps Γ' (.prod (.prod .nat (bt .ad)) (bt .msg))) :
    Comp HOps (slotHybIface ℓ Pt C encT) Γ' (bt .ct) :=
  .bind (Comp.query (I := slotHybIface ℓ Pt C encT) OtccaTag.enc iam)
    (.caseOpt (.var .zero) (sIdealS (.fst (exprWk1 iam))) (.ret (.var .zero)))

abbrev sDecS {Γ'} (iae : Expr HOps Γ' (.prod (.prod .nat (bt .ad)) (bt .ct))) :
    Comp HOps (slotHybIface ℓ Pt C encT) Γ' (.opt (bt .msg)) :=
  Comp.query (I := slotHybIface ℓ Pt C encT) OtccaTag.dec iae

private theorem encIdxBody_hyb_ok {ι_src : Type} {W_src : OracleSpec.{0, 0} ι_src}
    {I_src : Iface (fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W_src}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      I_src St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {capK mSlot Bideal BsEnc BaeadE : ℕ} (h1w : Fits w 1) (hmSlot1 : Fits w (mSlot + 1))
    (StIn StOut : St → Prop) (hStMono : ∀ s, StIn s → StOut s)
    (sIdeal : ∀ {Γ'}, Expr HOps Γ' (.prod .nat (bt .ad)) → Comp HOps I_src Γ' (bt .ct))
    (sEnc : ∀ {Γ'}, Expr HOps Γ' (.prod (.prod .nat (bt .ad)) (bt .msg)) → Comp HOps I_src Γ' (bt .ct))
    (hIdeal : OK (Γ := [.prod (.prod .nat (.prod (bt .ad) (bt .msg))) hsTy])
      (fun (ρ : Env [.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)]) s =>
        ((envHd ρ).1.1 ≤ maxWNat w ∧ SatAd(capK) (envHd ρ).1.2.1 ∧ SatPl(capK) (envHd ρ).1.2.2 ∧
         (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → SatBV(capK) mk)) ∧ StIn s)
      (sIdeal (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero))))))
      (fun _ ct s' => SatCt(capK) ct ∧ StOut s') Bideal)
    (hSEnc : OK (Γ := [.prod (.prod .nat (.prod (bt .ad) (bt .msg))) hsTy])
      (fun (ρ : Env [.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)]) s =>
        ((envHd ρ).1.1 ≤ maxWNat w ∧ SatAd(capK) (envHd ρ).1.2.1 ∧ SatPl(capK) (envHd ρ).1.2.2 ∧
         (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → SatBV(capK) mk)) ∧ StIn s)
      (sEnc (.pair (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero)))))
        (.snd (.snd (.fst (.var .zero))))))
      (fun _ ct s' => SatCt(capK) ct ∧ StOut s') BsEnc)
    (hAeadE : SOF (fun ρ : Env [.prod BV256 (.prod slotAdT PlainT)] =>
        SatBV(capK) (envHd ρ).1 ∧ Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).2.1 ∧
        SatPl(capK) (envHd ρ).2.2)
      (LRe (liftFsExpr (aeadREncExpr ℓ Pt C encT idOf))) (fun _ ct => SatCt(capK) ct) BaeadE) :
    CallBodyOK (dom := .prod (.prod .nat (.prod (bt .ad) (bt .msg))) hsTy)
      (fun (d : (Ty.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)).denote) s =>
        (d.1.1 ≤ maxWNat w ∧ SatAd(capK) d.1.2.1 ∧ SatPl(capK) d.1.2.2 ∧
         (∀ idx mk, d.2.2.2.1.2 idx = some mk → SatBV(capK) mk)) ∧ StIn s)
      (encIdxBody (Γ := []) Ae ChG 1 1 mSlot sIdeal (some sEnc))
      (fun _ ct s' => SatCt(capK) ct ∧ StOut s') (max Bideal (max BsEnc (max Bideal BaeadE))) := by
  let DomSrc : HybSrcTy ℓ Pt := .prod (.prod .nat (.prod (bt .ad) (bt .msg))) hsTy
  let DomAtom : Ty (atomicSig ℓ Pt) := .prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)
  let aeadArg : Expr HOps [bt .rs, DomSrc] (.prod (bt .rs) (.prod (.prod .nat (bt .ad)) (bt .msg))) :=
    .pair (.var .zero) (.pair (.pair (.fst (.fst (.var (.succ .zero))))
      (.fst (.snd (.fst (.var (.succ .zero)))))) (.snd (.snd (.fst (.var (.succ .zero))))))
  refine J.toCallBodyOK ?_
  refine J.ite_pure _ rfl (Nat.two_pow_pos w) (J.conseq hIdeal (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) le_rfl) ?_
  refine J.ite_noOps _ rfl (fun ρ _ _ _ =>
    ⟨⟨trivial, ⟨lt_of_le_of_lt (Nat.le_succ mSlot) hmSlot1, h1w, hmSlot1⟩⟩,
      exprFitsW_of_pureBoundE _ (pureBoundE_liftFsExpr_compilePureExpr M0 _ rfl) (Nat.two_pow_pos w) ρ⟩)
    (J.conseq hSEnc (fun _ _ h => h.1.1) (fun _ _ _ _ _ h => h) le_rfl) ?_
  refine J.caseOpt_pure _ rfl h1w (J.conseq hIdeal (fun _ _ h => h.1.1.1) (fun _ _ _ _ _ h => h) le_rfl) ?_
  refine J.ret_expr (aeadEncE Ae ChG 1 1 aeadArg)
    (Pe := fun ρ : Env [BV256, DomAtom] =>
      ((envHd (envTl ρ)).1.1 ≤ maxWNat w ∧ SatAd(capK) (envHd (envTl ρ)).1.2.1 ∧
       SatPl(capK) (envHd (envTl ρ)).1.2.2 ∧
       (∀ idx mk, (envHd (envTl ρ)).2.2.2.1.2 idx = some mk → SatBV(capK) mk)) ∧
      (envHd (envTl ρ)).2.2.2.1.2 ((envHd (envTl ρ)).1.1 - 1) = some (envHd ρ))
    (SessOK.liftPureOp M0 (Γ := [bt .rs, DomSrc]) (.inr .enc) aeadArg hAeadE
      (SessOK.liftRe_ret_pure (liftFsExpr (compilePureExpr M0 aeadArg)) rfl (Nat.two_pow_pos w)
        fun ρ hp _ => by have hmk := hp.1.2.2.2 _ _ hp.2; rw [env2_eta ρ]; exact ⟨hmk, ⟨hp.1.1, hp.1.2.1⟩, hp.1.2.2.1⟩)
      (fun _ _ _ _ _ hy => hy) (Nat.zero_add BaeadE).le)
    (fun ρ _ h => ⟨h.1.1.1.1, by rcases ρ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩; exact h.2⟩)
    (fun _ _ _ h hq => ⟨hq, hStMono _ h.1.1.1.2⟩)

private theorem encIdxBody_real_sessOK_le {capK mSlot uMax qR j Bbool Bs128 Bs256 : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (hmSlot1 : Fits w (mSlot + 1)) (ctx : KCtx (Af := Af) (Wdf := Wdf) capK uMax qR j Bbool Bs128 Bs256 opW) :
    ∃ Benc : ℕ, ShieldLe Benc (encIdxRealBudget (idOf := idOf) (w := w) capK Bs128 opW) ∧
      SOF (fun ρ : Env [.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)] =>
          (envHd ρ).1.1 ≤ maxWNat w ∧ SatAd(capK) (envHd ρ).1.2.1 ∧ SatPl(capK) (envHd ρ).1.2.2 ∧
          (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → SatBV(capK) mk))
        (LRc (liftFsCoinComp (compilePureComp M0
          (encIdxBody (Γ := []) Ae ChG 1 1 mSlot (sIdealR (idOf := idOf))
            (some (fun x => sIdealR (idOf := idOf) (.fst x)))))))
        (fun _ ct => SatCt(capK) ct) Benc := by
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 _) ctx.hBK.fits_qSim)
  obtain ⟨Bideal, hBideal_le, hIdeal⟩ := sampleIdealComp_sessOK_le ctx.hBK opW ctx.hHK ctx.hS
  obtain ⟨BaeadE, hBaeadE_le, hAeadE⟩ :=
    aeadREncExpr_sessOK_le (I := I0) (A := Af) (Wd := Wdf) (idOf := idOf) ctx.hBK opW ctx.hHK
  let DomSrc : HybSrcTy ℓ Pt := .prod (.prod .nat (.prod (bt .ad) (bt .msg))) hsTy
  let PDom : Env [.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)] → PUnit → Prop :=
    fun ρ _ => ((envHd ρ).1.1 ≤ maxWNat w ∧ SatAd(capK) (envHd ρ).1.2.1 ∧ SatPl(capK) (envHd ρ).1.2.2 ∧
      (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → SatBV(capK) mk)) ∧ True
  let J := realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf)
  have mkId : ∀ (a : Expr HOps [DomSrc] (.prod .nat (bt .ad))),
      RouterQuerySessOKAsym.pureBoundE a = some 0 →
      (∀ ρ, PDom ρ () → Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w))
        ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0 a)).eval ρ)) →
      RealHybOK (idOf := idOf) (Γ := [DomSrc]) Af Wdf PDom (sIdealR a) (fun _ ct _ => SatCt(capK) ct ∧ True) Bideal :=
    fun a hpb ha => J.conseq (hybSampIdeal_real_hybOK (P := PDom) (Γ := [DomSrc]) a hIdeal
      (SessOK.liftRe_ret_pure _ (pureBoundE_liftFsExpr_compilePureExpr M0 a hpb) (Nat.two_pow_pos w) fun ρ hp _ => ha ρ hp))
      (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h, trivial⟩) le_rfl
  have hBody := encIdxBody_hyb_ok J h1w hmSlot1 (fun _ => True) (fun _ => True) (fun _ h => h)
    sIdealR (fun x => sIdealR (.fst x))
    (mkId _ rfl fun ρ hp => by rw [env1_eta ρ]; exact ⟨hp.1.1, hp.1.2.1⟩)
    (mkId _ rfl fun ρ hp => by rw [env1_eta ρ]; exact ⟨hp.1.1, hp.1.2.1⟩) hAeadE
  exact ⟨Bideal + BaeadE, ⟨Nat.add_le_add hBideal_le hBaeadE_le⟩,
    SessOK.conseq hBody (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h.1) (by omega)⟩

private theorem encIdxBody_slot_substOK_le {capK u mSlot uMax qR j Bbool Bs128 Bs256 : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (nf : Bool) (hu : u ≤ uMax) (hmSlot1 : Fits w (mSlot + 1))
    (ctx : KCtx (Af := Af) (Wdf := Wdf) capK uMax qR j Bbool Bs128 Bs256 opW) :
    ∃ Benc : ℕ, ShieldLe Benc (encIdxSlotBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW) ∧
      SlotHybCallOK (idOf := idOf) Af Wdf
        (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4))
        (dom := .prod (.prod .nat (.prod (bt .ad) (bt .msg))) hsTy)
        (fun (d : (Ty.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)).denote) s =>
          (d.1.1 ≤ maxWNat w ∧ SatAd(capK) d.1.2.1 ∧ SatPl(capK) d.1.2.2 ∧
           (∀ idx mk, d.2.2.2.1.2 idx = some mk → SatBV(capK) mk)) ∧ TInv(capK, u) s)
        (encIdxBody (Γ := []) Ae ChG 1 1 mSlot (sIdealS (idOf := idOf)) (some (sEncS (idOf := idOf))))
        (fun _ ct s' => SatCt(capK) ct ∧ TInv(capK, u + 1) s') Benc := by
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 _) ctx.hBK.fits_qSim)
  obtain ⟨Botcca, hBotcca_le, hOtcca⟩ := slotOtccaImpl_asym_sessOK_le
    (idOf := idOf) (capK := capK) (capQ := capK) le_rfl ctx.hBK ctx.hBK opW ctx.hHK ctx.hHK ctx.hS
  obtain ⟨Bideal, hBideal_le, hIdeal⟩ := sampleIdealComp_sessOK_le ctx.hBK opW ctx.hHK ctx.hS
  obtain ⟨BaeadE, hBaeadE_le, hAeadE⟩ :=
    aeadREncExpr_sessOK_le (I := I0) (A := Af) (Wd := Wdf) (idOf := idOf) ctx.hBK opW ctx.hHK
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  let J := slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl
  let DomSrc : HybSrcTy ℓ Pt := .prod (.prod .nat (.prod (bt .ad) (bt .msg))) hsTy
  let PDom : Env [.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)] →
      (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop := fun ρ s =>
    ((envHd ρ).1.1 ≤ maxWNat w ∧ SatAd(capK) (envHd ρ).1.2.1 ∧ SatPl(capK) (envHd ρ).1.2.2 ∧
     (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → SatBV(capK) mk)) ∧ TInv(capK, u) s
  have hIdS := hybSampIdeal_slot_hybOK (idOf := idOf) (qImpl := qImpl) (Γ := [DomSrc]) (P := PDom)
    (Pextra := TInv(capK, u + 1)) (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero))))) hIdeal
    (fun ρ s hp => by rw [env1_eta ρ]; exact ⟨⟨hp.1.1, hp.1.2.1⟩, fun idx => (hp.2 idx).mono le_rfl (Nat.le_succ u) le_rfl⟩) rfl
  have hQEnc := hybOtccaEnc_slot_hybOK (idOf := idOf) (Γ := [DomSrc]) (P := PDom) (qImpl := qImpl)
    (DomP := fun x s => slotOtccaAsymDomSat (ℓ := ℓ) (Pt := Pt) capK capK (maxWNat w) .enc x ∧ TInv(capK, u) s)
    (CodQ := fun optCt s' => Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) optCt ∧ TInv(capK, u + 1) s')
    (.pair (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero))))) (.snd (.snd (.fst (.var .zero)))))
    ((hOtcca .enc nf u hu).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl) rfl
    fun ρ s hp => by rw [env1_eta ρ]; exact ⟨⟨⟨hp.1.1, hp.1.2.1⟩, hp.1.2.2.1⟩, hp.2⟩
  have hSEnc : SlotHybOK (idOf := idOf) (Γ := [DomSrc]) Af Wdf qImpl PDom
      (sEncS (.pair (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero))))) (.snd (.snd (.fst (.var .zero))))))
      (fun _ ct s' => SatCt(capK) ct ∧ TInv(capK, u + 1) s') (Botcca .enc + Bideal) := by
    refine J.conseq (B := Botcca .enc + max Bideal 0) (J.bind hQEnc ?_) (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega)
    refine J.caseOpt_pure (.var .zero) rfl (Nat.two_pow_pos w) ?_ ?_
    · refine hybSampIdeal_slot_hybOK (idOf := idOf) (Pextra := TInv(capK, u + 1)) _ hIdeal ?_ rfl
      intro ρ s hp; rcases hp.1.1 with ⟨_, hP⟩; rw [env2_eta ρ]; exact ⟨⟨hP.1.1, hP.1.2.1⟩, hp.1.2.2⟩
    · refine J.ret_pure (.var .zero) rfl (Nat.two_pow_pos w) fun ρ s hp => ?_
      rcases ρ with _ | ⟨ct, _ | ⟨oct, _ | ⟨_, _ | _⟩⟩⟩
      have hsat : Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) oct := hp.1.2.1
      have hev : oct = some ct := hp.2; rw [hev] at hsat; exact ⟨hsat, hp.1.2.2⟩
  have hBody := encIdxBody_hyb_ok J h1w hmSlot1 (TInv(capK, u)) (TInv(capK, u + 1))
    (fun _ h idx => (h idx).mono le_rfl (Nat.le_succ u) le_rfl) sIdealS sEncS hIdS hSEnc hAeadE
  exact ⟨Botcca .enc + Bideal + BaeadE,
    ⟨Nat.add_le_add (Nat.add_le_add (hBotcca_le .enc) hBideal_le) hBaeadE_le⟩,
    fun Δ => (hBody Δ).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

private theorem decIdxBody_hyb_ok {ι_src : Type} {W_src : OracleSpec.{0, 0} ι_src}
    {I_src : Iface (fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W_src}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      I_src St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {capK capQ mSlot BsDec BaeadD : ℕ} (h1w : Fits w 1) (hmSlot1 : Fits w (mSlot + 1))
    (StIn StOut : St → Prop) (hStMono : ∀ s, StIn s → StOut s)
    (sDec : ∀ {Γ'}, Expr HOps Γ' (.prod (.prod .nat (bt .ad)) (bt .ct)) → Comp HOps I_src Γ' (.opt (bt .msg)))
    (hSDec : OK (Γ := [.prod (.prod (.opt (bt .msg)) (.prod .nat (.prod (bt .ad) (bt .ct)))) hsTy])
      (fun (ρ : Env [.prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)]) s =>
        ((SatOPl(capK) (envHd ρ).1.1 ∧ (envHd ρ).1.2.1 ≤ maxWNat w ∧
          SatAd(capQ) (envHd ρ).1.2.2.1 ∧ SatCt(capQ) (envHd ρ).1.2.2.2 ∧
          (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → SatBV(capK) mk)) ∧ StIn s))
      (sDec (.pair (.pair (.fst (.snd (.fst (.var .zero)))) (.fst (.snd (.snd (.fst (.var .zero))))))
        (.snd (.snd (.snd (.fst (.var .zero)))))))
      (fun _ op s' => SatOPl(capK) op ∧ StOut s') BsDec)
    (hAeadD : SOF (fun ρ : Env [.prod BV256 (.prod slotAdT wireSaltCtT)] =>
        SatBV(capK) (envHd ρ).1 ∧ Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        SatCt(capQ) (envHd ρ).2.2)
      (LRe (liftFsExpr (aeadRDecExpr ℓ Pt C encT idOf))) (fun _ op => SatOPl(capK) op) BaeadD) :
    CallBodyOK (dom := .prod (.prod (.opt (bt .msg)) (.prod .nat (.prod (bt .ad) (bt .ct)))) hsTy)
      (fun (d : (Ty.prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)).denote) s =>
        (SatOPl(capK) d.1.1 ∧ d.1.2.1 ≤ maxWNat w ∧ SatAd(capQ) d.1.2.2.1 ∧ SatCt(capQ) d.1.2.2.2 ∧
         (∀ idx mk, d.2.2.2.1.2 idx = some mk → SatBV(capK) mk)) ∧ StIn s)
      (decIdxBody (Γ := []) Ae ChG 1 1 mSlot (some sDec))
      (fun _ op s' => SatOPl(capK) op ∧ StOut s') (max BsDec BaeadD) := by
  let DomSrc : HybSrcTy ℓ Pt := .prod (.prod (.opt (bt .msg)) (.prod .nat (.prod (bt .ad) (bt .ct)))) hsTy
  let DomAtom : Ty (atomicSig ℓ Pt) :=
    .prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)
  let aeadArg : Expr HOps [bt .rs, DomSrc] (.prod (bt .rs) (.prod (.prod .nat (bt .ad)) (bt .ct))) :=
    .pair (.var .zero) (.pair (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
      (.fst (.snd (.snd (.fst (.var (.succ .zero))))))) (.snd (.snd (.snd (.fst (.var (.succ .zero)))))))
  have hRealArmE : HybExprOK (idOf := idOf) (Γ := [DomSrc]) Af Wdf
      (fun ρ : Env [DomAtom] => SatOPl(capK) (envHd ρ).1.1 ∧ (envHd ρ).1.2.1 ≤ maxWNat w ∧
        SatAd(capQ) (envHd ρ).1.2.2.1 ∧ SatCt(capQ) (envHd ρ).1.2.2.2 ∧
        (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → SatBV(capK) mk))
      (.caseOpt (.tget (hsKeysT (.snd (.var .zero))) (.sub (.fst (.snd (.fst (.var .zero)))) (.nat 1)))
        .none (aeadDecE Ae ChG 1 1 aeadArg)) (fun _ op => SatOPl(capK) op) BaeadD := by
    dsimp only [HybExprOK]
    exact (SessOK.liftReE_caseOpt
      (Qe := fun (ρ : Env [DomAtom]) ok => (envHd ρ).2.2.2.1.2 ((envHd ρ).1.2.1 - 1) = ok)
      (Q := fun _ op => SatOPl(capK) op) _ .none _
      (SessOK.liftRe_ret_pure _ rfl h1w fun ρ _ _ => by rw [env1_eta ρ]; rfl)
      (SessOK.liftRe_ret_pure (.none : Expr FOps [DomAtom] (.opt PlainT)) rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      (SessOK.liftPureOp M0 (Γ := [bt .rs, DomSrc]) (.inr .dec) aeadArg hAeadD
        (SessOK.liftRe_ret_pure (liftFsExpr (compilePureExpr M0 aeadArg)) rfl (Nat.two_pow_pos w)
          fun ρ hp _ => by have hmk := hp.1.2.2.2.2 _ _ hp.2; rw [env2_eta ρ]; exact ⟨hmk, ⟨hp.1.2.1, hp.1.2.2.1⟩, hp.1.2.2.2.1⟩)
        (fun _ _ _ _ _ hy => hy) (Nat.zero_add BaeadD).le)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine J.toCallBodyOK (J.conseq (B := max (max 0 (max BsDec BaeadD)) 0)
    ?_ (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega))
  refine J.caseOpt_pure (.fst (.fst (.var .zero))) rfl (Nat.two_pow_pos w) ?_ ?_
  · refine J.ite_pure _ rfl (Nat.two_pow_pos w)
      (J.ret_pure .none rfl (Nat.two_pow_pos w) fun _ _ hp => ⟨trivial, hStMono _ hp.1.1.2⟩) ?_
    refine J.ite_noOps _ rfl (fun ρ _ _ _ =>
      ⟨⟨trivial, ⟨lt_of_le_of_lt (Nat.le_succ mSlot) hmSlot1, h1w, hmSlot1⟩⟩,
        exprFitsW_of_pureBoundE _ (pureBoundE_liftFsExpr_compilePureExpr M0 _ rfl) (Nat.two_pow_pos w) ρ⟩)
      (J.conseq hSDec (fun _ _ h => h.1.1.1) (fun _ _ _ _ _ h => h) le_rfl) ?_
    exact J.ret_expr _ hRealArmE (fun _ _ h => h.1.1.1.1) (fun _ _ _ h hq => ⟨hq, hStMono _ h.1.1.1.2⟩)
  · exact J.ret_pure (.some (.var .zero)) rfl (Nat.two_pow_pos w) fun ρ s hp => by
      rcases ρ with _ | ⟨m, _ | ⟨d, _ | _⟩⟩
      have hsat : SatOPl(capK) d.1.1 := hp.1.1.1; have hev : d.1.1 = some m := hp.2
      rw [hev] at hsat; exact ⟨hsat, hStMono _ hp.1.2⟩

private theorem decIdxBody_of_kd_real_sessOK_le {capK capQ mSlot uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (hmSlot1 : Fits w (mSlot + 1))
    (ctx : KQCtx (idOf := idOf) (Af := Af) (Wdf := Wdf) capK capQ uMax qR j Bbool Bs128 Bs256 Bkd opW) :
    ∃ Bdec : ℕ, ShieldLe Bdec (aeadRDecOfKdBudget (w := w) capQ Bkd opW) ∧
      SOF (fun ρ : Env [.prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)] =>
          SatOPl(capK) (envHd ρ).1.1 ∧ (envHd ρ).1.2.1 ≤ maxWNat w ∧
          SatAd(capQ) (envHd ρ).1.2.2.1 ∧ SatCt(capQ) (envHd ρ).1.2.2.2 ∧
          (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → SatBV(capK) mk))
        (LRc (liftFsCoinComp (compilePureComp M0 (decIdxBody (Γ := []) Ae ChG 1 1 mSlot (some (fun _ => .ret .none))))))
        (fun _ op => SatOPl(capK) op) Bdec := by
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 _) ctx.hBK.fits_qSim)
  obtain ⟨BaeadD, hBaeadD_le, hAeadD⟩ := SessOK.shieldB
    (aeadRDecExpr_of_kd_sessOK (I := I0) (A := Af) (Wd := Wdf) (idOf := idOf) ctx.hKQ ctx.hBK ctx.hBQ opW ctx.hHQ ctx.hKd)
  let J := realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf)
  have hBody := decIdxBody_hyb_ok J h1w hmSlot1 (fun _ => True) (fun _ => True) (fun _ h => h)
    (fun _ => .ret .none) (J.ret_pure .none rfl (Nat.two_pow_pos w) fun _ _ _ => ⟨trivial, trivial⟩) hAeadD
  exact ⟨BaeadD, hBaeadD_le, SessOK.conseq hBody (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h.1) (by omega)⟩

private theorem decIdxBody_of_kd_slot_substOK_le {capK capQ u mSlot uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (nf : Bool) (hu : u ≤ uMax) (hmSlot1 : Fits w (mSlot + 1))
    (ctx : KQCtx (idOf := idOf) (Af := Af) (Wdf := Wdf) capK capQ uMax qR j Bbool Bs128 Bs256 Bkd opW) :
    ∃ Bdec : ℕ, ShieldLe Bdec (decIdxSlotOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW) ∧
      SlotHybCallOK (idOf := idOf) Af Wdf
        (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4))
        (dom := .prod (.prod (.opt (bt .msg)) (.prod .nat (.prod (bt .ad) (bt .ct)))) hsTy)
        (fun (d : (Ty.prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)).denote) s =>
          (SatOPl(capK) d.1.1 ∧ d.1.2.1 ≤ maxWNat w ∧ SatAd(capQ) d.1.2.2.1 ∧ SatCt(capQ) d.1.2.2.2 ∧
           (∀ idx mk, d.2.2.2.1.2 idx = some mk → SatBV(capK) mk)) ∧ TInv(capK, u) s)
        (decIdxBody (Γ := []) Ae ChG 1 1 mSlot (some (sDecS (idOf := idOf))))
        (fun _ op s' => SatOPl(capK) op ∧ TInv(capK, u + 1) s') Bdec := by
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 _) ctx.hBK.fits_qSim)
  obtain ⟨Botcca, hBotcca_le, hOtcca⟩ := slotOtccaImpl_of_kd_sessOK_le
    (idOf := idOf) (capK := capK) (capQ := capQ) ctx.hKQ ctx.hBK ctx.hBQ opW ctx.hHK ctx.hHQ ctx.hS ctx.hKd
  obtain ⟨BaeadD, hBaeadD_le, hAeadD⟩ := SessOK.shieldB
    (aeadRDecExpr_of_kd_sessOK (I := I0) (A := Af) (Wd := Wdf) (idOf := idOf) ctx.hKQ ctx.hBK ctx.hBQ opW ctx.hHQ ctx.hKd)
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  let DomSrc : HybSrcTy ℓ Pt := .prod (.prod (.opt (bt .msg)) (.prod .nat (.prod (bt .ad) (bt .ct)))) hsTy
  let PDom : Env [.prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)] →
      (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop := fun ρ s =>
    (SatOPl(capK) (envHd ρ).1.1 ∧ (envHd ρ).1.2.1 ≤ maxWNat w ∧ SatAd(capQ) (envHd ρ).1.2.2.1 ∧
     SatCt(capQ) (envHd ρ).1.2.2.2 ∧ (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → SatBV(capK) mk)) ∧ TInv(capK, u) s
  have hSDec := hybOtccaDec_slot_hybOK (idOf := idOf) (Γ := [DomSrc]) (P := PDom) (qImpl := qImpl)
    (DomP := fun x s => slotOtccaAsymDomSat (ℓ := ℓ) (Pt := Pt) capK capQ (maxWNat w) .dec x ∧ TInv(capK, u) s)
    (CodQ := fun op s' => SatOPl(capK) op ∧ TInv(capK, u + 1) s')
    (.pair (.pair (.fst (.snd (.fst (.var .zero)))) (.fst (.snd (.snd (.fst (.var .zero))))))
      (.snd (.snd (.snd (.fst (.var .zero))))))
    ((hOtcca .dec nf u hu).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl) rfl
    fun ρ s hp => by rw [env1_eta ρ]; exact ⟨⟨⟨hp.1.2.1, hp.1.2.2.1⟩, hp.1.2.2.2.1⟩, hp.2⟩
  exact ⟨max (Botcca .dec) BaeadD,
    ⟨Nat.max_le.mpr ⟨(hBotcca_le .dec).trans (Nat.le_max_left _ _), hBaeadD_le.out.trans (Nat.le_max_right _ _)⟩⟩,
    decIdxBody_hyb_ok (slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl) h1w hmSlot1
      (TInv(capK, u)) (TInv(capK, u + 1)) (fun _ h idx => (h idx).mono le_rfl (Nat.le_succ u) le_rfl)
      sDecS hSDec hAeadD⟩

/-! ### 4. `receiveBody` (`real` & `slot`, decomposed for default heartbeat budget) -/

private theorem receive_idx_bound {u i rIdx : ℕ} (hr : rIdx ≤ u * (maxForwardJumps + 1))
    (h1 : ¬ i < rIdx + 1) (h2 : ¬ maxForwardJumps < i - rIdx - 1) :
    i ≤ (u + 1) * (maxForwardJumps + 1) := by
  have : (u + 1) * (maxForwardJumps + 1) = u * (maxForwardJumps + 1) + (maxForwardJumps + 1) :=
    Nat.succ_mul u (maxForwardJumps + 1)
  omega

abbrev rcvDomSrc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] : HybSrcTy ℓ Pt :=
  Ty.prod (Ty.prod (Ty.opt (bt .msg)) (Ty.prod (bt .ad) (Ty.prod Ty.nat (bt .ct)))) stTy

abbrev rcvDomAtom (ℓ : ℕ) (Pt : Type) [BitCodec Pt] : Ty (atomicSig ℓ Pt) :=
  Ty.prod (Ty.prod (Ty.opt PlainT) (Ty.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)

abbrev rcvPDom {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (K Q u maxW : ℕ)
    (d : (rcvDomAtom ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (Ty.opt PlainT) (K + 2, K) d.1.1 ∧
  Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp Q maxW) d.1.2.1 ∧
  Sat (aEnc ℓ Pt) lctT (maxW, wireSaltCtShp Q) d.1.2.2 ∧
  HybSessInv K u maxW d.2

abbrev rcvQOut {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (K u maxW : ℕ)
    (d : (rcvDomAtom ℓ Pt).denote)
    (rs : (Ty.prod (Ty.opt (Ty.prod Ty.nat PlainT)) (hybSessStTy ℓ Pt)).denote) : Prop :=
  (∀ i' m', rs.1 = some (i', m') →
    i' = d.1.2.2.1 ∧ i' ≤ (u + 1) * (maxForwardJumps + 1) ∧ Sat (aEnc ℓ Pt) PlainT (K + 2, K) m') ∧
  rs.2.1.1 = d.2.1.1 ∧ rs.2.1.2.1 = d.2.1.2.1 ∧ HybSessInv K (u + 1) maxW rs.2

local notation "RcvDomSrc" => rcvDomSrc (ℓ := ℓ) (Pt := Pt)
local notation "RcvDomAtom" => rcvDomAtom ℓ Pt
local notation "RcvPDom(" K ", " Q ", " u ")" => rcvPDom (ℓ := ℓ) (Pt := Pt) K Q u (maxWNat w)
local notation "RcvQOut(" K ", " u ")" => rcvQOut (ℓ := ℓ) (Pt := Pt) K u (maxWNat w)

omit [SampleableType Pt] in
private theorem condWin_eval (d : (RcvDomAtom).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0 (orE (Γ := [RcvDomSrc])
      (.lt (.fst (.snd (.snd (.fst .v0)))) (.add (hsRecvIdx (.fst (.snd .v0))) (.nat 1)))
      (.lt (.nat maxForwardJumps) (.sub (.sub (.fst (.snd (.snd (.fst .v0)))) (hsRecvIdx (.fst (.snd .v0)))) (.nat 1)))))).eval
      (.cons d .nil) =
    (if decide (d.1.2.2.1 < d.2.1.1.1.2.2 + 1) = true then true
     else decide (maxForwardJumps < d.1.2.2.1 - d.2.1.1.1.2.2 - 1)) := rfl

omit [SampleableType Pt] in
private theorem skippedRemoveRet_eval (m : PlainT.denote) (om : (Ty.opt PlainT).denote) (d : (RcvDomAtom).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0
      (Expr.pair (Γ := [bt .msg, .opt (bt .msg), RcvDomSrc]) (.some (.pair (.fst (.snd (.snd (.fst .v2)))) .v0))
        (.pair (skippedRemoveE (.fst (.snd .v2)) (.fst (.snd (.snd (.fst .v2))))) (.snd (.snd .v2)))))).eval
      (.cons m (.cons om (.cons d .nil))) =
    (some (d.1.2.2.1, m), ((d.2.1.1, (d.2.1.2.1, (d.2.1.2.2.1, (d.2.1.2.2.2.1,
      fun idx => if idx = d.1.2.2.1 then false else d.2.1.2.2.2.2 idx)))), d.2.2)) := rfl

omit [SampleableType Pt] in
private theorem withSkippedRet_eval (sk' : ℕ → Bool) (m : PlainT.denote) (om : (Ty.opt PlainT).denote)
    (s' : (hybSessStTy ℓ Pt).denote) (d : (RcvDomAtom).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0
      (Expr.pair (Γ := [.tbl .bool, bt .msg, .opt (bt .msg), stTy, RcvDomSrc])
        (.some (.pair (.fst (.snd (.snd (.fst .v4)))) .v1)) (.pair (withSkippedE (.fst .v3) .v0) (.snd .v3))))).eval
      (.cons sk' (.cons m (.cons om (.cons s' (.cons d .nil))))) =
    (some (d.1.2.2.1, m), ((s'.1.1, (s'.1.2.1, (s'.1.2.2.1, (s'.1.2.2.2.1, sk')))), s'.2)) := rfl

omit [SampleableType Pt] in
private theorem genArg_eval (d : (RcvDomAtom).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0
      (Expr.pair (Γ := [RcvDomSrc]) (.fst (.snd (.snd (.fst .v0)))) (.snd .v0)))).eval (.cons d .nil) =
    (d.1.2.2.1, d.2) := rfl

omit [SampleableType Pt] in
private theorem decIdxArg3_eval (s' : (hybSessStTy ℓ Pt).denote) (d : (RcvDomAtom).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0
      (Expr.pair (Γ := [stTy, RcvDomSrc])
        (.pair (.fst (.fst .v1)) (.pair (.fst (.snd (.snd (.fst .v1)))) (.pair (.fst (.snd (.fst .v1))) (.snd (.snd (.snd (.fst .v1)))))))
        (.fst .v0)))).eval (.cons s' (.cons d .nil)) = ((d.1.1, (d.1.2.2.1, (d.1.2.1, d.1.2.2.2))), s'.1) := rfl

omit [SampleableType Pt] in
private theorem noneS'_eval (om : (Ty.opt PlainT).denote) (s' : (hybSessStTy ℓ Pt).denote) (d : (RcvDomAtom).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0
      (Expr.pair (Γ := [.opt (bt .msg), stTy, RcvDomSrc])
        (.none : Expr HOps _ (.opt (.prod .nat (bt .msg)))) .v1))).eval (.cons om (.cons s' (.cons d .nil))) = (none, s') := rfl

omit [SampleableType Pt] in
private theorem prepArg_eval (m : PlainT.denote) (om : (Ty.opt PlainT).denote)
    (s' : (hybSessStTy ℓ Pt).denote) (d : (RcvDomAtom).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0
      (Expr.pair (Γ := [bt .msg, .opt (bt .msg), stTy, RcvDomSrc])
        (hsRecvIdx (.fst (.snd .v3))) (.pair (.fst (.snd (.snd (.fst .v3)))) (hsSkipped (.fst .v2)))))).eval
      (.cons m (.cons om (.cons s' (.cons d .nil)))) = (d.2.1.1.1.2.2, (d.1.2.2.1, s'.1.2.2.2.2)) := rfl

section RcvHyb

variable {ι₀ : Type} {W₀ : OracleSpec.{0, 0} ι₀}
  {I₀ : Iface (fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W₀}
  {St : Type} {OK CallBodyOK NoLoop}
  (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
    (I₀.withSamp (unifSamplers fsStateSampleSort (fun _ => 1)))
    St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
  {capK capQ u jPos mSlot Bgen Bdec : ℕ} {StIn StOut : St → Prop}
  (sDec : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod (.prod .nat (bt .ad)) (bt .ct)) →
    Comp (HybSrcOps ℓ Pt C encT idOf) (I₀.withSamp (unifSamplers fsStateSampleSort (fun _ => 1))) Γ' (.opt (bt .msg)))
  (hNlDec : NoLoop (decIdxBody (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot (some sDec)))
  (hDecRen : ∀ {Γ'}, decIdxBody (Γ := Γ') (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot (some sDec) =
    (decIdxBody (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot (some sDec)).renameM renId1)
  (hDec : CallBodyOK (dom := .prod (.prod (.opt (bt .msg)) (.prod .nat (.prod (bt .ad) (bt .ct)))) hsTy)
    (fun (d : (Ty.prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)).denote) s =>
      (Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) d.1.1 ∧ d.1.2.1 ≤ maxWNat w ∧
       Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.2.2.1 ∧
       Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) d.1.2.2.2 ∧
       (∀ idx mk, d.2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧ StIn s)
    (decIdxBody (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot (some sDec))
    (fun _ op s' => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op ∧ StOut s') Bdec)

include J sDec hNlDec hDecRen hDec

private theorem receive_skipped_arm :
    OK (Γ := [RcvDomSrc])
      (fun ρ s => (RcvPDom(capK, capQ, u) (envHd ρ) ∧ StIn s) ∧
        (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
          (compilePureExpr M0 (skippedContainsE (Γ := [RcvDomSrc]) (.fst (.snd .v0)) (.fst (.snd (.snd (.fst .v0))))))).eval ρ = true)
      (.bind (.bind (.ret (.pair (.pair (.fst (.fst .v0))
            (.pair (.fst (.snd (.snd (.fst .v0)))) (.pair (.fst (.snd (.fst .v0))) (.snd (.snd (.snd (.fst .v0))))))) (.fst (.snd .v0))))
          (decIdxBody (Γ := [RcvDomSrc]) Ae ChG 1 1 mSlot (some sDec)))
        (.caseOpt .v0 (.ret (.pair .none (.snd .v1)))
          (.ret (.pair (.some (.pair (.fst (.snd (.snd (.fst .v2)))) .v0))
            (.pair (skippedRemoveE (.fst (.snd .v2)) (.fst (.snd (.snd (.fst .v2))))) (.snd (.snd .v2)))))))
      (fun ρ rs s' => RcvQOut(capK, u) (envHd ρ) rs ∧ StOut s') Bdec := by
  refine J.conseq (J.bind (Γ := [RcvDomSrc]) (a := .opt (bt .msg))
      (Q1 := fun _ op s' => SatOPl(capK) op ∧ StOut s') ?_ ?_) (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.add_zero Bdec).le
  · refine J.callC_pure _ _ _ hDecRen hNlDec rfl (Nat.two_pow_pos w) hDec ?_ (fun _ _ _ _ _ hq => hq)
    intro ρ s hp; rcases hp.1.1.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, h10, _, _⟩
    rw [env1_eta ρ]; exact ⟨⟨hp.1.1.1, hp.1.1.2.2.1.1, hp.1.1.2.1, hp.1.1.2.2.1.2, h10⟩, hp.1.2⟩
  · refine J.conseq (B := max 0 0) (J.caseOpt_pure .v0 rfl (Nat.two_pow_pos w) ?_ ?_) (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega)
    · refine J.ret_pure _ rfl (Nat.two_pow_pos w) fun ρ s hp => ?_
      rcases hp.1.1 with ⟨_, hP⟩; rw [env2_eta ρ]
      exact ⟨⟨(fun _ _ h => by cases h), rfl, rfl, HybSessInv.mono (Nat.le_succ u) hP.1.1.2.2.2⟩, hp.1.2.2⟩
    · refine J.ret_pure _ rfl (Nat.two_pow_pos w) fun ρ s hp => ?_
      rcases ρ with _ | ⟨m, _ | ⟨om, _ | ⟨d, _ | _⟩⟩⟩; rcases hp.1.1 with ⟨_, hP⟩
      have hsk : d.2.1.2.2.2.2 d.1.2.2.1 = true := hP.2
      have hi := (hP.1.1.2.2.2.2.2.2.2.1 _ hsk).trans (Nat.mul_le_mul_right _ (Nat.le_succ u))
      have hsatOpt : SatOPl(capK) om := hp.1.2.1; have hev : om = some m := hp.2; rw [hev] at hsatOpt
      have hmono := HybSessInv.mono (Nat.le_succ u) hP.1.1.2.2.2
      have hinv' := hybSessInv_of_withSkipped hmono
        (sk := fun idx => if idx = d.1.2.2.1 then false else d.2.1.2.2.2.2 idx) fun idx hidx => by
          split_ifs at hidx; exact hmono.2.2.2.2.1 idx hidx
      exact Eq.mp (congrArg (fun rs => RcvQOut(capK, u) d rs ∧ StOut s)
        (skippedRemoveRet_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) m om d).symm)
        ⟨⟨(fun _ _ h => by cases h; exact ⟨rfl, hi, hsatOpt⟩), rfl, rfl, hinv'⟩, hp.1.2.2⟩

private theorem receive_dec_prep_arm {PBase : Env [RcvDomAtom] → St → Prop}
    (hBase : ∀ ρ s, PBase ρ s → RcvPDom(capK, capQ, u) (envHd ρ))
    (hNlPrep : NoLoop (prependNewSkippedBody (Γ := []) Ae ChG 1 1 maxForwardJumps))
    (hPrep : CallBodyOK (dom := .prod .nat (.prod .nat (.tbl .bool)))
      (fun (x : (Ty.prod .nat (.prod .nat (.tbl .bool))).denote) s =>
        (x.1 ≤ u * (maxForwardJumps + 1) ∧ x.2.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
         (∀ idx, x.2.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))) ∧ StOut s)
      (prependNewSkippedBody (Γ := []) Ae ChG 1 1 maxForwardJumps)
      (fun _ sk' s' => (∀ idx, sk' idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) ∧ StOut s') 0) :
    OK (Γ := [stTy, RcvDomSrc])
      (fun ρ s => (∃ s₀, PBase (envTl ρ) s₀) ∧ (envHd (envTl ρ)).1.2.2.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
        (envHd ρ).1.1 = (envHd (envTl ρ)).2.1.1 ∧ (envHd ρ).1.2.1 = (envHd (envTl ρ)).2.1.2.1 ∧
        (envHd ρ).1.2.2.2 = (envHd (envTl ρ)).2.1.2.2.2 ∧ HInv(capK, u + 1) (envHd ρ) ∧ StIn s)
      (.bind (.bind (.ret (.pair (.pair (.fst (.fst .v1))
            (.pair (.fst (.snd (.snd (.fst .v1)))) (.pair (.fst (.snd (.fst .v1))) (.snd (.snd (.snd (.fst .v1))))))) (.fst .v0)))
          (decIdxBody (Γ := [stTy, RcvDomSrc]) Ae ChG 1 1 mSlot (some sDec)))
        (.caseOpt .v0 (.ret (.pair .none .v1))
          (.bind (.bind (.ret (.pair (hsRecvIdx (.fst (.snd .v3)))
              (.pair (.fst (.snd (.snd (.fst .v3)))) (hsSkipped (.fst .v2)))))
            (prependNewSkippedBody (Γ := [bt .msg, .opt (bt .msg), stTy, RcvDomSrc]) Ae ChG 1 1 maxForwardJumps))
            (.ret (.pair (.some (.pair (.fst (.snd (.snd (.fst .v4)))) .v1)) (.pair (withSkippedE (.fst .v3) .v0) (.snd .v3)))))))
      (fun ρ rs s' => RcvQOut(capK, u) (envHd (envTl ρ)) rs ∧ StOut s') Bdec := by
  refine J.conseq (J.bind (Γ := [stTy, RcvDomSrc]) (a := .opt (bt .msg))
      (Q1 := fun _ op s' => SatOPl(capK) op ∧ StOut s') ?_ ?_) (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.add_zero Bdec).le
  · refine J.callC_pure _ _ _ hDecRen hNlDec rfl (Nat.two_pow_pos w) hDec ?_ (fun _ _ _ _ _ hq => hq)
    intro ρ s hp; rcases hp.1 with ⟨s₀, hP⟩; have hpd := hBase _ s₀ hP
    rcases hp.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, h10, _, _⟩; have hst := hp.2.2.2.2.2.2
    rcases ρ with _ | ⟨s', _ | ⟨d, _ | _⟩⟩
    rw [decIdxArg3_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) s' d]
    exact ⟨⟨hpd.1, hpd.2.2.1.1, hpd.2.1, hpd.2.2.1.2, h10⟩, hst⟩
  · refine J.conseq (B := max 0 0) (J.caseOpt_pure .v0 rfl (Nat.two_pow_pos w) ?_ ?_) (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega)
    · refine J.ret_pure _ rfl (Nat.two_pow_pos w) fun ρ s hp => ?_
      rcases ρ with _ | ⟨om, _ | ⟨s', _ | ⟨d, _ | _⟩⟩⟩; rcases hp.1.1 with ⟨_, hPrev⟩
      exact Eq.mp (congrArg (fun rs => RcvQOut(capK, u) d rs ∧ StOut s)
        (noneS'_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) om s' d).symm)
        ⟨⟨(fun _ _ h => by cases h), hPrev.2.2.1, hPrev.2.2.2.1, hPrev.2.2.2.2.2.1⟩, hp.1.2.2⟩
    · refine J.conseq (J.bind (Γ := [bt .msg, .opt (bt .msg), stTy, RcvDomSrc]) (a := .tbl .bool)
          (Q1 := fun _ sk' s' => (∀ idx, sk' idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) ∧ StOut s') ?_ ?_)
        (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.add_zero 0).le
      · refine J.callC_pure _ _ _ rfl hNlPrep rfl (Nat.two_pow_pos w) hPrep ?_ (fun _ _ _ _ _ hq => hq)
        intro ρ s hp; rcases ρ with _ | ⟨m, _ | ⟨om, _ | ⟨s', _ | ⟨d, _ | _⟩⟩⟩⟩
        rcases hp.1.1 with ⟨_, hPrev⟩; rcases hPrev.1 with ⟨s₀, hP⟩; have hpd := hBase _ s₀ hP
        rw [prepArg_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) m om s' d]
        exact ⟨⟨hpd.2.2.2.2.2.1, hPrev.2.1, hPrev.2.2.2.2.2.1.2.2.2.2.1⟩, hp.1.2.2⟩
      · refine J.ret_pure _ rfl (Nat.two_pow_pos w) fun ρ s hp => ?_
        rcases ρ with _ | ⟨sk', _ | ⟨m, _ | ⟨om, _ | ⟨s', _ | ⟨d, _ | _⟩⟩⟩⟩⟩
        rcases hp.1 with ⟨_, hCase⟩; rcases hCase.1.1 with ⟨_, hPrev⟩
        have hsatOpt : SatOPl(capK) om := hCase.1.2.1; have hev : om = some m := hCase.2; rw [hev] at hsatOpt
        exact Eq.mp (congrArg (fun rs => RcvQOut(capK, u) d rs ∧ StOut s)
          (withSkippedRet_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) sk' m om s' d).symm)
          ⟨⟨(fun _ _ h => by cases h; exact ⟨rfl, hPrev.2.1, hsatOpt⟩), hPrev.2.2.1, hPrev.2.2.2.1,
            hybSessInv_of_withSkipped hPrev.2.2.2.2.2.1 hp.2.1⟩, hp.2.2⟩

private theorem receiveBody_hyb_ok (la : Bool) (h1w : Fits w 1) (hMfjFit : Fits w maxForwardJumps)
    (hlimFit : Fits w ((u + 1) * (maxForwardJumps + 1))) (hStMono : ∀ s, StIn s → StOut s)
    (hNlGen : NoLoop (genUpToBody (I₀ := I₀) (Γ := []) Ae ChG 1 1 maxForwardJumps jPos))
    (hNlPrep : NoLoop (prependNewSkippedBody (Γ := []) Ae ChG 1 1 maxForwardJumps))
    (hGen : CallBodyOK (dom := .prod .nat stTy)
      (fun (ts : (Ty.prod .nat (hybSessStTy ℓ Pt)).denote) s =>
        (ts.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
         KcSlotInv (ℓ := ℓ) (Pt := Pt) capK ((u + 1) * (maxForwardJumps + 1)) (ts.2.1.2.2.1, ts.2.2)) ∧ StIn s)
      (genUpToBody (I₀ := I₀) (Γ := []) Ae ChG 1 1 maxForwardJumps jPos)
      (fun ts s' st' => (s'.1.1 = ts.2.1.1 ∧ s'.1.2.1 = ts.2.1.2.1 ∧ s'.1.2.2.2 = ts.2.1.2.2.2 ∧
        KcSlotInv (ℓ := ℓ) (Pt := Pt) capK ((u + 1) * (maxForwardJumps + 1)) (s'.1.2.2.1, s'.2)) ∧ StIn st') Bgen)
    (hPrep : CallBodyOK (dom := .prod .nat (.prod .nat (.tbl .bool)))
      (fun (x : (Ty.prod .nat (.prod .nat (.tbl .bool))).denote) s =>
        (x.1 ≤ u * (maxForwardJumps + 1) ∧ x.2.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
         (∀ idx, x.2.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))) ∧ StOut s)
      (prependNewSkippedBody (Γ := []) Ae ChG 1 1 maxForwardJumps)
      (fun _ sk' s' => (∀ idx, sk' idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) ∧ StOut s') 0) :
    CallBodyOK (dom := RcvDomSrc) (fun d s => RcvPDom(capK, capQ, u) d ∧ StIn s)
      (receiveBody (I₀ := I₀) (Γ := []) Ae ChG 1 1 maxForwardJumps jPos mSlot la (some sDec))
      (fun d rs s' => RcvQOut(capK, u) d rs ∧ StOut s') (Bgen + Bdec) := by
  dsimp only [receiveBody, CryptoGames.FSAEAD.Thm5.Costed.callC, CryptoGames.FSAEAD.Thm5.Costed.genUpToC]
  have hRetNone : ∀ {P' : Env [RcvDomAtom] → St → Prop}, (∀ ρ s, P' ρ s → RcvPDom(capK, capQ, u) (envHd ρ) ∧ StIn s) →
      OK (Γ := [RcvDomSrc]) P' (.ret (.pair (.none : Expr HOps [RcvDomSrc] (.opt (.prod .nat (bt .msg)))) (.snd (.var .zero))))
        (fun ρ rs s' => RcvQOut(capK, u) (envHd ρ) rs ∧ StOut s') 0 := fun hP' =>
    J.ret_pure _ rfl (Nat.two_pow_pos w) fun ρ s hp => by
      obtain ⟨h0, hs⟩ := hP' ρ s hp; rw [env1_eta ρ]
      exact ⟨⟨(fun _ _ h => by cases h), rfl, rfl, HybSessInv.mono (Nat.le_succ u) h0.2.2.2⟩, hStMono _ hs⟩
  refine J.toCallBodyOK (J.conseq (B := max Bdec (max 0 (max 0 (Bgen + Bdec)))) ?_ (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega))
  refine J.ite_pure _ rfl (Nat.two_pow_pos w) (receive_skipped_arm J sDec hNlDec hDecRen hDec) ?_
  refine J.ite_noOps _ rfl ?_ (hRetNone fun _ _ h => h.1.1) ?_
  · intro ρ _ hp _
    have h1 : u * (maxForwardJumps + 1) + 1 ≤ (u + 1) * (maxForwardJumps + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hrFit : (envHd ρ).2.1.1.1.2.2 + 1 < 2 ^ w :=
      lt_of_le_of_lt (Nat.succ_le_succ hp.1.1.2.2.2.2.2.1) (lt_of_le_of_lt h1 hlimFit)
    rw [env1_eta ρ]; refine ⟨⟨trivial, ⟨trivial, h1w, hrFit⟩⟩, ?_⟩
    split_ifs
    · exact trivial
    · exact ⟨hMfjFit, ⟨⟨trivial, trivial⟩, h1w⟩⟩
  refine J.ite_pure _ rfl (Nat.two_pow_pos w) (hRetNone fun _ _ h => h.1.1.1) ?_
  refine J.bind (Γ := [RcvDomSrc]) (a := stTy)
    (Q1 := fun ρ s' st' => (envHd ρ).1.2.2.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
      s'.1.1 = (envHd ρ).2.1.1 ∧ s'.1.2.1 = (envHd ρ).2.1.2.1 ∧ s'.1.2.2.2 = (envHd ρ).2.1.2.2.2 ∧
      HInv(capK, u + 1) s' ∧ StIn st') ?_ ?_
  · refine J.callC_pure _ _ _ rfl hNlGen rfl (Nat.two_pow_pos w) hGen ?_ ?_
    · intro ρ s hp; rcases ρ with _ | ⟨d, _ | _⟩
      have hb := (condWin_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) d).symm.trans hp.1.2
      split_ifs at hb with h1
      have hi := receive_idx_bound hp.1.1.1.1.2.2.2.2.2.1 (of_decide_eq_false (Bool.eq_false_iff.mpr h1)) (of_decide_eq_false hb)
      rw [genArg_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) d]
      exact ⟨⟨hi, kcSlotInv_of_hybSessInv (Nat.mul_le_mul_right _ (Nat.le_succ u)) hp.1.1.1.1.2.2.2⟩, hp.1.1.1.2⟩
    · intro ρ s' _ _ hp hq; rcases ρ with _ | ⟨d, _ | _⟩
      have hb := (condWin_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) d).symm.trans hp.1.2
      split_ifs at hb with h1
      have hi := receive_idx_bound hp.1.1.1.1.2.2.2.2.2.1 (of_decide_eq_false (Bool.eq_false_iff.mpr h1)) (of_decide_eq_false hb)
      rw [genArg_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) d] at hq
      have hsEq : s' = ((d.2.1.1, (d.2.1.2.1, (s'.1.2.2.1, d.2.1.2.2.2))), s'.2) :=
        Prod.ext (Prod.ext hq.1.1 (Prod.ext hq.1.2.1 (Prod.ext rfl hq.1.2.2.1))) rfl
      exact ⟨hi, hq.1.1, hq.1.2.1, hq.1.2.2.1, hsEq.symm ▸ hybSessInv_of_withKc (Nat.le_succ u) hp.1.1.1.1.2.2.2 hq.1.2.2.2, hq.2⟩
  · refine J.conseq (receive_dec_prep_arm J sDec hNlDec hDecRen hDec
      (PBase := fun ρ _ => RcvPDom(capK, capQ, u) (envHd ρ)) (fun _ _ h => h) hNlPrep hPrep)
      (fun _ _ h => ⟨let ⟨s₀, hs₀⟩ := h.1; ⟨s₀, hs₀.1.1.1.1⟩, h.2⟩) (fun _ _ _ _ _ h => h) le_rfl

end RcvHyb

private theorem slotGenUpTo_callOK {capK u jPos uMax qR j Bbool Bs128 Bs256 : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ} (nf : Bool)
    (hlimFit : Fits w ((u + 1) * (maxForwardJumps + 1))) (hjPos : Fits w jPos)
    (ctx : KCtx (Af := Af) (Wdf := Wdf) capK uMax qR j Bbool Bs128 Bs256 opW) :
    let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
    ∃ Bgen : ℕ, ShieldLe Bgen (genUpToBudget (w := w) capK Bs256 opW) ∧
      SlotHybCallOK (idOf := idOf) Af Wdf qImpl (dom := .prod .nat stTy)
        (fun (ts : (Ty.prod .nat (hybSessStTy ℓ Pt)).denote) s =>
          (ts.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
           KcSlotInv (ℓ := ℓ) (Pt := Pt) capK ((u + 1) * (maxForwardJumps + 1)) (ts.2.1.2.2.1, ts.2.2)) ∧ TInv(capK, u) s)
        (genUpToBody (Γ := []) Ae ChG 1 1 maxForwardJumps jPos)
        (fun ts s' st' => (s'.1.1 = ts.2.1.1 ∧ s'.1.2.1 = ts.2.1.2.1 ∧ s'.1.2.2.2 = ts.2.1.2.2.2 ∧
          KcSlotInv (ℓ := ℓ) (Pt := Pt) capK ((u + 1) * (maxForwardJumps + 1)) (s'.1.2.2.1, s'.2)) ∧ TInv(capK, u) st') Bgen := by
  obtain ⟨Bgen, hBgen_le, hGenR⟩ := genUpToBody_real_sessOK_le (idOf := idOf)
    (lim := (u + 1) * (maxForwardJumps + 1)) (jPos := jPos) hlimFit hjPos ctx.hBK opW ctx.hHK ctx.hS
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  exact ⟨Bgen, hBgen_le, slotHybCallOK_of_real (idOf := idOf) qImpl
    (genUpToBody (Γ := []) Ae ChG 1 1 maxForwardJumps jPos) (genUpToBody (Γ := []) Ae ChG 1 1 maxForwardJumps jPos) rfl rfl
    (Pm := fun (ts : (Ty.prod .nat (hybSessStTy ℓ Pt)).denote) =>
      ts.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK ((u + 1) * (maxForwardJumps + 1)) (ts.2.1.2.2.1, ts.2.2))
    (Qm := fun ts s' => s'.1.1 = ts.2.1.1 ∧ s'.1.2.1 = ts.2.1.2.1 ∧ s'.1.2.2.2 = ts.2.1.2.2.2 ∧
      KcSlotInv (ℓ := ℓ) (Pt := Pt) capK ((u + 1) * (maxForwardJumps + 1)) (s'.1.2.2.1, s'.2)) hGenR (TInv(capK, u))⟩

theorem receiveBody_of_kd_real_sessOK_le {capK capQ u jPos mSlot uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (la : Bool) (hu : u ≤ uMax) (hjPos : Fits w jPos) (hmSlot1 : Fits w (mSlot + 1))
    (ctx : KQCtx (idOf := idOf) (Af := Af) (Wdf := Wdf) capK capQ uMax qR j Bbool Bs128 Bs256 Bkd opW) :
    ∃ Brcv : ℕ, ShieldLe Brcv (receiveRealOfKdBudget (w := w) capK capQ Bs256 Bkd opW) ∧
      SOF (fun ρ : Env [RcvDomAtom] => RcvPDom(capK, capQ, u) (envHd ρ))
        (LRc (liftFsCoinComp (compilePureComp M0
          (receiveBody (I₀ := Iface.withSamp (CryptoGames.PRG.Costed.prgIface _)
            (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (bt .ad)) (bt .ct)
              (lIdeal C clampedProtoSignalCodec ℓ encT) 1)) (Γ := [])
            Ae ChG 1 1 maxForwardJumps jPos mSlot la (some (fun _ => .ret .none))))))
        (fun ρ rs => RcvQOut(capK, u) (envHd ρ) rs) Brcv := by
  have hF := budgetFits_of_router hu ctx.hBK
  obtain ⟨Bgen, hBgen_le, hGen0⟩ := genUpToBody_real_sessOK_le (idOf := idOf)
    (lim := (u + 1) * (maxForwardJumps + 1)) (jPos := jPos) hF.hLim hjPos ctx.hBK opW ctx.hHK ctx.hS
  obtain ⟨Bdec, hBdec_le, hDec0⟩ := decIdxBody_of_kd_real_sessOK_le (mSlot := mSlot) hmSlot1 ctx
  have hPrep0 := prependNewSkippedBody_real_sessOK (K := K) (Dh := Dh) (encPt := encPt) (decT := decT)
    (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (idOf := idOf) hu ctx.hBK
  have hBody := receiveBody_hyb_ok (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf))
    (StIn := fun _ => True) (StOut := fun _ => True)
    (fun _ => .ret .none) trivial (fun {_} => rfl)
    (SessOK.conseq hDec0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl)
    la hF.h1w hF.hMfj hF.hLim (fun _ h => h) trivial trivial
    (SessOK.conseq hGen0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl)
    (SessOK.conseq hPrep0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl)
  exact ⟨Bgen + Bdec, ⟨Nat.add_le_add hBgen_le.out hBdec_le.out⟩,
    SessOK.conseq hBody (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h.1) le_rfl⟩

theorem receiveBody_of_kd_slot_substOK_le {capK capQ u jPos mSlot uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (nf la : Bool) (hu : u ≤ uMax) (hjPos : Fits w jPos) (hmSlot1 : Fits w (mSlot + 1))
    (ctx : KQCtx (idOf := idOf) (Af := Af) (Wdf := Wdf) capK capQ uMax qR j Bbool Bs128 Bs256 Bkd opW) :
    ∃ Brcv : ℕ, ShieldLe Brcv (receiveSlotOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW) ∧
      SlotHybCallOK (idOf := idOf) Af Wdf
        (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4))
        (dom := RcvDomSrc) (fun d s => RcvPDom(capK, capQ, u) d ∧ TInv(capK, u) s)
        (receiveBody (I₀ := CryptoGames.OTCCA.Costed.otccaIface (.prod .nat (bt .ad)) (bt .msg) (bt .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1) (Γ := [])
          Ae ChG 1 1 maxForwardJumps jPos mSlot la (some (sDecS (idOf := idOf))))
        (fun d rs s' => RcvQOut(capK, u) d rs ∧ TInv(capK, u + 1) s') Brcv := by
  have hF := budgetFits_of_router hu ctx.hBK
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  obtain ⟨Bgen, hBgen_le, hGen0⟩ := slotGenUpTo_callOK (u := u) (jPos := jPos) nf hF.hLim hjPos ctx.toKCtx
  obtain ⟨Bdec, hBdec_le, hDec0⟩ := decIdxBody_of_kd_slot_substOK_le (u := u) (mSlot := mSlot) nf hu hmSlot1 ctx
  have hPrepR := prependNewSkippedBody_real_sessOK (K := K) (Dh := Dh) (encPt := encPt) (decT := decT)
    (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (idOf := idOf) hu ctx.hBK
  have hPrep0 := slotHybCallOK_of_real (idOf := idOf) qImpl
    (prependNewSkippedBody (Γ := []) Ae ChG 1 1 maxForwardJumps)
    (prependNewSkippedBody (Γ := []) Ae ChG 1 1 maxForwardJumps) rfl rfl
    (Pm := fun (x : (Ty.prod .nat (.prod .nat (.tbl .bool))).denote) =>
      x.1 ≤ u * (maxForwardJumps + 1) ∧ x.2.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
      (∀ idx, x.2.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)))
    (Qm := fun _ sk' => ∀ idx, sk' idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) hPrepR (TInv(capK, u + 1))
  exact ⟨Bgen + Bdec, ⟨Nat.add_le_add hBgen_le.out hBdec_le.out⟩,
    receiveBody_hyb_ok (slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl)
      sDecS (multiMacroBundle_noMLoops _ rfl) (fun {_} => rfl) hDec0 la hF.h1w hF.hMfj hF.hLim
      (fun _ h idx => (h idx).mono le_rfl (Nat.le_succ u) le_rfl)
      (multiMacroBundle_noMLoops _ rfl) (multiMacroBundle_noMLoops _ rfl) hGen0 hPrep0⟩

/-! ### 5. Step Lifters & `Cr`, `Cs`, `Tr`, `Ch` 1-Stage Certificates -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem hybSessInv_of_tx_cons {K u maxNat nextIdx : ℕ}
    {a : fig8PubAdT (ℓ := ℓ) (Pt := Pt).denote} {m : PlainT (ℓ := ℓ) (Pt := Pt).denote}
    {ct : wireSaltCtT (ℓ := ℓ) (Pt := Pt).denote} {s' : (hybSessStTy ℓ Pt).denote}
    (hs' : HybSessInv K (u + 1) maxNat s') (hnext : nextIdx ≤ u + 1) (hlen : s'.1.2.1.1.length ≤ u)
    (ha : Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp K maxNat) a) (hm : SatPl(K) m) (hct : SatCt(K) ct) :
    HybSessInv K (u + 1) maxNat
      ((((((s'.1.1.1.1.1, nextIdx), s'.1.1.1.2), s'.1.1.2),
        (((nextIdx, (a, (m, (nextIdx, ct)))) :: s'.1.2.1.1, s'.1.2.1.2), s'.1.2.2))), s'.2) := by
  rcases hs' with ⟨_, h2, h3, h4, h5, _, h7, h8, h9, h10, h11, h12⟩
  refine ⟨hnext, h2, h3, h4, h5, Nat.succ_le_succ hlen, h7, ?_, h9, h10, h11, h12⟩
  intro r hr; rcases List.mem_cons.mp hr with rfl | hmem; exact ⟨hnext, hnext, ha, hm, hct⟩; exact h8 r hmem

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem hybSessInv_of_ch_cons {K u maxNat nextIdx : ℕ}
    {a : fig8PubAdT (ℓ := ℓ) (Pt := Pt).denote} {m : PlainT (ℓ := ℓ) (Pt := Pt).denote}
    {ct : wireSaltCtT (ℓ := ℓ) (Pt := Pt).denote} {s' : (hybSessStTy ℓ Pt).denote}
    (hs' : HybSessInv K (u + 1) maxNat s') (hnext : nextIdx ≤ u + 1)
    (hlen : s'.1.2.1.1.length ≤ u) (hlenCh : s'.1.2.1.2.length ≤ u)
    (ha : Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp K maxNat) a) (hm : SatPl(K) m) (hct : SatCt(K) ct) :
    HybSessInv K (u + 1) maxNat
      ((((((s'.1.1.1.1.1, nextIdx), s'.1.1.1.2), s'.1.1.2),
        (((nextIdx, (a, (m, (nextIdx, ct)))) :: s'.1.2.1.1, nextIdx :: s'.1.2.1.2), s'.1.2.2))), s'.2) := by
  rcases hs' with ⟨_, h2, h3, h4, h5, _, _, h8, h9, h10, h11, h12⟩
  refine ⟨hnext, h2, h3, h4, h5, Nat.succ_le_succ hlen, Nat.succ_le_succ hlenCh, ?_, ?_, h10, h11, h12⟩
  · intro r hr; rcases List.mem_cons.mp hr with rfl | hmem; exact ⟨hnext, hnext, ha, hm, hct⟩; exact h8 r hmem
  · intro c hc; rcases List.mem_cons.mp hc with rfl | hmem; exact hnext; exact h9 c hmem

theorem liftRealHybStep_call0 {qSrc rSrc : HybSrcTy ℓ Pt}
    (body : Comp HOps (realHybIface ℓ Pt C encT) [.prod qSrc stTy, qSrc, stTy] (.prod rSrc stTy))
    (body0 : Comp HOps (realHybIface ℓ Pt C encT) [.prod qSrc stTy] (.prod rSrc stTy))
    (hbody : body = body0.renameM renId1)
    {Pm : (Ty.prod (mapTy (M0).baseTy qSrc) (hybSessStTy ℓ Pt)).denote → Prop}
    {Qm : (Ty.prod (mapTy (M0).baseTy qSrc) (hybSessStTy ℓ Pt)).denote →
      (Ty.prod (mapTy (M0).baseTy rSrc) (hybSessStTy ℓ Pt)).denote → Prop} {Bm : ℕ}
    (hm : SOF (fun ρ => Pm (envHd ρ)) (LRc (liftFsCoinComp (compilePureComp M0 body0))) (fun ρ y => Qm (envHd ρ) y) Bm) :
    SOF (fun ρ : Env [mapTy (M0).baseTy qSrc, hybSessStTy ℓ Pt] => Pm (envHd ρ, envHd (envTl ρ)))
      (LRc (liftFsCoinComp (compilePureComp M0 (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))))
      (fun ρ y => Qm (envHd ρ, envHd (envTl ρ)) y) Bm :=
  SessOK.liftCallC_real M0 (Γ := [qSrc, stTy]) (.pair (.var .zero) (.var (.succ .zero))) body body0 hbody (Pm := Pm) (Qm := Qm) hm
    (SessOK.liftRe_ret_pure (Q := fun (ρ : Env [mapTy (M0).baseTy qSrc, hybSessStTy ℓ Pt]) p => p = (envHd ρ, envHd (envTl ρ)))
      (.pair (.var .zero) (.var (.succ .zero))) rfl (Nat.two_pow_pos w) fun ρ _ _ => by rw [env2_eta ρ]; rfl)
    (fun _ _ hp hq => hq ▸ hp) (fun _ _ _ _ hq hy => hq ▸ hy) (Nat.zero_add Bm).le

theorem liftSlotHybStep_call0 {qSrc rSrc : HybSrcTy ℓ Pt} (nf : Bool) (qSim : ℕ)
    (body : Comp HOps (slotHybIface ℓ Pt C encT) [.prod qSrc stTy, qSrc, stTy] (.prod rSrc stTy))
    (body0 : Comp HOps (slotHybIface ℓ Pt C encT) [.prod qSrc stTy] (.prod rSrc stTy))
    (hbody : body = body0.renameM renId1)
    (hml : noMLoopsB (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureComp Mm body0)) = true)
    {Pm : (Ty.prod (mapTy (Mm).baseTy qSrc) (hybSessStTy ℓ Pt)).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {Qm : (Ty.prod (mapTy (Mm).baseTy qSrc) (hybSessStTy ℓ Pt)).denote →
      (Ty.prod (mapTy (Mm).baseTy rSrc) (hybSessStTy ℓ Pt)).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop} {Bm : ℕ}
    (hm : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt) (fun s {_} e => liftBaseSamp s e)
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
      (envTopFst (Δ := [mapTy (Mm).baseTy qSrc, .prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt))]))
      (.snd (.var .zero)) (fun ρ => Pm (envHd ρ).1 (envHd ρ).2) (liftFsSlotComp (compilePureComp Mm body0))
      (fun ρ vr => Qm (envHd ρ).1 vr.1 vr.2) Bm) :
    SOF (fun ρ : Env [mapTy (Mm).baseTy qSrc, .prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt))] =>
        Pm (envHd ρ, (envHd (envTl ρ)).1) (envHd (envTl ρ)).2)
      (LRc (liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim
        (compilePureComp Mm (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))))
      (fun ρ (res : (Ty.prod (mapTy (Mm).baseTy rSrc) (.prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt)))).denote) =>
        Qm (envHd ρ, (envHd (envTl ρ)).1) (res.1, res.2.1) res.2.2) Bm := by
  have hSub := (SubstOK.liftCallC_slot Mm (Γ := [qSrc, stTy])
    (Δ := [mapTy (Mm).baseTy qSrc, .prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt))])
    (qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
    envSwapFst2 (.snd (.var (.succ .zero))) (.pair (.var .zero) (.var (.succ .zero))) body body0 hbody hml
    (Pm := fun xr => Pm xr.1 xr.2) (Qm := fun xr vr => Qm xr.1 vr.1 vr.2) hm
    (SessOK.liftRe_ret_pure
      (Q := fun (ρ : Env [mapTy (Mm).baseTy qSrc, .prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt))]) xr =>
        xr = ((envHd ρ, (envHd (envTl ρ)).1), (envHd (envTl ρ)).2))
      (.pair (.pair (.var .zero) (.fst (.var (.succ .zero)))) (.snd (.var (.succ .zero))))
      rfl (Nat.two_pow_pos w) fun ρ _ _ => by rw [env2_eta ρ]; rfl)
    (fun _ _ hp hq => hq ▸ hp) (fun _ _ _ _ hq hy => hq ▸ hy) (Nat.zero_add Bm).le).sessOK
  exact (SessOK.liftRe_bind
    (Qb := fun (ρ : Env [mapTy (Mm).baseTy qSrc, .prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt))])
      (res : (Ty.prod (mapTy (Mm).baseTy rSrc) (.prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt)))).denote) =>
      Qm (envHd ρ, (envHd (envTl ρ)).1) (res.1, res.2.1) res.2.2) hSub
    (SessOK.liftRe_ret_pure
      (Q := fun (ρ' : Env (.prod (.prod (mapTy (Mm).baseTy rSrc) (hybSessStTy ℓ Pt)) (.tbl (saltSlotStAtomTy ℓ Pt)) ::
          [mapTy (Mm).baseTy qSrc, .prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt))]))
        (res : (Ty.prod (mapTy (Mm).baseTy rSrc) (.prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt)))).denote) =>
        Qm (envHd (envTl ρ'), (envHd (envTl (envTl ρ'))).1) (res.1, res.2.1) res.2.2)
      (.pair (.fst (.fst (.var .zero))) (.pair (.snd (.fst (.var .zero))) (.snd (.var .zero))))
      rfl (Nat.two_pow_pos w) fun ρ' hp _ => by have hq := hp.2; rw [env_cons_eta ρ']; exact hq)).conseq
    (B' := Bm) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bm).le

theorem realCrStep_sessOK {capK u : ℕ} :
    SOF (fun ρ : Env [.unit, hybSessStTy ℓ Pt] => HInv(capK, u) (envHd (envTl ρ)))
      (LRc (realCrStep ℓ Pt C Dh encPt encT lam)) (fun _ rs => rs.1 = none ∧ HInv(capK, u + 1) rs.2) 0 :=
  SessOK.liftRe_ret_pure (Q := fun _ (rs : (Ty.prod (.opt (.prod fsSendStT fsRecvStT)) (hybSessStTy ℓ Pt)).denote) =>
      rs.1 = none ∧ HInv(capK, u + 1) rs.2)
    (.pair .none (.var (.succ .zero))) rfl (Nat.two_pow_pos w)
    fun ρ hp _ => by rw [env2_eta ρ]; exact ⟨rfl, HybSessInv.mono (Nat.le_succ u) hp⟩

theorem slotCrStep_sessOK {capK u : ℕ} :
    SOF (fun ρ : Env [.unit, slotSessStTy ℓ Pt] => SInv(capK, u) (envHd (envTl ρ)))
      (LRc (slotCrStep ℓ Pt C Dh encPt encT lam)) (fun _ rs => rs.1 = none ∧ SInv(capK, u + 1) rs.2) 0 :=
  SessOK.liftRe_ret_pure (Q := fun _ (rs : (Ty.prod (.opt (.prod fsSendStT fsRecvStT)) (slotSessStTy ℓ Pt)).denote) =>
      rs.1 = none ∧ SInv(capK, u + 1) rs.2)
    (.pair .none (.var (.succ .zero))) rfl (Nat.two_pow_pos w)
    fun ρ hp _ => by rw [env2_eta ρ]; exact ⟨rfl, SlotSessInv.mono le_rfl (Nat.le_succ u) le_rfl hp⟩

theorem realCsStep_sessOK_le {capK u uMax qR j Bbool Bs128 Bs256 : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (hu : u ≤ uMax) (la : Bool) (ctx : KCtx (Af := Af) (Wdf := Wdf) capK uMax qR j Bbool Bs128 Bs256 opW) :
    ∃ Bcs : ℕ, ShieldLe Bcs (senderKeyBudget (w := w) capK (2 * qR + 4) Bs256 opW) ∧
      SOF (fun ρ : Env [.unit, hybSessStTy ℓ Pt] => HInv(capK, u) (envHd (envTl ρ)))
        (LRc (realCsStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la))
        (fun _ rs => Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧ HInv(capK, u + 1) rs.2) Bcs := by
  obtain ⟨Bcs, hBcs_le, hCs0⟩ := corruptSenderBody_real_sessOK_le (idOf := idOf) (u := u) hu la ctx.hBK opW ctx.hHK ctx.hS
  exact ⟨Bcs, hBcs_le, SessOK.liftCallC_real M0 (Γ := [.unit, stTy]) (.var (.succ .zero))
    (corruptSenderBody Ae ChG 1 1 (2 * qR + 4) la) (corruptSenderBody (Γ := []) Ae ChG 1 1 (2 * qR + 4) la) rfl
    (Pm := fun s => HInv(capK, u) s)
    (Qm := fun _ rs => Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧ HInv(capK, u) rs.2) hCs0
    (SessOK.liftRe_ret_pure (Q := fun (ρ : Env [.unit, hybSessStTy ℓ Pt]) s => s = envHd (envTl ρ))
      (.var (.succ .zero)) rfl (Nat.two_pow_pos w) fun ρ _ _ => by rw [env2_eta ρ]; rfl)
    (fun _ _ hp hs => hs ▸ hp) (fun _ _ _ _ _ hq => ⟨hq.1, HybSessInv.mono (Nat.le_succ u) hq.2⟩) (Nat.zero_add Bcs).le⟩

theorem slotCsStep_sessOK_le {capK u uMax qR j Bbool Bs128 Bs256 : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (hu : u ≤ uMax) (la : Bool) (ctx : KCtx (Af := Af) (Wdf := Wdf) capK uMax qR j Bbool Bs128 Bs256 opW) :
    ∃ Bcs : ℕ, ShieldLe Bcs (senderKeyBudget (w := w) capK (2 * qR + 4) Bs256 opW) ∧
      SOF (fun ρ : Env [.unit, slotSessStTy ℓ Pt] => SInv(capK, u) (envHd (envTl ρ)))
        (LRc (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) (2 * qR + 4) la))
        (fun _ rs => Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧ SInv(capK, u + 1) rs.2) Bcs := by
  obtain ⟨Bcs, hBcs_le, hRealCs⟩ := realCsStep_sessOK_le (u := u) hu la ctx
  let P0 : Env [.unit, slotSessStTy ℓ Pt] → Prop := fun ρ => SInv(capK, u) (envHd (envTl ρ))
  have h1 : SOF P0 (LRc (.ret (.fst (.var (.succ .zero))))) (fun _ hybSt => HInv(capK, u) hybSt) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by have h := hp.1; rw [env2_eta ρ]; exact h
  have h2 := SessOK.liftRe_renameM renSwap2 hRealCs
    (P' := fun ρ' : Env [hybSessStTy ℓ Pt, .unit, slotSessStTy ℓ Pt] => P0 (envTl ρ') ∧ HInv(capK, u) (envHd ρ'))
    (Q' := fun _ (rs : (Ty.prod (.opt fsSendStT) (hybSessStTy ℓ Pt)).denote) =>
      Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧ HInv(capK, u + 1) rs.2)
    (fun ρ' hp hρ' => by
      have hfit0 : ValFitsW w (aEnc ℓ Pt) (hybSessStTy ℓ Pt) (envHd ρ') := by rw [env_cons_eta ρ'] at hρ'; exact hρ'.1
      refine ⟨.cons () (.cons (envHd ρ') .nil), hp.2, ⟨trivial, hfit0, trivial⟩, fun _ v => ?_, fun _ hy => hy⟩
      cases v with | zero => exact Subsingleton.elim _ _ | succ w0 => cases w0 with | zero => rw [env_cons_eta ρ']; rfl | succ w1 => nomatch w1)
  have h3 : SOF (fun ρ'' : Env [.prod (.opt fsSendStT) (hybSessStTy ℓ Pt), hybSessStTy ℓ Pt, .unit, slotSessStTy ℓ Pt] =>
        (P0 (envTl (envTl ρ'')) ∧ HInv(capK, u) (envHd (envTl ρ''))) ∧
        (Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) (envHd ρ'').1 ∧ HInv(capK, u + 1) (envHd ρ'').2))
      (LRc (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ (.succ .zero)))))))))
      (fun _ (out : (Ty.prod (.opt fsSendStT) (slotSessStTy ℓ Pt)).denote) =>
        Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) out.1 ∧ SInv(capK, u + 1) out.2) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ'' hp _ => by
      have htbl : TInv(capK, u + 1) (envHd (envTl (envTl (envTl ρ'')))).2 :=
        fun idx => (hp.1.1.2 idx).mono le_rfl (Nat.le_succ u) le_rfl
      rw [env4_eta ρ'']; exact ⟨hp.2.1, hp.2.2, htbl⟩
  exact ⟨Bcs, hBcs_le, (SessOK.liftRe_bind h1 ((SessOK.liftRe_bind h2 h3).conseq (B' := Bcs)
    (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bcs).le)).conseq (B' := Bcs) (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bcs).le⟩

private abbrev trRetSrcExpr :
    Expr HOps [bt .ct, stTy, .prod (.prod (bt .ad) (bt .msg)) stTy] (.prod (.opt (.prod .nat (bt .ct))) stTy) :=
  let st'0 := Expr.fst (.var (.succ .zero))
  let nextIdx := Expr.add (hsLastSent (.fst (.snd (.var (.succ (.succ .zero)))))) (.nat 1)
  let recE := Expr.pair nextIdx (.pair (.fst (.fst (.var (.succ (.succ .zero)))))
    (.pair (.snd (.fst (.var (.succ (.succ .zero))))) (.pair nextIdx (.var .zero))))
  .pair (.some (.pair nextIdx (.var .zero)))
    (.pair (mkHS (hsB st'0) nextIdx (hsCorrAt st'0) (hsRecvIdx st'0) (hsEnded st'0) (hsWin st'0)
      (hsLf st'0) (.cons recE (hsInTransit st'0)) (hsChalls st'0) (hsNKeys st'0) (hsKeysT st'0)
      (hsCorrKey st'0) (hsSkipped st'0)) (.snd (.var (.succ .zero))))

private abbrev chRetSrcExpr :
    Expr HOps [bt .ct, stTy, .prod (.prod (bt .ad) (.prod (bt .msg) (bt .msg))) stTy] (.prod (.opt (.prod .nat (bt .ct))) stTy) :=
  let st'0 := Expr.fst (.var (.succ .zero))
  let st0 := Expr.fst (.snd (.var (.succ (.succ .zero))))
  let nextIdx := Expr.add (hsLastSent st0) (.nat 1)
  let msg0 := Expr.ite (hsB st0) (.snd (.snd (.fst (.var (.succ (.succ .zero)))))) (.fst (.snd (.fst (.var (.succ (.succ .zero))))))
  let recE := Expr.pair nextIdx (.pair (.fst (.fst (.var (.succ (.succ .zero))))) (.pair msg0 (.pair nextIdx (.var .zero))))
  .pair (.some (.pair nextIdx (.var .zero)))
    (.pair (mkHS (hsB st'0) nextIdx (hsCorrAt st'0) (hsRecvIdx st'0) (hsEnded st'0) (hsWin st'0)
      (hsLf st'0) (.cons recE (hsInTransit st'0)) (.cons nextIdx (hsChalls st'0)) (hsNKeys st'0)
      (hsKeysT st'0) (hsCorrKey st'0) (hsSkipped st'0)) (.snd (.var (.succ .zero))))

omit [SampleableType Pt] in
private theorem trRet_fitsW (v1 : wireSaltCtT.denote) (v2 : (hybSessStTy ℓ Pt).denote)
    (v3 : (Ty.prod (.prod fig8PubAdT PlainT) (hybSessStTy ℓ Pt)).denote)
    (h1w : Fits w 1) (hlsFit : v3.2.1.1.1.1.2 + 1 < 2 ^ w) (hlenFit : v2.1.2.1.1.length + 1 < 2 ^ w) :
    exprFitsW w (aEnc ℓ Pt) (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr M0 (trRetSrcExpr (C := C) (encT := encT) (idOf := idOf)))) (.cons v1 (.cons v2 (.cons v3 .nil))) :=
  ⟨⟨⟨trivial, h1w, hlsFit⟩, trivial⟩,
    ⟨⟨⟨⟨trivial, ⟨trivial, h1w, hlsFit⟩⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
      ⟨⟨⟨⟨⟨trivial, h1w, hlsFit⟩, ⟨trivial, ⟨trivial, ⟨⟨trivial, h1w, hlsFit⟩, trivial⟩⟩⟩⟩,
            trivial, hlenFit⟩, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩

omit [SampleableType Pt] in
private theorem trRetSrcExpr_eval (v1 : wireSaltCtT.denote) (v2 : (hybSessStTy ℓ Pt).denote)
    (v3 : (Ty.prod (.prod fig8PubAdT PlainT) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr M0 (trRetSrcExpr (C := C) (encT := encT) (idOf := idOf)))).eval (.cons v1 (.cons v2 (.cons v3 .nil))) =
    (let nextIdxV := v3.2.1.1.1.1.2 + 1
     (some (nextIdxV, v1), (((((v2.1.1.1.1.1, nextIdxV), v2.1.1.1.2), v2.1.1.2),
       (((nextIdxV, (v3.1.1, (v3.1.2, (nextIdxV, v1)))) :: v2.1.2.1.1, v2.1.2.1.2), v2.1.2.2)), v2.2))) := rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem chEncArg_eval (v1 : (hybSessStTy ℓ Pt).denote)
    (v2 : (Ty.prod (.prod fig8PubAdT (.prod PlainT PlainT)) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0
      (Expr.pair (Γ := [stTy, .prod (.prod (bt .ad) (.prod (bt .msg) (bt .msg))) stTy])
        (.pair (.add (hsLastSent (.fst (.snd (.var (.succ .zero))))) (.nat 1))
          (.pair (.fst (.fst (.var (.succ .zero))))
            (.ite (hsB (.fst (.snd (.var (.succ .zero))))) (.snd (.snd (.fst (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero))))))))
        (.fst (.var .zero))))).eval (.cons v1 (.cons v2 .nil)) =
    ((v2.2.1.1.1.1.2 + 1, (v2.1.1, if v2.2.1.1.1.1.1 = true then v2.1.2.2 else v2.1.2.1)), v1.1) := rfl

omit [SampleableType Pt] in
private theorem chRetSrcExpr_eval (v1 : wireSaltCtT.denote) (v2 : (hybSessStTy ℓ Pt).denote)
    (v3 : (Ty.prod (.prod fig8PubAdT (.prod PlainT PlainT)) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr M0 (chRetSrcExpr (C := C) (encT := encT) (idOf := idOf)))).eval (.cons v1 (.cons v2 (.cons v3 .nil))) =
    (let nextIdxV := v3.2.1.1.1.1.2 + 1; let msgV := if v3.2.1.1.1.1.1 then v3.1.2.2 else v3.1.2.1
     (some (nextIdxV, v1), (((((v2.1.1.1.1.1, nextIdxV), v2.1.1.1.2), v2.1.1.2),
       (((nextIdxV, (v3.1.1, (msgV, (nextIdxV, v1)))) :: v2.1.2.1.1, nextIdxV :: v2.1.2.1.2), v2.1.2.2)), v2.2))) := rfl

omit [SampleableType Pt] in
private theorem chRet_fitsW (v1 : wireSaltCtT.denote) (v2 : (hybSessStTy ℓ Pt).denote)
    (v3 : (Ty.prod (.prod fig8PubAdT (.prod PlainT PlainT)) (hybSessStTy ℓ Pt)).denote)
    (h1w : Fits w 1) (hlsFit : v3.2.1.1.1.1.2 + 1 < 2 ^ w)
    (hlenFit : v2.1.2.1.1.length + 1 < 2 ^ w) (hlenChFit : v2.1.2.1.2.length + 1 < 2 ^ w) :
    exprFitsW w (aEnc ℓ Pt) (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr M0 (chRetSrcExpr (C := C) (encT := encT) (idOf := idOf)))) (.cons v1 (.cons v2 (.cons v3 .nil))) := by
  have hmsgFit : exprFitsW w (aEnc ℓ Pt) (Expr.ite (O := FOps)
      (.fst (.fst (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero)))))))))
      (.snd (.snd (.fst (.var (.succ (.succ .zero)))))) (.fst (.snd (.fst (.var (.succ (.succ .zero)))))))
      (.cons v1 (.cons v2 (.cons v3 .nil))) := by refine ⟨trivial, ?_⟩; split_ifs <;> exact trivial
  exact ⟨⟨⟨trivial, h1w, hlsFit⟩, trivial⟩,
    ⟨⟨⟨⟨trivial, ⟨trivial, h1w, hlsFit⟩⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
      ⟨⟨⟨⟨⟨trivial, h1w, hlsFit⟩, ⟨trivial, ⟨hmsgFit, ⟨⟨trivial, h1w, hlsFit⟩, trivial⟩⟩⟩⟩,
            trivial, hlenFit⟩, ⟨⟨trivial, h1w, hlsFit⟩, trivial, hlenChFit⟩⟩,
        ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩

section SendHyb

variable {ι₀ : Type} {W₀ : OracleSpec.{0, 0} ι₀}
  {I₀ : Iface (fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W₀}
  {St : Type} {OK CallBodyOK NoLoop}
  (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
    (I₀.withSamp (unifSamplers fsStateSampleSort (fun _ => 1)))
    St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
  {capK u jPos mSlot Bgen Benc : ℕ}
  (h1w : Fits w 1) (hu1Fit : Fits w (u + 1)) (hu1MaxNat : u + 1 ≤ maxWNat w)
  (StIn StOut : St → Prop) (hStMono : ∀ s, StIn s → StOut s)
  (sIdeal : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod .nat (bt .ad)) →
    Comp (HybSrcOps ℓ Pt C encT idOf) (I₀.withSamp (unifSamplers fsStateSampleSort (fun _ => 1))) Γ' (bt .ct))
  (sEnc : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod (.prod .nat (bt .ad)) (bt .msg)) →
    Comp (HybSrcOps ℓ Pt C encT idOf) (I₀.withSamp (unifSamplers fsStateSampleSort (fun _ => 1))) Γ' (bt .ct))
  (hNlGen : NoLoop (genUpToBody (I₀ := I₀) (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos))
  (hNlEnc : NoLoop (encIdxBody (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sIdeal (some sEnc)))
  (hGen : CallBodyOK (dom := .prod .nat stTy)
    (fun (ts : (Ty.prod .nat (hybSessStTy ℓ Pt)).denote) s =>
      (ts.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
       KcSlotInv (ℓ := ℓ) (Pt := Pt) capK ((u + 1) * (maxForwardJumps + 1)) (ts.2.1.2.2.1, ts.2.2)) ∧ StIn s)
    (genUpToBody (I₀ := I₀) (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos)
    (fun ts s' st' => (s'.1.1 = ts.2.1.1 ∧ s'.1.2.1 = ts.2.1.2.1 ∧ s'.1.2.2.2 = ts.2.1.2.2.2 ∧
      KcSlotInv (ℓ := ℓ) (Pt := Pt) capK ((u + 1) * (maxForwardJumps + 1)) (s'.1.2.2.1, s'.2)) ∧ StIn st') Bgen)
  (hEnc : CallBodyOK (dom := .prod (.prod .nat (.prod (bt .ad) (bt .msg))) hsTy)
    (fun (d : (Ty.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)).denote) s =>
      (d.1.1 ≤ maxWNat w ∧ Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) d.1.2.1 ∧
       Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2.2 ∧
       (∀ idx mk, d.2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧ StIn s)
    (encIdxBody (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sIdeal (some sEnc))
    (fun _ ct s' => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ StOut s') Benc)

include J h1w hu1Fit StIn StOut hStMono hNlGen hGen in
private theorem txCh_prologue_ok {qSrc : HybSrcTy ℓ Pt}
    {PIn : (mapTy (hybBaseTy (ℓ := ℓ) (Pt := Pt)) qSrc).denote → Prop}
    (guardE : Expr HOps [.prod qSrc stTy] .bool) (hgb : RouterQuerySessOKAsym.pureBoundE guardE = some 0)
    {k : Comp HOps (I₀.withSamp (unifSamplers fsStateSampleSort (fun _ => 1)))
      [stTy, .prod qSrc stTy] (.prod (.opt (.prod .nat (bt .ct))) stTy)}
    (hk : OK (Γ := [stTy, .prod qSrc stTy])
      (fun ρ s => (∃ s₀, ((PIn (envHd (envTl ρ)).1 ∧ HInv(capK, u) (envHd (envTl ρ)).2) ∧ StIn s₀) ∧
          (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
            (compilePureExpr M0 guardE)).eval (envTl ρ) = false) ∧
        ((envHd ρ).1.1 = (envHd (envTl ρ)).2.1.1 ∧ (envHd ρ).1.2.1 = (envHd (envTl ρ)).2.1.2.1 ∧
         HInv(capK, u + 1) (envHd ρ) ∧ StIn s))
      k (fun _ rs s' => (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ HInv(capK, u + 1) rs.2) ∧ StOut s') Benc) :
    CallBodyOK (dom := .prod qSrc stTy) (fun d s => (PIn d.1 ∧ HInv(capK, u) d.2) ∧ StIn s)
      (.ite guardE (.ret (.pair .none (.snd .v0)))
        (.bind (.bind (.ret (.pair (.add (hsLastSent (.fst (.snd .v0))) (.nat 1)) (.snd .v0)))
            (genUpToBody (I₀ := I₀) (Γ := [.prod qSrc stTy]) Ae ChG 1 1 maxForwardJumps jPos)) k))
      (fun _ rs s' => (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ HInv(capK, u + 1) rs.2) ∧ StOut s') (Bgen + Benc) := by
  refine J.toCallBodyOK (J.conseq (B := max 0 (Bgen + Benc)) ?_ (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega))
  refine J.ite_pure guardE hgb (Nat.two_pow_pos w)
    (J.ret_pure _ rfl (Nat.two_pow_pos w) fun ρ s hp => by
      rw [env1_eta ρ]; exact ⟨⟨trivial, HybSessInv.mono (Nat.le_succ u) hp.1.1.2⟩, hStMono _ hp.1.2⟩) ?_
  refine J.bind (Γ := [.prod qSrc stTy]) (a := stTy)
    (Q1 := fun ρ s' st' => s'.1.1 = (envHd ρ).2.1.1 ∧ s'.1.2.1 = (envHd ρ).2.1.2.1 ∧ HInv(capK, u + 1) s' ∧ StIn st') ?_ hk
  refine J.callC_noOps _ _ _ rfl hNlGen rfl hGen ?_ ?_ ?_
  · intro ρ _ hp _; rw [env1_eta ρ]
    exact ⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.add_le_add_right hp.1.1.2.1 1) hu1Fit⟩, trivial⟩
  · intro ρ s hp
    have hls1 : (envHd ρ).2.1.1.1.1.2 + 1 ≤ (u + 1) * (maxForwardJumps + 1) :=
      (Nat.add_le_add_right hp.1.1.2.1 1).trans (Nat.le_mul_of_pos_right (u + 1) (Nat.succ_pos maxForwardJumps))
    rw [env1_eta ρ]; exact ⟨⟨hls1, kcSlotInv_of_hybSessInv (Nat.mul_le_mul_right _ (Nat.le_succ u)) hp.1.1.2⟩, hp.1.2⟩
  · intro ρ s' _ _ hp hq; rw [env1_eta ρ] at hq
    have hsEq : s' = (((envHd ρ).2.1.1, ((envHd ρ).2.1.2.1, (s'.1.2.2.1, (envHd ρ).2.1.2.2.2))), s'.2) := by
      rcases s' with ⟨⟨_, ⟨_, ⟨_, _⟩⟩⟩, _⟩; dsimp only at hq; rw [hq.1.1, hq.1.2.1, hq.1.2.2.1]; rfl
    exact ⟨hq.1.1, hq.1.2.1, hsEq.symm ▸ hybSessInv_of_withKc (Nat.le_succ u) hp.1.1.2 hq.1.2.2.2, hq.2⟩

include J h1w hu1Fit hu1MaxNat StIn StOut hStMono sIdeal sEnc hNlGen hNlEnc hGen hEnc in
private theorem transmitBody_hyb_ok
    (hEncRen : encIdxBody (Γ := [stTy, .prod (.prod (bt .ad) (bt .msg)) stTy]) Ae ChG 1 1 mSlot sIdeal (some sEnc) =
      (encIdxBody (Γ := []) Ae ChG 1 1 mSlot sIdeal (some sEnc)).renameM renId1) :
    CallBodyOK (dom := .prod (.prod (bt .ad) (bt .msg)) stTy)
      (fun (d : (Ty.prod (.prod fig8PubAdT PlainT) (hybSessStTy ℓ Pt)).denote) s =>
        ((SatAd(capK) d.1.1 ∧ SatPl(capK) d.1.2) ∧ HInv(capK, u) d.2) ∧ StIn s)
      (transmitBody (I₀ := I₀) (Γ := []) Ae ChG 1 1 maxForwardJumps jPos mSlot sIdeal (some sEnc))
      (fun _ rs s' => (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ HInv(capK, u + 1) rs.2) ∧ StOut s')
      (Bgen + Benc) := by
  dsimp only [transmitBody, CryptoGames.FSAEAD.Thm5.Costed.genUpToC, CryptoGames.FSAEAD.Thm5.Costed.callC]
  refine txCh_prologue_ok (qSrc := .prod (bt .ad) (bt .msg))
    (PIn := fun p => SatAd(capK) p.1 ∧ SatPl(capK) p.2)
    J h1w hu1Fit StIn StOut hStMono hNlGen hGen (hsEnded (.fst (.snd .v0))) rfl ?_
  refine J.conseq (J.bind (Q1 := fun _ ct st' => SatCt(capK) ct ∧ StOut st') ?_ ?_) (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.add_zero Benc).le
  · refine J.callC_noOps _ _ _ hEncRen hNlEnc rfl hEnc ?_ ?_ (fun _ _ _ _ _ hq => hq)
    · intro ρ _ hp _; rcases hp.1 with ⟨_, hP⟩; rw [env2_eta ρ]
      exact ⟨⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.add_le_add_right hP.1.1.2.1 1) hu1Fit⟩, trivial⟩, trivial⟩
    · intro ρ s hp; rcases hp.1 with ⟨_, hP⟩; rcases hp.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, h10, _, _⟩
      rw [env2_eta ρ]; exact ⟨⟨(Nat.add_le_add_right hP.1.1.2.1 1).trans hu1MaxNat, hP.1.1.1.1, hP.1.1.1.2, h10⟩, hp.2.2.2.2⟩
  · refine J.ret_noOps (trRetSrcExpr (C := C) (encT := encT) (idOf := idOf)) rfl ?_ ?_
    · intro ρ _ hp _; rcases hp.1 with ⟨_, hA⟩; rcases hA.1 with ⟨_, hP⟩
      have hlsFit := lt_of_le_of_lt (Nat.add_le_add_right hP.1.1.2.1 1) hu1Fit
      have hlenFit := lt_of_le_of_lt (Nat.succ_le_succ (congrArg Prod.fst hA.2.2.1 ▸ hP.1.1.2.2.2.2.2.2.1)) hu1Fit
      rcases ρ with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩; exact trRet_fitsW v1 v2 v3 h1w hlsFit hlenFit
    · intro ρ s hp; rcases hp.1 with ⟨_, hA⟩; rcases hA.1 with ⟨_, hP⟩
      have hnext := Nat.add_le_add_right hP.1.1.2.1 1
      have hlen : (envHd (envTl ρ)).1.2.1.1.length ≤ u := congrArg Prod.fst hA.2.2.1 ▸ hP.1.1.2.2.2.2.2.2.1
      have hinv' := hybSessInv_of_tx_cons hA.2.2.2.1 hnext hlen hP.1.1.1.1 hP.1.1.1.2 hp.2.1
      have hct := hp.2.1; have hst := hp.2.2
      rcases ρ with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩
      exact Eq.mp (congrArg (fun x : (Ty.prod (.opt lctT) (hybSessStTy ℓ Pt)).denote =>
          (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) x.1 ∧ HInv(capK, u + 1) x.2) ∧ StOut s)
        (trRetSrcExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) v1 v2 v3).symm)
        ⟨⟨⟨hnext, hct⟩, hinv'⟩, hst⟩

include J h1w hu1Fit hu1MaxNat StIn StOut hStMono sIdeal sEnc hNlGen hNlEnc hGen hEnc in
private theorem challengeBody_hyb_ok
    (hEncRen : encIdxBody (Γ := [stTy, .prod (.prod (bt .ad) (.prod (bt .msg) (bt .msg))) stTy]) Ae ChG 1 1 mSlot sIdeal (some sEnc) =
      (encIdxBody (Γ := []) Ae ChG 1 1 mSlot sIdeal (some sEnc)).renameM renId1) :
    CallBodyOK (dom := .prod (.prod (bt .ad) (.prod (bt .msg) (bt .msg))) stTy)
      (fun (d : (Ty.prod (.prod fig8PubAdT (.prod PlainT PlainT)) (hybSessStTy ℓ Pt)).denote) s =>
        ((SatAd(capK) d.1.1 ∧ SatPl(capK) d.1.2.1 ∧ SatPl(capK) d.1.2.2) ∧ HInv(capK, u) d.2) ∧ StIn s)
      (challengeBody (I₀ := I₀) (Γ := []) Ae ChG 1 1 maxForwardJumps jPos mSlot sIdeal (some sEnc))
      (fun _ rs s' => (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ HInv(capK, u + 1) rs.2) ∧ StOut s')
      (Bgen + Benc) := by
  dsimp only [challengeBody, CryptoGames.FSAEAD.Thm5.Costed.genUpToC, CryptoGames.FSAEAD.Thm5.Costed.callC]
  refine txCh_prologue_ok (qSrc := .prod (bt .ad) (.prod (bt .msg) (bt .msg)))
    (PIn := fun p => SatAd(capK) p.1 ∧ SatPl(capK) p.2.1 ∧ SatPl(capK) p.2.2)
    J h1w hu1Fit StIn StOut hStMono hNlGen hGen
    (orE (hsEnded (.fst (.snd .v0))) (CryptoGames.FSAEAD.Thm5.Costed.isSomeE (hsCorrAt (.fst (.snd .v0))))) rfl ?_
  refine J.conseq (J.bind (Q1 := fun _ ct st' => SatCt(capK) ct ∧ StOut st') ?_ ?_) (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.add_zero Benc).le
  · refine J.callC_noOps _ _ _ hEncRen hNlEnc rfl hEnc ?_ ?_ (fun _ _ _ _ _ hq => hq)
    · intro ρ _ hp _; rcases hp.1 with ⟨_, hP⟩
      have hlsFit := lt_of_le_of_lt (Nat.add_le_add_right hP.1.1.2.1 1) hu1Fit
      rw [env2_eta ρ]; refine ⟨⟨⟨trivial, h1w, hlsFit⟩, trivial, trivial, ?_⟩, trivial⟩; split_ifs <;> exact trivial
    · intro ρ s hp; rcases hp.1 with ⟨_, hP⟩; rcases hp.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, h10, _, _⟩
      have hnext := (Nat.add_le_add_right hP.1.1.2.1 1).trans hu1MaxNat
      have had := hP.1.1.1.1; have hm0 := hP.1.1.1.2.1; have hm1 := hP.1.1.1.2.2; have hst := hp.2.2.2.2
      rcases ρ with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩
      have hmsg : SatPl(capK) (if v2.2.1.1.1.1.1 = true then v2.1.2.2 else v2.1.2.1) := by cases v2.2.1.1.1.1.1 <;> assumption
      exact Eq.mp (congrArg (fun d : (Ty.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)).denote =>
          (d.1.1 ≤ maxWNat w ∧ SatAd(capK) d.1.2.1 ∧ SatPl(capK) d.1.2.2 ∧
            (∀ idx mk, d.2.2.2.1.2 idx = some mk → SatBV(capK) mk)) ∧ StIn s)
        (chEncArg_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) v1 v2).symm)
        ⟨⟨hnext, had, hmsg, h10⟩, hst⟩
  · refine J.ret_noOps (chRetSrcExpr (C := C) (encT := encT) (idOf := idOf)) rfl ?_ ?_
    · intro ρ _ hp _; rcases hp.1 with ⟨_, hA⟩; rcases hA.1 with ⟨_, hP⟩; have hinv0 := hP.1.1.2
      have hlsFit := lt_of_le_of_lt (Nat.add_le_add_right hinv0.1 1) hu1Fit
      have hlenFit := lt_of_le_of_lt (Nat.succ_le_succ (congrArg Prod.fst hA.2.2.1 ▸ hinv0.2.2.2.2.2.1)) hu1Fit
      have hlenChFit := lt_of_le_of_lt (Nat.succ_le_succ (congrArg Prod.snd hA.2.2.1 ▸ hinv0.2.2.2.2.2.2.1)) hu1Fit
      rcases ρ with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩; exact chRet_fitsW v1 v2 v3 h1w hlsFit hlenFit hlenChFit
    · intro ρ s hp; rcases hp.1 with ⟨_, hA⟩; rcases hA.1 with ⟨_, hP⟩; have hinv0 := hP.1.1.2
      have hnext := Nat.add_le_add_right hinv0.1 1
      have hlen : (envHd (envTl ρ)).1.2.1.1.length ≤ u := congrArg Prod.fst hA.2.2.1 ▸ hinv0.2.2.2.2.2.1
      have hlenCh : (envHd (envTl ρ)).1.2.1.2.length ≤ u := congrArg Prod.snd hA.2.2.1 ▸ hinv0.2.2.2.2.2.2.1
      have hmsg : SatPl(capK) (if (envHd (envTl (envTl ρ))).2.1.1.1.1.1
          then (envHd (envTl (envTl ρ))).1.2.2 else (envHd (envTl (envTl ρ))).1.2.1) := by
        split_ifs <;> [exact hP.1.1.1.2.2; exact hP.1.1.1.2.1]
      have hinv' := hybSessInv_of_ch_cons hA.2.2.2.1 hnext hlen hlenCh hP.1.1.1.1 hmsg hp.2.1
      have hct := hp.2.1; have hst := hp.2.2
      rcases ρ with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩
      exact Eq.mp (congrArg (fun x : (Ty.prod (.opt lctT) (hybSessStTy ℓ Pt)).denote =>
          (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) x.1 ∧ HInv(capK, u + 1) x.2) ∧ StOut s)
        (chRetSrcExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) v1 v2 v3).symm)
        ⟨⟨⟨hnext, hct⟩, hinv'⟩, hst⟩

end SendHyb

theorem realTrStep_sessOK_le {capK u jPos mSlot uMax qR j Bbool Bs128 Bs256 : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (hu : u ≤ uMax) (hjPos : Fits w jPos) (hmSlot1 : Fits w (mSlot + 1))
    (ctx : KCtx (Af := Af) (Wdf := Wdf) capK uMax qR j Bbool Bs128 Bs256 opW) :
    ∃ Btr : ℕ, ShieldLe Btr (realTrStepBudget (idOf := idOf) (w := w) capK Bs128 Bs256 opW) ∧
      SOF (fun ρ : Env [.prod fig8PubAdT PlainT, hybSessStTy ℓ Pt] =>
          SatAd(capK) (envHd ρ).1 ∧ SatPl(capK) (envHd ρ).2 ∧ HInv(capK, u) (envHd (envTl ρ)))
        (LRc (realTrStep ℓ Pt C Dh encPt encT idOf lam jPos mSlot))
        (fun _ rs => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ HInv(capK, u + 1) rs.2) Btr := by
  have hF := budgetFits_of_router hu ctx.hBK
  obtain ⟨Bgen, hBgen_le, hGen0⟩ := genUpToBody_real_sessOK_le (idOf := idOf)
    (lim := (u + 1) * (maxForwardJumps + 1)) (jPos := jPos) hF.hLim hjPos ctx.hBK opW ctx.hHK ctx.hS
  obtain ⟨Benc, hBenc_le, hEnc0⟩ := encIdxBody_real_sessOK_le (mSlot := mSlot) hmSlot1 ctx
  have hBody := transmitBody_hyb_ok (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf))
    hF.h1w hF.hU1 (le_maxWNat_of_fits hF.hU1) (fun _ => True) (fun _ => True) (fun _ h => h)
    sIdealR (fun x => sIdealR (.fst x)) trivial trivial
    (SessOK.conseq hGen0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl)
    (SessOK.conseq hEnc0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl) rfl
  exact ⟨Bgen + Benc, ⟨Nat.add_le_add hBgen_le.out hBenc_le.out⟩,
    liftRealHybStep_call0 (qSrc := .prod (bt .ad) (bt .msg)) (rSrc := .opt (.prod .nat (bt .ct)))
      (Pm := fun d => SatAd(capK) d.1.1 ∧ SatPl(capK) d.1.2 ∧ HInv(capK, u) d.2)
      (Qm := fun _ rs => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ HInv(capK, u + 1) rs.2) _ _ rfl
      (SessOK.conseq hBody (fun _ h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2⟩, trivial⟩) (fun _ _ _ h => h.1) le_rfl)⟩

theorem slotTrStep_sessOK_le {capK u N uMax qR j Bbool Bs128 Bs256 : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (nf : Bool) (hu : u ≤ uMax) (hN1 : Fits w (N + 1))
    (ctx : KCtx (Af := Af) (Wdf := Wdf) capK uMax qR j Bbool Bs128 Bs256 opW) :
    ∃ Btr : ℕ, ShieldLe Btr (slotTrStepBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW) ∧
      SOF (fun ρ : Env [.prod fig8PubAdT PlainT, slotSessStTy ℓ Pt] =>
          SatAd(capK) (envHd ρ).1 ∧ SatPl(capK) (envHd ρ).2 ∧ SInv(capK, u) (envHd (envTl ρ)))
        (LRc (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N))
        (fun _ rs => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ SInv(capK, u + 1) rs.2) Btr := by
  have hF := budgetFits_of_router hu ctx.hBK
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  obtain ⟨Bgen, hBgen_le, hGen0⟩ := slotGenUpTo_callOK (u := u) (jPos := N) nf hF.hLim (lt_of_le_of_lt (Nat.le_succ N) hN1) ctx
  obtain ⟨Benc, hBenc_le, hEnc0⟩ := encIdxBody_slot_substOK_le (u := u) (mSlot := N) nf hu hN1 ctx
  have hBody := transmitBody_hyb_ok (slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl)
    hF.h1w hF.hU1 (le_maxWNat_of_fits hF.hU1) (TInv(capK, u)) (TInv(capK, u + 1))
    (fun _ h idx => (h idx).mono le_rfl (Nat.le_succ u) le_rfl) sIdealS sEncS
    (multiMacroBundle_noMLoops _ rfl) (multiMacroBundle_noMLoops _ rfl) hGen0 hEnc0 rfl
  exact ⟨Bgen + Benc, ⟨Nat.add_le_add hBgen_le.out hBenc_le.out⟩,
    (liftSlotHybStep_call0 (qSrc := .prod (bt .ad) (bt .msg)) (rSrc := .opt (.prod .nat (bt .ct))) nf (2 * qR + 4)
      (transmitBody Ae ChG 1 1 maxForwardJumps N N sIdealS (some sEncS))
      (transmitBody (Γ := []) Ae ChG 1 1 maxForwardJumps N N sIdealS (some sEncS))
      rfl (multiMacroBundle_noMLoops _ rfl)
      (Pm := fun d s => ((SatAd(capK) d.1.1 ∧ SatPl(capK) d.1.2) ∧ HInv(capK, u) d.2) ∧ TInv(capK, u) s)
      (Qm := fun _ rs s' => (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ HInv(capK, u + 1) rs.2) ∧ TInv(capK, u + 1) s')
      (hBody _)).conseq
      (fun _ hp => ⟨⟨⟨hp.1, hp.2.1⟩, hp.2.2.1⟩, hp.2.2.2⟩) (fun _ _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩) le_rfl⟩

theorem realChStep_sessOK_le {capK u jPos mSlot uMax qR j Bbool Bs128 Bs256 : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (hu : u ≤ uMax) (hjPos : Fits w jPos) (hmSlot1 : Fits w (mSlot + 1))
    (ctx : KCtx (Af := Af) (Wdf := Wdf) capK uMax qR j Bbool Bs128 Bs256 opW) :
    ∃ Bch : ℕ, ShieldLe Bch (realTrStepBudget (idOf := idOf) (w := w) capK Bs128 Bs256 opW) ∧
      SOF (fun ρ : Env [.prod fig8PubAdT (.prod PlainT PlainT), hybSessStTy ℓ Pt] =>
          SatAd(capK) (envHd ρ).1 ∧ SatPl(capK) (envHd ρ).2.1 ∧ SatPl(capK) (envHd ρ).2.2 ∧ HInv(capK, u) (envHd (envTl ρ)))
        (LRc (realChStep ℓ Pt C Dh encPt encT idOf lam jPos mSlot))
        (fun _ rs => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ HInv(capK, u + 1) rs.2) Bch := by
  have hF := budgetFits_of_router hu ctx.hBK
  obtain ⟨Bgen, hBgen_le, hGen0⟩ := genUpToBody_real_sessOK_le (idOf := idOf)
    (lim := (u + 1) * (maxForwardJumps + 1)) (jPos := jPos) hF.hLim hjPos ctx.hBK opW ctx.hHK ctx.hS
  obtain ⟨Benc, hBenc_le, hEnc0⟩ := encIdxBody_real_sessOK_le (mSlot := mSlot) hmSlot1 ctx
  have hBody := challengeBody_hyb_ok (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf))
    hF.h1w hF.hU1 (le_maxWNat_of_fits hF.hU1) (fun _ => True) (fun _ => True) (fun _ h => h)
    sIdealR (fun x => sIdealR (.fst x)) trivial trivial
    (SessOK.conseq hGen0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl)
    (SessOK.conseq hEnc0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl) rfl
  exact ⟨Bgen + Benc, ⟨Nat.add_le_add hBgen_le.out hBenc_le.out⟩,
    liftRealHybStep_call0 (qSrc := .prod (bt .ad) (.prod (bt .msg) (bt .msg))) (rSrc := .opt (.prod .nat (bt .ct)))
      (Pm := fun d => SatAd(capK) d.1.1 ∧ SatPl(capK) d.1.2.1 ∧ SatPl(capK) d.1.2.2 ∧ HInv(capK, u) d.2)
      (Qm := fun _ rs => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ HInv(capK, u + 1) rs.2) _ _ rfl
      (SessOK.conseq hBody (fun _ h => ⟨⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩, trivial⟩) (fun _ _ _ h => h.1) le_rfl)⟩

theorem slotChStep_sessOK_le {capK u N uMax qR j Bbool Bs128 Bs256 : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (nf : Bool) (hu : u ≤ uMax) (hN1 : Fits w (N + 1))
    (ctx : KCtx (Af := Af) (Wdf := Wdf) capK uMax qR j Bbool Bs128 Bs256 opW) :
    ∃ Bch : ℕ, ShieldLe Bch (slotTrStepBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW) ∧
      SOF (fun ρ : Env [.prod fig8PubAdT (.prod PlainT PlainT), slotSessStTy ℓ Pt] =>
          SatAd(capK) (envHd ρ).1 ∧ SatPl(capK) (envHd ρ).2.1 ∧ SatPl(capK) (envHd ρ).2.2 ∧ SInv(capK, u) (envHd (envTl ρ)))
        (LRc (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N))
        (fun _ rs => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ SInv(capK, u + 1) rs.2) Bch := by
  have hF := budgetFits_of_router hu ctx.hBK
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  obtain ⟨Bgen, hBgen_le, hGen0⟩ := slotGenUpTo_callOK (u := u) (jPos := N) nf hF.hLim (lt_of_le_of_lt (Nat.le_succ N) hN1) ctx
  obtain ⟨Benc, hBenc_le, hEnc0⟩ := encIdxBody_slot_substOK_le (u := u) (mSlot := N) nf hu hN1 ctx
  have hBody := challengeBody_hyb_ok (slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl)
    hF.h1w hF.hU1 (le_maxWNat_of_fits hF.hU1) (TInv(capK, u)) (TInv(capK, u + 1))
    (fun _ h idx => (h idx).mono le_rfl (Nat.le_succ u) le_rfl) sIdealS sEncS
    (multiMacroBundle_noMLoops _ rfl) (multiMacroBundle_noMLoops _ rfl) hGen0 hEnc0 rfl
  exact ⟨Bgen + Benc, ⟨Nat.add_le_add hBgen_le.out hBenc_le.out⟩,
    (liftSlotHybStep_call0 (qSrc := .prod (bt .ad) (.prod (bt .msg) (bt .msg))) (rSrc := .opt (.prod .nat (bt .ct))) nf (2 * qR + 4)
      (challengeBody Ae ChG 1 1 maxForwardJumps N N sIdealS (some sEncS))
      (challengeBody (Γ := []) Ae ChG 1 1 maxForwardJumps N N sIdealS (some sEncS))
      rfl (multiMacroBundle_noMLoops _ rfl)
      (Pm := fun d s => ((SatAd(capK) d.1.1 ∧ SatPl(capK) d.1.2.1 ∧ SatPl(capK) d.1.2.2) ∧ HInv(capK, u) d.2) ∧ TInv(capK, u) s)
      (Qm := fun _ rs s' => (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ HInv(capK, u + 1) rs.2) ∧ TInv(capK, u + 1) s')
      (hBody _)).conseq
      (fun _ hp => ⟨⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2.1⟩, hp.2.2.2.2⟩) (fun _ _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩) le_rfl⟩

end

end HybMonadicSubroutines

end Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsA
