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
public import Computational.Proofs.WordRAM.Session.RedFSAuthPkg  -- proof-setup: allow-public-import RouterQueryCert appears in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsA  -- proof-setup: allow-public-import shared SR-10 router step budgets and certificates
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge
import Computational.Proofs.WordRAM.Session.LiftReTabledSOK

/-!
# SR-10 Router Step Regime Functor — Part B (`Dl`, `Ij`, `runLazyPubSess`, & `RouterQueryCert`)

**Not trusted.** Compact unified certificates for `deliverBody`, `injectBody`, `lPubOfExpr`,
`runLazyPubSess`, `routerQueryMacro_sessOK`, and `RedFSAuthPkg.RouterQueryCert`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Costed (bt fsSig fsStateSampleSort rrTy)
open CryptoGames.FSAEAD.Thm5.Costed (anyInTransitBody anyInTransitE callE challsContainsBody
  deliverBody eqME findInTransitBody findInTransitE hsB hsChalls hsCorrAt hsCorrKey hsEnded
  hsInTransit hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped hsTy hsWin injectBody
  isCompromisedE maxNatE mkHS orE recIdx recMsg recTy receiveBody removeFromTransitBody
  removeFromTransitE stTy)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops PlainT Sig Ty Var atomicFig8Ops atomicFsOps
  atomicSessionOps atomicSig fig8HdrT fig8PubAdT fsRecvStT fsRrT fsSendStT fsaeadHeaderIface
  lctT lpubT slotAdT unifSamplers wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsB

open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compilePureExpr
  mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadRDecExpr aeadREncExpr chainGenExpr
  clampedProtoSignalCodec eqPlainExpr lPubOfExpr opPure sampleIdealComp)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (ensureSessInit exprWk1
  hybSessStTy initRealSessComp initSlotSessComp liftFsExpr mapRrWithPubExpr realChStep
  realCrStep realCsStep realDlStep realIjStep realTrStep renId1 renId2 renUnit2
  routerQueryMacro routerStTy runLazyPubSess saltSlotStAtomTy slotChStep slotCrStep
  slotCsStep slotDlStep slotIjStep slotOtccaImpl slotSessStTy slotTrStep toFsTag)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge (HybExprOK HybJudge
  realHybJudge slotHybJudge)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_ret_of_qFree
  liftReX SessOK.liftRe_bind SessOK.liftRe_query)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReExprSOK (aWorkL)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_caseOpt_any
  SessOK.liftRe_ite_any SessOK.liftRe_renameM SessOK.ret_dest)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget HybSessInv
  RouterHooks RouterStInv SaltSlotInv SlotSessInv caps_ofCaps ensureSessInit_sessOK
  eqPlainExpr_sessOK fig8PubAdShp fits_maxWNat hybRecShp initRealSessComp_sessOK
  initSlotSessComp_sessOK lPubOfExpr_sessOK le_maxWNat_of_fits lpubShp maxWNat ofCaps
  ofCaps_le wireSaltCtShp SessOK.liftReE_letE SessOK.liftReE_renameM SessOK.liftRe_renId1
  SessOK.liftRe_renId2)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (AeadKDecSessOK
  HybHsAtomTy HybRecAtomTy SessOK.liftRe_ret_pure SessOK.shieldB ShieldLe
  aeadKDecAsymBudget aeadKDecExpr_asym_sessOK anyInTransitAsymBudget
  anyInTransitBody_asym_sessOK findInTransitAsymBudget findInTransitBody_asym_sessOK
  hybHsShp hybSessShp optMax2 pureBoundE removeFromTransitBody_sessOK sat_hybHsShp_of_inv
  sat_hybSessShp_of_inv)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen (HybSessInv.mono HybSrcOps
  HybSrcTy SessOK.liftRe_ret_noOps env_cons_eta multiMacroBundle_noMLoops senderKeyBudget)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst (SessOK.liftCallE
  compilePureExpr_renameM_eq)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftReE_pair)
open Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsA (BudgetFits KCtx KQCtx
  budgetFits_of_router env1_eta env2_eta env3_eta env4_eta env5_eta
  hybSessInv_of_flags_recvIdx liftRealHybStep_call0 liftSlotHybStep_call0
  realChStep_sessOK_le realCrStep_sessOK realCsStep_sessOK_le realTrStepBudget
  realTrStep_sessOK_le receiveBody_of_kd_real_sessOK_le receiveBody_of_kd_slot_substOK_le
  receiveRealOfKdBudget receiveSlotOfKdBudget sDecS sessOK_of_comp_eq slotChStep_sessOK_le
  slotCrStep_sessOK slotCsStep_sessOK_le slotTrStepBudget slotTrStep_sessOK_le)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (BaseSampBounds
  SessOK.liftPureOp SessOK.liftReE_and SessOK.liftReE_iteU SessOK.liftReE_not
  liftFsExpr_renameM saltSlotShp sat_saltSlotShp_of_inv sessOK_of_false valFitsW_bv128
  valFitsW_bv256)

/-! ### 1. Top-Level Budget & Soundness Witness Helpers (Exported via `RouterQuerySessOK`) -/

theorem FsMultiRouterBudget.mono_K {w K₁ K₂ u ℓ qR j : ℕ}
    (hlo : 9 * ℓ + 4096 ≤ K₁) (hK : K₁ ≤ K₂) (h : FsMultiRouterBudget w K₂ u ℓ qR j) :
    FsMultiRouterBudget w K₁ u ℓ qR j := by
  rcases h with ⟨h1, _, h3, h4, h5⟩
  refine ⟨h1, hlo, ?_, h4, h5⟩
  have ha : K₁ + ℓ ≤ K₂ + ℓ := Nat.add_le_add_right hK ℓ
  have hb : 8 * K₁ + ℓ + 4096 ≤ 8 * K₂ + ℓ + 4096 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hK) ℓ) 4096
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add
    (Nat.mul_le_mul_left 768 ha) (Nat.mul_le_mul_left (16 * w) hb))) h3

/-- Monotonicity-enabled `RouterHooks.Sound` against `sessWireAnsA`. -/
theorem routerHooks_sound_of_sessWireAnsA_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [MainSecurity.OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : Computational.Proofs.ReductionDsl.OpQuery.WireBij W I)
    (hw0 : 0 < w) {capPrim capQ capNat : ℕ}
    (hKlo : 8 * ℓ ≤ capPrim) (hK512 : 512 ≤ capPrim) (hPQ : capPrim ≤ capQ) (hQfit : Fits w capQ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hA_prim : ∀ g x y, A (.inl g) x y →
      Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessWireAnsA hI capPrim (.inl g) x y)
    (hpureW : ∀ (p : ReductionDsl.AtomicPureOp) s x,
      Sat (aEnc ℓ Pt) _ s x → ValFitsW w (aEnc ℓ Pt) _ x →
      Wd.f (.inl (.inl (.inl (.inl p)))) x ≤ opW (.inl (.inl p)) s)
    (htblW : ∀ (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (h : (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT
        decT lam (.inl (.inl o))).isSome = true) s x,
      Sat (aEnc ℓ Pt) _ s x → ValFitsW w (aEnc ℓ Pt) _ x →
      Wd.q (.inl ⟨.inl (.inl o), h⟩) x ≤ opW o s) :
    (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capQ capNat opW).Sound I hw0 (aEnc ℓ Pt) A Wd :=
  Computational.Proofs.WordRAM.Session.SlotOtccaSessOK.mkFig8CapHooks_sound_of_sessWireAnsA
    hI hw0 (hKlo.trans hPQ) (hK512.trans hPQ) hQfit hPt opW
    (fun g x y hy => (hA_prim g x y hy).trans hPQ) hpureW htblW

/-- Concrete `BaseSampBounds` witness for `sessDynKit` (`Bbool = Bs128 = Bs256 = 6`). -/
theorem baseSampBounds_sessDynKit {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (M : MainSecurity.RAMMacros)
    {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) w (by omega)))}
    (hfin : Computational.Proofs.WordRAM.Compile.GsuppFiniteA.GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt) w (by omega))) Af)
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))) :
    BaseSampBounds (hw0 := by omega) Af
      (Computational.Proofs.WordRAM.Session.Fig8AstOps.sessDynKit hw64 hw192 M hfin qc).W 6 6 6 where
  wBool := le_rfl
  w128 := le_rfl
  w256 := le_rfl
  fit128 y _ := valFitsW_bv128
    (lt_of_lt_of_le (by decide : 128 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)) y
  fit256 y _ := valFitsW_bv256
    (lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)) y

section RouterImpl

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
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

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "I0" => fsaeadHeaderIface ℓ Pt
local notation "SOF" => SessOK w (aEnc ℓ Pt) Af Wdf
local notation "LRc" => liftReC C K Dh encPt encT decT lam I0 hw0
local notation "LRe" => liftReE C K Dh encPt encT decT lam I0 hw0
local notation "HOps" => HybSrcOps ℓ Pt C encT idOf
local notation "Ae" => lAeadR C clampedProtoSignalCodec ℓ encT idOf
local notation "ChG" => lChainPRG C.F
local notation "M0" => prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
local notation "SatPl(" K ")" => Sat (aEnc ℓ Pt) PlainT (K + 2, K)
local notation "SatOPl(" K ")" => Sat (aEnc ℓ Pt) (Ty.opt PlainT) (K + 2, K)
local notation "SatAd(" K ")" => Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp K (maxWNat w))
local notation "SatCt(" K ")" => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp K)
local notation "SatLct(" K ")" => Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp K)
local notation "SatRr(" K ", " u ")" =>
  Sat (aEnc ℓ Pt) (Ty.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (K + 2, K)))
local notation "HInv(" K ", " u ")" => HybSessInv K u (maxWNat w)
local notation "SInv(" K ", " u ")" => SlotSessInv K u (maxWNat w)
private theorem retP (Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam I0)
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam I0 w hw0)))
    (Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam I0)
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam I0 w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} (e : Expr FOps Γ t)
    {m : ℕ} (hb : pureBoundE e = some m) (hm : Fits w m)
    (hQ : ∀ ρ, P ρ → Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SessOK w (aEnc ℓ Pt) Af Wdf P (LRc (.ret e)) Q 0 :=
  SessOK.liftRe_ret_pure e hb hm hQ


abbrev tblInvB (K u : ℕ) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) : Prop :=
  ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) K u (maxWNat w) (tbl idx)

local notation "TInv(" K ", " u ")" => tblInvB (ℓ := ℓ) (w := w) (Pt := Pt) K u
abbrev routerHookSound (capK : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : Prop :=
  (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf

local notation "RH(" capK ", " opW ")" =>
  routerHookSound (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0)
    (Af := Af) (Wdf := Wdf) capK opW

/-! ### 2. Public `Dl`/`Ij`/`lPub`/Router Budget & Predicate Definitions -/

/-- Closed `0 * capQ` budget for `eqPlainExpr` (`PlainT × PlainT → Bool`) at `capK`. -/
@[expose] def eqPlainBudget (capK : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  aWorkL w (RouterHooks capK (maxWNat w) opW)
    (.cons ((capK + 2, capK), (capK + 2, capK)) .nil)
    (liftFsExpr (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))

/-- Closed `Bkd`-parameterized budget for `realDlStep`. -/
@[expose] def realDlStepOfKdBudget (capK capQ uMax qR Bs256 Bkd : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  findInTransitAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR opW +
    receiveRealOfKdBudget (w := w) capK capQ Bs256 Bkd opW +
    eqPlainBudget (w := w) capK opW

/-- Closed `Bkd`-parameterized budget for `slotDlStep`. -/
@[expose] def slotDlStepOfKdBudget (capK capQ uMax qR Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  findInTransitAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR opW +
    receiveSlotOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW +
    eqPlainBudget (w := w) capK opW

/-- Closed `Bkd`-parameterized budget for `realIjStep`. -/
@[expose] def realIjStepOfKdBudget (capK capQ uMax qR Bs256 Bkd : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  anyInTransitAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR opW +
    receiveRealOfKdBudget (w := w) capK capQ Bs256 Bkd opW

/-- Closed `Bkd`-parameterized budget for `slotIjStep`. -/
@[expose] def slotIjStepOfKdBudget (capK capQ uMax qR Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  anyInTransitAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR opW +
    receiveSlotOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW

/-- Bounded-query `RouterStInv` pairing `u ≤ uMax + 1` with `RouterStInv capK u (maxWNat w)`. -/
@[expose] def RouterBoundedInv (capK uMax u : ℕ) (rSt : (routerStTy ℓ Pt).denote) : Prop :=
  u ≤ uMax + 1 ∧ RouterStInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) rSt

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem routerBoundedInv_init (capK uMax : ℕ) :
    RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax 0
      (fun _ => (false, none), fun _ => (false, none)) :=
  ⟨Nat.zero_le _, ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩⟩

/-- Budget for `lPubOfExpr` at blob cap `capPub`. -/
@[expose] def lPubZeroBudget (capPub : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  aWorkL w (RouterHooks capPub (maxWNat w) opW) (.cons (wireSaltCtShp capPub) .nil)
    (liftFsExpr (lPubOfExpr ℓ Pt C encT (.var .zero)))

/-- Input shape precondition for non-target (`x.1 ≠ j`) router queries. -/
@[expose] def LocalRouterIn (capK capIn : ℕ) :
    (g : FSHdrTag) → ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote → Prop
  | .tr, x2 => SatAd(capK) (x2.1, x2.2.1) ∧ SatPl(capK) x2.2.2
  | .ch, x2 => SatAd(capK) (x2.1, x2.2.1.1) ∧ SatPl(capK) x2.2.1.2 ∧ SatPl(capK) x2.2.2.2
  | .cs, _ | .cr, _ => True
  | .dl, x2 | .ij, x2 =>
      Sat (aEnc ℓ Pt) fig8HdrT (ofCaps (max capK (capIn + 72)) 0 (maxWNat w) fig8HdrT) x2.1 ∧
      SatLct(capIn) x2.2

/-- Output shape + `lPubOfExpr` functional postcondition for non-target router queries. -/
@[expose] def LocalRouterOut (capK capIn : ℕ) :
    (g : FSHdrTag) → ℕ →
      ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop
  | .tr, u, _, y1 | .ch, u, _, y1 => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) y1
  | .cs, _, _, y1 => Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) y1
  | .cr, _, _, y1 => y1 = none
  | .dl, u, x2, y1 | .ij, u, x2, y1 =>
      Sat (aEnc ℓ Pt) (.opt (fsRrT (.prod lpubT PlainT)))
        ((), ((u + 1) * (maxForwardJumps + 1), (lpubShp (capIn + 72), (capK + 2, capK)))) y1 ∧
      (∀ idx mo, y1 = some (.inr (idx, mo)) → idx ≤ (u + 1) * (maxForwardJumps + 1)) ∧
      (∀ idx pv pl, y1 = some (.inr (idx, some (pv, pl))) →
        (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons x2.2.2 .nil) = some pv)

/-- Closed `u`-uniform dynamic cost budget for local (`sIdx ≠ j`) branches of `routerQueryMacro`. -/
@[expose] def routerQueryLocalBudgetOfKd (capK capIn uMax qR Bbool Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) (g : FSHdrTag) : ℕ :=
  let capQ := max capK (capIn + 72)
  let bReal := match g with
    | .tr | .ch => Bbool + realTrStepBudget (idOf := idOf) (w := w) capK Bs128 Bs256 opW
    | .cs => Bbool + senderKeyBudget (w := w) capK (2 * qR + 4) Bs256 opW
    | .cr => Bbool
    | .dl => lPubZeroBudget (w := w) capIn opW +
        (Bbool + realDlStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs256 Bkd opW)
    | .ij => lPubZeroBudget (w := w) capIn opW +
        (Bbool + realIjStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs256 Bkd opW)
  let bSlot := match g with
    | .tr | .ch => Bbool + slotTrStepBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW
    | .cs => Bbool + senderKeyBudget (w := w) capK (2 * qR + 4) Bs256 opW
    | .cr => Bbool
    | .dl => lPubZeroBudget (w := w) capIn opW +
        (Bbool + slotDlStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW)
    | .ij => lPubZeroBudget (w := w) capIn opW +
        (Bbool + slotIjStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW)
  max bReal bSlot

/-- Closed `u`-uniform `Bkd`-parameterized dynamic cost budget for `routerQueryMacro`. -/
@[expose] def routerQueryMacroBudgetOfKd (BqFwd : FSHdrTag → ℕ)
    (capK capIn uMax qR Bbool Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) (g : FSHdrTag) : ℕ :=
  max (BqFwd g)
    (routerQueryLocalBudgetOfKd (idOf := idOf) (w := w) capK capIn uMax qR Bbool Bs128 Bs256 Bkd opW g)

/-- Closed `u`-uniform dynamic cost budget for `routerQueryMacro` at default `aeadKDecAsymBudget`. -/
@[expose] def routerQueryMacroBudget (BqFwd : FSHdrTag → ℕ)
    (capK capIn uMax qR Bbool Bs128 Bs256 : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) (g : FSHdrTag) : ℕ :=
  routerQueryMacroBudgetOfKd (idOf := idOf) (w := w) BqFwd capK capIn uMax qR Bbool Bs128 Bs256
    (aeadKDecAsymBudget (idOf := idOf) (w := w) (max capK (capIn + 72)) opW) opW g

/-- Full query precondition for `routerQueryMacro`: splits on `x.1 = j` vs `x.1 ≠ j`. -/
@[expose] def RouterIn
    (FwdPre : (g : FSHdrTag) → ℕ → ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote → Prop)
    (capK capIn uMax j : ℕ) (g : FSHdrTag) (u : ℕ)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote) : Prop :=
  u ≤ uMax ∧
  (if x.1 = j then FwdPre g u x.2 else LocalRouterIn (ℓ := ℓ) (Pt := Pt) (w := w) capK capIn g x.2)

/-- Full query postcondition for `routerQueryMacro`: splits on `x.1 = j` vs `x.1 ≠ j`. -/
@[expose] def RouterOut
    (FwdPost : (g : FSHdrTag) → ℕ →
      ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop)
    (capK capIn j : ℕ) (g : FSHdrTag) (u : ℕ)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote)
    (y1 : ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote) : Prop :=
  if x.1 = j then FwdPost g u x.2 y1
  else LocalRouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT) capK capIn g u x.2 y1

/-! ### 3. `deliverBody` & `injectBody` (`real` & `slot`, Asymmetric `(capK, capQ)`) -/

private theorem liftCallE_dep {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂)
    {Γ : List (Ty S₁)} {dom cod : Ty S₁}
    (arg : Expr O₁ Γ dom) (body : Expr O₁ (dom :: Γ) cod) (body0 : Expr O₁ [dom] cod)
    (hbody : body = body0.renameM renId1)
    {P : Env (mapPureCtx M.baseTy Γ) → Prop}
    {Qa : Env (mapPureCtx M.baseTy Γ) → (mapTy M.baseTy dom).denote → Prop}
    {Pm : Env [mapTy M.baseTy dom] → Prop}
    {Qm : Env [mapTy M.baseTy dom] → (mapTy M.baseTy cod).denote → Prop}
    {Q : Env (mapPureCtx M.baseTy Γ) → (mapTy M.baseTy cod).denote → Prop} {Ba Bm B : ℕ}
    (hm : SOF Pm (LRe (liftFsExpr (compilePureExpr M body0))) Qm Bm)
    (ha : SOF P (LRe (liftFsExpr (compilePureExpr M arg))) Qa Ba)
    (hpre : ∀ ρ x, P ρ → Qa ρ x → Pm (.cons x .nil))
    (hpost : ∀ ρ x y, P ρ → Qa ρ x → Qm (.cons x .nil) y → Q ρ y)
    (hB : Ba + Bm ≤ B) :
    SOF P (LRe (liftFsExpr (compilePureExpr M (.letE arg body)))) Q B := by
  have heq : liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M (.letE arg body)) =
      .letE (liftFsExpr (compilePureExpr M arg)) ((liftFsExpr (compilePureExpr M body0)).renameM renId1) := by
    subst hbody; change Expr.letE _ (liftFsExpr (compilePureExpr M (body0.renameM renId1))) = _
    rw [compilePureExpr_renameM_eq M renId1 renId1
      (fun _ v => by cases v with | zero => rfl | succ w => cases w) body0, liftFsExpr_renameM]
  rw [heq]
  exact (SessOK.liftReE_letE _ _ ha (SessOK.liftReE_renameM _ hm fun ρ' hp hρ' => by
    have hfit0 : ValFitsW w (aEnc ℓ Pt) (mapTy M.baseTy dom) (envHd ρ') := by rw [env_cons_eta ρ'] at hρ'; exact hρ'.1
    exact ⟨.cons (envHd ρ') .nil, hpre (envTl ρ') (envHd ρ') hp.1 hp.2, ⟨hfit0, trivial⟩,
      (fun _ v => by cases v with | zero => rw [env_cons_eta ρ']; rfl | succ w0 => cases w0),
      fun y hy => hpost (envTl ρ') (envHd ρ') y hp.1 hp.2 hy⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) hB

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sat_dl_outOpt_eval {lim capK : ℕ} {O : Ops (atomicSig ℓ Pt)} {Δ : List (Ty (atomicSig ℓ Pt))}
    (ei : Expr O Δ .nat) (eb : Expr O Δ .bool) (em : Expr O Δ PlainT) (ρ : Env Δ)
    (hi : ei.eval ρ ≤ lim) (hm : SatPl(capK) (em.eval ρ)) :
    Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), (lim, (capK + 2, capK)))
      ((Expr.some (.inr (.pair ei (.ite eb .none (.some em))))).eval ρ) := by
  dsimp only [Expr.eval]; refine ⟨hi, ?_⟩
  cases eb.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte, Sat]; exact hm

abbrev dlDomSrc : HybSrcTy ℓ Pt := .prod (.prod (bt .ad) (.prod .nat (bt .ct))) stTy
abbrev dlOutRcvSrc : HybSrcTy ℓ Pt := .prod (.opt (.prod .nat (bt .msg))) stTy
local notation "DlDomSrc" => dlDomSrc (ℓ := ℓ) (Pt := Pt)
local notation "DlOutRcvSrc" => dlOutRcvSrc (ℓ := ℓ) (Pt := Pt)

section
attribute [local irreducible] aeadREncExpr aeadRDecExpr eqPlainExpr chainGenExpr sampleIdealComp
  slotOtccaImpl

private theorem metaSome_hybExprOK {lim : ℕ} {Γ_rest : List (HybSrcTy ℓ Pt)}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) (.prod .nat (bt .msg) :: DlOutRcvSrc :: Γ_rest)) → Prop}
    (h1w : Fits w 1) (hlim1Fit : Fits w (lim + 1))
    (hhi' : ∀ ρ, P ρ → (envHd ρ).1 ≤ lim) (hhr' : ∀ ρ, P ρ → (envHd (envTl ρ)).2.1.1.1.2.2 ≤ lim) :
    let st' : Expr HOps (.prod .nat (bt .msg) :: DlOutRcvSrc :: Γ_rest) hsTy := .fst (.snd (.var (.succ .zero)))
    HybExprOK (idOf := idOf) Af Wdf P
      (.pair (.pair (hsB st') (hsLastSent st')) (.pair (hsCorrAt st') (maxNatE (hsRecvIdx st') (.fst (.var .zero)))))
      (fun ρ m => m.1 = (envHd (envTl ρ)).2.1.1.1.1 ∧ m.2.1 = (envHd (envTl ρ)).2.1.1.1.2.1 ∧ m.2.2 ≤ lim) 0 := by
  have hMax : HybExprOK (idOf := idOf) Af Wdf P
      (maxNatE (Γ := .prod .nat (bt .msg) :: DlOutRcvSrc :: Γ_rest)
        (hsRecvIdx (.fst (.snd (.var (.succ .zero))))) (.fst (.var .zero))) (fun _ n => n ≤ lim) 0 := by
    apply SessOK.liftRe_ret_noOps rfl
    · intro ρ hp _; have hi1Fit := lt_of_le_of_lt (Nat.add_le_add_right (hhi' ρ hp) 1) hlim1Fit
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; refine ⟨⟨trivial, ⟨trivial, h1w, hi1Fit⟩⟩, ?_⟩; split_ifs <;> exact trivial
    · intro ρ hp _; have hi' := hhi' ρ hp; have hr' := hhr' ρ hp
      rcases ρ with _ | ⟨x0, _ | ⟨x1, _⟩⟩; dsimp only [envTl, envHd] at hi' hr'
      change (if _ = true then x0.1 else x1.2.1.1.1.2.2) ≤ lim; split_ifs <;> assumption
  let Δ := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) (.prod .nat (bt .msg) :: DlOutRcvSrc :: Γ_rest)
  exact (SessOK.liftReE_pair _ _
    (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (Q := fun (ρ : Env Δ) m1 => m1 = (envHd (envTl ρ)).2.1.1.1.1)
      (fun ρ _ _ => by dsimp only [Δ] at ρ; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl))
    ((SessOK.liftReE_pair _ _
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (Q := fun (ρ : Env Δ) c => c = (envHd (envTl ρ)).2.1.1.1.2.1)
        (fun ρ _ _ => by dsimp only [Δ] at ρ; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl))
      hMax).conseq (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero 0).le)).conseq
    (B' := 0) (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2⟩) (Nat.add_zero 0).le

private theorem dlIj_rem_pair_ok {capK u qR B : ℕ} {Γ_rest : List (HybSrcTy ℓ Pt)}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) (.prod .nat (bt .msg) :: DlOutRcvSrc :: Γ_rest)) → Prop}
    {outE : Expr HOps (.prod .nat (bt .msg) :: DlOutRcvSrc :: Γ_rest) (.opt (rrTy (bt .msg)))}
    {stUpd : Expr HOps (.prod .nat (bt .msg) :: DlOutRcvSrc :: Γ_rest) hsTy}
    {idxE : Expr HOps (.prod .nat (bt .msg) :: DlOutRcvSrc :: Γ_rest) .nat}
    (hIdxPure : pureBoundE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0 idxE)) = some 0)
    (hOut : HybExprOK (idOf := idOf) Af Wdf P outE (fun _ y => SatRr(capK, u) y) 0)
    (hStUpd : HybExprOK (idOf := idOf) Af Wdf P stUpd (fun ρ hsUpd => HInv(capK, u + 1) (hsUpd, (envHd (envTl ρ)).2.2)) B)
    (hRem0 : SOF (fun _ : Env [.prod (HybHsAtomTy ℓ Pt) .nat] => True)
      (LRe (liftFsExpr (compilePureExpr M0 (removeFromTransitBody (Γ := []) (2 * qR + 4)))))
      (fun ρ0 hs' => ∀ sl, HInv(capK, u + 1) ((envHd ρ0).1, sl) → HInv(capK, u + 1) (hs', sl)) 0) :
    HybExprOK (idOf := idOf) Af Wdf P
      (.pair outE (.pair (removeFromTransitE (2 * qR + 4) stUpd idxE) (.snd (.snd (.var (.succ .zero))))))
      (fun _ rs => SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) B := by
  let Δ := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) (.prod .nat (bt .msg) :: DlOutRcvSrc :: Γ_rest)
  have hRem : HybExprOK (idOf := idOf) Af Wdf P (removeFromTransitE (2 * qR + 4) stUpd idxE)
      (fun ρ hs'' => HInv(capK, u + 1) (hs'', (envHd (envTl ρ)).2.2)) B :=
    liftCallE_dep M0 (.pair stUpd idxE) (removeFromTransitBody (2 * qR + 4))
      (removeFromTransitBody (Γ := []) (2 * qR + 4)) rfl hRem0
      ((SessOK.liftReE_pair _ _ hStUpd
        (SessOK.liftRe_ret_pure _ hIdxPure (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)).conseq
        (B' := B) (fun _ h => h)
        (Q' := fun (ρ : Env Δ) (x : (HybHsAtomTy ℓ Pt).denote × ℕ) => HInv(capK, u + 1) (x.1, (envHd (envTl ρ)).2.2))
        (fun _ _ _ hpq => hpq.1) (Nat.add_zero B).le)
      (fun _ _ _ _ => trivial) (fun ρ _ _ _ hqa hqm => hqm ((envHd (envTl ρ)).2.2) hqa) (Nat.add_zero B).le
  exact (SessOK.liftReE_pair _ _ hOut
    ((SessOK.liftReE_pair _ _ hRem
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (Q := fun (ρ : Env Δ) sl => sl = (envHd (envTl ρ)).2.2)
        (fun ρ _ _ => by dsimp only [Δ] at ρ; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl))).conseq
      (B' := B) (fun _ h => h) (Q' := fun _ (s'' : (hybSessStTy ℓ Pt).denote) => HInv(capK, u + 1) s'')
      (fun _ p _ hpq => by rcases p with ⟨_, _⟩; rcases hpq with ⟨h1, rfl⟩; exact h1) (Nat.add_zero B).le)).conseq
    (B' := B) (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le

private theorem mkHS_flags_hybExprOK {capK u Bf : ℕ} {Γ : List (HybSrcTy ℓ Pt)}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → Prop}
    {st' : Expr HOps Γ hsTy} {eRIdx : Expr HOps Γ .nat} {eEnded eWin eLf : Expr HOps Γ .bool}
    {selSt : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → (hybSessStTy ℓ Pt).denote}
    (hMeta : HybExprOK (idOf := idOf) Af Wdf P
      (.pair (.pair (hsB st') (hsLastSent st')) (.pair (hsCorrAt st') eRIdx))
      (fun ρ m => m.1 = (selSt ρ).1.1.1.1 ∧ m.2.1 = (selSt ρ).1.1.1.2.1 ∧ m.2.2 ≤ (u + 1) * (maxForwardJumps + 1)) 0)
    (hFlags : HybExprOK (idOf := idOf) Af Wdf P (.pair eEnded (.pair eWin eLf)) (fun _ _ => True) Bf)
    (hRight : HybExprOK (idOf := idOf) Af Wdf P
      (.pair (.pair (hsInTransit st') (hsChalls st'))
        (.pair (.pair (hsNKeys st') (hsKeysT st')) (.pair (hsCorrKey st') (hsSkipped st'))))
      (fun ρ r => r = (selSt ρ).1.2) 0)
    (hinv : ∀ ρ, P ρ → HInv(capK, u + 1) (selSt ρ)) :
    HybExprOK (idOf := idOf) Af Wdf P
      (mkHS (hsB st') (hsLastSent st') (hsCorrAt st') eRIdx eEnded eWin eLf
        (hsInTransit st') (hsChalls st') (hsNKeys st') (hsKeysT st') (hsCorrKey st') (hsSkipped st'))
      (fun ρ hs' => HInv(capK, u + 1) (hs', (selSt ρ).2)) Bf :=
  (SessOK.liftReE_pair _ _
    ((SessOK.liftReE_pair _ _ hMeta hFlags).conseq (B' := Bf) (fun _ h => h) (fun _ _ _ h => h.1) (Nat.zero_add Bf).le)
    hRight).conseq (B' := Bf) (fun _ h => h) (fun ρ p hp hpq => by
      rcases p with ⟨⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩, _⟩; rcases hpq with ⟨⟨rfl, rfl, hm22⟩, rfl⟩
      exact hybSessInv_of_flags_recvIdx (hinv ρ hp) hm22) (Nat.add_zero Bf).le

private theorem mustBe_hybExprOK {u : ℕ} {Γ : List (HybSrcTy ℓ Pt)}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → Prop}
    (st : Expr HOps Γ hsTy) (rIdx : Expr HOps Γ .nat)
    (hpb : pureBoundE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr M0 (.not (isCompromisedE st rIdx)))) = some 0)
    (hMfj2Fit : u * (maxForwardJumps + 1) + maxForwardJumps + 2 < 2 ^ w)
    (hr : ∀ ρ, P ρ → (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr M0 (hsRecvIdx st))).eval ρ ≤ u * (maxForwardJumps + 1))
    (hfitE : ∀ ρ, P ρ →
      Fits w ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr M0 (hsRecvIdx st))).eval ρ + maxForwardJumps) →
      Fits w ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr M0 (hsRecvIdx st))).eval ρ + maxForwardJumps + 2) →
      exprFitsW w (aEnc ℓ Pt) (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M0
        (.lt rIdx (.add (.add (hsRecvIdx st) (.nat maxForwardJumps)) (.nat 2))))) ρ)
    (hnoOps : RouterQuerySessOKAsym.noOpsB (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr M0 (.lt rIdx (.add (.add (hsRecvIdx st) (.nat maxForwardJumps)) (.nat 2))))) = true) :
    HybExprOK (idOf := idOf) Af Wdf P
      (.and (.not (isCompromisedE st rIdx)) (.lt rIdx (.add (.add (hsRecvIdx st) (.nat maxForwardJumps)) (.nat 2))))
      (fun _ _ => True) 0 :=
  (SessOK.liftReE_and (Qa := fun _ _ => True) (Qb := fun _ _ => True) _ _
    (retP Af Wdf _ hpb (Nat.two_pow_pos w) fun _ _ _ => trivial)
    (SessOK.liftRe_ret_noOps (P := P) (Q := fun _ _ => True) hnoOps (fun ρ hp _ => by
      have hfit2 := lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (hr ρ hp) maxForwardJumps) 2) hMfj2Fit
      exact hfitE ρ hp (lt_of_le_of_lt (Nat.le_add_right _ 2) hfit2) hfit2) fun _ _ _ => trivial)).conseq
    (B' := 0) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero 0).le

private theorem dlNone_hybExprOK {capK u : ℕ}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) [DlOutRcvSrc, recTy, DlDomSrc]) → Prop}
    (h2w : Fits w 2) (hMfjFit : Fits w maxForwardJumps)
    (hMfj2Fit : u * (maxForwardJumps + 1) + maxForwardJumps + 2 < 2 ^ w)
    (hr : ∀ ρ, P ρ → (envHd (envTl (envTl ρ))).2.1.1.1.2.2 ≤ u * (maxForwardJumps + 1))
    (hinv : ∀ ρ, P ρ → HInv(capK, u + 1) (envHd ρ).2) :
    let st' := Expr.fst (.snd (.var (.zero : Var [DlOutRcvSrc, recTy, DlDomSrc] _)))
    let rIdx := recIdx (.var (.succ .zero))
    let st := Expr.fst (.snd (.var (.succ (.succ .zero))))
    let mustBe := Expr.and (.not (isCompromisedE st rIdx))
      (.lt rIdx (.add (.add (hsRecvIdx st) (.nat maxForwardJumps)) (.nat 2)))
    let hsNone := mkHS (hsB st') (hsLastSent st') (hsCorrAt st') (hsRecvIdx st') (hsEnded st')
      (orE (hsWin st') mustBe) (hsLf st') (hsInTransit st') (hsChalls st') (hsNKeys st')
      (hsKeysT st') (hsCorrKey st') (hsSkipped st')
    HybExprOK (idOf := idOf) Af Wdf (t := .prod (.opt (rrTy (bt .msg))) stTy) P
      (.pair (.some (.inl .unit)) (.pair hsNone (.snd (.snd (.var .zero)))))
      (fun _ rs => SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) 0 := by
  let Δ3 := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) [DlOutRcvSrc, recTy, DlDomSrc]
  have hMust := mustBe_hybExprOK (idOf := idOf) (Af := Af) (Wdf := Wdf) (P := P)
    (.fst (.snd (.var (.succ (.succ .zero))))) (recIdx (.var (.succ .zero)))
    rfl hMfj2Fit (fun ρ hp => by rw [env3_eta ρ]; exact hr ρ hp)
    (fun ρ _ h1 h2 => by rw [env3_eta ρ] at h1 h2 ⊢; exact ⟨trivial, ⟨⟨trivial, hMfjFit, h1⟩, h2w, h2⟩⟩) rfl
  have hMustNone : HybExprOK (idOf := idOf) Af Wdf P
      (orE (Γ := [DlOutRcvSrc, recTy, DlDomSrc]) (hsWin (.fst (.snd (.var .zero))))
        (.and (.not (isCompromisedE (.fst (.snd (.var (.succ (.succ .zero))))) (recIdx (.var (.succ .zero)))))
          (.lt (recIdx (.var (.succ .zero)))
            (.add (.add (hsRecvIdx (.fst (.snd (.var (.succ (.succ .zero)))))) (.nat maxForwardJumps)) (.nat 2)))))
      (fun _ _ => True) 0 :=
    (SessOK.liftReE_iteU (Qc := fun _ _ => True) (Q := fun _ _ => True) _ _ _
      (retP Af Wdf _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial) (retP Af Wdf _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      hMust).conseq (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hHsNone : HybExprOK (idOf := idOf) Af Wdf P
      (let st' := Expr.fst (.snd (.var (.zero : Var [DlOutRcvSrc, recTy, DlDomSrc] _)))
       let rIdx := recIdx (.var (.succ .zero))
       let st := Expr.fst (.snd (.var (.succ (.succ .zero))))
       let mustBe := Expr.and (.not (isCompromisedE st rIdx))
         (.lt rIdx (.add (.add (hsRecvIdx st) (.nat maxForwardJumps)) (.nat 2)))
       mkHS (hsB st') (hsLastSent st') (hsCorrAt st') (hsRecvIdx st') (hsEnded st')
         (orE (hsWin st') mustBe) (hsLf st') (hsInTransit st') (hsChalls st') (hsNKeys st')
         (hsKeysT st') (hsCorrKey st') (hsSkipped st'))
      (fun ρ hs' => HInv(capK, u + 1) (hs', (envHd ρ).2.2)) 0 :=
    (SessOK.liftReE_pair _ _
      ((SessOK.liftReE_pair _ _ (retP Af Wdf _ rfl (Nat.two_pow_pos w) (Q := fun (ρ : Env Δ3) m => m = (envHd ρ).2.1.1.1)
        (fun ρ _ _ => by rw [env3_eta ρ]; rfl))
        ((SessOK.liftReE_pair _ _ (retP Af Wdf _ rfl (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)
          ((SessOK.liftReE_pair _ _ hMustNone (retP Af Wdf _ rfl (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)).conseq
            (B' := 0) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero 0).le)).conseq
          (B' := 0) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero 0).le)).conseq
        (B' := 0) (fun _ h => h) (fun _ _ _ h => h.1) (Nat.add_zero 0).le)
      (retP Af Wdf _ rfl (Nat.two_pow_pos w) (Q := fun (ρ : Env Δ3) r => r = (envHd ρ).2.1.2)
        (fun ρ _ _ => by rw [env3_eta ρ]; rfl))).conseq (B' := 0) (fun _ h => h) (fun ρ p hp hpq => by
          have hinv' := hinv ρ hp; rcases p with ⟨⟨_, ⟨_, _, _⟩⟩, _⟩; rcases hpq with ⟨rfl, rfl⟩
          exact hybSessInv_of_flags_recvIdx hinv' hinv'.2.2.1) (Nat.add_zero 0).le
  exact (SessOK.liftReE_pair _ _
    (retP Af Wdf (t := .opt (fsRrT PlainT)) (.some (.inl .unit)) rfl (Nat.two_pow_pos w)
      (Q := fun _ y => SatRr(capK, u) y) fun _ _ _ => by dsimp only [Expr.eval, Sat])
    ((SessOK.liftReE_pair _ _ hHsNone (retP Af Wdf _ rfl (Nat.two_pow_pos w)
      (Q := fun (ρ : Env Δ3) sl => sl = (envHd ρ).2.2) (fun ρ _ _ => by dsimp only [Δ3] at ρ; rw [env3_eta ρ]; rfl))).conseq
      (B' := 0) (fun _ h => h) (Q' := fun _ (s'' : (hybSessStTy ℓ Pt).denote) => HInv(capK, u + 1) s'')
      (fun _ p _ hpq => by rcases p with ⟨_, _⟩; rcases hpq with ⟨h1, rfl⟩; exact h1) (Nat.add_zero 0).le)).conseq
    (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero 0).le

private theorem dlSome_hybExprOK {capK u qR BeqM : ℕ}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) [.prod .nat (bt .msg), DlOutRcvSrc, recTy, DlDomSrc]) → Prop}
    (hqSimFit : Fits w (2 * qR + 4)) (h1w : Fits w 1) (h2w : Fits w 2) (hMfjFit : Fits w maxForwardJumps)
    (hMfj2Fit : u * (maxForwardJumps + 1) + maxForwardJumps + 2 < 2 ^ w)
    (hlim1Fit : Fits w ((u + 1) * (maxForwardJumps + 1) + 1))
    (hr : ∀ ρ, P ρ → (envHd (envTl (envTl (envTl ρ)))).2.1.1.1.2.2 ≤ u * (maxForwardJumps + 1))
    (hrm : ∀ ρ, P ρ → SatPl(capK) (envHd (envTl (envTl ρ))).2.2.1)
    (hpm : ∀ ρ, P ρ → (envHd ρ).1 ≤ (u + 1) * (maxForwardJumps + 1) ∧ SatPl(capK) (envHd ρ).2)
    (hinv : ∀ ρ, P ρ → HInv(capK, u + 1) (envHd (envTl ρ)).2)
    (hEqM0 : SOF (fun ρ : Env [.prod PlainT PlainT] => SatPl(capK) (envHd ρ).1 ∧ SatPl(capK) (envHd ρ).2)
      (LRe (liftFsExpr ((M0).opMacro (.inr .eqM)))) (fun _ _ => True) BeqM)
    (hRem0 : SOF (fun _ : Env [.prod (HybHsAtomTy ℓ Pt) .nat] => True)
      (LRe (liftFsExpr (compilePureExpr M0 (removeFromTransitBody (Γ := []) (2 * qR + 4)))))
      (fun ρ0 hs' => ∀ sl, HInv(capK, u + 1) ((envHd ρ0).1, sl) → HInv(capK, u + 1) (hs', sl)) 0) :
    let qSim := 2 * qR + 4
    let Γ4 := [.prod .nat (bt .msg), DlOutRcvSrc, recTy, DlDomSrc]
    let i' : Expr HOps Γ4 .nat := .fst (.var .zero)
    let m' : Expr HOps Γ4 (bt .msg) := .snd (.var .zero)
    let st' : Expr HOps Γ4 hsTy := .fst (.snd (.var (.succ .zero)))
    let rIdx : Expr HOps Γ4 .nat := recIdx (.var (.succ (.succ .zero)))
    let st : Expr HOps Γ4 hsTy := .fst (.snd (.var (.succ (.succ (.succ .zero)))))
    let mustBe := Expr.and (.not (isCompromisedE st rIdx))
      (.lt rIdx (.add (.add (hsRecvIdx st) (.nat maxForwardJumps)) (.nat 2)))
    let eqMArg := Expr.pair m' (recMsg (.var (.succ (.succ .zero))))
    let incorr := Expr.and mustBe (orE (.not (.eqN i' rIdx)) (.not (eqME Ae ChG 1 1 eqMArg)))
    let outOpt : Expr HOps Γ4 (.opt (rrTy (bt .msg))) :=
      .some (.inr (.pair i' (.ite (callE (.pair st rIdx) (challsContainsBody qSim)) .none (.some m'))))
    let stUpd := mkHS (hsB st') (hsLastSent st') (hsCorrAt st') (maxNatE (hsRecvIdx st') i')
      (hsEnded st') (orE (hsWin st') incorr) (hsLf st') (hsInTransit st') (hsChalls st')
      (hsNKeys st') (hsKeysT st') (hsCorrKey st') (hsSkipped st')
    HybExprOK (idOf := idOf) Af Wdf P
      (.pair outOpt (.pair (removeFromTransitE qSim stUpd rIdx) (.snd (.snd (.var (.succ .zero))))))
      (fun _ rs => SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) BeqM := by
  intro qSim Γ4 i' m' st' rIdx st mustBe eqMArg incorr outOpt stUpd
  let Δ4 := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ4
  have hLhs : HybExprOK (idOf := idOf) Af Wdf P outOpt (fun _ y => SatRr(capK, u) y) 0 :=
    SessOK.liftRe_ret_noOps (P := P) rfl
      (fun ρ _ _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩
        refine ⟨trivial, ⟨⟨trivial, trivial⟩, hqSimFit, trivial, fun _ _ => ⟨trivial, trivial⟩⟩, ?_⟩
        split_ifs <;> exact trivial)
      (fun ρ hp _ => sat_dl_outOpt_eval (.fst (.var .zero)) _ (.snd (.var .zero)) ρ
        (by have h := (hpm ρ hp).1; rcases ρ with _ | ⟨_, _⟩; exact h)
        (by have h := (hpm ρ hp).2; rcases ρ with _ | ⟨_, _⟩; exact h))
  have hEqM : HybExprOK (idOf := idOf) Af Wdf P (eqME Ae ChG 1 1 eqMArg) (fun _ _ => True) BeqM :=
    SessOK.liftPureOp M0 (Γ := Γ4) (.inr .eqM) eqMArg hEqM0
      (retP Af Wdf _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
        have h1 := (hpm ρ hp).2; have h2 := hrm ρ hp; rw [env4_eta ρ]; exact ⟨h1, h2⟩)
      (fun _ _ _ _ _ _ => trivial) (Nat.zero_add BeqM).le
  have hMust := mustBe_hybExprOK (idOf := idOf) (Af := Af) (Wdf := Wdf) (P := P) st rIdx rfl hMfj2Fit
    (fun ρ hp => by rw [env4_eta ρ]; exact hr ρ hp)
    (fun ρ _ h1 h2 => by rw [env4_eta ρ] at h1 h2 ⊢; exact ⟨trivial, ⟨⟨trivial, hMfjFit, h1⟩, h2w, h2⟩⟩) rfl
  have hWin : HybExprOK (idOf := idOf) Af Wdf P (orE (hsWin st') incorr) (fun _ _ => True) BeqM :=
    (SessOK.liftReE_iteU (Qc := fun _ _ => True) (Q := fun _ _ => True) _ _ _
      (retP Af Wdf _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial) (retP Af Wdf _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      ((SessOK.liftReE_and (Qa := fun _ _ => True) (Qb := fun _ _ => True) _ _ hMust
        ((SessOK.liftReE_iteU (Qc := fun _ _ => True) (Q := fun _ _ => True) _ _ _
          (retP Af Wdf _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial) (retP Af Wdf _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
          ((SessOK.liftReE_not _ hEqM).conseq (B' := BeqM) (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
          (B' := BeqM) (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq
        (B' := BeqM) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add BeqM).le)).conseq
      (B' := BeqM) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hStUpd : HybExprOK (idOf := idOf) Af Wdf P stUpd (fun ρ hsUpd => HInv(capK, u + 1) (hsUpd, (envHd (envTl ρ)).2.2)) BeqM :=
    mkHS_flags_hybExprOK (selSt := fun (ρ : Env Δ4) => (envHd (envTl ρ)).2)
      (metaSome_hybExprOK (idOf := idOf) (Af := Af) (Wdf := Wdf)
        (Γ_rest := [recTy, DlDomSrc]) (P := P) h1w hlim1Fit (fun ρ hp => (hpm ρ hp).1) (fun ρ hp => (hinv ρ hp).2.2.1))
      ((SessOK.liftReE_pair _ _ (retP Af Wdf _ rfl (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)
        ((SessOK.liftReE_pair _ _ hWin (retP Af Wdf _ rfl (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)).conseq
          (B' := BeqM) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero BeqM).le)).conseq
        (B' := BeqM) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add BeqM).le)
      (retP Af Wdf _ rfl (Nat.two_pow_pos w) (Q := fun (ρ : Env Δ4) r => r = (envHd (envTl ρ)).2.1.2)
        (fun ρ _ _ => by rw [env4_eta ρ]; rfl)) hinv
  exact dlIj_rem_pair_ok (idxE := rIdx) rfl hLhs hStUpd hRem0

private theorem ijSome_hybExprOK {capK u qR : ℕ} (la : Bool)
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) [.prod .nat (bt .msg), DlOutRcvSrc, DlDomSrc]) → Prop}
    (h1w : Fits w 1) (hlim1Fit : Fits w ((u + 1) * (maxForwardJumps + 1) + 1))
    (hpm : ∀ ρ, P ρ → (envHd ρ).1 ≤ (u + 1) * (maxForwardJumps + 1) ∧ SatPl(capK) (envHd ρ).2)
    (hinv : ∀ ρ, P ρ → HInv(capK, u + 1) (envHd (envTl ρ)).2)
    (hRem0 : SOF (fun _ : Env [.prod (HybHsAtomTy ℓ Pt) .nat] => True)
      (LRe (liftFsExpr (compilePureExpr M0 (removeFromTransitBody (Γ := []) (2 * qR + 4)))))
      (fun ρ0 hs' => ∀ sl, HInv(capK, u + 1) ((envHd ρ0).1, sl) → HInv(capK, u + 1) (hs', sl)) 0) :
    let qSim := 2 * qR + 4
    let Γ3 := [.prod .nat (bt .msg), DlOutRcvSrc, DlDomSrc]
    let i' : Expr HOps Γ3 .nat := .fst (.var .zero)
    let st' : Expr HOps Γ3 hsTy := .fst (.snd (.var (.succ .zero)))
    let st : Expr HOps Γ3 hsTy := .fst (.snd (.var (.succ (.succ .zero))))
    let forged := Expr.not (isCompromisedE st i')
    let lfNow := Expr.and forged (.lt (hsLastSent st) i')
    let stUpd := mkHS (hsB st') (hsLastSent st') (hsCorrAt st') (maxNatE (hsRecvIdx st') i')
      (orE (hsEnded st') (.and (.bool la) lfNow)) (orE (hsWin st') forged) (orE (hsLf st') lfNow)
      (hsInTransit st') (hsChalls st') (hsNKeys st') (hsKeysT st') (hsCorrKey st') (hsSkipped st')
    HybExprOK (idOf := idOf) Af Wdf (t := .prod (.opt (rrTy (bt .msg))) stTy) P
      (.pair (.some (.inr (.pair i' (.some (.snd (.var .zero))))))
        (.pair (removeFromTransitE qSim stUpd i') (.snd (.snd (.var (.succ .zero))))))
      (fun _ rs => SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) 0 := by
  intro qSim Γ3 i' st' st forged lfNow stUpd
  let Δ3 := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ3
  have hStUpd := mkHS_flags_hybExprOK (selSt := fun (ρ : Env Δ3) => (envHd (envTl ρ)).2)
    (metaSome_hybExprOK (idOf := idOf) (Af := Af) (Wdf := Wdf)
      (Γ_rest := [DlDomSrc]) (P := P) h1w hlim1Fit (fun ρ hp => (hpm ρ hp).1) (fun ρ hp => (hinv ρ hp).2.2.1))
    (retP Af Wdf (e := liftFsExpr (compilePureExpr M0 (.pair (orE (hsEnded st') (.and (.bool la) lfNow))
      (.pair (orE (hsWin st') forged) (orE (hsLf st') lfNow))))) rfl (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)
    (retP Af Wdf _ rfl (Nat.two_pow_pos w) (Q := fun (ρ : Env Δ3) r => r = (envHd (envTl ρ)).2.1.2)
      (fun ρ _ _ => by rw [env3_eta ρ]; rfl)) hinv
  exact dlIj_rem_pair_ok (idxE := i') rfl
    (retP Af Wdf _ rfl (Nat.two_pow_pos w) (Q := fun _ y => SatRr(capK, u) y)
      fun ρ hp _ => by have h := hpm ρ hp; rw [env3_eta ρ]; exact ⟨h.1, h.2⟩) hStUpd hRem0

section DlIjHyb

variable {ι₀ : Type} {W₀ : OracleSpec.{0, 0} ι₀}
  {I₀ : Iface (fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W₀}
  {St : Type} {OK CallBodyOK NoLoop}
  (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
    (I₀.withSamp (unifSamplers fsStateSampleSort (fun _ => 1)))
    St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
  {capK capQ u uMax qR jPos mSlot Brcv : ℕ} (la : Bool)
  (hu : u ≤ uMax) (hF : BudgetFits w u uMax qR)
  (StIn StOut : St → Prop) (hStMono : ∀ s, StIn s → StOut s)
  (sDec : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod (.prod .nat (bt .ad)) (bt .ct)) →
    Comp (HybSrcOps ℓ Pt C encT idOf) (I₀.withSamp (unifSamplers fsStateSampleSort (fun _ => 1))) Γ' (.opt (bt .msg)))
  (hNlRcv : NoLoop (receiveBody (I₀ := I₀) (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la (some sDec)))
  (hRcv : CallBodyOK (dom := .prod (.prod (.opt (bt .msg)) (.prod (bt .ad) (.prod .nat (bt .ct)))) stTy)
    (fun (d : (Ty.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)).denote) s =>
      (Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) d.1.1 ∧
       Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.2.1 ∧
       Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) d.1.2.2 ∧
       HybSessInv capK u (maxWNat w) d.2) ∧ StIn s)
    (receiveBody (I₀ := I₀) (Γ := []) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la (some sDec))
    (fun d rs s' => ((∀ i' m', rs.1 = some (i', m') → i' = d.1.2.2.1 ∧
        i' ≤ (u + 1) * (maxForwardJumps + 1) ∧ Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) m') ∧
      rs.2.1.1 = d.2.1.1 ∧ rs.2.1.2.1 = d.2.1.2.1 ∧ HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧ StOut s') Brcv)
  (hRem0 : SessOK w (aEnc ℓ Pt) Af Wdf (fun _ : Env [.prod (HybHsAtomTy ℓ Pt) .nat] => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) (removeFromTransitBody (Γ := []) (2 * qR + 4)))))
    (fun ρ0 hs' => ∀ sl, HybSessInv capK (u + 1) (maxWNat w) ((envHd ρ0).1, sl) →
      HybSessInv capK (u + 1) (maxWNat w) (hs', sl)) 0)

include J la hu hF StIn StOut hStMono sDec hNlRcv hRcv hRem0

private theorem deliverBody_hyb_ok {Bfind BeqM : ℕ} (hqSimFit : Fits w (2 * qR + 4))
    (hRcvRen : receiveBody (I₀ := I₀) (Γ := [recTy, DlDomSrc]) Ae ChG 1 1 maxForwardJumps jPos mSlot la (some sDec) =
      (receiveBody (I₀ := I₀) (Γ := []) Ae ChG 1 1 maxForwardJumps jPos mSlot la (some sDec)).renameM renId1)
    (hFind0 : SOF (fun ρ : Env [.prod (HybHsAtomTy ℓ Pt) (.prod fig8PubAdT lctT)] =>
        Sat (aEnc ℓ Pt) (HybHsAtomTy ℓ Pt) (hybHsShp capK uMax (maxWNat w)) (envHd ρ).1 ∧
        SatAd(capQ) (envHd ρ).2.1 ∧ SatLct(capQ) (envHd ρ).2.2)
      (LRe (liftFsExpr (compilePureExpr M0 (findInTransitBody (Γ := []) Ae ChG 1 1 (2 * qR + 4)))))
      (fun _ o => Sat (aEnc ℓ Pt) (.opt (HybRecAtomTy ℓ Pt)) (hybRecShp capK (maxWNat w)) o) Bfind)
    (hEqM0 : SOF (fun ρ : Env [.prod PlainT PlainT] => SatPl(capK) (envHd ρ).1 ∧ SatPl(capK) (envHd ρ).2)
      (LRe (liftFsExpr ((M0).opMacro (.inr .eqM)))) (fun _ _ => True) BeqM) :
    CallBodyOK (dom := DlDomSrc)
      (fun (d : (Ty.prod (.prod fig8PubAdT lctT) (hybSessStTy ℓ Pt)).denote) s =>
        (SatAd(capQ) d.1.1 ∧ SatLct(capQ) d.1.2 ∧ HInv(capK, u) d.2) ∧ StIn s)
      (deliverBody (I₀ := I₀) (Γ := []) Ae ChG 1 1 maxForwardJumps (2 * qR + 4) jPos mSlot la (some sDec))
      (fun _ rs s' => (SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) ∧ StOut s') (Bfind + Brcv + BeqM) := by
  let DomAtom : Ty (atomicSig ℓ Pt) := .prod (.prod fig8PubAdT lctT) (hybSessStTy ℓ Pt)
  let PDom : DomAtom.denote → Prop := fun d => SatAd(capQ) d.1.1 ∧ SatLct(capQ) d.1.2 ∧ HInv(capK, u) d.2
  let QOut : Env [DomAtom] → (Ty.prod (.opt (fsRrT PlainT)) (hybSessStTy ℓ Pt)).denote → St → Prop :=
    fun _ rs s' => (SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) ∧ StOut s'
  have hRetNone : ∀ {P' : Env [DomAtom] → St → Prop}, (∀ ρ s, P' ρ s → PDom (envHd ρ) ∧ StIn s) →
      OK (Γ := [DlDomSrc]) P' (.ret (.pair (.none : Expr HOps [DlDomSrc] (.opt (rrTy (bt .msg)))) (.snd (.var .zero)))) QOut 0 :=
    fun hP' => J.ret_pure _ rfl (Nat.two_pow_pos w) fun ρ s hp => by
      obtain ⟨h0, hs⟩ := hP' ρ s hp; rw [env1_eta ρ]
      exact ⟨⟨trivial, HybSessInv.mono (Nat.le_succ u) h0.2.2⟩, hStMono _ hs⟩
  refine J.toCallBodyOK (J.conseq (B := max 0 (Bfind + max 0 (Brcv + max 0 BeqM)))
    ?_ (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega))
  refine J.ite_pure _ rfl (Nat.two_pow_pos w) (hRetNone fun _ _ h => h.1) ?_
  have hFindE : HybExprOK (idOf := idOf) Af Wdf (Γ := [DlDomSrc]) (fun ρ => PDom (envHd ρ))
      (findInTransitE Ae ChG 1 1 (2 * qR + 4) (.fst (.snd (.var .zero))) (.fst (.var .zero)))
      (fun _ o => Sat (aEnc ℓ Pt) (.opt (HybRecAtomTy ℓ Pt)) (hybRecShp capK (maxWNat w)) o) Bfind :=
    SessOK.liftCallE M0 (Γ := [DlDomSrc]) (P := fun ρ : Env [DomAtom] => PDom (envHd ρ))
      (.pair (.fst (.snd (.var .zero))) (.fst (.var .zero)))
      (findInTransitBody Ae ChG 1 1 (2 * qR + 4)) (findInTransitBody (Γ := []) Ae ChG 1 1 (2 * qR + 4))
      rfl hFind0 (SessOK.liftRe_ret_pure (P := fun ρ : Env [DomAtom] => PDom (envHd ρ))
        (liftFsExpr (compilePureExpr M0 (.pair (.fst (.snd (.var (.zero : Var [DlDomSrc] _)))) (.fst (.var .zero)))))
        rfl (Nat.two_pow_pos w) fun ρ hp _ => by rw [env1_eta ρ]; exact ⟨sat_hybHsShp_of_inv hu hF.hUMax hp.2.2, hp.1, hp.2.1⟩)
      (fun _ _ _ _ _ h => h) (Nat.zero_add Bfind).le
  refine J.caseOpt _ hFindE (fun _ _ hp => hp.1.1) (hRetNone fun _ _ h => h.1.1) ?_
  refine J.bind (Γ := [recTy, DlDomSrc]) (a := DlOutRcvSrc)
    (Q1 := fun _ rs s' => ((∀ i' m', rs.1 = some (i', m') → i' ≤ (u + 1) * (maxForwardJumps + 1) ∧ SatPl(capK) m') ∧
      HInv(capK, u + 1) rs.2) ∧ StOut s') ?_ ?_
  · refine J.callC_pure _ _ _ hRcvRen hNlRcv rfl (Nat.two_pow_pos w) hRcv
      (fun ρ s hp => by
        have hrMsg : SatPl(capK) (envHd ρ).2.2.1 := hp.2.2.2.1
        rw [env2_eta ρ]; exact ⟨⟨hrMsg, hp.1.1.1.1, hp.1.1.1.2.1, hp.1.1.1.2.2⟩, hp.1.1.2⟩)
      (fun _ _ _ _ _ hq => ⟨⟨fun i' m' h => (hq.1.1 i' m' h).2, hq.1.2.2.2⟩, hq.2⟩)
  · refine J.caseOpt_pure (.fst (.var .zero)) rfl (Nat.two_pow_pos w) ?_ ?_
    · refine J.ret_expr _
        (dlNone_hybExprOK (idOf := idOf) (Af := Af) (Wdf := Wdf)
          (P := fun ρ => ((∃ s₀, (PDom (envHd (envTl (envTl ρ))) ∧ StIn s₀) ∧ True) ∧
              Sat (aEnc ℓ Pt) (HybRecAtomTy ℓ Pt) (hybRecShp capK (maxWNat w)) (envHd (envTl ρ))) ∧
            HInv(capK, u + 1) (envHd ρ).2)
          hF.h2w hF.hMfj hF.hMfj2 (fun _ hp => let ⟨_, hP⟩ := hp.1.1; hP.1.1.2.2.2.2.1) (fun _ hp => hp.2))
        (fun _ _ hp => by rcases hp.1.1 with ⟨s₀, hR⟩; exact ⟨⟨⟨s₀, hR.1.1, trivial⟩, hR.2⟩, hp.1.2.1.2⟩)
        (fun _ _ _ hp hq => ⟨hq, hp.1.2.2⟩)
    · refine J.ret_expr _
        (dlSome_hybExprOK (idOf := idOf) (Af := Af) (Wdf := Wdf)
          (P := fun ρ => ((∃ s₀, (PDom (envHd (envTl (envTl (envTl ρ)))) ∧ StIn s₀) ∧ True) ∧
              Sat (aEnc ℓ Pt) (HybRecAtomTy ℓ Pt) (hybRecShp capK (maxWNat w)) (envHd (envTl (envTl ρ)))) ∧
            ((envHd ρ).1 ≤ (u + 1) * (maxForwardJumps + 1) ∧ SatPl(capK) (envHd ρ).2) ∧
            HInv(capK, u + 1) (envHd (envTl ρ)).2)
          hqSimFit hF.h1w hF.h2w hF.hMfj hF.hMfj2 hF.hLim1
          (fun _ hp => let ⟨_, hP⟩ := hp.1.1; hP.1.1.2.2.2.2.1)
          (fun _ hp => hp.1.2.2.2.1) (fun _ hp => hp.2.1) (fun _ hp => hp.2.2) hEqM0 hRem0)
        (fun ρ _ hp => by
          rcases ρ with _ | ⟨⟨i', m'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩
          rcases hp.1.1 with ⟨s₀, hR⟩
          exact ⟨⟨⟨s₀, hR.1.1, trivial⟩, hR.2⟩, hp.1.2.1.1 i' m' hp.2, hp.1.2.1.2⟩)
        (fun _ _ _ hp hq => ⟨hq, hp.1.2.2⟩)

private theorem injectBody_hyb_ok {Bany : ℕ}
    (hRcvRen : receiveBody (I₀ := I₀) (Γ := [DlDomSrc]) Ae ChG 1 1 maxForwardJumps jPos mSlot la (some sDec) =
      (receiveBody (I₀ := I₀) (Γ := []) Ae ChG 1 1 maxForwardJumps jPos mSlot la (some sDec)).renameM renId1)
    (hAny0 : SOF (fun ρ : Env [.prod (HybHsAtomTy ℓ Pt) (.prod fig8PubAdT lctT)] =>
        Sat (aEnc ℓ Pt) (HybHsAtomTy ℓ Pt) (hybHsShp capK uMax (maxWNat w)) (envHd ρ).1 ∧
        SatAd(capQ) (envHd ρ).2.1 ∧ SatLct(capQ) (envHd ρ).2.2)
      (LRe (liftFsExpr (compilePureExpr M0 (anyInTransitBody (Γ := []) Ae ChG 1 1 (2 * qR + 4)))))
      (fun _ _ => True) Bany) :
    CallBodyOK (dom := DlDomSrc)
      (fun (d : (Ty.prod (.prod fig8PubAdT lctT) (hybSessStTy ℓ Pt)).denote) s =>
        (SatAd(capQ) d.1.1 ∧ SatLct(capQ) d.1.2 ∧ HInv(capK, u) d.2) ∧ StIn s)
      (injectBody (I₀ := I₀) (Γ := []) Ae ChG 1 1 maxForwardJumps (2 * qR + 4) jPos mSlot la (some sDec))
      (fun _ rs s' => (SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) ∧ StOut s') (Bany + Brcv) := by
  let DomAtom : Ty (atomicSig ℓ Pt) := .prod (.prod fig8PubAdT lctT) (hybSessStTy ℓ Pt)
  let PDom : DomAtom.denote → Prop := fun d => SatAd(capQ) d.1.1 ∧ SatLct(capQ) d.1.2 ∧ HInv(capK, u) d.2
  have hGuardE : HybExprOK (idOf := idOf) Af Wdf (Γ := [DlDomSrc]) (fun ρ => PDom (envHd ρ))
      (orE (Γ := [DlDomSrc]) (hsEnded (.fst (.snd (.var .zero))))
        (anyInTransitE Ae ChG 1 1 (2 * qR + 4) (.fst (.snd (.var .zero))) (.fst (.var .zero))))
      (fun _ _ => True) Bany :=
    (SessOK.liftReE_iteU (Qc := fun _ _ => True) (Q := fun _ _ => True) _ _ _
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      (SessOK.liftCallE M0 (Γ := [DlDomSrc]) (P := fun ρ : Env [DomAtom] => PDom (envHd ρ))
        (.pair (.fst (.snd (.var .zero))) (.fst (.var .zero)))
        (anyInTransitBody Ae ChG 1 1 (2 * qR + 4)) (anyInTransitBody (Γ := []) Ae ChG 1 1 (2 * qR + 4))
        rfl hAny0 (SessOK.liftRe_ret_pure (P := fun ρ : Env [DomAtom] => PDom (envHd ρ))
          (liftFsExpr (compilePureExpr M0 (.pair (.fst (.snd (.var (.zero : Var [DlDomSrc] _)))) (.fst (.var .zero)))))
          rfl (Nat.two_pow_pos w) fun ρ hp _ => by rw [env1_eta ρ]; exact ⟨sat_hybHsShp_of_inv hu hF.hUMax hp.2.2, hp.1, hp.2.1⟩)
        (fun _ _ _ _ _ _ => trivial) (Nat.zero_add Bany).le)).conseq (B' := Bany) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine J.toCallBodyOK (J.conseq (B := Bany + max 0 (Brcv + max 0 0)) ?_ (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega))
  refine J.ite _ hGuardE (fun _ _ hp => hp.1)
    (J.ret_pure _ rfl (Nat.two_pow_pos w) fun ρ s hp => by
      rw [env1_eta ρ]; exact ⟨⟨trivial, HybSessInv.mono (Nat.le_succ u) hp.1.1.2.2⟩, hStMono _ hp.1.2⟩) ?_
  refine J.bind (Γ := [DlDomSrc]) (a := DlOutRcvSrc)
    (Q1 := fun _ rs s' => ((∀ i' m', rs.1 = some (i', m') → i' ≤ (u + 1) * (maxForwardJumps + 1) ∧ SatPl(capK) m') ∧
      HInv(capK, u + 1) rs.2) ∧ StOut s') ?_ ?_
  · refine J.callC_pure _ _ _ hRcvRen hNlRcv rfl (Nat.two_pow_pos w) hRcv
      (fun ρ s hp => by rw [env1_eta ρ]; exact ⟨⟨trivial, hp.1.1.1, hp.1.1.2.1, hp.1.1.2.2⟩, hp.1.2⟩)
      (fun _ _ _ _ _ hq => ⟨⟨fun i' m' h => (hq.1.1 i' m' h).2, hq.1.2.2.2⟩, hq.2⟩)
  · refine J.caseOpt_pure (.fst (.var .zero)) rfl (Nat.two_pow_pos w)
      (J.ret_pure _ rfl (Nat.two_pow_pos w) fun ρ s hp => by rw [env2_eta ρ]; exact ⟨⟨trivial, hp.1.2.1.2⟩, hp.1.2.2⟩) ?_
    refine J.ret_expr _
      (ijSome_hybExprOK (idOf := idOf) (Af := Af) (Wdf := Wdf) la
        (P := fun ρ => ((envHd ρ).1 ≤ (u + 1) * (maxForwardJumps + 1) ∧ SatPl(capK) (envHd ρ).2) ∧
          HInv(capK, u + 1) (envHd (envTl ρ)).2)
        hF.h1w hF.hLim1 (fun _ hp => hp.1) (fun _ hp => hp.2) hRem0)
      (fun ρ _ hp => by rcases ρ with _ | ⟨⟨i', m'⟩, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩; exact ⟨hp.1.2.1.1 i' m' hp.2, hp.1.2.1.2⟩)
      (fun _ _ _ hp hq => ⟨hq, hp.1.2.2⟩)

end DlIjHyb

private theorem realDlStep_of_kd_sessOK_le {capK capQ u jPos mSlot uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (la : Bool) (hu : u ≤ uMax) (hjPos : Fits w jPos) (hmSlot1 : Fits w (mSlot + 1))
    (ctx : KQCtx (idOf := idOf) (Af := Af) (Wdf := Wdf) capK capQ uMax qR j Bbool Bs128 Bs256 Bkd opW) :
    ∃ Bdl : ℕ, ShieldLe Bdl (realDlStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs256 Bkd opW) ∧
      SOF (fun ρ : Env [.prod fig8PubAdT lctT, hybSessStTy ℓ Pt] =>
          SatAd(capQ) (envHd ρ).1 ∧ SatLct(capQ) (envHd ρ).2 ∧ HInv(capK, u) (envHd (envTl ρ)))
        (LRc (realDlStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jPos mSlot la))
        (fun _ rs => SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) Bdl := by
  have hF := budgetFits_of_router hu ctx.hBK
  obtain ⟨Bfind, hBfind_le, hFind0⟩ := SessOK.shieldB (findInTransitBody_asym_sessOK (idOf := idOf) ctx.hKQ ctx.hBQ opW ctx.hHQ)
  obtain ⟨Brcv, hBrcv_le, hRcv0⟩ := receiveBody_of_kd_real_sessOK_le (u := u) (jPos := jPos) (mSlot := mSlot) la hu hjPos hmSlot1 ctx
  obtain ⟨BeqM, hBeqM_le, hEqM0⟩ := SessOK.shieldB (eqPlainExpr_sessOK (I := I0) (A := Af) (Wd := Wdf) ctx.hBK opW ctx.hHK)
  have hRem0 := removeFromTransitBody_sessOK (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (idOf := idOf) (capK := capK) (u := u + 1) ctx.hBK
  have hBody := deliverBody_hyb_ok (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf)) la hu hF
    (fun _ => True) (fun _ => True) (fun _ h => h) (fun _ => .ret .none) trivial
    (SessOK.conseq hRcv0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl) hRem0 ctx.hBK.fits_qSim rfl hFind0 hEqM0
  exact ⟨Bfind + Brcv + BeqM, ⟨Nat.add_le_add (Nat.add_le_add hBfind_le.out hBrcv_le.out) hBeqM_le.out⟩,
    liftRealHybStep_call0 (qSrc := .prod (bt .ad) (.prod .nat (bt .ct))) (rSrc := .opt (rrTy (bt .msg)))
      (Pm := fun d => SatAd(capQ) d.1.1 ∧ SatLct(capQ) d.1.2 ∧ HInv(capK, u) d.2)
      (Qm := fun _ rs => SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) _ _ rfl
      (SessOK.conseq hBody (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h.1) le_rfl)⟩

private theorem slotDlStep_of_kd_sessOK_le {capK capQ u N uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (nf la : Bool) (hu : u ≤ uMax) (hN1 : Fits w (N + 1))
    (ctx : KQCtx (idOf := idOf) (Af := Af) (Wdf := Wdf) capK capQ uMax qR j Bbool Bs128 Bs256 Bkd opW) :
    ∃ Bdl : ℕ, ShieldLe Bdl (slotDlStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW) ∧
      SOF (fun ρ : Env [.prod fig8PubAdT lctT, slotSessStTy ℓ Pt] =>
          SatAd(capQ) (envHd ρ).1 ∧ SatLct(capQ) (envHd ρ).2 ∧ SInv(capK, u) (envHd (envTl ρ)))
        (LRc (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N la))
        (fun _ rs => SatRr(capK, u) rs.1 ∧ SInv(capK, u + 1) rs.2) Bdl := by
  have hF := budgetFits_of_router hu ctx.hBK
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  obtain ⟨Bfind, hBfind_le, hFind0⟩ := SessOK.shieldB (findInTransitBody_asym_sessOK (idOf := idOf) ctx.hKQ ctx.hBQ opW ctx.hHQ)
  obtain ⟨Brcv, hBrcv_le, hRcv0⟩ := receiveBody_of_kd_slot_substOK_le (u := u) (jPos := N) (mSlot := N)
    nf la hu (lt_of_le_of_lt (Nat.le_succ N) hN1) hN1 ctx
  obtain ⟨BeqM, hBeqM_le, hEqM0⟩ := SessOK.shieldB (eqPlainExpr_sessOK (I := I0) (A := Af) (Wd := Wdf) ctx.hBK opW ctx.hHK)
  have hRem0 := removeFromTransitBody_sessOK (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (idOf := idOf) (capK := capK) (u := u + 1) ctx.hBK
  have hBody := deliverBody_hyb_ok (slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl) la hu hF
    (TInv(capK, u)) (TInv(capK, u + 1)) (fun _ h idx => (h idx).mono le_rfl (Nat.le_succ u) le_rfl)
    (sDecS (idOf := idOf)) (multiMacroBundle_noMLoops _ rfl) hRcv0 hRem0 ctx.hBK.fits_qSim rfl hFind0 hEqM0
  exact ⟨Bfind + Brcv + BeqM, ⟨Nat.add_le_add (Nat.add_le_add hBfind_le.out hBrcv_le.out) hBeqM_le.out⟩,
    (liftSlotHybStep_call0 (qSrc := .prod (bt .ad) (.prod .nat (bt .ct))) (rSrc := .opt (rrTy (bt .msg))) nf (2 * qR + 4)
      (deliverBody Ae ChG 1 1 maxForwardJumps (2 * qR + 4) N N la (some (sDecS (idOf := idOf))))
      (deliverBody (Γ := []) Ae ChG 1 1 maxForwardJumps (2 * qR + 4) N N la (some (sDecS (idOf := idOf))))
      rfl (multiMacroBundle_noMLoops _ rfl)
      (Pm := fun d s => (SatAd(capQ) d.1.1 ∧ SatLct(capQ) d.1.2 ∧ HInv(capK, u) d.2) ∧ TInv(capK, u) s)
      (Qm := fun _ rs s' => (SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) ∧ TInv(capK, u + 1) s')
      (hBody _)).conseq
      (fun _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (fun _ _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩) le_rfl⟩

private theorem realIjStep_of_kd_sessOK_le {capK capQ u jPos mSlot uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (la : Bool) (hu : u ≤ uMax) (hjPos : Fits w jPos) (hmSlot1 : Fits w (mSlot + 1))
    (ctx : KQCtx (idOf := idOf) (Af := Af) (Wdf := Wdf) capK capQ uMax qR j Bbool Bs128 Bs256 Bkd opW) :
    ∃ Bij : ℕ, ShieldLe Bij (realIjStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs256 Bkd opW) ∧
      SOF (fun ρ : Env [.prod fig8PubAdT lctT, hybSessStTy ℓ Pt] =>
          SatAd(capQ) (envHd ρ).1 ∧ SatLct(capQ) (envHd ρ).2 ∧ HInv(capK, u) (envHd (envTl ρ)))
        (LRc (realIjStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jPos mSlot la))
        (fun _ rs => SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) Bij := by
  have hF := budgetFits_of_router hu ctx.hBK
  obtain ⟨Bany, hBany_le, hAny0⟩ := SessOK.shieldB (anyInTransitBody_asym_sessOK (idOf := idOf) ctx.hKQ ctx.hBQ opW ctx.hHQ)
  obtain ⟨Brcv, hBrcv_le, hRcv0⟩ := receiveBody_of_kd_real_sessOK_le (u := u) (jPos := jPos) (mSlot := mSlot) la hu hjPos hmSlot1 ctx
  have hRem0 := removeFromTransitBody_sessOK (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (idOf := idOf) (capK := capK) (u := u + 1) ctx.hBK
  have hBody := injectBody_hyb_ok (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf)) la hu hF
    (fun _ => True) (fun _ => True) (fun _ h => h) (fun _ => .ret .none) trivial
    (SessOK.conseq hRcv0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl) hRem0 rfl hAny0
  exact ⟨Bany + Brcv, ⟨Nat.add_le_add hBany_le.out hBrcv_le.out⟩,
    liftRealHybStep_call0 (qSrc := .prod (bt .ad) (.prod .nat (bt .ct))) (rSrc := .opt (rrTy (bt .msg)))
      (Pm := fun d => SatAd(capQ) d.1.1 ∧ SatLct(capQ) d.1.2 ∧ HInv(capK, u) d.2)
      (Qm := fun _ rs => SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) _ _ rfl
      (SessOK.conseq hBody (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h.1) le_rfl)⟩

private theorem slotIjStep_of_kd_sessOK_le {capK capQ u N uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (nf la : Bool) (hu : u ≤ uMax) (hN1 : Fits w (N + 1))
    (ctx : KQCtx (idOf := idOf) (Af := Af) (Wdf := Wdf) capK capQ uMax qR j Bbool Bs128 Bs256 Bkd opW) :
    ∃ Bij : ℕ, ShieldLe Bij (slotIjStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW) ∧
      SOF (fun ρ : Env [.prod fig8PubAdT lctT, slotSessStTy ℓ Pt] =>
          SatAd(capQ) (envHd ρ).1 ∧ SatLct(capQ) (envHd ρ).2 ∧ SInv(capK, u) (envHd (envTl ρ)))
        (LRc (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N la))
        (fun _ rs => SatRr(capK, u) rs.1 ∧ SInv(capK, u + 1) rs.2) Bij := by
  have hF := budgetFits_of_router hu ctx.hBK
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  obtain ⟨Bany, hBany_le, hAny0⟩ := SessOK.shieldB (anyInTransitBody_asym_sessOK (idOf := idOf) ctx.hKQ ctx.hBQ opW ctx.hHQ)
  obtain ⟨Brcv, hBrcv_le, hRcv0⟩ := receiveBody_of_kd_slot_substOK_le (u := u) (jPos := N) (mSlot := N)
    nf la hu (lt_of_le_of_lt (Nat.le_succ N) hN1) hN1 ctx
  have hRem0 := removeFromTransitBody_sessOK (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (idOf := idOf) (capK := capK) (u := u + 1) ctx.hBK
  have hBody := injectBody_hyb_ok (slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl) la hu hF
    (TInv(capK, u)) (TInv(capK, u + 1)) (fun _ h idx => (h idx).mono le_rfl (Nat.le_succ u) le_rfl)
    (sDecS (idOf := idOf)) (multiMacroBundle_noMLoops _ rfl) hRcv0 hRem0 rfl hAny0
  exact ⟨Bany + Brcv, ⟨Nat.add_le_add hBany_le.out hBrcv_le.out⟩,
    (liftSlotHybStep_call0 (qSrc := .prod (bt .ad) (.prod .nat (bt .ct))) (rSrc := .opt (rrTy (bt .msg))) nf (2 * qR + 4)
      (injectBody Ae ChG 1 1 maxForwardJumps (2 * qR + 4) N N la (some (sDecS (idOf := idOf))))
      (injectBody (Γ := []) Ae ChG 1 1 maxForwardJumps (2 * qR + 4) N N la (some (sDecS (idOf := idOf))))
      rfl (multiMacroBundle_noMLoops _ rfl)
      (Pm := fun d s => (SatAd(capQ) d.1.1 ∧ SatLct(capQ) d.1.2 ∧ HInv(capK, u) d.2) ∧ TInv(capK, u) s)
      (Qm := fun _ rs s' => (SatRr(capK, u) rs.1 ∧ HInv(capK, u + 1) rs.2) ∧ TInv(capK, u + 1) s')
      (hBody _)).conseq
      (fun _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (fun _ _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩) le_rfl⟩

end

/-! ### 4. `RouterBoundedInv`, `lPubOfExpr`, `runLazyPubSess`, & `routerQueryMacro_sessOK` -/

private theorem routerBoundedInv_valFitsW {capK uMax qR j : ℕ}
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) :
    ∀ u r, RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u r →
      ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) r := by
  intro u r ⟨hu1, hreal, hslot⟩
  have hw_pos : 0 < w := by have := hBK.1; omega
  have hKFit : Fits w capK := hBK.fits_cap
  have hMaxFit : Fits w (maxWNat w) := fits_maxWNat hw_pos
  have hNat4 : 4 * ((uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8) < 2 ^ w := hBK.2.2.2.1
  have hu1Fit : Fits w (uMax + 1) := by
    have : uMax + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) :=
      Nat.le_mul_of_pos_right (uMax + 1) (Nat.succ_pos maxForwardJumps)
    show uMax + 1 < 2 ^ w; omega
  have hLimFit : Fits w ((uMax + 1) * (maxForwardJumps + 1)) := by
    show (uMax + 1) * (maxForwardJumps + 1) < 2 ^ w; omega
  have hRecCaps : Caps w (HybRecAtomTy ℓ Pt) (hybRecShp capK (maxWNat w)) :=
    caps_ofCaps hKFit (Nat.two_pow_pos w) hMaxFit (HybRecAtomTy ℓ Pt)
  have hHybCaps : Caps w (hybSessStTy ℓ Pt) (hybSessShp capK (uMax + 1) (maxWNat w)) :=
    ⟨⟨⟨⟨⟨trivial, hu1Fit⟩, ⟨hu1Fit, hLimFit⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
      ⟨⟨⟨hu1Fit, hRecCaps⟩, ⟨hu1Fit, hu1Fit⟩⟩, ⟨⟨hLimFit, hKFit⟩, ⟨hKFit, trivial⟩⟩⟩⟩,
     ⟨trivial, ⟨hKFit, ⟨hLimFit, ⟨hKFit, hKFit⟩⟩⟩⟩⟩
  have hSlotCaps : Caps w (saltSlotStAtomTy ℓ Pt) (saltSlotShp capK (uMax + 1) (maxWNat w)) :=
    ⟨⟨caps_ofCaps hKFit (Nat.two_pow_pos w) hMaxFit slotAdT,
      caps_ofCaps hKFit (Nat.two_pow_pos w) (Nat.two_pow_pos w) wireSaltCtT⟩,
     ⟨hu1Fit, ⟨hKFit, caps_ofCaps hKFit (Nat.two_pow_pos w) (Nat.two_pow_pos w) ReductionDsl.derivedMsgKeysT⟩⟩⟩
  refine ⟨fun s _ => ⟨trivial, ?_⟩, fun s _ => ⟨trivial, ?_⟩⟩
  · cases hs : (r.1 s).2 with
    | none => exact trivial
    | some hst =>
      exact valFitsW_of_sat (enc := aEnc ℓ Pt) w (hybSessStTy ℓ Pt) _ hst hHybCaps
        (sat_hybSessShp_of_inv hu1 (le_maxWNat_of_fits hu1Fit) (hreal s hst hs))
  · cases hs : (r.2 s).2 with
    | none => exact trivial
    | some st =>
      exact ⟨valFitsW_of_sat (enc := aEnc ℓ Pt) w (hybSessStTy ℓ Pt) _ st.1 hHybCaps
          (sat_hybSessShp_of_inv hu1 (le_maxWNat_of_fits hu1Fit) (hslot s st hs).1),
        fun idx _ => valFitsW_of_sat (enc := aEnc ℓ Pt) w (saltSlotStAtomTy ℓ Pt) _ (st.2 idx) hSlotCaps
          (sat_saltSlotShp_of_inv ((hslot s st hs).2 idx |>.mono le_rfl hu1 le_rfl))⟩

section
omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private def lPubBodyFs (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} : Expr (atomicFsOps ℓ Pt C encT) (wireSaltCtT :: Γ) (.opt lpubT) :=
  .caseOpt (opPure ℓ Pt C encT .signalMsgParse (opPure ℓ Pt C encT .bytesAppend8
    (.pair (.fst (.fst (.var .zero))) (opPure ℓ Pt C encT (.bytesLit 8 (List.replicate 8 0#8)) .unit))))
    .none (.some (.pair (.snd (.snd (.snd (.fst (.var .zero)))))
      (.pair (.fst (.snd (.snd (.var .zero))))
        (.pair (.snd (.var (.succ .zero))) (.snd (.snd (.snd (.var .zero))))))))

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem lPubOfExpr_eq_letE {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) :
    lPubOfExpr ℓ Pt C encT cV = .letE cV (lPubBodyFs ℓ Pt C encT) := rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private def lPubSndSndRen {sTy : Ty (atomicSig ℓ Pt)} :
    ∀ ⦃u⦄, Var [wireSaltCtT, wireSaltCtT] u → Var [wireSaltCtT, .prod fig8HdrT lctT, .prod .bool (.opt sTy)] u
  | _, .zero => .zero
  | _, .succ .zero => .zero

omit [BitCodec Pt] [SampleableType Pt] in
private theorem lPubBodyFs_ren {sTy : Ty (atomicSig ℓ Pt)} :
    liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (lPubBodyFs ℓ Pt C encT (Γ := [.prod fig8HdrT lctT, .prod .bool (.opt sTy)])) =
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (lPubBodyFs ℓ Pt C encT (Γ := [wireSaltCtT]))).renameM (lPubSndSndRen (sTy := sTy)) := rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem lPubBodyFs_qFree :
    LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (liftFsExpr (lPubBodyFs ℓ Pt C encT (Γ := [wireSaltCtT]))) := by
  unfold LiftQFree; rw [Computational.Proofs.WordRAM.Session.LiftReExprSOK.qFree_liftReX_eq]; rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem lPubOfExpr_var_qFree :
    LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam
      (liftFsExpr (lPubOfExpr ℓ Pt C encT (Γ := [wireSaltCtT]) (.var .zero))) := by
  unfold LiftQFree; rw [Computational.Proofs.WordRAM.Session.LiftReExprSOK.qFree_liftReX_eq]; rfl

attribute [local irreducible] lPubBodyFs

private theorem lPubOfExpr_sndSnd_eval_sessOK {sTy : Ty (atomicSig ℓ Pt)} {capPub uMax qR j : ℕ}
    (hBPub : FsMultiRouterBudget w capPub uMax ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) (hHPub : RH(capPub, opW)) :
    SOF (fun ρ : Env [.prod fig8HdrT lctT, .prod .bool (.opt sTy)] => SatCt(capPub) (envHd ρ).2.2)
      (LRe (liftFsExpr (lPubOfExpr ℓ Pt C encT (.snd (.snd (.var .zero))))))
      (fun ρ o => Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capPub + 72)) o ∧
        o = (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd ρ).2.2 .nil))
      (lPubZeroBudget (w := w) capPub opW) := by
  let e1 : Expr FOps [wireSaltCtT] (.opt lpubT) := liftFsExpr (lPubOfExpr ℓ Pt C encT (.var .zero))
  let b1 : Expr FOps [wireSaltCtT, wireSaltCtT] (.opt lpubT) :=
    liftFsExpr (lPubBodyFs ℓ Pt C encT (Γ := [wireSaltCtT]))
  let b2 : Expr FOps [wireSaltCtT, .prod fig8HdrT lctT, .prod .bool (.opt sTy)] (.opt lpubT) :=
    liftFsExpr (lPubBodyFs ℓ Pt C encT (Γ := [.prod fig8HdrT lctT, .prod .bool (.opt sTy)]))
  have he1_let : e1 = .letE (.var .zero) b1 := by
    change liftFsExpr (lPubOfExpr ℓ Pt C encT (.var .zero)) = _; rw [lPubOfExpr_eq_letE]; rfl
  have h1 := lPubOfExpr_sessOK (I := I0) (hw0 := hw0) (A := Af) (Wd := Wdf) hBPub opW hHPub
  unfold liftReE at h1
  rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I0 hw0 e1
    (lPubOfExpr_var_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))] at h1
  have he1_eval : ∀ x0 : wireSaltCtT.denote,
      (liftReX C K Dh encPt encT decT lam b1).eval (.cons x0 (.cons x0 .nil)) =
        (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons x0 .nil) := fun x0 =>
    (show (liftReX C K Dh encPt encT decT lam b1).eval (.cons x0 (.cons x0 .nil)) =
      (liftReX C K Dh encPt encT decT lam e1).eval (.cons x0 .nil) by rw [he1_let]; rfl).trans
      ((Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.liftReX_eval C K Dh encPt encT decT lam e1 (.cons x0 .nil)).trans
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftFsExpr_eval
          (lPubOfExpr ℓ Pt C encT (.var .zero)) (.cons x0 .nil)))
  have h1_dest : ∀ (x0 : wireSaltCtT.denote), SatCt(capPub) x0 → ValFitsW w (aEnc ℓ Pt) wireSaltCtT x0 →
      exprFitsW w (aEnc ℓ Pt) (liftReX C K Dh encPt encT decT lam b1) (.cons x0 (.cons x0 .nil)) ∧
      exprWork (fun o x => Wdf.f o x) (liftReX C K Dh encPt encT decT lam b1) (.cons x0 (.cons x0 .nil)) ≤
        lPubZeroBudget (w := w) capPub opW ∧
      Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capPub + 72))
        ((liftReX C K Dh encPt encT decT lam b1).eval (.cons x0 (.cons x0 .nil))) := by
    intro x0 hsat hfit0; have hd := SessOK.ret_dest h1 (.cons x0 .nil) hsat ⟨hfit0, trivial⟩
    rw [he1_let] at hd; have hw := hd.2.1
    change 0 + exprWork _ (liftReX C K Dh encPt encT decT lam b1) (.cons x0 (.cons x0 .nil)) ≤ _ at hw
    rw [Nat.zero_add] at hw; exact ⟨hd.1.2, hw, hd.2.2⟩
  have hb1 : SOF (fun ρ : Env [wireSaltCtT, wireSaltCtT] => envHd ρ = envHd (envTl ρ) ∧ SatCt(capPub) (envHd ρ))
      (LRe b1) (fun ρ o => Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capPub + 72)) o ∧
        o = (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd ρ) .nil)) (lPubZeroBudget (w := w) capPub opW) := by
    rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I0 hw0 b1
      (lPubBodyFs_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))]
    exact SessOK.ret Af Wdf
      (fun ρ ⟨heq, hsat⟩ hρ => by rcases ρ with _ | ⟨x0, _ | ⟨_, _ | _⟩⟩; cases heq; exact (h1_dest x0 hsat hρ.1).1)
      (fun ρ ⟨heq, hsat⟩ hρ => by rcases ρ with _ | ⟨x0, _ | ⟨_, _ | _⟩⟩; cases heq; exact ⟨(h1_dest x0 hsat hρ.1).2.2, he1_eval x0⟩)
      (fun ρ ⟨heq, hsat⟩ hρ => by rcases ρ with _ | ⟨x0, _ | ⟨_, _ | _⟩⟩; cases heq; exact (h1_dest x0 hsat hρ.1).2.1)
  have hb2 : SOF (fun ρ : Env [wireSaltCtT, .prod fig8HdrT lctT, .prod .bool (.opt sTy)] =>
        SatCt(capPub) (envHd (envTl ρ)).2.2 ∧ (envHd ρ = (envHd (envTl ρ)).2.2 ∧ SatCt(capPub) (envHd ρ)))
      (LRe b2) (fun ρ o => Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capPub + 72)) o ∧
        o = (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd (envTl ρ)).2.2 .nil))
      (lPubZeroBudget (w := w) capPub opW) := by
    change SOF _ (LRe (liftFsExpr (lPubBodyFs ℓ Pt C encT (Γ := [.prod fig8HdrT lctT, .prod .bool (.opt sTy)])))) _ _
    rw [lPubBodyFs_ren]
    exact SessOK.liftReE_renameM lPubSndSndRen hb1 fun ρ' hp hρ' => by
      have hfit0 : ValFitsW w (aEnc ℓ Pt) wireSaltCtT (envHd ρ') := by rcases ρ' with _ | ⟨_, _⟩; exact hρ'.1
      exact ⟨.cons (envHd ρ') (.cons (envHd ρ') .nil), ⟨rfl, hp.2.2⟩, ⟨hfit0, hfit0, trivial⟩,
        (fun _ v => by rcases ρ' with _ | ⟨_, _⟩; cases v with | zero => rfl | succ v' => cases v' with | zero => rfl | succ v'' => cases v''),
        fun _ hy => by rw [← hp.2.1]; exact hy⟩
  have hLet := SessOK.liftReE_letE
    (Q := fun (ρ : Env [.prod fig8HdrT lctT, .prod .bool (.opt sTy)]) o =>
      Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capPub + 72)) o ∧
      o = (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd ρ).2.2 .nil))
    (.snd (.snd (.var .zero))) b2
    (SessOK.liftRe_ret_pure (I := I0) (enc := aEnc ℓ Pt) (A := Af) (Wd := Wdf)
      (P := fun ρ : Env [.prod fig8HdrT lctT, .prod .bool (.opt sTy)] => SatCt(capPub) (envHd ρ).2.2)
      (Q := fun ρ x => x = (envHd ρ).2.2 ∧ SatCt(capPub) x)
      (.snd (.snd (.var .zero))) rfl (Nat.two_pow_pos w)
      fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩; exact ⟨rfl, hp⟩) hb2
  rw [lPubOfExpr_eq_letE]
  exact (sessOK_of_comp_eq hLet rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
end

private theorem liftRe_renUnit2 {sTy b entryTy cod : Ty (atomicSig ℓ Pt)}
    {P : sTy.denote → Prop} {Q : cod.denote → Prop} {B : ℕ} {m : Comp FOps (withAtomicSmp I0) [.unit, sTy] cod}
    (h : SOF (fun ρ => P (envHd (envTl ρ))) (LRc m) (fun _ y => Q y) B) :
    SOF (fun ρ : Env [sTy, b, .unit, entryTy] => P (envHd ρ)) (LRc (m.renameM renUnit2)) (fun _ y => Q y) B :=
  SessOK.liftRe_renameM renUnit2 h fun ρ' hp hρ' => by
    have hfit0 : ValFitsW w (aEnc ℓ Pt) sTy (envHd ρ') := by rw [env_cons_eta ρ'] at hρ'; exact hρ'.1
    exact ⟨.cons () (.cons (envHd ρ') .nil), hp, ⟨trivial, hfit0, trivial⟩,
      (fun _ v => by
        rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟩, _ | ⟨_, _ | _⟩⟩⟩⟩
        cases v with | zero => rfl | succ v' => cases v' with | zero => rfl | succ v'' => cases v''),
      fun _ hy => hy⟩

local notation "RBInv" => RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w)
local notation "LRIn" => LocalRouterIn (ℓ := ℓ) (Pt := Pt) (w := w)
local notation "LROut" => LocalRouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT)
local notation "RIn" => RouterIn (ℓ := ℓ) (Pt := Pt) (w := w)
local notation "ROut" => RouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT)

private def stepLazyBudget (capIn Binit Btr Bch Bcs Bdl Bij : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : FSHdrTag → ℕ
  | .tr => Binit + Btr
  | .ch => Binit + Bch
  | .cs => Binit + Bcs
  | .cr => Binit
  | .dl => lPubZeroBudget (w := w) capIn opW + (Binit + Bdl)
  | .ij => lPubZeroBudget (w := w) capIn opW + (Binit + Bij)

private theorem runLazyPubSess_pair_arm {sTy domT argT : Ty (atomicSig ℓ Pt)}
    {SInv : ℕ → sTy.denote → Prop} {PIn : domT.denote → Prop} {PArg : argT.denote → Prop}
    {QOut : (Ty.opt lctT).denote → Prop} {u Binit Bstep : ℕ}
    {mkInit : Comp FOps I0 [] sTy} {eArg : Expr FOps [sTy, .opt sTy, domT, .prod .bool (.opt sTy)] argT}
    {stepS : Comp FOps I0 [argT, sTy] (.prod (.opt lctT) sTy)} (hb : pureBoundE eArg = some 0)
    (hArg : ∀ ρ : Env [sTy, .opt sTy, domT, .prod .bool (.opt sTy)], PIn (envHd (envTl (envTl ρ))) → PArg (eArg.eval ρ))
    (hInit : SOF (fun _ => True) (LRc mkInit) (fun _ s => SInv u s) Binit)
    (hStep : SOF (fun ρ : Env [argT, sTy] => PArg (envHd ρ) ∧ SInv u (envHd (envTl ρ))) (LRc stepS)
      (fun _ rs => QOut rs.1 ∧ SInv (u + 1) rs.2) Bstep) :
    SOF (fun ρ : Env [domT, .prod .bool (.opt sTy)] => PIn (envHd ρ) ∧ (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
      (LRc (.bind (.ret (.snd (.var (.succ .zero))))
        (.bind ((ensureSessInit ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
          (.bind (.ret eArg) (.bind (stepS.renameM renId2)
            (.ret (.pair (.fst (.var .zero))
              (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.some (.snd (.var .zero)))))))))))
      (fun _ y => QOut y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s)) (Binit + Bstep) := by
  let entryTy : Ty (atomicSig ℓ Pt) := .prod .bool (.opt sTy)
  have h1 := retP Af Wdf (P := fun ρ : Env [domT, entryTy] => PIn (envHd ρ) ∧ (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
    (Q := fun _ optS => ∀ s, optS = some s → SInv u s) (.snd (.var (.succ .zero))) rfl (Nat.two_pow_pos w)
    fun ρ hp _ => by rw [env2_eta ρ]; exact hp.2
  have h2 := SessOK.liftRe_renId1 (Γ := [domT, entryTy])
    (P := fun optS : (Ty.opt sTy).denote => ∀ s, optS = some s → SInv u s) (Q := fun _ s => SInv u s)
    (ensureSessInit_sessOK (Af := Af) (Wdf := Wdf) hInit)
  have h3 := retP Af Wdf (P := fun ρ : Env [sTy, .opt sTy, domT, entryTy] =>
      ((PIn (envHd (envTl (envTl ρ))) ∧ (∀ s, (envHd (envTl (envTl (envTl ρ)))).2 = some s → SInv u s)) ∧
       (∀ s, envHd (envTl ρ) = some s → SInv u s)) ∧ SInv u (envHd ρ))
    (Q := fun _ adm => PArg adm) eArg hb (Nat.two_pow_pos w) fun ρ hp _ => hArg ρ hp.1.1.1
  have h4 := SessOK.liftRe_renId2 (Γ := [.opt sTy, domT, entryTy])
    (P := fun (adm : argT.denote) s => PArg adm ∧ SInv u s)
    (Q := fun _ _ (rs : (Ty.prod (.opt lctT) sTy).denote) => QOut rs.1 ∧ SInv (u + 1) rs.2) hStep
  have h5 := retP Af Wdf (P := fun ρ : Env [.prod (.opt lctT) sTy, argT, sTy, .opt sTy, domT, entryTy] =>
      QOut (envHd ρ).1 ∧ SInv (u + 1) (envHd ρ).2)
    (Q := fun _ (y : (Ty.prod (.opt lctT) entryTy).denote) => QOut y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s))
    (.pair (.fst (.var .zero)) (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.some (.snd (.var .zero)))))
    rfl (Nat.two_pow_pos w) fun ρ hp _ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩
      exact ⟨hp.1, fun _ hs => by cases hs; exact hp.2⟩
  exact (SessOK.liftRe_bind h1 (SessOK.liftRe_bind (h2.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
    (SessOK.liftRe_bind h3 (SessOK.liftRe_bind (h4.conseq (fun _ h => ⟨h.2, h.1.2⟩) (fun _ _ _ h => h) le_rfl)
      (h5.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl))))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem runLazyPubSess_unit_arm {sTy outT : Ty (atomicSig ℓ Pt)}
    {SInv : ℕ → sTy.denote → Prop} {QOut : outT.denote → Prop} {u Binit Bstep : ℕ}
    {mkInit : Comp FOps I0 [] sTy} {stepS : Comp FOps I0 [.unit, sTy] (.prod outT sTy)}
    {flagE : Expr FOps [.prod outT sTy, sTy, .opt sTy, .unit, .prod .bool (.opt sTy)] .bool}
    (hb : pureBoundE (.pair (.fst (.var .zero)) (.pair flagE (.some (.snd (.var .zero))))) = some 0)
    (hInit : SOF (fun _ => True) (LRc mkInit) (fun _ s => SInv u s) Binit)
    (hStep : SOF (fun ρ : Env [.unit, sTy] => SInv u (envHd (envTl ρ))) (LRc stepS)
      (fun _ rs => QOut rs.1 ∧ SInv (u + 1) rs.2) Bstep) :
    SOF (fun ρ : Env [.unit, .prod .bool (.opt sTy)] => True ∧ (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
      (LRc (.bind (.ret (.snd (.var (.succ .zero))))
        (.bind ((ensureSessInit ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
          (.bind (stepS.renameM renUnit2)
            (.ret (.pair (.fst (.var .zero)) (.pair flagE (.some (.snd (.var .zero))))))))))
      (fun _ y => QOut y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s)) (Binit + Bstep) := by
  let entryTy : Ty (atomicSig ℓ Pt) := .prod .bool (.opt sTy)
  have h1 := retP Af Wdf (P := fun ρ : Env [.unit, entryTy] => True ∧ (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
    (Q := fun _ optS => ∀ s, optS = some s → SInv u s) (.snd (.var (.succ .zero))) rfl (Nat.two_pow_pos w)
    fun ρ hp _ => by rw [env2_eta ρ]; exact hp.2
  have h2 := SessOK.liftRe_renId1 (Γ := [.unit, entryTy])
    (P := fun optS : (Ty.opt sTy).denote => ∀ s, optS = some s → SInv u s) (Q := fun _ s => SInv u s)
    (ensureSessInit_sessOK (Af := Af) (Wdf := Wdf) hInit)
  have h3 := liftRe_renUnit2 (b := .opt sTy) (entryTy := entryTy) hStep
  have h4 := retP Af Wdf (P := fun ρ : Env [.prod outT sTy, sTy, .opt sTy, .unit, entryTy] => QOut (envHd ρ).1 ∧ SInv (u + 1) (envHd ρ).2)
    (Q := fun _ (y : (Ty.prod outT entryTy).denote) => QOut y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s))
    (.pair (.fst (.var .zero)) (.pair flagE (.some (.snd (.var .zero))))) hb (Nat.two_pow_pos w)
    fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩; exact ⟨hp.1, fun _ hs => by cases hs; exact hp.2⟩
  exact (SessOK.liftRe_bind h1 (SessOK.liftRe_bind (h2.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
    (SessOK.liftRe_bind (h3.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
      (h4.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem runLazyPubSess_pub_arm {sTy : Ty (atomicSig ℓ Pt)}
    {SInv : ℕ → sTy.denote → Prop} {capK capIn u uMax qR j Binit Bstep : ℕ}
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    {mkInit : Comp FOps I0 [] sTy}
    {noneOutE : Expr FOps [.prod fig8HdrT lctT, .prod .bool (.opt sTy)] (.opt (fsRrT (.prod lpubT PlainT)))}
    {stepS : Comp FOps I0 [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy)}
    (hNonePure : pureBoundE (.pair noneOutE (.var (.succ .zero))) = some 0)
    (hNoneOut : ∀ ρ : Env [.prod fig8HdrT lctT, .prod .bool (.opt sTy)], LROut capK capIn .dl u (envHd ρ) (noneOutE.eval ρ))
    (hInit : SOF (fun _ => True) (LRc mkInit) (fun _ s => SInv u s) Binit)
    (hSInvMono : ∀ {u s}, SInv u s → SInv (u + 1) s)
    (hBIn : FsMultiRouterBudget w capIn uMax ℓ qR j) (hHIn : RH(capIn, opW))
    (hStep : SOF (fun (ρ : Env [.prod fig8PubAdT lctT, sTy]) =>
        SatAd(max capK (capIn + 72)) (envHd ρ).1 ∧ SatLct(max capK (capIn + 72)) (envHd ρ).2 ∧ SInv u (envHd (envTl ρ)))
      (LRc stepS) (fun _ rs => SatRr(capK, u) rs.1 ∧ SInv (u + 1) rs.2) Bstep) :
    SOF (fun ρ : Env [.prod fig8HdrT lctT, .prod .bool (.opt sTy)] =>
        LRIn capK capIn .dl (envHd ρ) ∧ (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
      (LRc (.caseOpt (liftFsExpr (lPubOfExpr ℓ Pt C encT (.snd (.snd (.var .zero)))))
        (.ret (.pair noneOutE (.var (.succ .zero))))
        (.bind (.ret (.snd (.var (.succ (.succ .zero)))))
          (.bind ((ensureSessInit ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
            (.bind (.ret (.pair (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ (.succ .zero)))))))
              (.bind (stepS.renameM renId2) (.bind (.ret (.fst (.var .zero)))
                (.ret (.pair (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (.var .zero)
                    (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
                  (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                    (.some (.snd (.var (.succ .zero))))))))))))))
      (fun ρ y => LROut capK capIn .dl u (envHd ρ) y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s))
      (lPubZeroBudget (w := w) capIn opW + (Binit + Bstep)) := by
  let entryTy : Ty (atomicSig ℓ Pt) := .prod .bool (.opt sTy)
  let domT : Ty (atomicSig ℓ Pt) := .prod fig8HdrT lctT
  let capQ := max capK (capIn + 72)
  have hPub := lPubOfExpr_sndSnd_eval_sessOK (sTy := sTy) (Af := Af) (Wdf := Wdf) hBIn opW hHIn
  have hNone : SOF (fun ρ : Env [domT, entryTy] =>
        (LRIn capK capIn .dl (envHd ρ) ∧ (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s)) ∧
        (Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capIn + 72)) none ∧
         (none : Option lpubT.denote) = (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd ρ).2.2 .nil)))
      (LRc (.ret (.pair noneOutE (.var (.succ .zero)))))
      (fun ρ y => LROut capK capIn .dl u (envHd ρ) y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s)) 0 :=
    retP Af Wdf _ hNonePure (Nat.two_pow_pos w) fun ρ hp _ =>
      ⟨hNoneOut ρ, fun s hs => by have hs0 := hp.1.2; rw [env2_eta ρ] at hs; exact hSInvMono (hs0 s hs)⟩
  let PSome : Env [lpubT, domT, entryTy] → Prop := fun ρ =>
    (LRIn capK capIn .dl (envHd (envTl ρ)) ∧ (∀ s, (envHd (envTl (envTl ρ))).2 = some s → SInv u s)) ∧
    (Sat (aEnc ℓ Pt) (.opt lpubT) (lpubShp (capIn + 72)) (some (envHd ρ)) ∧
     some (envHd ρ) = (lPubOfExpr ℓ Pt C encT (.var .zero)).eval (.cons (envHd (envTl ρ)).2.2 .nil))
  have h1 := retP Af Wdf (P := PSome) (Q := fun _ optS => ∀ s, optS = some s → SInv u s)
    (.snd (.var (.succ (.succ .zero)))) rfl (Nat.two_pow_pos w) fun ρ hp _ => by rw [env3_eta ρ]; exact hp.1.2
  have h2 := SessOK.liftRe_renId1 (Γ := [lpubT, domT, entryTy])
    (P := fun optS : (Ty.opt sTy).denote => ∀ s, optS = some s → SInv u s) (Q := fun _ s => SInv u s)
    (ensureSessInit_sessOK (Af := Af) (Wdf := Wdf) hInit)
  have h3 := retP Af Wdf (P := fun ρ : Env [sTy, .opt sTy, lpubT, domT, entryTy] =>
      (PSome (envTl (envTl ρ)) ∧ (∀ s, envHd (envTl ρ) = some s → SInv u s)) ∧ SInv u (envHd ρ))
    (Q := fun _ (adc : (Ty.prod fig8PubAdT lctT).denote) => SatAd(capQ) adc.1 ∧ SatLct(capQ) adc.2)
    (.pair (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ (.succ .zero))))
      (.snd (.var (.succ (.succ (.succ .zero)))))) rfl (Nat.two_pow_pos w) fun ρ hp _ => by
    have hin := hp.1.1.1.1
    have hpubQ : Sat (aEnc ℓ Pt) lpubT (ofCaps capQ 0 (maxWNat w) lpubT) (envHd (envTl (envTl ρ))) :=
      sat_mono (aEnc ℓ Pt) lpubT _ _ _
        (ofCaps_le (Nat.le_max_right capK (capIn + 72)) (Nat.zero_le 0) (Nat.zero_le _) lpubT) hp.1.1.2.1
    have hctQ : Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd (envTl (envTl (envTl ρ)))).2.2 :=
      sat_mono (aEnc ℓ Pt) wireSaltCtT _ _ _
        (ofCaps_le ((Nat.le_add_right capIn 72).trans (Nat.le_max_right capK (capIn + 72))) le_rfl le_rfl wireSaltCtT) hin.2.2
    rw [env5_eta ρ]; exact ⟨⟨hin.1, hpubQ⟩, ⟨hin.2.1, hctQ⟩⟩
  have h4 := SessOK.liftRe_renId2 (Γ := [.opt sTy, lpubT, domT, entryTy])
    (P := fun (adc : (Ty.prod fig8PubAdT lctT).denote) s => SatAd(capQ) adc.1 ∧ SatLct(capQ) adc.2 ∧ SInv u s)
    (Q := fun _ _ (rs : (Ty.prod (.opt (fsRrT PlainT)) sTy).denote) => SatRr(capK, u) rs.1 ∧ SInv (u + 1) rs.2) hStep
  have h5 := retP Af Wdf (P := fun ρ : Env [.prod (.opt (fsRrT PlainT)) sTy, .prod fig8PubAdT lctT, sTy, .opt sTy, lpubT, domT, entryTy] =>
      PSome (envTl (envTl (envTl (envTl ρ)))) ∧ SatRr(capK, u) (envHd ρ).1 ∧ SInv (u + 1) (envHd ρ).2)
    (Q := fun ρ optRr => optRr = (envHd ρ).1) (.fst (.var .zero)) rfl (Nat.two_pow_pos w)
    fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl
  have h6 := retP Af Wdf (P := fun ρ : Env [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) sTy, .prod fig8PubAdT lctT, sTy, .opt sTy, lpubT, domT, entryTy] =>
      (PSome (envTl (envTl (envTl (envTl (envTl ρ))))) ∧ SatRr(capK, u) (envHd (envTl ρ)).1 ∧ SInv (u + 1) (envHd (envTl ρ)).2) ∧
      envHd ρ = (envHd (envTl ρ)).1)
    (Q := fun ρ (y : (Ty.prod (.opt (fsRrT (.prod lpubT PlainT))) entryTy).denote) =>
      LROut capK capIn .dl u (envHd (envTl (envTl (envTl (envTl (envTl (envTl ρ))))))) y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s))
    (.pair (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.pair (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.some (.snd (.var (.succ .zero))))))
    rfl (Nat.two_pow_pos w) fun ρ hp _ => by
      have hpubSat := hp.1.1.2.1; have hpubEval := hp.1.1.2.2.symm
      have hrrSat : SatRr(capK, u) (envHd ρ) := by rw [hp.2]; exact hp.1.2.1
      have hs' := hp.1.2.2
      rcases ρ with _ | ⟨optRr, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
      dsimp only [envTl, envHd] at hpubSat hpubEval hrrSat hs'
      dsimp only [LocalRouterOut, mapRrWithPubExpr, exprWk1, Expr.renameM, Expr.eval, envTl, envHd]
      refine ⟨?_, fun _ hs => by cases hs; exact hs'⟩
      rcases optRr with _ | (_ | ⟨_, _ | _⟩)
      · exact ⟨trivial, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      · exact ⟨trivial, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      · exact ⟨⟨hrrSat.1, trivial⟩, (fun _ _ h => by cases h; exact hrrSat.1), (fun _ _ _ h => by cases h)⟩
      · exact ⟨⟨hrrSat.1, hpubSat, hrrSat.2⟩, (fun _ _ h => by cases h; exact hrrSat.1), (fun _ _ _ h => by cases h; exact hpubEval)⟩
  let QSome := fun (ρ : Env [lpubT, domT, entryTy]) (y : (Ty.prod (.opt (fsRrT (.prod lpubT PlainT))) entryTy).denote) =>
    LROut capK capIn .dl u (envHd (envTl ρ)) y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s)
  have hSome := (SessOK.liftRe_bind (Qb := QSome) h1
    (SessOK.liftRe_bind (Qb := fun ρ y => QSome (envTl ρ) y) (h2.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
      (SessOK.liftRe_bind (Qb := fun ρ y => QSome (envTl (envTl ρ)) y) h3
        (SessOK.liftRe_bind (Qb := fun ρ y => QSome (envTl (envTl (envTl ρ))) y)
          (h4.conseq (fun _ h => ⟨h.2.1, h.2.2, h.1.2⟩) (fun _ _ _ h => h) le_rfl)
          (SessOK.liftRe_bind (Qb := fun ρ y => QSome (envTl (envTl (envTl (envTl ρ)))) y)
            (h5.conseq (fun _ h => ⟨h.1.1.1.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h) le_rfl)
            (h6.conseq (fun _ h => ⟨⟨h.1.1.1.1.1, h.1.2.1, h.1.2.2⟩, h.2⟩) (fun _ _ _ h => h) le_rfl)))))).conseq
    (B' := Binit + Bstep) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SessOK.liftRe_caseOpt_any (liftFsExpr (lPubOfExpr ℓ Pt C encT (.snd (.snd (.var .zero)))))
    (hPub.conseq (fun _ h => h.1.2.2) (fun _ _ _ h => h) le_rfl) hNone hSome).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem runLazyPubSess_sessOK_le {sTy : Ty (atomicSig ℓ Pt)} {SInv : ℕ → sTy.denote → Prop}
    (hSInvMono : ∀ {u s}, SInv u s → SInv (u + 1) s)
    {capK capIn u uMax qR j Binit Btr Bch Bcs Bdl Bij : ℕ}
    (hBIn : FsMultiRouterBudget w capIn uMax ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) (hHIn : RH(capIn, opW))
    {mkInit : Comp FOps I0 [] sTy}
    {trS : Comp FOps I0 [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy)}
    {chS : Comp FOps I0 [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy)}
    {csS : Comp FOps I0 [.unit, sTy] (.prod (.opt fsSendStT) sTy)}
    {crS : Comp FOps I0 [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy)}
    {dlS ijS : Comp FOps I0 [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy)}
    (hInit : SOF (fun _ => True) (LRc mkInit) (fun _ s => SInv u s) Binit)
    (hTr : SOF (fun (ρ : Env [.prod fig8PubAdT PlainT, sTy]) =>
        SatAd(capK) (envHd ρ).1 ∧ SatPl(capK) (envHd ρ).2 ∧ SInv u (envHd (envTl ρ)))
      (LRc trS) (fun _ rs => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ SInv (u + 1) rs.2) Btr)
    (hCh : SOF (fun (ρ : Env [.prod fig8PubAdT (.prod PlainT PlainT), sTy]) =>
        SatAd(capK) (envHd ρ).1 ∧ SatPl(capK) (envHd ρ).2.1 ∧ SatPl(capK) (envHd ρ).2.2 ∧ SInv u (envHd (envTl ρ)))
      (LRc chS) (fun _ rs => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧ SInv (u + 1) rs.2) Bch)
    (hCs : SOF (fun ρ => SInv u (envHd (envTl ρ))) (LRc csS)
      (fun _ rs => Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧ SInv (u + 1) rs.2) Bcs)
    (hCr : SOF (fun ρ => SInv u (envHd (envTl ρ))) (LRc crS) (fun _ rs => rs.1 = none ∧ SInv (u + 1) rs.2) 0)
    (hDl : SOF (fun (ρ : Env [.prod fig8PubAdT lctT, sTy]) =>
        SatAd(max capK (capIn + 72)) (envHd ρ).1 ∧ SatLct(max capK (capIn + 72)) (envHd ρ).2 ∧ SInv u (envHd (envTl ρ)))
      (LRc dlS) (fun _ rs => SatRr(capK, u) rs.1 ∧ SInv (u + 1) rs.2) Bdl)
    (hIj : SOF (fun (ρ : Env [.prod fig8PubAdT lctT, sTy]) =>
        SatAd(max capK (capIn + 72)) (envHd ρ).1 ∧ SatLct(max capK (capIn + 72)) (envHd ρ).2 ∧ SInv u (envHd (envTl ρ)))
      (LRc ijS) (fun _ rs => SatRr(capK, u) rs.1 ∧ SInv (u + 1) rs.2) Bij) (g : FSHdrTag) :
    SOF (fun ρ : Env [(I0).dom (toFsTag g), .prod .bool (.opt sTy)] =>
        LRIn capK capIn g (envHd ρ) ∧ (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s))
      (LRc (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS (toFsTag g)))
      (fun ρ y => LROut capK capIn g u (envHd ρ) y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s))
      (stepLazyBudget (w := w) capIn Binit Btr Bch Bcs Bdl Bij opW g) := by
  cases g with
  | tr =>
    exact runLazyPubSess_pair_arm (PArg := fun (adm : (Ty.prod fig8PubAdT PlainT).denote) =>
      SatAd(capK) adm.1 ∧ SatPl(capK) adm.2) rfl (fun ρ h => by rw [env4_eta ρ]; exact h) hInit
      (hTr.conseq (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) (fun _ _ _ h => h) le_rfl)
  | ch =>
    exact runLazyPubSess_pair_arm (PArg := fun (adm : (Ty.prod fig8PubAdT (.prod PlainT PlainT)).denote) =>
      SatAd(capK) adm.1 ∧ SatPl(capK) adm.2.1 ∧ SatPl(capK) adm.2.2) rfl (fun ρ h => by rw [env4_eta ρ]; exact h) hInit
      (hCh.conseq (fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩) (fun _ _ _ h => h) le_rfl)
  | cs => exact runLazyPubSess_unit_arm rfl hInit hCs
  | cr =>
    exact (runLazyPubSess_unit_arm (QOut := fun (y1 : (Ty.opt (.prod fsSendStT fsRecvStT)).denote) => y1 = none)
      (Bstep := 0) rfl hInit hCr).conseq (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [stepLazyBudget]; omega)
  | dl =>
    exact runLazyPubSess_pub_arm opW rfl
      (fun _ => ⟨trivial, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩) hInit hSInvMono hBIn hHIn hDl
  | ij =>
    exact runLazyPubSess_pub_arm opW rfl
      (fun ρ => by rcases ρ with _ | ⟨_, _ | ⟨⟨b, _⟩, _ | _⟩⟩; cases b <;>
        exact ⟨trivial, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩) hInit hSInvMono hBIn hHIn hIj

private theorem maxCap_bh {capK capIn uMax qR j : ℕ} {opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ}
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) (hBIn72 : FsMultiRouterBudget w (capIn + 72) uMax ℓ qR j)
    (hHK : RH(capK, opW)) (hHIn72 : RH(capIn + 72, opW)) :
    FsMultiRouterBudget w (max capK (capIn + 72)) uMax ℓ qR j ∧ RH(max capK (capIn + 72), opW) := by
  by_cases hle : capK ≤ capIn + 72
  · rw [Nat.max_eq_right hle]; exact ⟨hBIn72, hHIn72⟩
  · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]; exact ⟨hBK, hHK⟩

private theorem runRouterBranch_ok
    {FwdPre : (g : FSHdrTag) → ℕ → ((I0).dom (toFsTag g)).denote → Prop}
    {FwdPost : (g : FSHdrTag) → ℕ → ((I0).dom (toFsTag g)).denote → ((I0).cod (toFsTag g)).denote → Prop}
    {capK capIn uMax j u Bl Blocal : ℕ} {g : FSHdrTag} {sTy : Ty (atomicSig ℓ Pt)} {SInv : ℕ → sTy.denote → Prop}
    {tblGetE : Expr FOps [.prod .nat ((I0).dom (toFsTag g)), routerStTy ℓ Pt] (.prod .bool (.opt sTy))}
    {lazyC : Comp FOps I0 [(I0).dom (toFsTag g), .prod .bool (.opt sTy)] (.prod ((I0).cod (toFsTag g)) (.prod .bool (.opt sTy)))}
    {updE : Expr FOps [.prod ((I0).cod (toFsTag g)) (.prod .bool (.opt sTy)),
        (I0).dom (toFsTag g), .prod .bool (.opt sTy), .prod .nat ((I0).dom (toFsTag g)), routerStTy ℓ Pt] (routerStTy ℓ Pt)}
    (hgt : pureBoundE tblGetE = some 0) (hup : pureBoundE updE = some 0) (hBl : Bl ≤ Blocal)
    (hget : ∀ ρ : Env [.prod .nat ((I0).dom (toFsTag g)), routerStTy ℓ Pt],
      ((RIn FwdPre capK capIn uMax j g u (envHd ρ) ∧ RBInv capK uMax u (envHd (envTl ρ))) ∧ (envHd ρ).1 ≠ j) →
      ∀ s, (tblGetE.eval ρ).2 = some s → SInv u s)
    (hLazy : SOF (fun ρ : Env [(I0).dom (toFsTag g), .prod .bool (.opt sTy)] =>
        LRIn capK capIn g (envHd ρ) ∧ (∀ s, (envHd (envTl ρ)).2 = some s → SInv u s)) (LRc lazyC)
      (fun ρ y => LROut capK capIn g u (envHd ρ) y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s)) Bl)
    (hupd : ∀ ρ : Env [.prod ((I0).cod (toFsTag g)) (.prod .bool (.opt sTy)),
        (I0).dom (toFsTag g), .prod .bool (.opt sTy), .prod .nat ((I0).dom (toFsTag g)), routerStTy ℓ Pt],
      ((RIn FwdPre capK capIn uMax j g u (envHd (envTl (envTl (envTl ρ)))) ∧
        RBInv capK uMax u (envHd (envTl (envTl (envTl (envTl ρ)))))) ∧ (envHd (envTl (envTl (envTl ρ)))).1 ≠ j) →
      (∀ s, (envHd ρ).2.2 = some s → SInv (u + 1) s) → RBInv capK uMax (u + 1) (updE.eval ρ)) :
    SOF (fun ρ : Env [.prod .nat ((I0).dom (toFsTag g)), routerStTy ℓ Pt] =>
        (RIn FwdPre capK capIn uMax j g u (envHd ρ) ∧ RBInv capK uMax u (envHd (envTl ρ))) ∧ (envHd ρ).1 ≠ j)
      (LRc (.bind (.ret tblGetE) (.bind (.ret (.snd (.var (.succ .zero))))
        (.bind (lazyC.renameM renId2) (.ret (.pair (.fst (.var .zero)) updE))))))
      (fun ρ y => ROut FwdPost capK capIn j g u (envHd ρ) y.1 ∧ RBInv capK uMax (u + 1) y.2) Blocal := by
  let qDom := Ty.prod .nat ((I0).dom (toFsTag g))
  let PLocal : Env [qDom, routerStTy ℓ Pt] → Prop := fun ρ =>
    (RIn FwdPre capK capIn uMax j g u (envHd ρ) ∧ RBInv capK uMax u (envHd (envTl ρ))) ∧ (envHd ρ).1 ≠ j
  have hr1 := retP Af Wdf (P := PLocal) (Q := fun _ (ent : (Ty.prod .bool (.opt sTy)).denote) => ∀ s, ent.2 = some s → SInv u s)
    tblGetE hgt (Nat.two_pow_pos w) fun ρ hp _ => hget ρ hp
  have hr2 := retP Af Wdf (P := fun ρ : Env [.prod .bool (.opt sTy), qDom, routerStTy ℓ Pt] =>
      PLocal (envTl ρ) ∧ (∀ s, (envHd ρ).2 = some s → SInv u s))
    (Q := fun ρ x2 => x2 = (envHd (envTl ρ)).2 ∧ LRIn capK capIn g x2) (.snd (.var (.succ .zero))) rfl
    (Nat.two_pow_pos w) fun ρ hp _ => by
      have hin := hp.1.1.1.2; rw [ite_eq_right_iff.mpr fun h => (hp.1.2 h).elim] at hin; rw [env3_eta ρ]; exact ⟨rfl, hin⟩
  have hr3 := SessOK.liftRe_renId2 (Γ := [qDom, routerStTy ℓ Pt])
    (P := fun (x2 : ((I0).dom (toFsTag g)).denote) (ent : (Ty.prod .bool (.opt sTy)).denote) =>
      LRIn capK capIn g x2 ∧ (∀ s, ent.2 = some s → SInv u s))
    (Q := fun x2 _ (y : (Ty.prod ((I0).cod (toFsTag g)) (.prod .bool (.opt sTy))).denote) =>
      LROut capK capIn g u x2 y.1 ∧ (∀ s, y.2.2 = some s → SInv (u + 1) s)) hLazy
  have hr4 := retP Af Wdf (P := fun ρ : Env [.prod ((I0).cod (toFsTag g)) (.prod .bool (.opt sTy)), (I0).dom (toFsTag g),
        .prod .bool (.opt sTy), qDom, routerStTy ℓ Pt] =>
      PLocal (envTl (envTl (envTl ρ))) ∧ envHd (envTl ρ) = (envHd (envTl (envTl (envTl ρ)))).2 ∧
      LROut capK capIn g u (envHd (envTl ρ)) (envHd ρ).1 ∧ (∀ s, (envHd ρ).2.2 = some s → SInv (u + 1) s))
    (Q := fun ρ (y : (Ty.prod ((I0).cod (toFsTag g)) (routerStTy ℓ Pt)).denote) =>
      ROut FwdPost capK capIn j g u (envHd (envTl (envTl (envTl ρ)))) y.1 ∧ RBInv capK uMax (u + 1) y.2)
    (.pair (.fst (.var .zero)) updE) (by simp [pureBoundE, optMax2, hup]) (Nat.two_pow_pos w) fun ρ hp _ => by
      have hout := hp.2.2.1; rw [hp.2.1] at hout
      have hst := hupd ρ hp.1 hp.2.2.2; dsimp only [RouterOut]
      rw [ite_eq_right_iff.mpr fun h => (hp.1.2 h).elim]
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩; exact ⟨hout, hst⟩
  exact (SessOK.liftRe_bind hr1 (SessOK.liftRe_bind hr2
    (SessOK.liftRe_bind (hr3.conseq (fun _ h => ⟨h.2.2, h.1.2⟩) (fun _ _ _ h => h) hBl)
      (hr4.conseq (fun _ h => ⟨h.1.1.1, h.1.2.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h) le_rfl)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem tset_tblInv_step {α : Type} {Inv : ℕ → α → Prop} {u : ℕ}
    (hmono : ∀ {a}, Inv u a → Inv (u + 1) a) (tbl : ℕ → Bool × Option α) (q : ℕ) (v : Bool × Option α)
    (ht : ∀ s a, (tbl s).2 = some a → Inv u a) (hv : ∀ a, v.2 = some a → Inv (u + 1) a) :
    ∀ s a, (if s = q then v else tbl s).2 = some a → Inv (u + 1) a := by
  intro s a hs; split_ifs at hs
  · exact hv a hs
  · exact hmono (ht s a hs)

private theorem routerQueryMacro_sessOK_kd
    {FwdPre : (g : FSHdrTag) → ℕ → ((I0).dom (toFsTag g)).denote → Prop}
    {FwdPost : (g : FSHdrTag) → ℕ → ((I0).dom (toFsTag g)).denote → ((I0).cod (toFsTag g)).denote → Prop}
    {BqFwd : FSHdrTag → ℕ} {capK capIn uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    (stage la : Bool) (hInLo : 9 * ℓ + 4096 ≤ capIn)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) (hBIn72 : FsMultiRouterBudget w (capIn + 72) uMax ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hHK : RH(capK, opW)) (hHIn : RH(capIn, opW)) (hHIn72 : RH(capIn + 72, opW))
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (hKd : AeadKDecSessOK idOf I0 hw0 Af Wdf capK (max capK (capIn + 72)) Bkd) (g : FSHdrTag) (u : ℕ)
    (hFwdW : ∀ x2, FwdPre g u x2 → ValFitsW w (aEnc ℓ Pt) ((I0).dom (toFsTag g)) x2 → Wdf.q (.inr (.inr (toFsTag g))) x2 ≤ BqFwd g)
    (hFwdAns : ∀ x2, FwdPre g u x2 → ValFitsW w (aEnc ℓ Pt) ((I0).dom (toFsTag g)) x2 →
      ∀ y1, Af (.inr (.inr (toFsTag g))) x2 y1 → ValFitsW w (aEnc ℓ Pt) ((I0).cod (toFsTag g)) y1 ∧ FwdPost g u x2 y1) :
    SOF (fun ρ : Env [.prod .nat ((I0).dom (toFsTag g)), routerStTy ℓ Pt] =>
        RIn FwdPre capK capIn uMax j g u (envHd ρ) ∧ RBInv capK uMax u (envHd (envTl ρ)))
      (LRc (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g))
      (fun ρ y => ROut FwdPost capK capIn j g u (envHd ρ) y.1 ∧ RBInv capK uMax (u + 1) y.2)
      (routerQueryMacroBudgetOfKd (idOf := idOf) (w := w) BqFwd capK capIn uMax qR Bbool Bs128 Bs256 Bkd opW g) := by
  by_cases hu : u ≤ uMax
  · have hjFit : Fits w j := hBK.2.2.2.2
    let N := authHopCutoff maxForwardJumps qR la
    have hN1 : Fits w (N + 1) := lt_of_le_of_lt
      (by cases la <;> simp only [N, authHopCutoff, Bool.false_eq_true, ↓reduceIte] <;> omega) (hBK.fits_authCutoff la)
    let jPosR := if stage then N else 0
    have hjPosFit : Fits w jPosR := by cases stage; exact Nat.two_pow_pos w; exact lt_of_le_of_lt (Nat.le_succ N) hN1
    have hmSlot1Fit : Fits w (jPosR + 1) := by cases stage; exact lt_of_le_of_lt (by omega : 1 ≤ N + 1) hN1; exact hN1
    have hBIn := FsMultiRouterBudget.mono_K hInLo (Nat.le_add_right capIn 72) hBIn72
    obtain ⟨hBQ, hHQ⟩ := maxCap_bh hBK hBIn72 hHK hHIn72
    have ctx : KQCtx (idOf := idOf) (Af := Af) (Wdf := Wdf) capK (max capK (capIn + 72)) uMax qR j Bbool Bs128 Bs256 Bkd opW :=
      ⟨⟨hBK, hHK, hS⟩, Nat.le_max_left _ _, hBQ, hHQ, hKd⟩
    obtain ⟨BtrR, hBtrR_le, hTrR⟩ := realTrStep_sessOK_le hu hjPosFit hmSlot1Fit ctx.toKCtx
    obtain ⟨BchR, hBchR_le, hChR⟩ := realChStep_sessOK_le hu hjPosFit hmSlot1Fit ctx.toKCtx
    obtain ⟨BcsR, hBcsR_le, hCsR⟩ := realCsStep_sessOK_le hu la ctx.toKCtx
    have hCrR := realCrStep_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (capK := capK) (u := u)
    obtain ⟨BdlR, hBdlR_le, hDlR⟩ := realDlStep_of_kd_sessOK_le la hu hjPosFit hmSlot1Fit ctx
    obtain ⟨BijR, hBijR_le, hIjR⟩ := realIjStep_of_kd_sessOK_le la hu hjPosFit hmSlot1Fit ctx
    have hRealLazy := runLazyPubSess_sessOK_le (sTy := hybSessStTy ℓ Pt)
      (SInv := fun v s => HInv(capK, v) s) (fun h => HybSessInv.mono (Nat.le_succ _) h)
      hBIn opW hHIn (initRealSessComp_sessOK (idOf := idOf) (Af := Af) capK u (maxWNat w) hS.wBool)
      hTrR hChR hCsR hCrR hDlR hIjR g
    obtain ⟨BtrS, hBtrS_le, hTrS⟩ := slotTrStep_sessOK_le stage hu hN1 ctx.toKCtx
    obtain ⟨BchS, hBchS_le, hChS⟩ := slotChStep_sessOK_le stage hu hN1 ctx.toKCtx
    obtain ⟨BcsS, hBcsS_le, hCsS⟩ := slotCsStep_sessOK_le hu la ctx.toKCtx
    have hCrS := slotCrStep_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (capK := capK) (u := u)
    obtain ⟨BdlS, hBdlS_le, hDlS⟩ := slotDlStep_of_kd_sessOK_le stage la hu hN1 ctx
    obtain ⟨BijS, hBijS_le, hIjS⟩ := slotIjStep_of_kd_sessOK_le stage la hu hN1 ctx
    have hSlotLazy := runLazyPubSess_sessOK_le (sTy := slotSessStTy ℓ Pt)
      (SInv := fun v s => SInv(capK, v) s) (fun h => SlotSessInv.mono le_rfl (Nat.le_succ _) le_rfl h)
      hBIn opW hHIn (initSlotSessComp_sessOK (idOf := idOf) (Af := Af) capK u (maxWNat w) hS.wBool)
      hTrS hChS hCsS hCrS hDlS hIjS g
    let Blocal := routerQueryLocalBudgetOfKd (idOf := idOf) (w := w) capK capIn uMax qR Bbool Bs128 Bs256 Bkd opW g
    have hRealLe : stepLazyBudget (w := w) capIn Bbool BtrR BchR BcsR BdlR BijR opW g ≤ Blocal := by
      refine le_trans ?_ (Nat.le_max_left _ _)
      cases g
      · exact Nat.add_le_add_left hBtrR_le.out _
      · exact Nat.add_le_add_left hBchR_le.out _
      · exact Nat.add_le_add_left hBcsR_le.out _
      · exact le_rfl
      · exact Nat.add_le_add_left (Nat.add_le_add_left hBdlR_le.out _) _
      · exact Nat.add_le_add_left (Nat.add_le_add_left hBijR_le.out _) _
    have hSlotLe : stepLazyBudget (w := w) capIn Bbool BtrS BchS BcsS BdlS BijS opW g ≤ Blocal := by
      refine le_trans ?_ (Nat.le_max_right _ _)
      cases g
      · exact Nat.add_le_add_left hBtrS_le.out _
      · exact Nat.add_le_add_left hBchS_le.out _
      · exact Nat.add_le_add_left hBcsS_le.out _
      · exact le_rfl
      · exact Nat.add_le_add_left (Nat.add_le_add_left hBdlS_le.out _) _
      · exact Nat.add_le_add_left (Nat.add_le_add_left hBijS_le.out _) _
    let qDom := Ty.prod .nat ((I0).dom (toFsTag g))
    let PLocal : Env [qDom, routerStTy ℓ Pt] → Prop := fun ρ =>
      (RIn FwdPre capK capIn uMax j g u (envHd ρ) ∧ RBInv capK uMax u (envHd (envTl ρ))) ∧ (envHd ρ).1 ≠ j
    let QOut : Env [qDom, routerStTy ℓ Pt] → (Ty.prod ((I0).cod (toFsTag g)) (routerStTy ℓ Pt)).denote → Prop :=
      fun ρ y => ROut FwdPost capK capIn j g u (envHd ρ) y.1 ∧ RBInv capK uMax (u + 1) y.2
    let realBranch : Comp FOps I0 [qDom, routerStTy ℓ Pt] (.prod ((I0).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
      .bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.var .zero))))
        (.bind (.ret (.snd (.var (.succ .zero))))
          (.bind ((runLazyPubSess ℓ Pt C Dh encPt encT lam (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
            (realTrStep ℓ Pt C Dh encPt encT idOf lam jPosR jPosR) (realChStep ℓ Pt C Dh encPt encT idOf lam jPosR jPosR)
            (realCsStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la) (realCrStep ℓ Pt C Dh encPt encT lam)
            (realDlStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jPosR jPosR la)
            (realIjStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jPosR jPosR la) (toFsTag g)).renameM renId2)
            (.ret (.pair (.fst (.var .zero)) (.pair (.tset (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
              (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)))
              (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))
    let slotBranch : Comp FOps I0 [qDom, routerStTy ℓ Pt] (.prod ((I0).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
      .bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.var .zero))))
        (.bind (.ret (.snd (.var (.succ .zero))))
          (.bind ((runLazyPubSess ℓ Pt C Dh encPt encT lam (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
            (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage (2 * qR + 4) N)
            (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage (2 * qR + 4) N)
            (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) (2 * qR + 4) la) (slotCrStep ℓ Pt C Dh encPt encT lam)
            (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage (2 * qR + 4) N la)
            (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage (2 * qR + 4) N la) (toFsTag g)).renameM renId2)
            (.ret (.pair (.fst (.var .zero)) (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
              (.tset (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
                (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero))))))))
    have hRunReal : SOF PLocal (LRc realBranch) QOut Blocal :=
      runRouterBranch_ok (SInv := fun u' => HInv(capK, u')) rfl rfl hRealLe
        (fun ρ hp => by rw [env2_eta ρ]; exact hp.1.2.2.1 (envHd ρ).1) hRealLazy fun ρ hp hent => by
          rcases ρ with _ | ⟨y0, _ | ⟨_, _ | ⟨_, _ | ⟨q0, _ | ⟨rSt0, _ | _⟩⟩⟩⟩⟩; have hrinv := hp.1.2.2
          exact ⟨Nat.succ_le_succ hu,
            tset_tblInv_step (Inv := fun u' => HInv(capK, u')) (HybSessInv.mono (Nat.le_succ u)) _ _ _ hrinv.1 hent,
            fun s st hs => (hrinv.2 s st hs).mono le_rfl (Nat.le_succ u) le_rfl⟩
    have hRunSlot : SOF PLocal (LRc slotBranch) QOut Blocal :=
      runRouterBranch_ok (SInv := fun u' => SInv(capK, u')) rfl rfl hSlotLe
        (fun ρ hp => by rw [env2_eta ρ]; exact hp.1.2.2.2 (envHd ρ).1) hSlotLazy fun ρ hp hent => by
          rcases ρ with _ | ⟨y0, _ | ⟨_, _ | ⟨_, _ | ⟨q0, _ | ⟨rSt0, _ | _⟩⟩⟩⟩⟩; have hrinv := hp.1.2.2
          exact ⟨Nat.succ_le_succ hu, fun s hst hs => (hrinv.1 s hst hs).mono le_rfl (Nat.le_succ u) le_rfl,
            tset_tblInv_step (Inv := fun u' => SInv(capK, u')) (SlotSessInv.mono le_rfl (Nat.le_succ u) le_rfl) _ _ _ hrinv.2 hent⟩
    have hFwd : SOF (fun ρ : Env [qDom, routerStTy ℓ Pt] =>
          (RIn FwdPre capK capIn uMax j g u (envHd ρ) ∧ RBInv capK uMax u (envHd (envTl ρ))) ∧ (envHd ρ).1 = j)
        (LRc (.bind (Comp.query (I := withAtomicSmp I0) (toFsTag g) (.snd (.var .zero)))
          (.ret (.pair (.var .zero) (.var (.succ (.succ .zero))))))) QOut (BqFwd g) := by
      have hQry := SessOK.liftRe_query (I := I0) (A := Af) (Wd := Wdf) (toFsTag g) (.snd (.var .zero))
        (P := fun ρ : Env [qDom, routerStTy ℓ Pt] =>
          (RIn FwdPre capK capIn uMax j g u (envHd ρ) ∧ RBInv capK uMax u (envHd (envTl ρ))) ∧ (envHd ρ).1 = j)
        (Q := fun ρ y1 => FwdPost g u (envHd ρ).2 y1) (Be := 0) (Bq := BqFwd g) rfl
        (fun ρ hp hρ => by
          have hpre := hp.1.1.2; rw [ite_eq_left_iff.mpr fun h => (h hp.2).elim] at hpre
          rw [env2_eta ρ] at hρ ⊢; exact ⟨by simp [exprFitsW], Nat.zero_le _, hFwdW _ hpre hρ.1.2⟩)
        (fun ρ hp hρ y1 hy1 => by
          have hpre := hp.1.1.2; rw [ite_eq_left_iff.mpr fun h => (h hp.2).elim] at hpre
          rw [env2_eta ρ] at hρ hy1; exact hFwdAns _ hpre hρ.1.2 y1 hy1)
      have hRetFwd := retP Af Wdf (P := fun ρ : Env [(I0).cod (toFsTag g), qDom, routerStTy ℓ Pt] =>
          ((RIn FwdPre capK capIn uMax j g u (envHd (envTl ρ)) ∧ RBInv capK uMax u (envHd (envTl (envTl ρ)))) ∧
           (envHd (envTl ρ)).1 = j) ∧ FwdPost g u (envHd (envTl ρ)).2 (envHd ρ))
        (Q := fun ρ y => QOut (envTl ρ) y) (.pair (.var .zero) (.var (.succ (.succ .zero)))) rfl (Nat.two_pow_pos w)
        fun ρ hp _ => by
          have hpost := hp.2; have hrinv := hp.1.1.2.2; dsimp only [QOut, RouterOut, RouterBoundedInv]
          rw [ite_eq_left_iff.mpr fun h => (h hp.1.2).elim]
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
          exact ⟨hpost, Nat.succ_le_succ hu, hrinv.mono le_rfl (Nat.le_succ u) le_rfl⟩
      exact (SessOK.liftRe_bind hQry hRetFwd).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hLtArm : SOF PLocal (LRc (if stage then realBranch else slotBranch)) QOut Blocal := by
      cases stage; exact hRunSlot; exact hRunReal
    have hGtArm : SOF PLocal (LRc (if stage then slotBranch else realBranch)) QOut Blocal := by
      cases stage; exact hRunReal; exact hRunSlot
    have hInnerIte := (SessOK.liftRe_ite_any (.lt (.fst (.var .zero)) (.nat j)) (Qb := fun _ _ => True)
      (retP Af Wdf (.lt (.fst (.var .zero)) (.nat j)) (m := max 0 j) rfl (by rw [Nat.zero_max]; exact hjFit) fun _ _ _ => trivial)
      (hLtArm.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hGtArm.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)).conseq (B' := Blocal)
      (fun _ h => h) (fun _ _ _ h => h) (by rw [Nat.zero_add]; exact Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)
    have hEqCond := retP Af Wdf (P := fun ρ : Env [qDom, routerStTy ℓ Pt] =>
        RIn FwdPre capK capIn uMax j g u (envHd ρ) ∧ RBInv capK uMax u (envHd (envTl ρ)))
      (Q := fun ρ b => (b = true → (envHd ρ).1 = j) ∧ (b = false → (envHd ρ).1 ≠ j))
      (.eqN (.fst (.var .zero)) (.nat j)) (m := max 0 j) rfl (by rw [Nat.zero_max]; exact hjFit)
      fun ρ _ _ => by rw [env2_eta ρ]; exact ⟨fun h => of_decide_eq_true h, fun h => of_decide_eq_false h⟩
    exact sessOK_of_comp_eq ((SessOK.liftRe_ite_any (.eqN (.fst (.var .zero)) (.nat j))
      (Qb := fun (ρ : Env [qDom, routerStTy ℓ Pt]) b => (b = true → (envHd ρ).1 = j) ∧ (b = false → (envHd ρ).1 ≠ j))
      hEqCond (hFwd.conseq (fun _ h => ⟨h.1, h.2.1 rfl⟩) (fun _ _ _ h => h) le_rfl)
      (hInnerIte.conseq (fun _ h => ⟨h.1, h.2.2 rfl⟩) (fun _ _ _ h => h) le_rfl)).conseq
      (B' := routerQueryMacroBudgetOfKd (idOf := idOf) (w := w) BqFwd capK capIn uMax qR Bbool Bs128 Bs256 Bkd opW g)
      (fun _ h => h) (fun _ _ _ h => h) (by rw [Nat.zero_add]; exact le_rfl)) rfl
  · exact (sessOK_of_false (fun _ hp => hu hp.1.1)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)

/-- **`routerQueryMacro_sessOK`**: corollary of `routerQueryMacro_sessOK_kd` at default
`aeadKDecAsymBudget`. -/
theorem routerQueryMacro_sessOK
    {FwdPre : (g : FSHdrTag) → ℕ → ((I0).dom (toFsTag g)).denote → Prop}
    {FwdPost : (g : FSHdrTag) → ℕ → ((I0).dom (toFsTag g)).denote → ((I0).cod (toFsTag g)).denote → Prop}
    {BqFwd : FSHdrTag → ℕ} {capK capIn uMax qR j Bbool Bs128 Bs256 : ℕ}
    (stage la : Bool) (hInLo : 9 * ℓ + 4096 ≤ capIn)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) (hBIn72 : FsMultiRouterBudget w (capIn + 72) uMax ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hHK : RH(capK, opW)) (hHIn : RH(capIn, opW)) (hHIn72 : RH(capIn + 72, opW))
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) (g : FSHdrTag) (u : ℕ)
    (hFwdW : ∀ x2, FwdPre g u x2 → ValFitsW w (aEnc ℓ Pt) ((I0).dom (toFsTag g)) x2 → Wdf.q (.inr (.inr (toFsTag g))) x2 ≤ BqFwd g)
    (hFwdAns : ∀ x2, FwdPre g u x2 → ValFitsW w (aEnc ℓ Pt) ((I0).dom (toFsTag g)) x2 →
      ∀ y1, Af (.inr (.inr (toFsTag g))) x2 y1 → ValFitsW w (aEnc ℓ Pt) ((I0).cod (toFsTag g)) y1 ∧ FwdPost g u x2 y1) :
    SOF (fun ρ : Env [.prod .nat ((I0).dom (toFsTag g)), routerStTy ℓ Pt] =>
        RouterIn (w := w) FwdPre capK capIn uMax j g u (envHd ρ) ∧
        RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u (envHd (envTl ρ)))
      (LRc (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g))
      (fun ρ y => RouterOut (w := w) (C := C) (encT := encT) FwdPost capK capIn j g u (envHd ρ) y.1 ∧
        RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax (u + 1) y.2)
      (routerQueryMacroBudget (idOf := idOf) (w := w) BqFwd capK capIn uMax qR Bbool Bs128 Bs256 opW g) := by
  obtain ⟨hBQ, hHQ⟩ := maxCap_bh hBK hBIn72 hHK hHIn72
  exact routerQueryMacro_sessOK_kd (idOf := idOf) stage la hInLo hBK hBIn72 opW hHK hHIn hHIn72 hS
    (aeadKDecExpr_asym_sessOK (I := I0) (A := Af) (Wd := Wdf) (idOf := idOf)
      (Nat.le_max_left capK (capIn + 72)) hBK hBQ opW hHQ) g u hFwdW hFwdAns

/-- `Bkd`-parameterized `RedFSAuthPkg.RouterQueryCert` wrapper. -/
theorem routerQueryCert_of_hooks_kd
    {FwdPre : (g : FSHdrTag) → ℕ → ((I0).dom (toFsTag g)).denote → Prop}
    {FwdPost : (g : FSHdrTag) → ℕ → ((I0).dom (toFsTag g)).denote → ((I0).cod (toFsTag g)).denote → Prop}
    {BqFwd : FSHdrTag → ℕ} {capK capIn uMax qR j Bbool Bs128 Bs256 Bkd : ℕ}
    (stage la : Bool) (hInLo : 9 * ℓ + 4096 ≤ capIn)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) (hBIn72 : FsMultiRouterBudget w (capIn + 72) uMax ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hHK : RH(capK, opW)) (hHIn : RH(capIn, opW)) (hHIn72 : RH(capIn + 72, opW))
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (hKd : AeadKDecSessOK idOf I0 hw0 Af Wdf capK (max capK (capIn + 72)) Bkd)
    (hFwdW : ∀ g u x2, FwdPre g u x2 → ValFitsW w (aEnc ℓ Pt) ((I0).dom (toFsTag g)) x2 →
      Wdf.q (.inr (.inr (toFsTag g))) x2 ≤ BqFwd g)
    (hFwdAns : ∀ g u x2, FwdPre g u x2 → ValFitsW w (aEnc ℓ Pt) ((I0).dom (toFsTag g)) x2 →
      ∀ y1, Af (.inr (.inr (toFsTag g))) x2 y1 → ValFitsW w (aEnc ℓ Pt) ((I0).cod (toFsTag g)) y1 ∧ FwdPost g u x2 y1) :
    RouterQueryCert (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idOf hw0 Af Wdf stage la j qR
      (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax)
      (RouterIn (ℓ := ℓ) (Pt := Pt) (w := w) FwdPre capK capIn uMax j)
      (RouterOut (ℓ := ℓ) (w := w) (C := C) (encT := encT) FwdPost capK capIn j)
      (routerQueryMacroBudgetOfKd (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam)
        BqFwd capK capIn uMax qR Bbool Bs128 Bs256 Bkd opW) where
  rInit := routerBoundedInv_init capK uMax
  rVal := routerBoundedInv_valFitsW hBK
  queryOK g u := routerQueryMacro_sessOK_kd (idOf := idOf) stage la hInLo hBK hBIn72 opW
    hHK hHIn hHIn72 hS hKd g u (hFwdW g u) (hFwdAns g u)

/-- Consequence rule on `RedFSAuthPkg.RouterQueryCert`. -/
theorem routerQueryCert_conseq {stage la : Bool} {j qR : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre QPre' : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((I0).dom (toFsTag g))).denote → Prop}
    {QPost QPost' : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((I0).dom (toFsTag g))).denote →
      ((I0).cod (toFsTag g)).denote → Prop}
    {qB qB' : FSHdrTag → ℕ}
    (hc : RouterQueryCert (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      idOf hw0 Af Wdf stage la j qR RInv QPre QPost qB)
    (hpre : ∀ g u x, QPre' g u x → QPre g u x)
    (hpost : ∀ g u x y1, QPre' g u x → QPost g u x y1 → QPost' g u x y1)
    (hB : ∀ g, qB g ≤ qB' g) :
    RouterQueryCert (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      idOf hw0 Af Wdf stage la j qR RInv QPre' QPost' qB' where
  rInit := hc.rInit
  rVal := hc.rVal
  queryOK g u := (hc.queryOK g u).conseq
    (fun _ hp => ⟨hpre g u _ hp.1, hp.2⟩) (fun _ _ hp hq => ⟨hpost g u _ _ hp.1 hq.1, hq.2⟩) (hB g)

end RouterImpl

end Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsB
