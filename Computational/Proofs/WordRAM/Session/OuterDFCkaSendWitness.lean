/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaPureAuxBundle and fSortCKA appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK  -- proof-setup: allow-public-import CkaOpCerts appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts  -- proof-setup: allow-public-import ckaSrcSig appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import GsOK appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK  -- proof-setup: allow-public-import SendHooksSOK appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import PrimQueryBnd and optBytesLen appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap  -- proof-setup: allow-public-import re-exports sessOpByteCap, ckaOpCerts_*, primAnsOk_*, and primQueryBnd_*
public import Computational.Proofs.WordRAM.Session.OuterDFRegimeShiftedPkg  -- proof-setup: allow-public-import VpInvCore and pos_of_ge64 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap, ckaChalAnsA_opCap, and ckaSessQueryCode_opCap appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst

/-!
# Concrete `CkaOpCerts`, `SendHooksSOK`, & Shared CKA Package Helpers (`OuterDFCkaSendWitness`)

**Not trusted.** Instantiates `OuterDFCkaHooksSOK.CkaOpCerts` and
`OuterDFEngineSendSOK.SendHooksSOK` concretely against `SessOpAnsCap`, and provides
shared `cka_hfin_opCap`, `ckaOpCap_query_le`, and `ckaBucketVpInv_iff_vpInvCore` bridges
for `OuterDFCkaPkg` (`#54`) and `OuterDFCkaUPkg` (`#57`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM.Construction (ckaVpTy healEpoch hooksCKABucketParPaperC)
open CryptoGames.SM.Engine (HooksC cRecTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWordWindow)
open ReductionDsl (CKATag Comp Env Expr IdKey Ty atomicSessionOps ckaTargetIface lctT lpubT)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaPureAuxBundle fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (CkaOpCerts ckaFsOp_core
  ckaFsSendC_sessOK ckaStartSendC_sessOK vpSameShape)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig ckaTagTightXQ)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket (ckaSrcIface)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (RecvHooksSOK RecvOpSOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (SendHooksSOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_ret_eq liftReE_pair)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (PrimQueryBnd defaultEExpr_ok eqEExpr_ok
  eqMExpr_ok fits_mono optBytesLen)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (shiftedBfsRecvOpCap
  shiftedBfsSendOpCap shiftedFsRecvPost shiftedFsRecvPre shiftedFsSendPost shiftedFsSendPre
  shiftedRsInitPost shiftedSsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeShiftedPkg (ShiftedCtOK ShiftedHdrCtOK
  ShiftedMsgOK ShiftedOutMsgOK ShiftedRecOK VpInvCore fit_maxAccSkip_pair
  fitsBytesHead_of_slotHeadroom pos_of_ge64 sendMsgCap serCap sessOK_conseq_env
  shiftedBfsRecvOpCap_serCap_le shiftedBfsSendOpCap_sendMsgCap_le vrSkippedAt vrSkippedSum
  vrSkippedSum_succ_of_none)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap cka_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

/-! ## §1. Re-Exports & Caps -/

export OuterDFPrngOpsOpCap (sessOpByteCap sessOpByteCap_eq primQueryBnd_of_sessDynKit_opCap
  primQueryBnd_cka_opCap)

abbrev primAnsOk_cka_opCap := @OuterDFPrngOpsOpCap.primAnsOk_cka_opCap
abbrev ckaSessQueryCode_opCap_chal_le := @OuterDFPrngOpsOpCap.ckaSessQueryCode_opCap_chal_le
abbrev fitsBytesHead_of_ramWidthOK := @OuterDFPrngOpsOpCap.fitsBytesHead_of_ramWidthOK

/-- Send-query `(pq, addr)` byte-length cap `4 * ℓ + 116509`. -/
@[expose] def sessSendByteCap (ℓ : ℕ) : ℕ := 4 * ℓ + 116509

abbrev ckaSsInitPost := @shiftedSsInitPost
abbrev ckaRsInitPost := @shiftedRsInitPost
abbrev ckaFsSendPre := @shiftedFsSendPre
abbrev ckaFsSendPost := @shiftedFsSendPost
abbrev ckaFsRecvPre := @shiftedFsRecvPre
abbrev ckaFsRecvPost := @shiftedFsRecvPost

@[expose] def ckaBfsSendOpCap (ℓ pqB addrB : ℕ) : ℕ :=
  112000 * ℓ + 873 * (pqB + addrB) + 120000000

@[expose] def ckaBfsRecvOpCap (ℓ w serB : ℕ) : ℕ :=
  1377 * (10 * (serB / 32)) + 1377 * ((serB + 8) / w) + (873 + max 873 873) * (serB + 8) +
    55000 * ℓ + 157000000000

theorem ckaBfsRecvOpCap_le_of_queryMaxF8 {ℓ w serB n : ℕ}
    (hw64 : 64 ≤ w) (hser : 9 * serB ≤ 2 * n + 36 * ℓ + 2 ^ 22) :
    ckaBfsRecvOpCap ℓ w serB ≤ 489 * n + 64000 * ℓ + 158100000000 := by
  have hdiv : (serB + 8) / w ≤ (serB + 8) / 64 := Nat.div_le_div_left hw64 (by decide)
  have hm := Nat.mul_le_mul_left 1377 hdiv
  have hmax : 873 + max 873 873 = 1746 := by decide
  dsimp only [ckaBfsRecvOpCap, shiftedBfsRecvOpCap]; rw [hmax]; omega

export OuterDFPrngOpsOpCap (ckaOpCerts_of_prim ckaOpCerts_opCap)

/-! ## §2. Shared `cka_hfin_opCap`, `ckaOpCap_query_le`, & `ckaBucketVpInv` -/

/-- Shared `GsuppFiniteAll` discharge for `ckaChalAnsA_opCap` (`#54` and `#57`). -/
theorem cka_hfin_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) :
    GsuppFiniteAll (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (pos_of_ge64 hWin.1))
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
  cka_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
    (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ge64 hWin.1))

/-- Shared CKA challenge query cost bound (`800000` on `.corr`, `750000` on other tags). -/
theorem ckaOpCap_query_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (g : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g).denote) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin
      (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W.q
      (.inr (.inr g)) x ≤ match g with | .corr => 800000 | _ => 750000 :=
  (ckaSessQueryCode_opCap_chal_le (Pt := Pt) C K Dh encPt encT decT lam
    (capChal := ckaPrngAnsCap) (pos_of_ge64 hw64) (sessOpAnsCap ℓ) g x).trans
    (by cases g <;> (dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega))

/-- Virtual-party invariant for `B_cka_u` (`#57`). -/
@[expose] def ckaBucketVpInv {ℓ : ℕ} {Pt : Type} (tcCap sendCap skSumCap : ℕ)
    (v : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote) : Prop :=
  let vs? := v.2.2.1
  let vrTbl := v.2.2.2.1
  let tc := v.2.2.2.2.2.2
  tc ≤ tcCap ∧
  (∀ ss, vs? = some ss → ss.2 ≤ sendCap) ∧
  (∀ k > tc, vrTbl k = none) ∧
  (∀ k ≤ tc, ∀ rck ri sk, vrTbl k = some (rck, (ri, sk)) → ri < 2 ^ 60 ∧ ∀ e ∈ sk, e.1 < 2 ^ 60) ∧
  ((List.range (tc + 1)).map fun k =>
    match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ skSumCap

theorem ckaBucketVpInv.mono {ℓ : ℕ} {Pt : Type} {tc1 tc2 s1 s2 sk1 sk2 : ℕ}
    (htc : tc1 ≤ tc2) (hs : s1 ≤ s2) (hsk : sk1 ≤ sk2)
    {v : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote}
    (h : ckaBucketVpInv tc1 s1 sk1 v) : ckaBucketVpInv tc2 s2 sk2 v :=
  ⟨h.1.trans htc, fun ss hss => (h.2.1 ss hss).trans hs, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hsk⟩

@[expose] def ckaSendMsgOK {ℓ : ℕ} {Pt : Type} (pqB addrB : ℕ)
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  m.1.2.1.length ≤ pqB ∧ optBytesLen m.1.2.2.2 ≤ addrB

@[expose] def ckaSendCtOK {ℓ : ℕ} {Pt : Type} (capRaw : ℕ)
    (hc : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  hc.1.1 < 2 ^ 60 ∧ hc.2.1 < 2 ^ 60 ∧ hc.2.2.1.1.length ≤ capRaw

@[expose] def ckaBstartSendOpCap : ℕ := 70000000

/-! ## §3. Generic `SendHooksSOK` Constructor -/

theorem sendHooksSOK_of_certs {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idOf : Party → IdentityKey)
    (B0 B Δcka Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (epCap idxCap maxAccCap used tcPre sendCap skSumCap pqB addrB serB : ℕ)
    {RecOK : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) cRecTy).denote → Prop}
    {BinitA BinitB BfsRecv BeqT BlamI : ℕ}
    (hOps : CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := A) (Wd := Wd)
      idOf B0 B ckaSsInitPost ckaRsInitPost
      (ckaFsSendPre pqB addrB) (ckaFsSendPost (sessOpByteCap ℓ))
      (ckaFsRecvPre serB) (ckaFsRecvPost B0 B serB)
      BinitA BinitB 9500000 3200000 0 6350000 0 0
      (ckaBfsSendOpCap ℓ pqB addrB) BfsRecv BeqT BlamI)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 Wd)
    (hBv : Wd.s (.base .bv256) () ≤ 6)
    (hQCh : ∀ x, Wd.q (.inr (.inr .chall)) x ≤ 750000)
    (hQS : ∀ x, Wd.q (.inr (.inr .send)) x ≤ 750000)
    (hQSB : ∀ x, Wd.q (.inr (.inr .sendBad)) x ≤ 750000)
    (hQCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ 800000)
    (hTH : Fits w (healEpoch tL + Δcka)) (htcEp : tcPre + 1 ≤ epCap)
    (hep60 : epCap + 1 < 2 ^ 60) (hsend60 : sendCap + 1 < 2 ^ 60) :
    SendHooksSOK (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) (enc := aEnc ℓ Pt)
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (hooksCKABucketParPaperC B Δcka Δbucket tL par)
      (fun aux => aux = (idOf .A, idOf .B)) (fun _ => True)
      (GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (ckaBucketVpInv tcPre sendCap skSumCap) RecOK)
      (ckaBucketVpInv tcPre sendCap skSumCap) (ckaBucketVpInv (tcPre + 1) sendCap skSumCap)
      (ckaBucketVpInv (tcPre + 1) (sendCap + 1) skSumCap)
      (ckaSendMsgOK pqB addrB) (ckaSendCtOK (sessOpByteCap ℓ))
      epCap ckaBstartSendOpCap (ckaBfsSendOpCap ℓ pqB addrB) 65000 := by
  let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  let pE' {Γ t} {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
      {Q : Env _ → (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
      (e : Expr _ Γ t) hno hfit hq :=
    pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (enc := aEnc ℓ Pt)
      (P := P) (Q := Q) M e hno hfit hq
  refine
    { vpPre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
      vpMid_post := fun _ hv => hv.mono le_rfl (Nat.le_succ _) le_rfl
      vpPre_tcur := fun _ hv => Nat.le_trans hv.1 (by omega)
      vpMid_tcur := fun _ hv => Nat.le_trans hv.1 (by omega)
      startSend_ok := ?_, fsSend_ok := ?_
      defaultE_ok := (defaultEExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
        hw64 qb _).conseq (fun _ h => h) (fun _ _ _ ⟨h1, h2⟩ ep hep _ =>
          ⟨show ep < 2 ^ 60 by omega, by rw [h1]; norm_num, by rw [h2]; simp⟩) le_rfl }
  · intro Γ hE ctxE pE tE γvE σE rE s0E P hNo hPre
    let P' : Env _ → Prop := fun ρ => P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ
    have pNo {t} (e : Expr _ Γ t) hno hfit := pE' (P := P') (Q := fun _ _ => True) e hno hfit (fun _ _ _ => trivial)
    refine sessOK_conseq_env (ckaStartSendC_sessOK (A := A) (Wd := Wd) (hw0 := hw0)
      idOf B0 B Δcka ⟨true, tL, 0⟩ hw64 hPt hTH (fits_mono (Nat.le_add_right _ _) hTH) hOps
      (BsBv256 := 6) hBv hQCh hQS hQSB hQCr hE ctxE pE tE γvE σE rE (fun ρ hp => (hPre ρ hp.1 hp.2).1)
      (pNo hE hNo.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.1)
      (pNo pE hNo.2.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.1)
      (pNo tE hNo.2.2.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.1)
      (pNo γvE hNo.2.2.2.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.1)
      (pNo σE hNo.2.2.2.2.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (pNo rE hNo.2.2.2.2.2.2 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2))
      (fun ρ y hp hρ hy => ⟨trivial, fun γ' T' σ' ss hEq => ?_⟩)
      (by dsimp only [ckaBstartSendOpCap]; omega)
    rw [hEq] at hy; have hs0 := (hPre ρ hp hρ).2.2.2.1
    rcases hEval : (compilePureAuxExpr M s0E).eval ρ with ⟨s_id, s_rk, s_vs, vrTbl, s_γ, s_cur, tc⟩
    change ckaBucketVpInv tcPre sendCap skSumCap ((compilePureAuxExpr M s0E).eval ρ) at hs0
    rw [hEval] at hs0; dsimp only [ckaBucketVpInv] at hs0 ⊢
    have hNone := hs0.2.2.1 (tc + 1) (Nat.lt_succ_self tc)
    refine ⟨Nat.succ_le_succ hs0.1, fun _ h => by cases Option.some.inj h; rw [hy]; exact Nat.zero_le _,
      fun k hk => hs0.2.2.1 k (Nat.lt_of_succ_lt hk), fun k hk rck ri sk hvr => ?_, ?_⟩
    · by_cases hkt : k ≤ tc
      · exact hs0.2.2.2.1 k hkt rck ri sk hvr
      · rw [Nat.le_antisymm hk (Nat.gt_of_not_le hkt), hNone] at hvr; cases hvr
    · change vrSkippedSum vrTbl (tc + 1 + 1) ≤ skSumCap
      rw [vrSkippedSum_succ_of_none vrTbl (tc + 1) hNone]; exact hs0.2.2.2.2
  · intro Γ hE ctxE pE tE ssE hdrE mE pairE s1E P hNo hPre
    let P' : Env _ → Prop := fun ρ => P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ
    have pEq {t} (e : Expr _ Γ t) hno hfit := pE' (P := P') (Q := fun ρ y => y = (compilePureAuxExpr M e).eval ρ)
      e hno hfit (fun _ _ _ => rfl)
    refine sessOK_conseq_env (ckaFsSendC_sessOK (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B hOps
      hE ctxE pE tE ssE hdrE mE pairE (fun ρ hp => (hPre ρ hp.1 hp.2).1)
      (pE' (P := P') (Q := fun _ _ => True) hE hNo.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.1)
        (fun _ _ _ => trivial))
      (pEq ssE hNo.2.2.2.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (pEq hdrE hNo.2.2.2.2.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (pEq mE hNo.2.2.2.2.2.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun ρ ss _ m hp hss _ hm =>
        let hpr := hPre ρ hp.1 hp.2; let hmOK := hm ▸ hpr.2.2.2.2.2.2.2.1
        ⟨Nat.lt_of_le_of_lt (Nat.succ_le_succ
          (hpr.2.2.2.1.2.1 ss (hpr.2.2.2.2.1.trans (congrArg some hss.symm)))) hsend60,
          hmOK.1, hmOK.2⟩))
      (fun ρ y hp hρ hy => ⟨trivial, fun v' ct hEq => ?_⟩) (by omega)
    rcases hy.1 with ⟨ss, _, _, _, hssEq, _, _, hPost, hOutEq⟩
    cases Option.some.inj (hEq.symm.trans hOutEq)
    have hpr := hPre ρ hp hρ; have hs1 := hpr.2.2.2.1
    have hssLe := hs1.2.1 ss (hpr.2.2.2.2.1.trans (congrArg some hssEq.symm))
    rcases hEval : (compilePureAuxExpr M s1E).eval ρ with ⟨s_id, s_rk, s_vs, vrTbl, s_γ, s_cur, tc⟩
    change ckaBucketVpInv (tcPre + 1) sendCap skSumCap ((compilePureAuxExpr M s1E).eval ρ) at hs1
    rw [hEval] at hs1; dsimp only [ckaBucketVpInv, ckaSendCtOK] at hs1 ⊢
    exact ⟨⟨hs1.1, fun _ h => by cases Option.some.inj h; rw [hPost.1]; exact Nat.succ_le_succ hssLe,
        hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2⟩,
      ⟨Nat.lt_of_le_of_lt (hs1.1.trans (htcEp.trans (Nat.le_succ epCap))) hep60,
        by rw [hPost.2.1]; exact Nat.lt_of_le_of_lt (Nat.succ_le_succ hssLe) hsend60, hPost.2.2⟩⟩

/-! ## §4. Shared Concrete `CkaOpCerts` / `SendHooksSOK` / `RecvHooksSOK` / `RecvOpSOK` (`#54` & `#57`) -/

section SharedCkaPkgHelpers

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt
local notation "CkaA" => ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "CkaQC" hw64:max => ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (pos_of_ge64 hw64)
  (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "CkaReI" hw64:max => sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam
  (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64)
local notation "CkaW" hw64:max hw192:max hfin:max =>
  Computational.Proofs.WordRAM.Session.AtomicT1.DynKit.W
    (sessDynKit hw64 hw192 RAMMacros.none hfin (CkaQC hw64))
local notation "B0_c" => (q + 1) * (maxForwardJumps + 1)
local notation "CkaM" idOf:max B:max =>
  ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B ($ᵗ (BitVec 256))
local notation "SlotH" => 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w
local notation "CkaSOK[" hw64 "," hw192 "," hfin "]" =>
  SessOK (I := CkaReI hw64) w sEnc CkaA (CkaW hw64 hw192 hfin)
local notation "CkaE[" hw64 "," idOf "]" e:arg =>
  liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64)
    (compilePureAuxExpr (CkaM idOf B0_c) e)
local notation "CkaC[" hw64 "," idOf "]" c:arg =>
  liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64)
    (compilePureAuxComp (CkaM idOf B0_c) c)
local notation "cOps[" idOf "]" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_c
local notation "cCtx[" Γ "]" => mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ

/-- Shared concrete `CkaOpCerts` at `sendMsgCap ℓ` and `serCap ℓ n` (`#54` and `#57`). -/
theorem ckaShiftedOpCerts_concrete (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hq : q < 2 ^ 40)
    (hSlot : SlotH) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (CkaReI hw64) CkaA) (idOf : Party → IdentityKey) :
    CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := pos_of_ge64 hw64)
      (A := CkaA) (Wd := CkaW hw64 hw192 hfin) idOf B0_c B0_c shiftedSsInitPost shiftedRsInitPost
      (shiftedFsSendPre (sendMsgCap ℓ) (sendMsgCap ℓ)) (shiftedFsSendPost (sessOpByteCap ℓ))
      (shiftedFsRecvPre (serCap ℓ n)) (shiftedFsRecvPost B0_c B0_c (serCap ℓ n))
      6360000 0 9500000 3200000 0 6350000 0 0
      (shiftedBfsSendOpCap ℓ (sendMsgCap ℓ) (sendMsgCap ℓ))
      (shiftedBfsRecvOpCap ℓ w (serCap ℓ n)) 3250000 3100000 := by
  have hbc := sessOpByteCap_eq ℓ; have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  exact ckaOpCerts_opCap (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0_c B0_c
    (sendMsgCap ℓ) (sendMsgCap ℓ) (serCap ℓ n) hB0 hB
    (fitsBytesHead_of_slotHeadroom hSlot (by dsimp only [sendMsgCap, sessSendMaxF8]; rw [hbc]; omega))
    (fitsBytesHead_of_slotHeadroom hSlot (by dsimp only [serCap]; omega))

/-- Shared concrete `RecvOpSOK` at `epCap = 2 * q + 6`, `ShiftedRecOK ℓ`, `ShiftedHdrCtOK ℓ n` (`#54` & `#57`). -/
theorem ckaShiftedRecvOpSOK_concrete (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hq : q < 2 ^ 40) (hSlot : SlotH) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (CkaReI hw64) CkaA) (idOf : Party → IdentityKey) :
    RecvOpSOK (w := w) (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := sEnc)
      (A := CkaA) (Wd := CkaW hw64 hw192 hfin) (CkaM idOf B0_c) (2 * q + 6) B0_c
      (fun aux => aux = (idOf .A, idOf .B)) (ShiftedRecOK ℓ) (ShiftedHdrCtOK ℓ n)
      (fun _ _ m => ShiftedOutMsgOK ℓ n m) (fun _ _ aux => aux = (idOf .A, idOf .B))
      (fun c1 c2 _ => c1.2.1.1.length ≤ sessOpByteCap ℓ ∧ c2.2.1.1.length ≤ serCap ℓ n)
      (fun m1 m2 _ => ShiftedOutMsgOK ℓ n m1 ∧ ShiftedMsgOK ℓ m2)
      3250000 45000000 (220 * ℓ + 3000000) := by
  have hOps := ckaShiftedOpCerts_concrete (n := n) (q := q) hw64 hw192 hq hSlot hPt hfin idOf
  let qb := primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (pos_of_ge64 hw64) hw64 hw192 hfin (fun p => (hPt p).trans (by decide))
  have hbc := sessOpByteCap_eq ℓ
  refine
    { eqT_rec := fun _ _ _ _ _ haux _ _ _ _ => haux, eqT_hdr := fun _ _ _ _ _ haux _ _ _ _ => haux
      eqE_rec := fun _ _ _ _ hr hc => ⟨hr.2.2.2, hc.2.2⟩
      eqM_out := fun _ _ _ _ _ _ _ _ hm hr => ⟨hm, hr.1⟩
      heqT := hOps.eqT
      heqE := (eqEExpr_ok (I := ckaTargetIface ℓ Pt) hw64 qb (mB := sessOpByteCap ℓ)
        (hB := max (sessOpByteCap ℓ) (serCap ℓ n))
        (fun _ ⟨h1, h2⟩ => ⟨(Nat.min_le_left _ _).trans h1, h1.trans (le_max_left _ _),
          h2.trans (le_max_right _ _)⟩)
        (fitsBytesHead_of_slotHeadroom hSlot (by dsimp only [serCap]; rw [hbc]; omega))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial)
        (by have := Nat.div_le_div_left hw64 (by decide) (a := sessOpByteCap ℓ); rw [hbc] at this ⊢; omega)
      heqM := (eqMExpr_ok (I := ckaTargetIface ℓ Pt) hw64 qb (mB := sendMsgCap ℓ)
        (hB := max (serCap ℓ n + 8) (sendMsgCap ℓ))
        (fun ρ ⟨h1, h2⟩ => ⟨by
          have := Nat.min_le_right (envHd ρ).1.1.2.1.length (envHd ρ).2.1.2.1.length
          have := Nat.min_le_right (optBytesLen (envHd ρ).1.1.2.2.2) (optBytesLen (envHd ρ).2.1.2.2.2)
          dsimp only [ShiftedMsgOK] at h2; omega,
          (Nat.le_add_right _ _).trans (h1.trans (le_max_left _ _)),
          (Nat.le_add_right _ _).trans (h2.trans (le_max_right _ _)),
          (Nat.le_add_left _ _).trans (h1.trans (le_max_left _ _)),
          (Nat.le_add_left _ _).trans (h2.trans (le_max_right _ _))⟩)
        (fitsBytesHead_of_slotHeadroom hSlot (by dsimp only [serCap, sendMsgCap, sessSendMaxF8]; omega))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial)
        (by have := Nat.div_le_div_left hw64 (by decide) (a := sendMsgCap ℓ)
            dsimp only [sendMsgCap, sessSendMaxF8] at this ⊢; omega) }

/-- Shared `hsT`-polymorphic `SendHooksSOK` constructor (discharges `startSend` pure lifts, `fsSend_ok`, and `defaultE_ok` once). -/
theorem ckaSendHooks_shifted_of_startSend {j : ℕ} {hsT : Ty (ckaSrcSig ℓ Pt)}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hq : q < 2 ^ 40) (hj : j < q) (hSlot : SlotH)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll (CkaReI hw64) CkaA)
    (idOf : Party → IdentityKey)
    (hk : HooksC cOps[idOf] (ckaSrcIface ℓ Pt) (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsT)
    (hFsSendEq : ∀ {Γ} (hE : Expr cOps[idOf] Γ hsT) ctxE pE tE (ssE : Expr cOps[idOf] Γ (.base .ss))
      (hdrE : Expr cOps[idOf] Γ (.prod .nat (.opt (.base .t)))) (mE : Expr cOps[idOf] Γ (.base .msg)) pairE,
      hk.fsSend hE ctxE pE tE ssE hdrE mE pairE =
        (.ret (.pair (.some (Expr.op (O := cOps[idOf]) CryptoGames.CKA.CKAOp.fsSend
          (.pair ssE (.pair hdrE mE)))) hE) :
          Comp cOps[idOf] (ckaSrcIface ℓ Pt) Γ (.prod (.opt (.prod (.base .ss) (.base .ct))) hsT)))
    (hStartSend : ∀ {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr cOps[idOf] Γ hsT) ctxE pE tE γvE σE rE
      {P : Env cCtx[Γ] → Prop},
      (∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] hE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] pE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] tE) (fun _ t => t ≤ 2 * q + 6) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] γvE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] σE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] rE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaC[hw64, idOf] (hk.startSend hE ctxE pE tE γvE σE rE))
        (fun _ y => ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) → ss.2 = 0) 70000000) :
    SendHooksSOK (w := w) (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := sEnc)
      (A := CkaA) (Wd := CkaW hw64 hw192 hfin) (CkaM idOf B0_c) hk
      (fun aux => aux = (idOf .A, idOf .B)) (fun _ => True)
      (GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0_c (2 * j + 1) (VpInvCore j j j) (ShiftedRecOK ℓ))
      (VpInvCore j j j) (VpInvCore j (j + 1) j) (VpInvCore (j + 1) (j + 1) (j + 1))
      (ShiftedMsgOK ℓ) (ShiftedCtOK ℓ) (2 * q + 6) 70000000 (120000 * ℓ + 330000000) 65000 := by
  let M := CkaM idOf B0_c
  have hOps := ckaShiftedOpCerts_concrete (n := n) (q := q) hw64 hw192 hq hSlot hPt hfin idOf
  let qb := primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (pos_of_ge64 hw64) hw64 hw192 hfin (fun p => (hPt p).trans (by decide))
  refine
    { vpPre_mid := fun _ hv => hv.mono le_rfl (Nat.le_succ _) le_rfl
      vpMid_post := fun _ hv => hv.mono (Nat.le_succ _) le_rfl (Nat.le_succ _)
      vpPre_tcur := fun _ hv => hv.tc_le.trans (by omega)
      vpMid_tcur := fun _ hv => hv.tc_le.trans (by omega)
      startSend_ok := ?_, fsSend_ok := ?_, defaultE_ok := ?_ }
  · intro Γ hE ctxE pE tE γvE σE rE s0E P hNo hPre
    let P' : Env cCtx[Γ] → Prop := fun ρ => P ρ ∧ EnvFitsW w sEnc ρ
    have pQ {t} (e : Expr _ Γ t) hno hfit {Q} (hq' : ∀ ρ, P' ρ → EnvFitsW w sEnc ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :=
      pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (A := CkaA)
        (Wd := CkaW hw64 hw192 hfin) (P := P') (Q := Q) M e hno hfit hq'
    have pNo {t} (e : Expr _ Γ t) hno hfit := pQ e hno hfit (Q := fun _ _ => True) (fun _ _ _ => trivial)
    exact sessOK_conseq_env (hStartSend hE ctxE pE tE γvE σE rE (P := P')
        (fun ρ hp => (hPre ρ hp.1 hp.2).1)
        (pNo hE hNo.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.1)
        (pNo pE hNo.2.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.1)
        (pQ tE hNo.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.1) fun ρ hp _ => by
          have h := hPre ρ hp.1 hp.2; rw [h.2.2.2.2.1]
          exact Nat.succ_le_succ (h.2.2.2.1.tc_le.trans (by omega)))
        (pNo γvE hNo.2.2.2.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.1)
        (pNo σE hNo.2.2.2.2.2.1 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.1)
        (pNo rE hNo.2.2.2.2.2.2 fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2))
      (fun ρ _ hp hρ hy => ⟨trivial, fun γ' T' σ' ss hEq =>
        (hPre ρ hp hρ).2.2.2.1.stepStartSend σ' γ' T' ss (hy γ' T' σ' ss hEq)⟩) le_rfl
  · intro Γ hE ctxE pE tE ssE hdrE mE pairE s1E P hNo hPre
    rw [hFsSendEq]; dsimp only [compilePureAuxComp]; rw [liftReC_ret_eq]
    let P' : Env cCtx[Γ] → Prop := fun ρ => P ρ ∧ EnvFitsW w sEnc ρ
    have pQ {t} (e : Expr _ Γ t) hno hfit {Q} (hq' : ∀ ρ, P' ρ → EnvFitsW w sEnc ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :=
      pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (A := CkaA)
        (Wd := CkaW hw64 hw192 hfin) (P := P') (Q := Q) M e hno hfit hq'
    have hj1_60 : j + 1 < 2 ^ 60 := lt_of_le_of_lt (by omega : j + 1 ≤ q) (lt_trans hq (by norm_num))
    have hSendBnd := shiftedBfsSendOpCap_sendMsgCap_le ℓ
    refine sessOK_conseq_env (ckaFsOp_core (P := P') .fsSend hOps.fsSend
      (fun ρ hp => (hPre ρ hp.1 hp.2).1)
      (pQ hE hNo.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.1) (Q := fun _ _ => True)
        (fun _ _ _ => trivial))
      (eArg := .pair ssE (.pair hdrE mE))
      (liftReE_pair
        (pQ ssE hNo.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.1)
          (Q := fun ρ ss => ss = (compilePureAuxExpr M ssE).eval ρ ∧ ss.2 ≤ j)
          (fun ρ hp _ => ⟨rfl, (hPre ρ hp.1 hp.2).2.2.2.1.vs_le _ (hPre ρ hp.1 hp.2).2.2.2.2.1⟩))
        (liftReE_pair
          (pQ hdrE hNo.2.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (Q := fun _ _ => True) (fun _ _ _ => trivial))
          (pQ mE hNo.2.2.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (Q := fun _ m => ShiftedMsgOK ℓ m) (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.1))))
      (fun _ _ _ ⟨⟨_, hss⟩, _, hm⟩ =>
        ⟨(Nat.succ_le_succ hss).trans_lt hj1_60, le_trans (Nat.le_add_right _ _) hm,
          le_trans (Nat.le_add_left _ _) hm⟩))
      (fun ρ y hp hρ hy => ⟨trivial, fun v' ct hEq => ?_⟩) (by omega)
    obtain ⟨⟨_, _, ⟨⟨_, hssLe⟩, _, _⟩, hPost, hy1⟩, _⟩ := hy
    rw [hy1] at hEq; cases Option.some.inj hEq; have hs1 := (hPre ρ hp hρ).2.2.2.1
    exact ⟨(hs1.stepFsSend hssLe hPost.1).mono le_rfl le_rfl (Nat.le_succ j),
      ⟨hs1.tc_le.trans_lt hj1_60, by rw [hPost.2.1]; exact (Nat.succ_le_succ hssLe).trans_lt hj1_60,
        hPost.2.2⟩⟩
  · exact (defaultEExpr_ok (I := ckaTargetIface ℓ Pt) hw64 qb _).conseq (fun _ _ => trivial)
      (fun _ _ _ ⟨h1, h2⟩ _ hep _ =>
        ⟨hep.trans_lt (by omega : 2 * q + 6 + 1 < 2 ^ 60), by rw [h1]; norm_num, by rw [h2]; simp⟩) le_rfl

/-- Shared `hsT`-polymorphic `RecvHooksSOK` constructor (discharges `startRecv`/`commit` postconditions and `fsRecv_ok` once). -/
theorem ckaRecvHooks_shifted_of {j : ℕ} {hsT : Ty (ckaSrcSig ℓ Pt)}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hq : q < 2 ^ 40) (hj : j < q) (hSlot : SlotH)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll (CkaReI hw64) CkaA)
    (idOf : Party → IdentityKey)
    (hk : HooksC cOps[idOf] (ckaSrcIface ℓ Pt) (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsT)
    (hFsRecvEq : ∀ {Γ} (hE : Expr cOps[idOf] Γ hsT) ctxE pE tE (vE : Expr cOps[idOf] Γ (.base .rs))
      (hdrE : Expr cOps[idOf] Γ (.prod .nat (.opt (.base .t)))) (ctE : Expr cOps[idOf] Γ (.base .ct)) recE,
      hk.fsRecv hE ctxE pE tE vE hdrE ctE recE =
        (.ret (.pair (.some (Expr.op (O := cOps[idOf]) (CryptoGames.CKA.CKAOp.fsReceive B0_c)
          (.pair vE (.pair hdrE ctE)))) hE) :
          Comp cOps[idOf] (ckaSrcIface ℓ Pt) Γ
            (.prod (.opt (.opt (.prod (.base .rs) (.prod .nat (.base .msg))))) hsT)))
    (hStartRecv : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr cOps[idOf] Γ' hsT) ctxE pE tE γE σE tnE
      {P : Env cCtx[Γ'] → Prop},
      (∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] hE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] tE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] γE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] σE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] tnE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaC[hw64, idOf] (hk.startRecv hE ctxE pE tE γE σE tnE))
        (fun _ y => ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) → rs.2.1 = 0 ∧ rs.2.2 = []) 26000000)
    (hCommit : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr cOps[idOf] Γ' hsT) s1E pE oldE newE
      {P : Env cCtx[Γ'] → Prop},
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] hE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] pE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] oldE) (fun _ _ => True) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaE[hw64, idOf] newE) (fun _ v => VpInvCore (j + 1) (j + 1) (j + 1) v) 0 →
      CkaSOK[hw64, hw192, hfin] P (CkaC[hw64, idOf] (hk.commit hE s1E pE oldE newE))
        (fun _ y => ∀ new', y.1 = some new' →
          ∃ v0, VpInvCore (j + 1) (j + 1) (j + 1) v0 ∧ vpSameShape new' v0) 1600000) :
    RecvHooksSOK (w := w) (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := sEnc)
      (A := CkaA) (Wd := CkaW hw64 hw192 hfin) (CkaM idOf B0_c) hk
      (2 * q + 6) j B0_c (2 * j) (fun aux => aux = (idOf .A, idOf .B))
      (VpInvCore j j j) (VpInvCore j (j + 1) j) (VpInvCore (j + 1) (j + 1) (j + 1))
      (fun _ => True) (ShiftedRecOK ℓ) (ShiftedHdrCtOK ℓ n) (fun _ _ m => ShiftedOutMsgOK ℓ n m)
      26000000 (489 * n + 65000 * ℓ + 158100000000) 1600000 := by
  have hOps := ckaShiftedOpCerts_concrete (n := n) (q := q) hw64 hw192 hq hSlot hPt hfin idOf
  have hRecvBnd := shiftedBfsRecvOpCap_serCap_le (ℓ := ℓ) (n := n) hw64
  refine
    { vp_pre_mid := fun _ hv => hv.mono le_rfl (Nat.le_succ _) le_rfl
      vp_mid_post := fun _ hv => hv.mono (Nat.le_succ _) le_rfl (Nat.le_succ _)
      tcur_succ_le := fun _ hv => (Nat.succ_le_succ hv.tc_le).trans (by omega)
      startRecv_ok := fun {_} hE ctxE pE tE γE σE tnE {_ _ _} haux hh _ _ ht hγ hσ htn hPre =>
        (hStartRecv hE ctxE pE tE γE σE tnE haux hh
          (ht.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          (hγ.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          (hσ.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          (htn.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ h => h)
          (fun ρ _ hp hy => ⟨trivial, fun γ' σ' rs hEq =>
            let ⟨hs0, _, hcEq⟩ := hPre ρ hp; hs0.stepStartRecv hcEq σ' γ' (hy γ' σ' rs hEq)⟩) le_rfl
      commit_ok := fun {_} hE s1E pE oldE newE {_} _ hh _ hp hold hnew =>
        (hCommit hE s1E pE oldE newE hh hp
          (hold.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hnew).conseq (fun _ h => h)
          (fun _ _ _ hy => ⟨trivial, fun new' hEq =>
            let ⟨_, hv0, hsh⟩ := hy new' hEq
            hv0.of_sameShape hsh.2.2.1 hsh.2.2.2.1 hsh.2.2.2.2.2⟩) le_rfl
      fsRecv_ok := ?_ }
  intro Γ' hE ctxE pE tE vE hdrE ctE recE P s1Val cVal haux hh _ _ _ hv hhdr hct _ hPre
  rw [hFsRecvEq]; dsimp only [compilePureAuxComp]; rw [liftReC_ret_eq]
  refine (ckaFsOp_core (P := P) (.fsReceive B0_c) hOps.fsReceive haux hh
    (eArg := .pair vE (.pair hdrE ctE)) (liftReE_pair hv (liftReE_pair hhdr hct))
    (fun ρ x hp ⟨hrs, hhdrEq, heEq⟩ => by
      obtain ⟨hs1, hc, _⟩ := hPre ρ hp; obtain ⟨hri, hsk⟩ := hs1.vr_nat _ x.1 hrs
      rcases x with ⟨rs, hdr, ct⟩; dsimp only at hhdrEq heEq
      subst hhdrEq; subst heEq; exact ⟨hc.2.2, hc.2.1, hri, hsk⟩)).conseq (fun _ h => h)
    (fun ρ y hp hy => ⟨trivial, fun v' idx mOut hEq => by
      obtain ⟨⟨_, _, ⟨hrs, _, _⟩, hPost, hy1⟩, _⟩ := hy; obtain ⟨hs1, _, ht0Le⟩ := hPre ρ hp
      rw [hy1] at hEq; cases Option.some.inj hEq; rcases mOut with ⟨pub, pl⟩
      obtain ⟨hri', hsk', hlen', hidxB, _, hpub⟩ := hPost
      exact ⟨hidxB, hpub, (hs1.stepFsRecv ht0Le hrs hri' hsk'
        (hlen'.trans (Nat.add_le_add_right (Nat.min_le_right _ _) _))).mono (Nat.le_succ j) le_rfl le_rfl⟩⟩)
    (by omega)

end SharedCkaPkgHelpers

end Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness
