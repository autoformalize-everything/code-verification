/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFPrngHooksSOK -- proof-setup: allow-public-import PrngVpInv, prngRecOK, and dfSimPkg_B_prng* appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap -- proof-setup: allow-public-import prngChalAnsA_opCap and prngSessQueryCode_opCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK -- proof-setup: allow-public-import EngineWordFit and SendHooksSOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK -- proof-setup: allow-public-import RecvHooksSOK and RecvOpSOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.ChallSimDFInst -- proof-setup: allow-public-import OuterDFBudgetOK, outerDFParams, and SessAdvUnliftSimHoles appear in exported signatures
import Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine

/-!
# Leaf `#55` (`SESS-ODF-5`): Shifted `B_prng` (`B_prng2` & `B_prng3`) `DFPkgPrng` (`OuterDFPrngPkg`)

**Not trusted.** Closes **leaf `#55` (`SESS-ODF-5`)** — both shifted PRF-PRNG `DeliverForge`
reductions `(v1SessionRedsHaltedClamped …).B_prng (some (t - 2)) t` and `.B_prng (some (t - 3)) t` —
by instantiating `OuterDFRegimeShiftedPkg`, `OuterDFPrngHooksSOK`, and
`AutoSessOuterdfShiftedEngine`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun ckaPsTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Engine (HooksC cGsTy cRecTy modeCfgEC)
open CryptoGames.SM.Construction (Mode healEpoch hooksPRNGC prngEsTy prngHsTy prngVpTy
  redPRNGAuthDFShiftedPaperGenProg)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (Fig8DFG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Env IdKey PlainT Ty fig8SmCodecDF lpubT prngTargetIface smRrT)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngPkg

open Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine
  (implECDFShiftedPaperGen_sessOK)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed_pos mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters fSortCKA
  fig8CkaOpsShallow fig8SrcQDFT fig8SrcRDFT prngPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal adaptRDFVal
  idKey_valFitsW sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig
  dfSimPkg_shiftedCase_of_kitTriple)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK gs_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFPrngHooksSOK (PrngVpInv initPRNGEStateC_sessOK
  prngAddrB prngBeqMOpCap prngHdrCtOK prngHs_valFitsW prngOpCerts_opCap prngPqB prngRecOK
  prngRecvHooksSOK_opCap prngRecvOpSOK_opCap prngRevealC_sessOK prngSendCtOK prngSendHooksSOK_opCap
  prngSendMsgOK prngSerB prngShiftedBstartRecv prngShiftedBstartSend prngSrcIface prngVp_valFitsW
  psSameShapeAsPrngVp redPRNGShifted_finish_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_ret_eq
  liftReE_bool liftReE_pair liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (optBytesLen)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_B_prng_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeShiftedPkg (ShiftedCtOK ShiftedMsgOK
  ShiftedPsOK ckaDF_finish_true_of_core ckaDF_kitSessTriple_of engineWordFit_gen
  fit_maxAccSkip_pair fit_maxAccSkip_succ fits_of_lt64 idx_succ_le_maxAcc modeCfgEC_challMsg_props
  modeCfgEC_challOK_zero modeCfgEC_injectFull_zero mul_maxForwardJumps_le
  outerDFQinOf_imp_shiftedQueryPayloadOK pos_of_ge64 ptLen_le_512_of_eq rec_valFitsW_of
  recvOutPost_imp_rr sendMsgCap sessOK_conseq_env shiftedRawOutOK_imp_match_and_outBound)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgPrng outerDFQinOf
  outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXF outerDFXI outerDFXS
  outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap prngChalAnsA_opCap
  prngSessQueryCode_opCap prng_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

local notation:25 h:25 " <~ " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ hq => hq) hB
local notation:25 h:25 " <~T " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB

/-! ## §1. Closed `(xDI, xDS, xDF)` Ceilings & `outerDFQinOf` Payload Guards -/

section CapsAndGuards

/-- Closed `init` extra dynamic work ceiling for shifted `B_prng` (`28,960,006 ≤ 30,000,000`). -/
@[expose] def prngShiftedInitWork : ℕ := 30000000

/-- Closed per-step extra dynamic work ceiling covering all 6 arms of `implECDFShiftedPaperGen`
on shifted `B_prng`. -/
@[expose] def prngShiftedStepWork (ℓ n q : ℕ) : ℕ :=
  489 * n + 120000 * ℓ + 200000000 * q + 159000000000

theorem prngShiftedInitWork_le_outerDFXI (ℓ q : ℕ) : prngShiftedInitWork ≤ outerDFXI ℓ q := by
  dsimp only [prngShiftedInitWork, outerDFXI]; omega

theorem prngShiftedStepWork_le_outerDFXS (ℓ n q : ℕ) :
    prngShiftedStepWork ℓ n q ≤ outerDFXS ℓ n q := by
  dsimp only [prngShiftedStepWork, outerDFXS]; omega

/-- Full 6-arm query payload guard on `fig8SrcQDFT ℓ Pt`. -/
@[expose] def PrngQueryPayloadOK (ℓ n : ℕ) (Pt : Type) : (fig8SrcQDFT ℓ Pt).denote → Prop
  | .inl (.inl (.inl (.inl (.inl (_, m, _))))) => prngSendMsgOK ℓ m
  | .inl (.inl (.inl (.inl (.inr (_, m0, m1, _))))) => prngSendMsgOK ℓ m0 ∧ prngSendMsgOK ℓ m1
  | .inl (.inl (.inl (.inr (_, c)))) => prngHdrCtOK ℓ n c
  | .inl (.inl (.inr (_, c))) => prngHdrCtOK ℓ n c
  | .inl (.inr _) => True
  | .inr (_, c1, c2) => prngHdrCtOK ℓ n c1 ∧ prngHdrCtOK ℓ n c2

/-- Extracts `PrngQueryPayloadOK` directly from `outerDFQinOf Pt ℓ w n qt`. -/
theorem outerDFQinOf_imp_prngQueryPayloadOK {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n : ℕ} (qt : (Fig8DFG Pt ℓ).Domain) (h : outerDFQinOf Pt ℓ w n qt) :
    PrngQueryPayloadOK ℓ n Pt (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt)) := by
  have hs := outerDFQinOf_imp_shiftedQueryPayloadOK qt h
  have hMsg : ∀ m, ShiftedMsgOK ℓ (Pt := Pt) m → prngSendMsgOK ℓ m := fun _ hm => by
    dsimp only [ShiftedMsgOK, sendMsgCap] at hm
    dsimp only [prngSendMsgOK, prngPqB, prngAddrB]; omega
  rcases qt with (((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) | ⟨_, _, _⟩)
  · exact hMsg _ hs
  · exact ⟨hMsg _ hs.1, hMsg _ hs.2⟩
  · exact hs
  · exact hs
  · exact trivial
  · exact hs

end CapsAndGuards

/-! ## §2. `PrngShiftedReach`, Shared `ValFitsW` / Output Bridge Lemmas -/

section ReachabilityAndValFits

local notation "pVpT" ℓ_:arg Pt_:arg => (prngVpTy : Ty (ckaSrcSig ℓ_ Pt_))
local notation "pPsT" ℓ_:arg Pt_:arg => (ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt_)
  (BitVec 256) Pt_ Pt_ (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
  (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ_)
  (ℕ × LibsignalCiphertextWithSalt32))
local notation "pEsT" ℓ_:arg Pt_:arg => (prngEsTy : Ty (ckaSrcSig ℓ_ Pt_))
local notation "pRecT" ℓ_:arg Pt_:arg => (cRecTy : Ty (ckaSrcSig ℓ_ Pt_))

/-- Receive result output invariant (`arm 1`, keeps `prngSerB` syntactically for `BankedSessionSpecsS4DFTightExtra`). -/
@[expose] def PrngRrOK (ℓ n : ℕ) {Pt : Type} :
    (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote → Prop
  | .inl () => True
  | .inr (ep, (i, msg?)) =>
      ep < 2 ^ 60 ∧ i < 2 ^ 60 ∧
      ∀ m, msg? = some m → m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ prngSerB ℓ n + 8

/-- Revealed party state output invariant (`arm 2`, defeq to `ShiftedPsOK`). -/
abbrev PrngPsOK := @ShiftedPsOK

/-- Full 6-arm raw output invariant on `(fig8SrcRDFT ℓ Pt).denote`. -/
@[expose] def PrngRawOutOK (ℓ n q : ℕ) (Pt : Type) :
    (fig8SrcRDFT ℓ Pt).denote → Prop
  | .inl (.inl (.inl (.inl (.inl ct?)))) => ∀ hc, ct? = some hc → prngSendCtOK ℓ (2 * q + 6) hc
  | .inl (.inl (.inl (.inl (.inr ct?)))) => ∀ hc, ct? = some hc → prngSendCtOK ℓ (2 * q + 6) hc
  | .inl (.inl (.inl (.inr rr?))) => ∀ rr, rr? = some rr → PrngRrOK ℓ n rr
  | .inl (.inl (.inr rr?)) => ∀ rr, rr? = some rr → PrngRrOK ℓ n rr
  | .inl (.inr ps?) => ∀ ps, ps? = some ps → PrngPsOK ℓ q ps
  | .inr rr? => ∀ rr, rr? = some rr → PrngRrOK ℓ n rr

/-- Reachability invariant at remaining query fuel `k ≤ q` (`j := q - k` queries already run)
on the compiled state `prngEsTy × (IdentityKey × IdentityKey)`. -/
@[expose] def PrngShiftedReach (ℓ q : ℕ) (Pt : Type) [SampleableType Pt]
    (idOf : Party → IdentityKey) (k : ℕ)
    (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (pEsT ℓ Pt)).denote ×
      (IdentityKey × IdentityKey)) : Prop :=
  let j := q - k
  k ≤ q ∧ st.2 = (idOf .A, idOf .B) ∧
  GsOK (fSortCKA ℓ Pt) (2 * q + 6) j ((q + 1) * (maxForwardJumps + 1)) (2 * j)
    (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) st.1.1

variable {ℓ : ℕ} {Pt : Type}

/-- `ValFitsW` for `cRecTy` payload from `prngRecOK ℓ epCap` (`epCap + 1 < 2 ^ 60`). -/
theorem prngRec_valFitsW [BitCodec Pt] {w epCap : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hep60 : epCap + 1 < 2 ^ 60) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (r : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (pRecT ℓ Pt)).denote) (hr : prngRecOK ℓ epCap r) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
        (.prod (.base .msg) (CryptoGames.CKA.ckaHdrCtTy (BitVec 256)
          (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
          (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))) r.2 :=
  rec_valFitsW_of hw64 hℓ hPt (pqB := prngPqB ℓ) (addrB := prngAddrB ℓ)
    (by dsimp only [prngPqB, LinkSlices.sessSendMaxF8]; omega)
    (by dsimp only [prngAddrB, LinkSlices.sessSendMaxF8]; omega) r
    hr.1.1 hr.1.2 (lt_of_le_of_lt hr.2.1 hep60) hr.2.2.1 hr.2.2.2

/-- Shared `ValFitsW` for the `GsOK` core shared by `PrngShiftedReach` (`#55`) and `PrngBucketReach` (`#58`). -/
theorem prngGs_valFitsW [BitCodec Pt] [SampleableType Pt] {w q j : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40) (hj : j ≤ q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {g : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (cGsTy (pVpT ℓ Pt))).denote}
    (hGs : GsOK (fSortCKA ℓ Pt) (2 * q + 6) j ((q + 1) * (maxForwardJumps + 1)) (2 * j)
      (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) g) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (cGsTy (pVpT ℓ Pt))) g := by
  have hmf : maxForwardJumps = 25000 := rfl
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  exact gs_valFitsW hGs (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega))
    (fits_of_lt64 hw64 (by rw [hmf]; omega)) (fits_of_lt64 hw64 (by omega))
    (fun vp hvp => prngVp_valFitsW hw64 hPt768 (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by have := Nat.mul_le_mul_right 25000 hj; rw [hmf]; omega)) vp hvp)
    (prngRec_valFitsW hw64 hℓ (by omega) hPt)

/-- Discharges `KitSessTriple.reachVal` for `PrngShiftedReach`. -/
theorem prngShiftedReach_valFitsW [BitCodec Pt] [SampleableType Pt] {w q : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idOf : Party → IdentityKey) (k : ℕ)
    (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (pEsT ℓ Pt)).denote × (IdentityKey × IdentityKey))
    (_hk : k ≤ q) (hR : PrngShiftedReach ℓ q Pt idOf k st) :
    ValFitsW w (aEnc ℓ Pt)
      (.prod (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (pEsT ℓ Pt)) (.prod IdKey IdKey)) st := by
  obtain ⟨_, haux, hGs⟩ := hR
  exact ⟨⟨prngGs_valFitsW hw64 hℓ hq (Nat.sub_le q k) hPt hGs,
    prngHs_valFitsW hw64 (fun p => (hPt p).trans (by decide)) st.1.2.1, trivial⟩,
    haux ▸ ⟨idKey_valFitsW hw64 _, idKey_valFitsW hw64 _⟩⟩

/-- Shared reveal postcondition lift `PrngVpInv j j (j * maxForwardJumps) → PrngPsOK ℓ q`. -/
theorem prngReveal_to_psOK [SampleableType Pt] {q j : ℕ} (hq : q < 2 ^ 40) (hj : j < q)
    {ps : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (pPsT ℓ Pt)).denote}
    {vp : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (pVpT ℓ Pt)).denote}
    (hvp : PrngVpInv j j (j * maxForwardJumps) vp) (hsh : psSameShapeAsPrngVp ps vp) :
    PrngPsOK ℓ q ps := by
  have hvsEq : ps.2.2.1 = vp.2.2.1 := congrArg Prod.fst hsh.2
  have hvrEq : ps.2.2.2.1 = vp.2.2.2.1 := congrArg (fun x => x.2.1) hsh.2
  have htcEq : ps.2.2.2.2.2.2 = vp.2.2.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hsh.2
  exact ⟨htcEq ▸ hvp.tcur_le.trans (by omega : j ≤ 2 * q + 4),
    fun k hk => hvrEq ▸ hvp.vr_above k (htcEq ▸ hk),
    fun ss hss => lt_of_le_of_lt (hvp.vs_le ss (hvsEq ▸ hss)) (by omega : j < 2 ^ 60),
    fun k _ rck ri sk hk => let hr := hvp.vr_ok k (rck, (ri, sk)) (hvrEq ▸ hk); ⟨hr.1, hr.2.2⟩,
    htcEq ▸ hvrEq ▸ hvp.sk_le.trans (mul_maxForwardJumps_le hj)⟩

/-- Discharges `Fig8DFRMatch ∧ Fig8DFROutBound` from `PrngRawOutOK` via `OuterDFRegimeShiftedPkg`. -/
theorem prngRawOutOK_imp_match_and_outBound {w n q : ℕ} [BitCodec Pt] (hq : q < 2 ^ 40)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (qt : (Fig8DFG Pt ℓ).Domain)
    (r : (fig8SrcRDFT ℓ Pt).denote) (hr : PrngRawOutOK ℓ n q Pt r) :
    Fig8DFRMatch qt (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc qt)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
        (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc qt)) := by
  refine shiftedRawOutOK_imp_match_and_outBound hq hPt qt r ?_
  have hct : ∀ ct?, (∀ hc, ct? = some hc → prngSendCtOK (Pt := Pt) ℓ (2 * q + 6) hc) →
      ∀ hc, ct? = some hc → ShiftedCtOK (Pt := Pt) ℓ hc := fun _ h hc hEq =>
    let ⟨hep, hi, hlen⟩ := h hc hEq
    ⟨lt_of_le_of_lt hep (by omega : 2 * q + 6 + 1 < 2 ^ 60), hi, hlen⟩
  rcases r with (((((ct? | ct?) | _) | _) | _) | _) <;> first | exact hct ct? hr | exact hr

end ReachabilityAndValFits

/-! ## §3. 6-Arm `handle`, `prngShifted_kitSessTriple`, & Ruled `DFPkgPrng` (`#55`) -/

section ConcreteShiftedTriple

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt
local notation "PrngA" => prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "PrngQC" hw64:max => prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (pos_of_ge64 hw64)
  (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "PrngReI" hw64:max => sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam
  (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
local notation "PrngW" hw64:max hw192:max hfin:max =>
  Computational.Proofs.WordRAM.Session.AtomicT1.DynKit.W
    (sessDynKit hw64 hw192 RAMMacros.none hfin (PrngQC hw64))
local notation "B0_p" => (q + 1) * (maxForwardJumps + 1)
local notation "PrngM" idOf:max B0:max =>
  prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "SlotH" => 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w

/-- Unified 6-arm `SessOK` for `(redPRNGAuthDFShiftedPaperGenProg …).handle` at step `j < q`. -/
theorem prngShifted_handle_core_sessOK {Δcka qep_c l tStar j : ℕ} {authH : Bool}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40) (hΔ : Δcka ≤ 2)
    (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6) (hj : j < q)
    (hSlot : SlotH) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (PrngReI hw64) PrngA) (idOf : Party → IdentityKey)
    (qVal : (fig8SrcQDFT ℓ Pt).denote) (hqPayload : PrngQueryPayloadOK ℓ n Pt qVal) :
    let B0 := B0_p; let M := PrngM idOf B0
    let R := redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l tStar authH
    SessOK (I := PrngReI hw64) w sEnc PrngA (PrngW hw64 hw192 hfin)
      (fun (ρ : Env [mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) prngEsTy,
          fig8SrcQDFT ℓ Pt, .prod IdKey IdKey]) =>
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j)
          (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) (envHd ρ).1 ∧
        envHd (envTl ρ) = qVal ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
        (compilePureAuxComp M R.handle))
      (fun _ (y : ((fig8SrcRDFT ℓ Pt).prod
          (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) prngEsTy)).denote) =>
        PrngRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B0 (2 * (j + 1))
          (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
          (prngRecOK ℓ (2 * q + 6)) y.2.1)
      (prngShiftedStepWork ℓ n q) := by
  intro B0 M R
  let moH : Mode := ⟨authH, some (l - 1), tStar⟩
  let mo : Mode := ⟨true, some (l - 1), tStar⟩
  let cfg := modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) mo
  let hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (prngSrcIface ℓ Pt)
      (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) prngHsTy := hooksPRNGC B0 moH
  have hF : ∀ k, k < 2 ^ 64 → Fits w k := fun _ hk => fits_of_lt64 hw64 hk
  have htStarFit : Fits w tStar := hF _ (by omega)
  have htHF : Fits w moH.tH := by dsimp only [moH, Mode.tH, healEpoch]; exact hF _ (by omega)
  have hwf := engineWordFit_gen (w := w) (q := q) (Δ := 2 + Δcka) (qep_c := qep_c)
    (l := l) (tStar := tStar) (idxCap := j) (usedCap := 2 * j + 2)
    hw64 hq (by omega) hqep hl htStar (by omega) (by omega)
  have hwf1 := engineWordFit_gen (w := w) (q := q) (Δ := 2 + Δcka) (qep_c := qep_c)
    (l := l) (tStar := tStar) (idxCap := j) (usedCap := 2 * j + 1)
    hw64 hq (by omega) hqep hl htStar (by omega) (by omega)
  have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  have hSkEq : j * maxForwardJumps + maxForwardJumps = (j + 1) * maxForwardJumps :=
    (Nat.succ_mul j maxForwardJumps).symm
  have hops := prngOpCerts_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0 B0 hB0 hB hSlot
  have hSendHk := prngSendHooksSOK_opCap moH (tcCap := j) (sendCap := j)
    (skCap := j * maxForwardJumps) (skPost := (j + 1) * maxForwardJumps) (epCap := 2 * q + 6)
    (CtxOK := GsOK M.fSort (2 * q + 6) j B0 (2 * j + 1)
      (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)))
    htStarFit htHF (by omega) (by omega) (Nat.mul_le_mul_right _ (Nat.le_succ j)) hops
  have hRecvHk := prngRecvHooksSOK_opCap moH (tcCap := j) (sendCap := j) (sendPost := j + 1)
    (skCap := j * maxForwardJumps) (epCap := 2 * q + 6) (idxCap := j) (maxAccCap := B0) (used := 2 * j)
    htStarFit (by omega) (Nat.le_succ j) le_rfl hops
  rw [hSkEq] at hRecvHk
  have hRecvOps := prngRecvOpSOK_opCap hℓ (2 * q + 6) B0 hops
  have hMain := implECDFShiftedPaperGen_sessOK (I := prngTargetIface ℓ Pt)
    (hw0 := pos_of_ge64 hw64) (enc := sEnc) (A := PrngA) (Wd := PrngW hw64 hw192 hfin)
    M (!authH) hk (q + 1) l (2 + Δcka) (qep_c + 1) maxForwardJumps tStar cfg mo.policy
    (RrOK := PrngRrOK ℓ n) (PsOK := PrngPsOK ℓ q) (BchOK := 0) (B_inj := 0)
    (Bstep := prngShiftedStepWork ℓ n q)
    hwf hwf1 hwf.fit2 hwf.fitL1 (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega))
    (hF _ (by omega)) htStarFit (fit_maxAccSkip_succ hw64 hq) le_rfl
    (fun _ hx => by cases Option.some.inj hx.symm; exact hF _ (by omega))
    (by omega) (by omega) (idx_succ_le_maxAcc hj)
    (fun _ _ _ m ct _ _ hm hct => ⟨hm, hct⟩) hSendHk hRecvHk hRecvOps
    (fun {Γ'} tE {P'} _ htNo htFit => modeCfgEC_injectFull_zero (I := prngTargetIface ℓ Pt)
      M mo htStarFit tE htNo (fun ρ hp hρ => (htFit ρ hp hρ).1))
    (fun {Γ'} tE {P'} htNo htFit => modeCfgEC_challOK_zero (I := prngTargetIface ℓ Pt)
      M mo htStarFit tE htNo htFit)
    (fun tE bE m0E m1E _ hbNo hm0No hm1No =>
      modeCfgEC_challMsg_props (I := prngTargetIface ℓ Pt) M mo (prngSendMsgOK ℓ) tE bE m0E m1E
        hbNo hm0No hm1No)
    (fun {Γ'} hE ctxE pE vpE {P'} hNo hPre => sessOK_conseq_env
      (prngRevealC_sessOK (hw0 := pos_of_ge64 hw64) (A := PrngA) (Wd := PrngW hw64 hw192 hfin)
        (idOf := idOf) (B0 := B0) (P := fun ρ => P' ρ ∧ EnvFitsW w sEnc ρ) (ctxE := ctxE) (pE := pE)
        (Qh := fun _ _ => True) (Qvp := fun _ vp => PrngVpInv j j (j * maxForwardJumps) vp)
        (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hE hNo.1
          (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.1) (fun _ _ _ => trivial))
        (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M vpE hNo.2.2.2
          (Q := fun _ vp => PrngVpInv j j (j * maxForwardJumps) vp)
          (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2) (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.1)))
      (fun _ _ _ _ ⟨hps, _⟩ => ⟨trivial, fun ps hEq =>
        let ⟨_, hvp, hsh⟩ := hps ps hEq; prngReveal_to_psOK hq hj hvp hsh⟩) le_rfl)
    (fun _ _ h => recvOutPost_imp_rr (I := prngTargetIface ℓ Pt) M hq h (PrngRrOK ℓ n) trivial
      (fun _ _ _ he hi hm => And.intro he (And.intro hi fun m h => (hm m h).2)))
    (by clear * -; dsimp only [prngShiftedBstartSend, prngShiftedStepWork]; omega)
    (by clear * -; dsimp only [prngShiftedBstartSend, prngShiftedStepWork]; omega)
    (by clear * - hj; dsimp only [prngShiftedBstartRecv, prngBeqMOpCap, prngShiftedStepWork]; omega)
    (by clear * - hj; dsimp only [prngShiftedBstartRecv, prngShiftedStepWork]; omega)
    (Nat.zero_le _)
    (by clear * - hj; dsimp only [prngShiftedBstartRecv, prngShiftedStepWork]; omega)
  dsimp only [R, redPRNGAuthDFShiftedPaperGenProg]
  refine hMain.conseq (fun ρ hp => ⟨hp.2.2, hp.1, trivial, ?_⟩) (fun _ y _ hy => ⟨?_, hy.2.1⟩) le_rfl
  · rw [hp.2.1]; rcases qVal with (((((_ | _) | _) | _) | _) | _) <;> exact hqPayload
  · rcases y with ⟨(((((_ | _) | _) | _) | _) | _), _⟩ <;> exact hy.1

-- Needed because compilePureAuxComp M R.init unfolds prngPureAuxBundle.opMacro AST (> 8000 depth).
set_option maxRecDepth 100000 in
/-- **`KitSessTriple` for `compilePureAuxRed … (redPRNGAuthDFShiftedPaperGenProg …)`**. -/
theorem prngShifted_kitSessTriple {Δcka qep_c l tStar xDI xDS xDF : ℕ} {authH : Bool}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40) (hΔ : Δcka ≤ 2)
    (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6)
    (hSlot : SlotH) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (PrngReI hw64) PrngA) (idOf : Party → IdentityKey)
    (hxDI : prngShiftedInitWork ≤ xDI) (hxDS : prngShiftedStepWork ℓ n q ≤ xDS) (hxDF : 0 ≤ xDF) :
    let B0 := B0_p; let M := PrngM idOf B0
    let R := redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l tStar authH
    KitSessTriple hw64 hw192 hfin (PrngQC hw64)
      (compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
      (PrngShiftedReach ℓ q Pt idOf) (outerDFQinOf Pt ℓ w n)
      (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      q xDI xDS xDF := by
  intro B0 M R
  have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  have hops := prngOpCerts_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0 B0 hB0 hB hSlot
  let moH : Mode := ⟨authH, some (l - 1), tStar⟩
  have htStarF : Fits w moH.tStar := by dsimp only [moH]; exact fits_of_lt64 hw64 (by omega)
  have htHF : Fits w moH.tH := by dsimp only [moH, Mode.tH, healEpoch]; exact fits_of_lt64 hw64 (by omega)
  have hInitEs := initPRNGEStateC_sessOK (hw0 := pos_of_ge64 hw64) (A := PrngA)
    (Wd := PrngW hw64 hw192 hfin) (idOf := idOf) (B0 := B0) moH htStarF htHF
    (RecOK := prngRecOK ℓ (2 * q + 6)) B0 hops.toPrngBaseCerts (Γ := [.unit]) (bE := .bool false)
    (P := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h) ((liftReE_bool _ false) <~T le_rfl)
  exact ckaDF_kitSessTriple_of (n := n) (q := q) hw64 hw192 hfin (PrngQC hw64) idOf
    M.opMacro M.sampMacro M.queryMacro R (PrngShiftedReach ℓ q Pt idOf)
    (fun y => GsOK (fSortCKA ℓ Pt) 0 0 B0 0 (PrngVpInv 0 0 0) (prngRecOK ℓ (2 * q + 6)) y.2.1)
    (fun j es => GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j)
      (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) es.1)
    (fun j y => PrngRawOutOK ℓ n q Pt y.1 ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B0 (2 * (j + 1))
        (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) y.2.1)
    (fun k st hk hR => prngShiftedReach_valFitsW hw64 hℓ hq hPt idOf k st hk hR)
    (by dsimp only [R, redPRNGAuthDFShiftedPaperGenProg, compilePureAuxComp]
        refine (liftReC_bind_ok (Bk := 0) hInitEs ?_) <~ (by norm_num : 28400006 + 0 ≤ 28400006)
        rw [liftReC_ret_eq]
        exact (liftReE_pair (liftReE_unit _) (liftReE_var _ .zero)).conseq (fun _ h => h)
          (fun ρ y hp hy => by rcases ρ with _ | ⟨_, _⟩; exact hy.2 ▸ hp.2) (Nat.zero_le 0))
    (fun _ hes _ => ⟨le_rfl, rfl, by
      dsimp only; rw [Nat.sub_self]; exact hes.mono (Nat.zero_le _) le_rfl le_rfl le_rfl (fun _ h => h)⟩)
    ((by dsimp only [prngShiftedInitWork]; omega : 560000 + 28400006 ≤ prngShiftedInitWork).trans hxDI)
    (fun _ _ _ _ ⟨_, haux, hGs⟩ => ⟨hGs, haux⟩)
    (fun j hj qt hqt => prngShifted_handle_core_sessOK (Δcka := Δcka) (qep_c := qep_c) (l := l)
      (tStar := tStar) (j := j) (authH := authH) hw64 hw192 hℓ hq hΔ hqep hl htStar hj hSlot hPt hfin
      idOf (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt)) (outerDFQinOf_imp_prngQueryPayloadOK qt hqt))
    (fun k hk qt r _ ⟨hOut, hGs'⟩ _ =>
      ⟨⟨Nat.le_of_lt hk, rfl, by dsimp only; rw [show q - k = q - (k + 1) + 1 by omega]; exact hGs'⟩,
        prngRawOutOK_imp_match_and_outBound hq hPt qt r hOut⟩) hxDS
    (fun _ _ => ckaDF_finish_true_of_core hw64 idOf M.opMacro M.sampMacro M.queryMacro R
      (fun _ hR => hR.2.1)
      (redPRNGShifted_finish_sessOK (hw0 := pos_of_ge64 hw64) (A := PrngA)
        (Wd := PrngW hw64 hw192 hfin) (idOf := idOf) (B0 := B0) (q + 1) B0 Δcka (qep_c + 1)
        maxForwardJumps l tStar authH (fits_of_lt64 hw64 (by norm_num))
        (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega))
        ⟨fits_of_lt64 hw64 (by omega), fits_of_lt64 hw64 (by omega)⟩) hxDF)

end ConcreteShiftedTriple

section Leaf55Exports

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ}

omit [Inhabited Pt] in
theorem prng_hfin_opCap (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    GsuppFiniteAll
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        (pos_of_ramWordWindow hWin))
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
  prng_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
    (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
    (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin))

private noncomputable def dfPkg_B_prng_shifted
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (d Δcka l t : ℕ) (authH : Bool) (ht : t ∈ Finset.Ico d (qep + 1 + 2)) (hΔ : Δcka ≤ 2) (hl : l ≤ t)
    (hEq : ∀ qep_c, d ≤ t →
      (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_prng
        (some (t - d)) t =
      compilePureAuxRed
        (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
        (redPRNGAuthDFShiftedPaperGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) Δcka (qep_c + 1)
          maxForwardJumps l t authH)) :
    DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng
        (some (t - d)) t) :=
  let hfin : GsuppFiniteAll _ _ := prng_hfin_opCap hWin hLaw
  dfSimPkg_shiftedCase_of_kitTriple C K idA idB Dh encPt encT decT lam (prngTargetIface ℓ Pt)
    hWin (outerDF_qMaxFit hWin hℓ hW) hfin
    (prngSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (fun r => r.B_prng (some (t - d)) t) d t ht
    (fun _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]) (fun _ => rfl)
    (fun qep_c _ _ => v1SessionRedsHaltedClamped_B_prng_redOps (Pt := Pt) (ℓ := ℓ)
      C K idA idB Dh encPt encT decT lam qep_c q (some (t - d)) t)
    (fun qep_c => compilePureAuxRed
      (prngPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
      (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
      (redPRNGAuthDFShiftedPaperGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) Δcka (qep_c + 1)
        maxForwardJumps l t authH)) hEq
    fun qep_c hqep _ hlt =>
      ⟨PrngShiftedReach ℓ q Pt (idsOf idA idB),
        prngShifted_kitSessTriple (Δcka := Δcka) (qep_c := qep_c) (l := l) (tStar := t) (authH := authH)
          hWin.1 hWin.2 hℓ (by omega) hΔ hqep (by omega) (by omega)
          (sessQueryMaxSlot_fits_headroom48 hWin hℓ hW) (ptLen_le_512_of_eq hPtF) hfin (idsOf idA idB)
          (prngShiftedInitWork_le_outerDFXI ℓ q) (prngShiftedStepWork_le_outerDFXS ℓ n q)
          (Nat.zero_le outerDFXF)⟩

/-- **`DFPkgPrng` for clamped `B_prng2`** at `(outerDFXI ℓ q, outerDFXS ℓ n q, outerDFXF)`. -/
noncomputable def dfPkg_B_prng2
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng
        (some (t - 2)) t) :=
  dfPkg_B_prng_shifted hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam 2 0 (t - 1) t
    false ht (by decide) (Nat.sub_le _ _) fun _ h2 => by
      have hc : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨h2, rfl⟩
      dsimp only [v1SessionRedsPaper,
        Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper.redPRNGAuthDFCasePaperAtomicProg]
      split_ifs; unfold Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic
      exact guardRed_pos hℓ _ _ _ _

/-- **`DFPkgPrng` for clamped `B_prng3`** at `(outerDFXI ℓ q, outerDFXS ℓ n q, outerDFXF)`. -/
noncomputable def dfPkg_B_prng3
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng
        (some (t - 3)) t) :=
  dfPkg_B_prng_shifted hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam 3 1 (t - 2) t
    true ht (by decide) (Nat.sub_le _ _) fun _ h3 => by
      have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
      have hc : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨h3, rfl⟩
      dsimp only [v1SessionRedsPaper,
        Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper.redPRNGAuthDFCasePaperAtomicProg]
      split_ifs; unfold Computational.Proofs.SessionCostedFig8.Bundles.compilePrngDFAtomic
      exact guardRed_pos hℓ _ _ _ _

end Leaf55Exports

end Computational.Proofs.WordRAM.Session.OuterDFPrngPkg
