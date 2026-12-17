/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in mkFig8ClampedSimPkg
public import Computational.Proofs.ReductionDsl.MacroLift  -- proof-setup: allow-public-import guardRed, mapCtx, mapTy appear in exported signatures
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle and compilePureAuxRed appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaToFig8Adapters, fSortCKA, fig8CkaOpsShallow, fig8RedsInst, fig8SrcQT, fig8SrcRT appear in exported signatures
public import Computational.Proofs.SessionCostedHalt  -- proof-setup: allow-public-import clampFig8CostedReds, dummyFig8CostedReds, dummyFig8SmRed appear in mkFig8ClampedSimPkg
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import RedOps appears in mkFig8ActiveSimPkg
public import Computational.Proofs.WordRAM.Session.Fig8AstOps  -- proof-setup: allow-public-import sessDynKit appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK  -- proof-setup: allow-public-import adaptQVal and adaptRVal appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers  -- proof-setup: allow-public-import CPS, CSMR, vrCostSum appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK  -- proof-setup: allow-public-import CM, EngineFits, Fig8CkaSig appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift  -- proof-setup: allow-public-import grpTag, optPtBitsLe, pureOpSite appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import fig8UnliftedOpB appears in mkFig8ActiveSimPkg
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8RMatch appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ProtoLen  -- proof-setup: allow-public-import optBytesLen appears in exported definitions
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fig8XI, fig8XS, fig8XF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimAssembler  -- proof-setup: allow-public-import fig8QinOf appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound and Fig8SimPkg appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import liftReC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessQueryMaxF8 and sessSendMaxF8 appear in exported definitions
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import FitsBytesHead and PrimQueryBnd appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap  -- proof-setup: allow-public-import sessOpByteCap appears in exported definitions
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks

/-!
# Shared Cross-Regime Fig8 Simulation Functors (`Session/Fig8RegimeSimCommon`)

**Not trusted.** Factors the duplicated cross-regime boilerplate shared across CKA
(`Fig8SimCkaInst`), PRNG (`Fig8RegimeSimPrng`), and FS (`Fig8RegimeSimFs`) into one
compact parameterized module:
* §1. Shared caps (`fig8Bmax`, `fig8RawCap`, `fig8MCap`, `fig8WLen`, `fig8MOutCap`),
  invariants, word-fit/headroom bridges, admissibility bounds, and `EngineFits`.
* §2. `fig8QinOf_valFitsW`, `adaptQVal_qenc_bounds`, and `< 2 ^ 192` Arm 0/1/2
  `Fig8ROutBound` + `fig8_adaptR_match_and_outBound`.
* §3. Generic `PrimQueryBnd` pure-op / `bytesEq` work bounds and `fsSend`/`fsRecv`
  pre/post adapters.
* §4. Game-polymorphic `mkFig8ActiveSimPkg` and `mkFig8ClampedSimPkg` functors.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun ckaHdrCtTy ckaPsTy ckaRrTy ckaSMQ ckaSMR)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (admissibleLastLeakGuesses isSomeE orE pGet)
open CryptoGames.SM.Construction (healEpoch)
open CryptoGames.SM.Engine (HooksC Policy cAfterCorrE cCorrAllowedE cEpMgmtE cGsEpoch
  cGsIdx cGsSt cGsTy cGsWin cRecTy cRecordE esAbort esG esH esMk esTy vSendC vpTblTy)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8G sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr IdKey Iface Ops Sig Ty atomicFig8Ops atomicPureOps
  atomicSessionOps atomicSig ckaStOfV fig8SmCodec fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT
  lctOfV lctT lpubOfV)

namespace Computational.Proofs.WordRAM.Session.Fig8RegimeSimCommon

open Computational.Proofs.ReductionDsl.MacroLift (guardRed mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro ckaToFig8Adapters fSortCKA
  fig8CkaOpsShallow fig8RedsInst fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds dummyFig8CostedReds
  dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bv8_list_len
  encode_option_none_len encode_option_some_len encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (adaptQVal adaptRVal
  ckaCompilePureAuxRed_finish_sessOK ckaCompilePureAuxRed_handle_sessOK
  ckaCompilePureAuxRed_init_sessOK fig8AdaptR_match_and_outBound fig8ROutBound_arm0_of_le
  fig8ROutBound_arm1_rejected)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (CES CPS CRR CSMQ CSMR CVP EsInv
  FsSendSpec ImplOutP InvMono StartSendSpec VpInv cpaMB_bind₀ cpaMB_bool₀ cpaMB_caseOpt₀
  cpaMB_caseSum₀ cpaMB_ite_u₀ cpaMB_let₀ cpaMB_noOp_eq₀ cpaMB_noOp₀ cpaMB_not₀ cpaMB_orE₀
  cpaMB_pair₀ cpaMB_ret₀ esMk_sessOK exposeGoalP vSendC_sessOK vrCostSum)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (CGs CHdrCt CM CgsInv EngineFits
  Fig8CkaSig RecInv cAfterCorrE_sessOK cCorrAllowedE_sessOK cEpMgmtE_sessOK cRecordE_sessOK cpaC
  cpaE exprFitsW_pGet_eval fits_small_of_hw64 mkCkaBundle)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (grpTag optPtBitsLe pureOpSite)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (Fig8SimPkg.of_sessOK
  dummyFig8SmRed_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8SmRTSer_bits_arm1)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (clamped_fig8_cases)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8XF fig8XI fig8XS fig8_hQMaxFit)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg
  fig8_valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8QueryFit sessQueryMaxF8
  sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_ckaStOfV_len_le
  encode_fsRecvStOfV_len_le encode_fsSendStOfV_len_eq encode_lctOfV_len_eq encode_lpubOfV_len_eq
  encode_nat_len_le_of_lt_pow encode_optRecv_list_len_eq encode_opt_pt_len_le
  fig8SmRTSer_bits_arm0_some_le_of_lct fig8SmRTSer_bits_arm2_some_eq fig8SplitIn_sessOK_sessDynKit)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimQueryBnd
  bytesEq_work_le ckaInitAExpr_ok ckaRecvExpr_ok ckaSendExpr_ok eqPtExpr_ok fitsBytesHead_io
  lamIExpr_ok prngUpExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (fitsBytesHead_of_ramWidthOK
  sessOpByteCap sessOpByteCap_eq)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)

/-! ## §1. Shared Caps, Invariants, Word-Fit Headroom, & `EngineFits` -/

public section

/-- Enrich any `SessOK` postcondition with `ValFitsW w enc t y`. -/
theorem sessOK_withValFitsW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Wd : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SessOK w enc A Wd P cm Q B) :
    SessOK w enc A Wd P cm (fun ρ y => Q ρ y ∧ ValFitsW w enc t y) B where
  fits := h.fits
  post ρ hp hρ y hy := ⟨h.post ρ hp hρ y hy, compFitsW_val w enc A cm ρ hρ (h.fits ρ hp hρ) y hy⟩
  dyn := h.dyn

@[expose] def fig8Bmax (q : ℕ) : ℕ := (q + 1) * (maxForwardJumps + 1)
@[expose] def fig8RawCap (ℓ : ℕ) : ℕ := (18 * ℓ + 2 ^ 14) / 9
@[expose] def fig8MCap (ℓ : ℕ) : ℕ := sessSendMaxF8 ℓ / 9
@[expose] def fig8WLen (ℓ n : ℕ) : ℕ := sessQueryMaxF8 ℓ n / 9
@[expose] def fig8MOutCap (ℓ n : ℕ) : ℕ := fig8WLen ℓ n + 8

@[expose] def fig8RsvCost {ℓ : ℕ} {Pt : Type}
    (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) : ℕ := rs.2.2.length

@[expose] def fig8SsvOK {ℓ : ℕ} {Pt : Type} (k : ℕ)
    (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) : Prop := ss.2 ≤ k

@[expose] def fig8RsvOK {ℓ : ℕ} {Pt : Type} (k : ℕ)
    (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  rs.2.1 ≤ k * (maxForwardJumps + 1)

@[expose] def fig8CtOK {ℓ : ℕ} {Pt : Type}
    (c : (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop := c.2.1.1.length ≤ fig8RawCap ℓ

@[expose] def fig8MsgOK {ℓ : ℕ} {Pt : Type} (m : CM ℓ Pt) : Prop :=
  m.1.2.1.length ≤ fig8MCap ℓ ∧ optBytesLen m.1.2.2.2 ≤ fig8MCap ℓ

@[expose] def fig8RrMsgOK {Pt : Type} (q ℓ n : ℕ) (im : ℕ × CM ℓ Pt) : Prop :=
  im.1 ≤ fig8Bmax q ∧ im.2.1.2.1.length + optBytesLen im.2.1.2.2.2 ≤ fig8MOutCap ℓ n

@[expose] def fig8PsOK {ℓ : ℕ} {Pt : Type} (q : ℕ) (st : CPS ℓ Pt) : Prop :=
  st.2.2.2.2.2.2 ≤ q ∧
  (∀ j, st.2.2.2.2.2.2 < j → st.2.2.2.1 j = none) ∧
  vrCostSum fig8RsvCost st.2.2.2.2.2.2 st.2.2.2.1 ≤ (q + 2) * 50000

@[expose] def fig8HandleOutOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (q n : ℕ)
    (r : CSMR ℓ Pt) : Prop :=
  (∀ hc, r = .inl (.inl (.inl (.inl (some hc)))) →
    hc.1.1 ≤ q ∧ optPtBitsLe 512 hc.1.2 ∧ fig8CtOK hc.2) ∧
  (∀ hc, r = .inl (.inl (.inl (.inr (some hc)))) →
    hc.1.1 ≤ q ∧ optPtBitsLe 512 hc.1.2 ∧ fig8CtOK hc.2) ∧
  (∀ rr t' i' mo', r = .inl (.inl (.inr (some rr))) → rr = .inr (t', i', mo') →
    t' ≤ q ∧ i' ≤ fig8Bmax q ∧ (∀ m', mo' = some m' → fig8RrMsgOK q ℓ n (i', m'))) ∧
  (∀ rr t' i' mo', r = .inl (.inr (some rr)) → rr = .inr (t', i', mo') →
    t' ≤ q ∧ i' ≤ fig8Bmax q ∧ (∀ m', mo' = some m' → fig8RrMsgOK q ℓ n (i', m'))) ∧
  (∀ st, r = .inr (some st) → fig8PsOK q st)

theorem fig8HandleOutOK_of_lt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {q n k : ℕ} (hk : k < q)
    {r : CSMR ℓ Pt}
    (h1 : ∀ hc, r = .inl (.inl (.inl (.inl (some hc)))) →
      hc.1.1 ≤ k + 1 ∧ optPtBitsLe 512 hc.1.2 ∧ fig8CtOK hc.2)
    (h2 : ∀ hc, r = .inl (.inl (.inl (.inr (some hc)))) →
      hc.1.1 ≤ k + 1 ∧ optPtBitsLe 512 hc.1.2 ∧ fig8CtOK hc.2)
    (h3 : ∀ rr t' i' mo', r = .inl (.inl (.inr (some rr))) → rr = .inr (t', i', mo') →
      t' ≤ k + 1 ∧ i' ≤ fig8Bmax q ∧ (∀ m', mo' = some m' → fig8RrMsgOK q ℓ n (i', m')))
    (h4 : ∀ rr t' i' mo', r = .inl (.inr (some rr)) → rr = .inr (t', i', mo') →
      t' ≤ k + 1 ∧ i' ≤ fig8Bmax q ∧ (∀ m', mo' = some m' → fig8RrMsgOK q ℓ n (i', m')))
    (h5 : ∀ st, r = .inr (some st) → fig8PsOK q st) :
    fig8HandleOutOK q n r :=
  ⟨fun hc h => ⟨le_trans (h1 hc h).1 hk, (h1 hc h).2⟩,
   fun hc h => ⟨le_trans (h2 hc h).1 hk, (h2 hc h).2⟩,
   fun rr t' i' mo' h hr => ⟨le_trans (h3 rr t' i' mo' h hr).1 hk, (h3 rr t' i' mo' h hr).2⟩,
   fun rr t' i' mo' h hr => ⟨le_trans (h4 rr t' i' mo' h hr).1 hk, (h4 rr t' i' mo' h hr).2⟩,
   h5⟩

theorem fig8Bmax_eq (q : ℕ) : fig8Bmax q = (q + 1) * 25001 := rfl
theorem q_le_fig8Bmax (q : ℕ) : q ≤ fig8Bmax q := by rw [fig8Bmax_eq]; omega
theorem fig8RawCap_eq (ℓ : ℕ) : fig8RawCap ℓ = 2 * ℓ + 1820 := by dsimp only [fig8RawCap]; omega
theorem fig8RawCap_eq_sessOpByteCap (ℓ : ℕ) : fig8RawCap ℓ = sessOpByteCap ℓ := rfl

theorem fig8RrMsgOK_split {Pt : Type} {q ℓ n : ℕ} (idx : ℕ) (mOut : CM ℓ Pt)
    (h : fig8RrMsgOK q ℓ n (idx, mOut)) :
    idx ≤ fig8Bmax q ∧ mOut.1.2.1.length ≤ fig8MOutCap ℓ n ∧
      optBytesLen mOut.1.2.2.2 ≤ fig8MOutCap ℓ n :=
  ⟨h.1, le_trans (Nat.le_add_right _ _) h.2, le_trans (Nat.le_add_left _ _) h.2⟩

theorem optPtBitsLe_of_hPt {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (o : Option Pt) : optPtBitsLe 512 o := by
  cases o with | none => trivial | some p => exact hPt p

theorem fits_of_le_pow50_q {ℓ w n qep q X : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hX : X ≤ 2 ^ 50 * (q + 2)) : Fits w X := by
  have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW; unfold Fits at hHead ⊢; omega

theorem fits_fig8Bmax_head {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (fig8Bmax q + 2 * maxForwardJumps + 100) := by
  show fig8Bmax q + 2 * maxForwardJumps + 100 < 2 ^ w
  rw [fig8Bmax_eq]; dsimp only [maxForwardJumps]
  by_cases hsmall : q + 2 < 2 ^ 24
  · exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) hWin.1)
  · have h := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
    have hbig : 2 ^ 24 ≤ q + 2 := Nat.le_of_not_lt hsmall
    have h1 : (q + 2) * 2 ^ 24 ≤ (q + 2) * (q + 2) := Nat.mul_le_mul_left (q + 2) hbig
    have h2 : (q + 1) * 25001 + 2 * 25000 + 100 < 2 ^ 48 * (q + 2) ^ 2 := by nlinarith
    exact lt_trans h2 (lt_of_le_of_lt (by omega : 2 ^ 48 * (q + 2) ^ 2 ≤
      2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1)) h)

theorem admissible_some_le {Δ N l : ℕ} (h : some l ∈ admissibleLastLeakGuesses Δ N) :
    l + Δ ≤ N + 1 := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
    reduceCtorEq, Option.some.injEq, false_or] at h
  rcases h with ⟨_, _, rfl⟩; omega

theorem healEpoch_le_of_admissible {b : ℕ} {tL : Option ℕ}
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) b) : healEpoch tL ≤ b + 3 := by
  dsimp only [admissibleLastLeakGuesses] at htL
  rcases Finset.mem_insert.mp htL with rfl | hmem
  · dsimp only [healEpoch]; omega
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hmem
    have hlt : l < b + 1 - (2 + 1) := Finset.mem_range.mp hl
    dsimp only [healEpoch]; omega

theorem opt_tL_le_of_admissible {Δ b : ℕ} (hΔ : 1 ≤ Δ) {tL : Option ℕ}
    (htL : tL ∈ admissibleLastLeakGuesses Δ b) : ∀ l, tL = some l → l < b := by
  intro l hl; subst hl
  dsimp only [admissibleLastLeakGuesses] at htL
  rcases Finset.mem_insert.mp htL with hnone | hmem
  · cases hnone
  · obtain ⟨l', hl', heq⟩ := Finset.mem_image.mp hmem
    cases heq; have hlt : l < b + 1 - Δ := Finset.mem_range.mp hl'; omega

theorem engineFits_of_ramWidthOK {ℓ w n qep q qep' k : ℕ} {π : Policy}
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep' : qep' ≤ q + 5) (hk : k ≤ q)
    (htStar : π.tStar ≤ qep' + 2) (htL : ∀ l, π.tL = some l → l ≤ qep' + 2) :
    EngineFits w (q + 1) 3 qep' k maxForwardJumps (fig8Bmax q) π := by
  have hB := fits_fig8Bmax_head hWin hW; have hB_eq := fig8Bmax_eq q
  have hmfj : maxForwardJumps = 25000 := rfl
  exact
    { hw64 := hWin.1, hL := lt_of_le_of_lt (by omega) hB, hk := lt_of_le_of_lt (by omega) hB
      hEpΔ := lt_of_le_of_lt (by omega) hB, hMaxAcc := lt_of_le_of_lt (by omega) hB
      htStar := lt_of_le_of_lt (by omega) hB
      htL := fun l hl => lt_of_le_of_lt (by have := htL l hl; omega) hB }

/-- Unified `Fits` & `FitsBytesHead` IO bundle shared by CKA and PRNG simulation regimes. -/
theorem fits_fig8_io_bundle {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let B0 := fig8Bmax q; let wLen := fig8WLen ℓ n
    let rawCap := fig8RawCap ℓ; let mCap := fig8MCap ℓ; let mOutCap := fig8MOutCap ℓ n
    Fits w B0 ∧ Fits w (B0 + maxForwardJumps) ∧
    FitsBytesHead w ℓ (max (rawCap + mCap + mCap) rawCap) ∧
    FitsBytesHead w ℓ (2 * wLen + 80) ∧
    Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)) ∧
    Fits w (opFitsK * w * (1 + 2 * (ℓ / 32 + 1) + 2)) ∧
    Fits w (opFitsK * w * (1 + ((mOutCap + 31) / 32 + 1) + ((mCap + 31) / 32 + 1) + 2)) := by
  have hB := fits_fig8Bmax_head hWin hW; have hraw := fig8RawCap_eq ℓ
  have hmcap : fig8MCap ℓ ≤ 4 * ℓ + 116509 := by dsimp only [fig8MCap, sessSendMaxF8]; omega
  refine ⟨lt_of_le_of_lt (by omega) hB, lt_of_le_of_lt (by omega) hB,
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by omega),
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [fig8WLen, sessQueryMaxF8]; omega),
    fitsBytesHead_io (fitsBytesHead_of_ramWidthOK hWin hℓ hW (byteCap := fig8RawCap ℓ + fig8WLen ℓ n)
      (by dsimp only [fig8WLen, sessQueryMaxF8]; omega)) (by omega),
    fitsBytesHead_io (fitsBytesHead_of_ramWidthOK hWin hℓ hW (byteCap := 0) (by omega)) (by omega),
    fitsBytesHead_io (fitsBytesHead_of_ramWidthOK hWin hℓ hW (byteCap := fig8WLen ℓ n + fig8MCap ℓ)
      (by dsimp only [fig8WLen, sessQueryMaxF8]; omega)) (by dsimp only [fig8MOutCap]; omega)⟩

/-! ## §2. `fig8QinOf` Word-Fit, `adaptQVal` Bounds, & Arm 0/1/2 `Fig8ROutBound` -/

theorem fig8QinOf_valFitsW {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∀ t, fig8QinOf Pt ℓ w n t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) := by
  intro t ht; obtain ⟨hnf, hlen⟩ := fig8QinOf_hQin t ht
  exact fig8_valFitsW_qenc_of_natFieldsFit_and_fits t hnf
    (lt_of_le_of_lt hlen (fig8_hQMaxFit hWin hℓ hW))

theorem adaptQVal_qenc_bounds {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    match adaptQVal ((fig8SmCodec ℓ Pt).qenc t) with
    | .inl (.inl (.inl (.inl x))) => fig8MsgOK x.2.1 ∧ True
    | .inl (.inl (.inl (.inr x))) => fig8MsgOK x.2.1 ∧ fig8MsgOK x.2.2.1 ∧ True
    | .inl (.inl (.inr x)) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fig8WLen ℓ n
    | .inl (.inr x) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fig8WLen ℓ n
    | .inr _ => True := by
  have hfit := ht.2
  have hMsgLen : ∀ (m : LibsignalMsgPublicPart × Plain ℓ),
      9 * (m.1.pqmsg.length + optBytesLen m.1.addrs) ≤ (BitCodec.encode m).length := by
    rintro ⟨⟨pn, pq, salt, ad?⟩, pl⟩
    change 9 * (pq.length + optBytesLen ad?) ≤
      ((BitCodec.encode pn ++ (BitCodec.encode pq ++
        (BitCodec.encode salt ++ BitCodec.encode ad?))) ++ BitCodec.encode pl).length
    simp only [List.length_append, encode_bv8_list_len]
    cases ad? <;> simp only [encode_option_none_len, encode_option_some_len,
      encode_bv8_list_len, optBytesLen] <;> omega
  rcases t with (((⟨p, ⟨⟨pn, pq, salt, ad?⟩, pl⟩, r⟩ |
    ⟨p, ⟨⟨pn0, pq0, salt0, ad0?⟩, pl0⟩, ⟨⟨pn1, pq1, salt1, ad1?⟩, pl1⟩, r⟩) |
    ⟨p, hdr, ct⟩) | ⟨p, hdr, ct⟩) | p
  · dsimp only [fig8QueryFit] at hfit; have hm := hMsgLen (⟨pn, pq, salt, ad?⟩, pl)
    have henc : (BitCodec.encode ((⟨pn, pq, salt, ad?⟩, pl) : LibsignalMsgPublicPart × Plain ℓ)).length ≤
        sessSendMaxF8 ℓ := by
      change (false :: false :: false :: false :: (BitCodec.encode p ++
        (BitCodec.encode ((⟨pn, pq, salt, ad?⟩, pl) : LibsignalMsgPublicPart × Plain ℓ) ++
          BitCodec.encode r))).length ≤ _ at hfit
      simp only [List.length_cons, List.length_append] at hfit; omega
    have : pq.length + optBytesLen ad? ≤ fig8MCap ℓ := by dsimp only [fig8MCap] at hm ⊢; omega
    change (pq.length ≤ fig8MCap ℓ ∧ optBytesLen ad? ≤ fig8MCap ℓ) ∧ True
    exact ⟨⟨by omega, by omega⟩, trivial⟩
  · dsimp only [fig8QueryFit] at hfit
    have hm0 := hMsgLen (⟨pn0, pq0, salt0, ad0?⟩, pl0); have hm1 := hMsgLen (⟨pn1, pq1, salt1, ad1?⟩, pl1)
    have henc : (BitCodec.encode ((⟨pn0, pq0, salt0, ad0?⟩, pl0) : LibsignalMsgPublicPart × Plain ℓ)).length +
        (BitCodec.encode ((⟨pn1, pq1, salt1, ad1?⟩, pl1) : LibsignalMsgPublicPart × Plain ℓ)).length ≤
        sessSendMaxF8 ℓ := by
      change (false :: false :: false :: true :: (BitCodec.encode p ++
        (BitCodec.encode ((⟨pn0, pq0, salt0, ad0?⟩, pl0) : LibsignalMsgPublicPart × Plain ℓ) ++
          (BitCodec.encode ((⟨pn1, pq1, salt1, ad1?⟩, pl1) : LibsignalMsgPublicPart × Plain ℓ) ++
            BitCodec.encode r)))).length ≤ _ at hfit
      simp only [List.length_cons, List.length_append] at hfit; omega
    have : pq0.length + optBytesLen ad0? ≤ fig8MCap ℓ := by dsimp only [fig8MCap] at hm0 ⊢; omega
    have : pq1.length + optBytesLen ad1? ≤ fig8MCap ℓ := by dsimp only [fig8MCap] at hm1 ⊢; omega
    change (pq0.length ≤ fig8MCap ℓ ∧ optBytesLen ad0? ≤ fig8MCap ℓ) ∧
      (pq1.length ≤ fig8MCap ℓ ∧ optBytesLen ad1? ≤ fig8MCap ℓ) ∧ True
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · dsimp only [fig8QueryFit] at hfit; rcases ct with ⟨idx, ⟨ser, tag⟩, salt⟩
    have henc : (false :: false :: true :: (BitCodec.encode p ++ (BitCodec.encode hdr ++
        (BitCodec.encode idx ++ ((BitCodec.encode ser ++ BitCodec.encode tag) ++
          BitCodec.encode salt))))).length ≤ sessQueryMaxF8 ℓ n := hfit
    simp only [List.length_cons, List.length_append, encode_bv8_list_len] at henc
    exact ⟨optPtBitsLe_of_hPt hPt hdr.2, by
      dsimp only [ReductionDsl.fig8CtV, ReductionDsl.lctV, ReductionDsl.wireSaltCtV, fig8WLen]; omega⟩
  · dsimp only [fig8QueryFit] at hfit; rcases ct with ⟨idx, ⟨ser, tag⟩, salt⟩
    have henc : (false :: true :: (BitCodec.encode p ++ (BitCodec.encode hdr ++
        (BitCodec.encode idx ++ ((BitCodec.encode ser ++ BitCodec.encode tag) ++
          BitCodec.encode salt))))).length ≤ sessQueryMaxF8 ℓ n := hfit
    simp only [List.length_cons, List.length_append, encode_bv8_list_len] at henc
    exact ⟨optPtBitsLe_of_hPt hPt hdr.2, by
      dsimp only [ReductionDsl.fig8CtV, ReductionDsl.lctV, ReductionDsl.wireSaltCtV, fig8WLen]; omega⟩
  · exact trivial

end

private theorem fig8ROutBound_arm0_lt192 {ℓ w n q ep : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t? : Option Pt) (lc : (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (hep : ep < 2 ^ 192) (hi : lc.1 < 2 ^ 192) (hlen : lc.2.1.1.length ≤ fig8RawCap ℓ) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some ((ep, t?), lc))) := by
  rcases lc with ⟨i, ⟨ct, tag⟩, salt⟩; dsimp only at hi hlen; apply fig8ROutBound_arm0_of_le
  have hlc : (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (i, ((ct, tag), salt)))).length ≤
      9 * fig8RawCap ℓ + 710 := by
    rw [encode_lctOfV_len_eq]; have := encode_nat_len_le_of_lt_pow hi; omega
  have h0 := fig8SmRTSer_bits_arm0_some_le_of_lct (ℓ := ℓ) (Pt := Pt) w t? hep hPt hlc
  rw [fig8RawCap_eq ℓ] at h0; have h26 : (2 ^ 26 : ℕ) = 67108864 := rfl; exact h0.trans (by omega)

private theorem fig8ROutBound_arm1_accepted_lt192 {ℓ w n q ep i : ℕ} {Pt : Type} [BitCodec Pt]
    (mo' : Option (CM ℓ Pt)) (hep : ep < 2 ^ 192) (hi : i < 2 ^ 192)
    (hm : ∀ m', mo' = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ fig8MOutCap ℓ n) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inr (ep, (i, mo')))))) := by
  dsimp only [Fig8ROutBound]; rw [fig8SmRTSer_bits_arm1]
  have hepL := encode_nat_len_le_of_lt_pow hep; have hiL := encode_nat_len_le_of_lt_pow hi
  cases mo' with
  | none =>
      change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode i ++ [false]))).length ≤ _
      rw [List.length_cons, List.length_cons, List.length_append, List.length_append,
        List.length_singleton]
      have : 2 + (388 + (388 + 1)) ≤ 2 ^ 26 := by decide
      omega
  | some m' =>
      rcases m' with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
      have hsum : pq.length + optBytesLen ad? ≤ fig8WLen ℓ n + 8 := hm _ rfl
      change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode i ++
          (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (salt, ad?)))) ++
            BitCodec.encode pl))))).length ≤ _
      rw [List.length_cons, List.length_cons, List.length_append, List.length_append,
        List.length_cons, List.length_append, encode_lpubOfV_len_eq, encode_plain_len]
      have h9w : 9 * fig8WLen ℓ n ≤ 2 * n + 36 * ℓ + 2 ^ 22 := by dsimp only [fig8WLen, sessQueryMaxF8]; omega
      have hc : 2 ^ 22 + 9 * 8 + 1500 ≤ 2 ^ 26 := by decide
      cases ad? <;> (dsimp only [optBytesLen] at hsum ⊢; omega)

private theorem fig8ROutBound_arm2_lt192 {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    {p : Bool} {rk : BitVec 256}
    {vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote}
    {vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {γv : (ReductionDsl.ckaStT (ℓ := ℓ) (Pt := Pt)).denote} {cur? : Option Pt} {tc : ℕ}
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hvs : ∀ ss, vs? = some ss → ss.2 < 2 ^ 192)
    (htcBound : tc ≤ 2 * q + 4) (htc192 : tc < 2 ^ 192)
    (hNat : ∀ k ≤ tc, ∀ rck ri sk, vrTbl k = some (rck, (ri, sk)) →
      ri < 2 ^ 192 ∧ ∀ e ∈ sk, e.1 < 2 ^ 192)
    (hSkSum : vrCostSum fig8RsvCost tc vrTbl ≤ (q + 2) * 50000) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (.inr (.inr (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))))) := by
  dsimp only [Fig8ROutBound]; rw [fig8SmRTSer_bits_arm2_some_eq]
  have hvsLen : (BitCodec.encode (vs?.map fsSendStOfV)).length ≤ 645 := by
    cases vs? with
    | none => rw [Option.map_none, encode_option_none_len]; omega
    | some ss =>
        rcases ss with ⟨ck, idx⟩
        rw [Option.map_some, encode_option_some_len, encode_fsSendStOfV_len_eq]
        have := encode_nat_len_le_of_lt_pow (show idx < 2 ^ 192 from hvs (ck, idx) rfl); omega
  have hcka : (BitCodec.encode (ckaStOfV γv)).length ≤ 513 :=
    (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by decide)
  have hcur : (BitCodec.encode cur?).length ≤ 513 := encode_opt_pt_len_le hPt cur?
  have htcLen := encode_nat_len_le_of_lt_pow htc192
  have hvr : (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map
      (Option.map fsRecvStOfV))).length ≤
      1 + 647 * (tc + 1) + 645 * vrCostSum fig8RsvCost tc vrTbl := by
    rw [encode_optRecv_list_len_eq]
    have haux : ∀ ks : List ℕ, (∀ k ∈ ks, k ≤ tc) →
        (((ks.map vrTbl).map (Option.map fsRecvStOfV)).map
            fun o => 1 + (BitCodec.encode o).length).sum ≤
          647 * ks.length +
            645 * (ks.map fun k => match vrTbl k with | none => 0 | some rs => rs.2.2.length).sum := by
      intro ks hks; induction ks with
      | nil => simp
      | cons k tl ih =>
          have htl := ih (fun x hx => hks x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          cases hk : vrTbl k with
          | none => simp only [Option.map_none]; rw [encode_option_none_len]; omega
          | some rs =>
              rcases rs with ⟨rck, ri, sk⟩; simp only [Option.map_some]; rw [encode_option_some_len]
              obtain ⟨hri, hsk⟩ := hNat k (hks k List.mem_cons_self) rck ri sk hk
              have hrec := encode_fsRecvStOfV_len_le (ℓ := ℓ) (Pt := Pt) rck ri sk hri hsk; omega
    have h := haux (List.range (tc + 1)) (fun k hk => by rw [List.mem_range] at hk; omega)
    have hEq : ((List.range (tc + 1)).map
        fun k => match vrTbl k with | none => 0 | some rs => rs.2.2.length).sum =
        vrCostSum fig8RsvCost tc vrTbl := by
      dsimp only [vrCostSum, fig8RsvCost]; congr 1; refine List.map_congr_left fun k _ => ?_
      cases vrTbl k <;> rfl
    rw [List.length_range, hEq] at h; omega
  have h1 : 647 * (tc + 1) ≤ 647 * (2 * q + 5) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 645 * vrCostSum fig8RsvCost tc vrTbl ≤ 645 * ((q + 2) * 50000) :=
    Nat.mul_le_mul_left _ hSkSum
  have hc : 647 * 2 + 645 * 50000 ≤ 2 ^ 28 := by decide
  have hc0 : 1 + 1 + 256 + 645 + (1 + 647 * 5 + 645 * 100000) + 513 + 513 + 388 ≤ 2 ^ 28 * 2 := by
    decide
  omega

public section

theorem fig8_adaptR_match_and_outBound {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8G Pt ℓ).Domain) (r : CSMR ℓ Pt)
    (hOut : fig8HandleOutOK q n r) (hVal : ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) r) :
    Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) := by
  have hpow : (2 : ℕ) ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  refine fig8AdaptR_match_and_outBound t r ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨ep, t?⟩, lc⟩ rfl
    exact fig8ROutBound_arm0_lt192 hPt t? lc
      (lt_of_lt_of_le hVal.1.1 hpow) (lt_of_lt_of_le hVal.2.1 hpow) (hOut.1 _ rfl).2.2
  · rintro ⟨⟨ep, t?⟩, lc⟩ rfl
    exact fig8ROutBound_arm0_lt192 hPt t? lc
      (lt_of_lt_of_le hVal.1.1 hpow) (lt_of_lt_of_le hVal.2.1 hpow) (hOut.2.1 _ rfl).2.2
  · rintro (_ | ⟨ep, i, mo'⟩) rfl
    · exact fig8ROutBound_arm1_rejected w n q
    · exact fig8ROutBound_arm1_accepted_lt192 mo'
        (lt_of_lt_of_le hVal.1 hpow) (lt_of_lt_of_le hVal.2.1 hpow)
        fun m' hm' => ((hOut.2.2.1 _ ep i mo' rfl rfl).2.2 m' hm').2
  · rintro (_ | ⟨ep, i, mo'⟩) rfl
    · exact fig8ROutBound_arm1_rejected w n q
    · exact fig8ROutBound_arm1_accepted_lt192 mo'
        (lt_of_lt_of_le hVal.1 hpow) (lt_of_lt_of_le hVal.2.1 hpow)
        fun m' hm' => ((hOut.2.2.2.1 _ ep i mo' rfl rfl).2.2 m' hm').2
  · rintro ⟨p, rk, vs?, vrTbl, γv, cur?, (tc : ℕ)⟩ rfl
    obtain ⟨htcQ, hvrNone, hSkSum⟩ := hOut.2.2.2.2 _ rfl
    change tc ≤ q at htcQ; dsimp only at hvrNone hSkSum
    have htcFit : Fits w tc := hVal.2.2.2.2.2.2
    refine ⟨hvrNone, fig8ROutBound_arm2_lt192 hPt ?_ (by omega) (lt_of_lt_of_le htcFit hpow) ?_ hSkSum⟩
    · intro ss hss; have hv : ValFitsW w (aEnc ℓ Pt) (.opt fsSendStT) vs? := hVal.2.2.1
      rw [hss] at hv; exact lt_of_lt_of_le hv.2 hpow
    · intro k hk rck (ri : ℕ) sk hvr
      have hv : ValFitsW w (aEnc ℓ Pt) (.opt fsRecvStT) (vrTbl k) :=
        hVal.2.2.2.1 k (lt_of_le_of_lt hk htcFit)
      rw [hvr] at hv
      exact ⟨lt_of_lt_of_le hv.2.1 hpow, fun e he => lt_of_lt_of_le (hv.2.2.2 e he).1 hpow⟩

/-! ## §3. Generic `PrimQueryBnd` Pure-Op / CKA-Op Bounds & `fsSend`/`fsRecv` Pre/Post Adapters -/

section PrimOpBnds

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

theorem pureOp_lit_bounds_of_primQB (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) :
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ 50000 ∧
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ 10000 ∧
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ 10000 ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ 10000) ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ 10000) ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ 10000) ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) p ≤ 130 * ℓ + 10000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (qb.ok_pure (.bytesLit 32 []) ()).trans (by
      rw [show (atomicPureOps ℓ Pt).cost (.bytesLit 32 []) = 32 from rfl,
        show compSz (ℓ := ℓ) (Pt := Pt) w (.bytesLit 32 []) () = 2 from by
          simp only [compSz, Ops.ioW, ReductionDsl.AtomicPureOp.eval, Ty.io,
            ReductionDsl.AtomicSort.io, List.length_nil]]
      clear! qb; omega)
  · exact (qb.ok_pure (.u64Lit 0#64) ()).trans (by clear! qb; change 1377 * 2 + 1377 * 2 ≤ 10000; omega)
  · exact (qb.ok_pure (.bv256Lit 0#256) ()).trans (by clear! qb; change 1377 * 2 + 1377 * 2 ≤ 10000; omega)
  · intro p; exact (qb.ok_pure .u32Eq p).trans (by clear! qb; change 1377 * 1 + 1377 * 4 ≤ 10000; omega)
  · intro p; exact (qb.ok_pure .u64Eq p).trans (by clear! qb; change 1377 * 2 + 1377 * 4 ≤ 10000; omega)
  · intro p; exact (qb.ok_pure .bv256Eq p).trans (by clear! qb; change 1377 * 2 + 1377 * 4 ≤ 10000; omega)
  · intro p; exact (qb.ok_pure .plainEq p).trans (by
      clear! qb; change 1377 * (ℓ / 32 + 2) + 1377 * ((1 + (ℓ / 32 + 1) + (ℓ / 32 + 1)) + 1) ≤ 130 * ℓ + 10000; omega)

theorem bytesEq_ser_le_of_primQB (hw64 : 64 ≤ w)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (x y : List (BitVec 8)) (hx : x.length ≤ fig8RawCap ℓ) :
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ 44 * ℓ + 130000 := by
  have hb := bytesEq_work_le qb x y
  have hdiv : min x.length y.length / w ≤ fig8RawCap ℓ / 64 :=
    (Nat.div_le_div_right ((Nat.min_le_left _ _).trans hx)).trans (Nat.div_le_div_left hw64 (by decide))
  have hraw := fig8RawCap_eq ℓ; exact hb.trans (by omega)

theorem bytesEq_msg_le_of_primQB (hw64 : 64 ≤ w)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (x y : List (BitVec 8)) (hy : y.length ≤ fig8MCap ℓ) :
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ 87 * ℓ + 2600000 := by
  have hb := bytesEq_work_le qb x y
  have hdiv : min x.length y.length / w ≤ fig8MCap ℓ / 64 :=
    (Nat.div_le_div_right ((Nat.min_le_right _ _).trans hy)).trans (Nat.div_le_div_left hw64 (by decide))
  have hmcap : fig8MCap ℓ ≤ 4 * ℓ + 116509 := by dsimp only [fig8MCap, sessSendMaxF8]; omega
  exact hb.trans (by omega)

theorem ckaNonFsOps_ok_of_primQB {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (hCap : qb.qPtBase = 3089048 + w ∧ qb.qPtLam = 3089048 + w ∧ qb.qPtDh = 3189048 + w ∧
      qb.qExtractPrf = 3189048 + w ∧ qb.qRootExpand = 3114048 + w ∧ qb.qPtEq = 3239048 + w)
    (idOf : Party → IdentityKey) (B0 : ℕ) :
    (∀ P, SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaInitA)) (fun _ _ => True) 6360000) ∧
    (∀ P, SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaSend)) (fun _ _ => True) 9500000) ∧
    (∀ P, SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaReceive)) (fun _ _ => True) 3200000) ∧
    (∀ P, SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .prngUp)) (fun _ _ => True) 6350000) ∧
    (∀ P, SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .lamI)) (fun _ _ => True) 3100000) ∧
    (∀ P, SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .eqT)) (fun _ _ => True) 3250000) ∧
    (∀ p q : Pt, Wd.q (grpTag C K Dh encPt encT decT lam I .ptEq) (p, q) ≤ 3250000) := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by norm_num)
  rcases hCap with ⟨hBase, hLam, hDh, hExt, hRoot, hEq⟩
  exact ⟨fun P => (ckaInitAExpr_ok hw64 hPt768 qb P).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega),
    fun P => (ckaSendExpr_ok hw64 hPt768 qb P).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega),
    fun P => (ckaRecvExpr_ok hw64 hPt768 qb P).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega),
    fun P => (prngUpExpr_ok hw64 qb P).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega),
    fun P => (lamIExpr_ok hw64 hPt768 qb P).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega),
    fun P => (eqPtExpr_ok qb P).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega),
    fun p q => (qb.ok_ptEq (p, q)).trans (by omega)⟩

end PrimOpBnds

@[expose] def fig8FsSendPre (ℓ w : ℕ) {Pt : Type} [BitCodec Pt]
    (x : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × CM ℓ Pt) : Prop :=
  Fits w (x.1.2 + 1) ∧ optPtBitsLe 512 x.2.1.2 ∧
  x.2.2.1.2.1.length ≤ fig8MCap ℓ ∧ optBytesLen x.2.2.1.2.2.2 ≤ fig8MCap ℓ

@[expose] def fig8FsSendPost (ℓ : ℕ) {Pt : Type}
    (x : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × CM ℓ Pt)
    (res : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  res.1.2 = x.1.2 + 1 ∧ res.2.1 = x.1.2 + 1 ∧
  res.2.2.1.1.length ≤ fig8RawCap ℓ ∧ res.2.2.2 = x.2.2.1.2.2.1

@[expose] def fig8FsRecvPre (ℓ w n q : ℕ) {Pt : Type} [BitCodec Pt]
    (x : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  Fits w (x.1.2.1 + maxForwardJumps + 1) ∧ Fits w (fig8Bmax q + maxForwardJumps) ∧
  x.2.2.2.1.1.length ≤ fig8WLen ℓ n ∧ optPtBitsLe 512 x.2.1.2

@[expose] def fig8FsRecvPost (ℓ q : ℕ) {Pt : Type}
    (x : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (res : Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × CM ℓ Pt)) : Prop :=
  ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
    rs'.2.1 ≤ x.1.2.1 + maxForwardJumps + 1 ∧
    rs'.2.2.length ≤ min (fig8Bmax q) x.1.2.2.length + maxForwardJumps ∧
    i' ≤ fig8Bmax q ∧ pub.2.1.length + optBytesLen pub.2.2.2 ≤ x.2.2.2.1.1.length + 8

theorem fig8FsSendPre_of {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hk : k ≤ q) {ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote}
    {hdr : ℕ × Option Pt} {m : CM ℓ Pt}
    (hss' : fig8SsvOK k ss) (hhdr' : hdr.1 ≤ k + 1 ∧ optPtBitsLe 512 hdr.2) (hm' : fig8MsgOK m) :
    fig8FsSendPre ℓ w (ss, hdr, m) := by
  have hB := fits_fig8Bmax_head hWin hW; have hkB : k ≤ fig8Bmax q := le_trans hk (q_le_fig8Bmax q)
  rcases ss with ⟨_, sIdx⟩; change ℕ at sIdx; have hs0 : sIdx ≤ k := hss'
  exact ⟨lt_of_le_of_lt (show sIdx + 1 ≤ fig8Bmax q + 2 * maxForwardJumps + 100 by omega) hB,
    hhdr'.2, hm'.1, hm'.2⟩

theorem fig8FsSendPost_to {ℓ k : ℕ} {Pt : Type}
    {ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote} {hdr : ℕ × Option Pt} {m : CM ℓ Pt}
    {sc : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hss' : fig8SsvOK k ss) (hpost : fig8FsSendPost ℓ (ss, hdr, m) sc) :
    fig8SsvOK (k + 1) sc.1 ∧ fig8CtOK sc.2 := by
  rcases ss with ⟨_, sIdx⟩; rcases sc with ⟨⟨_, vIdx⟩, ct⟩; change ℕ at sIdx vIdx
  have hs0 : sIdx ≤ k := hss'; have hv1 : vIdx = sIdx + 1 := hpost.1
  exact ⟨show vIdx ≤ k + 1 by omega, hpost.2.2.1⟩

theorem fig8FsRecvPre_of {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hk : k ≤ q) {rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {hdr : ℕ × Option Pt} {e : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hrs1 : fig8RsvOK k rs) (hhdr' : hdr.1 ≤ k + 1 ∧ optPtBitsLe 512 hdr.2)
    (he' : e.2.1.1.length ≤ fig8WLen ℓ n) :
    fig8FsRecvPre ℓ w n q (rs, hdr, e) := by
  have hB := fits_fig8Bmax_head hWin hW
  have hB_ge : q * 25001 + 25001 ≤ fig8Bmax q := by dsimp only [fig8Bmax, maxForwardJumps]; omega
  have hmfj : maxForwardJumps = 25000 := rfl
  rcases rs with ⟨_, rIdx, _⟩; change ℕ at rIdx; have hrsNat : rIdx ≤ k * 25001 := hrs1
  have hkM : k * 25001 ≤ q * 25001 := Nat.mul_le_mul_right 25001 hk
  exact ⟨lt_of_le_of_lt (show rIdx + maxForwardJumps + 1 ≤ fig8Bmax q + 2 * maxForwardJumps + 100 by rw [hmfj]; omega) hB,
    lt_of_le_of_lt (show fig8Bmax q + maxForwardJumps ≤ fig8Bmax q + 2 * maxForwardJumps + 100 by omega) hB,
    he', hhdr'.2⟩

theorem fig8FsRecvPost_to {ℓ n q k : ℕ} {Pt : Type}
    {rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote} {hdr : ℕ × Option Pt}
    {e : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    {r : Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × CM ℓ Pt)}
    {v' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote} {idx : ℕ} {mOut : CM ℓ Pt}
    (hrs1 : fig8RsvOK k rs) (he' : e.2.1.1.length ≤ fig8WLen ℓ n)
    (hpost : fig8FsRecvPost ℓ q (rs, hdr, e) r) (h2 : r = some (v', idx, mOut)) :
    fig8RsvOK (k + 1) v' ∧ fig8RsvCost v' ≤ fig8RsvCost rs + maxForwardJumps ∧
      fig8RrMsgOK q ℓ n (idx, mOut) := by
  have hmfj : maxForwardJumps = 25000 := rfl
  rcases rs with ⟨rCk, rIdx, rSk⟩; rcases v' with ⟨vCk, vIdx, vSk⟩; change ℕ at rIdx vIdx
  have hrsNat : rIdx ≤ k * 25001 := hrs1
  obtain ⟨hlst, hlen, hi, hpub⟩ := hpost (vCk, vIdx, vSk) idx mOut.1 mOut.2 h2
  have hvNat : vIdx ≤ rIdx + maxForwardJumps + 1 := hlst
  refine ⟨?_, le_trans hlen (Nat.add_le_add_right (Nat.min_le_right _ _) _), hi, ?_⟩
  · show vIdx ≤ (k + 1) * 25001; rw [hmfj] at hvNat; omega
  · rcases e with ⟨_, ⟨eSer, _⟩, _⟩; rcases mOut with ⟨⟨_, mPq, _, mAd⟩, _⟩
    change List (BitVec 8) at eSer mPq; change Option (List (BitVec 8)) at mAd
    have : eSer.length ≤ fig8WLen ℓ n := he'
    have : mPq.length + optBytesLen mAd ≤ eSer.length + 8 := hpub
    dsimp only [fig8MOutCap]; omega

/-! ## §4. Game-Polymorphic Active & Clamped `Fig8SimPkg` Functors -/

abbrev fig8CkaCodec (ℓ : ℕ) (Pt : Type) :=
  CryptoGames.CKA.ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
    (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

section SimPkgFunctors

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
  (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) A)
  (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))

/-- Polymorphic active `Fig8SimPkg` constructor for any `compilePureAuxRed` + `guardRed`
Figure-8 reduction (instantiated across CKA `#42–#44` and PRNG `#45–#46`). -/
noncomputable def mkFig8ActiveSimPkg
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idOf : Party → IdentityKey)
    {O₁ : Ops (Fig8CkaSig ℓ Pt)} {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    (opMacro : (o : O₁.Op) → ReductionDsl.Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [mapTy (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (O₁.cod o)))
    (sampMacro : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey] (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    (R : CostedReduction O₁ I₁ (Fig8G Pt ℓ) (fig8CkaCodec ℓ Pt) .unit .unit .bool .bool)
    (hOps₀ : RedOps (fun o => fig8UnliftedOpB o = true)
      (compilePureAuxRed (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ :
        PureAuxBundle _ _ O₁ _ I₁ (withAtomicSmp I) (.prod IdKey IdKey))
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R))
    (StInv : ℕ → (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop) (Binit : ℕ)
    (hBinit : 560000 + Binit ≤ fig8XI ℓ q)
    (hInit : SessOK w (aEnc ℓ Pt) A (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
      (fun ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) ([.unit] : List (Ty (Fig8CkaSig ℓ Pt)))) =>
        envHd (envTl ρ) = (idOf .A, idOf .B))
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (compilePureAuxComp (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ :
          PureAuxBundle _ _ O₁ _ I₁ (withAtomicSmp I) (.prod IdKey IdKey)) R.init))
      (fun _ y => StInv 0 y.2) Binit)
    (hHandle : ∀ m < q, ∀ t, fig8QinOf Pt ℓ w n t →
      SessOK w (aEnc ℓ Pt) A (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
        (fun ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [R.σ, (fig8CkaCodec ℓ Pt).Q]) =>
          StInv (q - (m + 1)) (envHd ρ) ∧
          envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) ∧
          envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
          (compilePureAuxComp (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ :
            PureAuxBundle _ _ O₁ _ I₁ (withAtomicSmp I) (.prod IdKey IdKey)) R.handle))
        (fun _ y => StInv (q - m) y.2 ∧ fig8HandleOutOK q n y.1 ∧
          ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) y.1) (fig8XS ℓ n q))
    (hFin : SessOK w (aEnc ℓ Pt) A (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
      (fun ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [R.σ, (.bool : Ty (Fig8CkaSig ℓ Pt))]) =>
        True ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (compilePureAuxComp (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ :
          PureAuxBundle _ _ O₁ _ I₁ (withAtomicSmp I) (.prod IdKey IdKey)) R.finish))
      (fun _ _ => True) fig8XF) :
    Fig8SimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q A qc
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (guardRed (ℓ < 10 ^ 6)
        (compilePureAuxRed (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ :
          PureAuxBundle _ _ O₁ _ I₁ (withAtomicSmp I) (.prod IdKey IdKey))
          (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
        .unit (.inl .none) (.bool false)) := by
  have hw0 := pos_of_ramWordWindow hWin
  let M' : PureAuxBundle (Fig8CkaSig ℓ Pt) (atomicSig ℓ Pt) O₁
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) (.prod IdKey IdKey) :=
    ⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩
  let R₀ := compilePureAuxRed M' (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
  refine Fig8SimPkg.guardRed (I := I) (ℓ < 10 ^ 6) R₀ (fun _ => ?_) (fun hnℓ => absurd hℓ hnℓ)
  let Reach : ℕ → R₀.σ.denote → Prop := fun m s =>
    StInv (q - m) s.1 ∧ s.2 = (idOf .A, idOf .B) ∧ ValFitsW w (aEnc ℓ Pt) R₀.σ s
  refine Fig8SimPkg.of_sessOK hWin.1 hWin.2 hfin qc R₀ hOps₀ Reach
    (fig8QinOf_valFitsW hWin hℓ hW) (fun _ _ _ hR => hR.2.2) ?_ ?_ ?_
  · have hInitFull := sessOK_withValFitsW (ckaCompilePureAuxRed_init_sessOK (W := W)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := I) (hw0 := hw0) idOf opMacro sampMacro queryMacro R
      (Pin := fun _ => True) (Qc := fun y => StInv 0 y.2)
      (Qout := fun y => StInv 0 y.2.1 ∧ y.2.2 = (idOf .A, idOf .B))
      (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam I hWin.1 hWin.2 RAMMacros.none idOf hfin qc)
      hInit (fun _ hs => ⟨hs, rfl⟩))
    exact hInitFull.conseq (fun _ h => h)
      (fun _ v _ ⟨⟨hes, haux⟩, hvf⟩ => by dsimp only [Reach]; rw [Nat.sub_self]; exact ⟨hes, haux, hvf.2⟩)
      hBinit
  · intro m hm t ht
    have hAd := sessOK_withValFitsW (ckaCompilePureAuxRed_handle_sessOK (W := W)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := I) (hw0 := hw0) idOf opMacro sampMacro queryMacro R
      (Pst := fun es => StInv (q - (m + 1)) es) (q := (fig8SmCodec ℓ Pt).qenc t)
      (Qc := fun _ y => StInv (q - m) y.2 ∧ fig8HandleOutOK q n y.1 ∧
        ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) y.1)
      (Qout := fun v => StInv (q - m) v.2.1 ∧ v.2.2 = (idOf .A, idOf .B) ∧
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1)
      (hHandle m hm t ht)
      (fun _ r _ _ ⟨hes', hOut, hValR⟩ =>
        let ⟨hmR, hobR⟩ := fig8_adaptR_match_and_outBound hWin.2 hPt t r hOut hValR
        ⟨hes', rfl, hmR, hobR⟩))
    exact hAd.conseq (fun ρ ⟨hR, hq⟩ => ⟨hR.1, hR.2.1, hq⟩)
      (fun _ v _ ⟨⟨hes', haux, hmR, hobR⟩, hvf⟩ => ⟨⟨hes', haux, hvf.2⟩, hmR, hobR⟩) le_rfl
  · intro _ _
    exact (ckaCompilePureAuxRed_finish_sessOK (W := W)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := I) (hw0 := hw0) idOf opMacro sampMacro queryMacro R
      (Pst := fun _ => True) (Qout := fun _ => True) hFin).conseq
      (fun ρ hR => ⟨trivial, hR.2.1⟩) (fun _ _ _ _ => trivial) le_rfl

/-- Polymorphic clamped `Fig8SimPkg` constructor for any `Fig8CostedReds` leaf projection
(replaces all clamped shells across `#42–#46` and `#48–#49`). -/
noncomputable def mkFig8ClampedSimPkg (idA idB : IdentityKey)
    (proj : CryptoVerification.LibsignalSession.Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT
        (idsOf idA idB) lam →
      CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (PClamp : Prop) [Decidable PClamp]
    (hLo : qep ≤ q + 4 →
      Fig8SimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q A qc
        (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
        (proj (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (qep + 1) q)))
    (hClampEq : proj (clampFig8CostedReds (q + 4 + 1)
        (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q)
        (dummyFig8CostedReds Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam)) =
      if PClamp then proj (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q)
      else dummyFig8SmRed ℓ C Dh encPt encT lam (withAtomicSmp I))
    (hHi : PClamp →
      Fig8SimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q A qc
        (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
        (proj (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q))) :
    Fig8SimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q A qc
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (proj (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8) := by
  have hw0 := pos_of_ramWordWindow hWin
  exact clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun F => Nonempty (Fig8SimPkg C K Dh encPt encT decT lam I w hw0 n q A qc
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF (proj F)))
    (fun hlo => ⟨hLo hlo⟩)
    (fun _ => by
      rw [hClampEq]
      exact ⟨Fig8SimPkg.ite PClamp hHi (fun _ =>
        (dummyFig8SmRed_fig8SimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam I
          n q hfin qc (fig8QinOf Pt ℓ w n) (fig8QinOf_valFitsW hWin hℓ hW) q).mono_bounds
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))⟩)
    |>.some

end SimPkgFunctors

/-! ## §5. Parameterized Bucket-Auth 5-Arm Engine Functor (shared by `#42` CKA & `#45` PRNG) -/

local macro "bktCkaT[" f:ident "," l:term "," p:term "]" : term =>
  `($f (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) $p) (BitVec 256) $p $p (BitVec 256)
    (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
    (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain $l) (ℕ × LibsignalCiphertextWithSalt32))

abbrev BktTrT (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
abbrev BktChT (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
abbrev BktDlT (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  .prod .bool (bktCkaT[ckaHdrCtTy, ℓ, Pt])
abbrev BktS3T (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := .sum (BktTrT ℓ Pt) (BktChT ℓ Pt)
abbrev BktS2T (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := .sum (BktS3T ℓ Pt) (BktDlT ℓ Pt)
abbrev BktS1T (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := .sum (BktS2T ℓ Pt) (BktDlT ℓ Pt)

section BucketAuthFunctor

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {B0 : ℕ}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
  {sMac : (s : I₁.smp.Samp) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
  {qMac : (g : I₁.Tag) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
  {γvT svT ssvT rsvT hsT : Ty (Fig8CkaSig ℓ Pt)}
  {γOK : ℕ → (mapTy (fSortCKA ℓ Pt) γvT).denote → Prop}
  {svOK : ℕ → (mapTy (fSortCKA ℓ Pt) svT).denote → Prop}
  {ssvOK : ℕ → (mapTy (fSortCKA ℓ Pt) ssvT).denote → Prop}
  {rsvOK : ℕ → (mapTy (fSortCKA ℓ Pt) rsvT).denote → Prop}
  {rsvCost : (mapTy (fSortCKA ℓ Pt) rsvT).denote → ℕ}
  {hsOK : ℕ → (mapTy (fSortCKA ℓ Pt) hsT).denote → Prop}
  {rsvInit rsvStep : ℕ}

local notation "OO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "SOK" => SessOK w (aEnc ℓ Pt) A Wd
local notation "CkaT" => Ty (Fig8CkaSig ℓ Pt)
local notation "ECtx" => fun Γ => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)
local notation "MapD" => fun t => Ty.denote (mapTy (fSortCKA ℓ Pt) t)
local notation "MB" =>
  mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) (I := I) (I₁ := I₁) sMac qMac
local notation "bE" =>
  cpaE (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) MB
local notation "bC" =>
  cpaC (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) (hw0 := hw0) MB
local notation "vpT" =>
  vpTblTy (KC := BitVec 256) (Γ := CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (CCoins := BitVec 256) (T := Pt) (I := Pt) (KR := BitVec 256) (RSt := BitVec 256)
    (K := BitVec 256) (SS := CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
    (RS := CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
    (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32)
    (γvT := γvT) (svT := svT) (ssvT := ssvT) (rsvT := rsvT)
local notation "CVPt" => CVP ℓ Pt γvT svT ssvT rsvT
local notation "CESt" => CES ℓ Pt γvT svT ssvT rsvT hsT
local notation "CGSt" => CGs ℓ Pt CVPt
local notation "CTt" => Ty.denote (lctT (ℓ := ℓ) (Pt := Pt))
local notation "VPI" => VpInv γOK svOK ssvOK rsvOK rsvCost rsvInit rsvStep
local notation "ESI" => EsInv γOK svOK ssvOK rsvOK rsvCost hsOK rsvInit rsvStep
local notation "CGSI" => fun ptCap k => CgsInv (VPI ptCap k)
local notation "PsT" => bktCkaT[ckaPsTy, ℓ, Pt]
local notation "SMQT" => bktCkaT[ckaSMQ, ℓ, Pt]

local macro "bmb " f:ident : term =>
  `($f (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0)
    (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac))
local macro "bhk " f:ident : term =>
  `($f (ℓ := ℓ) (w := w) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := B0) (I := I) (hw0 := hw0)
    (A := A) (Wd := Wd) (I₁ := I₁) (sMac := sMac) (qMac := qMac) (γOK := γOK) (svOK := svOK)
    (ssvOK := ssvOK) (rsvOK := rsvOK) (rsvCost := rsvCost) (hsOK := hsOK) (rsvInit := rsvInit)
    (rsvStep := rsvStep))
local notation "bNoOpM" => bmb cpaMB_noOp₀
local notation "bNoOpEq" => bmb cpaMB_noOp_eq₀
local notation "bBool" => bmb cpaMB_bool₀
local notation "bNot" => bmb cpaMB_not₀
local notation "bOrE" => bmb cpaMB_orE₀
local notation "bRet" => bmb cpaMB_ret₀
local notation "bBind" => bmb cpaMB_bind₀
local notation "bIteU" => bmb cpaMB_ite_u₀
local notation "bCaseOpt" => bmb cpaMB_caseOpt₀
local notation "bPair" => bmb cpaMB_pair₀
local notation "bLet" => bmb cpaMB_let₀
local notation "bCaseSum" => bmb cpaMB_caseSum₀
local notation "bStartSendH" => bhk StartSendSpec
local notation "bFsSendH" => bhk FsSendSpec
local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

local macro "bNoOp" e:term:max hno:term:max hpost:term:max : term =>
  `(bNoOpM $e (by exact $hno) (fun _ _ _ => by exact trivial) $hpost)
local macro "bTriv" e:term:max : term =>
  `(bNoOpM $e (by exact rfl) (fun _ _ _ => by exact trivial) (fun _ _ _ => trivial))
local macro "bPeel " r:ident n:num : tactic => do
  let e ← `(Lean.Parser.Tactic.elimTarget| $r:ident)
  match n.getNat with
  | 1 => `(tactic| rcases $e with _ | ⟨_, _⟩)
  | 2 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _⟩⟩)
  | 3 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩)
  | 4 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩)
  | 5 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩)
  | 6 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩)
  | 7 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩)
  | _ => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩)
local macro "bP" n:num f:term:max : term =>
  `(bNoOp _ rfl (fun ρ hP _ => by bPeel ρ $n; exact $f hP))
local macro "bPE" n:num e:term:max f:term:max : term =>
  `(bNoOp $e rfl (fun ρ hP _ => by bPeel ρ $n; exact $f hP))
local macro "bPR" n:num f:term:max : term =>
  `(bNoOp _ rfl (fun ρ hP _ => by have _hx := $f ρ hP; bPeel ρ $n; exact _hx))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem bktCgsStep (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    {qep k kG kG' rawCap mCap ptCap Bmax : ℕ} (hk : kG ≤ kG') {g : CGSt}
    (hg : CGSI ptCap k qep kG rawCap mCap ptCap Bmax g) :
    CGSI ptCap (k + 1) qep kG' rawCap mCap ptCap Bmax g :=
  hg.mono_vp (fun _ hv => hv.mono (Nat.le_succ k) (fun _ => hMono.γ_mono (Nat.le_succ k))
    (fun _ => hMono.sv_mono (Nat.le_succ k)) (fun _ => hMono.ssv_mono (Nat.le_succ k))
    (fun _ => hMono.rsv_mono (Nat.le_succ k))) hk

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem bktImplOutP_of_none {St : Type} {StPred : St → Prop} {k ptCap Bmax : ℕ}
    {ctOK : CTt → Prop} {rrMsgOK : ℕ × CM ℓ Pt → Prop} {psOK : CPS ℓ Pt → Prop}
    {o : CSMR ℓ Pt} {s : St} (hs : StPred s)
    (ho : o = .inl (.inl (.inl (.inl none))) ∨ o = .inl (.inl (.inl (.inr none))) ∨ o = .inr none) :
    ImplOutP StPred k ptCap Bmax ctOK rrMsgOK psOK (o, s) := by
  rcases ho with rfl | rfl | rfl <;> exact ⟨hs, by simp, by simp, by simp, by simp, by simp⟩

private theorem bktNoneTr {Γ : List CkaT} {P : ECtx Γ → Prop} :
    SOK P (bE (.inl (.inl (.inl (.inl .none))) : Expr OO Γ (bktCkaT[ckaSMR, ℓ, Pt])))
      (fun _ (o : CSMR ℓ Pt) => o = .inl (.inl (.inl (.inl none)))) 0 :=
  bNoOpM _ rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => rfl)

private theorem bktNoneCh {Γ : List CkaT} {P : ECtx Γ → Prop} :
    SOK P (bE (.inl (.inl (.inl (.inr .none))) : Expr OO Γ (bktCkaT[ckaSMR, ℓ, Pt])))
      (fun _ (o : CSMR ℓ Pt) => o = .inl (.inl (.inl (.inr none)))) 0 :=
  bNoOpM _ rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => rfl)

private theorem bktNoneCr {Γ : List CkaT} {P : ECtx Γ → Prop} :
    SOK P (bE (.inr .none : Expr OO Γ (bktCkaT[ckaSMR, ℓ, Pt])))
      (fun _ (o : CSMR ℓ Pt) => o = .inr none) 0 :=
  bNoOpM _ rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => rfl)

/-- Shared bucket-auth `transmit` arm (`cEpMgmtE -> vSendC -> cRecordE`), parameterized over
state wrapper `wrapSt : tupT → esTy → stT`. Drives both `#42 redCKAAuth` and `#45 redPRNGAuth`. -/
theorem bucketTransmitArm_sessOK (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    (hk : HooksC OO I₁ γvT svT ssvT rsvT hsT)
    {L Δ qep k maxSkip rawCap mCap ptCap Bmax BstartSend BfsSend bBL bU64 bBV : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π)
    {hsMid : MapD hsT → Prop}
    (hMid0 : ∀ hv, hsOK k hv → hsMid hv) (hMid1 : ∀ hv, hsMid hv → hsOK (k + 1) hv)
    (hBL : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ bBL)
    (hU64 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ bU64)
    (hBV : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ bBV)
    {mOK : CM ℓ Pt → Prop} {ctOK : CTt → Prop}
    {rrMsgOK : ℕ × CM ℓ Pt → Prop} {psOK : CPS ℓ Pt → Prop}
    (hDefCt : ctOK (0, (([], 0#64), 0#256)))
    (hMsgLen : ∀ m : CM ℓ Pt, mOK m → m.1.2.1.length ≤ mCap ∧ optBytesLen m.1.2.2.2 ≤ mCap)
    (hCtRaw : ∀ c : CTt, ctOK c → c.2.1.1.length ≤ rawCap)
    (hStartSend : bStartSendH hk qep k rawCap mCap ptCap Bmax BstartSend hsMid (fun _ => True))
    (hFsSend : bFsSendH hk qep k rawCap mCap ptCap Bmax BfsSend hsMid mOK (fun _ => True) ctOK)
    {restT stT s3T s2T s1T : CkaT} {Γ0 : List CkaT}
    (stEs : MapD stT → CESt)
    (wrapSt : ∀ {Γ' : List CkaT}, ReductionDsl.Var Γ' (.prod (esTy vpT hsT) restT) →
      Expr OO Γ' (esTy vpT hsT) → Expr OO Γ' stT)
    (hWrap : ∀ {Γ' : List CkaT} {P' : ECtx Γ' → Prop}
        (v : ReductionDsl.Var Γ' (.prod (esTy vpT hsT) restT)) {esE : Expr OO Γ' (esTy vpT hsT)}
        {Qes : ECtx Γ' → CESt → Prop},
      SOK P' (bE esE) Qes 0 → SOK P' (bE (wrapSt v esE)) (fun ρ st => Qes ρ (stEs st)) 0)
    {P : ECtx (BktTrT ℓ Pt :: s3T :: s2T :: s1T :: .prod (esTy vpT hsT) restT :: Γ0) → Prop}
    (hP : ∀ ρ, P ρ →
      ESI qep k rawCap mCap ptCap Bmax (envHd (envTl (envTl (envTl (envTl ρ))))).1 ∧
      mOK (envHd ρ).2.1) :
    let tupT : CkaT := .prod (esTy vpT hsT) restT
    let Γtr := BktTrT ℓ Pt :: s3T :: s2T :: s1T :: tupT :: Γ0
    let Γ0' := BktTrT ℓ Pt :: Γtr
    let v5 : ReductionDsl.Var Γ0' tupT := .succ (.succ (.succ (.succ (.succ .zero))))
    let es0 : Expr OO Γ0' (esTy vpT hsT) := .fst (.var v5)
    let p0 : Expr OO Γ0' .bool := .fst (.var .zero)
    let r0 : Expr OO Γ0' (.opt (.base .ccoins)) := .snd (.snd (.var .zero))
    let Γ1 := cGsTy vpT :: Γ0'
    let v6 : Expr OO Γ1 tupT := .var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    let p0_1 : Expr OO Γ1 .bool := .fst (.var (.succ .zero))
    let m0_1 : Expr OO Γ1 (.base .msg) := .fst (.snd (.var (.succ .zero)))
    let r0_1 : Expr OO Γ1 (.opt (.base .ccoins)) := .snd (.snd (.var (.succ .zero)))
    let vsResT : CkaT := .prod (.opt (.prod vpT (bktCkaT[ckaHdrCtTy, ℓ, Pt]))) hsT
    let Γ2 := vsResT :: Γ1
    let v7 : ReductionDsl.Var Γ2 tupT := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    let Γ3 := .prod vpT (bktCkaT[ckaHdrCtTy, ℓ, Pt]) :: Γ2
    let v8 : ReductionDsl.Var Γ3 tupT := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    let s1_3 : Expr OO Γ3 (cGsTy vpT) := .var (.succ (.succ .zero))
    let p0_3 : Expr OO Γ3 .bool := .fst (.var (.succ (.succ (.succ .zero))))
    let m0_3 : Expr OO Γ3 (.base .msg) := .fst (.snd (.var (.succ (.succ (.succ .zero)))))
    let recE : Expr OO Γ3 cRecTy :=
      .pair (.pair p0_3 (.pair (pGet (cGsEpoch s1_3) p0_3) (.add (pGet (cGsIdx s1_3) p0_3) (.nat 1))))
        (.pair m0_3 (.snd (.var .zero)))
    let retNone : Comp OO I₁ Γ0' (.prod (bktCkaT[ckaSMR, ℓ, Pt]) stT) :=
      .ret (.pair (.inl (.inl (.inl (.inl .none)))) (wrapSt v5 es0))
    SOK P (bC (.bind (.ret (.var .zero))
        (.ite (orE (esAbort es0) (cGsWin (esG es0))) retNone
          (.caseOpt (cEpMgmtE Δ qep (esG es0) p0 (isSomeE r0)) retNone
            (.bind (vSendC hk (esH (.fst v6)) (.var .zero) p0_1 (pGet (cGsSt (.var .zero)) p0_1)
                m0_1 .none r0_1)
              (.caseOpt (.fst (.var .zero))
                (.ret (.pair (.inl (.inl (.inl (.inl .none))))
                  (wrapSt v7 (esMk (esG (.fst (.var v7))) (.snd (.var .zero)) (.bool true)))))
                (.ret (.pair (.inl (.inl (.inl (.inl (.some (.snd (.var .zero)))))))
                  (wrapSt v8 (esMk (cRecordE L Δ s1_3 p0_3 (.fst (.var .zero)) recE (.bool false))
                    (.snd (.var (.succ .zero))) (esAbort (.fst (.var v8)))))))))))))
      (fun _ out => ImplOutP (fun st => ESI qep (k + 1) rawCap mCap ptCap Bmax (stEs st))
        k ptCap Bmax ctOK rrMsgOK psOK out)
      (BstartSend + max (bBL + bU64 + bBV) BfsSend) := by
  intro tupT Γtr Γ0' v5 es0 p0 r0 Γ1 v6 p0_1 m0_1 r0_1 vsResT Γ2 v7 Γ3 v8 s1_3 p0_3 m0_3 recE retNone
  let Btr := BstartSend + max (bBL + bU64 + bBV) BfsSend
  have h1 : Fits w 1 := fits_small_of_hw64 hf.hw64 (by decide)
  refine (bLet Btr
    (show SOK P (bE (.var .zero))
        (fun _ (xv : Bool × CM ℓ Pt × Option (BitVec 256)) => mOK xv.2.1) 0 from
      bPR 1 (fun ρ h => (hP ρ h).2)) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P1
  have hRetNone : ∀ {Px : ECtx Γ0' → Prop},
      (∀ ρ, Px ρ → ESI qep k rawCap mCap ptCap Bmax (envHd (envTl (envTl (envTl (envTl (envTl ρ)))))).1) →
      SOK Px (bC retNone)
        (fun _ out => ImplOutP (fun st => ESI qep (k + 1) rawCap mCap ptCap Bmax (stEs st))
          k ptCap Bmax ctOK rrMsgOK psOK out) Btr := fun hPx =>
    (bRet (bPair bktNoneTr
      (hWrap v5 (bPR 6 (fun ρ h => (hPx ρ h).mono hMono (Nat.le_succ k)))))).conseq (fun _ h => h)
      (fun _ ⟨o, s⟩ _ ⟨ho, hs⟩ => bktImplOutP_of_none hs (Or.inl ho)) (Nat.zero_le _)
  refine (bIteU Btr ((bOrE (bTriv (esAbort es0)) (bTriv (cGsWin (esG es0)))) <~T (by omega : 0 + 0 ≤ 0))
    (hRetNone fun ρ h => (hP _ h.1).1) ?_) <~ (by omega)
  have hEp := cEpMgmtE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap k)
    (Δ := Δ) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap)
    (Bmax := Bmax) hf.hw64 hf.hk hf.hEpΔ (P := P1) (s := esG es0) (p := p0) (bad := isSomeE r0)
    (bPR 6 (fun ρ h => (hP _ h.1).1.1)) (bTriv _)
    (bNoOpM _ rfl (fun ρ _ _ => by rcases ρ with _ | ⟨⟨_, _, r⟩, _⟩; exact ⟨trivial, by cases r <;> exact trivial⟩)
      (fun _ _ _ => trivial))
  refine (bCaseOpt Btr
    (fun _ (s1 : CGSt) => CGSI ptCap k qep (k + 1) rawCap mCap ptCap Bmax s1 ∧
      s1.2.2.2.2.1.1 ≤ k ∧ s1.2.2.2.2.1.2 ≤ k ∧ s1.2.2.2.2.2.2.1.length ≤ k ∧
      (∀ r ∈ s1.2.2.2.2.2.2.1, RecInv qep k rawCap mCap ptCap r) ∧
      s1.2.2.2.2.2.2.2.1.length ≤ k ∧ s1.2.2.2.2.2.2.2.2.2.2.2.length ≤ k)
    hEp (fun _ s1 _ h => h s1 rfl) (hRetNone fun ρ h => (hP _ h.1.1).1) ?_) <~ (by omega)
  refine exposeGoalP ?_; intro P2
  have hSend := vSendC_sessOK (sMac := sMac) (qMac := qMac) hMono hk hf.hw64 hf.hk hMid0 hMid1
    hBL hU64 hBV hDefCt hStartSend hFsSend
    (P := P2) (h := esH (.fst v6)) (ctx := .var .zero) (p := p0_1)
    (s := pGet (cGsSt (.var .zero)) p0_1) (m := m0_1) (pair := .none) (r := r0_1)
    (bPR 7 (fun ρ h => (hP _ h.1.1).1.2)) (bP 1 (·.2.1)) (bTriv _)
    (bNoOpM _ rfl (fun _ _ _ => exprFitsW_pGet_eval _ _ _ trivial trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨pb, _⟩, _⟩⟩; change Bool at pb; cases pb <;> [exact h.2.1.1; exact h.2.1.2.1]))
    (bP 2 (·.1.2)) (bTriv _) (bTriv _)
  refine (bBind 0 (hSend <~ (by omega : _ ≤ Btr)) ?_) <~ (by omega)
  refine (bCaseOpt 0
    (fun _ (sc : CVPt × CHdrCt ℓ Pt) =>
      VPI ptCap (k + 1) sc.1 ∧ sc.2.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap sc.2.1.2 ∧ ctOK sc.2.2)
    (bNoOpEq (.fst (Expr.var (Γ := Γ2) .zero)) rfl (fun _ _ _ => trivial))
    (fun ρ ⟨st', ct⟩ hP2 hEq => by bPeel ρ 1; exact hP2.2.2 st' ct hEq.symm) ?_ ?_) <~ (by omega)
  · exact (bRet (bPair bktNoneTr
      (hWrap v7 (esMk_sessOK (sMac := sMac) (qMac := qMac) (Qh := fun _ hv => hsOK (k + 1) hv)
        (Qab := fun _ _ => True)
        (bPR 8 (fun ρ h => bktCgsStep hMono (Nat.le_succ k) (hP _ h.1.1.1.1).1.1))
        (bPE 1 (.snd (.var .zero)) (·.1.2.1)) (bBool _ true))))).conseq (fun _ h => h)
      (fun _ ⟨o, s⟩ _ ⟨ho, hg, hh, _⟩ => bktImplOutP_of_none ⟨hg, hh⟩ (Or.inl ho)) (by omega)
  · refine exposeGoalP ?_; intro P4
    have hRecInv : SOK P4 (bE recE) (fun _ r => RecInv qep (k + 1) rawCap mCap ptCap r) 0 :=
      bNoOpM recE rfl
        (fun ρ hP4 _ => by
          have hs1 := hP4.1.1.2
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, ⟨idxA, idxB⟩, _⟩, _ | ⟨⟨pb, _⟩, _⟩⟩⟩⟩
          change ℕ at idxA idxB; change Bool at pb
          refine ⟨⟨trivial, exprFitsW_pGet_eval _ _ _ trivial trivial,
            ⟨exprFitsW_pGet_eval _ _ _ trivial trivial, h1, ?_⟩⟩, trivial, trivial⟩
          cases pb <;> exact lt_of_le_of_lt (Nat.add_le_add_right (by first | exact hs1.2.1 | exact hs1.2.2.1) 1) hf.hk)
        (fun ρ hP4 _ => by
          have hs1 := hP4.1.1.2; have hm := hMsgLen _ hP4.1.1.1.2; have hct := hCtRaw _ hP4.2.2.2.2
          rcases ρ with _ | ⟨⟨_, ct⟩, _ | ⟨_, _ | ⟨⟨_, _, _, ⟨epA, epB⟩, ⟨idxA, idxB⟩, _⟩, _ | ⟨⟨pb, _, _⟩, _⟩⟩⟩⟩
          change ℕ at epA epB idxA idxB; change Bool at pb
          cases pb <;> exact ⟨by first | exact hs1.1.2.2.1 | exact hs1.1.2.2.2.1,
            Nat.add_le_add_right (by first | exact hs1.2.1 | exact hs1.2.2.1) 1,
            hm.1, hm.2, hP4.2.2.2.1, hct⟩)
    have hG' := cRecordE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap (k + 1))
      (L := L) (Δ := Δ) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap)
      (Bmax := Bmax) hf.hk hf.hEpΔ (P := P4) (s := s1_3) (p := p0_3) (st' := .fst (.var .zero))
      (r := recE) (isChall := .bool false)
      (bNoOp s1_3 rfl (fun ρ h _ => by
        have hs1 := h.1.1.2; bPeel ρ 3
        exact ⟨bktCgsStep hMono le_rfl hs1.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1⟩))
      (bTriv _) (bP 1 (·.2.1)) hRecInv (bBool P4 false)
    have hOut : SOK P4 (bE (.inl (.inl (.inl (.inl (.some (.snd (.var .zero))))))))
        (fun _ (o : CSMR ℓ Pt) => ∃ hc, o = .inl (.inl (.inl (.inl (some hc)))) ∧
          hc.1.1 ≤ k + 1 ∧ optPtBitsLe ptCap hc.1.2 ∧ ctOK hc.2) 0 :=
      bNoOp _ rfl (fun ρ hP4 _ => by bPeel ρ 1; exact ⟨_, rfl, hP4.2.2.1, hP4.2.2.2.1, hP4.2.2.2.2⟩)
    exact (bRet (bPair hOut (hWrap v8 (esMk_sessOK (sMac := sMac) (qMac := qMac)
      (Qh := fun _ hv => hsOK (k + 1) hv) (Qab := fun _ _ => True) hG'
      (bPE 2 (.snd (.var (.succ .zero))) (·.1.2.1)) (bTriv (esAbort (.fst (.var v8)))))))).conseq
      (fun _ h => h)
      (fun _ ⟨o, s⟩ _ ⟨⟨hc, hEq, hhc⟩, hg', hh', _⟩ => by
        subst hEq; exact ⟨⟨hg', hh'⟩, fun _ he => (by cases he; exact hhc),
          fun _ he => (by cases he), fun _ _ _ _ he => (by cases he),
          fun _ _ _ _ he => (by cases he), fun _ he => (by cases he)⟩) (by omega)

/-- Shared bucket-auth `corr` arm (`cCorrAllowedE -> revealFn -> cAfterCorrE`), parameterized over
state wrapper `wrapSt : Var tupT → esTy → stT`. Drives both `#42 redCKAAuth` and `#45 redPRNGAuth`. -/
theorem bucketCorrArm_sessOK (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    {L Δ qep k maxSkip rawCap mCap ptCap Bmax Brev : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π)
    {ctOK : CTt → Prop} {rrMsgOK : ℕ × CM ℓ Pt → Prop} {psOK : CPS ℓ Pt → Prop}
    (revealFn : ∀ {Γ' : List CkaT}, Expr OO Γ' hsT → Expr OO Γ' (cGsTy vpT) →
      Expr OO Γ' .bool → Expr OO Γ' vpT → Comp OO I₁ Γ' (.prod (.opt PsT) hsT))
    (hRev : ∀ {Γh : List CkaT} {Ph : ECtx Γh → Prop}
        (hE : Expr OO Γh hsT) (ctxE : Expr OO Γh (cGsTy vpT))
        (pE : Expr OO Γh .bool) (vpE : Expr OO Γh vpT),
      SOK Ph (bE hE) (fun _ hv => hsOK k hv) 0 →
      SOK Ph (bE ctxE) (fun _ gv => CGSI ptCap k qep k rawCap mCap ptCap Bmax gv) 0 →
      SOK Ph (bE pE) (fun _ _ => True) 0 →
      SOK Ph (bE vpE) (fun _ v => VPI ptCap k v) 0 →
      SOK Ph (bC (revealFn hE ctxE pE vpE))
        (fun _ (y : Option (CPS ℓ Pt) × MapD hsT) => hsOK (k + 1) y.2 ∧ ∀ st, y.1 = some st → psOK st)
        Brev)
    {restT stT : CkaT} {Γ0 : List CkaT}
    (stEs : MapD stT → CESt)
    (wrapSt : ∀ {Γ' : List CkaT}, ReductionDsl.Var Γ' (.prod (esTy vpT hsT) restT) →
      Expr OO Γ' (esTy vpT hsT) → Expr OO Γ' stT)
    (hWrap : ∀ {Γ' : List CkaT} {P' : ECtx Γ' → Prop}
        (v : ReductionDsl.Var Γ' (.prod (esTy vpT hsT) restT)) {esE : Expr OO Γ' (esTy vpT hsT)}
        {Qes : ECtx Γ' → CESt → Prop},
      SOK P' (bE esE) Qes 0 → SOK P' (bE (wrapSt v esE)) (fun ρ st => Qes ρ (stEs st)) 0)
    {P : ECtx (.bool :: .prod (esTy vpT hsT) restT :: Γ0) → Prop}
    (hP : ∀ ρ, P ρ → ESI qep k rawCap mCap ptCap Bmax (envHd (envTl ρ)).1) :
    let tupT : CkaT := .prod (esTy vpT hsT) restT
    let Γcr := .bool :: tupT :: Γ0
    let v1 : ReductionDsl.Var Γcr tupT := .succ .zero
    let es0 : Expr OO Γcr (esTy vpT hsT) := .fst (.var v1)
    let s0 : Expr OO Γcr (cGsTy vpT) := esG es0
    let rvResT : CkaT := .prod (.opt PsT) hsT
    let Γcr1 := rvResT :: Γcr
    let v2 : ReductionDsl.Var Γcr1 tupT := .succ (.succ .zero)
    let Γcr2 := PsT :: Γcr1
    let v3 : ReductionDsl.Var Γcr2 tupT := .succ (.succ (.succ .zero))
    SOK P (bC (.ite (orE (esAbort es0) (orE (cGsWin s0) (.not (cCorrAllowedE L s0 (.var .zero)))))
        (.ret (.pair (.inr .none) (wrapSt v1 es0)))
        (.bind (revealFn (esH es0) s0 (.var .zero) (pGet (cGsSt s0) (.var .zero)))
          (.caseOpt (.fst (.var .zero))
            (.ret (.pair (.inr .none) (wrapSt v2 (esMk (esG (.fst (.var v2))) (.snd (.var .zero)) (.bool true)))))
            (.ret (.pair (.inr (.some (.var .zero)))
              (wrapSt v3 (esMk (cAfterCorrE L (esG (.fst (.var v3))) (.var (.succ (.succ .zero))))
                (.snd (.var (.succ .zero))) (esAbort (.fst (.var v3)))))))))))
      (fun _ out => ImplOutP (fun st => ESI qep (k + 1) rawCap mCap ptCap Bmax (stEs st))
        k ptCap Bmax ctOK rrMsgOK psOK out) Brev := by
  intro tupT Γcr v1 es0 s0 rvResT Γcr1 v2 Γcr2 v3
  have hRefuse : SOK P (bE (orE (esAbort es0) (orE (cGsWin s0)
      (.not (cCorrAllowedE L s0 (.var .zero)))))) (fun _ _ => True) 0 :=
    (bOrE (bTriv _) (bOrE (bTriv _) (bNot
      (cCorrAllowedE_sessOK (sMac := sMac) (qMac := qMac) L hf.fits_L (bTriv _) (bTriv _))))) <~T (by omega)
  refine (bIteU Brev hRefuse
    ((bRet (bPair bktNoneCr
      (hWrap v1 (bPR 2 (fun ρ h => (hP ρ h).mono hMono (Nat.le_succ k)))))).conseq (fun _ h => h)
      (fun _ ⟨o, s⟩ _ ⟨ho, hs⟩ => bktImplOutP_of_none hs (Or.inr (Or.inr ho))) (Nat.zero_le _)) ?_) <~ (by omega)
  have hCall := hRev (Γh := Γcr) (Ph := P) (esH es0) s0 (.var .zero) (pGet (cGsSt s0) (.var .zero))
    (bPR 2 (fun ρ h => (hP ρ h).2)) (bPR 2 (fun ρ h => (hP ρ h).1)) (bTriv _)
    (bNoOpM _ rfl (fun _ _ _ => exprFitsW_pGet_eval _ _ _ trivial trivial)
      (fun ρ h _ => by
        have hg := (hP ρ h).1; rcases ρ with _ | ⟨pb, _ | ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩⟩
        change Bool at pb; cases pb <;> [exact hg.1; exact hg.2.1]))
  refine (bBind 0 hCall ?_) <~ (by omega)
  refine (bCaseOpt 0 (fun _ st => psOK st)
    (bNoOpEq (.fst (Expr.var (Γ := Γcr1) .zero)) rfl (fun _ _ _ => trivial))
    (fun ρ st hP1 hEq => by bPeel ρ 1; exact hP1.2.2 st hEq.symm) ?_ ?_) <~ (by omega)
  · exact (bRet (bPair bktNoneCr
      (hWrap v2 (esMk_sessOK (sMac := sMac) (qMac := qMac) (Qh := fun _ hv => hsOK (k + 1) hv)
        (Qab := fun _ _ => True)
        (bPR 3 (fun ρ h => bktCgsStep hMono (Nat.le_succ k) (hP _ h.1.1).1))
        (bPE 1 (.snd (.var .zero)) (·.1.2.1)) (bBool _ true))))).conseq (fun _ h => h)
      (fun _ ⟨o, s⟩ _ ⟨ho, hg, hh, _⟩ => bktImplOutP_of_none ⟨hg, hh⟩ (Or.inr (Or.inr ho))) (by omega)
  · refine exposeGoalP ?_; intro P3
    have hAfter := (cAfterCorrE_sessOK (sMac := sMac) (qMac := qMac) (vpOK := VPI ptCap (k + 1))
      (L := L) (qep := qep) (k := k) (rawCap := rawCap) (mCap := mCap) (ptCap := ptCap)
      (Bmax := Bmax) hf.fits_L hf.hk (P := P3) (s := esG (.fst (.var v3)))
      (p := .var (.succ (.succ .zero)))
      (bPR 4 (fun ρ h => bktCgsStep hMono le_rfl (hP _ h.1.1).1)) (bTriv _)) <~ (by omega : 0 + 0 ≤ 0)
    have hOut : SOK P3 (bE (.inr (.some (.var .zero))))
        (fun _ (o : CSMR ℓ Pt) => ∃ st, o = .inr (some st) ∧ psOK st) 0 :=
      bNoOp _ rfl (fun ρ hP3 _ => by bPeel ρ 1; exact ⟨_, rfl, hP3.2⟩)
    exact (bRet (bPair hOut (hWrap v3 (esMk_sessOK (sMac := sMac) (qMac := qMac)
      (Qh := fun _ hv => hsOK (k + 1) hv) (Qab := fun _ _ => True) hAfter
      (bPE 2 (.snd (.var (.succ .zero))) (·.1.2.1)) (bTriv (esAbort (.fst (.var v3)))))))).conseq
      (fun _ h => h)
      (fun _ ⟨o, s⟩ _ ⟨⟨st, hEq, hst⟩, hg', hh', _⟩ => by
        subst hEq; exact ⟨⟨hg', hh'⟩, fun _ he => (by cases he), fun _ he => (by cases he),
          fun _ _ _ _ he => (by cases he), fun _ _ _ _ he => (by cases he),
          fun _ he => (by cases he; exact hst)⟩) (by omega)

/-- Bundled 4-arm handler obligations (`tr`, `dl`, `ij`, `cr`) for `bucketDispatch_sessOK`. -/
structure BucketDispatchArms {restT stT : CkaT} {Γ0 : List CkaT}
    (qep k rawCap mCap ptCap wPtCap wLen Bmax Bmax5 : ℕ)
    (mOK : CM ℓ Pt → Prop) (ctOK : CTt → Prop)
    (rrMsgOK : ℕ × CM ℓ Pt → Prop) (psOK : CPS ℓ Pt → Prop)
    (stEs : MapD stT → CESt)
    (trComp : Comp OO I₁ (BktTrT ℓ Pt :: BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
        .prod (esTy vpT hsT) restT :: Γ0) (.prod (bktCkaT[ckaSMR, ℓ, Pt]) stT))
    (dlCall : Comp OO I₁ (BktDlT ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
        .prod (esTy vpT hsT) restT :: Γ0) (.prod (.opt (bktCkaT[ckaRrTy, ℓ, Pt])) (esTy vpT hsT)))
    (ijComp : Comp OO I₁ (BktDlT ℓ Pt :: BktS1T ℓ Pt :: .prod (esTy vpT hsT) restT :: Γ0)
        (.prod (bktCkaT[ckaSMR, ℓ, Pt]) stT))
    (crComp : Comp OO I₁ (.bool :: .prod (esTy vpT hsT) restT :: Γ0)
        (.prod (bktCkaT[ckaSMR, ℓ, Pt]) stT)) : Prop where
  hTr : ∀ {Ptr : ECtx (BktTrT ℓ Pt :: BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
      .prod (esTy vpT hsT) restT :: Γ0) → Prop},
    (∀ ρ, Ptr ρ → ESI qep k rawCap mCap ptCap Bmax (envHd (envTl (envTl (envTl (envTl ρ))))).1 ∧
      mOK (envHd ρ).2.1) →
    SOK Ptr (bC trComp)
      (fun _ out => ImplOutP (fun st => ESI qep (k + 1) rawCap mCap ptCap Bmax (stEs st))
        k ptCap Bmax ctOK rrMsgOK psOK out) Bmax5
  hDl : ∀ {Pdl : ECtx (BktDlT ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
      .prod (esTy vpT hsT) restT :: Γ0) → Prop},
    (∀ ρ, Pdl ρ → ESI qep k rawCap mCap ptCap Bmax (envHd (envTl (envTl (envTl ρ)))).1) →
    (∀ ρ, Pdl ρ → let av : Bool × CHdrCt ℓ Pt := envHd ρ
      optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen) →
    SOK Pdl (bC dlCall)
      (fun _ (out : Option (CRR ℓ Pt) × CESt) => ESI qep (k + 1) rawCap mCap ptCap Bmax out.2 ∧
        ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ Bmax ∧ ∀ m', mo' = some m' → rrMsgOK (i', m')) Bmax5
  hIj : ∀ {Pij : ECtx (BktDlT ℓ Pt :: BktS1T ℓ Pt :: .prod (esTy vpT hsT) restT :: Γ0) → Prop},
    (∀ ρ, Pij ρ → ESI qep k rawCap mCap ptCap Bmax (envHd (envTl (envTl ρ))).1 ∧
      let av : Bool × CHdrCt ℓ Pt := envHd ρ
      optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen) →
    SOK Pij (bC ijComp)
      (fun _ out => ImplOutP (fun st => ESI qep (k + 1) rawCap mCap ptCap Bmax (stEs st))
        k ptCap Bmax ctOK rrMsgOK psOK out) Bmax5
  hCr : ∀ {Pcr : ECtx ((.bool : CkaT) :: .prod (esTy vpT hsT) restT :: Γ0) → Prop},
    (∀ ρ, Pcr ρ → ESI qep k rawCap mCap ptCap Bmax (envHd (envTl ρ)).1) →
    SOK Pcr (bC crComp)
      (fun _ out => ImplOutP (fun st => ESI qep (k + 1) rawCap mCap ptCap Bmax (stEs st))
        k ptCap Bmax ctOK rrMsgOK psOK out) Bmax5

private structure BktArms5 {restT retT : CkaT} {Γ0 : List CkaT}
    (qep k rawCap mCap ptCap wPtCap wLen Bmax Bmax5 : ℕ)
    (mOK : CM ℓ Pt → Prop) (Qout : MapD retT → Prop)
    (trComp : Comp OO I₁ (BktTrT ℓ Pt :: BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
        .prod (esTy vpT hsT) restT :: Γ0) retT)
    (chComp : Comp OO I₁ (BktChT ℓ Pt :: BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
        .prod (esTy vpT hsT) restT :: Γ0) retT)
    (dlComp : Comp OO I₁ (BktDlT ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
        .prod (esTy vpT hsT) restT :: Γ0) retT)
    (ijComp : Comp OO I₁ (BktDlT ℓ Pt :: BktS1T ℓ Pt :: .prod (esTy vpT hsT) restT :: Γ0) retT)
    (crComp : Comp OO I₁ (.bool :: .prod (esTy vpT hsT) restT :: Γ0) retT) : Prop where
  hTr : ∀ {Ptr : ECtx (BktTrT ℓ Pt :: BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
      .prod (esTy vpT hsT) restT :: Γ0) → Prop},
    (∀ ρ, Ptr ρ → ESI qep k rawCap mCap ptCap Bmax (envHd (envTl (envTl (envTl (envTl ρ))))).1 ∧
      mOK (envHd ρ).2.1) → SOK Ptr (bC trComp) (fun _ => Qout) Bmax5
  hCh : ∀ {Pch : ECtx (BktChT ℓ Pt :: BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
      .prod (esTy vpT hsT) restT :: Γ0) → Prop},
    (∀ ρ, Pch ρ → ESI qep k rawCap mCap ptCap Bmax (envHd (envTl (envTl (envTl (envTl ρ))))).1) →
    SOK Pch (bC chComp) (fun _ => Qout) Bmax5
  hDl : ∀ {Pdl : ECtx (BktDlT ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
      .prod (esTy vpT hsT) restT :: Γ0) → Prop},
    (∀ ρ, Pdl ρ → ESI qep k rawCap mCap ptCap Bmax (envHd (envTl (envTl (envTl ρ)))).1) →
    (∀ ρ, Pdl ρ → let av : Bool × CHdrCt ℓ Pt := envHd ρ
      optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen) →
    SOK Pdl (bC dlComp) (fun _ => Qout) Bmax5
  hIj : ∀ {Pij : ECtx (BktDlT ℓ Pt :: BktS1T ℓ Pt :: .prod (esTy vpT hsT) restT :: Γ0) → Prop},
    (∀ ρ, Pij ρ → ESI qep k rawCap mCap ptCap Bmax (envHd (envTl (envTl ρ))).1 ∧
      let av : Bool × CHdrCt ℓ Pt := envHd ρ
      optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen) →
    SOK Pij (bC ijComp) (fun _ => Qout) Bmax5
  hCr : ∀ {Pcr : ECtx ((.bool : CkaT) :: .prod (esTy vpT hsT) restT :: Γ0) → Prop},
    (∀ ρ, Pcr ρ → ESI qep k rawCap mCap ptCap Bmax (envHd (envTl ρ)).1) →
    SOK Pcr (bC crComp) (fun _ => Qout) Bmax5

private theorem bktCaseSum4 {restT retT : CkaT} {Γ0 : List CkaT}
    {qep k rawCap mCap ptCap wPtCap wLen Bmax Bmax5 : ℕ}
    {mOK : CM ℓ Pt → Prop} {Qout : MapD retT → Prop}
    {qE : Expr OO (.prod (esTy vpT hsT) restT :: Γ0) (.sum (BktS1T ℓ Pt) .bool)}
    {Ptop : ECtx (.prod (esTy vpT hsT) restT :: Γ0) → Prop}
    (hEs : ∀ ρ, Ptop ρ → ESI qep k rawCap mCap ptCap Bmax (envHd ρ).1)
    (hQ : SOK Ptop (bE qE)
      (fun _ (qv : CSMQ ℓ Pt) => match qv with
        | .inl (.inl (.inl (.inl x))) => mOK x.2.1 | .inl (.inl (.inl (.inr _))) => True
        | .inl (.inl (.inr (x : Bool × CHdrCt ℓ Pt))) => optPtBitsLe wPtCap x.2.1.2 ∧ x.2.2.2.1.1.length ≤ wLen
        | .inl (.inr (x : Bool × CHdrCt ℓ Pt)) => optPtBitsLe wPtCap x.2.1.2 ∧ x.2.2.2.1.1.length ≤ wLen
        | .inr _ => True) 0)
    {trComp : Comp OO I₁ (BktTrT ℓ Pt :: BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
        .prod (esTy vpT hsT) restT :: Γ0) retT}
    {chComp : Comp OO I₁ (BktChT ℓ Pt :: BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
        .prod (esTy vpT hsT) restT :: Γ0) retT}
    {dlComp : Comp OO I₁ (BktDlT ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
        .prod (esTy vpT hsT) restT :: Γ0) retT}
    {ijComp : Comp OO I₁ (BktDlT ℓ Pt :: BktS1T ℓ Pt :: .prod (esTy vpT hsT) restT :: Γ0) retT}
    {crComp : Comp OO I₁ (.bool :: .prod (esTy vpT hsT) restT :: Γ0) retT}
    (hA : (bhk BktArms5) qep k rawCap mCap ptCap wPtCap wLen Bmax Bmax5 mOK Qout
      trComp chComp dlComp ijComp crComp) :
    SOK Ptop (bC (.caseSum qE (.caseSum (.var .zero)
        (.caseSum (.var .zero) (.caseSum (.var .zero) trComp chComp) dlComp) ijComp) crComp))
      (fun _ => Qout) Bmax5 := by
  let tupT : CkaT := .prod (esTy vpT hsT) restT
  let Qdl (av : Bool × CHdrCt ℓ Pt) : Prop := optPtBitsLe wPtCap av.2.1.2 ∧ av.2.2.2.1.1.length ≤ wLen
  let Q3 (s : MapD (BktS3T ℓ Pt)) : Prop := match s with | .inl x => mOK x.2.1 | .inr _ => True
  let Q2 (s : MapD (BktS2T ℓ Pt)) : Prop := match s with | .inl x => Q3 x | .inr y => Qdl y
  let Q1 (s : MapD (BktS1T ℓ Pt)) : Prop := match s with | .inl x => Q2 x | .inr y => Qdl y
  have hS3 : SOK (fun (ρ : ECtx (BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt :: tupT :: Γ0)) =>
        ESI qep k rawCap mCap ptCap Bmax (envHd (envTl (envTl (envTl ρ)))).1 ∧ Q3 (envHd ρ))
      (bC (.caseSum (.var .zero) trComp chComp)) (fun _ => Qout) Bmax5 :=
    (bCaseSum Bmax5 (fun _ (x : MapD (BktTrT ℓ Pt)) => mOK x.2.1) (fun _ _ => True)
      (bNoOp (.var .zero) rfl (fun ρ h _ => by rcases ρ with _ | ⟨x, _⟩; rcases x with _ | _ <;> exact h.2))
      (hA.hTr fun _ h => ⟨h.1.1, h.2⟩) (hA.hCh fun _ h => h.1.1)) <~ (Nat.zero_add Bmax5).le
  have hS2 : SOK (fun (ρ : ECtx (BktS2T ℓ Pt :: BktS1T ℓ Pt :: tupT :: Γ0)) =>
        ESI qep k rawCap mCap ptCap Bmax (envHd (envTl (envTl ρ))).1 ∧ Q2 (envHd ρ))
      (bC (.caseSum (.var .zero) (.caseSum (.var .zero) trComp chComp) dlComp))
      (fun _ => Qout) Bmax5 :=
    (bCaseSum Bmax5 (fun _ s => Q3 s) (fun _ y => Qdl y)
      (bNoOp (.var .zero) rfl (fun ρ h _ => by rcases ρ with _ | ⟨x, _⟩; rcases x with _ | _ <;> exact h.2))
      (hS3.conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h) le_rfl)
      (hA.hDl (fun _ h => h.1.1) (fun _ h => h.2))) <~ (Nat.zero_add Bmax5).le
  have hS1 : SOK (fun (ρ : ECtx (BktS1T ℓ Pt :: tupT :: Γ0)) =>
        ESI qep k rawCap mCap ptCap Bmax (envHd (envTl ρ)).1 ∧ Q1 (envHd ρ))
      (bC (.caseSum (.var .zero) (.caseSum (.var .zero) (.caseSum (.var .zero) trComp chComp) dlComp) ijComp))
      (fun _ => Qout) Bmax5 :=
    (bCaseSum Bmax5 (fun _ s => Q2 s) (fun _ y => Qdl y)
      (bNoOp (.var .zero) rfl (fun ρ h _ => by rcases ρ with _ | ⟨x, _⟩; rcases x with _ | _ <;> exact h.2))
      (hS2.conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h) le_rfl)
      (hA.hIj fun _ h => ⟨h.1.1, h.2⟩)) <~ (Nat.zero_add Bmax5).le
  exact (bCaseSum Bmax5 (fun _ s => Q1 s) (fun _ (_ : Bool) => True)
    (hQ.conseq (fun _ h => h) (fun _ qv _ h => by rcases qv with (((_ | _) | _) | _) | _ <;> exact h) le_rfl)
    (hS1.conseq (fun _ h => ⟨hEs _ h.1, h.2⟩) (fun _ _ _ h => h) le_rfl)
    (hA.hCr fun _ h => hEs _ h.1)) <~ (Nat.zero_add Bmax5).le

/-- Unified 5-arm bucket-auth `caseSum` dispatch functor shared by `#42 redCKAAuthBucketProg` and
both `forgedMode` branches of `#45 redPRNGAuthBucketHybridProg`. -/
theorem bucketDispatch_sessOK (hMono : InvMono γOK svOK ssvOK rsvOK hsOK)
    {qep k rawCap mCap ptCap wPtCap wLen Bmax Bmax5 : ℕ}
    {mOK : CM ℓ Pt → Prop} {ctOK : CTt → Prop}
    {rrMsgOK : ℕ × CM ℓ Pt → Prop} {psOK : CPS ℓ Pt → Prop}
    {restT stT : CkaT} {Γ0 : List CkaT}
    (stEs : MapD stT → CESt)
    (wrapSt : ∀ {Γ' : List CkaT}, ReductionDsl.Var Γ' (.prod (esTy vpT hsT) restT) →
      Expr OO Γ' (esTy vpT hsT) → Expr OO Γ' stT)
    (hWrap : ∀ {Γ' : List CkaT} {P' : ECtx Γ' → Prop}
        (v : ReductionDsl.Var Γ' (.prod (esTy vpT hsT) restT)) {esE : Expr OO Γ' (esTy vpT hsT)}
        {Qes : ECtx Γ' → CESt → Prop},
      SOK P' (bE esE) Qes 0 → SOK P' (bE (wrapSt v esE)) (fun ρ st => Qes ρ (stEs st)) 0)
    (qE : Expr OO (.prod (esTy vpT hsT) restT :: Γ0) (.sum (BktS1T ℓ Pt) .bool))
    {Ptop : ECtx (.prod (esTy vpT hsT) restT :: Γ0) → Prop}
    (hEs : ∀ ρ, Ptop ρ → ESI qep k rawCap mCap ptCap Bmax (envHd ρ).1)
    (hQ : SOK Ptop (bE qE)
      (fun _ (qv : CSMQ ℓ Pt) => match qv with
        | .inl (.inl (.inl (.inl x))) => mOK x.2.1 | .inl (.inl (.inl (.inr _))) => True
        | .inl (.inl (.inr (x : Bool × CHdrCt ℓ Pt))) => optPtBitsLe wPtCap x.2.1.2 ∧ x.2.2.2.1.1.length ≤ wLen
        | .inl (.inr (x : Bool × CHdrCt ℓ Pt)) => optPtBitsLe wPtCap x.2.1.2 ∧ x.2.2.2.1.1.length ≤ wLen
        | .inr _ => True) 0)
    {trComp : Comp OO I₁ (BktTrT ℓ Pt :: BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
        .prod (esTy vpT hsT) restT :: Γ0) (.prod (bktCkaT[ckaSMR, ℓ, Pt]) stT)}
    {dlCall : Comp OO I₁ (BktDlT ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt ::
        .prod (esTy vpT hsT) restT :: Γ0) (.prod (.opt (bktCkaT[ckaRrTy, ℓ, Pt])) (esTy vpT hsT))}
    {ijComp : Comp OO I₁ (BktDlT ℓ Pt :: BktS1T ℓ Pt :: .prod (esTy vpT hsT) restT :: Γ0)
        (.prod (bktCkaT[ckaSMR, ℓ, Pt]) stT)}
    {crComp : Comp OO I₁ (.bool :: .prod (esTy vpT hsT) restT :: Γ0) (.prod (bktCkaT[ckaSMR, ℓ, Pt]) stT)}
    (hArms : (bhk BucketDispatchArms) qep k rawCap mCap ptCap wPtCap wLen Bmax Bmax5 mOK ctOK rrMsgOK
      psOK stEs trComp dlCall ijComp crComp) :
    let tupT : CkaT := .prod (esTy vpT hsT) restT
    let Γdl := BktDlT ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt :: tupT :: Γ0
    let Γch := BktChT ℓ Pt :: BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt :: tupT :: Γ0
    let chComp : Comp OO I₁ Γch (.prod (bktCkaT[ckaSMR, ℓ, Pt]) stT) :=
      .ret (.pair (.inl (.inl (.inl (.inr .none))))
        (wrapSt (.succ (.succ (.succ (.succ .zero)))) (.fst (.var (.succ (.succ (.succ (.succ .zero))))))))
    let dlComp : Comp OO I₁ Γdl (.prod (bktCkaT[ckaSMR, ℓ, Pt]) stT) :=
      .bind dlCall
        (.ret (.pair (.inl (.inl (.inr (.fst (.var .zero)))))
          (wrapSt (.succ (.succ (.succ (.succ .zero)))) (.snd (.var .zero)))))
    SOK Ptop (bC (.caseSum qE (.caseSum (.var .zero)
        (.caseSum (.var .zero) (.caseSum (.var .zero) trComp chComp) dlComp) ijComp) crComp))
      (fun _ out => ImplOutP (fun st => ESI qep (k + 1) rawCap mCap ptCap Bmax (stEs st))
        k ptCap Bmax ctOK rrMsgOK psOK out) Bmax5 := by
  intro tupT Γdl Γch chComp dlComp
  refine bktCaseSum4 (retT := .prod (bktCkaT[ckaSMR, ℓ, Pt]) stT)
    (Qout := ImplOutP (fun st => ESI qep (k + 1) rawCap mCap ptCap Bmax (stEs st))
      k ptCap Bmax ctOK rrMsgOK psOK) hEs hQ ?_
  refine ⟨fun h => hArms.hTr h, ?_, ?_, fun h => hArms.hIj h, fun h => hArms.hCr h⟩
  · intro Pch hPch
    exact (bRet (bPair bktNoneCh
      (hWrap (.succ (.succ (.succ (.succ .zero))))
        (bPR 5 (fun ρ h => (hPch ρ h).mono hMono (Nat.le_succ k)))))).conseq
      (fun _ h => h) (fun _ ⟨o, s⟩ _ ⟨ho, hs⟩ => bktImplOutP_of_none hs (Or.inr (Or.inl ho)))
      (Nat.zero_le _)
  · intro Pdl hPdlEs hPdlArg
    refine (bBind 0 (hArms.hDl hPdlEs hPdlArg) ?_) <~ (Nat.add_zero Bmax5).le
    have hOutDl : SOK (fun (ρ : ECtx (.prod (.opt (bktCkaT[ckaRrTy, ℓ, Pt])) (esTy vpT hsT) :: Γdl)) =>
          ESI qep (k + 1) rawCap mCap ptCap Bmax (envHd ρ).2 ∧
          ∀ rr, (envHd ρ).1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
            t' ≤ k + 1 ∧ i' ≤ Bmax ∧ ∀ m', mo' = some m' → rrMsgOK (i', m'))
        (bE (.inl (.inl (.inr (.fst (.var .zero))))))
        (fun _ (o : CSMR ℓ Pt) => ∃ out, o = .inl (.inl (.inr out)) ∧
          ∀ rr, out = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
            t' ≤ k + 1 ∧ i' ≤ Bmax ∧ ∀ m', mo' = some m' → rrMsgOK (i', m')) 0 :=
      bNoOp _ rfl (fun ρ h _ => by rcases ρ with _ | ⟨⟨out, _⟩, _⟩; exact ⟨out, rfl, h.2⟩)
    exact ((bRet (bPair hOutDl (hWrap (.succ (.succ (.succ (.succ .zero))))
      (Qes := fun _ es => ESI qep (k + 1) rawCap mCap ptCap Bmax es)
      (bPE 1 (.snd (.var .zero)) (·.1))))).conseq
      (fun _ h => h.2)
      (fun _ ⟨o, s⟩ _ ⟨⟨out, hEq, hout⟩, hes'⟩ => by
        subst hEq; exact ⟨hes', fun _ he => (by cases he), fun _ he => (by cases he),
          fun _ _ _ _ he => (by cases he; exact hout _ rfl _ _ _),
          fun _ _ _ _ he => (by cases he), fun _ he => (by cases he)⟩) (Nat.zero_add 0).le)

end BucketAuthFunctor

end

end Computational.Proofs.WordRAM.Session.Fig8RegimeSimCommon
