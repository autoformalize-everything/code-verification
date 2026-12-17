/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicMacros  -- proof-setup: allow-public-import PureMacroBundle and compilePureExpr/Comp appear in public signatures
public import Computational.Proofs.ReductionDsl.FsAtomicOps  -- proof-setup: allow-public-import sampleU64Comp, lHeaderExpr, exprWkTop1, signalEncodeSerOnlyExpr, and saltOfSlotAdExpr appear in public signatures
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import TEmbed, OpQTbl, RestQ, and liftE/liftC appear in public signatures
public import Computational.Proofs.ReductionDsl.OpQueryPad  -- proof-setup: allow-public-import fsCov and padRestL appear in public signatures
public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import noStbl appears in public signatures
public import Computational.Proofs.WordRAM.Compile.CanonQueries  -- proof-setup: allow-public-import GenCanonC appears in public signatures
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import compNodes appears in public signatures
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import ExprOps and CompOps appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import ExtCodeC appears in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import QueriesIn appears in public signatures
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import exactX appears in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import compQFit appears in public signatures
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import ExtCode and exprExtra appear in public signatures
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import GsuppFiniteAll appears in public signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, ValFitsW, gsupp, wireEval, and wireSpec appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import InOK appears in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import SampFn and reSampC appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import compFitsW appears in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc  -- proof-setup: allow-public-import ShortAnsNonemptyAt appears in public signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in public signatures
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ  -- proof-setup: allow-public-import NoChalInLoops appears in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import fsNatFit60, slotNatFit60, sessAllPrimCap, sessQueryMaxSlot, sessSlotAnsCap, and sessPhaseTimeSlot appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base  -- proof-setup: allow-public-import fsPadSmallTag appears in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore  -- proof-setup: allow-public-import fsSlotActualXI/XS/XF appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import IdsT, appendEnv, dynExtOps, dynInTy, elimDynComp/Red, noLIdsE/C, pureOpLiftFs, ren2, and ren3 appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsSlotCC appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import SessOK, envHd, and envTl appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsAssembly  -- proof-setup: allow-public-import fsPadIface, fsLiftRest1, and fsTblAdv appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import fsDst, fsFB, and fsHB appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import fsEMF0 appears in public signatures
public import Computational.Proofs.WordRAM.Session.FsIterSum  -- proof-setup: allow-public-import CompXBSum and sampleIdealBlocksC appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsPhaseCodec  -- proof-setup: allow-public-import slotRTSer appears in public signatures
public import Computational.Proofs.WordRAM.Session.FsSimBase  -- proof-setup: allow-public-import fsSlotPadA appears in public signatures
public import Computational.Proofs.WordRAM.Session.FsSimSlotBase  -- proof-setup: allow-public-import SlotAdBound, SlotRespOK, WireSaltCtBound, slotLiftE, and slotSiteD appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsSimSlotOps  -- proof-setup: allow-public-import wkTop1Ren appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessSendMaxSlot appears in public signatures
public import Computational.Proofs.WordRAM.Session.NatFieldsFit  -- proof-setup: allow-public-import natFieldsFit appears in public signatures
public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap  -- proof-setup: allow-public-import SessionAllPrimCap.sessAllPrimCap appears in public equality bridge
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import initPCN, handlePCN, and finishPCN appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import ProofLib.Solvers

/-!
# Shared Regime Core for `#22` Slice `s2` Dynamic `Adv1` Closers (`BankedRegimeS2Adv1Core`)

**Not trusted.** Consolidates shared `OpQuery` / `exactX` / `gsupp` / `CompXBSum` bridges, generic
op-weight query counters (`exprOpWeight` / `compOpWeight`), generic `dynInitWrap` / `dynHandleWrap`
/ `dynFinishWrap` transfer lemmas, `noLIds` / `SlotRespOK` / `fsSlot_total_time_le` bridges, and
the shared `sampleIdealComp` `SessOK` + `CompXBSum` bridge used across `pubRed`, `lWireRed`,
`lSaltRed`, `slotSaltRed`, and `slotWireRed`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (nBlocks)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes ratchetFsAdapterBudgetN)
open CryptoVerification.E2E.RAM (FsG SlotG fsQ gameOf sessionRAMTimeMax)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMWidthOK RAMWordWindow
  ansBudgetSum packBits wordsFor)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (AtomicPureOp B BV128 Comp CostedReduction Env Expr Iface Ops Sig Ty U64
  UniformSamplerTag Var atomicFsOps atomicPureOps atomicSig fsaeadPubCodec lctV liftRen lpubV
  slotAdT slotAdV slotOtccaCodec slotOtccaTargetIface toLEBytes wireSaltCtOfV wireSaltCtT
  wireSaltCtV)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureComp
  compilePureExpr)
open Computational.Proofs.ReductionDsl.FsAtomicOps (exprWkTop1 lHeaderExpr opPtEncPk opPure
  saltOfSlotAdExpr sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed guardQ inlRed liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp opFitsK wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (InOK)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (compXBSum_of_compXB
  inlR_renameM_comm noLIdsC_renameM noLIdsE_renameM slotLiftE_signalEncodeSerOnlyExpr_ok_local)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (NoChalInLoops)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (fsNatFit60 sessAllPrimCap
  sessPhaseTimeSlot sessQueryMaxSlot sessSlotAnsCap slotNatFit60)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base (fsPadSmallTag
  fsPadSmallTag_isLeft)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore (fsSlotActualXF
  fsSlotActualXI fsSlotActualXS)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv dynExtOps dynInTy elimDynComp
  elimDynRed noLIdsC noLIdsE pureOpLiftFs ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsSlotCC)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_renameM_iff
  compNodes_renameM compQFit_renameM_iff exactX_renameM_eq nat_sSup_le reSampC_elimDynComp
  reSampC_renameM wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsDst fsFB fsHB fsOtherTD fsOtherTS
  fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsEMF0)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum compXBSum_sampleIdealBlocksC envRen
  sampleIdealBlocksC sampleIdealBlocksC_gsupp_len)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (slotRTSer slotRTSer_bits_inl
  slotRTSer_bits_inr)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (encode_vec8_length nativeWire_decodeOut
  slotG_range_lawful)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (compXBSum_bind_of_finite)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsSlotPadA slotG_sigma_split)
open Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps (slotLiftE_lHeaderExpr_ok)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (SlotAdBound SlotRespOK WireSaltCtBound
  fits_bytes_of_len fits_opFitsK_of_headroom slotE slotE_opX_le slotEC slotEC_sampX_eq slotLiftC
  slotLiftE slotPadI slotSiteD valFitsW_bv128 valFitsW_idKey valFitsW_u64)
open Computational.Proofs.WordRAM.Session.FsSimSlotOps (liftC_renameM qFree_pkLitExpr
  qFree_saltOfSlotAdExpr sessOK_wkTop1 slotLiftE_letE_eq slotLiftE_pair slotLiftE_renameM
  slotLiftE_ret_of_qFree wkTop1Ren)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessSendMaxSlot)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN)

namespace Computational.Proofs.WordRAM.Session.BankedRegimeS2Adv1Core

/-! ## §1. Shared `OpQuery`, `exactX`, `gsupp`, & `CompXBSum` Bridges -/

theorem shortAnsNonemptyAt_sum_default {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {κ : Type} (G : OracleSpec κ) [BitCodec G.Domain] [OracleRangeCodec G]
    [BitCodec (Σ q', G.Range q')] [∀ gq, Inhabited (G.Range gq)]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {bG : G.Domain → ℕ}
    (hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hSplit : ∀ gq (r : G.Range gq),
      BitCodec.encode (⟨gq, r⟩ : Σ q', G.Range q') =
        BitCodec.encode gq ++ (OracleRangeCodec.codec (G := G) gq).encode r)
    (hLen : ∀ gq, ((OracleRangeCodec.codec (G := G) gq).encode default).length ≤ bG gq) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + G) (ansBudgetSum bPrim bG) := by
  rintro (pq | gq)
  · obtain ⟨a, ha⟩ := hNE pq
    exact ⟨a, (shortAnsAt_sum_inl_iff (sessPrimSpec ℓ Pt) G bPrim bG pq a).2 ha⟩
  · refine ⟨default, (shortAnsAt_sum_inr_iff (sessPrimSpec ℓ Pt) G bPrim bG gq default).2 ?_⟩
    show (BitCodec.encode (⟨gq, default⟩ : Σ q', G.Range q')).length ≤
      (BitCodec.encode gq).length + bG gq
    rw [hSplit gq default, List.length_append]
    exact Nat.add_le_add_left (hLen gq) _

theorem natFieldsFit_fs_of_natFit60 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (t : (FsG Pt ℓ).Domain) (h : fsNatFit60 t) :
    natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t := by
  have h60 : 2 ^ 60 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 2 ^ 60 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  rcases t with (((((⟨h0, p, _⟩ | ⟨h0, ⟨p0, _⟩, ⟨p1, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨h0, c⟩) | ⟨h0, c⟩)
  · dsimp only [fsNatFit60] at h; dsimp only [natFieldsFit, fsaeadPubCodec, lpubV]
    exact ⟨⟨lt_trans h h60, by cases h0.2 <;> trivial⟩,
      ⟨trivial, trivial, trivial, by cases p.addrs <;> trivial⟩, trivial⟩
  · dsimp only [fsNatFit60] at h; dsimp only [natFieldsFit, fsaeadPubCodec, lpubV]
    exact ⟨⟨lt_trans h h60, by cases h0.2 <;> trivial⟩,
      ⟨⟨trivial, trivial, trivial, by cases p0.addrs <;> trivial⟩, trivial⟩,
      ⟨⟨trivial, trivial, trivial, by cases p1.addrs <;> trivial⟩, trivial⟩⟩
  · trivial
  · trivial
  · dsimp only [fsNatFit60] at h; dsimp only [natFieldsFit, fsaeadPubCodec, lctV, wireSaltCtV]
    exact ⟨⟨lt_trans h.1 h60, by cases h0.2 <;> trivial⟩,
      lt_trans h.2 h60, ⟨trivial, trivial⟩, trivial⟩
  · dsimp only [fsNatFit60] at h; dsimp only [natFieldsFit, fsaeadPubCodec, lctV, wireSaltCtV]
    exact ⟨⟨lt_trans h.1 h60, by cases h0.2 <;> trivial⟩,
      lt_trans h.2 h60, ⟨trivial, trivial⟩, trivial⟩

theorem natFieldsFit_slot_of_natFit60 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (t : (SlotG Pt ℓ).Domain) (h : slotNatFit60 t) :
    natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t := by
  have h60 : 2 ^ 60 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 2 ^ 60 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  rcases t with ⟨a, _⟩ | ⟨a, _⟩
  · dsimp only [slotNatFit60] at h
    dsimp only [natFieldsFit, slotOtccaCodec, slotAdV, ReductionDsl.fig8PubAdV, lpubV]
    exact ⟨⟨lt_trans h.1 h60, ⟨lt_trans h.2 h60, by cases a.2.1.2 <;> trivial⟩,
      trivial, trivial, trivial, by cases a.2.2.addrs <;> trivial⟩, trivial⟩
  · dsimp only [slotNatFit60] at h
    dsimp only [natFieldsFit, slotOtccaCodec, slotAdV, ReductionDsl.fig8PubAdV, lpubV, wireSaltCtV]
    exact ⟨⟨lt_trans h.1 h60, ⟨lt_trans h.2 h60, by cases a.2.1.2 <;> trivial⟩,
      trivial, trivial, trivial, by cases a.2.2.addrs <;> trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem liftRen_comp {S : Sig} {Γ Δ Ε : List (Ty S)} {a : Ty S}
    (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) :
    (fun ⦃_⦄ v => liftRen (a := a) ξ₂ (liftRen ξ₁ v)) = liftRen (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  funext _ v; cases v <;> rfl

theorem expr_renameM_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ Ε : List (Ty S)} {t : Ty S} (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) (e : Expr O Γ t),
      (e.renameM ξ₁).renameM ξ₂ = e.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  intro Γ Δ Ε t ξ₁ ξ₂ e
  induction e generalizing Δ Ε <;> simp only [Expr.renameM, liftRen_comp, *]

theorem comp_renameM_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ Ε : List (Ty S)} {t : Ty S} (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) (c : Comp O I Γ t),
      (c.renameM ξ₁).renameM ξ₂ = c.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  intro Γ Δ Ε t ξ₁ ξ₂ c
  induction c generalizing Δ Ε <;>
    simp only [Comp.renameM, expr_renameM_renameM, liftRen_comp, *]

theorem qFree_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (tbl : OpQTbl O T) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      qFree tbl (e.renameM ξ) = qFree tbl e := by
  intro Γ Δ t ξ e; induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

theorem liftE_of_qFree_eq {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I : Iface S T₁) (Emb : TEmbed T₁ T₂)
    (tbl : OpQTbl O T₂) (stbl : SampQTbl I T₂) {Γ : List (Ty S)} {u : Ty S}
    (e : Expr O Γ u) (hq : qFree tbl e = true) : liftE I Emb tbl stbl e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
    have ho : (tbl o).isSome = false := by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
    dsimp only [liftE, guardQ]; simp only [ho, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
  | _ => dsimp only [liftE, guardQ]; simp only [hq, ↓reduceIte]

theorem queries_inlR_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (r : RestQ S T) (wQ : (Iface.addRest I r).Tag → ℕ)
    (wS : (Iface.addRest I r).smp.Samp → ℕ) :
    ∀ {Γ t} (c : Comp O I Γ t),
      (Comp.inlR I r c).queries wQ wS = c.queries (fun g => wQ (.inl g)) wS := by
  intro _ _ c; induction c <;> simp only [Comp.inlR, Comp.queries, *]

theorem queries_renameM_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (wQ : I.Tag → ℕ) (wS : I.smp.Samp → ℕ) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    (c.renameM ξ).queries wQ wS = c.queries wQ wS := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.queries, *]

theorem guardQ_queries_le {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T} (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I Γ t) (wt : I.Tag → ℕ) :
    (guardQ tbl e c).queries wt (fun _ => 0) ≤ c.queries wt (fun _ => 0) := by
  unfold guardQ; split <;> [exact Nat.zero_le _; exact le_rfl]

theorem queriesIn_inlR_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (r : RestQ S T) (U : (Iface.addRest I r).Tag → Prop) :
    ∀ {Γ t} (c : Comp O I Γ t),
      QueriesIn U (Comp.inlR I r c) ↔ QueriesIn (fun g => U (.inl g)) c := by
  intro _ _ c; induction c <;> simp only [Comp.inlR, QueriesIn, *]

theorem noChalInLoops_inlR_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (r : RestQ S T) (U : (Iface.addRest I r).Tag → Prop) :
    ∀ {Γ t} (c : Comp O I Γ t),
      NoChalInLoops U (Comp.inlR I r c) ↔ NoChalInLoops (fun g => U (.inl g)) c := by
  intro _ _ c
  induction c with
  | ret _ | sample _ _ | query _ _ => simp only [Comp.inlR, NoChalInLoops]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [Comp.inlR, NoChalInLoops, ih1, ih2]
  | iter _ _ b _ | findM _ _ b _ | anyM _ _ b _ | mapM _ _ b _
  | consumeFirstM _ _ b _ _ | foldM _ _ _ b _ =>
    exact queriesIn_inlR_iff I r U b

theorem queriesIn_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {U₁ U₂ : I.Tag → Prop} (h : ∀ g, U₁ g → U₂ g) :
    ∀ {Γ t} (c : Comp O I Γ t), QueriesIn U₁ c → QueriesIn U₂ c := by
  intro _ _ c hc; induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => exact h g hc
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    exact ⟨i1 hc.1, i2 hc.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

theorem queriesIn_isLeft_of_fsPadSmallTag {ℓ : ℕ} {Pt : Type} [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ιW : Type} {W : OracleSpec ιW}
    {I_R : Iface (atomicSig ℓ Pt) (unifSpec + W)} {Γ t}
    (c : Comp (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I_R) Γ t)
    (hc : QueriesIn (fun g => fsPadSmallTag g = true) c) :
    QueriesIn (fun g => Sum.isLeft g = true) c :=
  queriesIn_mono (fun _ hg => fsPadSmallTag_isLeft hg) c hc

theorem compQFit_of_queriesIn_shared {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (U : I.Tag → Prop) (hUQ : ∀ g x, U g → Q g x) :
    ∀ {Γ t} (c : Comp O I Γ t) (ρ : Env Γ), QueriesIn U c → compQFit A Q c ρ := by
  intro _ _ c; induction c with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => intro ρ hc; exact hUQ g (e.eval ρ) hc
  | bind _ _ i1 i2 => intro ρ hc; exact ⟨i1 ρ hc.1, fun x _ => i2 (.cons x ρ) hc.2⟩
  | ite b _ _ i1 i2 =>
    intro ρ hc; dsimp only [compQFit]; cases hb : b.eval ρ <;>
      [exact i2 ρ hc.2; exact i1 ρ hc.1]
  | caseOpt e _ _ i1 i2 =>
    intro ρ hc; dsimp only [compQFit]; cases he : e.eval ρ <;>
      [exact i1 ρ hc.1; exact i2 (.cons _ ρ) hc.2]
  | caseSum e _ _ i1 i2 =>
    intro ρ hc; dsimp only [compQFit]; cases he : e.eval ρ <;>
      [exact i1 (.cons _ ρ) hc.1; exact i2 (.cons _ ρ) hc.2]
  | iter _ _ _ ih => intro ρ hc _ _ a _; exact ih (.cons a ρ) hc
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    intro ρ hc x _; exact ih (.cons x ρ) hc
  | foldM _ _ _ _ ih => intro ρ hc _ _ x _ a _; exact ih (.cons x (.cons a ρ)) hc

theorem fsTblAdv_postE_renameM (ℓ : ℕ) (Pt : Type) [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ιW : Type} (W : OracleSpec ιW)
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : (fsTblAdv ℓ Pt C encT W o).isSome = true)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (((fsTblAdv ℓ Pt C encT W o).get h).postE Γ).renameM (liftRen (liftRen ξ)) =
      ((fsTblAdv ℓ Pt C encT W o).get h).postE Δ := by
  rcases o with _ | (⟨⟩ | sop)
  · exact Bool.noConfusion h
  · rfl
  · cases sop <;> rfl

theorem costedRed_heq_parts {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T : OracleSpec ι₁} {I : Iface S T} {G : OracleSpec ι₂} {gc : ReductionDsl.GameCodec S G}
    {rIn rOut aIn aOut : Ty S} {R₁ R₂ : CostedReduction O I G gc rIn rOut aIn aOut} (h : R₁ = R₂) :
    HEq R₁.init R₂.init ∧ HEq R₁.handle R₂.handle ∧ HEq R₁.finish R₂.finish := by
  subst h; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

theorem costedRed_parts_eq {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T : OracleSpec ι₁} {I : Iface S T} {G : OracleSpec ι₂} {gc : ReductionDsl.GameCodec S G}
    {rIn rOut aIn aOut : Ty S} {σ : Ty S}
    {R₁ R₂ : CostedReduction O I G gc rIn rOut aIn aOut}
    {h₁ : R₁.σ = σ} {h₂ : R₂.σ = σ} (h : R₁ = R₂) :
    h₁ ▸ R₁.init = h₂ ▸ R₂.init ∧
    h₁ ▸ R₁.handle = h₂ ▸ R₂.handle ∧
    h₁ ▸ R₁.finish = h₂ ▸ R₂.finish := by
  subst h; exact ⟨rfl, rfl, rfl⟩

theorem sessAllPrimCap_eq_local (ℓ : ℕ) (o : SessionPrim.SessOp) :
    Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ o =
      sessAllPrimCap ℓ o := by
  rcases o with s | g | p | _ | _ | c | _
  · cases s <;> rfl
  · cases g <;> rfl
  · cases p <;> rfl
  · rfl
  · rfl
  · cases c <;> rfl
  · rfl

theorem inOK_fsHB_of_slot_le {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) {bs : List Bool}
    (hbs : bs.length ≤ sessQueryMaxSlot ℓ n) : InOK w (fsHB ℓ n) bs := by
  have hw0 := pos_of_ramWordWindow hWin; have hw64 := hWin.1; have hw192 := hWin.2
  have hfit :=
    Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hle : sessQueryMaxSlot ℓ n ≤ 1024 * w *
      (Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot ℓ n +
        48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    dsimp only [sessQueryMaxSlot,
      Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot]
    nlinarith
  have hpk : (packBits w bs).length = wordsFor w bs.length :=
    Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw0 bs
  dsimp only [wordsFor] at hpk; rw [ite_eq_right (by omega : ¬ w = 0)] at hpk
  have hdiv : (bs.length + w - 1) / w ≤ (bs.length + 191) / 64 :=
    (Nat.div_le_div_right (by omega)).trans (Nat.div_le_div_left hw64 (by decide))
  refine ⟨lt_of_le_of_lt (hbs.trans hle) hfit, ?_⟩
  dsimp only [fsHB, fsFB, sessQueryMaxSlot,
    Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot] at hbs ⊢
  clear * - hpk hdiv hbs hw64 hw192; bound_solve

theorem if_true_eq_local {α : Type} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

theorem sSup_image_le {α : Type} {s : Set α} (f : α → ℕ) (M : ℕ)
    (hf : ∀ x ∈ s, f x ≤ M) : sSup (f '' s) ≤ M :=
  csSup_le' (by rintro _ ⟨x, hx, rfl⟩; exact hf x hx)

theorem noChalInLoops_of_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {U₁ U₂ : I.Tag → Prop} (h : ∀ g, U₁ g = U₂ g) {Γ t} {c : Comp O I Γ t}
    (hc : NoChalInLoops U₁ c) : NoChalInLoops U₂ c :=
  (funext h) ▸ hc

theorem queriesIn_of_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {U₁ U₂ : I.Tag → Prop} (h : ∀ g, U₁ g = U₂ g) {Γ t} {c : Comp O I Γ t}
    (hc : QueriesIn U₁ c) : QueriesIn U₂ c :=
  (funext h) ▸ hc

theorem queries_congr_wQ {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w₁ w₂ : I.Tag → ℕ} (h : ∀ g, w₁ g = w₂ g) (wS : I.smp.Samp → ℕ) {Γ t} (c : Comp O I Γ t) :
    c.queries w₁ wS = c.queries w₂ wS := by
  rw [funext h]

theorem compQFit_of_q_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop} (h : ∀ g x, Q₁ g x = Q₂ g x)
    {Γ t} {c : Comp O I Γ t} {ρ : Env Γ} (hc : compQFit A Q₁ c ρ) : compQFit A Q₂ c ρ :=
  (funext₂ h) ▸ hc

theorem compQFit_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (h : ∀ g x, Q₁ g x → Q₂ g x) :
    ∀ {Γ t} (c : Comp O I Γ t) (ρ : Env Γ), compQFit A Q₁ c ρ → compQFit A Q₂ c ρ := by
  intro _ _ c; induction c with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => intro ρ hc; exact h g (e.eval ρ) hc
  | bind _ _ ih1 ih2 => intro ρ ⟨h1, h2⟩; exact ⟨ih1 ρ h1, fun x hx => ih2 (.cons x ρ) (h2 x hx)⟩
  | ite b _ _ ih1 ih2 =>
    intro ρ hc; dsimp only [compQFit] at hc ⊢
    cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    · exact ih2 ρ hc
    · exact ih1 ρ hc
  | caseOpt e _ _ ih1 ih2 =>
    intro ρ hc; dsimp only [compQFit] at hc ⊢
    cases he : e.eval ρ <;> simp only [he] at hc ⊢
    · exact ih1 ρ hc
    · exact ih2 (.cons _ ρ) hc
  | caseSum e _ _ ih1 ih2 =>
    intro ρ hc; dsimp only [compQFit] at hc ⊢
    cases he : e.eval ρ <;> simp only [he] at hc ⊢
    · exact ih1 (.cons _ ρ) hc
    · exact ih2 (.cons _ ρ) hc
  | iter _ _ _ ih => intro ρ hc j hj a ha; exact ih (.cons a ρ) (hc j hj a ha)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    intro ρ hc x hx; exact ih (.cons x ρ) (hc x hx)
  | foldM _ _ _ _ ih =>
    intro ρ hc j hj x hx a ha; exact ih (.cons x (.cons a ρ)) (hc j hj x hx a ha)

theorem genCanonC_of_q_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (wireSpec I).Domain] [BitCodec (Σ q : (wireSpec I).Domain, (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop} (h : ∀ g x, Q₁ g x = Q₂ g x)
    {qBuf w enc A B code len req Γ t} {X : Env Γ → ℕ} {c : Comp O I Γ t}
    (hc : GenCanonC P Q₁ qBuf w enc A B code len req X c) :
    GenCanonC P Q₂ qBuf w enc A B code len req X c :=
  (funext₂ h) ▸ hc

theorem compXBSum_of_comp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I} {Γ t} {c₁ c₂ : Comp O I Γ t}
    {X : Env Γ → ℕ} (hEq : c₁ = c₂) (h : CompXBSum A E EC c₂ X) : CompXBSum A E EC c₁ X := by
  subst hEq; exact h

theorem mem_gsupp_wireEval_congr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {Γ t} {c₁ c₂ : Comp O J Γ t} (h : c₁ = c₂) {ρ : Env Γ}
    {v : t.denote} (hv : v ∈ gsupp J A (wireEval c₁ ρ)) : v ∈ gsupp J A (wireEval c₂ ρ) :=
  h ▸ hv

theorem exactX_bind_ret_zero_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ t u} (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) (he : exprExtra E e ρ = 0) :
    exactX A E EC (.bind (.ret e) k) ρ ≤ exactX A E EC k (.cons (e.eval ρ) ρ) := by
  dsimp only [exactX, wireEval]; rw [he, Nat.zero_add]
  apply nat_sSup_le; rintro _ ⟨x, hx, rfl⟩; rw [mem_gsupp_pure hx]

theorem exactX_bind_ret_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {Γ a b} (e : Expr O Γ a)
    (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (M : ℕ) (he : exprExtra E e ρ = 0)
    (hk : exactX A E EC k (.cons (e.eval ρ) ρ) ≤ M) :
    exactX A E EC (.bind (.ret e) k) ρ ≤ M :=
  (exactX_bind_ret_zero_le A E EC e k ρ he).trans hk

theorem exactX_bind_ret_val_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {Γ a b}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (v : a.denote) (M : ℕ)
    (he : exprExtra E e ρ = 0) (hv : e.eval ρ = v) (hk : exactX A E EC k (.cons v ρ) ≤ M) :
    exactX A E EC (.bind (.ret e) k) ρ ≤ M :=
  exactX_bind_ret_le A E EC e k ρ M he (hv.symm ▸ hk)

theorem exactX_bind_ret_add_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {Γ a b}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (M₁ M₂ : ℕ)
    (he : exprExtra E e ρ ≤ M₁) (hk : exactX A E EC k (.cons (e.eval ρ) ρ) ≤ M₂) :
    exactX A E EC (.bind (.ret e) k) ρ ≤ M₁ + M₂ :=
  Nat.add_le_add he (sSup_image_le _ M₂ fun _ hx => by cases mem_gsupp_pure hx; exact hk)

theorem exactX_bind_ret_add_any_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {Γ a b}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (M₁ M₂ : ℕ)
    (he : exprExtra E e ρ ≤ M₁) (hk : ∀ v : a.denote, exactX A E EC k (.cons v ρ) ≤ M₂) :
    exactX A E EC (.bind (.ret e) k) ρ ≤ M₁ + M₂ :=
  exactX_bind_ret_add_le A E EC e k ρ M₁ M₂ he (hk _)

theorem exactX_bind_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {Γ a b} (c : Comp O I Γ a)
    (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (M₁ M₂ : ℕ) (hc : exactX A E EC c ρ ≤ M₁)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), exactX A E EC k (.cons x ρ) ≤ M₂) :
    exactX A E EC (.bind c k) ρ ≤ M₁ + M₂ :=
  Nat.add_le_add hc (sSup_image_le _ M₂ hk)

theorem exactX_caseOpt_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {Γ a b} (e : Expr O Γ a.opt)
    (n : Comp O I Γ b) (s : Comp O I (a :: Γ) b) (ρ : Env Γ) (M : ℕ)
    (he : exprExtra E e ρ = 0) (hn : e.eval ρ = none → exactX A E EC n ρ ≤ M)
    (hs : ∀ v, e.eval ρ = some v → exactX A E EC s (.cons v ρ) ≤ M) :
    exactX A E EC (.caseOpt e n s) ρ ≤ M := by
  dsimp only [exactX]; rw [he, zero_add]
  cases h : e.eval ρ with | none => exact hn h | some v => exact hs v h

theorem exactX_bind_ret_sfx_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {Γ a b}
    (c : Comp O I Γ a) (e : Expr O (a :: Γ) b) (ρ : Env Γ) (M : ℕ)
    (hc : exactX A E EC c ρ ≤ M) (he : ∀ x, exprExtra E e (.cons x ρ) = 0) :
    exactX A E EC (.bind c (.ret e)) ρ ≤ M :=
  (Nat.add_le_add hc (sSup_image_le _ 0 fun x _ => (he x).le)).trans (Nat.add_zero M).le

theorem exactX_ite_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {Γ a} (b : Expr O Γ .bool)
    (c₁ c₂ : Comp O I Γ a) (ρ : Env Γ) (M : ℕ)
    (ht : b.eval ρ = true → exprExtra E b ρ + exactX A E EC c₁ ρ ≤ M)
    (hf : b.eval ρ = false → exprExtra E b ρ + exactX A E EC c₂ ρ ≤ M) :
    exactX A E EC (.ite b c₁ c₂) ρ ≤ M := by
  dsimp only [exactX]; cases hb : b.eval ρ
  · simpa [hb] using hf hb
  · simpa [hb] using ht hb

theorem of_mem_gsupp_bind_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {Γ a b} (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ)
    (x : a.denote) (v : b.denote) {P : Prop} (hx : e.eval ρ = x)
    (hk : v ∈ gsupp I A (wireEval k (.cons x ρ)) → P) :
    v ∈ gsupp I A (wireEval (.bind (.ret e) k) ρ) → P :=
  fun hv => hk (hx ▸ (pure_bind (e.eval ρ) (fun z => wireEval k (.cons z ρ)) ▸ hv))

theorem of_mem_gsupp_bind_any {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {Γ a b} (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ)
    (v : b.denote) {P : Prop} (hk : ∀ x, v ∈ gsupp I A (wireEval k (.cons x ρ)) → P) :
    v ∈ gsupp I A (wireEval (.bind c k) ρ) → P :=
  fun hv => let ⟨x, _, hv'⟩ := mem_gsupp_bind (I := I) (A := A) hv; hk x hv'

theorem wireEval_ite_cases {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {Γ a} (b : Expr O Γ .bool) (c₁ c₂ : Comp O I Γ a) (ρ : Env Γ)
    (v : a.denote) {P : Prop}
    (ht : b.eval ρ = true → v ∈ gsupp I A (wireEval c₁ ρ) → P)
    (hf : b.eval ρ = false → v ∈ gsupp I A (wireEval c₂ ρ) → P) :
    v ∈ gsupp I A (wireEval (.ite b c₁ c₂) ρ) → P := by
  dsimp only [wireEval]; cases hb : b.eval ρ <;> intro hv
  · exact hf hb (by simpa [hb] using hv)
  · exact ht hb (by simpa [hb] using hv)

theorem gsupp_ret_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ) :
    gsupp I A (wireEval (.ret (O := O) (I := I) e) ρ) = {e.eval ρ} :=
  Set.ext fun _ => by simp [wireEval, gsupp]

theorem gsupp_bind_eq {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (f : α → OracleComp (unifSpec + wireSpec I) β) :
    gsupp I A (oa >>= f) = {y | ∃ x ∈ gsupp I A oa, y ∈ gsupp I A (f x)} := by
  refine Set.ext fun y => ⟨fun hy => mem_gsupp_bind hy, ?_⟩
  rintro ⟨x, hx, hy⟩
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
    mem_support_bind_iff] at hx hy ⊢
  exact ⟨some x, hx, hy⟩

theorem gsupp_wireEval_query_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (g : I.Tag) {Γ : List (Ty S)} (e : Expr O Γ (I.dom g))
    (ρ : Env Γ) :
    gsupp I A (wireEval (.query (O := O) (I := I) g e) ρ) = {y | A g (e.eval ρ) y} := by
  dsimp only [wireEval]
  exact Set.Subset.antisymm (gsupp_query_inr_subset A g (e.eval ρ))
    (fun y hy => mem_gsupp_query A g (e.eval ρ) y hy)

/-! ## §2. Generic `dynInitWrap` / `dynHandleWrap` / `dynFinishWrap` Shell Transfer -/

theorem ren2_env_eq {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    {x x' : a.denote} {y y' : b.denote} (ρ : Env Γ)
    (hx : x' = x := by rfl) (hy : y' = y := by rfl) :
    ∀ ⦃u⦄ (v : Var [a, b] u),
      (Env.cons x' (Env.cons y' ρ)).get (ren2 v) = (appendEnv (.cons x .nil) (.cons y .nil)).get v := by
  subst hx; subst hy; rintro _ (_ | _ | v) <;> first | rfl | exact nomatch v

theorem ren3_env_eq {S : Sig} {a b c : Ty S} {Γ : List (Ty S)}
    {x x' : a.denote} {y y' : b.denote} {z z' : c.denote} (ρ : Env Γ)
    (hx : x' = x := by rfl) (hy : y' = y := by rfl) (hz : z' = z := by rfl) :
    ∀ ⦃u⦄ (v : Var [a, b, c] u),
      (Env.cons x' (Env.cons y' (Env.cons z' ρ))).get (ren3 v) =
        (appendEnv (.cons x (.cons y .nil)) (.cons z .nil)).get v := by
  subst hx; subst hy; subst hz; rintro _ (_ | _ | _ | v) <;> first | rfl | exact nomatch v

@[expose] def dynInitWrap {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {rIn σ₀ : Ty (atomicSig ℓ Pt)}
    (cI : Comp O I [rIn, IdsT ℓ Pt] (.prod .unit σ₀)) :
    Comp O I [dynInTy rIn] (.prod .unit (.prod σ₀ (IdsT ℓ Pt))) :=
  .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
    (.bind (cI.renameM ren2) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))

@[expose] def dynHandleWrap {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (cH : Comp O I [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀)) :
    Comp O I [.prod σ₀ (IdsT ℓ Pt), Q] (.prod R (.prod σ₀ (IdsT ℓ Pt))) :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
    (.bind (cH.renameM ren3) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))

@[expose] def dynFinishWrap {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {σ₀ aOut out : Ty (atomicSig ℓ Pt)}
    (cF : Comp O I [σ₀, aOut, IdsT ℓ Pt] out) :
    Comp O I [.prod σ₀ (IdsT ℓ Pt), aOut] out :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) (cF.renameM ren3)))

theorem elimDynRed_fsLiftRest1_eqs {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)}
    (C : Crypto) (encT : Pt → PublicKey) (f : SampFn I)
    (X₀ : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I G Cd rIn .unit .bool .bool) :
    let L := pureOpLiftFs ℓ Pt C encT; let I_R := reSampI I f
    let R₀ := fsLiftRest1 ℓ Pt C encT W I_R (reSampR f (elimDynRed L X₀))
    let I_op := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I_R)
    let restL := padRestL ℓ Pt W fsCov
    R₀.init = dynInitWrap (Comp.inlR I_op restL (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (fsTblAdv ℓ Pt C encT W) (noStbl I_R) (elimDynComp L (reSampC f X₀.init)))) ∧
    R₀.handle = dynHandleWrap (Comp.inlR I_op restL (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (fsTblAdv ℓ Pt C encT W) (noStbl I_R) (elimDynComp L (reSampC f X₀.handle)))) ∧
    R₀.finish = dynFinishWrap (Comp.inlR I_op restL (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (fsTblAdv ℓ Pt C encT W) (noStbl I_R) (elimDynComp L (reSampC f X₀.finish)))) := by
  intro L I_R R₀ I_op restL
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [R₀, dynInitWrap, dynHandleWrap, dynFinishWrap, elimDynRed, fsLiftRest1,
      liftRestRed, liftRed, reSampR, inlRed, Expr.v0, Expr.v1, Expr.v2, Expr.v3, reSampC, liftC,
      Comp.inlR]
     simp only [liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.inlR]
     rw [reSampC_renameM, liftC_renameM _ _ _ _ (fsTblAdv_postE_renameM ℓ Pt C encT W),
       inlR_renameM_comm, reSampC_elimDynComp])

theorem dynWrap_cost_nodes_queries {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn σ₀ Q R aOut out : Ty (atomicSig ℓ Pt)} (wt : I.Tag → ℕ)
    (cI : Comp O I [rIn, IdsT ℓ Pt] (.prod .unit σ₀))
    (cH : Comp O I [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀))
    (cF : Comp O I [σ₀, aOut, IdsT ℓ Pt] out) :
    ((dynInitWrap cI).cost ≤ cI.cost + 20 ∧ (dynHandleWrap cH).cost ≤ cH.cost + 20 ∧
      (dynFinishWrap cF).cost ≤ cF.cost + 20) ∧
    (compNodes (dynInitWrap cI) ≤ compNodes cI + 30 ∧
      compNodes (dynHandleWrap cH) ≤ compNodes cH + 30 ∧
      compNodes (dynFinishWrap cF) ≤ compNodes cF + 30) ∧
    ((dynInitWrap cI).queries wt (fun _ => 0) = cI.queries wt (fun _ => 0) ∧
      (dynHandleWrap cH).queries wt (fun _ => 0) = cH.queries wt (fun _ => 0) ∧
      (dynFinishWrap cF).queries wt (fun _ => 0) = cF.queries wt (fun _ => 0)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    dsimp only [dynInitWrap, dynHandleWrap, dynFinishWrap, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      Comp.cost, Expr.cost, compNodes, exprNodes, Comp.queries]
    try rw [Comp.renameM_cost]
    try rw [compNodes_renameM]
    try rw [queries_renameM_eq]
    omega

theorem exactX_dynInitWrap_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {rIn σ₀ : Ty (atomicSig ℓ Pt)}
    (cI : Comp O I [rIn, IdsT ℓ Pt] (.prod .unit σ₀)) (idA idB : IdentityKey) (x0 : rIn.denote) :
    exactX A E EC (dynInitWrap cI) (.cons ((idA, idB), x0) .nil) ≤
      exactX A E EC cI (appendEnv (.cons x0 .nil) (.cons (idA, idB) .nil)) := by
  dsimp only [dynInitWrap]
  refine (exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
    ((exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans ?_)
  dsimp only [exactX]
  rw [exactX_renameM_eq _ _ _ _ _ (ρ₁ := appendEnv (.cons x0 .nil) (.cons (idA, idB) .nil))
    (ren2_env_eq _)]
  refine (Nat.add_le_add_left (m := 0) ?_ _).trans (Nat.add_zero _).le
  apply nat_sSup_le; rintro _ ⟨_, _, rfl⟩; exact le_rfl

theorem exactX_dynHandleWrap_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (cH : Comp O I [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀))
    (st : σ₀.denote) (qv : Q.denote) (idA idB : IdentityKey) :
    exactX A E EC (dynHandleWrap cH) (.cons (st, (idA, idB)) (.cons qv .nil)) ≤
      exactX A E EC cH (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil)) := by
  dsimp only [dynHandleWrap]
  refine (exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
    ((exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
      ((exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans ?_))
  dsimp only [exactX]
  rw [exactX_renameM_eq _ _ _ _ _ (ρ₁ := appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))
    (ren3_env_eq _)]
  refine (Nat.add_le_add_left (m := 0) ?_ _).trans (Nat.add_zero _).le
  apply nat_sSup_le; rintro _ ⟨_, _, rfl⟩; exact le_rfl

theorem exactX_dynFinishWrap_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {σ₀ aOut out : Ty (atomicSig ℓ Pt)}
    (cF : Comp O I [σ₀, aOut, IdsT ℓ Pt] out)
    (st : σ₀.denote) (b : aOut.denote) (idA idB : IdentityKey) :
    exactX A E EC (dynFinishWrap cF) (.cons (st, (idA, idB)) (.cons b .nil)) ≤
      exactX A E EC cF (appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil)) := by
  dsimp only [dynFinishWrap]
  refine (exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
    ((exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
      ((exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans ?_))
  rw [exactX_renameM_eq _ _ _ _ _ (ρ₁ := appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil))
    (ren3_env_eq _)]

theorem mem_gsupp_dynInitWrap {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) {rIn σ₀ : Ty (atomicSig ℓ Pt)}
    (cI : Comp O I [rIn, IdsT ℓ Pt] (.prod .unit σ₀)) (idA idB : IdentityKey) (x0 : rIn.denote)
    {v : (Ty.prod .unit (.prod σ₀ (IdsT ℓ Pt))).denote}
    (hv : v ∈ gsupp I A (wireEval (dynInitWrap cI) (.cons ((idA, idB), x0) .nil))) :
    ∃ v0 ∈ gsupp I A (wireEval cI (appendEnv (.cons x0 .nil) (.cons (idA, idB) .nil))),
      v = (v0.1, (v0.2, (idA, idB))) := by
  dsimp only [dynInitWrap, wireEval] at hv
  obtain ⟨_, h1, hv1⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure h1
  obtain ⟨_, h2, hv2⟩ := mem_gsupp_bind hv1; cases mem_gsupp_pure h2
  obtain ⟨v0, hv0, hv3⟩ := mem_gsupp_bind hv2; cases mem_gsupp_pure hv3
  rw [wireEval_renameM_eq _ _ (ρ₁ := appendEnv (.cons x0 .nil) (.cons (idA, idB) .nil))
    (ren2_env_eq _)] at hv0
  exact ⟨v0, hv0, rfl⟩

theorem mem_gsupp_dynHandleWrap {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (cH : Comp O I [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀))
    (st : σ₀.denote) (qv : Q.denote) (idA idB : IdentityKey)
    {v : (Ty.prod R (.prod σ₀ (IdsT ℓ Pt))).denote}
    (hv : v ∈ gsupp I A (wireEval (dynHandleWrap cH) (.cons (st, (idA, idB)) (.cons qv .nil)))) :
    ∃ v0 ∈ gsupp I A (wireEval cH (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))),
      v = (v0.1, (v0.2, (idA, idB))) := by
  dsimp only [dynHandleWrap, wireEval] at hv
  obtain ⟨_, h1, hv1⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure h1
  obtain ⟨_, h2, hv2⟩ := mem_gsupp_bind hv1; cases mem_gsupp_pure h2
  obtain ⟨_, h3, hv3⟩ := mem_gsupp_bind hv2; cases mem_gsupp_pure h3
  obtain ⟨v0, hv0, hv4⟩ := mem_gsupp_bind hv3; cases mem_gsupp_pure hv4
  rw [wireEval_renameM_eq _ _ (ρ₁ := appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))
    (ren3_env_eq _)] at hv0
  exact ⟨v0, hv0, rfl⟩

theorem valFitsW_idsT_shared {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (ids : IdentityKey × IdentityKey) : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) ids :=
  ⟨valFitsW_idKey hw64 ids.1, valFitsW_idKey hw64 ids.2⟩

theorem compFitsW_dynInitWrap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (hw64 : 64 ≤ w)
    (A : AnsPred I) {rIn σ₀ : Ty (atomicSig ℓ Pt)}
    (cI : Comp O I [rIn, IdsT ℓ Pt] (.prod .unit σ₀)) (idA idB : IdentityKey) (x0 : rIn.denote)
    (hx0Fit : ValFitsW w (aEnc ℓ Pt) rIn x0)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A cI (appendEnv (.cons x0 .nil) (.cons (idA, idB) .nil))) :
    compFitsW w (aEnc ℓ Pt) A (dynInitWrap cI) (.cons ((idA, idB), x0) .nil) := by
  have hIdsFit := valFitsW_idsT_shared (ℓ := ℓ) (Pt := Pt) hw64 (idA, idB)
  dsimp only [dynInitWrap, compFitsW]
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨hIdsFit, trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨hx0Fit, ?_, fun v0 hv0 => ?_⟩
  · rw [compFitsW_renameM_iff _ _ _ _ _ (ρ₁ := appendEnv (.cons x0 .nil) (.cons (idA, idB) .nil))
      (ren2_env_eq _)]
    exact hCoreFits
  · rw [wireEval_renameM_eq _ _ (ρ₁ := appendEnv (.cons x0 .nil) (.cons (idA, idB) .nil))
      (ren2_env_eq _)] at hv0
    exact ⟨compFitsW_val w (aEnc ℓ Pt) _ cI
      (.cons (t := rIn) x0 (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))
      ⟨hx0Fit, hIdsFit, trivial⟩ hCoreFits v0 hv0, trivial, trivial, trivial⟩

theorem compFitsW_dynHandleWrap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (hw64 : 64 ≤ w)
    (A : AnsPred I) {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (cH : Comp O I [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀))
    (st : σ₀.denote) (qv : Q.denote) (idA idB : IdentityKey)
    (hstFit : ValFitsW w (aEnc ℓ Pt) σ₀ st) (hqvFit : ValFitsW w (aEnc ℓ Pt) Q qv)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A cH
      (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))) :
    compFitsW w (aEnc ℓ Pt) A (dynHandleWrap cH) (.cons (st, (idA, idB)) (.cons qv .nil)) := by
  have hIdsFit := valFitsW_idsT_shared (ℓ := ℓ) (Pt := Pt) hw64 (idA, idB)
  dsimp only [dynHandleWrap, compFitsW]
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨hIdsFit, trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨hqvFit, trivial, fun _ h3 => ?_⟩; cases mem_gsupp_pure h3
  refine ⟨hstFit, ?_, fun v0 hv0 => ?_⟩
  · rw [compFitsW_renameM_iff _ _ _ _ _
      (ρ₁ := appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil)) (ren3_env_eq _)]
    exact hCoreFits
  · rw [wireEval_renameM_eq _ _
      (ρ₁ := appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil)) (ren3_env_eq _)] at hv0
    exact ⟨compFitsW_val w (aEnc ℓ Pt) _ cH
      (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))
      ⟨hstFit, hqvFit, hIdsFit, trivial⟩ hCoreFits v0 hv0, trivial, trivial, trivial⟩

theorem compFitsW_dynFinishWrap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (hw64 : 64 ≤ w)
    (A : AnsPred I) {σ₀ aOut out : Ty (atomicSig ℓ Pt)}
    (cF : Comp O I [σ₀, aOut, IdsT ℓ Pt] out)
    (st : σ₀.denote) (b : aOut.denote) (idA idB : IdentityKey)
    (hstFit : ValFitsW w (aEnc ℓ Pt) σ₀ st) (hbFit : ValFitsW w (aEnc ℓ Pt) aOut b)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) A cF
      (appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil))) :
    compFitsW w (aEnc ℓ Pt) A (dynFinishWrap cF) (.cons (st, (idA, idB)) (.cons b .nil)) := by
  have hIdsFit := valFitsW_idsT_shared (ℓ := ℓ) (Pt := Pt) hw64 (idA, idB)
  dsimp only [dynFinishWrap, compFitsW]
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨hIdsFit, trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨hbFit, trivial, fun _ h3 => ?_⟩; cases mem_gsupp_pure h3
  refine ⟨hstFit, ?_⟩
  rw [compFitsW_renameM_iff _ _ _ _ _
    (ρ₁ := appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil)) (ren3_env_eq _)]
  exact hCoreFits

theorem compQFit_dynInitWrap {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {rIn σ₀ : Ty (atomicSig ℓ Pt)} (cI : Comp O I [rIn, IdsT ℓ Pt] (.prod .unit σ₀))
    (idA idB : IdentityKey) (x0 : rIn.denote)
    (hCoreQ : compQFit A Q_dom cI (appendEnv (.cons x0 .nil) (.cons (idA, idB) .nil))) :
    compQFit A Q_dom (dynInitWrap cI) (.cons ((idA, idB), x0) .nil) := by
  dsimp only [dynInitWrap, compQFit]
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨?_, fun _ _ => trivial⟩
  rw [compQFit_renameM_iff _ _ _ _ (ρ₁ := appendEnv (.cons x0 .nil) (.cons (idA, idB) .nil))
    (ren2_env_eq _)]
  exact hCoreQ

theorem compQFit_dynHandleWrap {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {σ₀ Q R : Ty (atomicSig ℓ Pt)} (cH : Comp O I [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀))
    (st : σ₀.denote) (qv : Q.denote) (idA idB : IdentityKey)
    (hCoreQ : compQFit A Q_dom cH (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))) :
    compQFit A Q_dom (dynHandleWrap cH) (.cons (st, (idA, idB)) (.cons qv .nil)) := by
  dsimp only [dynHandleWrap, compQFit]
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨trivial, fun _ h3 => ?_⟩; cases mem_gsupp_pure h3
  refine ⟨?_, fun _ _ => trivial⟩
  rw [compQFit_renameM_iff _ _ _ _
    (ρ₁ := appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil)) (ren3_env_eq _)]
  exact hCoreQ

theorem compQFit_dynFinishWrap {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {σ₀ aOut out : Ty (atomicSig ℓ Pt)} (cF : Comp O I [σ₀, aOut, IdsT ℓ Pt] out)
    (st : σ₀.denote) (b : aOut.denote) (idA idB : IdentityKey)
    (hCoreQ : compQFit A Q_dom cF (appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil))) :
    compQFit A Q_dom (dynFinishWrap cF) (.cons (st, (idA, idB)) (.cons b .nil)) := by
  dsimp only [dynFinishWrap, compQFit]
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨trivial, fun _ h3 => ?_⟩; cases mem_gsupp_pure h3
  rw [compQFit_renameM_iff _ _ _ _
    (ρ₁ := appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil)) (ren3_env_eq _)]
  exact hCoreQ

/-- Lifts a `CompXBSum` bound across `dynHandleWrap`. -/
theorem compXBSum_dynHandleWrap {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {StT tQ tR : Ty (atomicSig ℓ Pt)}
    (C_core : Comp O I [StT, tQ, IdsT ℓ Pt] (.prod tR StT))
    (X_core : Env [StT, tQ, IdsT ℓ Pt] → ℕ)
    (hCore : CompXBSum A E EC C_core X_core) :
    CompXBSum A E EC (dynHandleWrap C_core)
      (fun ρ => X_core (.cons (envHd ρ).1 (.cons (envHd (envTl ρ)) (.cons (envHd ρ).2 .nil)))) := by
  dsimp only [dynHandleWrap]
  have h4 : CompXBSum A E EC
      (.bind (C_core.renameM (ren3 (Γ := [StT.prod (IdsT ℓ Pt), tQ])))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))
      (fun ρ4 => X_core (envRen (ren3 (Γ := [StT.prod (IdsT ℓ Pt), tQ])) ρ4)) :=
    .bind _ _ _ (fun _ => 0) _ (hCore.renameM (ren3 (Γ := [StT.prod (IdsT ℓ Pt), tQ])))
      (.ret _ _ fun _ => le_refl 0) (fun _ => ⟨le_rfl, fun _ _ => (Nat.add_zero _).le⟩)
  have h3 : CompXBSum A E EC
      (.bind (.ret (.fst .v2)) (.bind (C_core.renameM (ren3 (Γ := [StT.prod (IdsT ℓ Pt), tQ])))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))
      (fun ρ3 => X_core (.cons (ρ3.get (.succ (.succ .zero))).1
        (.cons (ρ3.get .zero) (.cons (ρ3.get (.succ .zero)) .nil)))) :=
    .bind _ _ (fun _ => 0) _ _ (.ret _ _ fun _ => le_refl 0) h4 (fun ρ3 => ⟨Nat.zero_le _,
      fun _ hx => by
        cases mem_gsupp_pure hx
        have henv : envRen (ren3 (Γ := [StT.prod (IdsT ℓ Pt), tQ]))
            (.cons ((Expr.fst .v2 : Expr O _ StT).eval ρ3) ρ3) =
            .cons (ρ3.get (.succ (.succ .zero))).1
              (.cons (ρ3.get .zero) (.cons (ρ3.get (.succ .zero)) .nil)) := by
          cases ρ3 with | cons _ r1 => cases r1 with | cons _ r2 => cases r2 with | cons _ _ => rfl
        rw [henv, Nat.zero_add]⟩)
  have h2 : CompXBSum A E EC
      (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (C_core.renameM (ren3 (Γ := [StT.prod (IdsT ℓ Pt), tQ])))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
      (fun ρ2 => X_core (.cons (ρ2.get (.succ .zero)).1
        (.cons (ρ2.get (.succ (.succ .zero))) (.cons (ρ2.get .zero) .nil)))) :=
    .bind _ _ (fun _ => 0) _ _ (.ret _ _ fun _ => le_refl 0) h3
      (fun _ => ⟨Nat.zero_le _, fun _ hx => by cases mem_gsupp_pure hx; rw [Nat.zero_add]; rfl⟩)
  exact .bind _ _ (fun _ => 0) _ _ (.ret _ _ fun _ => le_refl 0) h2 (fun ρ1 => ⟨Nat.zero_le _,
    fun _ hx => by
      cases mem_gsupp_pure hx
      cases ρ1 with | cons _ r1 => cases r1 with | cons _ _ => rw [Nat.zero_add]; rfl⟩)

theorem postStep_of_slotRespOK_shared {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {ℓ w : ℕ} (hLaw : LawfulBitCodec Pt) (t : (SlotG Pt ℓ).Domain)
    (r : (slotOtccaCodec ℓ Pt).R.denote) (hr : SlotRespOK ℓ t r) :
    let outBits := (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits r
    outBits.length ≤ sessSlotAnsCap ℓ t ∧
    BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
      BitCodec.encode t ++ outBits := by
  rcases t with t0 | t0 <;> rcases r with o | o
  · dsimp only [SlotRespOK, fsSlotAnsCap] at hr
    have hbits := slotRTSer_bits_inl (ℓ := ℓ) (Pt := Pt) w o
    have hdecR : (gameOf (SlotG Pt ℓ)).decR (.inl t0)
        ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl o)) = o.map wireSaltCtOfV := by
      rw [hbits]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inl t0))
        (slotG_range_lawful hLaw (.inl t0)) default _
    exact ⟨by rw [hbits]; exact hr, by rw [hdecR, hbits]; exact slotG_sigma_split (.inl t0) _⟩
  · exact hr.elim
  · exact hr.elim
  · have hbits := slotRTSer_bits_inr (ℓ := ℓ) (Pt := Pt) w o
    have hdecR : (gameOf (SlotG Pt ℓ)).decR (.inr t0)
        ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr o)) = o := by
      rw [hbits]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inr t0))
        (slotG_range_lawful hLaw (.inr t0)) default o
    refine ⟨?_, by rw [hdecR, hbits]; exact slotG_sigma_split (.inr t0) o⟩
    rw [hbits]; dsimp only [sessSlotAnsCap]
    cases o with
    | none => rw [encode_option_none_len]; bound_solve
    | some _ => rw [encode_option_some_len, encode_vec8_length]; bound_solve

theorem fsSlot_total_time_le_shared {ℓ w n_red qep q cI cS cF rI rS rF lI lS lF : ℕ}
    {Pt : Type} [BitCodec Pt] [Zero Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcI : cI ≤ 2 ^ 28 + 2 ^ 20 * fsQ q) (hcS : cS ≤ 2 ^ 28 + 2 ^ 20 * fsQ q)
    (hcF : cF ≤ 2 ^ 28 + 2 ^ 20 * fsQ q) :
    let hw0 := pos_of_ramWordWindow hWin; let cc := dynFsSlotCC ℓ Pt w hw0 n_red q
    let pcI := initPCN cc (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst rI (fsSlotActualXI q) lI
      (dynInTy .unit) .unit
    let pcS := handlePCN cc (fsFB ℓ n_red) fsDst rS (fsSlotActualXS ℓ n_red q) lS
      (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).R
    let pcF := finishPCN cc (fsFB ℓ n_red) fsDst rF fsSlotActualXF lF .bool .bool
    (pcI.tPre + (35 * cI + pcI.xMax) + pcI.tSuf + 1) +
      fsQ q * (pcS.tPre + (35 * cS + pcS.xMax) + pcS.tSuf + 1) +
      (pcF.tPre + (35 * cF + pcF.xMax) + pcF.tSuf + 1) ≤
      sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red := by
  intro hw0 cc pcI pcS pcF
  have hw192 := hWin.2; have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
  dsimp only [pcI, pcS, pcF, initPCN, handlePCN, finishPCN, cc, dynFsSlotCC,
    Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynOneStageGameCodecCode,
    fsOtherTD, fsOtherTS, sessQueryMaxSlot,
    Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot, fsSlotActualXI,
    fsSlotActualXS, fsSlotActualXF, sessPhaseTimeSlot, ratchetFsAdapterBudgetN]
  have hq2 : fsQ q * fsQ q ≤ (q + 3) ^ 2 := by nlinarith
  have hqn : fsQ q * n_red ≤ fsQ q * (n_red + 1) := by nlinarith
  have hqell : fsQ q * ℓ ≤ (q + 2) * (ℓ + 1) := by nlinarith
  norm_num at hcI hcS hcF ⊢; nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]

/-! ## §3. Generic `exprOpWeight` / `compOpWeight`, `noLIds`, & `liftC` Query-Count Bounds -/

theorem noLIdsE_compilePureExpr_of {S₁ : Sig} {O₁ : Ops S₁} {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (opOK : O₁.Op → Prop)
    (hop : ∀ o, opOK o → noLIdsE (M.opMacro o) = true) :
    ∀ {Γ t} (e : Expr O₁ Γ t), ExprOps opOK e → noLIdsE (compilePureExpr M e) = true := by
  intro _ _ e he; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | op o _ ih =>
    exact Bool.and_eq_true_iff.mpr ⟨ih he.2, (noLIdsE_renameM _ _).trans (hop o he.1)⟩
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
  | tset _ _ _ i1 i2 i3 | foldrB _ _ _ _ i1 i2 i3 =>
    simp only [compilePureExpr, noLIdsE, i1 he.1, i2 he.2.1, i3 he.2.2, Bool.and_self]
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | letE _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2
  | appendL _ _ _ i1 i2 | tget _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2
  | mapB _ _ _ i1 i2 =>
    simp only [compilePureExpr, noLIdsE, i1 he.1, i2 he.2, Bool.and_self]

theorem noLIdsC_compilePureComp_of {S₁ : Sig} {O₁ : Ops S₁} {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (opOK : O₁.Op → Prop)
    (hop : ∀ o, opOK o → noLIdsE (M.opMacro o) = true)
    (hsamp : ∀ s, noLIdsC (M.sampMacro s) = true)
    (hquery : ∀ g, noLIdsC (M.queryMacro g) = true) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t), CompOps opOK c → noLIdsC (compilePureComp M c) = true := by
  intro _ _ c hc
  have hE : ∀ {Γ t} (e : Expr O₁ Γ t), ExprOps opOK e → noLIdsE (compilePureExpr M e) = true :=
    noLIdsE_compilePureExpr_of M opOK hop
  induction c with
  | ret e => exact hE e hc
  | sample s e =>
    exact Bool.and_eq_true_iff.mpr ⟨hE e hc, (noLIdsC_renameM _ _).trans (hsamp s)⟩
  | query g e =>
    exact Bool.and_eq_true_iff.mpr ⟨hE e hc, (noLIdsC_renameM _ _).trans (hquery g)⟩
  | bind _ _ i1 i2 => simp only [compilePureComp, noLIdsC, i1 hc.1, i2 hc.2, Bool.and_self]
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 =>
    simp only [compilePureComp, noLIdsC, hE b hc.1, i1 hc.2.1, i2 hc.2.2, Bool.and_self]
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    simp only [compilePureComp, noLIdsC, hE e hc.1, ih hc.2, Bool.and_self]
  | consumeFirstM _ l _ m ih =>
    simp only [compilePureComp, noLIdsC, hE l hc.1, ih hc.2.1, hE m hc.2.2, Bool.and_self]
  | foldM _ l z _ ih =>
    simp only [compilePureComp, noLIdsC, hE l hc.1, hE z hc.2.1, ih hc.2.2, Bool.and_self]

@[expose] def exprOpWeight {S : Sig} {O : Ops S} (opW : O.Op → ℕ) :
    ∀ {Γ t}, Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => exprOpWeight opW a + opW o
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOpWeight opW a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => exprOpWeight opW a + exprOpWeight opW b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      exprOpWeight opW c + max (exprOpWeight opW a) (exprOpWeight opW b)
  | _, _, .tset c a b => exprOpWeight opW c + exprOpWeight opW a + exprOpWeight opW b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      exprOpWeight opW l + K * exprOpWeight opW p
  | _, _, .foldrB K l z f => exprOpWeight opW l + exprOpWeight opW z + K * exprOpWeight opW f

@[expose] def compOpWeight {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opW : O.Op → ℕ) : ∀ {Γ t}, Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpWeight opW e
  | _, _, .bind c k => compOpWeight opW c + compOpWeight opW k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprOpWeight opW b + max (compOpWeight opW c) (compOpWeight opW d)
  | _, _, .iter K e b | _, _, .findM K e b | _, _, .anyM K e b | _, _, .mapM K e b =>
      exprOpWeight opW e + K * compOpWeight opW b
  | _, _, .consumeFirstM K l p mk =>
      exprOpWeight opW l + K * compOpWeight opW p + K * exprOpWeight opW mk
  | _, _, .foldM K l z f => exprOpWeight opW l + exprOpWeight opW z + K * compOpWeight opW f

theorem exprOpWeight_renameM {S : Sig} {O : Ops S} (opW : O.Op → ℕ) :
    ∀ {Γ Δ t} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      exprOpWeight opW (e.renameM ξ) = exprOpWeight opW e := by
  intro Γ Δ t ξ e; induction e generalizing Δ <;> simp only [Expr.renameM, exprOpWeight, *]

theorem compOpWeight_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opW : O.Op → ℕ) :
    ∀ {Γ Δ t} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compOpWeight opW (c.renameM ξ) = compOpWeight opW c := by
  intro Γ Δ t ξ c
  induction c generalizing Δ <;> simp only [Comp.renameM, compOpWeight, exprOpWeight_renameM, *]

theorem compOpWeight_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opW : O.Op → ℕ) (f : SampFn I) :
    ∀ {Γ t} (c : Comp O I Γ t), compOpWeight opW (reSampC f c) = compOpWeight opW c := by
  intro _ _ c; induction c <;> simp only [reSampC, compOpWeight, *] <;> rfl

theorem liftE_queries_game_zero {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I Emb tbl (noStbl I) e).queries
      (fun g : (withOpQ I Emb tbl (noStbl I)).Tag => match g with | .inr (.inr _) => 1 | _ => 0)
      (fun _ => 0) = 0 := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
    dsimp only [liftE]; split
    · simp only [Comp.queries, iha]
    · exact Nat.eq_zero_of_le_zero ((guardQ_queries_le tbl _ _ _).trans (by simp [Comp.queries, iha]))
  | _ =>
    exact Nat.eq_zero_of_le_zero ((guardQ_queries_le tbl _ _ _).trans
      (by simp [Comp.queries, Comp.wk1, Comp.wk2, *]))

theorem liftC_queries_game_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I Emb tbl (noStbl I) c).queries
      (fun g : (withOpQ I Emb tbl (noStbl I)).Tag => match g with | .inr (.inr _) => 1 | _ => 0)
      (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
  induction c with
  | ret e => exact liftE_queries_game_zero I Emb tbl e
  | sample s e =>
    have hnone : (noStbl (T' := T') I s).isSome = false := rfl
    dsimp only [liftC]; simp only [hnone, Bool.false_eq_true, ↓reduceDIte]
    by_cases hq : qFree tbl e = true <;>
      simp [hq, Comp.queries, liftE_queries_game_zero I Emb tbl]
  | query _ e =>
    dsimp only [liftC]
    by_cases hq : qFree tbl e = true <;>
      simp [hq, Comp.queries, liftE_queries_game_zero I Emb tbl]
  | bind _ _ ih1 ih2 => simp only [liftC, Comp.queries, ih1, ih2]
  | _ =>
    dsimp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.wk1, liftE_queries_game_zero I Emb tbl, *]

theorem liftE_queries_inl_le {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (opW : O.Op → ℕ)
    (wt : (withOpQ I Emb tbl (noStbl (T' := T') I)).Tag → ℕ)
    (hw : ∀ o (h : (tbl o).isSome = true), wt (.inl ⟨o, h⟩) ≤ opW o) :
    ∀ {Γ t} (e : Expr O Γ t),
      (liftE I Emb tbl (noStbl (T' := T') I) e).queries wt (fun _ => 0) ≤ exprOpWeight opW e := by
  intro _ _ e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o _ ih =>
    dsimp only [liftE, exprOpWeight]; split
    · rename_i h; have := hw o h; simp only [Comp.queries]; omega
    · exact (guardQ_queries_le tbl _ _ wt).trans (by simp only [Comp.queries]; omega)
  | findB K _ _ i1 i2 | anyB K _ _ i1 i2 | mapB K _ _ i1 i2 =>
    exact (guardQ_queries_le tbl _ _ wt).trans
      (by simp only [Comp.queries, queries_renameM_eq, exprOpWeight]
          exact Nat.add_le_add i1 (Nat.mul_le_mul_left K i2))
  | foldrB K _ _ _ i1 i2 i3 =>
    exact (guardQ_queries_le tbl _ _ wt).trans
      (by simp only [Comp.queries, Comp.wk2, queries_renameM_eq, exprOpWeight]
          have := Nat.mul_le_mul_left K i3; omega)
  | _ =>
    exact (guardQ_queries_le tbl _ _ wt).trans
      (by simp only [Comp.queries, Comp.wk1, Comp.wk2, queries_renameM_eq, exprOpWeight]; omega)

theorem liftC_noStbl_queries_inl_le {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (opW : O.Op → ℕ)
    (wt : (withOpQ I Emb tbl (noStbl (T' := T') I)).Tag → ℕ)
    (hw : ∀ o (h : (tbl o).isSome = true), wt (.inl ⟨o, h⟩) ≤ opW o)
    (hg : ∀ g, wt (.inr (.inr g)) = 0) :
    ∀ {Γ t} (c : Comp O I Γ t),
      (liftC I Emb tbl (noStbl (T' := T') I) c).queries wt (fun _ => 0) ≤ compOpWeight opW c := by
  intro _ _ c
  have hE : ∀ {Γ t} (e : Expr O Γ t),
      (liftE I Emb tbl (noStbl (T' := T') I) e).queries wt (fun _ => 0) ≤ exprOpWeight opW e :=
    liftE_queries_inl_le I Emb tbl opW wt hw
  induction c with
  | ret e => exact hE e
  | bind _ _ i1 i2 => dsimp only [liftC, compOpWeight]; simp only [Comp.queries]; omega
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 =>
    have := hE b; dsimp only [liftC, compOpWeight]
    by_cases hq : qFree tbl b = true <;>
      (simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1, queries_renameM_eq]
       omega)
  | sample _ e =>
    have := hE e; dsimp only [liftC, compOpWeight]
    rw [dite_eq_right_of_eq_false (eq_false Bool.noConfusion)]
    by_cases hq : qFree tbl e = true <;>
      (simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries]; omega)
  | query g e =>
    have := hE e; dsimp only [liftC, compOpWeight]
    by_cases hq : qFree tbl e = true <;>
      (simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, hg g]; omega)
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    have he := hE e; dsimp only [liftC, compOpWeight]; by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte, Comp.queries]
      exact (Nat.mul_le_mul_left n ih).trans (Nat.le_add_left _ _)
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, queries_renameM_eq]
      exact Nat.add_le_add he (Nat.mul_le_mul_left n ih)
  | consumeFirstM K l _ m ih =>
    have hl := hE l; have hm := hE m; dsimp only [liftC, compOpWeight]
    by_cases hq : (qFree tbl l && qFree tbl m) = true
    · simp only [hq, ↓reduceIte, Comp.queries]
      exact (Nat.mul_le_mul_left K ih).trans (by bound_solve)
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, queries_renameM_eq,
        Nat.add_zero, Nat.zero_add]
      have := Nat.mul_le_mul_left K hm; have := Nat.mul_le_mul_left K ih; omega
  | foldM K l z _ ih =>
    have hl := hE l; have hz := hE z; dsimp only [liftC, compOpWeight]
    by_cases hq : (qFree tbl l && qFree tbl z) = true
    · simp only [hq, ↓reduceIte, Comp.queries]
      exact (Nat.mul_le_mul_left K ih).trans (Nat.le_add_left _ _)
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1, queries_renameM_eq]
      have := Nat.mul_le_mul_left K ih; omega

@[expose] def srcCompOpB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opQ : O.Op → ℕ) (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) : ∀ {Γ t}, Comp O I Γ t → ℕ
  | _, _, .ret e => exprOpWeight opQ e
  | _, _, .sample s e => exprOpWeight opQ e + sQ s
  | _, _, .query g e => exprOpWeight opQ e + qQ g
  | _, _, .bind c k => srcCompOpB opQ sQ qQ c + srcCompOpB opQ sQ qQ k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprOpWeight opQ b + srcCompOpB opQ sQ qQ c + srcCompOpB opQ sQ qQ d
  | _, _, .iter n e b | _, _, .findM n e b | _, _, .anyM n e b | _, _, .mapM n e b =>
      exprOpWeight opQ e + n * srcCompOpB opQ sQ qQ b
  | _, _, .consumeFirstM K l p mk =>
      exprOpWeight opQ l + K * exprOpWeight opQ mk + K * srcCompOpB opQ sQ qQ p
  | _, _, .foldM K l z f => exprOpWeight opQ l + exprOpWeight opQ z + K * srcCompOpB opQ sQ qQ f

theorem exprOpWeight_compilePureExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opW : O₂.Op → ℕ) (opQ : O₁.Op → ℕ)
    (hop : ∀ o, exprOpWeight opW (M.opMacro o) ≤ opQ o) :
    ∀ {Γ t} (e : Expr O₁ Γ t),
      exprOpWeight opW (compilePureExpr M e) ≤ exprOpWeight opQ e := by
  intro _ _ e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o _ ih =>
    dsimp only [compilePureExpr, exprOpWeight, Expr.wkTop1]; rw [exprOpWeight_renameM]
    exact Nat.add_le_add ih (hop o)
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | findB K _ _ i1 i2 | anyB K _ _ i1 i2 | mapB K _ _ i1 i2 =>
    exact Nat.add_le_add i1 (Nat.mul_le_mul_left K i2)
  | foldrB K _ _ _ i1 i2 i3 =>
    exact Nat.add_le_add (Nat.add_le_add i1 i2) (Nat.mul_le_mul_left K i3)
  | _ => dsimp only [compilePureExpr, exprOpWeight]; omega

theorem compOpWeight_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opW : O₂.Op → ℕ)
    (opQ : O₁.Op → ℕ) (sQ : I₁.smp.Samp → ℕ) (qQ : I₁.Tag → ℕ)
    (hop : ∀ o, exprOpWeight opW (M.opMacro o) ≤ opQ o)
    (hsamp : ∀ s, compOpWeight opW (M.sampMacro s) ≤ sQ s)
    (hquery : ∀ g, compOpWeight opW (M.queryMacro g) ≤ qQ g) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      compOpWeight opW (compilePureComp M c) ≤ srcCompOpB opQ sQ qQ c := by
  intro _ _ c
  have hE : ∀ {Γ t} (e : Expr O₁ Γ t),
      exprOpWeight opW (compilePureExpr M e) ≤ exprOpWeight opQ e :=
    exprOpWeight_compilePureExpr_le M opW opQ hop
  induction c with
  | ret e => exact hE e
  | sample s e =>
    dsimp only [compilePureComp, compOpWeight, srcCompOpB, compWkTop1]
    rw [compOpWeight_renameM]; exact Nat.add_le_add (hE e) (hsamp s)
  | query g e =>
    dsimp only [compilePureComp, compOpWeight, srcCompOpB, compWkTop1]
    rw [compOpWeight_renameM]; exact Nat.add_le_add (hE e) (hquery g)
  | bind _ _ i1 i2 => exact Nat.add_le_add i1 i2
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 =>
    have := hE b; dsimp only [compilePureComp, compOpWeight, srcCompOpB]; bound_solve
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    exact Nat.add_le_add (hE e) (Nat.mul_le_mul_left n ih)
  | consumeFirstM K l _ m ih =>
    have hl := hE l; have hm := Nat.mul_le_mul_left K (hE m); have hp := Nat.mul_le_mul_left K ih
    dsimp only [compilePureComp, compOpWeight, srcCompOpB]; bound_solve
  | foldM K l z _ ih =>
    exact Nat.add_le_add (Nat.add_le_add (hE l) (hE z)) (Nat.mul_le_mul_left K ih)

/-! ## §4. Shared `sampleIdealComp` `SessOK` & `CompXBSum` Bridge -/

theorem slotLiftC_sampleU64Comp_ok_shared {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P
      (slotLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT
        (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
        (Γ := Γ)))
      (fun _ _ => True) (2 ^ 18) := by
  let convE : Expr (atomicFsOps ℓ Pt C encT) (BV128 :: Γ) U64 :=
    opPure ℓ Pt C encT .bytesToU64Le
      (opPure ℓ Pt C encT (.bytesTakeK 16 8) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero)))
  have hOps : ∀ (u : BitVec 128),
      (Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .bv128ToBytes16 u + 1)) ∧
        ValFitsW w (aEnc ℓ Pt) (B 16) (toLEBytes 16 u) ∧
        (slotE ℓ Pt C encT w).opX (.inl .bv128ToBytes16) u ≤ 2 ^ 16) ∧
      (Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) (toLEBytes 16 u) + 1)) ∧
        ValFitsW w (aEnc ℓ Pt) (B 8) ((toLEBytes 16 u).take 8) ∧
        (slotE ℓ Pt C encT w).opX (.inl (.bytesTakeK 16 8)) (toLEBytes 16 u) ≤ 2 ^ 16) ∧
      (Fits w (opFitsK * w *
          ((atomicPureOps ℓ Pt).ioW .bytesToU64Le ((toLEBytes 16 u).take 8) + 1)) ∧
        ValFitsW w (aEnc ℓ Pt) U64 (AtomicPureOp.bytesToU64Le.eval ℓ Pt ((toLEBytes 16 u).take 8)) ∧
        (slotE ℓ Pt C encT w).opX (.inl .bytesToU64Le) ((toLEBytes 16 u).take 8) ≤ 2 ^ 16) := by
    intro u
    have h16 : (toLEBytes 16 u).length = 16 := by simp [toLEBytes]
    have h8 : ((toLEBytes 16 u).take 8).length ≤ 8 := List.length_take_le 8 _
    have hi1 : (atomicPureOps ℓ Pt).ioW .bv128ToBytes16 u = 3 := by
      change 1 + (((toLEBytes 16 u).length + 31) / 32 + 1) = 3; rw [h16]
    have hi2 : (atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) (toLEBytes 16 u) ≤ 4 := by
      change (((toLEBytes 16 u).length + 31) / 32 + 1) +
        ((((toLEBytes 16 u).take 8).length + 31) / 32 + 1) ≤ 4
      omega
    have hi3 : (atomicPureOps ℓ Pt).ioW .bytesToU64Le ((toLEBytes 16 u).take 8) ≤ 3 := by
      change ((((toLEBytes 16 u).take 8).length + 31) / 32 + 1) + 1 ≤ 3; omega
    have hx1 := slotE_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT .bv128ToBytes16 rfl u
    have hx2 := slotE_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT (.bytesTakeK 16 8) rfl (toLEBytes 16 u)
    have hx3 := slotE_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT .bytesToU64Le rfl
      ((toLEBytes 16 u).take 8)
    have hc1 : (atomicPureOps ℓ Pt).cost .bv128ToBytes16 = 16 := rfl
    have hc2 : (atomicPureOps ℓ Pt).cost (.bytesTakeK 16 8) = 24 := rfl
    have hc3 : (atomicPureOps ℓ Pt).cost .bytesToU64Le = 8 := rfl
    have hs1 : compSz ℓ Pt w .bv128ToBytes16 u = (atomicPureOps ℓ Pt).ioW .bv128ToBytes16 u := rfl
    have hs2 : compSz ℓ Pt w (.bytesTakeK 16 8) (toLEBytes 16 u) =
        (atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) (toLEBytes 16 u) := rfl
    have hs3 : compSz ℓ Pt w .bytesToU64Le ((toLEBytes 16 u).take 8) =
        (atomicPureOps ℓ Pt).ioW .bytesToU64Le ((toLEBytes 16 u).take 8) := rfl
    rw [hc1, hs1, hi1] at hx1; rw [hc2, hs2] at hx2; rw [hc3, hs3] at hx3
    exact ⟨⟨fits_opFitsK_of_headroom hWin hℓ hW (by clear * - hi1; bound_solve),
        fits_bytes_of_len hWin hℓ hW _
          (by rw [h16]; unfold Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot
              clear * -; bound_solve),
        by clear * - hx1; bound_solve⟩,
      ⟨fits_opFitsK_of_headroom hWin hℓ hW (by clear * - hi2; bound_solve),
        fits_bytes_of_len hWin hℓ hW _
          (by unfold Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot
              clear * - h8; bound_solve),
        by clear * - hx2 hi2; bound_solve⟩,
      ⟨fits_opFitsK_of_headroom hWin hℓ hW (by clear * - hi3; bound_solve),
        valFitsW_u64 hWin.1 _, by clear * - hx3 hi3; bound_solve⟩⟩
  change SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P
    (.bind (Comp.sample (I := slotPadI ℓ Pt C encT w hw0) (UniformSamplerTag.base .bv128) .unit)
      (slotLiftE hw0 C encT convE)) _ _
  have hsmp : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P
      (Comp.sample (I := slotPadI ℓ Pt C encT w hw0) (UniformSamplerTag.base .bv128) .unit)
      (fun _ _ => True) 6 :=
    (SessOK.sample (O := atomicFsOps ℓ Pt C encT) (I := slotPadI ℓ Pt C encT w hw0) (w := w)
      (enc := aEnc ℓ Pt) (A := fsSlotPadA ℓ Pt C encT w hw0 n) (W := slotSiteD ℓ Pt C encT w hw0 n)
      (UniformSamplerTag.base .bv128) (Expr.unit : Expr _ Γ .unit) (Be := 0) (Bs := 6)
      (fun _ _ _ => ⟨trivial, le_refl 0, (slotEC_sampX_eq (n := n) hw0 C encT _ _).le⟩)
      (fun _ _ _ y _ => ⟨valFitsW_bv128 hWin.1 y, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by clear * -; bound_solve)
  have hconv : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (BV128 :: Γ) => P (envTl ρ') ∧ True)
      (slotLiftE hw0 C encT convE) (fun _ _ => True) (3 * 2 ^ 16) :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun ρ' _ _ => by
        cases ρ' with | cons u _ =>
          obtain ⟨h1, h2, h3⟩ := hOps u; exact ⟨⟨⟨trivial, h1.2.1, h1.1⟩, h2.2.1, h2.1⟩, h3.2.1, h3.1⟩)
      (fun _ _ _ => trivial)
      (fun ρ' _ _ => by
        cases ρ' with | cons u _ =>
          obtain ⟨⟨_, _, hx1⟩, ⟨_, _, hx2⟩, ⟨_, _, hx3⟩⟩ := hOps u
          change ((0 + (slotE ℓ Pt C encT w).opX (.inl .bv128ToBytes16) u) +
            (slotE ℓ Pt C encT w).opX (.inl (.bytesTakeK 16 8)) (toLEBytes 16 u)) +
            (slotE ℓ Pt C encT w).opX (.inl .bytesToU64Le) ((toLEBytes 16 u).take 8) ≤ 3 * 2 ^ 16
          clear * - hx1 hx2 hx3; bound_solve)
  exact (SessOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True) hsmp hconv).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by clear * -; bound_solve)

theorem slotLiftE_sampleIdeal_tail_ok_shared {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) :
    let Γ₂ : List (Ty (atomicSig ℓ Pt)) := [U64, B 32, slotAdT]
    let aVar : Expr (atomicFsOps ℓ Pt C encT) Γ₂ slotAdT := .var (.succ (.succ .zero))
    let serE := Expr.letE (.pair (lHeaderExpr ℓ Pt C encT aVar) (.var (.succ .zero)))
      (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
    let retE : Expr (atomicFsOps ℓ Pt C encT) Γ₂ wireSaltCtT :=
      .pair (.pair serE (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT aVar)
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ'' : Env Γ₂ => SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl ρ''))) ∧
        9 * (envHd (envTl ρ'')).length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (slotLiftE hw0 C encT retE)
      (fun _ out => WireSaltCtBound (24 * ℓ + 2 ^ 16) out) (10000 * ℓ + 2 ^ 28) := by
  intro Γ₂ aVar serE retE
  let P2 : Env Γ₂ → Prop := fun ρ'' =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl ρ''))) ∧
    9 * (envHd (envTl ρ'')).length + 1 ≤ 24 * ℓ + 2 ^ 16
  have hqHdr : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (lHeaderExpr ℓ Pt C encT aVar) = false := by
    dsimp only [lHeaderExpr, qFree, opPure, opPtEncPk]; rw [qFree_pkLitExpr]; rfl
  have hqSer : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) serE = false := by
    dsimp only [serE, qFree]; rw [hqHdr]; simp
  have hHdr := slotLiftE_lHeaderExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT (P := P2) aVar rfl
    (fun _ _ _ => ⟨trivial, le_refl 0⟩)
  have hCtVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P2 (slotLiftE hw0 C encT (.var (.succ .zero) : Expr _ Γ₂ (B 32)))
      (fun ρ'' ct => ct = envHd (envTl ρ'')) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
      (fun ρ'' _ _ => by
        dsimp only [Γ₂] at ρ''; cases ρ'' with | cons _ r1 => cases r1 with | cons _ _ => rfl)
      (fun _ _ _ => le_refl 0)
  have hHdrCt : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P2 (slotLiftE hw0 C encT (.pair (lHeaderExpr ℓ Pt C encT aVar) (.var (.succ .zero))))
      (fun _ p => 9 * p.2.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧
        9 * p.1.2.1.length + 1 ≤ sessSendMaxSlot ℓ ∧
        ∀ ad ∈ p.1.2.2, 9 * ad.length + 1 ≤ sessSendMaxSlot ℓ) ((0 + 2 ^ 21) + 0) :=
    (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqHdr]; simp) hHdr hCtVar).conseq
      (fun _ h => h) (fun ρ'' _ hp h => by
        have haEv : aVar.eval ρ'' = envHd (envTl (envTl ρ'')) := by
          dsimp only [Γ₂] at ρ''
          cases ρ'' with | cons _ r1 => cases r1 with | cons _ r2 => cases r2 with | cons _ _ => rfl
        rw [h.2, h.1.1, h.1.2, haEv]; exact ⟨hp.2, hp.1.1, hp.1.2⟩) le_rfl
  have hWkEq : exprWkTop1 ℓ Pt C encT (Γ := Γ₂) (signalEncodeSerOnlyExpr ℓ Pt C encT) =
      (signalEncodeSerOnlyExpr ℓ Pt C encT).renameM
        (wkTop1Ren (Γ := Γ₂) (a := .prod ReductionDsl.wireSignalHdrT (B 32))) := by
    dsimp only [exprWkTop1]; congr 1; funext _ v; cases v with | zero => rfl | succ u => exact nomatch u
  have hSer : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P2 (slotLiftE hw0 C encT serE) (fun _ ser => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (((0 + 2 ^ 21) + 0) + (8000 * ℓ + 2 ^ 26)) := by
    dsimp only [serE]; rw [slotLiftE_letE_eq hw0 C encT _ _ hqSer, hWkEq, slotLiftE_renameM hw0 C encT]
    have hEnc := sessOK_wkTop1 (a := .prod ReductionDsl.wireSignalHdrT (B 32)) (t := B 32) (Γ := Γ₂)
      (P := fun p => 9 * p.2.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧
        9 * p.1.2.1.length + 1 ≤ sessSendMaxSlot ℓ ∧
        ∀ ad ∈ p.1.2.2, 9 * ad.length + 1 ≤ sessSendMaxSlot ℓ)
      (Q := fun _ (ser : Bytes) => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (slotLiftE_signalEncodeSerOnlyExpr_ok_local hWin hw0 hℓ hW C encT)
    exact SessOK.bind (b := B 32) (Qb := fun _ (ser : Bytes) => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
      hHdrCt (hEnc.conseq (fun _ h => h.2) (fun _ _ _ hy => hy) le_rfl)
  have hTagVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P2 (slotLiftE hw0 C encT (.var .zero : Expr _ Γ₂ U64))
      (fun _ _ => True) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => le_refl 0)
  have hSaltVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P2 (slotLiftE hw0 C encT (saltOfSlotAdExpr ℓ Pt C encT aVar))
      (fun _ _ => True) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT (qFree_saltOfSlotAdExpr C encT aVar rfl)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  dsimp only [retE]
  exact (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqSer]; simp)
    (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqSer]; simp) hSer hTagVar)
    hSaltVar).conseq
    (fun _ h => h) (fun _ _ _ hy => hy.1.1) (by omega)

theorem compXBSum_sampleIdealComp_generic {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {ι : Type} {T : OracleSpec ι} {I_pad : Iface (atomicSig ℓ Pt) T}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (A : AnsPred I_pad) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I_pad)
    (hfin : GsuppFiniteAll I_pad A)
    (samp128 : Comp (atomicFsOps ℓ Pt C encT) I_pad [B 32, slotAdT] (.base .bv128))
    (hsamp128 : CompXBSum A (fsEMF0 ℓ Pt C encT w) EC samp128 (fun _ => 64))
    (restC : Comp (atomicFsOps ℓ Pt C encT) I_pad [B 32, slotAdT] wireSaltCtT)
    (hRest : ∀ (ct : Bytes) (a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote),
      SlotAdBound (sessSendMaxSlot ℓ) a → ct.length = 16 * nBlocks ℓ →
      ValFitsW w (aEnc ℓ Pt) slotAdT a →
      exactX A (fsEMF0 ℓ Pt C encT w) EC restC (.cons ct (.cons a .nil) : Env [B 32, slotAdT]) ≤
        10000 * ℓ + 2 ^ 29)
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    ∃ X : Env (slotAdT (ℓ := ℓ) (Pt := Pt) :: Γ) → ℕ,
      CompXBSum A (fsEMF0 ℓ Pt C encT w) EC
        ((Comp.bind (sampleIdealBlocksC ℓ Pt C encT samp128) restC).renameM
          (wkTop1Ren (Γ := Γ) (a := slotAdT))) X ∧
      ∀ ρ : Env (slotAdT (ℓ := ℓ) (Pt := Pt) :: Γ),
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ) →
        ValFitsW w (aEnc ℓ Pt) slotAdT (envHd ρ) → X ρ ≤ 1210000 * ℓ + 2 ^ 30 := by
  have hEeq := Computational.Proofs.WordRAM.Session.FsIterSum.fsEMF_eq_fsEMF0 (ℓ := ℓ) (w := w) (Pt := Pt) C encT
  obtain ⟨Xb, hBlocksSum, hXb_le⟩ :=
    compXBSum_sampleIdealBlocksC C encT hWin.1 hℓ A EC samp128 (hEeq.symm ▸ hsamp128)
  rw [hEeq] at hBlocksSum
  let P0 : Env [slotAdT (ℓ := ℓ) (Pt := Pt)] → Prop := fun ρ =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ) ∧ ValFitsW w (aEnc ℓ Pt) slotAdT (envHd ρ)
  have hComb := compXBSum_bind_of_finite hfin hBlocksSum
    (compXBSum_of_compXB (compXB_exactX _ _ _ hfin restC)) P0
    (fun _ (ct : (B 32 : Ty (atomicSig ℓ Pt)).denote) => ct.length = 16 * nBlocks ℓ)
    (fun _ => 10000 * ℓ + 2 ^ 29)
    (fun ρ _ ct hct => sampleIdealBlocksC_gsupp_len C encT A samp128 ρ hct)
    (fun ρ hp ct hct => by
      cases ρ with | cons a ρ0 => cases ρ0 with | nil => exact hRest ct a hp.1 hct hp.2)
  refine ⟨_, hComb.1.renameM (wkTop1Ren (Γ := Γ) (a := slotAdT)), fun ρ hsa hv => ?_⟩
  cases ρ with | cons a _ =>
    have heq := hComb.2 (.cons a .nil) ⟨hsa, hv⟩; have h1 := hXb_le (.cons a .nil)
    dsimp only [envRen, wkTop1Ren, slotAdT]; simp only [Env.get_cons_zero]; rw [heq]; omega

end Computational.Proofs.WordRAM.Session.BankedRegimeS2Adv1Core
