/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import FsInstAdv1SimRW appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import fsCompileCodeInst, fsWF_pub, fsWF_slot, sessionClassesAbs appear in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsSimLWireBase  -- proof-setup: allow-public-import lWireQ appears in lWire_step_qFit_runtime
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import ProofLib.Solvers

/-!
# Concrete 1-Stage Simulation for `lWireRed` (`lWire_init_ok` / `lWire_finish_ok` / `lWire_hdflt` / `lWire_step_ok`, SESS-FS-5)

**Not trusted.** Discharges the concrete `lWireRed` simulation steps using the shared `fsSlotCC`
codec bounds and `LWireOK` combinators from `FsSimLWireBase`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (idsOf)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.E2E.RAM (SlotG WireG advDflt fsQ sessionRAMTimeMax)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV256 Comp Env Expr OTCCATag PlainT PtT Ty U32 U64 U8 Var atomicFsOps
  atomicPureOps atomicSig salt32OfV salt32V slotAdOfV slotAdT slotAdV slotOtccaCodec
  wireOtccaTargetIface wireSaltCtOfV wireSaltCtT wireSignalHdrOfV wireSignalHdrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsLWireRedAtomic
  lWireMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureExpr
  compilePureRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec eqSaltExpr
  eqWireSignalHdrExpr fitPlainExpr lHeaderExpr lIdsExpr opPtEncPk opPure optBytesEqExpr
  pkLitExpr saltOfSlotAdExpr)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR TEmbed guardQ liftC liftE liftRed
  qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_some_len
  encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsPadSurj
  fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsOtherTS fsOtherXMax
  fsWireAnsCap wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsEMF0 fsEMF0_extR)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn wireOtccaSurjR
  wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (encode_vec8_length fsCovPrimAns_dflt
  gsuppFiniteAll_of_padA)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsWirePadA padDomCodec padPairCodec valFitsW_of_fsWirePadA
  wireOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimLWireBase (LWireOK bv256Eq_opX_le
  bytesEq32_opX_le bytesLit66_opX_le encode_signalHeader_len encode_slotAd_pub_le
  fitPlain_opX_le fits_fsQ fits_of_le_pow32 fsCov_ptEnc_XQ_le lWireQ lWireReach
  lWire_finish_cost lWire_finish_nodes lWire_handle_cost lWire_handle_nodes lWire_init_cost lWire_init_nodes lWire_ioW_fits loopX_le_mul pbytesLit32_opX_le pkEq_opX_le pkOfPbytes_opX_le
  u32Eq_opX_le u32OfNat_opX_le u8Eq_opX_le u8Lit_opX_le valFitsW_bv256 valFitsW_bytes_fixed
  valFitsW_pk valFitsW_plain valFitsW_slotQenc valFitsW_u32 valFitsW_u8 valFitsW_wireSaltList
  wireQC_XQ_dec_le wireQC_XQ_enc_le)
open Computational.Proofs.WordRAM.Session.FsSimPubXStep (advDflt_congr_heq)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsWireAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (wireOtccaSurj)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot sessSendMaxSlot
  slotQueryFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)

namespace Computational.Proofs.WordRAM.Session.FsSimLWireInst

/-! ## 1. Arithmetic, wire-answer length, and pure-macro `exprExtra`/`exprFitsW` helpers -/

local macro "ioW_fit_tac" : tactic => `(tactic|
  (simp only [ReductionDsl.Ops.ioW, atomicFsOps, ReductionDsl.Ops.sum, Sum.elim, atomicPureOps,
    ReductionDsl.AtomicPureOp.eval, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]; omega))

private theorem encode_bytes_ge_mul9 (bs : List (BitVec 8)) : 9 * bs.length ≤ (BitCodec.encode bs).length := by
  rw [encode_bytes_length]; omega

private theorem divW_mul_le (x w b : ℕ) (hw64 : 64 ≤ w) (h : 9 * x ≤ b) : 1377 * (x / w) ≤ 3 * b := by
  have hd : x / w ≤ x / 64 := Nat.div_le_div_left hw64 (by omega)
  have : 576 * (x / 64) ≤ 9 * x := by omega
  omega

private theorem wireSaltCtOfV_len_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {hw0 : 0 < w} {C : Crypto} {encT : Pt → PublicKey}
    (x : ((wireOtccaTargetIface ℓ Pt).dom .enc).denote) (wireCt : List (BitVec 8) × BitVec 64)
      (salt : BitVec 256)
    (hr : fsWirePadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr .enc))) x (some wireCt)) :
    (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) (wireCt, salt))).length ≤ 48 * ℓ + 2 ^ 23 - 1 := by
  have h1 : (BitCodec.encode (some wireCt)).length ≤ fsWireAnsCap ℓ n .enc := by
    have hlay := wireOtcca_ans_layEnc (ℓ := ℓ) (Pt := Pt) .enc x (some wireCt)
    dsimp only [fsWirePadA] at hr; rwa [hlay] at hr
  have hcap : fsWireAnsCap ℓ n .enc = 48 * ℓ + 2 ^ 22 := rfl
  rw [hcap, encode_option_some_len] at h1
  have hp : (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) (wireCt, salt))).length =
      (BitCodec.encode wireCt).length + (BitCodec.encode (salt32OfV salt)).length := by
    change (BitCodec.encode (wireCt, salt32OfV salt)).length = _; rw [encode_prod_len]
  have hs : (BitCodec.encode (salt32OfV salt)).length = 256 := encode_vec8_length _
  omega

private theorem wireHeader_parts_le {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n : ℕ} {hw0 : 0 < w} {C : Crypto} {encT : Pt → PublicKey}
    (x : ((wireOtccaTargetIface ℓ Pt).dom .dec).denote)
      (hdr : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote) (raw : List (BitVec 8))
    (hr : fsWirePadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr .dec))) x (some (hdr, raw))) :
    (BitCodec.encode hdr.2.1).length ≤ fsWireAnsCap ℓ n .dec ∧
      (∀ bs, hdr.2.2 = some bs → (BitCodec.encode bs).length ≤ fsWireAnsCap ℓ n .dec) ∧
      (BitCodec.encode raw).length ≤ fsWireAnsCap ℓ n .dec := by
  have hlen : (BitCodec.encode ((some (hdr, raw)).map fun p => (wireSignalHdrOfV p.1, p.2))).length ≤ fsWireAnsCap ℓ n .dec := by
    have hlay := wireOtcca_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dec x (some (hdr, raw))
    dsimp only [fsWirePadA] at hr; rwa [hlay] at hr
  change (true :: (BitCodec.encode (wireSignalHdrOfV hdr) ++ BitCodec.encode raw)).length ≤ _ at hlen
  have hlen' : (BitCodec.encode (wireSignalHdrOfV hdr)).length + (BitCodec.encode raw).length + 1 ≤
      fsWireAnsCap ℓ n .dec := by list_solve
  have h2 := encode_signalHeader_len (wireSignalHdrOfV hdr)
  change (BitCodec.encode (wireSignalHdrOfV hdr)).length =
      328 + (BitCodec.encode hdr.2.1).length + (BitCodec.encode hdr.2.2).length at h2
  refine ⟨by omega, fun bs hbs => ?_, by omega⟩
  have hopt : (BitCodec.encode bs).length ≤ (BitCodec.encode hdr.2.2).length := by
    rw [hbs, encode_option_some_len]; omega
  omega

private theorem slotQ_enc_parts_le {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (a : ℕ × (Header Pt × LibsignalMsgPublicPart)) (m : Plain ℓ) (hqf : slotQueryFit ℓ n (.inl (a, m))) :
    (BitCodec.encode a).length + (BitCodec.encode m).length + 1 ≤ sessSendMaxSlot ℓ := by
  change (false :: (BitCodec.encode a ++ BitCodec.encode m)).length ≤ _ at hqf
  list_solve

private theorem slotQ_dec_parts_le {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (a : ℕ × (Header Pt × LibsignalMsgPublicPart)) (ser : List (BitVec 8)) (tag : BitVec 64)
    (salt : List.Vector (BitVec 8) 32)
    (hqf : slotQueryFit ℓ n (.inr (a, ((ser, tag), salt)))) :
    (BitCodec.encode a).length + (BitCodec.encode ser).length + 321 ≤ sessQueryMaxSlot ℓ n := by
  change (true :: (BitCodec.encode a ++
      ((BitCodec.encode ser ++ BitCodec.encode tag) ++ BitCodec.encode salt))).length ≤ _ at hqf
  have ht : (BitCodec.encode tag).length = 64 := encode_bitVec_length tag
  have hs : (BitCodec.encode salt).length = 256 := encode_vec8_length salt
  list_solve

section PureMacros

variable {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (encT : Pt → PublicKey)

omit [Zero Pt] in
include hWin hW in
private theorem pkLitExpr_x_fit (pk : PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ) :
    exprExtra (fsEMF0 ℓ Pt C encT w) (pkLitExpr ℓ Pt C encT pk) ρ ≤ 2 ^ 20 ∧
      exprFitsW w (aEnc ℓ Pt) (pkLitExpr ℓ Pt C encT pk) ρ := by
  have hlen : (CryptoVerification.E2E.vecU8 pk.bytes).length = 32 := by simp [CryptoVerification.E2E.vecU8, List.Vector.toList_length]
  have hx1 := pbytesLit32_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT _ hlen
  have hx2 := pkOfPbytes_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT _ hlen
  have hev : (atomicFsOps ℓ Pt C encT).eval (.inl (.pbytesLit 32 (CryptoVerification.E2E.vecU8 pk.bytes)))
    () =
      CryptoVerification.E2E.vecU8 pk.bytes := rfl
  refine ⟨by dsimp only [pkLitExpr, opPure, exprExtra, Expr.eval]; rw [hev]; omega, ?_⟩
  dsimp only [pkLitExpr, opPure, exprFitsW, Expr.eval]; rw [hev]
  refine ⟨⟨trivial, ?_, lWire_ioW_fits hWin.2 hW _ (by simp only [ReductionDsl.Ops.ioW, atomicFsOps, ReductionDsl.Ops.sum, Sum.elim, atomicPureOps, ReductionDsl.AtomicPureOp.eval, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io, hlen]; omega)⟩,
    valFitsW_pk hWin.1 _, lWire_ioW_fits hWin.2 hW _ (by simp only [ReductionDsl.Ops.ioW, atomicFsOps, ReductionDsl.Ops.sum, Sum.elim, atomicPureOps, ReductionDsl.AtomicPureOp.eval, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io, hlen]; omega)⟩
  show (BitCodec.encode (CryptoVerification.E2E.vecU8 pk.bytes)).length < 2 ^ w
  have h' : ∀ bs : List UInt8, (BitCodec.encode bs).length = 9 * bs.length + 1 := fun bs => by
    induction bs with | nil => rfl | cons b tl ih =>
      change (true :: (BitCodec.encode b ++ BitCodec.encode tl)).length = _
      have h8 : (BitCodec.encode b).length = 8 := by simp [BitCodec.encode]
      list_solve
  rw [h', hlen]; exact fits_of_le_pow32 hWin.1 (by decide)

omit [Zero Pt] in
include hWin hW in
private theorem lIdsExpr_x_fit (idOf : Party → IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (tE : Expr (atomicFsOps ℓ Pt C encT) Γ .nat) (ρ : Env Γ) (htf : exprFitsW w (aEnc ℓ Pt) tE ρ) :
    exprExtra (fsEMF0 ℓ Pt C encT w) (lIdsExpr ℓ Pt C encT idOf tE) ρ ≤ exprExtra (fsEMF0 ℓ Pt C encT w) tE ρ + 2 ^ 19 ∧
      exprFitsW w (aEnc ℓ Pt) (lIdsExpr ℓ Pt C encT idOf tE) ρ := by
  have h1 : (CryptoGames.Ratchet.LibsignalInst.lIds idOf 1).toList.length = 66 :=
    List.Vector.toList_length _
  have h0 : (CryptoGames.Ratchet.LibsignalInst.lIds idOf 0).toList.length = 66 :=
    List.Vector.toList_length _
  have hx1 := bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT _ h1
  have hx0 := bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT _ h0
  refine ⟨by unfold lIdsExpr; simp only [exprExtra, opPure, Expr.eval, zero_add, add_zero]; exact Nat.add_le_add_left (max_le hx1 hx0) _, ?_⟩
  unfold lIdsExpr; dsimp only [exprFitsW, opPure]
  refine ⟨⟨⟨fits_of_le_pow32 hWin.1 (by decide), htf⟩, fits_of_le_pow32 hWin.1 (by decide)⟩, ?_⟩
  cases ((Expr.modK 2 tE).eqN (.nat 1)).eval ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, valFitsW_bytes_fixed hWin.1 _ (by change (CryptoGames.Ratchet.LibsignalInst.lIds idOf 0).toList.length ≤ 256; omega),
      lWire_ioW_fits hWin.2 hW _ (by simp only [ReductionDsl.Ops.ioW, atomicFsOps, ReductionDsl.Ops.sum, Sum.elim, atomicPureOps, ReductionDsl.AtomicPureOp.eval, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io, h0]; omega)⟩
  · simp only [↓reduceIte]
    exact ⟨trivial, valFitsW_bytes_fixed hWin.1 _ (by change (CryptoGames.Ratchet.LibsignalInst.lIds idOf 1).toList.length ≤ 256; omega),
      lWire_ioW_fits hWin.2 hW _ (by simp only [ReductionDsl.Ops.ioW, atomicFsOps, ReductionDsl.Ops.sum, Sum.elim, atomicPureOps, ReductionDsl.AtomicPureOp.eval, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io, h1]; omega)⟩

omit [Zero Pt] in
include hWin hW in
private theorem eqWireSignalHdrExpr_x_fit (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ)
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSignalHdrT) (hfx : exprFitsW w (aEnc ℓ Pt) x ρ)
      (hfy : exprFitsW w (aEnc ℓ Pt) y ρ)
    (hx_pq : (BitCodec.encode (x.eval ρ).2.1).length ≤ fsWireAnsCap ℓ n .dec)
    (hx_ad : ∀ bs, (x.eval ρ).2.2 = some bs → (BitCodec.encode bs).length ≤ fsWireAnsCap ℓ n .dec)
    (hy_pq : (BitCodec.encode (y.eval ρ).2.1).length ≤ sessQueryMaxSlot ℓ n)
    (hy_ad : ∀ bs, (y.eval ρ).2.2 = some bs → (BitCodec.encode bs).length ≤ sessQueryMaxSlot ℓ n) :
    exprExtra (fsEMF0 ℓ Pt C encT w) (eqWireSignalHdrExpr ℓ Pt C encT x y) ρ ≤
        exprExtra (fsEMF0 ℓ Pt C encT w) x ρ + exprExtra (fsEMF0 ℓ Pt C encT w) y ρ +
          6 * sessQueryMaxSlot ℓ n + 2 ^ 20 ∧
      exprFitsW w (aEnc ℓ Pt) (eqWireSignalHdrExpr ℓ Pt C encT x y) ρ := by
  set vx := x.eval ρ; set vy := y.eval ρ
  have hu8 := u8Eq_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT vx.1.1 vy.1.1
  have hpk := pkEq_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT vx.1.2.1 vy.1.2.1
  have hc1 := u32Eq_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT vx.1.2.2.1 vy.1.2.2.1
  have hc2 := u32Eq_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT vx.1.2.2.2 vy.1.2.2.2
  have hBytesX : ∀ a b : List (BitVec 8), (BitCodec.encode b).length ≤ sessQueryMaxSlot ℓ n →
      (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesEq 32 32)) (a, b) ≤ 3 * sessQueryMaxSlot ℓ n + 2 ^ 18 + 1377 := fun a b hb => by
    have h1 := bytesEq32_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT a b
    have h2 : 1377 * (min a.length b.length / w) ≤ 3 * sessQueryMaxSlot ℓ n :=
      (Nat.mul_le_mul_left 1377 (Nat.div_le_div_right (Nat.min_le_right _ _))).trans
        (divW_mul_le b.length w _ hWin.1 ((encode_bytes_ge_mul9 b).trans hb))
    rw [Nat.mul_succ] at h1; omega
  have hpq_x := hBytesX vx.2.1 vy.2.1 hy_pq
  have hcap_le : fsWireAnsCap ℓ n .dec ≤ 4 * n + 81 * ℓ + 2 ^ 25 := by
    unfold fsWireAnsCap sessQueryMaxSlot; dsimp only; clear * -; bound_solve
  have hslot_le : sessQueryMaxSlot ℓ n ≤ 4 * n + 72 * ℓ + 2 ^ 25 := by
    unfold sessQueryMaxSlot; clear * -; bound_solve
  have hBytesIo : ∀ a b : List (BitVec 8), (BitCodec.encode a).length ≤ fsWireAnsCap ℓ n .dec →
      (BitCodec.encode b).length ≤ sessQueryMaxSlot ℓ n →
      (atomicFsOps ℓ Pt C encT).ioW (.inl (.bytesEq 32 32)) (a, b) + 1 ≤ n + 2 ^ 28 := fun a b ha hb => by
    have := (encode_bytes_ge_mul9 a).trans ha; have := (encode_bytes_ge_mul9 b).trans hb
    simp only [ReductionDsl.Ops.ioW, atomicFsOps, ReductionDsl.Ops.sum, Sum.elim, atomicPureOps, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
    change 1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1) + 1 + 1 ≤ n + 2 ^ 28; omega
  have hopt_x : exprExtra (fsEMF0 ℓ Pt C encT w)
      (optBytesEqExpr ℓ Pt C encT (Γ := .prod wireSignalHdrT wireSignalHdrT :: Γ)
        (.snd (.snd (.fst (.var .zero)))) (.snd (.snd (.snd (.var .zero)))))
      (.cons (vx, vy) ρ) ≤ 3 * sessQueryMaxSlot ℓ n + 2 ^ 18 + 1377 := by
    unfold optBytesEqExpr; simp only [exprExtra, opPure, Expr.eval, Env.get, zero_add, add_zero]
    cases hxa : vx.2.2 with
    | none => cases vy.2.2 <;> simp [Option.elim]
    | some b1 =>
      simp only [Option.elim]
      have hrx : exprExtra (fsEMF0 ℓ Pt C encT w) (Expr.renameM (fun ⦃_⦄ v => Var.succ v) (Expr.snd (Expr.snd (Expr.snd (Expr.var (Γ := .prod wireSignalHdrT wireSignalHdrT :: Γ) .zero))))) (.cons b1 (.cons (vx, vy) ρ)) = 0 := by simp [Expr.renameM, exprExtra]
      have hre : (Expr.renameM (fun ⦃_⦄ v => Var.succ v) (Expr.snd (Expr.snd (Expr.snd (Expr.var (O := atomicFsOps ℓ Pt C encT) (Γ := .prod wireSignalHdrT wireSignalHdrT :: Γ) .zero))))).eval (.cons b1 (.cons (vx, vy) ρ)) = vy.2.2 := by simp [Expr.renameM, Expr.eval]
      rw [hrx, hre, zero_add]
      cases hya : vy.2.2 with
      | none => simp
      | some b2 => exact hBytesX b1 b2 (hy_ad b2 hya)
  refine ⟨?_, ?_⟩
  · unfold eqWireSignalHdrExpr; simp only [exprExtra, opPure, Expr.eval, Env.get, zero_add, add_zero]
    change exprExtra (fsEMF0 ℓ Pt C encT w) x ρ + exprExtra (fsEMF0 ℓ Pt C encT w) y ρ +
      ((fsEMF0 ℓ Pt C encT w).opX (.inl .u8Eq) (vx.1.1, vy.1.1) +
        ((fsEMF0 ℓ Pt C encT w).opX (.inl .pkEq) (vx.1.2.1, vy.1.2.1) +
      ((fsEMF0 ℓ Pt C encT w).opX (.inl .u32Eq) (vx.1.2.2.1, vy.1.2.2.1) +
        ((fsEMF0 ℓ Pt C encT w).opX (.inl .u32Eq) (vx.1.2.2.2, vy.1.2.2.2) +
      ((fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesEq 32 32)) (vx.2.1, vy.2.1) +
        exprExtra (fsEMF0 ℓ Pt C encT w) (optBytesEqExpr ℓ Pt C encT (Γ :=
          .prod wireSignalHdrT wireSignalHdrT :: Γ) (.snd (.snd (.fst (.var .zero))))
          (.snd (.snd (.snd (.var .zero))))) (.cons (vx, vy) ρ)))))) ≤ _
    omega
  · unfold eqWireSignalHdrExpr; simp only [exprFitsW, opPure, Expr.eval, Env.get]
    refine ⟨⟨hfx, hfy⟩, ⟨⟨trivial, trivial⟩, trivial, lWire_ioW_fits hWin.2 hW _ (by ioW_fit_tac)⟩,
      ⟨⟨trivial, trivial⟩, trivial, lWire_ioW_fits hWin.2 hW _ (by ioW_fit_tac)⟩,
      ⟨⟨trivial, trivial⟩, trivial, lWire_ioW_fits hWin.2 hW _ (by ioW_fit_tac)⟩,
      ⟨⟨trivial, trivial⟩, trivial, lWire_ioW_fits hWin.2 hW _ (by ioW_fit_tac)⟩,
      ⟨⟨trivial, trivial⟩, trivial, lWire_ioW_fits hWin.2 hW _ (hBytesIo vx.2.1 vy.2.1 hx_pq hy_pq)⟩, ⟨trivial, ?_⟩⟩
    have hfst : ((Expr.var (O := atomicFsOps ℓ Pt C encT) (Γ :=
      wireSignalHdrT.prod wireSignalHdrT :: Γ) Var.zero).fst.snd.snd.eval (.cons (vx, vy) ρ)) = vx.2.2 :=
      rfl
    rw [hfst]; cases hxa : vx.2.2 with
    | none =>
      refine ⟨trivial, ?_⟩
      have hsnd : ((Expr.var (O := atomicFsOps ℓ Pt C encT) (Γ :=
        wireSignalHdrT.prod wireSignalHdrT :: Γ) Var.zero).snd.snd.snd.eval (.cons (vx, vy) ρ)) = vy.2.2 :=
        rfl
      rw [hsnd]; cases vy.2.2 <;> trivial
    | some b1 =>
      refine ⟨trivial, ?_⟩
      have hre : (Expr.renameM (fun ⦃_⦄ v => Var.succ v) (Expr.snd (Expr.snd (Expr.snd (Expr.var (O := atomicFsOps ℓ Pt C encT) (Γ := .prod wireSignalHdrT wireSignalHdrT :: Γ) .zero))))).eval (.cons b1 (.cons (vx, vy) ρ)) = vy.2.2 := by simp [Expr.renameM, Expr.eval]
      rw [hre]; cases hya : vy.2.2 with
      | none => trivial
      | some b2 => exact ⟨⟨trivial, trivial⟩, trivial, lWire_ioW_fits hWin.2 hW _ (hBytesIo b1 b2 (hx_ad b1 hxa) (hy_ad b2 hya))⟩

omit [Zero Pt] in
include hWin hW in
private theorem fitPlainExpr_x_fit (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ)
    (m : Expr (atomicFsOps ℓ Pt C encT) Γ (B 32)) (hfm : exprFitsW w (aEnc ℓ Pt) m ρ)
    (hm_len : (BitCodec.encode (m.eval ρ)).length ≤ fsWireAnsCap ℓ n .dec) :
    exprExtra (fsEMF0 ℓ Pt C encT w) (fitPlainExpr ℓ Pt C encT m) ρ ≤
        exprExtra (fsEMF0 ℓ Pt C encT w) m ρ + 5 * fsWireAnsCap ℓ n .dec + 100 * ℓ + 2 ^ 16 ∧
      exprFitsW w (aEnc ℓ Pt) (fitPlainExpr ℓ Pt C encT m) ρ := by
  have hx := fitPlain_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT (m.eval ρ)
  have h9 := (encode_bytes_ge_mul9 (m.eval ρ)).trans hm_len
  have hcap_le : fsWireAnsCap ℓ n .dec ≤ 4 * n + 81 * ℓ + 2 ^ 25 := by unfold fsWireAnsCap sessQueryMaxSlot; dsimp only; omega
  have hxp : 1377 * (2 * (ℓ / 32) + ((m.eval ρ).length + 31) / 32 + 4) ≤ 100 * ℓ + 5 * fsWireAnsCap ℓ n .dec + 2 ^ 16 := by
    have : 288 * ((m.eval ρ).length / 32) ≤ 9 * (m.eval ρ).length := by omega
    have : ((m.eval ρ).length + 31) / 32 ≤ (m.eval ρ).length / 32 + 1 := by omega
    have : 1377 * (2 * (ℓ / 32) + ((m.eval ρ).length + 31) / 32 + 4) = 2754 * (ℓ / 32) + 1377 * (((m.eval ρ).length + 31) / 32) + 5508 := by ring
    omega
  refine ⟨by change exprExtra (fsEMF0 ℓ Pt C encT w) m ρ + (fsEMF0 ℓ Pt C encT w).opX (.inl .fitPlain) (m.eval ρ) ≤ _; omega, ?_⟩
  unfold fitPlainExpr
  exact ⟨hfm, valFitsW_plain hWin.1 hℓ _, lWire_ioW_fits hWin.2 hW _ (by change ((m.eval ρ).length + 31) / 32 + 1 + (ℓ / 32 + 1) + 1 ≤ n + 2 ^ 28; omega)⟩

end PureMacros

/-! ## 2. Lifted `lHeader`, `wireSlotE`, and shared `LWireOK` step helpers -/

section LWireHelpers

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (C : Crypto) (encT : Pt → PublicKey)

private abbrev padL (ℓ : ℕ) (Pt : Type) :=
  Computational.Proofs.ReductionDsl.OpQueryPad.padRestL ℓ Pt (WireG ℓ) Computational.Proofs.ReductionDsl.OpQueryPad.fsCov

omit [DecidableEq Pt] [Zero Pt] in
private theorem lHeader_lift_eq (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT)
      (hqA : qFree (fsTblAdv ℓ Pt C encT (WireG ℓ)) aE = true) :
    let I := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
    Comp.inlR _ (padL ℓ Pt) (liftE (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw0))
          (lHeaderExpr ℓ Pt C encT aE)) =
    Comp.bind (.ret aE) (Comp.bind (Comp.bind (.ret (opPure ℓ Pt C encT (.u8Lit currentVersion) .unit))
      (Comp.bind (Comp.bind (Comp.bind (.ret (.snd (.fst (.snd (.var (.succ .zero))))))
        (.caseOpt (.var .zero) (.ret (pkLitExpr ℓ Pt C encT CryptoGames.Ratchet.LibsignalInst.dummyKey))
          (Comp.bind (.ret (.var .zero)) (Comp.bind (.query (I :=
            I) (.inl (.inl ⟨.inr (.inl .ptEncPk), rfl⟩)) (.var .zero)) (.ret (.var .zero))))))
        (Comp.bind (.ret (.pair (opPure ℓ Pt C encT .u32OfNat (.sub (.fst (.var (.succ (.succ .zero)))) (.nat 1)))
          (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))
            (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
        (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
      (Comp.bind (.ret (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.snd (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))))
        (.ret (.pair (.var (.succ .zero)) (.var .zero))))) := by
  have hliftA := Computational.Proofs.WordRAM.Session.FsSim1Inst.liftE_of_qFree (wireOtccaTargetIfaceR ℓ Pt w hw0)
    (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl _) aE hqA
  dsimp only [lHeaderExpr, liftE, guardQ, qFree, opPure, opPtEncPk, pkLitExpr, fsTblAdv, fsTbl, padL,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
    Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl] at hliftA ⊢
  simp only [hliftA, Option.isSome_none, Option.isSome_some, Option.map_none, Option.map_some, Option.get_some,
    Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceDIte, ↓reduceIte, Comp.inlR, Comp.wk1, Comp.renameM, Expr.renameM]; rfl

omit [DecidableEq Pt] [Zero Pt] in
private theorem lHeader_liftE_renameM_eq (hw0 : 0 < w) {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ ⦃u⦄, Var (slotAdT :: Γ) u → Var (slotAdT :: Δ) u) (h0 : ξ .zero = .zero) :
    (liftE (wireOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl _) (lHeaderExpr ℓ Pt C encT (.var .zero))).renameM ξ =
    liftE (wireOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl _) (lHeaderExpr ℓ Pt C encT (.var .zero)) := by
  dsimp only [lHeaderExpr, liftE, guardQ, qFree, opPure, opPtEncPk, pkLitExpr, fsTblAdv, fsTbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
    Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl]
  simp only [Option.isSome_none, Option.isSome_some, Option.map_none, Option.map_some, Option.get_some,
    Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceDIte, ↓reduceIte, Comp.wk1, Comp.renameM, Expr.renameM, ReductionDsl.liftRen, h0]; rfl

include hPtF hW in
private theorem lHeader_lift_ok {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ)
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT)
      (hqA : qFree (fsTblAdv ℓ Pt C encT (WireG ℓ)) aE = true)
    (hxa : exprExtra (fsEMF0 ℓ Pt C encT w) aE ρ = 0) (hfa : exprFitsW w (aEnc ℓ Pt) aE ρ)
    (hva : ValFitsW w (aEnc ℓ Pt) slotAdT (aE.eval ρ)) :
    let hw0 := pos_of_ramWordWindow hWin; let av := aE.eval ρ
    LWireOK n hw0 C encT (Comp.inlR _ (padL ℓ Pt) (liftE (wireOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl _) (lHeaderExpr ℓ Pt C encT aE))) ρ (2 ^ 22)
      (fun (h : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote) =>
        h.2.1 = (slotAdOfV av).2.2.pqmsg ∧ h.2.2 = (slotAdOfV av).2.2.addrs ∧
        (BitCodec.encode (wireSignalHdrOfV h)).length =
          328 + (BitCodec.encode (slotAdOfV av).2.2.pqmsg).length + (BitCodec.encode (slotAdOfV av).2.2.addrs).length) := by
  intro hw0 av; rw [lHeader_lift_eq C encT hw0 aE hqA]
  have hu8x := u8Lit_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT currentVersion
  have hu32x := u32OfNat_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 hWin.2 C encT (av.1 - 1)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hva.1)
  have hbits192 : ReductionDsl.bits (av.1 - 1) ≤ 192 :=
    Computational.Proofs.WordRAM.Compile.CodeSizeReq.bits_le_of_lt_two_pow (by decide : 1 ≤ 192)
      (lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hva.1) (Nat.pow_le_pow_right (by decide) hWin.2))
  refine LWireOK.weaken (LWireOK.bind (bc := 0) (bk := 2 ^ 15 + (2 ^ 20 + 2 ^ 15 + 0) + (0 + 0))
    (LWireOK.ret aE ρ 0 (fun v => v = av) (by omega) hfa hva rfl) fun v hv _ => by
      subst hv
      refine LWireOK.bind (bc := 2 ^ 15 + (2 ^ 20 + 2 ^ 15 + 0)) (bk := 0 + 0)
        (LWireOK.bind (bc := 2 ^ 15) (bk := (2 ^ 20 + 2 ^ 15) + 0)
          (LWireOK.ret _ _ (2 ^ 15) (fun _ => True) (by simp only [exprExtra, opPure, Expr.eval, zero_add]; exact hu8x)
            ⟨trivial, valFitsW_u8 hWin.1 _, lWire_ioW_fits hWin.2 hW _ (by ioW_fit_tac)⟩ (valFitsW_u8 hWin.1 _) trivial)
          fun v8 _ hv8 => LWireOK.bind (bc := 2 ^ 20 + 2 ^ 15) (bk := 0)
            (LWireOK.bind (bc := 2 ^ 20) (bk := 2 ^ 15)
              (LWireOK.weaken (LWireOK.bind (bc := 0) (bk := 0 + 2 ^ 20)
                (LWireOK.ret (.snd (.fst (.snd (.var (.succ .zero))))) _ 0 (fun opt => opt = av.2.1.2)
                  (Nat.zero_le _) trivial hva.2.1.2 rfl)
                fun opt hopt _ => LWireOK.caseOpt (.var .zero) _ _ _ 0 (2 ^ 20) (fun _ => True)
                  (Nat.zero_le _) trivial
                  (fun _ => let hpk := pkLitExpr_x_fit hWin hW C encT CryptoGames.Ratchet.LibsignalInst.dummyKey _; LWireOK.ret _ _ (2 ^ 20) (fun _ => True) hpk.1 hpk.2 (valFitsW_pk hWin.1 _) trivial)
                  (fun pt hsome => by
                    have hptv : ValFitsW w (aEnc ℓ Pt) PtT pt := by have := hva.2.1.2; rw [hopt.symm.trans hsome] at this; exact this
                    exact LWireOK.weaken (LWireOK.bind (bc := 0) (bk := (0 + (2 ^ 19 + 6)) + 0)
                      (LWireOK.ret (.var .zero) _ 0 (fun x => x = pt) (Nat.zero_le _) trivial hptv rfl) fun x hx _ => by
                        subst hx
                        exact LWireOK.bind (bc := 0 + (2 ^ 19 + 6)) (bk := 0)
                          (LWireOK.query (.inl (.inl ⟨.inr (.inl .ptEncPk), rfl⟩))
                            (.var .zero) _ 0 (2 ^ 19 + 6) (fun _ => True)
                            (Nat.zero_le _) (Nat.add_le_add_right (fsCov_ptEnc_XQ_le hw0 C encT hPtF x) 6) trivial trivial (fun y _ => valFitsW_pk hWin.1 y)
                              (fun _ _ => trivial))
                          fun y _ hy => LWireOK.ret (.var .zero) _ 0 (fun _ => True)
                            (Nat.zero_le _) trivial hy trivial)
                      (by omega) (fun _ _ => trivial))) (by omega) (fun _ _ => trivial))
              fun srk _ _ => LWireOK.weaken (LWireOK.bind (bc := 2 ^ 15) (bk := 0)
                (LWireOK.ret _ _ (2 ^ 15) (fun _ => True)
                  (by simp only [exprExtra, opPure, Expr.eval, Env.get, zero_add, add_zero]; exact hu32x)
                  ⟨⟨⟨trivial, fits_of_le_pow32 hWin.1 (by decide)⟩, valFitsW_u32 hWin.1 _,
                    lWire_ioW_fits hWin.2 hW _ (by simp only [ReductionDsl.Ops.ioW, atomicFsOps, ReductionDsl.Ops.sum, Sum.elim, atomicPureOps, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io, Expr.eval, Env.get]; omega)⟩, trivial⟩
                  ⟨valFitsW_u32 hWin.1 _, hva.2.2.1⟩ trivial)
                fun rest _ hrest => LWireOK.ret (.pair (.var (.succ .zero))
                  (.var .zero)) _ 0 (fun _ => True)
                  (Nat.zero_le _) ⟨trivial, trivial⟩ ⟨valFitsW_pk hWin.1 srk, hrest⟩ trivial)
                (by omega) (fun _ _ => trivial))
            fun r1 _ hr1 => LWireOK.ret (.pair (.var (.succ .zero)) (.var .zero)) _ 0 (fun _ => True)
              (Nat.zero_le _) ⟨trivial, trivial⟩ ⟨hv8, hr1⟩ trivial)
        fun p1 _ hp1Fit => LWireOK.bind (bc := 0) (bk := 0)
          (LWireOK.ret _ _ 0 (fun p2 => p2 = (av.2.2.2.1, av.2.2.2.2.2))
            (Nat.zero_le _) ⟨trivial, trivial⟩ ⟨hva.2.2.2.1, hva.2.2.2.2.2⟩ rfl)
          fun p2 hp2 hp2Fit => LWireOK.ret (.pair (.var (.succ .zero))
            (.var .zero)) _ 0 _ (Nat.zero_le _) ⟨trivial, trivial⟩ ⟨hp1Fit, hp2Fit⟩
            (by subst hp2; exact ⟨rfl, rfl, encode_signalHeader_len (wireSignalHdrOfV (p1, (av.2.2.2.1, av.2.2.2.2.2)))⟩))
    (by omega) (fun _ h => h)

omit [Zero Pt] in
include hWin hW in
private theorem wireSlotE_ok (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (idOf : Party → IdentityKey)
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))} (salt : BitVec 256)
      (salts : List (BitVec 256 × ℕ)) (rem : ℕ)
    (hReach : salts.length + (rem + 1) ≤ fsQ q ∧ ∀ e ∈ salts, e.2 < fsQ q)
    (ρ : Env (Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx (lWireMacroBundle (Pt :=
      Pt) C ℓ encT idOf).baseTy Γ)) :
    let e := compilePureExpr (lWireMacroBundle (Pt := Pt) C ℓ encT idOf)
      (CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE C clampedProtoSignalCodec ℓ encT idOf 1 (fsQ q)
        (Γ := Γ))
    let env := Env.cons (t := BV256) salt (Env.cons (t := .list (.prod BV256 .nat)) salts ρ)
    let r := e.eval env
    exprExtra (fsEMF0 ℓ Pt C encT w) e env ≤ fsQ q * 2 ^ 16 ∧ exprFitsW w (aEnc ℓ Pt) e env ∧
      ValFitsW w (aEnc ℓ Pt) (.prod .nat (.list (.prod BV256 .nat))) r ∧ (r.2.length + rem ≤ fsQ q ∧ ∀ u ∈ r.2, u.2 < fsQ q) := by
  intro e env r
  have hfQ : Fits w (fsQ q) := fits_fsQ hWin.1 hq32
  have hfs32 : fsQ q < 2 ^ 32 := by unfold fsQ; omega
  have hlen_lt : salts.length < fsQ q := by omega
  have hfind_eq : e = .caseOpt (.findB (fsQ q) (.var (.succ .zero))
      (.letE (.pair (.fst (.var .zero)) (.var (.succ .zero)))
        (opPure ℓ Pt C encT .bv256Eq (.pair (.fst (.var .zero)) (.snd (.var .zero))))))
      (.pair (.len (.var (.succ .zero))) (.cons (.pair (.var .zero) (.len (.var (.succ .zero)))) (.var (.succ .zero))))
      (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero)))) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfind_eq]
    have hloop : loopX (fsQ q) salts (fun x => (fsEMF0 ℓ Pt C encT w).opX (.inl .bv256Eq)
      (x.1, salt)) ≤ fsQ q * 2 ^ 16 :=
      loopX_le_mul (fsQ q) salts _ (2 ^ 16) (fun x _ => by have := bv256Eq_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT x.1 salt; omega)
    have h0 : (0 + loopX (fsQ q) salts (fun x => 0 + 0 +
      (0 + 0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .bv256Eq) (x.1, salt)))) =
        loopX (fsQ q) salts (fun x => (fsEMF0 ℓ Pt C encT w).opX (.inl .bv256Eq) (x.1, salt)) := by simp only [zero_add]
    change (0 + loopX (fsQ q) salts (fun x => 0 + 0 +
      (0 + 0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .bv256Eq) (x.1, salt)))) +
      Option.elim ((salts.take (fsQ q)).find? (fun x => x.1 == salt)) (0 + (0 + 0 + 0)) (fun _ => 0 +
        0) ≤ _
    cases (salts.take (fsQ q)).find? (fun x => x.1 == salt) <;> simpa only [Option.elim, add_zero, h0] using hloop
  · rw [hfind_eq]
    refine ⟨⟨hfQ, trivial, fun x _ => ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, lWire_ioW_fits hWin.2 hW _ (by ioW_fit_tac)⟩⟩, ?_⟩
    dsimp only [exprFitsW]; split
    · exact ⟨trivial, ⟨trivial, trivial⟩, trivial, fits_of_le_pow32 hWin.1 (by change salts.length + 1 < 2 ^ 32; omega)⟩
    · exact ⟨trivial, trivial⟩
  · dsimp only [r]; rw [hfind_eq]; dsimp only [Expr.eval]; split
    · exact ⟨fits_of_le_pow32 hWin.1 (by change salts.length < 2 ^ 32; omega),
        valFitsW_wireSaltList hWin.1 hq32 ((salt, salts.length) :: salts) (by simp only [List.length_cons]; omega)
          fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ hlen_lt) (hReach.2 u)⟩
    · rename_i p hf
      exact ⟨fits_of_le_pow32 hWin.1 (Nat.lt_trans (hReach.2 p (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))) hfs32),
        valFitsW_wireSaltList hWin.1 hq32 salts (by omega) hReach.2⟩
  · dsimp only [r]; rw [hfind_eq]; dsimp only [Expr.eval]; split
    · exact ⟨by change ((salt, salts.length) :: salts).length + rem ≤ fsQ q; simp only [List.length_cons]; omega,
        fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ hlen_lt) (hReach.2 u)⟩
    · exact ⟨by change salts.length + rem ≤ fsQ q; omega, hReach.2⟩

omit [BitCodec Pt] [Zero Pt] in
private theorem qFree_wireSlotE (idOf : Party → IdentityKey)
  {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))} :
    qFree (fsTblAdv ℓ Pt C encT (WireG ℓ)) (compilePureExpr (lWireMacroBundle (Pt := Pt) C ℓ encT idOf)
      (CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE C clampedProtoSignalCodec ℓ encT idOf 1 (fsQ q) (Γ := Γ))) = true := by
  dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE, compilePureExpr, CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
    lWireMacroBundle, Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro, eqSaltExpr, opPure, ReductionDsl.Expr.wkTop1,
    Expr.renameM, qFree, fsTblAdv, fsTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl]
  rfl

include hPtF hW in
private theorem lWire_enc_arg_ok (idOf : Party → IdentityKey)
  (a : ℕ × (Header Pt × LibsignalMsgPublicPart)) (m : Plain ℓ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ρSlot : Env Γ) (v3 : Var Γ (.prod slotAdT PlainT))
      (hv3 : ρSlot.get v3 = (slotAdV a, m))
    (hval_a : ValFitsW w (aEnc ℓ Pt) slotAdT (slotAdV a)) (hval_m : ValFitsW w (aEnc ℓ Pt) PlainT m) :
    let hw0 := pos_of_ramWordWindow hWin; let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let argE : Expr (atomicFsOps ℓ Pt C encT) Γ (.prod (B 66) (.prod wireSignalHdrT PlainT)) :=
      .pair (.letE (.fst (.var v3)) (ReductionDsl.Expr.wkTop1 (lIdsExpr ℓ Pt C encT idOf (.fst (.fst (.snd (.var .zero)))))))
        (.pair (.letE (.fst (.var v3)) (ReductionDsl.Expr.wkTop1 (lHeaderExpr ℓ Pt C encT (.var .zero))))
          (.snd (.var v3)))
    LWireOK n hw0 C encT (Comp.inlR _ (padL ℓ Pt) (liftE I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) argE))
      ρSlot (2 ^ 19 + (((0 + 2 ^ 22) + (0 + 0)) + 0))
      (fun (qx : ((wireOtccaTargetIface ℓ Pt).dom .enc).denote) =>
        (BitCodec.encode (wireSignalHdrOfV qx.2.1)).length = 328 + (BitCodec.encode a.2.2.pqmsg).length + (BitCodec.encode a.2.2.addrs).length ∧ qx.2.2 = m) := by
  intro hw0 I_R argE; let av := slotAdV (ℓ := ℓ) a
  have hv3_fst : (ρSlot.get v3).1 = av := by rw [hv3]
  have hv3_snd : (ρSlot.get v3).2 = m := by rw [hv3]
  have hids := lIdsExpr_x_fit hWin hW C encT idOf (.fst (.fst (.snd (.var .zero)))) (.cons (t := slotAdT) av ρSlot) (by dsimp only [exprFitsW])
  have hwkl : ReductionDsl.Expr.wkTop1 (Γ := Γ) (a := slotAdT)
    (lIdsExpr ℓ Pt C encT idOf (.fst (.fst (.snd (.var .zero))))) = lIdsExpr ℓ Pt C encT idOf (.fst (.fst (.snd (.var .zero)))) :=
    rfl
  refine LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := B 66) (bc := 2 ^ 19) (bk :=
    (((0 + 2 ^ 22) + (0 + 0)) + 0)) (Pc := fun _ => True)
    (LWireOK.ret _ _ (2 ^ 19) (fun _ => True)
      (by change 0 + exprExtra (fsEMF0 ℓ Pt C encT w) _ (.cons (ρSlot.get v3).1 ρSlot) ≤ 2 ^ 19; rw [hv3_fst]; erw [hwkl]; have := hids.1; dsimp only [exprExtra] at this; omega)
      ⟨trivial, by change exprFitsW w (aEnc ℓ Pt) _ (.cons (ρSlot.get v3).1 ρSlot); rw [hv3_fst]; erw [hwkl]; exact hids.2⟩
      (valFitsW_bytes_fixed hWin.1 _ (by change ((ReductionDsl.Expr.wkTop1 (lIdsExpr ℓ Pt C encT idOf (.fst (.fst (.snd (.var .zero)))))).eval (.cons (ρSlot.get v3).1 ρSlot)).length ≤ 256; rw [hv3_fst]; erw [hwkl]; rw [Computational.Proofs.ReductionDsl.FsAtomicOps.lIdsExpr_eval ℓ Pt C encT idOf, List.Vector.toList_length]; decide))
      trivial)
    fun ids _ hidsFit =>
      LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := .prod wireSignalHdrT PlainT) (bc := (0 +
        2 ^ 22) + (0 + 0)) (bk := 0)
        (Pc := fun p2 => (BitCodec.encode (wireSignalHdrOfV p2.1)).length = 328 +
          (BitCodec.encode a.2.2.pqmsg).length + (BitCodec.encode a.2.2.addrs).length ∧ p2.2 = m)
        (LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := wireSignalHdrT) (bc := 0 + 2 ^ 22) (bk := 0 + 0)
          (Pc := fun hdr => (BitCodec.encode (wireSignalHdrOfV hdr)).length = 328 +
            (BitCodec.encode a.2.2.pqmsg).length + (BitCodec.encode a.2.2.addrs).length)
          (LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := slotAdT) (bc := 0) (bk := 2 ^ 22) (Pc :=
            fun v => v = av)
            (by apply LWireOK.ret; exact Nat.zero_le _; exact trivial; change ValFitsW w (aEnc ℓ Pt) slotAdT (ρSlot.get v3).1; rw [hv3_fst]; exact hval_a; exact hv3_fst)
            fun a1 ha1 _ => by
              rw [ha1]
              change LWireOK n hw0 C encT (Comp.inlR _ _ ((liftE I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (ReductionDsl.Expr.wkTop1 (a :=
                slotAdT) (Γ := Γ) (lHeaderExpr ℓ Pt C encT (.var .zero)))).renameM (ReductionDsl.liftRen (fun ⦃_⦄ v => v.succ))))
                (.cons (t := slotAdT) av (.cons (t := B 66) ids ρSlot)) (2 ^ 22) _
              change LWireOK n hw0 C encT (Comp.inlR _ _ ((liftE I_R _ _ _ (lHeaderExpr ℓ Pt C encT (.var .zero))).renameM _)) _ _ _
              rw [lHeader_liftE_renameM_eq C encT hw0 (ReductionDsl.liftRen (fun ⦃_⦄ v => v.succ)) rfl]
              exact (lHeader_lift_ok hWin hPtF hW C encT (.cons (t := slotAdT) av (.cons (t := B 66) ids ρSlot)) (.var .zero) rfl rfl (by dsimp only [exprFitsW]) hval_a).weaken le_rfl
                fun _ hh => by have h3 := hh.2.2; simp only [Expr.eval, Env.get] at h3; dsimp only [av] at h3; rw [Computational.Proofs.WordRAM.Session.FsWireSurj.slotAdOfV_slotAdV] at h3; exact h3)
          fun hdr hhdr_len hhdrFit =>
            LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := PlainT) (bc := 0) (bk := 0) (Pc :=
              fun m' => m' = m)
              (by apply LWireOK.ret; exact Nat.zero_le _; exact trivial; change ValFitsW w (aEnc ℓ Pt) PlainT (ρSlot.get v3).2; rw [hv3_snd]; exact hval_m; exact hv3_snd)
              fun m' hm' hm'Fit => by apply LWireOK.ret; exact Nat.zero_le _; exact ⟨trivial, trivial⟩; exact ⟨hhdrFit, hm'Fit⟩; exact ⟨hhdr_len, hm'⟩)
        fun p2 hp2 hp2Fit => by apply LWireOK.ret; exact Nat.zero_le _; exact ⟨trivial, trivial⟩; exact ⟨hidsFit, hp2Fit⟩; exact hp2

attribute [local irreducible] wireOtccaQC

include hPtF hW in
private theorem lWire_enc_ok (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (idOf : Party →
  IdentityKey) (rem : ℕ)
    (a : ℕ × (Header Pt × LibsignalMsgPublicPart)) (m : Plain ℓ)
      (st : List (BitVec 256 × ℕ) × (Bool × Bool))
    (hqf : slotQueryFit ℓ n (.inl (a, m))) (hval_q : ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT)
      (slotAdV a, m))
    (hReach : lWireReach q (rem + 1) st) (hstFit : ValFitsW w (aEnc ℓ Pt)
      (.prod (.list (.prod BV256 .nat)) (.prod .bool .bool)) st)
    (Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)))
    (ρ₀ : Env (Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx (lWireMacroBundle (Pt :=
      Pt) C ℓ encT idOf).baseTy Γ)) :
    let hw0 := pos_of_ramWordWindow hWin; let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let cEnc := Comp.inlR _ (padL ℓ Pt) (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
      (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT idOf)
        (CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC C clampedProtoSignalCodec ℓ encT idOf 1 0 (fsQ q)
          (Γ := Γ)))))
    LWireOK n hw0 C encT cEnc (.cons (slotAdV a, m) (.cons st ρ₀)) (fsOtherXMax ℓ n q - 2 ^ 24)
      (fun (r : (slotOtccaCodec ℓ Pt).R.denote × (List (BitVec 256 × ℕ) × (Bool × Bool))) =>
        (match r.1 with
         | .inl o => ∀ ct, o = some ct →
             (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤ 48 * ℓ + 2 ^ 23 - 1
         | .inr _ => False) ∧
        lWireReach q rem r.2) := by
  intro hw0 I_R cEnc; rcases st with ⟨salts, aborted, didEnc⟩
  let av := slotAdV (ℓ := ℓ) a
  have hval_salt := valFitsW_bv256 (Pt := Pt) (ℓ := ℓ) hWin.1 av.2.2.2.2.1
  have hparts := slotQ_enc_parts_le a m hqf; have hpub := encode_slotAd_pub_le a
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW; have hcapW := fits_fsWireAnsCap hWin hℓ hW
  dsimp only [cEnc, CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC, CryptoGames.Ratchet.LibsignalInst.Costed.queryWireEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE, CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE, compilePureComp, compilePureExpr, lWireMacroBundle,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro, Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
    reSampC, liftC, Comp.inlR, Comp.renameM, Expr.renameM, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]
  refine LWireOK.weaken (LWireOK.ite _ _ _ _ 0 (fsOtherXMax ℓ n q - 2 ^ 24) _ (Nat.zero_le _) trivial ?_) (by omega) (fun _ h => h)
  cases didEnc
  · change if false = true then _ else _; simp only [Bool.false_eq_true, ↓reduceIte]
    have hq_salts := Computational.Proofs.WordRAM.Session.FsSim1Inst.liftE_of_qFree I_R (TEmbed.mid (sessPrimSpec ℓ Pt)
      (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
      (Expr.var (O := atomicFsOps ℓ Pt C encT) (ReductionDsl.FsAtomicMacros.mapPureVar ReductionDsl.FsAtomicBundles.swBaseTy (Γ :=
        .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
        (.base .plain) :: CryptoGames.Ratchet.LibsignalInst.Costed.wireStTy (Pt :=
        Pt) ℓ :: Γ) Var.zero.succ)).fst rfl
    refine LWireOK.weaken (LWireOK.bind (bc := 0) (bk := fsOtherXMax ℓ n q - 2 ^ 24)
      (by rw [hq_salts]; exact LWireOK.ret _ _ 0 (fun s => s = salts) (Nat.zero_le _) trivial hstFit.1 rfl) fun s1 hs1 _ => ?_) (by omega) (fun _ h => h)
    subst hs1
    refine LWireOK.weaken (LWireOK.bind (bc := 0) (bk := fsOtherXMax ℓ n q - 2 ^ 24)
      (LWireOK.ret _ _ 0 (fun sv => sv = av.2.2.2.2.1) (Nat.zero_le _) ⟨trivial, trivial⟩ hval_salt rfl) fun salt hsalt _ => ?_) (by omega) (fun _ h => h)
    subst hsalt
    have hws := wireSlotE_ok hWin hW C encT hq32 idOf
      (Γ := .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
        (.base .plain) :: CryptoGames.Ratchet.LibsignalInst.Costed.wireStTy (Pt := Pt) ℓ :: Γ)
      av.2.2.2.2.1 s1 rem hReach (.cons (av, m) (.cons (s1, aborted, false) ρ₀))
    have hl_ws := Computational.Proofs.WordRAM.Session.FsSim1Inst.liftE_of_qFree I_R (TEmbed.mid (sessPrimSpec ℓ Pt)
      (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) _
      (qFree_wireSlotE C encT (q := q) idOf (Γ := .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: CryptoGames.Ratchet.LibsignalInst.Costed.wireStTy (Pt :=
        Pt) ℓ :: Γ))
    refine LWireOK.weaken (LWireOK.bind (bc := fsQ q * 2 ^ 16) (bk := 0 + (2 ^ 14 * ℓ + 2 ^ 30))
      (by dsimp only [lWireMacroBundle] at hl_ws; rw [hl_ws]; exact LWireOK.ret _ _ (fsQ q * 2 ^ 16) (fun (r : ℕ × List (BitVec 256 × ℕ)) => r.2.length + rem ≤ fsQ q ∧ ∀ u ∈ r.2, u.2 < fsQ q) hws.1 hws.2.1 hws.2.2.1 hws.2.2.2)
      fun pr hpr hprFit => ?_) (by unfold fsOtherXMax; omega) (fun _ h => h)
    rcases pr with ⟨slotN, salts'⟩
    refine LWireOK.ite _ _ _ _ 0 (2 ^ 14 * ℓ + 2 ^ 30) _ (Nat.zero_le _) ⟨trivial, fits_of_le_pow32 hWin.1 (by decide)⟩ ?_
    split_ifs
    · exact LWireOK.ret _ _ (2 ^ 14 * ℓ + 2 ^ 30) _ (Nat.zero_le _) ⟨trivial, trivial, trivial, trivial⟩ ⟨trivial, hprFit.2, trivial, trivial⟩ ⟨fun _ h => (by cases h), hpr⟩
    · refine LWireOK.weaken (LWireOK.bind (bc := (2 ^ 19 + (((0 + 2 ^ 22) + (0 + 0)) + 0)) +
      (0 + (2 ^ 13 * ℓ + 2 ^ 29))) (bk := 0)
        (Pc := fun y => ∀ wireCt, y = some wireCt → (BitCodec.encode (wireSaltCtOfV (Pt :=
          Pt) (ℓ := ℓ) (wireCt, av.2.2.2.2.1))).length ≤ 48 * ℓ + 2 ^ 23 - 1)
        (LWireOK.bind (bc := 2 ^ 19 + (((0 + 2 ^ 22) + (0 + 0)) + 0)) (bk := 0 + (2 ^ 13 * ℓ + 2 ^ 29))
          (lWire_enc_arg_ok hWin hPtF hW C encT idOf a m _ (.succ (.succ (.succ .zero))) rfl hval_q.1 hval_q.2)
          fun qx hqx _ => LWireOK.query (.inl (.inr (.inr .enc))) (.var .zero) _ 0 (2 ^ 13 * ℓ +
            2 ^ 29) _ (Nat.zero_le _)
            (by rcases qx with ⟨ids, hdr, m'⟩; dsimp only at hqx; rw [hqx.2]
                have hq := wireQC_XQ_enc_le (Pt := Pt) hw0 C encT (ids, (hdr, m)) (n := n)
                change (wireOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inr (.inr .enc)))
                  (ids, (hdr, m)) + 6 ≤ _
                dsimp only at hq; have := encode_vec8_length m; have : sessSendMaxSlot ℓ = 36 * ℓ + 2 ^ 20 + 3 * 2 ^ 16 := rfl
                have : fsWireAnsCap ℓ n .enc = 48 * ℓ + 2 ^ 22 := rfl; omega)
            (by dsimp only [exprFitsW])
            (by rcases qx with ⟨ids, hdr, m'⟩; dsimp only at hqx; rw [hqx.2]
                change (BitCodec.encode (wireSignalHdrOfV hdr)).length +
                  (BitCodec.encode m).length ≤ sessSendMaxSlot ℓ + 328
                omega)
            (fun y hy => valFitsW_of_fsWirePadA hcapP hcapW (.inl (.inr (.inr .enc))) qx y hy)
            (fun y hy wireCt hsome => by subst hsome; exact wireSaltCtOfV_len_le qx wireCt av.2.2.2.2.1 hy))
        fun r hr hrFit => LWireOK.ret _ _ 0 _ (by cases r <;> exact le_rfl)
          (by cases r <;> (simp only [exprFitsW]; split <;> trivial))
          (by cases r with | none => exact ⟨trivial, hprFit.2, trivial, trivial⟩ | some _ => exact ⟨⟨hrFit, hval_salt⟩, hprFit.2, trivial, trivial⟩)
          ⟨by cases r with | none => intro _ h; cases h | some wireCt => intro _ h; cases h; exact hr wireCt rfl, hpr⟩)
        (by omega) (fun _ h => h)
  · change if true = true then _ else _; simp only [↓reduceIte]
    exact LWireOK.ret _ _ _ _ (Nat.zero_le _) ⟨trivial, trivial⟩ ⟨trivial, hstFit⟩
      ⟨fun _ h => (by cases h), ⟨by change salts.length + rem ≤ fsQ q; have := hReach.1; change salts.length + (rem + 1) ≤ fsQ q at this; omega, hReach.2⟩⟩

include hPtF hW in
private theorem lWire_dec_ret_ok (hℓ : ℓ < 10 ^ 6) (rem : ℕ) {Γ_tail : List (Ty (atomicSig ℓ Pt))}
  (ρ_tail : Env Γ_tail)
    (qa : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote)
    (s0 : List (BitVec 256 × ℕ)) (aborted didEnc : Bool) (s1 : List (BitVec 256 × ℕ)) (sv : BitVec 256)
    (slotN : ℕ) (salts' : List (BitVec 256 × ℕ)) (r : Option ((wireSignalHdrT (ℓ :=
      ℓ) (Pt := Pt)).denote × List (BitVec 8)))
    (hval_a : ValFitsW w (aEnc ℓ Pt) slotAdT qa.1) (hsalts'Fit : ValFitsW w (aEnc ℓ Pt)
      (.list (.prod BV256 .nat)) salts')
    (hpr : lWireReach q rem (salts', (aborted, didEnc))) (hrFit : ValFitsW w (aEnc ℓ Pt)
      (.opt (.prod wireSignalHdrT (B 32))) r)
    (hr : ∀ hdr raw, r = some (hdr, raw) → (BitCodec.encode hdr.2.1).length ≤ fsWireAnsCap ℓ n .dec ∧
      (∀ bs, hdr.2.2 = some bs → (BitCodec.encode bs).length ≤ fsWireAnsCap ℓ n .dec) ∧
        (BitCodec.encode raw).length ≤ fsWireAnsCap ℓ n .dec)
    (ha_len : (BitCodec.encode (slotAdOfV qa.1).2.2.pqmsg).length +
      (BitCodec.encode (slotAdOfV qa.1).2.2.addrs).length ≤ sessQueryMaxSlot ℓ n)
    (xPost : ℕ) (hxP_def : xPost = 2 ^ 22 + (6 * sessQueryMaxSlot ℓ n + 2 ^ 20) +
      (5 * fsWireAnsCap ℓ n .dec + 100 * ℓ + 2 ^ 16)) :
    let hw0 := pos_of_ramWordWindow hWin; let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let ρFull : Env (.opt (.prod wireSignalHdrT (B 32)) :: .prod .nat (.list (.prod BV256 .nat)) :: BV256 ::
        .list (.prod BV256 .nat) :: .prod slotAdT wireSaltCtT :: .prod (.list (.prod BV256 .nat))
          (.prod .bool .bool) :: Γ_tail) :=
      .cons r (.cons (slotN, salts') (.cons sv (.cons s1 (.cons qa (.cons (s0, (aborted, didEnc)) ρ_tail)))))
    let v5 : Var (.prod wireSignalHdrT (B 32) :: .opt (.prod wireSignalHdrT (B 32)) :: .prod .nat (.list (.prod BV256 .nat)) :: BV256 ::
        .list (.prod BV256 .nat) :: .prod slotAdT wireSaltCtT :: .prod (.list (.prod BV256 .nat))
          (.prod .bool .bool) :: Γ_tail) (.prod slotAdT wireSaltCtT) :=
      .succ (.succ (.succ (.succ (.succ .zero))))
    let v5_st : Var (.opt (.prod wireSignalHdrT (B 32)) :: .prod .nat (.list (.prod BV256 .nat)) :: BV256 ::
        .list (.prod BV256 .nat) :: .prod slotAdT wireSaltCtT :: .prod (.list (.prod BV256 .nat))
          (.prod .bool .bool) :: Γ_tail)
        (.prod (.list (.prod BV256 .nat)) (.prod .bool .bool)) :=
          .succ (.succ (.succ (.succ (.succ .zero))))
    let retE : Expr (atomicFsOps ℓ Pt C encT) _ (.prod (slotOtccaCodec ℓ Pt).R (.prod (.list (.prod BV256 .nat)) (.prod .bool .bool))) :=
      .pair (.inr (.caseOpt (.var .zero) .none (.ite
        (.letE (.pair (.fst (.var .zero)) (.letE (.fst (.var v5)) (ReductionDsl.Expr.wkTop1 (lHeaderExpr ℓ Pt C encT (.var .zero)))))
          (ReductionDsl.Expr.wkTop1 (eqWireSignalHdrExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
        (.some (.letE (.snd (.var .zero)) (ReductionDsl.Expr.wkTop1 (fitPlainExpr ℓ Pt C encT (.var .zero))))) .none)))
        (.pair (.snd (.var (.succ .zero))) (.snd (.var v5_st)))
    LWireOK n hw0 C encT (Comp.inlR _ (padL ℓ Pt) (liftE I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) retE))
      ρFull xPost (fun rOut => (match rOut.1 with | .inl _ => False | .inr _ => True) ∧ lWireReach q rem rOut.2) := by
  intro hw0 I_R ρFull v5 v5_st retE
  refine LWireOK.weaken (LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := (slotOtccaCodec ℓ Pt).R)
    (bc := ((0 + (0 + xPost)) + 0)) (bk := 0 + 0)
    (Pc := fun rm => match rm with | .inl _ => False | .inr _ => True) ?_
    fun rm hrm hrmFit => LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t :=
      .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)) (bc := 0) (bk := 0)
      (Pc := fun p => p = (salts', (aborted, didEnc)))
        (LWireOK.ret _ _ 0 _ (Nat.zero_le _) ⟨trivial, trivial⟩ ⟨hsalts'Fit, trivial, trivial⟩ rfl)
      fun st' hst' hst'Fit => LWireOK.ret _ _ 0 _ (Nat.zero_le _) ⟨trivial, trivial⟩ ⟨hrmFit, hst'Fit⟩ (by rw [hst']; exact ⟨hrm, hpr⟩))
    (by simp only [Nat.zero_add, Nat.add_zero]; exact le_rfl) (fun _ h => h)
  refine LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := .opt PlainT) (bc := 0 + (0 + xPost)) (bk :=
    0) (Pc := fun _ => True) ?_
    fun mOpt _ hmFit => LWireOK.ret _ _ 0 _ (Nat.zero_le _) trivial hmFit trivial
  refine LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := .opt (.prod wireSignalHdrT (B 32))) (bc :=
    0) (bk := 0 + xPost) (Pc := fun v => v = r)
    (LWireOK.ret _ _ 0 _ (Nat.zero_le _) trivial hrFit rfl) fun r1 hr1 _ => ?_
  refine LWireOK.caseOpt _ _ _ _ 0 xPost (fun _ => True) (Nat.zero_le _) trivial
    (fun _ => LWireOK.ret _ _ xPost _ (Nat.zero_le _) trivial trivial trivial) fun ⟨hdr, raw⟩ hp => ?_
  have hp' : r = some (hdr, raw) := hr1.symm.trans hp
  have hparts_r := hr hdr raw hp'
  have hrawFit : ValFitsW w (aEnc ℓ Pt) (.prod wireSignalHdrT (B 32)) (hdr, raw) := by rw [hp'] at hrFit; exact hrFit
  let ρ' := Env.cons (t := .prod wireSignalHdrT (B 32)) (hdr, raw) (.cons (t :=
    .opt (.prod wireSignalHdrT (B 32))) r1 ρFull)
  have hq0 : ∀ {Δ : List (Ty (atomicSig ℓ Pt))}, qFree (fsTblAdv ℓ Pt C encT (WireG ℓ)) (lHeaderExpr ℓ Pt C encT (.var .zero : Expr _ (slotAdT :: Δ) slotAdT)) = false := by
    intro Δ; dsimp only [lHeaderExpr, qFree, opPure, opPtEncPk, pkLitExpr, fsTblAdv, fsTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
      Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl]
    simp only [Option.isSome_none, Option.isSome_some, Option.map_none, Option.map_some, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_true, Bool.and_false]
  have hPairEq : Comp.inlR _ (padL ℓ Pt) ((liftE I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
      (.pair (.fst (.var .zero)) (.letE (.fst (.var v5)) (ReductionDsl.Expr.wkTop1 (lHeaderExpr ℓ Pt C encT (.var .zero)))))).renameM
      (ReductionDsl.liftRen (Δ := .opt (.prod wireSignalHdrT (B 32)) :: _) (fun ⦃_⦄ v => .succ v))) =
    .bind (.ret (.fst (.var .zero))) (.bind (.bind (.ret (.fst (.var (.succ (ReductionDsl.liftRen (fun ⦃_⦄ v => .succ v) v5)))))
      (Comp.inlR _ (padL ℓ Pt) (liftE I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (lHeaderExpr ℓ Pt C encT (.var .zero)))))
      (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
    have hPair : liftE I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
        (.pair (.fst (.var .zero)) (.letE (.fst (.var v5)) (lHeaderExpr ℓ Pt C encT (.var .zero)))) =
      .bind (.ret (.fst (.var .zero))) (.bind (Comp.wk1 (.bind (.ret (.fst (.var v5))) (liftE I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (lHeaderExpr ℓ Pt C encT (.var .zero)))))
        (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      dsimp only [liftE, guardQ, qFree]; simp only [hq0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    change Comp.inlR _ _ ((liftE I_R _ _ _ (.pair (.fst (.var .zero)) (.letE (.fst (.var v5)) (lHeaderExpr ℓ Pt C encT (.var .zero))))).renameM _) = _
    rw [hPair]; simp only [Comp.wk1, Comp.renameM, Expr.renameM, ReductionDsl.liftRen, Comp.inlR, padL]
    rw [lHeader_liftE_renameM_eq C encT hw0 _ rfl, lHeader_liftE_renameM_eq C encT hw0 _ rfl]
  have hreneq : ∀ {Δ₁ Δ₂} (ξ : ∀ ⦃u⦄, Var (.prod wireSignalHdrT wireSignalHdrT :: Δ₁) u →
    Var (.prod wireSignalHdrT wireSignalHdrT :: Δ₂) u),
      ξ .zero = .zero → (eqWireSignalHdrExpr ℓ Pt C encT (.fst (.var .zero))
        (.snd (.var .zero))).renameM ξ =
      eqWireSignalHdrExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)) := fun _ h0 => by
    unfold eqWireSignalHdrExpr optBytesEqExpr opPure; simp only [Expr.renameM, ReductionDsl.liftRen, h0]
  have hqfPure : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (p : ReductionDsl.AtomicPureOp)
      (a : Expr (atomicFsOps ℓ Pt C encT) Δ (ReductionDsl.AtomicPureOp.dom ℓ Pt p)),
      qFree (fsTblAdv ℓ Pt C encT (WireG ℓ)) (opPure ℓ Pt C encT p a) =
        qFree (fsTblAdv ℓ Pt C encT (WireG ℓ)) a := fun _ _ => rfl
  let Γ' : List (Ty (atomicSig ℓ Pt)) :=
    .prod wireSignalHdrT (B 32) :: .opt (.prod wireSignalHdrT (B 32)) :: .prod .nat (.list (.prod BV256 .nat)) :: BV256 ::
      .list (.prod BV256 .nat) :: .prod slotAdT wireSaltCtT :: .prod (.list (.prod BV256 .nat))
        (.prod .bool .bool) :: Γ_tail
  have hliftBody := Computational.Proofs.WordRAM.Session.FsSim1Inst.liftE_of_qFree I_R (TEmbed.mid (sessPrimSpec ℓ Pt)
    (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
    (ReductionDsl.Expr.wkTop1 (a := .prod wireSignalHdrT wireSignalHdrT) (Γ := Γ') (eqWireSignalHdrExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) (by
      dsimp only [ReductionDsl.Expr.wkTop1]; rw [hreneq _ rfl]
      unfold eqWireSignalHdrExpr optBytesEqExpr
      simp only [qFree, hqfPure, Expr.renameM, Bool.and_self])
  refine LWireOK.weaken (LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := .bool)
    (bc := (0 + ((0 + 2 ^ 22) + 0)) + (6 * sessQueryMaxSlot ℓ n + 2 ^ 20)) (bk := 0 +
      (5 * fsWireAnsCap ℓ n .dec + 100 * ℓ + 2 ^ 16))
    (Pc := fun _ => True)
    (LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := .prod wireSignalHdrT wireSignalHdrT) (bc := 0 +
      ((0 + 2 ^ 22) + 0)) (bk := 6 * sessQueryMaxSlot ℓ n + 2 ^ 20)
      (Pc := fun p => p.1 = hdr ∧ p.2.2.1 = (slotAdOfV qa.1).2.2.pqmsg ∧
        p.2.2.2 = (slotAdOfV qa.1).2.2.addrs)
      (by rw [hPairEq]
          exact LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := wireSignalHdrT) (bc := 0) (bk := (0 +
            2 ^ 22) + 0) (Pc := fun h => h = hdr)
            (LWireOK.ret _ _ 0 _ (Nat.zero_le _) trivial hrawFit.1 rfl) fun h1 hh1 _ => by
              subst h1
              exact LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := wireSignalHdrT) (bc := 0 +
                2 ^ 22) (bk := 0)
                (Pc := fun h2 => h2.2.1 = (slotAdOfV qa.1).2.2.pqmsg ∧
                  h2.2.2 = (slotAdOfV qa.1).2.2.addrs)
                (LWireOK.bind (Pt := Pt) (ℓ := ℓ) (w := w) (t := slotAdT) (bc := 0) (bk := 2 ^ 22)
                  (Pc := fun a => a = qa.1)
                  (LWireOK.ret _ _ 0 _ (Nat.zero_le _) trivial hval_a rfl) fun a1 ha1 _ => by
                    subst a1
                    exact (lHeader_lift_ok hWin hPtF hW C encT (.cons (t := slotAdT) qa.1 (.cons (t := wireSignalHdrT) hdr ρ')) (.var .zero) rfl rfl (by dsimp only [exprFitsW]) hval_a).weaken le_rfl fun _ hh => ⟨hh.1, hh.2.1⟩)
                fun h2 hh2 hh2Fit => LWireOK.ret _ _ 0 _ (Nat.zero_le _) ⟨trivial, trivial⟩ ⟨hrawFit.1, hh2Fit⟩ ⟨rfl, hh2.1, hh2.2⟩)
      fun ⟨h1, h2⟩ ⟨h1eq, hpq, had⟩ _ => by
        subst h1eq
        have heq := eqWireSignalHdrExpr_x_fit hWin hW C encT hℓ (.cons (t :=
          .prod wireSignalHdrT wireSignalHdrT) (h1, h2) ρ') (.fst (.var .zero)) (.snd (.var .zero))
          (by dsimp only [exprFitsW]) (by dsimp only [exprFitsW]) hparts_r.1 hparts_r.2.1
          (by simp only [Expr.eval, Env.get]; rw [hpq]; omega)
          (fun bs hbs => by simp only [Expr.eval, Env.get] at hbs; rw [had] at hbs; have := encode_option_some_len bs; rw [← hbs] at this; omega)
        change LWireOK n hw0 C encT (Comp.inlR _ _ ((liftE I_R _ _ _ _).renameM _)) _ _ _
        rw [hliftBody]; dsimp only [Comp.renameM, Comp.inlR]
        change LWireOK n hw0 C encT (.ret ((eqWireSignalHdrExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))).renameM _)) _ _ _
        rw [hreneq _ rfl]
        exact LWireOK.ret _ _ (6 * sessQueryMaxSlot ℓ n + 2 ^ 20) (fun _ => True) (by dsimp only [ρ'] at heq; have := heq.1; dsimp only [exprExtra] at this; omega) heq.2 trivial trivial)
    fun eqb _ _ => LWireOK.ite _ _ _ _ 0 (5 * fsWireAnsCap ℓ n .dec + 100 * ℓ + 2 ^ 16) (fun _ => True) (Nat.zero_le _) trivial (by
      split
      · have hfp2 := fitPlainExpr_x_fit hWin hW C encT hℓ (.cons (t := B 32) raw (.cons (t := .bool) eqb ρ')) (.var .zero) (by dsimp only [exprFitsW]) hparts_r.2.2
        have hfp_ren : ∀ {Δ₁ Δ₂} (ξ : ∀ ⦃u⦄, Var (B 32 :: Δ₁) u → Var (B 32 :: Δ₂) u), ξ .zero = .zero →
            (fitPlainExpr ℓ Pt C encT (.var .zero)).renameM ξ = fitPlainExpr ℓ Pt C encT (.var .zero) :=
              fun _ h0 =>
          congrArg (opPure ℓ Pt C encT .fitPlain) (congrArg Expr.var h0)
        exact LWireOK.ret _ _ _ _ (by
            change 0 + exprExtra (fsEMF0 ℓ Pt C encT w) _ (.cons raw (.cons eqb ρ')) ≤ _
            dsimp only [ReductionDsl.Expr.wkTop1]; rw [hfp_ren _ rfl, hfp_ren _ rfl, hfp_ren _ rfl]
            have := hfp2.1; dsimp only [exprExtra] at this; omega)
          ⟨trivial, by
            change exprFitsW w (aEnc ℓ Pt) _ (.cons raw (.cons eqb ρ'))
            dsimp only [ReductionDsl.Expr.wkTop1]; rw [hfp_ren _ rfl, hfp_ren _ rfl, hfp_ren _ rfl]
            exact hfp2.2⟩
          (valFitsW_plain hWin.1 hℓ _) trivial
      · exact LWireOK.ret _ _ _ _ (Nat.zero_le _) trivial trivial trivial))
    (by simp only [Nat.zero_add]; rw [hxP_def]; omega) (fun _ h => h)

include hPtF hW in
private theorem lWire_dec_ok (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (idOf : Party →
  IdentityKey) (rem : ℕ)
    (a : ℕ × (Header Pt × LibsignalMsgPublicPart)) (ser : List (BitVec 8)) (tag : BitVec 64)
      (ctSalt : List.Vector (BitVec 8) 32)
    (st : List (BitVec 256 × ℕ) × (Bool × Bool)) (hqf : slotQueryFit ℓ n (.inr (a, ((ser, tag), ctSalt))))
    (hval_q : ValFitsW w (aEnc ℓ Pt) (.prod slotAdT wireSaltCtT)
      (slotAdV a, ((ser, tag), salt32V ctSalt)))
    (hReach : lWireReach q (rem + 1) st) (hstFit : ValFitsW w (aEnc ℓ Pt)
      (.prod (.list (.prod BV256 .nat)) (.prod .bool .bool)) st)
    (Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ)))
    (ρ₀ : Env (Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx (lWireMacroBundle (Pt :=
      Pt) C ℓ encT idOf).baseTy Γ)) :
    let hw0 := pos_of_ramWordWindow hWin; let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let cDec := Comp.inlR _ (padL ℓ Pt) (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
      (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT idOf)
        (CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC C clampedProtoSignalCodec ℓ encT idOf 1 0 (fsQ q)
          (Γ := Γ)))))
    LWireOK n hw0 C encT cDec (.cons (slotAdV a, ((ser, tag), salt32V ctSalt)) (.cons st ρ₀))
      (fsOtherXMax ℓ n q - 2 ^ 24)
      (fun (r : (slotOtccaCodec ℓ Pt).R.denote × (List (BitVec 256 × ℕ) × (Bool × Bool))) =>
        (match r.1 with | .inl _ => False | .inr _ => True) ∧ lWireReach q rem r.2) := by
  intro hw0 I_R cDec; rcases st with ⟨salts, aborted, didEnc⟩
  let av := slotAdV (ℓ := ℓ) a
  have hparts := slotQ_dec_parts_le a ser tag ctSalt hqf; have hpub := encode_slotAd_pub_le a
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW; have hcapW := fits_fsWireAnsCap hWin hℓ hW
  have hbvX := bv256Eq_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT (salt32V ctSalt) av.2.2.2.2.1
  let xQ := 97 * (530 + sessQueryMaxSlot ℓ n + 64) + 67 * fsWireAnsCap ℓ n .dec + 2 ^ 18 + 6
  let xPost := 2 ^ 22 + (6 * sessQueryMaxSlot ℓ n + 2 ^ 20) + (5 * fsWireAnsCap ℓ n .dec + 100 * ℓ +
    2 ^ 16)
  have htot : 2 ^ 16 + (fsQ q * 2 ^ 16 + (2 ^ 19 + xQ + xPost)) ≤ fsOtherXMax ℓ n q - 2 ^ 24 := by
    dsimp only [xQ, xPost]
    clear * -
    dsimp only [fsWireAnsCap, sessQueryMaxSlot, fsOtherXMax]
    simp only [Nat.reducePow]
    omega
  dsimp only [cDec, CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC, CryptoGames.Ratchet.LibsignalInst.Costed.orE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE, CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.queryWireDecC, CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE, CryptoGames.Ratchet.LibsignalInst.Costed.eqHdrE,
    CryptoGames.Ratchet.LibsignalInst.Costed.fitPlainE, compilePureComp, compilePureExpr, lWireMacroBundle,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro, Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
    reSampC, liftC, Comp.inlR, Comp.renameM, Expr.renameM, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]
  refine LWireOK.weaken (LWireOK.ite _ _ _ _ (2 ^ 16) (fsQ q * 2 ^ 16 + (2 ^ 19 + xQ + xPost)) _
    (by simp only [exprExtra, eqSaltExpr, saltOfSlotAdExpr, opPure, Expr.eval, ReductionDsl.Expr.wkTop1, Expr.renameM, zero_add, add_zero]; exact max_le (Nat.zero_le _) hbvX)
    ⟨trivial, by cases didEnc with
      | false => change if (!false) = true then True else _; exact trivial
      | true => change if (!true) = true then True else _; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩, trivial, lWire_ioW_fits hWin.2 hW _ (by ioW_fit_tac)⟩⟩
    ?_) htot (fun _ h => h)
  split
  · exact LWireOK.ret _ _ _ _ (Nat.zero_le _) ⟨trivial, trivial⟩ ⟨trivial, hstFit⟩
      ⟨trivial, ⟨by change salts.length + rem ≤ fsQ q; have := hReach.1; change salts.length + (rem + 1) ≤ fsQ q at this; omega, hReach.2⟩⟩
  · have hq_salts := Computational.Proofs.WordRAM.Session.FsSim1Inst.liftE_of_qFree I_R (TEmbed.mid (sessPrimSpec ℓ Pt)
    (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
      (Expr.var (O := atomicFsOps ℓ Pt C encT) (ReductionDsl.FsAtomicMacros.mapPureVar ReductionDsl.FsAtomicBundles.swBaseTy (Γ :=
        .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
        (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: CryptoGames.Ratchet.LibsignalInst.Costed.wireStTy (Pt :=
        Pt) ℓ :: Γ) Var.zero.succ)).fst rfl
    refine LWireOK.weaken (LWireOK.bind (bc := 0) (bk := fsQ q * 2 ^ 16 + (2 ^ 19 + xQ + xPost))
      (by rw [hq_salts]; exact LWireOK.ret _ _ 0 (fun s => s = salts) (Nat.zero_le _) trivial hstFit.1 rfl) fun s1 hs1 _ => ?_) (Nat.zero_add _).le (fun _ h => h)
    subst hs1
    refine LWireOK.weaken (LWireOK.bind (bc := 0) (bk := fsQ q * 2 ^ 16 + (2 ^ 19 + xQ + xPost))
      (LWireOK.ret _ _ 0 (fun sv => sv = av.2.2.2.2.1)
        (Nat.zero_le _) ⟨trivial, trivial⟩ (valFitsW_bv256 hWin.1 _) rfl) fun sv hsv _ => ?_)
        (Nat.zero_add _).le (fun _ h => h)
    subst hsv
    have hws := wireSlotE_ok hWin hW C encT hq32 idOf
      (Γ := .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
        (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: CryptoGames.Ratchet.LibsignalInst.Costed.wireStTy (Pt :=
        Pt) ℓ :: Γ)
      av.2.2.2.2.1 s1 rem hReach (.cons (av, ((ser, tag), salt32V ctSalt))
        (.cons (s1, aborted, didEnc) ρ₀))
    have hl_ws := Computational.Proofs.WordRAM.Session.FsSim1Inst.liftE_of_qFree I_R (TEmbed.mid (sessPrimSpec ℓ Pt)
      (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) _
      (qFree_wireSlotE C encT (q := q) idOf (Γ := .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: CryptoGames.Ratchet.LibsignalInst.Costed.wireStTy (Pt :=
        Pt) ℓ :: Γ))
    refine LWireOK.weaken (LWireOK.bind (bc := fsQ q * 2 ^ 16) (bk := 0 + (2 ^ 19 + xQ + xPost))
      (by dsimp only [lWireMacroBundle] at hl_ws; rw [hl_ws]; exact LWireOK.ret _ _ (fsQ q * 2 ^ 16) (fun (r : ℕ × List (BitVec 256 × ℕ)) => r.2.length + rem ≤ fsQ q ∧ ∀ u ∈ r.2, u.2 < fsQ q) hws.1 hws.2.1 hws.2.2.1 hws.2.2.2)
      fun pr hpr hprFit => ?_) (by rw [Nat.zero_add]) (fun _ h => h)
    rcases pr with ⟨slotN, salts'⟩
    refine LWireOK.ite _ _ _ _ 0 (2 ^ 19 + xQ + xPost) _ (Nat.zero_le _) ⟨trivial, fits_of_le_pow32 hWin.1 (by decide)⟩ ?_
    split
    · let ΓSlot : List (Ty (atomicSig ℓ Pt)) :=
        .prod .nat (.list (.prod BV256 .nat)) :: BV256 :: .list (.prod BV256 .nat) ::
          .prod slotAdT wireSaltCtT :: .prod (.list (.prod BV256 .nat)) (.prod .bool .bool) ::
          Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx (lWireMacroBundle (Pt :=
            Pt) C ℓ encT idOf).baseTy Γ
      let ρSlot : Env ΓSlot := Env.cons (t := .prod .nat (.list (.prod BV256 .nat))) (slotN, salts')
        (.cons (t := BV256) av.2.2.2.2.1 (.cons (t := .list (.prod BV256 .nat)) s1 (.cons (t :=
        .prod slotAdT wireSaltCtT) (av, ((ser, tag), salt32V ctSalt)) (.cons (t :=
        .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)) (s1, aborted, didEnc) ρ₀))))
      have hids := lIdsExpr_x_fit hWin hW C encT idOf (.fst (.fst (.snd (.var .zero)))) (.cons (t := slotAdT) av ρSlot) (by dsimp only [exprFitsW])
      have hwkl : ReductionDsl.Expr.wkTop1 (a := slotAdT) (Γ := ΓSlot)
        (lIdsExpr ℓ Pt C encT idOf (.fst (.fst (.snd (.var .zero))))) = lIdsExpr ℓ Pt C encT idOf (.fst (.fst (.snd (.var .zero)))) :=
        rfl
      refine LWireOK.weaken (LWireOK.bind (bc := 2 ^ 19 + (0 + xQ)) (bk := xPost)
        (Pc := fun y => ∀ hdr raw, y = some (hdr, raw) →
          (BitCodec.encode hdr.2.1).length ≤ fsWireAnsCap ℓ n .dec ∧
          (∀ bs, hdr.2.2 = some bs → (BitCodec.encode bs).length ≤ fsWireAnsCap ℓ n .dec) ∧
            (BitCodec.encode raw).length ≤ fsWireAnsCap ℓ n .dec)
        (LWireOK.bind (bc := 2 ^ 19) (bk := 0 + xQ)
          (LWireOK.ret _ ρSlot (2 ^ 19) (fun (qx : ((wireOtccaTargetIface ℓ Pt).dom .dec).denote) => qx.2 = (ser, tag))
            (by change (0 + exprExtra (fsEMF0 ℓ Pt C encT w) _ (.cons av ρSlot)) + 0 ≤ 2 ^ 19; erw [hwkl]; have := hids.1; dsimp only [exprExtra] at this; omega)
            ⟨⟨trivial, by erw [hwkl]; exact hids.2⟩, trivial⟩
            ⟨valFitsW_bytes_fixed hWin.1 _ (by change ((lIdsExpr ℓ Pt C encT idOf (.fst (.fst (.snd (.var .zero))))).eval (.cons av ρSlot)).length ≤ 256; rw [Computational.Proofs.ReductionDsl.FsAtomicOps.lIdsExpr_eval ℓ Pt C encT idOf, List.Vector.toList_length]; decide), hval_q.2.1⟩ rfl)
          fun qx hqx _ => LWireOK.query (.inl (.inr (.inr .dec))) (.var .zero)
            (.cons qx ρSlot) 0 xQ _ (Nat.zero_le _)
            (by rcases qx with ⟨ids, wct⟩; dsimp only at hqx; rw [hqx]
                have hq := wireQC_XQ_dec_le (Pt := Pt) (ℓ := ℓ) hw0 C encT (ids, (ser, tag)) (n := n)
                change (wireOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inr (.inr .dec)))
                  (ids, (ser, tag)) + 6 ≤ _
                dsimp only [xQ] at hq ⊢; omega)
            (by dsimp only [exprFitsW])
            (by rcases qx with ⟨ids, wct⟩; dsimp only at hqx; rw [hqx]; change (BitCodec.encode ser).length ≤ sessQueryMaxSlot ℓ n; exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ 321).trans hparts))
            (fun y hy => valFitsW_of_fsWirePadA hcapP hcapW (.inl (.inr (.inr .dec))) qx y hy)
            (fun y hy hdr raw hsome => by rw [hsome] at hy; exact wireHeader_parts_le qx hdr raw hy))
        fun r hr hrFit => lWire_dec_ret_ok hWin hPtF hW C encT hℓ rem ρ₀ (av, ((ser, tag), salt32V ctSalt)) s1 aborted didEnc s1 av.2.2.2.2.1 slotN salts' r hval_q.1 hprFit.2 hpr hrFit hr
          (hpub.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hparts))) xPost rfl)
        (by simp only [Nat.zero_add, Nat.add_assoc]; exact le_rfl) (fun _ h => h)
    · exact LWireOK.ret _ _ _ _ (Nat.zero_le _) ⟨trivial, trivial, trivial⟩ ⟨trivial, hprFit.2, trivial, trivial⟩ ⟨trivial, hpr⟩

end LWireHelpers

/-! ## 3. Public `lWire` phase certificates (`lWire_init_ok`, `lWire_finish_ok`, `lWire_hdflt`, `lWire_step_ok`) -/

theorem lWire_init_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n q : ℕ} (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party →
      IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let RL0 := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q)))
    exactX (fsWirePadA ℓ Pt C encT w hw0 n) (fsEMF0 ℓ Pt C encT w)
      (asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0)
        (wireOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode)
      RL0.init (.cons () .nil) ≤ fsOtherXMax ℓ n q - 2 ^ 24 ∧
    compFitsW w (aEnc ℓ Pt) (fsWirePadA ℓ Pt C encT w hw0 n) RL0.init (.cons () .nil) ∧
    compQFit (fsWirePadA ℓ Pt C encT w hw0 n) (lWireQ ℓ w n hw0 C encT) RL0.init (.cons () .nil) ∧
    ∀ v ∈ gsupp (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0))
      (fsWirePadA ℓ Pt C encT w hw0 n) (wireEval RL0.init (.cons () .nil)), lWireReach q (fsQ q) v.2 := by
  intro hw0 RL0
  change exactX _ _ _ (.ret (.pair .unit (.pair .nil (.pair (.bool false) (.bool false))))) _ ≤ _ ∧ _
  refine ⟨Nat.zero_le _, ⟨trivial, trivial, trivial, trivial⟩, trivial, fun v hv => ?_⟩
  cases mem_gsupp_pure hv; exact ⟨by change (0 : ℕ) + fsQ q ≤ fsQ q; omega, fun _ h => nomatch h⟩

theorem lWire_finish_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n q : ℕ} (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party →
      IdentityKey)
    (s : List (BitVec 256 × ℕ) × (Bool × Bool)) (b : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let RL0 := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q)))
    exactX (fsWirePadA ℓ Pt C encT w hw0 n) (fsEMF0 ℓ Pt C encT w)
      (asmExtCodeC (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0)
        (wireOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode)
      RL0.finish (.cons s (.cons b .nil)) ≤ fsOtherXMax ℓ n q - 2 ^ 24 ∧
    compFitsW w (aEnc ℓ Pt) (fsWirePadA ℓ Pt C encT w hw0 n) RL0.finish (.cons s (.cons b .nil)) ∧
    compQFit (fsWirePadA ℓ Pt C encT w hw0 n) (lWireQ ℓ w n hw0 C encT) RL0.finish (.cons s (.cons b .nil)) := by
  intro hw0 RL0; rcases s with ⟨salts, aborted, didEnc⟩
  have hf0 : Fits w 0 := fits_of_le_pow32 hWin.1 (by decide)
  have hok : LWireOK n hw0 C encT (Comp.ite (Expr.ite (.fst (.snd (.var .zero))) (.bool true) (.and (.not (.snd (.snd (.var .zero)))) (.not (.eqN (.nat 0) (.nat 0)))))
      (Comp.bind (.ret .unit) (.sample (I := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)) ReductionDsl.UniformSamplerTag.bool .unit))
      (.ret (.var (.succ .zero)))) (.cons (t := RL0.σ) (salts, aborted, didEnc)
        (.cons (t := .bool) b .nil)) (0 + 6) (fun _ => True) :=
    LWireOK.ite _ _ _ _ 0 6 (fun _ => True) (Nat.zero_le _) ⟨trivial, by dsimp only [exprFitsW]; split_ifs; exact ⟨trivial, hf0, hf0⟩⟩ (by
      split_ifs
      · exact LWireOK.bind (bc := 0) (bk := 6) (LWireOK.ret .unit _ 0 (fun _ => True)
        (Nat.zero_le _) trivial trivial trivial) fun _ _ _ =>
          { hx := by
              have hxs := unifSampCodeR_XS (I := fsPadIface ℓ Pt C encT (WireG ℓ)
                (wireOtccaTargetIfaceR ℓ Pt w hw0))
                (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w hw0) rfl ReductionDsl.UniformSamplerTag.bool ()
              change 0 + ((fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J :=
                wireOtccaTargetIfaceR ℓ Pt w hw0) w hw0).XS ReductionDsl.UniformSamplerTag.bool () +
                6) ≤ 6
              rw [show (fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J :=
                wireOtccaTargetIfaceR ℓ Pt w hw0) w hw0).XS ReductionDsl.UniformSamplerTag.bool () = 0 from hxs]
            hfit := ⟨trivial, fun _ _ => trivial⟩, hq := trivial, hval := fun _ _ => trivial, hpost :=
              fun _ _ => trivial }
      · exact LWireOK.ret _ _ 6 (fun _ => True) (Nat.zero_le _) trivial trivial trivial)
  exact ⟨hok.hx.trans (by unfold fsOtherXMax; omega), hok.hfit, hok.hq⟩

theorem lWire_hdflt {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
    {ℓ w n : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
    ∀ g x', lWireQ (Pt := Pt) ℓ w n hw0 C encT g x' →
      fsWirePadA ℓ Pt C encT w hw0 n g x' (I_pad.dec g x' (advDflt ℓ Pt (WireG ℓ) (I_pad.enc g x'))) := by
  intro I_R I_pad; let hI := wireOtccaSurjR ℓ Pt w hw0
  rintro ((o | ⟨_, hs⟩ | (g₀ : OTCCATag)) | _) x' hQ'
  · exact fsCovPrimAns_dflt o x'
  · exact nomatch hs
  · rw [advDflt_congr_heq ℓ Pt (WireG ℓ) ((fsPadSurj ℓ Pt C encT (WireG ℓ) _ hI).enc_eq _ x') _ _ ((fsPadSurj ℓ Pt C encT (WireG ℓ) _ hI).dec_heq _ x')]
    have hlay := wireOtcca_ans_layEnc g₀ x' ((wireOtccaSurj ℓ Pt).ansBack g₀ x' default)
    dsimp only [fsWirePadA] at hlay ⊢; erw [hlay]
    cases g₀ <;> (dsimp only [fsWireAnsCap]; change 1 ≤ _; omega)
  · exact hQ'.elim

theorem lWire_step_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
      (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (rem : ℕ) (t : (SlotG Pt ℓ).Domain) (st : List (BitVec 256 × ℕ) × (Bool × Bool))
    (hQt : slotQueryFit ℓ n t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t)
    (hReach : lWireReach q (rem + 1) st) :
    let hw0 := pos_of_ramWordWindow hWin
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
    let A := fsWirePadA ℓ Pt C encT w hw0 n
    let Q := lWireQ (Pt := Pt) ℓ w n hw0 C encT
    let RL0 := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)))
    exactX A cd.lWireRed.E cd.lWireRed.EC RL0.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q - 2 ^ 24 ∧
    compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ∧
    compQFit A Q RL0.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ∧
    ∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
      (match t with
       | .inl _ => match v.1 with | .inl o => ∀ ct, o = some ct → (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤ 48 * ℓ + 2 ^ 23 - 1 | .inr _ => False
       | .inr _ => match v.1 with | .inl _ => False | .inr _ => True) ∧
      lWireReach q rem v.2 := by
  intro hw0 cd I_R I_pad A Q RL0; let idOf := idsOf idA idB
  have hqFit := valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2
  have hstFit : ValFitsW w (aEnc ℓ Pt) (.prod (.list (.prod BV256 .nat)) (.prod .bool .bool)) st :=
    ⟨valFitsW_wireSaltList hWin.1 hq32 st.1 (by have := hReach.1; omega) hReach.2, trivial, trivial⟩
  obtain ⟨cEnc0, hcEnc0⟩ : ∃ cEnc0, cEnc0 = Comp.inlR _ (padL ℓ Pt)
    (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
    (noStbl I_R)
    (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT idOf)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lWireEncC C clampedProtoSignalCodec ℓ encT idOf 1 0 (fsQ q)
        (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))) := ⟨_, rfl⟩
  obtain ⟨cDec0, hcDec0⟩ : ∃ cDec0, cDec0 = Comp.inlR _ (padL ℓ Pt)
    (liftC I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
    (noStbl I_R)
    (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT idOf)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lWireDecC C clampedProtoSignalCodec ℓ encT idOf 1 0 (fsQ q)
        (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))) := ⟨_, rfl⟩
  have hHandle_eq : RL0.handle = Comp.caseSum (.var (.succ .zero)) cEnc0 cDec0 := by rw [hcEnc0, hcDec0]; rfl
  rw [hHandle_eq]
  rcases t with ⟨a, m⟩ | ⟨a, ⟨ser, tag⟩, ctSalt⟩
  · have hok := lWire_enc_ok hWin hPtF hW C encT hℓ hq32 idOf rem a m st hQt.1 hqFit hReach hstFit
      [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
        (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil)
    dsimp only at hok; rw [← hcEnc0] at hok
    dsimp only [exactX, compFitsW, compQFit, wireEval, Expr.eval, Env.get, exprExtra, exprFitsW]
    exact ⟨(Nat.zero_add _).le.trans hok.hx, ⟨trivial, hok.hfit⟩, hok.hq, hok.hpost⟩
  · have hok := lWire_dec_ok hWin hPtF hW C encT hℓ hq32 idOf rem a ser tag ctSalt st hQt.1 hqFit hReach hstFit
      [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
        (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, ((ser, tag), ctSalt)))) .nil)
    dsimp only at hok; rw [← hcDec0] at hok
    dsimp only [exactX, compFitsW, compQFit, wireEval, Expr.eval, Env.get, exprExtra, exprFitsW]
    exact ⟨(Nat.zero_add _).le.trans hok.hx, ⟨trivial, hok.hfit⟩, hok.hq, hok.hpost⟩


/-- **Runtime + `lWireQ` query-fit projection for `lWireRed` (`#34`)** so `SessionTouchedLWire`
can discharge `#34` at BOTH `fsWireAnsBudget ℓ n` AND trusted `wireAnsBudget ℓ`. -/
public theorem lWire_step_qFit_runtime {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let hI := wireOtccaSurjR ℓ Pt w hw0
    let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let A := fsWirePadA ℓ Pt C encT w hw0 n
    let Q := lWireQ (Pt := Pt) ℓ w n hw0 C encT
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
      slotQueryFit ℓ n t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    let RL := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0)
        (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).lWireRed)
    ∃ (Reach : ℕ → RL.σ.denote → Prop)
      (XI : Env [.unit] → ℕ) (XS : Env [RL.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ)
      (XF : Env [RL.σ, .bool] → ℕ),
      CompXB A cd.lWireRed.E cd.lWireRed.EC RL.init XI ∧
      CompXB A cd.lWireRed.E cd.lWireRed.EC RL.handle XS ∧
      CompXB A cd.lWireRed.E cd.lWireRed.EC RL.finish XF ∧
      XI (.cons () .nil) + 2 ^ 24 ≤ fsOtherXMax ℓ n q ∧
      (∀ rem t st, Q_in t → Reach (rem + 1) st →
        XS (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) + 2 ^ 24 ≤
          fsOtherXMax ℓ n q) ∧
      (∀ rem st b, Reach rem st → XF (.cons st (.cons b .nil)) + 2 ^ 24 ≤ fsOtherXMax ℓ n q) ∧
      compFitsW w (aEnc ℓ Pt) A RL.init (.cons () .nil) ∧
      (∀ rem t st, Q_in t → Reach (rem + 1) st →
        compFitsW w (aEnc ℓ Pt) A RL.handle
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ rem st b, Reach rem st →
        compFitsW w (aEnc ℓ Pt) A RL.finish (.cons st (.cons b .nil))) ∧
      compQFit A Q RL.init (.cons () .nil) ∧
      (∀ rem t st, Q_in t → Reach (rem + 1) st →
        compQFit A Q RL.handle
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ rem st b, Reach rem st →
        compQFit A Q RL.finish (.cons st (.cons b .nil))) ∧
      (∀ v ∈ gsupp I_pad A (wireEval RL.init (.cons () .nil)), Reach (fsQ q) v.2) ∧
      (∀ rem t st, rem < fsQ q → Q_in t → Reach (rem + 1) st →
        ∀ v ∈ gsupp I_pad A (wireEval RL.handle
            (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          (match t with
           | .inl _ => match v.1 with
             | .inl o => ∀ ct, o = some ct →
                 (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤ 48 * ℓ + 2 ^ 23 - 1
             | .inr _ => False
           | .inr _ => match v.1 with | .inl _ => False | .inr _ => True) ∧
          2 * (5 + (Computational.Proofs.WordRAM.Session.FsPhaseCodec.slotRTSer
            (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          Reach rem v.2) := by
  intro hw0 cd hI I_R I_pad _ _ A Q Q_in RL
  let idOf := idsOf idA idB
  have hR0_eq : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf (fsQ q)).lWireRed =
      fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) := by
    simp only [fsCostedRedsInst, hℓ, ↓reduceIte]
  let RL0 := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R
    (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q)))
  have hRL : RL = RL0 := by dsimp only [RL, RL0]; rw [hR0_eq]
  rw [hRL]
  let E0 := fsEMF0 ℓ Pt C encT w
  let EC0 := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
    (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0)
    (wireOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
  have hE_eq : cd.lWireRed.E = E0 := rfl
  have hEC_eq : cd.lWireRed.EC = EC0 := rfl
  rw [hE_eq, hEC_eq]
  have hFin : GsuppFiniteAll I_pad A :=
    gsuppFiniteAll_of_padA hPtL (fun _ _ _ h => h)
      (fun g₀ => ⟨wireOtccaCod_adm g₀, fsWireAnsCap ℓ n g₀, fun _ _ h => h⟩)
      (fun _ _ _ h => h)
  have hInit := lWire_init_ok (Pt := Pt) (ℓ := ℓ) (n := n) (q := q) hWin C encT idOf
  have hStep := lWire_step_ok hWin hPtF hℓ hq32 hW C idA idB encT
  have hFinOK := fun st b =>
    lWire_finish_ok (Pt := Pt) (ℓ := ℓ) (n := n) (q := q) hWin C encT idOf st b
  have hxMax : fsOtherXMax ℓ n q - 2 ^ 24 + 2 ^ 24 ≤ fsOtherXMax ℓ n q := by
    dsimp only [fsOtherXMax]; omega
  exact ⟨lWireReach q, _, _, _,
    compXB_exactX A E0 EC0 hFin RL0.init,
    compXB_exactX A E0 EC0 hFin RL0.handle,
    compXB_exactX A E0 EC0 hFin RL0.finish,
    (Nat.add_le_add_right hInit.1 (2 ^ 24)).trans hxMax,
    fun rem t st hQt hR => (Nat.add_le_add_right (hStep rem t st hQt hR).1 (2 ^ 24)).trans hxMax,
    fun _ st b _ => (Nat.add_le_add_right (hFinOK st b).1 (2 ^ 24)).trans hxMax,
    hInit.2.1,
    fun rem t st hQt hR => (hStep rem t st hQt hR).2.1,
    fun _ st b _ => (hFinOK st b).2.1,
    hInit.2.2.1,
    fun rem t st hQt hR => (hStep rem t st hQt hR).2.2.1,
    fun _ st b _ => (hFinOK st b).2.2,
    fun v hv => hInit.2.2.2 v hv,
    fun rem t st _ hQt hR v hv => by
      obtain ⟨hresp, hR'⟩ := (hStep rem t st hQt hR).2.2.2 v (by with_reducible exact hv)
      rcases t with ⟨_, _⟩ | ⟨_, _⟩
      · rcases v with ⟨o | o, _⟩
        · exact ⟨hresp, Computational.Proofs.WordRAM.Session.FsSimLWireBase.slotRT_inl_tS_ok
            (ℓ := ℓ) (q := q) w o (fun ct hct => (hresp ct hct).trans (by omega)), hR'⟩
        · exact False.elim hresp
      · rcases v with ⟨o | o, _⟩
        · exact False.elim hresp
        · exact ⟨trivial, Computational.Proofs.WordRAM.Session.FsSimLWireBase.slotRT_inr_tS_ok
            (ℓ := ℓ) (q := q) w o, hR'⟩⟩


end Computational.Proofs.WordRAM.Session.FsSimLWireInst
