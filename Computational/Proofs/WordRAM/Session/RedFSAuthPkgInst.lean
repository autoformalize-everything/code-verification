/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr  -- proof-setup: allow-public-import FsAuthReach, FsAuthQPre, FsAuthQPost, FsAuthBext, and RedFSAuthInitTrCr theorems appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOK  -- proof-setup: allow-public-import RouterBoundedInv, routerQueryMacroBudgetOfKd, and FsMultiRouterBudget appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import Fig8SimPkg, SessAdvUnliftSimHoles, and fig8RedParamsInst appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# `#47 redFSAuth` Concrete Router & Budget Instantiation (`Session/RedFSAuthPkgInst`, C7B-FS)

**Not trusted.** Instantiates `RouterQuerySessOK` (`routerQueryCert_of_hooks_kd` +
`aeadKDecExpr_joint_sessOK` + `baseSampBounds_sessDynKit`) and concrete operator, word-width,
and dynamic cost budgets (`fig8XI`, `fig8XS`, `fig8XF`) for **`#47 redFSAuth`**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped vecU8)
open CryptoVerification.E2E.RAM (FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV128 BV256 Comp Env Expr IdKey Iface Ops PK PlainT PtT Sig Ty U32 U8 Var
  atomicFig8Ops atomicFsOps atomicPureOps atomicSessionOps atomicSig atomicSymOps derivedMsgKeysT
  fig8HdrT fig8PubAdT fig8SmCodec fsRecvStT fsRrT fsSendStT fsaeadHeaderIface lctT lpubT slotAdT
  wireSaltCtT wireSignalHdrT)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length
  encode_sum_inl encode_sum_inr)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKEncExpr chainGenExpr eqFig8PubAdExpr
  eqLpubExpr eqPlainExpr eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr idKeyLitExpr
  lHeaderExpr lPubOfExpr opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr pkLitExpr
  saltOfSlotAdExpr signalEncodeSerOnlyExpr)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (liftFsExpr routerStTy toFsTag)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Sat Shp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessBaseWireBij
  sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsQC_dl_XQ_le fsQC_ij_XQ_le)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap fig8XF fig8XI fig8XS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReExprSOK (LiftOpHooks aExprL aWorkL mkFig8CapHooks
  mkFig8OpHooks)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (sessOpTag_len_grp sessOpTag_len_sym_hmac1
  sessOpTag_len_sym_nonHmac)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primQueryBnd_fs_opCap
  primQueryBnd_opCap_eqs)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.AutoSessRestRedFs (FsAnsPred FsSiteD)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr (FsAuthBext FsAuthHandleGoal
  FsAuthQPost FsAuthQPre FsAuthWd fsAuth_wd_cs_le fsAuth_wd_tr_le redFSAuthBInit
  redFSAuthBInit_le_fig8XI redFSAuthBcSend redFSAuthBfsSend redFSAuthBroot redFSAuthBstart
  redFSAuthTrLocalB redFSAuth_hTrCr_of_router redFSAuth_init_substSrcOK)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert redFSAuth_pkg26_of_core)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (encode_bytes_length
  encode_nat_length_le_of_lt_pow encode_opt_lct_length_eq encode_option_length_le
  encode_option_some_length)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (LocalRouterIn LocalRouterOut fsAuthCapIn
  fsAuthCapK redFSAuth4ArmCert_of_arms)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget RouterHooks
  RouterStInv caps_ofCaps fig8PubAdShp fits_maxWNat hybRecShp lpubShp maxWNat ofCaps ofCaps_le
  slotAdShp wireSaltCtShp wireSignalHdrShp)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (AeadKDecSessOK RouterBoundedInv
  RouterIn RouterOut aeadKDecExpr_joint_sessOK aeadKDecParseBudget aeadKDecParseScrutExpr
  aeadKDecSomeBodyExpr aeadKDecSomeWork aeadRDecOfKdBudget aeadREncBudget anyInTransitAsymBudget
  anyInTransitAtomE baseSampBounds_sessDynKit chainFromBudget decIdxSlotOfKdBudget
  encIdxRealBudget encIdxSlotBudget eqPlainBudget findInTransitAsymBudget findInTransitAtomE
  genStepKcBudget genUpToBudget hybHsShp lPubZeroBudget prgGenOpBudget realDlStepOfKdBudget
  realIjStepOfKdBudget realTrStepBudget receiveRealOfKdBudget receiveSlotOfKdBudget
  routerHooks_sound_of_sessWireAnsA_le routerQueryCert_conseq routerQueryCert_of_hooks_kd
  routerQueryLocalBudgetOfKd routerQueryMacroBudgetOfKd sampleIdealBudget sampleIdeal_appE
  sampleIdeal_initE sampleIdeal_lHdrBody0 sampleIdeal_u64E senderKeyBudget slotDlStepOfKdBudget
  slotIjStepOfKdBudget slotKeyBudget slotOtccaAsymBudget slotOtccaOfKdBudget slotSaltDecOfKdBudget
  slotSaltEncBudget slotTrStepBudget)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  isSessPureOverride ofCapAndNat sessPureHooks sessPureHooks_sound sessPureShp setBaseE)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  mkSessQueryCodeOfChal_opCap_prim_XQ_le sessOpAnsCap sessOpAnsCap_le_primCap)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (saltSlotShp)

/-! ## §1. Tight Router Operator Weights (`fsPureOpW`, `fsRouterOpW`) & `RouterHooks.Sound` -/

private theorem bits_lt256_of_fits {w k : ℕ} (hw192 : w ≤ 192) (hk : Fits w k) :
    ReductionDsl.bits k / 256 = 0 := by
  have hlt : k < 2 ^ 192 := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw192)
  unfold ReductionDsl.bits
  by_cases h0 : k = 0
  · subst h0; decide
  · have hlog : Nat.log 2 k < 192 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hlt
    omega

/-- Tight shape-indexed pure-op cost bound on `AtomicPureOp`. -/
def fsPureOpW (ℓ w : ℕ) (Pt : Type) :
    (p : ReductionDsl.AtomicPureOp) → Shp ((atomicPureOps ℓ Pt).dom p) → ℕ
  | .bytesEq m1 m2, s | .pbytesEq m1 m2, s =>
      1377 * ((m1 : ℕ) + (m2 : ℕ)) + 1377 * (min (s.1.2 / 9) (s.2.2 / 9) / w + 1)
  | .bytesAppend8, s | .bytesAppend16, s =>
      1377 * (2 + 2 * (s.1.2 / 288) + s.2.2 / 288 + 10)
  | .bytesTake m, s | .bytesDrop m, s =>
      1377 * ((m : ℕ) + 2 * (s.2.2 / 288) + 10)
  | .bytesTakeK m k, s => 1377 * ((m : ℕ) + (k : ℕ) + 2 * (s.2 / 288) + 6)
  | .bytesLen m, s => 1377 * (((m : ℕ) + 31) / 32 + ReductionDsl.bits m + 2 * (s.2 / 288) + 8)
  | .signalMsgParse, s => 1377 * ((ℓ / 32 + 18) + 4 * (s.2 / 288) + 24)
  | .bytesLit m v, _ | .pbytesLit m v, _ => 1377 * ((m : ℕ) + 2 * v.length + 6)
  | .u8Lit _, _ | .u32Lit _, _ | .pu32Lit _, _ | .u64Lit _, _
  | .bv128Lit _, _ | .bv256Lit _, _ | .bv512Lit _, _
  | .u8Eq, _ | .u8Lt, _ | .u32Eq, _ | .u32Lt, _ | .u32Add, _ | .u32Sub, _
  | .pu32Eq, _ | .u64Eq, _ | .u64Lt, _ | .u64Add, _ | .u64Sub, _
  | .bv128Eq, _ | .bv128Xor, _ | .bv256Eq, _ | .pkEq, _ | .idKeyEq, _
  | .u8OfNat, _ | .u32OfNat, _ | .pu32OfNat, _ | .u64OfNat, _
  | .u8ToNat, _ | .u32ToNat, _ | .pu32ToNat, _ | .u64ToNat, _
  | .pu32ToU32, _ | .u32ToPu32, _ | .u64Trunc8, _ | .u32BeBytes, _ | .u64LeBytes, _
  | .bv128ToBytes16, _ | .bv256ToBytes32, _ | .bv256ToPbytes32, _
  | .idKeySerialize, _ | .pkSerialize, _ => 200000
  | .bytesToU64Le, s | .bytesToBv128, s | .bytesToBv256, s | .pbytesToBv256, s
  | .idKeyOfPbytes, s | .pkOfPbytes, s => 1377 * (40 + s.2 / 288)
  | .plainDefault, _ | .plainToBytes, _ | .plainEq, _ => 1377 * (4 * (ℓ / 32) + 16)
  | p, s => 1377 * ((atomicPureOps ℓ Pt).cost p + (sessPureHooks ℓ Pt).opIo p s)

/-- Tight shape-indexed operator cost bound on `atomicFig8Ops` against `fsQC` (`sessOpAnsCap ℓ`). -/
def fsRouterOpW (ℓ w : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ
  | .inl (.inl p), s => fsPureOpW ℓ w Pt p s
  | .inl (.inr (.inl .ptEncPk)), _ => 3200000
  | .inl (.inr (.inr sm)), s =>
      match sm, s with
      | .aes256CbcEnc, _ => 54812 * ℓ + 50000000
      | .aes256CbcDec, s => 97 * s.2.2.2 + 54036 * ℓ + 50000000
      | .signalMsgEncode, s => 97 * (s.2.1.2 + s.2.2.1.2 + s.2.2.2.1.2) + 54036 * ℓ + 50000000
      | .signalMsgVerifyMac, s => 97 * (s.1.2 + s.2.1.2) + 3300000
      | .hmacSha256Op m, s =>
          97 * ((BitCodec.encode (SessOp.sym (.hmacSha256Op m))).length + s.2.2) + 3300000
      | _, _ => 3300000
  | .inr _, _ => 3300000

private theorem bytes_io_le_se {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {m : ℕ+}
    {s : ℕ × ℕ} {x : (B (ℓ := ℓ) (Pt := Pt) m).denote}
    (hx : Sat (aEnc ℓ Pt) (B m) s x) :
    x.length ≤ s.2 / 9 ∧ (x.length + 31) / 32 + 1 ≤ s.2 / 288 + 2 := by
  have he : (aEnc ℓ Pt (.bytes m) x).length ≤ s.2 := hx.2
  rw [aEnc_bytes_length] at he; omega

private theorem pbytes_len_le_se {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {m : ℕ+}
    {s : ℕ × ℕ} {x : (ReductionDsl.PB (ℓ := ℓ) (Pt := Pt) m).denote}
    (hx : Sat (aEnc ℓ Pt) (ReductionDsl.PB m) s x) :
    x.length ≤ s.2 / 9 ∧ (x.length + 31) / 32 + 1 ≤ s.2 / 288 + 2 := by
  have he : (aEnc ℓ Pt (.pbytes m) x).length ≤ s.2 := hx.2
  rw [aEnc_pbytes_length] at he; omega

section RouterSound

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "FsBI" =>
  sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
local notation "FsReI(" h ")" =>
  reSampI FsBI (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w h)
local notation "OPW" =>
  fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
local notation "FSQC(" h ")" =>
  fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w h n q

private theorem fsRouterOpW_pure_le (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {Af : AnsPred (FsReI(pos_of_ramWordWindow hWin))} (hfin : GsuppFiniteAll _ Af)
    (p : ReductionDsl.AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom p))
    (x : ((atomicPureOps ℓ Pt).dom p).denote)
    (hx : Sat (aEnc ℓ Pt) _ s x) (hfx : ValFitsW w (aEnc ℓ Pt) _ x) :
    (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (FSQC(pos_of_ramWordWindow hWin))).W.f
      (.inl (.inl (.inl (.inl p)))) x ≤ OPW (.inl (.inl p)) s := by
  have hw192 := hWin.2
  have hgp := (sessPureHooks_sound ℓ Pt (fun a => (hPt a).trans (by omega)) p s x hx).2
  change 1377 * (atomicPureOps ℓ Pt).cost p + 1377 * compSz ℓ Pt w p x ≤ fsPureOpW ℓ w Pt p s
  cases p with
  | bytesEq _ _ | pbytesEq _ _ =>
    have h1 := id (by first | exact (bytes_io_le_se hx.1).1 | exact (pbytes_len_le_se hx.1).1)
    have h2 := id (by first | exact (bytes_io_le_se hx.2).1 | exact (pbytes_len_le_se hx.2).1)
    have hm : min x.1.length x.2.length / w ≤ min (s.1.2 / 9) (s.2.2 / 9) / w :=
      Nat.div_le_div_right (le_min ((Nat.min_le_left _ _).trans h1) ((Nat.min_le_right _ _).trans h2))
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost, compSz]; omega
  | bytesAppend8 | bytesAppend16 =>
    have h1 := (bytes_io_le_se hx.1).1; have h2 := (bytes_io_le_se hx.2).1
    have hl : ∀ k, (x.1 ++ x.2.take k).length ≤ x.1.length + k := fun k => by
      rw [List.length_append]; have := List.length_take_le k x.2; omega
    have _ := hl 8; have _ := hl 16
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | bytesTake _ | bytesDrop _ =>
    have hb := bits_lt256_of_fits hw192 hfx.1; have h2 := (bytes_io_le_se hx.2).1
    have ht : (x.2.take x.1).length ≤ x.2.length := by rw [List.length_take]; exact Nat.min_le_right _ _
    have hd : (x.2.drop x.1).length ≤ x.2.length := by rw [List.length_drop]; omega
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | bytesTakeK _ k =>
    have h1 := (bytes_io_le_se hx).1
    have ht : (x.take k).length ≤ x.length := by rw [List.length_take]; exact Nat.min_le_right _ _
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | bytesLen _ =>
    have h1 := (bytes_io_le_se hx).1
    have hbits : ReductionDsl.bits x.length / 256 ≤ s.2 / 288 + 1 := by
      unfold ReductionDsl.bits; by_cases h0 : x.length = 0
      · rw [h0]; simp
      · have := Nat.log_le_self 2 x.length; omega
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | signalMsgParse =>
    have h1 := (bytes_io_le_se hx).1
    have hio : (atomicPureOps ℓ Pt).ioW .signalMsgParse x ≤ 2 * (x.length / 32) + 24 := by
      change ((x.length + 31) / 32 + 1) +
        (Ty.opt ReductionDsl.signalParsedT).io ((atomicPureOps ℓ Pt).eval .signalMsgParse x) ≤ _
      cases hres : (atomicPureOps ℓ Pt).eval .signalMsgParse x with
      | none => change ((x.length + 31) / 32 + 1) + 1 ≤ _; omega
      | some parsed =>
        rcases parsed with ⟨⟨v, rk, cnt, pn⟩, ct, pq, addr?⟩
        have hsum := signalMsgParse_eval_sum_le ℓ Pt x hres
        have haio : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io addr? ≤ (optBytesLen addr? + 31) / 32 + 2 := by
          cases addr? with
          | none => change 1 ≤ _; dsimp only [optBytesLen]; omega
          | some a => change 1 + ((a.length + 31) / 32 + 1) ≤ _; dsimp only [optBytesLen]; omega
        change ((x.length + 31) / 32 + 1) + (1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) +
          (1 + ((ct.length + 31) / 32 + 1) + (1 + ((pq.length + 31) / 32 + 1) +
            (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io addr?)))) ≤ _; omega
    have hdiv : x.length / 32 ≤ s.2 / 288 :=
      (Nat.div_le_div_right h1).trans_eq (Nat.div_div_eq_div_mul s.2 9 32)
    have hcsz : compSz ℓ Pt w .signalMsgParse x = (atomicPureOps ℓ Pt).ioW .signalMsgParse x := rfl
    dsimp only [fsPureOpW, ReductionDsl.AtomicPureOp.cost]; rw [hcsz]; omega
  | bytesLit _ _ | pbytesLit _ _ | u8Lit _ | u32Lit _ | pu32Lit _ | u64Lit _
  | bv128Lit _ | bv256Lit _ | bv512Lit _ | u8Eq | u8Lt | u32Eq | u32Lt | u32Add | u32Sub
  | pu32Eq | u64Eq | u64Lt | u64Add | u64Sub | bv128Eq | bv128Xor | bv256Eq | pkEq | idKeyEq
  | pu32ToU32 | u32ToPu32 | u64Trunc8 | plainDefault | plainEq =>
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | u8ToNat | u32ToNat | pu32ToNat | u64ToNat =>
    have hb : ReductionDsl.bits (by first | exact BitVec.toNat x | exact UInt32.toNat x) / 256 = 0 :=
      bits_lt256_of_fits (w := 64) (by norm_num)
        (by first | exact BitVec.isLt x | exact lt_trans (BitVec.isLt x) (by decide)
                  | exact lt_trans (UInt32.toNat_lt x) (by decide))
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | u32BeBytes | u64LeBytes | bv128ToBytes16 | bv256ToBytes32 | bv256ToPbytes32
  | idKeySerialize | pkSerialize | plainToBytes =>
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost, compSz, Ops.ioW, Ty.io,
      ReductionDsl.AtomicSort.io]
    simp only [ReductionDsl.AtomicPureOp.eval, CryptoGames.HMAC.toBEBytes, ReductionDsl.toLEBytes,
      CryptoGames.HMAC.keyToBytes32, SignalPqxdh.word256ToBytes, IdentityKey.serialize,
      PublicKey.serialize, List.length_ofFn, List.length_cons, List.Vector.toList_length]
    omega
  | u8OfNat | u32OfNat | pu32OfNat | u64OfNat =>
    have hb := bits_lt256_of_fits hw192 hfx
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | bytesToU64Le | bytesToBv128 | bytesToBv256 =>
    have h1 := (bytes_io_le_se hx).2
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | idKeyOfPbytes | pkOfPbytes | pbytesToBv256 =>
    have h1 := (pbytes_len_le_se hx).2
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | _ => dsimp only [fsPureOpW, compSz]; omega

section TblLe

attribute [local irreducible] Computational.Proofs.WordRAM.Session.Fig8TightCodecs.fsChalQC_tight

private theorem sessDynKit_Wq_eq (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Af : AnsPred (FsReI(by omega))} (hfin : GsuppFiniteAll _ Af)
    (qc : QueryCode FsBI) (g : (FsBI).Tag) (x : ((FsBI).dom g).denote) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.q g x = qc.XQ g x + 6 := rfl

local macro "pb_close1" pb:ident "," af:ident "," hf:ident "," h1:term "," e1:term : tactic =>
  `(tactic| (
    dsimp only [fsQC]; have hpb := $h1
    dsimp only [$pb:ident, primQueryBnd_fs_opCap] at hpb; dsimp only [fsRouterOpW]
    rw [$e1:term] at hpb; exact hpb.trans (by clear! $af:ident $hf:ident; omega)))

local macro "pb_close2" pb:ident "," af:ident "," hf:ident "," h1:term "," e1:term "," e2:term : tactic =>
  `(tactic| (
    dsimp only [fsQC]; have hpb := $h1
    dsimp only [$pb:ident, primQueryBnd_fs_opCap] at hpb; dsimp only [fsRouterOpW]
    rw [$e1:term, $e2:term] at hpb; exact hpb.trans (by clear! $af:ident $hf:ident; omega)))

private theorem fsRouterOpW_tbl_le (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {Af : AnsPred (FsReI(pos_of_ramWordWindow hWin))} (hfin : GsuppFiniteAll _ Af)
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
    (h : (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT
      decT lam (.inl (.inl o))).isSome = true)
    (s : Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o))
    (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote)
    (hx : Sat (aEnc ℓ Pt) _ s x) (_hfx : ValFitsW w (aEnc ℓ Pt) _ x) :
    (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (FSQC(pos_of_ramWordWindow hWin))).W.q
      (.inl ⟨.inl (.inl o), h⟩) x ≤ OPW o s := by
  rcases hWin with ⟨hw64, hw192⟩
  have hw0 : 0 < w := pos_of_ramWordWindow ⟨hw64, hw192⟩
  have hPt768 : ∀ a : Pt, (BitCodec.encode a).length ≤ 768 := fun a => (hPt a).trans (by omega)
  obtain ⟨hqPtEnc, _, hqDerive, hqAesEnc, hqSigBase, hqSigSlope, hqMacBase, hqMacSlope,
    hqDecBase, hqDecSlope, hqPtBase, hqPtLam, hqPtDh, hqExtPrf, hqRootExp, hqPtEq, _⟩ :=
    primQueryBnd_opCap_eqs (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) hw0
      (Computational.Proofs.WordRAM.Session.Fig8TightCodecs.fsChalQC_tight
        (ℓ := ℓ) (Pt := Pt) w hw0 (fsAnsCap ℓ q n) fsCapNat) hw64 hw192 hfin hPt768
  let hPB := primQueryBnd_fs_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capNat := fsCapNat) hw0 hw64 hw192 (fsAnsCap ℓ q n) hfin hPt768
  have hB32 : ∀ (bs : Bytes) (sb : Shp (B (ℓ := ℓ) (Pt := Pt) 32)),
      Sat (aEnc ℓ Pt) (B 32) sb bs → 9 * bs.length + 1 ≤ sb.2 := fun bs sb hb => by
    have h1 : (aEnc ℓ Pt (.bytes 32) bs).length ≤ sb.2 := hb.2; rwa [aEnc_bytes_length] at h1
  have hOptB : ∀ (addr : Option (List (BitVec 8))) (sb : Shp (.opt (B 32))),
      Sat (aEnc ℓ Pt) (.opt (B 32)) sb addr →
      9 * Computational.Proofs.WordRAM.Session.OuterDFPrngOps.optBytesLen addr ≤ sb.2 := by
    intro addr sb ha; cases addr with
    | none => exact Nat.zero_le _
    | some bs =>
      have := hB32 bs sb ha
      dsimp only [Computational.Proofs.WordRAM.Session.OuterDFPrngOps.optBytesLen]; omega
  have hCapOp : ∀ (o' : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (ho' : (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT
        decT lam (.inl (.inl o'))).isSome = true)
      (so : SessOp)
      (hTag : Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpOfBaseTag
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (I := fsaeadHeaderIface ℓ Pt) (.inl ⟨.inl (.inl o'), ho'⟩) = some so)
      (y : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o').denote) (L B : ℕ),
      (BitCodec.encode ((sessBaseWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (fsaeadHeaderWireBij ℓ Pt)).toQ (.inl ⟨.inl (.inl o'), ho'⟩) y)).length ≤ L →
      97 * L + 3002 * sessOpAnsCap ℓ so + w + 100000 ≤ B →
      (sessDynKit hw64 hw192 RAMMacros.none hfin (FSQC(hw0))).W.q (.inl ⟨.inl (.inl o'), ho'⟩) y ≤ B :=
    fun o' ho' so hTag y L B hLen hLe => by
      refine (sessDynKit_Wq_eq hw64 hw192 hfin _ _ _).trans_le ?_
      dsimp only [fsQC, fsSessQueryCode_opCap]
      have hm := mkSessQueryCodeOfChal_opCap_prim_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ)
        (Computational.Proofs.WordRAM.Session.Fig8TightCodecs.fsChalQC_tight
          (ℓ := ℓ) (Pt := Pt) w hw0 (fsAnsCap ℓ q n) fsCapNat) (.inl ⟨.inl (.inl o'), ho'⟩) so hTag y
      have hBound : 97 * L + (3002 * sessOpAnsCap ℓ so + w + 8000) ≤ B :=
        le_trans (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _) hLe
      exact hm.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 97 hLen) _).trans hBound)
  have hQEnc : ∀ (so : SessOp) (v2 : SessOp.Dom ℓ Pt so),
      (BitCodec.encode (Sum.inl (⟨so, v2⟩ : (sessPrimSpec ℓ Pt).Domain) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length =
        1 + ((BitCodec.encode so).length + (BitCodec.encode v2).length) := by
    intro so v2; rw [encode_sum_inl, List.length_cons]
    change (BitCodec.encode so ++ BitCodec.encode v2).length + 1 = _; rw [List.length_append]; omega
  have hFixed : ∀ (so : SessOp) (v2 : SessOp.Dom ℓ Pt so) (L : ℕ),
      (BitCodec.encode so).length ≤ 40 → (BitCodec.encode v2).length + 45 ≤ L →
      (BitCodec.encode (Sum.inl (⟨so, v2⟩ : (sessPrimSpec ℓ Pt).Domain) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ L :=
    fun so v2 L ht hv => by have := hQEnc so v2; clear * - this ht hv; omega
  have hFixedOp : ∀ (o' : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (ho' : (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT
        decT lam (.inl (.inl o'))).isSome = true)
      (so : SessOp)
      (hTag : Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpOfBaseTag
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (I := fsaeadHeaderIface ℓ Pt) (.inl ⟨.inl (.inl o'), ho'⟩) = some so)
      (y : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o').denote)
      (v2 : SessOp.Dom ℓ Pt so) (L B : ℕ),
      (sessBaseWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (fsaeadHeaderWireBij ℓ Pt)).toQ (.inl ⟨.inl (.inl o'), ho'⟩) y = Sum.inl ⟨so, v2⟩ →
      (BitCodec.encode so).length ≤ 40 → (BitCodec.encode v2).length + 45 ≤ L →
      97 * L + 3002 * sessOpAnsCap ℓ so + w + 100000 ≤ B →
      (sessDynKit hw64 hw192 RAMMacros.none hfin (FSQC(hw0))).W.q (.inl ⟨.inl (.inl o'), ho'⟩) y ≤ B :=
    fun o' ho' so hTag y v2 L B hEq ht hv hB =>
      hCapOp o' ho' so hTag y L B (hEq ▸ hFixed so v2 L ht hv) hB
  rcases o with ((p | (pe | sm)) | grp)
  · cases h
  · cases pe; pb_close1 hPB, Af, hfin, hPB.ok_ptEnc x, hqPtEnc
  · cases sm with
    | deriveMsgKeys =>
      rcases x with ⟨seed, ctr, salt?⟩; pb_close1 hPB, Af, hfin, hPB.ok_derive (seed, ctr, salt?), hqDerive
    | aes256CbcEnc =>
      rcases x with ⟨k, iv, m⟩; pb_close1 hPB, Af, hfin, hPB.ok_aesEnc (k, iv, m), hqAesEnc
    | aes256CbcDec =>
      rcases x with ⟨k, iv, ct⟩; have _ := hB32 ct s.2.2 hx.2.2
      pb_close2 hPB, Af, hfin, hPB.ok_aesDec k iv ct, hqDecSlope, hqDecBase
    | signalMsgEncode =>
      rcases x with ⟨⟨ver, rk, cnt, prev⟩, ct, pq, addr, idA, idB, mk⟩
      have _ := hB32 ct s.2.1 hx.2.1; have _ := hB32 pq s.2.2.1 hx.2.2.1
      have _ := hOptB addr s.2.2.2.1 hx.2.2.2.1
      pb_close2 hPB, Af, hfin, hPB.ok_sigEnc (ver, rk, cnt, prev) ct pq addr idA idB mk, hqSigBase, hqSigSlope
    | signalMsgVerifyMac =>
      rcases x with ⟨wire, addr, idA, idB, mk⟩
      have _ := hB32 wire s.1 hx.1; have _ := hOptB addr s.2.1 hx.2.1
      pb_close2 hPB, Af, hfin, hPB.ok_mac wire addr idA idB mk, hqMacBase, hqMacSlope
    | hmacSha256Op m =>
      rcases x with ⟨ck, bs⟩
      refine hCapOp _ h (.sym (.hmacSha256Op m)) rfl (ck, bs)
        ((BitCodec.encode (SessOp.sym (.hmacSha256Op m))).length + s.2.2 + 260) _ ?_
        (by dsimp only [fsRouterOpW, sessOpAnsCap]; clear * - hw192; omega)
      have hbs : (BitCodec.encode bs).length ≤ s.2.2 := by
        have h1 : (aEnc ℓ Pt (.bytes m) bs).length ≤ s.2.2 := hx.2.2
        rw [aEnc_bytes_length] at h1; rw [encode_bytes_length]; clear * - h1; omega
      have hlen := hQEnc (.sym (.hmacSha256Op m)) (ck, bs)
      change _ = 1 + ((BitCodec.encode (SessOp.sym (.hmacSha256Op m))).length +
        (BitCodec.encode (ck, bs)).length) at hlen
      rw [encode_prod_length, encode_bitVec_length] at hlen; dsimp only at hlen
      change (BitCodec.encode (Sum.inl ⟨SessOp.sym (.hmacSha256Op m), (ck, bs)⟩ :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ _
      clear * - hbs hlen; omega
    | sessionKeyPairGen =>
      let y : BitVec 256 := x
      exact hFixedOp _ h (.sym .sessionKeyPairGen) rfl x y 310 _ rfl
        (sessOpTag_len_sym_nonHmac .sessionKeyPairGen fun _ hc => by cases hc)
        (by rw [show (BitCodec.encode (α := SessOp.Dom ℓ Pt (.sym .sessionKeyPairGen)) y).length =
          (BitCodec.encode y).length from rfl, encode_bitVec_length]; omega)
        (by dsimp only [fsRouterOpW, sessOpAnsCap]; clear * - hw192; omega)
    | sessionRootCreateChain =>
      rcases x with ⟨rk, pk, priv⟩
      exact hFixedOp _ h (.sym .sessionRootCreateChain) rfl (rk, pk, priv) (rk, pk, priv) 820 _ rfl
        (sessOpTag_len_sym_nonHmac .sessionRootCreateChain fun _ hc => by cases hc)
        (by have := encode_publicKey_length pk; simp only [encode_prod_length, encode_bitVec_length]; omega)
        (by dsimp only [fsRouterOpW, sessOpAnsCap]; clear * - hw192; omega)
    | chainStep | aes256EncBlock | aes256DecBlock =>
      rcases x with ⟨a, b⟩
      exact hFixedOp _ h (.sym _) rfl (a, b) (a, b) 450 _ rfl
        (sessOpTag_len_sym_nonHmac _ fun _ hc => by cases hc)
        (by simp only [encode_prod_length, encode_bitVec_length]; omega)
        (by dsimp only [fsRouterOpW, sessOpAnsCap]; clear * - hw192; omega)
  · cases grp with
    | ptBase => pb_close1 hPB, Af, hfin, hPB.ok_ptBase x, hqPtBase
    | ptLam => pb_close1 hPB, Af, hfin, hPB.ok_ptLam x, hqPtLam
    | ptDh => pb_close1 hPB, Af, hfin, hPB.ok_ptDh x, hqPtDh
    | extractPrfTag => pb_close1 hPB, Af, hfin, hPB.ok_extractPrf x, hqExtPrf
    | rootExpandPrg => pb_close1 hPB, Af, hfin, hPB.ok_rootExpand x, hqRootExp
    | ptEq => pb_close1 hPB, Af, hfin, hPB.ok_ptEq x, hqPtEq
    | ptIsZero | ptEncBytes =>
      exact hFixedOp _ h (.grp _) rfl x x 560 _ rfl (sessOpTag_len_grp _) (by have := hPt x; omega)
        (by dsimp only [fsRouterOpW, sessOpAnsCap]; clear * - hw192; omega)

end TblLe

private theorem routerHooks_fsAuth_sound {capQ : ℕ} (hWin : RAMWordWindow w)
    (hPQ : fig8PrimCap ℓ ≤ capQ) (hQfit : Fits w capQ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (FsReI(pos_of_ramWordWindow hWin))
      (fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q)) :
    (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capQ (maxWNat w) OPW).Sound
      (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin) (aEnc ℓ Pt)
      (fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (FSQC(pos_of_ramWordWindow hWin))).W := by
  have hPrim : ∀ g₁ x y,
      fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q (.inl g₁) x y →
      Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessWireAnsA
        (fsaeadHeaderWireBij ℓ Pt) (fig8PrimCap ℓ) (.inl g₁) x y := by
    intro g₁ x y hy
    dsimp only [fsCertAns, fsChalAnsA_opCap,
      Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessAnsPred_opCap] at hy
    cases h : Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpOfBaseTag
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := fsaeadHeaderIface ℓ Pt) (.inl g₁) with
    | none => rw [h] at hy; exact le_trans hy (Nat.zero_le _)
    | some o => rw [h] at hy; exact le_trans hy (sessOpAnsCap_le_primCap ℓ o)
  exact routerHooks_sound_of_sessWireAnsA_le (fsaeadHeaderWireBij ℓ Pt) (pos_of_ramWordWindow hWin)
    (capPrim := fig8PrimCap ℓ) (by dsimp only [fig8PrimCap]; omega)
    (by dsimp only [fig8PrimCap]; omega) hPQ hQfit hPt OPW
    hPrim (fsRouterOpW_pure_le hWin hPt hfin) (fsRouterOpW_tbl_le hWin hPt hfin)

end RouterSound

/-! ## §2. Word-Width Budget `fsMultiRouterBudget_of_ramWidthOK` -/

private theorem fsMultiRouterBudget_of_ramWidthOK {ℓ w n qep q qep' : ℕ} {tL : Option ℕ} {t j : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep' : qep' ≤ q + 5) (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2)) (hj : j < q + 1) :
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    FsMultiRouterBudget w (fsAuthCapK ℓ) (2 * q) ℓ qR sIdx ∧
    FsMultiRouterBudget w (fsAuthCapIn ℓ n) (2 * q) ℓ qR sIdx ∧
    FsMultiRouterBudget w (fsAuthCapIn ℓ n + 72) (2 * q) ℓ qR sIdx := by
  intro sIdx qR
  have hw64 := hWin.1; have hw192 := hWin.2
  have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW; clear hW
  have htLt : t < qep' + 2 := (Finset.mem_Ico.mp ht).2
  have hBIn72 : FsMultiRouterBudget w (fsAuthCapIn ℓ n + 72) (2 * q) ℓ qR sIdx := by
    refine ⟨hw64, by dsimp only [fsAuthCapIn]; omega, ?_, ?_, ?_⟩
    · have hCapBound : fsAuthCapIn ℓ n + 72 ≤ 2 * n + 44388680 := by
        dsimp only [fsAuthCapIn]; have : (2 : ℕ) ^ 23 = 8388608 := (by norm_num); omega
      have hTerm1 :
          4 * (768 * (fsAuthCapIn ℓ n + 72 + ℓ) +
            16 * w * (8 * (fsAuthCapIn ℓ n + 72) + ℓ + 4096)) ≤
          (6144 + 1024 * w) * n + 4600000000000 := by nlinarith
      have hNPart : (6144 + 1024 * w) * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) :=
        (Nat.mul_le_mul_right n (by nlinarith [Nat.le_add_left 3 q])).trans
          (Nat.mul_le_mul_left _ (Nat.le_succ n))
      have hCPart : 4600000000000 ≤ 2 ^ 50 * (q + 2) :=
        le_trans (by norm_num : 4600000000000 ≤ 2 ^ 50 * 2) (Nat.mul_le_mul_left _ (by omega))
      exact lt_of_le_of_lt (hTerm1.trans (by omega)) hHead
    · have hmf : maxForwardJumps = 25000 := rfl
      have hqRLe : qR ≤ q + 2 := Nat.min_le_right _ _
      have hLin : 4 * ((2 * q + 1) * (maxForwardJumps + 1) + 2 * qR + 8) ≤ 200100 * (q + 2) := by
        rw [hmf]; omega
      exact lt_of_le_of_lt
        (hLin.trans (Nat.mul_le_mul_right _ (by norm_num : 200100 ≤ 2 ^ 50)))
        (lt_of_le_of_lt (by omega) hHead)
    · unfold Fits
      have htSub : t - healEpoch tL ≤ q + 7 := by omega
      have hsLe : sIdx ≤ 8 * (q + 2) ^ 2 := by dsimp only [sIdx]; nlinarith
      exact lt_of_le_of_lt
        (hsLe.trans (Nat.mul_le_mul_right _ (by norm_num : 8 ≤ 2 ^ 48)))
        (lt_of_le_of_lt (by omega) hHead)
  have hBIn : FsMultiRouterBudget w (fsAuthCapIn ℓ n) (2 * q) ℓ qR sIdx :=
    RouterQuerySessOK.FsMultiRouterBudget.mono_K
      (by dsimp only [fsAuthCapIn]; omega) (Nat.le_add_right _ 72) hBIn72
  have hBK : FsMultiRouterBudget w (fsAuthCapK ℓ) (2 * q) ℓ qR sIdx :=
    RouterQuerySessOK.FsMultiRouterBudget.mono_K
      (by dsimp only [fsAuthCapK]; omega) (by dsimp only [fsAuthCapK, fsAuthCapIn]; omega) hBIn
  exact ⟨hBK, hBIn, hBIn72⟩

/-! ## §3. Joint `AeadKDecSessOK`, `.dl`/`.ij` `Wd.q` Helpers, & `routerQueryCert_fsAuth` -/

private theorem aenv_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S} (s : Shp t) (ε : AEnv Γ) :
    (AEnv.cons s ε).get .zero = s := rfl

private theorem aenv_get_succ {S : Sig} {Γ : List (Ty S)} {a t : Ty S} (s : Shp a) (ε : AEnv Γ)
    (v : Var Γ t) : (AEnv.cons s ε).get (.succ v) = ε.get v := rfl

private theorem vecU8_length32 (v : List.Vector (BitVec 8) 32) : (vecU8 v).length = 32 := by
  simp [vecU8, CryptoVerification.E2E.toU8, v.toList_length]

/-- Tight joint-conservation `Bsome` bound for `aeadKDecSomeWork` at `capQ = fsAuthCapIn ℓ n + 72`. -/
@[expose] def fsAuthBsome (ℓ n : ℕ) : ℕ :=
  let capQ := fsAuthCapIn ℓ n + 72
  194 * capQ + 1377 * (2 * (capQ / 288) + (capQ + 74) / 576) + 54036 * ℓ + 62000000

private abbrev rH {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (capK capN : ℕ) :=
  RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
    capK capN (fsRouterOpW ℓ w Pt)

local macro "rwork_dsimp" : tactic =>
  `(tactic| (
    dsimp only [rH, RouterHooks, mkFig8CapHooks, mkFig8OpHooks, aWorkL, aExprL, liftFsExpr,
      opPure, opSym, opPtEncPk, inlOpsE, fsRouterOpW, fsPureOpW, sessPureHooks,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.overrideHooks, isSessPureOverride,
      sessPureShp, setBaseE, Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks,
      ofCapAndNat, wireSaltCtShp, slotAdShp, fig8PubAdShp, lpubShp, wireSignalHdrShp, ofCaps,
      Shp, Shp.max, Shp.zero, B, ReductionDsl.PB, atomicFig8Ops, atomicSymOps, ReductionDsl.Ops.sum,
      ReductionDsl.AtomicSymOp.cod, ReductionDsl.AtomicPureOp.cod, ReductionDsl.atomicPtEncOps]))

local macro "rwork_simp" : tactic =>
  `(tactic| (
    rwork_dsimp
    simp only [aenv_get_zero, aenv_get_succ, PNat.val_ofNat, ↓reduceIte,
      Nat.zero_add, Nat.add_zero, max_self, Nat.zero_max, Nat.max_zero]))

private theorem min_div9_div_w_le {w a b : ℕ} (hw64 : 64 ≤ w) : min (a / 9) (b / 9) / w ≤ a / 576 :=
  (Nat.div_le_div_right (Nat.min_le_left _ _)).trans
    ((Nat.div_le_div_left hw64 (by decide)).trans_eq (Nat.div_div_eq_div_mul a 9 64))

private theorem aeadKDecSomeWork_fsAuth_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) (hw64 : 64 ≤ w) (cCt cPq cAd : ℕ)
    (_hcCt : cCt ≤ fsAuthCapIn ℓ n + 72 + 72) (_hcPq : cPq ≤ fsAuthCapIn ℓ n + 72 + 72)
    (_hcAd : cAd ≤ fsAuthCapIn ℓ n + 72 + 72) (hcSum : cCt + cPq + cAd ≤ fsAuthCapIn ℓ n + 72 + 74) :
    aeadKDecSomeWork (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      idOf w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) cCt cPq cAd (fsRouterOpW ℓ w Pt) ≤
      fsAuthBsome ℓ n := by
  have hpq_div := min_div9_div_w_le (a := cPq) (b := fsAuthCapIn ℓ n + 72) hw64
  have had_div := min_div9_div_w_le (a := cAd) (b := fsAuthCapIn ℓ n + 72) hw64
  have hDiv576 : cPq / 576 + cAd / 576 ≤ (fsAuthCapIn ℓ n + 72 + 74) / 576 + 1 := by omega
  dsimp only [aeadKDecSomeWork, fsAuthBsome, aeadKDecSomeBodyExpr, lHeaderExpr,
    eqWireSignalHdrExpr, optBytesEqExpr, idKeyLitExpr, pkLitExpr, Expr.renameM]
  rwork_dsimp
  simp only [aenv_get_zero, aenv_get_succ, vecU8_length32, PNat.val_ofNat, ↓reduceIte,
    Nat.zero_add, Nat.add_zero, max_self, Nat.zero_max, Nat.max_zero]
  rw [show (9 * 8 + 1) / 288 = 0 by norm_num, show (9 * 32 + 1) / 288 = 1 by norm_num,
      show max (1377 * (32 + 2 * 32 + 6) + 1377 * (40 + 1)) 3200000 = 3200000 by norm_num]
  linarith

/-- Concrete per-tag router dynamic budget `qB` for `#47 redFSAuth`. -/
@[expose] def fsAuthRouterQBudget (ℓ w n q qR : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) : FSHdrTag → ℕ :=
  let capK := fsAuthCapK ℓ
  let capIn := fsAuthCapIn ℓ n
  let capQ := max capK (capIn + 72)
  let opW := fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
  let Bkd := aeadKDecParseBudget w capK capQ opW + fsAuthBsome ℓ n
  routerQueryMacroBudgetOfKd (idOf := idOf) (w := w) (FsAuthBext ℓ w n q)
    capK capIn (2 * q) qR 6 6 6 Bkd opW

private theorem fsAuth_wd_dlIj_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (isIj : Bool)
    (x2 : (fig8HdrT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (hhdr : x2.1.1 < 2 ^ 192) (hlv : x2.2.1 < 2 ^ 192)
    (hser : 9 * x2.2.2.1.1.length + 1 ≤ fsAuthCapIn ℓ n) :
    (match isIj with
    | false => (FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam).q (.inr (.inr .dl)) x2 ≤
        FsAuthBext ℓ w n q .dl
    | true => (FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam).q (.inr (.inr .ij)) x2 ≤
        FsAuthBext ℓ w n q .ij : Prop) := by
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  rcases x2 with ⟨⟨ep, t?⟩, lv⟩
  dsimp only [] at hhdr hlv hser
  have hH1 := encode_nat_length_le_of_lt_pow hhdr
  have hH2 := encode_option_length_le t? fun p _ => hPt p
  have hli := encode_nat_length_le_of_lt_pow hlv
  have hlct := encode_opt_lct_length_eq lv; rw [encode_option_some_length] at hlct
  cases isIj
  · have h := fsQC_dl_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 n q ((ep, t?), lv)
    have hlen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .dl ((ep, t?), lv)) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ fsAuthCapIn ℓ n + 2000 := by
      dsimp only [fsHdrToQ]
      rw [encode_sum_inr, List.length_cons, encode_sum_inl, List.length_cons,
        encode_sum_inr, List.length_cons, encode_prod_length, encode_prod_length]; linarith
    dsimp only [FsAuthWd, FsAuthBext, fsAuthCapIn] at hlen ⊢; exact h.trans (by linarith)
  · have h := fsQC_ij_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 n q ((ep, t?), lv)
    have hlen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ij ((ep, t?), lv)) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ fsAuthCapIn ℓ n + 2000 := by
      dsimp only [fsHdrToQ]
      rw [encode_sum_inr, List.length_cons, encode_sum_inr, List.length_cons,
        encode_prod_length, encode_prod_length]; linarith
    dsimp only [FsAuthWd, FsAuthBext, fsAuthCapIn] at hlen ⊢; exact h.trans (by linarith)

/-- Concrete `Wd.q` bound on `(sessDynKit … fsQC).W` for `.dl x2` (`≤ FsAuthBext ℓ w n q .dl`). -/
theorem fsAuth_wd_dl_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (x2 : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote)
    (hhdr : x2.1.1 < 2 ^ 192) (hlv : x2.2.1 < 2 ^ 192)
    (hser : 9 * x2.2.2.1.1.length + 1 ≤ fsAuthCapIn ℓ n) :
    (FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam).q (.inr (.inr .dl)) x2 ≤
      FsAuthBext ℓ w n q .dl :=
  fsAuth_wd_dlIj_le hWin hLawfulPt hPt C K Dh encPt encT decT lam false x2 hhdr hlv hser

/-- Concrete `Wd.q` bound on `(sessDynKit … fsQC).W` for `.ij x2` (`≤ FsAuthBext ℓ w n q .ij`). -/
theorem fsAuth_wd_ij_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (x2 : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote)
    (hhdr : x2.1.1 < 2 ^ 192) (hlv : x2.2.1 < 2 ^ 192)
    (hser : 9 * x2.2.2.1.1.length + 1 ≤ fsAuthCapIn ℓ n) :
    (FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam).q (.inr (.inr .ij)) x2 ≤
      FsAuthBext ℓ w n q .ij :=
  fsAuth_wd_dlIj_le hWin hLawfulPt hPt C K Dh encPt encT decT lam true x2 hhdr hlv hser

/-- `RInv` entry bridge (`RouterStInv` → `RouterBoundedInv`). -/
theorem fsAuth_rInv_of {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ u ≤ 2 * q, ∀ r, RouterStInv (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) u (maxWNat w) r →
      RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q) u r :=
  fun _ hu _ hr => ⟨by omega, hr⟩

/-- `RInv` exit bridge (`RouterBoundedInv` → `RouterStInv`). -/
theorem fsAuth_rInv_to {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ u ≤ 2 * q, ∀ r, RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q) u r →
      RouterStInv (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) u (maxWNat w) r :=
  fun _ _ _ hr => hr.2

private theorem routerQueryCert_conseq_caps
    {ℓ w q qR sIdx capK capIn : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0} {stage la : Bool}
    {FwdPre : (g : FSHdrTag) → ℕ → ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ} (hKFit : Fits w capK) (hIn72Fit : Fits w (capIn + 72))
    (hNat4 : Fits w (4 * ((2 * q + 1) * (maxForwardJumps + 1) + 2 * qR + 8)))
    (hAnsVal : ∀ g x2 y1, Ans (.inr (.inr (toFsTag g))) x2 y1 →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) y1)
    (hBase : RouterQueryCert (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idOf hw0 Ans Wd stage la sIdx qR
      (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK (2 * q))
      (RouterIn (ℓ := ℓ) (Pt := Pt) (w := w) FwdPre capK capIn (2 * q) sIdx)
      (RouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT)
        (fun g _ x2 y1 => Ans (.inr (.inr (toFsTag g))) x2 y1) capK capIn sIdx) qB) :
    RouterQueryCert (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idOf hw0 Ans Wd stage la sIdx qR
      (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK (2 * q))
      (fun g u x => u < 2 * q ∧ (x.1 = sIdx → FwdPre g u x.2) ∧
        (x.1 ≠ sIdx → LocalRouterIn capK capIn (maxWNat w) g x.2))
      (fun g u x y1 =>
        ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) y1 ∧
        ((x.1 = sIdx ∧ Ans (.inr (.inr (toFsTag g))) x.2 y1) ∨
         (x.1 ≠ sIdx ∧ LocalRouterOut C encT capK capIn (maxWNat w) u g x.2 y1))) qB := by
  have hMaxFit : Fits w (maxWNat w) := fits_maxWNat hw0
  have hNat4' : 4 * ((2 * q + 1) * (maxForwardJumps + 1) + 2 * qR + 8) < 2 ^ w := hNat4
  refine routerQueryCert_conseq hBase (fun g u x hp => ?_) (fun g u x y1 hp hq => ?_) (fun _ => le_rfl)
  · dsimp only [RouterIn]; refine ⟨Nat.le_of_lt hp.1, ?_⟩
    split_ifs with hx
    · exact hp.2.1 hx
    · have hloc := hp.2.2 hx
      cases g with
      | tr => exact ⟨⟨hloc.1, hloc.2.1⟩, hloc.2.2⟩
      | ch => exact ⟨⟨hloc.1, hloc.2.1⟩, hloc.2.2.1, hloc.2.2.2.2⟩
      | cs | cr => exact trivial
      | dl | ij =>
        exact ⟨sat_mono (aEnc ℓ Pt) fig8HdrT _ _ x.2.1
          (ofCaps_le (Nat.le_max_left _ _) le_rfl le_rfl fig8HdrT) hloc.1, hloc.2⟩
  · dsimp only [RouterOut] at hq
    split_ifs at hq with hx
    · exact ⟨hAnsVal g x.2 y1 hq, Or.inl ⟨hx, hq⟩⟩
    · have hu : u < 2 * q := hp.1
      have hu1Fit : Fits w (u + 1) := by
        have : u + 1 ≤ (2 * q + 1) * (maxForwardJumps + 1) :=
          (Nat.add_le_add_right (Nat.le_of_lt hu) 1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        show u + 1 < 2 ^ w; omega
      have hLimFit : Fits w ((u + 1) * (maxForwardJumps + 1)) := by
        have : (u + 1) * (maxForwardJumps + 1) ≤ (2 * q + 1) * (maxForwardJumps + 1) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_of_lt hu) 1)
        show (u + 1) * (maxForwardJumps + 1) < 2 ^ w; omega
      cases g with
      | tr | ch =>
        exact ⟨valFitsW_of_sat (enc := aEnc ℓ Pt) w (.opt lctT) (u + 1, wireSaltCtShp capK) y1
          ⟨hu1Fit, caps_ofCaps hKFit (Nat.two_pow_pos w) (Nat.two_pow_pos w) wireSaltCtT⟩ hq, Or.inr ⟨hx, hq⟩⟩
      | cs =>
        exact ⟨valFitsW_of_sat (enc := aEnc ℓ Pt) w (.opt fsSendStT)
          ((capK + 2, capK), maxWNat w) y1 ⟨hKFit, hMaxFit⟩ hq, Or.inr ⟨hx, hq⟩⟩
      | cr => exact ⟨by rw [hq]; trivial, Or.inr ⟨hx, hq⟩⟩
      | dl | ij =>
        exact ⟨valFitsW_of_sat (enc := aEnc ℓ Pt) w (.opt (fsRrT (.prod lpubT PlainT)))
          ((), ((u + 1) * (maxForwardJumps + 1), (lpubShp (capIn + 72), (capK + 2, capK)))) y1
          ⟨trivial, ⟨hLimFit, ⟨caps_ofCaps hIn72Fit (Nat.two_pow_pos w) (Nat.two_pow_pos w) lpubT, hKFit⟩⟩⟩ hq.1,
          Or.inr ⟨hx, ⟨hq.1, hq.2.2⟩⟩⟩

/-- **Concrete `RouterQueryCert` for `#47 redFSAuth`**. -/
theorem routerQueryCert_fsAuth {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5) (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2)) (hj : j < q + 1) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let Wd := FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    RouterQueryCert (idsOf idA idB) hw0 Ans Wd stage la sIdx qR
      (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q))
      (FsAuthQPre (n := n) (q := q) Wd sIdx)
      (FsAuthQPost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (w := w) (n := n) (q := q) sIdx)
      (fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        ℓ w n q qR Pt (idsOf idA idB)) := by
  intro hw0 Ans Wd sIdx qR
  have hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      Ans :=
    fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
  let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
  obtain ⟨hBK, hBIn, hBIn72⟩ := fsMultiRouterBudget_of_ramWidthOK hWin hℓ hW hqep' ht hj
  let idOf := idsOf idA idB
  let opW := fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
  have hHK := routerHooks_fsAuth_sound (n := n) (q := q) hWin
    (by dsimp only [fig8PrimCap, fsAuthCapK]; omega) hBK.fits_cap hPt hfin
  have hHIn := routerHooks_fsAuth_sound (n := n) (q := q) hWin
    (by dsimp only [fig8PrimCap, fsAuthCapIn]; omega) hBIn.fits_cap hPt hfin
  have hHIn72 := routerHooks_fsAuth_sound (n := n) (q := q) hWin
    (by dsimp only [fig8PrimCap, fsAuthCapIn]; omega) hBIn72.fits_cap hPt hfin
  have hCapMax : max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) = fsAuthCapIn ℓ n + 72 :=
    Nat.max_eq_right (by dsimp only [fsAuthCapK, fsAuthCapIn]; omega)
  have hKd : AeadKDecSessOK idOf (fsaeadHeaderIface ℓ Pt) hw0 Ans Wd (fsAuthCapK ℓ)
      (max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72))
      (aeadKDecParseBudget w (fsAuthCapK ℓ) (max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72)) opW +
        fsAuthBsome ℓ n) := by
    rw [hCapMax]
    exact aeadKDecExpr_joint_sessOK hBK hBIn72 opW hHIn72 (aeadKDecSomeWork_fsAuth_le idOf hWin.1)
  have hBase := routerQueryCert_of_hooks_kd
    (FwdPre := fun g _ x2 => Wd.q (.inr (.inr (toFsTag g))) x2 ≤ FsAuthBext ℓ w n q g)
    (FwdPost := fun g _ x2 y1 => fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr (toFsTag g))) x2 y1)
    (BqFwd := FsAuthBext ℓ w n q) stage la (by dsimp only [fsAuthCapIn]; omega) hBK hBIn72 opW
    hHK hHIn hHIn72 (baseSampBounds_sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc) hKd
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ _ hy => ⟨hy.2.1, hy⟩)
  exact routerQueryCert_conseq_caps hBK.fits_cap hBIn72.fits_cap hBK.2.2.2.1 (fun _ _ _ hy => hy.2.1) hBase

/-! ## §4. Concrete Per-Tag Router Budgets & `fig8XS` Closures -/

section BudgetLemmas

variable {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "OPW" =>
  fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
local notation "RH(" k "," m ")" =>
  rH (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) k m
local notation "CALL(" f ")" =>
  f (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
local notation "FsE(" Γ "," t ")" => Expr (atomicFsOps ℓ Pt C encT) Γ t

private theorem prgGenOpBudget_fsAuth_le :
    prgGenOpBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      (fsAuthCapK ℓ) OPW ≤ 12000000 := by
  have ht1 : (BitCodec.encode (SessOp.sym (.hmacSha256Op 1))).length ≤ 40 := sessOpTag_len_sym_hmac1
  dsimp only [prgGenOpBudget, chainGenExpr]; rwork_dsimp
  simp only [List.length_cons, List.length_nil, PNat.val_ofNat, ↓reduceIte, Nat.zero_add]; linarith

private theorem genUpToBudget_fsAuth_le :
    genUpToBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      (fsAuthCapK ℓ) 6 OPW ≤ 310000000000 := by
  have hPrg := CALL(prgGenOpBudget_fsAuth_le)
  dsimp only [genUpToBudget, genStepKcBudget] at hPrg ⊢
  have hmf : maxForwardJumps = 25000 := rfl; rw [hmf]; linarith

private theorem lPubZeroBudget_fsAuth_le (cap : ℕ) :
    lPubZeroBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      cap OPW ≤ 1377 * (6 * (cap / 288) + ℓ / 32 + 120) := by
  have h1 : (cap + 72) / 288 ≤ cap / 288 + 1 := by omega
  dsimp only [lPubZeroBudget, lPubOfExpr]; rwork_dsimp
  simp only [aenv_get_zero, List.length_replicate, PNat.val_ofNat, ↓reduceIte,
    Nat.zero_add, Nat.add_zero, max_self]
  rw [show (9 * 8 + 1) / 288 = 0 by norm_num]; linarith

private theorem aeadKDecParseBudget_fsAuth_le [BitCodec Pt] [SampleableType Pt] (n : ℕ) :
    aeadKDecParseBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) OPW ≤
      1377 * (6 * ((fsAuthCapIn ℓ n + 72) / 288) + ℓ / 32 + 120) := by
  have h1 : (fsAuthCapIn ℓ n + 72 + 72) / 288 ≤ (fsAuthCapIn ℓ n + 72) / 288 + 1 := by omega
  dsimp only [aeadKDecParseBudget, aeadKDecParseScrutExpr]; rwork_dsimp
  simp only [aenv_get_zero, List.length_replicate, PNat.val_ofNat, ↓reduceIte, Nat.zero_add]
  rw [show (9 * 8 + 1) / 288 = 0 by norm_num]; linarith

private theorem aeadRDecOfKdBudget_fsAuth_le (n Bkd : ℕ) :
    aeadRDecOfKdBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      (fsAuthCapIn ℓ n + 72) Bkd OPW ≤ Bkd + 4000000 := by
  dsimp only [aeadRDecOfKdBudget, saltOfSlotAdExpr]; rwork_simp; linarith

section LiftRw
variable {Γ : List (Ty (atomicSig ℓ Pt))} (H : LiftOpHooks ℓ Pt C Dh encPt encT lam) (ε : AEnv Γ)
local notation "AW(" e ")" => aWorkL w H ε (liftFsExpr (C := C) (encT := encT) e)
local notation "AE(" e ")" => Prod.fst (aExprL w H ε (liftFsExpr (C := C) (encT := encT) e))
private theorem aWorkL_lift_var {t} (v : Var Γ t) : AW(.var v) = 0 := rfl
private theorem aWorkL_lift_unit : AW(.unit) = 0 := rfl
private theorem aWorkL_lift_nat (k : ℕ) : AW(.nat k) = 0 := rfl
private theorem aWorkL_lift_none {t} : AW((.none : FsE(Γ, .opt t))) = 0 := rfl
private theorem aWorkL_lift_some {t} (a : FsE(Γ, t)) : AW(.some a) = AW(a) := rfl
private theorem aWorkL_lift_pair {t u} (a : FsE(Γ, t)) (b : FsE(Γ, u)) :
    AW(.pair a b) = AW(a) + AW(b) := rfl
private theorem aWorkL_lift_fst {t u} (a : FsE(Γ, .prod t u)) : AW(.fst a) = AW(a) := rfl
private theorem aWorkL_lift_snd {t u} (a : FsE(Γ, .prod t u)) : AW(.snd a) = AW(a) := rfl
private theorem aWorkL_lift_sub (a b : FsE(Γ, .nat)) : AW(.sub a b) = AW(a) + AW(b) := rfl
private theorem aWorkL_lift_eqN (a b : FsE(Γ, .nat)) : AW(.eqN a b) = AW(a) + AW(b) := rfl
private theorem aWorkL_lift_modK (k : ℕ) (a : FsE(Γ, .nat)) : AW(.modK k a) = AW(a) := rfl
private theorem aWorkL_lift_ite {t} (c : FsE(Γ, .bool)) (a b : FsE(Γ, t)) :
    AW(.ite c a b) = AW(c) + max AW(a) AW(b) := rfl
private theorem aWorkL_lift_and (a b : FsE(Γ, .bool)) : AW(.and a b) = AW(a) + AW(b) := rfl
private theorem aWorkL_lift_letE {t u} (e : FsE(Γ, t)) (b : FsE(t :: Γ, u)) :
    AW(.letE e b) = AW(e) + aWorkL w H (.cons AE(e) ε) (liftFsExpr b) := rfl
private theorem aWorkL_lift_caseOpt {t u} (e : FsE(Γ, .opt t)) (n : FsE(Γ, u)) (s : FsE(t :: Γ, u)) :
    AW(.caseOpt e n s) =
      AW(e) + max AW(n) (aWorkL w H (.cons (t := t) (aExprL w H ε (liftFsExpr e)).1 ε) (liftFsExpr s)) := rfl
private theorem aExprL_fst_var {t} (v : Var Γ t) : AE(.var v) = ε.get v := rfl
private theorem aExprL_fst_nat (k : ℕ) : AE(.nat k) = (show Shp .nat from k) := rfl
private theorem aExprL_fst_none {t} : AE((.none : FsE(Γ, .opt t))) = Shp.zero t := rfl
private theorem aExprL_fst_some {t} (a : FsE(Γ, t)) : AE(.some a) = AE(a) := rfl
private theorem aExprL_fst_pair {t u} (a : FsE(Γ, t)) (b : FsE(Γ, u)) :
    AE(.pair a b) = (AE(a), AE(b)) := rfl
private theorem aExprL_fst_fst {t u} (a : FsE(Γ, .prod t u)) : AE(.fst a) = AE(a).1 := rfl
private theorem aExprL_fst_snd {t u} (a : FsE(Γ, .prod t u)) : AE(.snd a) = AE(a).2 := rfl
private theorem aExprL_fst_sub (a b : FsE(Γ, .nat)) : AE(.sub a b) = AE(a) := rfl
private theorem aExprL_fst_caseOpt {t u} (e : FsE(Γ, .opt t)) (n : FsE(Γ, u)) (s : FsE(t :: Γ, u)) :
    AE(.caseOpt e n s) = Shp.max u AE(n)
      (aExprL w H (.cons (t := t) (aExprL w H ε (liftFsExpr e)).1 ε) (liftFsExpr s)).1 := rfl
private theorem aExprL_fst_opPure (p : ReductionDsl.AtomicPureOp) (e : FsE(Γ, p.dom ℓ Pt)) :
    AE(opPure ℓ Pt C encT p e) = H.opShp (.inl (.inl p)) AE(e) := rfl
end LiftRw

private theorem aWorkL_opPtEncPk {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (e : FsE(Γ, PtT)) :
    aWorkL w (RH(capK, capN)) ε (liftFsExpr (opPtEncPk ℓ Pt C encT e)) =
      aWorkL w (RH(capK, capN)) ε (liftFsExpr e) + 3200000 := rfl

private theorem aWorkL_letE_opSym_sigEnc {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (capK capN : ℕ) (ε : AEnv Γ)
    (arg : FsE(Γ, ReductionDsl.AtomicSymOp.dom ℓ Pt .signalMsgEncode)) (body : FsE(B 32 :: Γ, t)) :
    let H := RH(capK, capN)
    aWorkL w H ε (liftFsExpr (.letE (opSym ℓ Pt C encT .signalMsgEncode arg) body)) =
      aWorkL w H ε (liftFsExpr (opSym ℓ Pt C encT .signalMsgEncode arg)) +
        aWorkL w H (.cons (t := B 32) (capK + 2, capK) ε) (liftFsExpr body) := rfl

private theorem aWorkL_opPure_step {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (p : ReductionDsl.AtomicPureOp) (e : FsE(Γ, p.dom ℓ Pt)) :
    let H := RH(capK, capN)
    aWorkL w H ε (liftFsExpr (opPure ℓ Pt C encT p e)) =
      aWorkL w H ε (liftFsExpr e) + fsPureOpW ℓ w Pt p (aExprL w H ε (liftFsExpr e)).1 := rfl

private theorem aWorkL_idKeyLit {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (ik : IdentityKey) :
    aWorkL w (RH(capK, capN)) ε (liftFsExpr (idKeyLitExpr ℓ Pt C encT ik)) =
      1377 * (32 + 2 * 32 + 6) + 1377 * (40 + 1) := by
  dsimp only [idKeyLitExpr]
  rw [aWorkL_opPure_step, aWorkL_opPure_step, aWorkL_lift_unit, aExprL_fst_opPure]
  rwork_dsimp; rw [vecU8_length32]; norm_num

private theorem aWorkL_pkLit {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (pk : PublicKey) :
    aWorkL w (RH(capK, capN)) ε (liftFsExpr (pkLitExpr ℓ Pt C encT pk)) =
      1377 * (32 + 2 * 32 + 6) + 1377 * (40 + 1) := by
  dsimp only [pkLitExpr]
  rw [aWorkL_opPure_step, aWorkL_opPure_step, aWorkL_lift_unit, aExprL_fst_opPure]
  rwork_dsimp; rw [vecU8_length32]; norm_num

private theorem aWorkL_opSym_sigEnc_tup {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (sHdr : FsE(Γ, .prod U8 (.prod PK (.prod U32 U32))))
    (ct pq : FsE(Γ, B 32)) (ad : FsE(Γ, .opt (B 32)))
    (id1 id2 : FsE(Γ, IdKey)) (mk : FsE(Γ, BV256)) :
    let H := RH(capK, capN)
    aWorkL w H ε (liftFsExpr (opSym ℓ Pt C encT .signalMsgEncode
        (.pair sHdr (.pair ct (.pair pq (.pair ad (.pair id1 (.pair id2 mk)))))))) =
      (aWorkL w H ε (liftFsExpr sHdr) + (aWorkL w H ε (liftFsExpr ct) + (aWorkL w H ε (liftFsExpr pq) +
        (aWorkL w H ε (liftFsExpr ad) + (aWorkL w H ε (liftFsExpr id1) +
          (aWorkL w H ε (liftFsExpr id2) + aWorkL w H ε (liftFsExpr mk))))))) +
      (97 * ((aExprL w H ε (liftFsExpr ct)).1.2 + (aExprL w H ε (liftFsExpr pq)).1.2 +
        (aExprL w H ε (liftFsExpr ad)).1.2) + 54036 * ℓ + 50000000) := rfl

private theorem aWorkL_opSym_aesEnc {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (arg : FsE(Γ, ReductionDsl.AtomicSymOp.dom ℓ Pt .aes256CbcEnc)) :
    let H := RH(capK, capN)
    aWorkL w H ε (liftFsExpr (opSym ℓ Pt C encT .aes256CbcEnc arg)) =
      aWorkL w H ε (liftFsExpr arg) + (54812 * ℓ + 50000000) := rfl

private theorem aExprL_fst_opSym_aesEnc {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ)
    (ε : AEnv Γ) (arg : FsE(Γ, ReductionDsl.AtomicSymOp.dom ℓ Pt .aes256CbcEnc)) :
    (aExprL w (RH(capK, capN)) ε (liftFsExpr (opSym ℓ Pt C encT .aes256CbcEnc arg))).1 =
      (capK + 2, capK) := rfl

private theorem aeadKEnc_work_le (idOf : Party → IdentityKey) (capK capN : ℕ) :
    aWorkL w (RH(capK, capN))
      (.cons (ofCaps capK 0 0 derivedMsgKeysT, (slotAdShp capK capN, (capK + 2, capK))) .nil)
      (liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf)) ≤
      108848 * ℓ + 97 * capK + 20000 * (capK / 288) + 120000000 := by
  have hb32 : ReductionDsl.bits 32 ≤ 6 := by decide
  have hm8 : min (9 * 8 + 1) capK / 288 = 0 :=
    Nat.div_eq_of_lt ((min_le_left _ _).trans_lt (by norm_num))
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr]
  rw [aWorkL_letE_opSym_sigEnc, aWorkL_opSym_sigEnc_tup, aWorkL_opSym_aesEnc, aExprL_fst_opSym_aesEnc]
  simp only [aWorkL_idKeyLit, aWorkL_pkLit, aWorkL_opPtEncPk, aWorkL_opPure_step,
    aWorkL_lift_var, aWorkL_lift_unit, aWorkL_lift_nat, aWorkL_lift_none, aWorkL_lift_some,
    aWorkL_lift_pair, aWorkL_lift_fst, aWorkL_lift_snd, aWorkL_lift_sub, aWorkL_lift_eqN,
    aWorkL_lift_modK, aWorkL_lift_ite, aWorkL_lift_caseOpt, aExprL_fst_var, aExprL_fst_nat,
    aExprL_fst_none, aExprL_fst_some, aExprL_fst_pair, aExprL_fst_fst, aExprL_fst_snd,
    aExprL_fst_sub, aExprL_fst_caseOpt, aExprL_fst_opPure]
  rwork_simp
  rw [show (32 + 31) / 32 = 1 by norm_num,
      show max (1377 * (32 + 2 * 32 + 6) + 1377 * (40 + 1)) 3200000 = 3200000 by norm_num, hm8]
  omega

private theorem aeadKEnc_fsAuth_le (idOf : Party → IdentityKey) :
    aWorkL w (RH(fsAuthCapK ℓ, maxWNat w))
      (.cons (ofCaps (fsAuthCapK ℓ) 0 0 derivedMsgKeysT,
        (slotAdShp (fsAuthCapK ℓ) (maxWNat w), (fsAuthCapK ℓ + 2, fsAuthCapK ℓ))) .nil)
      (liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf)) ≤ 135000 * ℓ + 2800000000 := by
  refine (CALL(aeadKEnc_work_le) idOf (fsAuthCapK ℓ) (maxWNat w)).trans ?_
  have hCapK : fsAuthCapK ℓ = 36 * ℓ + 8388608 := by dsimp only [fsAuthCapK]; norm_num
  have hDivK : fsAuthCapK ℓ / 288 ≤ ℓ + 29128 := by rw [hCapK]; exact Nat.div_le_of_le_mul (by linarith)
  linarith

private theorem aeadREncBudget_fsAuth_le (idOf : Party → IdentityKey) :
    aeadREncBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (w := w) (fsAuthCapK ℓ) OPW ≤ 135000 * ℓ + 2810000000 := by
  have hke := CALL(aeadKEnc_fsAuth_le) idOf
  have hsalt : aWorkL (Γ := [.prod BV256 (.prod slotAdT (PlainT (ℓ := ℓ) (Pt := Pt)))]) w
      (RH(fsAuthCapK ℓ, maxWNat w))
      (.cons ((fsAuthCapK ℓ + 2, fsAuthCapK ℓ),
        (slotAdShp (fsAuthCapK ℓ) (maxWNat w), (fsAuthCapK ℓ + 2, fsAuthCapK ℓ))) .nil)
      (liftFsExpr (opSym ℓ Pt C encT .deriveMsgKeys (.pair (.fst (.var .zero))
        (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
          (.some (saltOfSlotAdExpr ℓ Pt C encT (.fst (.snd (.var .zero))))))))) ≤ 10000000 := by
    dsimp only [saltOfSlotAdExpr]; rwork_simp; linarith
  dsimp only [aeadREncBudget]; linarith

private theorem sampleIdeal_ser_work_le (capK capN : ℕ) :
    aWorkL (Γ := [.prod wireSignalHdrT (B 32)]) w (RH(capK, capN))
      (.cons (wireSignalHdrShp capK, (capK + 2, capK)) .nil)
      (liftFsExpr (signalEncodeSerOnlyExpr ℓ Pt C encT)) ≤
      54036 * ℓ + 97 * capK + 12000 * (capK / 288) + 60000000 := by
  have hb32 : ReductionDsl.bits 32 ≤ 6 := by decide
  dsimp only [signalEncodeSerOnlyExpr]
  rw [aWorkL_letE_opSym_sigEnc, aWorkL_opSym_sigEnc_tup, aWorkL_idKeyLit]
  simp only [aWorkL_opPure_step, aWorkL_lift_var, aWorkL_lift_unit, aWorkL_lift_nat,
    aWorkL_lift_none, aWorkL_lift_some, aWorkL_lift_pair, aWorkL_lift_fst, aWorkL_lift_snd,
    aWorkL_lift_sub, aWorkL_lift_caseOpt, aExprL_fst_var, aExprL_fst_nat, aExprL_fst_none,
    aExprL_fst_some, aExprL_fst_pair, aExprL_fst_fst, aExprL_fst_snd, aExprL_fst_sub,
    aExprL_fst_caseOpt, aExprL_fst_opPure]
  rwork_simp; rw [show (32 + 31) / 32 = 1 by norm_num]; omega

private theorem sampleIdealBudget_fsAuth_le (hℓ : ℓ < 10 ^ 6) :
    sampleIdealBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      (fsAuthCapK ℓ) 6 OPW ≤ 70000 * ℓ + 5520000000000 := by
  let H := RH(fsAuthCapK ℓ, maxWNat w)
  have hnB : nBlocks ℓ ≤ 62500 := by
    dsimp only [nBlocks]; have : ℓ / 16 < 62500 := Nat.div_lt_of_lt_mul (by linarith); linarith
  have hinit : aWorkL (Γ := [slotAdT]) w H (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w)) .nil)
      (sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam)) ≤ 500000 := by
    dsimp only [H, sampleIdeal_initE]; rwork_dsimp; simp only [List.length_nil, PNat.val_ofNat]; linarith
  have happ : 6 + aWorkL (Γ := [BV128, B 32, slotAdT]) w H
      (.cons (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
        (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w)) .nil)))
      (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam)) ≤ 88000000 := by
    have hDiv9 : (9 * ℓ + 256) / 288 ≤ 31251 := Nat.div_le_of_le_mul (by linarith)
    dsimp only [H, sampleIdeal_appE]; rwork_simp; rw [show (9 * 16 + 1) / 288 = 0 by norm_num]; linarith
  have hmul := (Nat.mul_le_mul hnB happ).trans (by norm_num : 62500 * 88000000 ≤ 5500000000000)
  have hu64 : 6 + aWorkL (Γ := [BV128, B 32, slotAdT]) w H
      (.cons (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) (.cons (fsAuthCapK ℓ + 2, fsAuthCapK ℓ)
        (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w)) .nil)))
      (sampleIdeal_u64E (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam)) ≤ 1000000 := by
    dsimp only [H, sampleIdeal_u64E]; rwork_simp
    rw [show (9 * 16 + 1) / 288 = 0 by norm_num, show min (9 * 8 + 1) (9 * 16 + 1) / 288 = 0 by norm_num]
    linarith
  have hlHdr : max (aWorkL (Γ := [slotAdT]) w H (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w)) .nil)
        (liftFsExpr (lHeaderExpr ℓ Pt C encT (.var .zero))))
      (aWorkL (Γ := [slotAdT]) w H (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w)) .nil)
        (sampleIdeal_lHdrBody0 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam))) ≤ 10000000 := by
    dsimp only [H, sampleIdeal_lHdrBody0, lHeaderExpr, pkLitExpr]; rwork_dsimp
    simp only [vecU8_length32, PNat.val_ofNat, ↓reduceIte, Nat.zero_add, Nat.add_zero, max_self]
    rw [show (9 * 32 + 1) / 288 = 1 by norm_num,
        show max (1377 * (32 + 2 * 32 + 6) + 1377 * (40 + 1)) 3200000 = 3200000 by norm_num]; linarith
  have hser : aWorkL (Γ := [.prod wireSignalHdrT (B 32)]) w H
      (.cons (wireSignalHdrShp (fsAuthCapK ℓ), (fsAuthCapK ℓ + 2, fsAuthCapK ℓ)) .nil)
      (liftFsExpr (signalEncodeSerOnlyExpr ℓ Pt C encT)) ≤ 70000 * ℓ + 1600000000 := by
    refine (CALL(sampleIdeal_ser_work_le) (fsAuthCapK ℓ) (maxWNat w)).trans ?_
    have hCapK : fsAuthCapK ℓ = 36 * ℓ + 8388608 := by dsimp only [fsAuthCapK]; norm_num
    have hDivK : fsAuthCapK ℓ / 288 ≤ ℓ + 29128 := by rw [hCapK]; exact Nat.div_le_of_le_mul (by linarith)
    linarith
  dsimp only [sampleIdealBudget, H] at hinit hmul hu64 hlHdr hser ⊢; linarith

private theorem slotKeyBudget_fsAuth_le (q qR : ℕ) (idOf : Party → IdentityKey)
    {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    (tailCtx : AEnv (Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx
      (Computational.Proofs.ReductionDsl.FsAtomicBundles.slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ)) :
    slotKeyBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (w := w) (fsAuthCapK ℓ) (2 * q) qR 6 6 OPW tailCtx ≤ 2000000 * (q + 2) + 5000000 := by
  have hmin : min (2 * qR + 4) (2 * q) * 200000 ≤ (2 * q) * 200000 :=
    Nat.mul_le_mul_right 200000 (Nat.min_le_right _ _)
  dsimp only [slotKeyBudget]
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicBundles.slotSwMacroBundle] at tailCtx ⊢
  dsimp only [rH, RouterHooks, mkFig8CapHooks, mkFig8OpHooks, aWorkL, aExprL, liftFsExpr,
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.saltSlotStAtomTy,
    Computational.Proofs.ReductionDsl.MacroLift.mapTy,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.compilePureExpr,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
    CryptoGames.AEAD.Costed.saltWireOps, CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
    eqSaltExpr, opPure, opSym, Expr.wkTop1, Expr.renameM, ReductionDsl.liftRen, inlOpsE,
    saltSlotShp, fsRouterOpW, fsPureOpW, sessPureHooks,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.overrideHooks,
    isSessPureOverride, sessPureShp, setBaseE,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks, ofCapAndNat, ofCaps,
    Shp.max, Shp.zero, B, atomicFig8Ops, atomicSymOps, ReductionDsl.Ops.sum, Sum.elim]
  simp only [aenv_get_zero, aenv_get_succ, Nat.zero_add, Nat.add_zero]; linarith

private theorem min_capK_div_w_le {n : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) :
    min (fsAuthCapK ℓ / 9) ((fsAuthCapIn ℓ n + 72) / 9) / w ≤ 80000 :=
  (min_div9_div_w_le hw64).trans (by dsimp only [fsAuthCapK]; exact Nat.div_le_of_le_mul (by linarith))

private theorem eqSlotAd_fsAuth_le (n : ℕ) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) :
    aWorkL w (RH(fsAuthCapIn ℓ n + 72, maxWNat w))
      (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w), slotAdShp (fsAuthCapIn ℓ n + 72) (maxWNat w)) .nil)
      (liftFsExpr (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) ≤ 250000000 := by
  have hminK := min_capK_div_w_le (n := n) hw64 hℓ
  dsimp only [eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr, Expr.renameM]
  rwork_simp; linarith

private theorem eqFig8PubAd_wkTop1_fsAuth_le {n : ℕ} {Δ : List (Ty (atomicSig ℓ Pt))} (ε : AEnv Δ)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) :
    aWorkL w (RH(fsAuthCapIn ℓ n + 72, maxWNat w))
      (.cons (fig8PubAdShp (fsAuthCapK ℓ) (maxWNat w),
        fig8PubAdShp (fsAuthCapIn ℓ n + 72) (maxWNat w)) ε)
      (liftFsExpr ((eqFig8PubAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))).wkTop1)) ≤
      250000000 := by
  have hminK := min_capK_div_w_le (n := n) hw64 hℓ
  have hEq : (eqFig8PubAdExpr ℓ Pt C encT (Γ := [.prod (fig8PubAdT (ℓ := ℓ) (Pt := Pt)) fig8PubAdT])
      (.fst (.var .zero)) (.snd (.var .zero))).wkTop1 (Γ := Δ) =
    eqFig8PubAdExpr ℓ Pt C encT (Γ := .prod fig8PubAdT fig8PubAdT :: Δ)
      (.fst (.var .zero)) (.snd (.var .zero)) := rfl
  rw [hEq]; dsimp only [eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr, Expr.renameM]
  rwork_simp; linarith

private theorem eqWireSaltCt_wkTop1_fsAuth_le (n : ℕ) {Δ : List (Ty (atomicSig ℓ Pt))} (ε : AEnv Δ)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) :
    aWorkL w (RH(fsAuthCapIn ℓ n + 72, maxWNat w))
      (.cons (wireSaltCtShp (fsAuthCapK ℓ), wireSaltCtShp (fsAuthCapIn ℓ n + 72)) ε)
      (liftFsExpr ((eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))).wkTop1)) ≤
      150000000 := by
  have hminK := min_capK_div_w_le (n := n) hw64 hℓ
  have hEq : (eqWireSaltCtExpr ℓ Pt C encT (Γ := [.prod (wireSaltCtT (ℓ := ℓ) (Pt := Pt)) wireSaltCtT])
      (.fst (.var .zero)) (.snd (.var .zero))).wkTop1 (Γ := Δ) =
    eqWireSaltCtExpr ℓ Pt C encT (Γ := .prod wireSaltCtT wireSaltCtT :: Δ)
      (.fst (.var .zero)) (.snd (.var .zero)) := rfl
  rw [hEq]; dsimp only [eqWireSaltCtExpr]
  simp only [aWorkL_lift_letE, aWorkL_lift_and, aWorkL_opPure_step, aWorkL_lift_var, aWorkL_lift_pair,
    aWorkL_lift_fst, aWorkL_lift_snd, aExprL_fst_var, aExprL_fst_pair, aExprL_fst_fst, aExprL_fst_snd]
  rwork_simp; omega

private theorem inTransit_fsAuth_le (n q qR : ℕ) (idOf : Party → IdentityKey)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) :
    findInTransitAsymBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) (w := w) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) (2 * q) qR OPW ≤
      800000000 * (q + 2) ∧
    anyInTransitAsymBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) (w := w) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) (2 * q) qR OPW ≤
      800000000 * (q + 2) := by
  have hminLoop : min (2 * qR + 4) (2 * q) ≤ 2 * (q + 2) := (Nat.min_le_right _ _).trans (by linarith)
  constructor <;> (
    dsimp only [findInTransitAsymBudget, findInTransitAtomE, CryptoGames.FSAEAD.Thm5.Costed.findInTransitBody,
      anyInTransitAsymBudget, anyInTransitAtomE, CryptoGames.FSAEAD.Thm5.Costed.anyInTransitBody,
      CryptoGames.FSAEAD.Thm5.Costed.hsInTransit,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compilePureExpr,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
      Expr.wkTop1, Expr.renameM, ReductionDsl.liftRen, liftFsExpr, aWorkL, aExprL,
      hybHsShp, Expr.v0, Expr.v1]
    simp only [Nat.zero_add]
    refine (Nat.mul_le_mul hminLoop (m₂ := 400000000) ?_).trans (by linarith)
    dsimp only [CryptoGames.FSAEAD.Thm5.Costed.recMatchesE, CryptoGames.FSAEAD.Thm5.Costed.eqAdE,
      CryptoGames.FSAEAD.Thm5.Costed.eqCE, CryptoGames.FSAEAD.Thm5.Costed.recAd,
      CryptoGames.FSAEAD.Thm5.Costed.recCt,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.compilePureExpr,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.hybBaseTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.prgZeroMacroBundle,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.hybOpMacro,
      CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps,
      ReductionDsl.Ops.sum, Sum.elim, liftFsExpr, aWorkL, aExprL, hybRecShp, Expr.v0, Expr.v1]
    simp only [aenv_get_zero, aenv_get_succ, Nat.zero_add]
    exact Nat.add_le_add (eqFig8PubAd_wkTop1_fsAuth_le _ hw64 hℓ) (eqWireSaltCt_wkTop1_fsAuth_le n _ hw64 hℓ))

private theorem fsAuthRouterQBudget_cs_le [BitCodec Pt] [SampleableType Pt] (n q qR : ℕ)
    (idOf : Party → IdentityKey) (hw192 : w ≤ 192) (hqR : qR ≤ q + 2) :
    fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf .cs ≤ 60000000 * (q + 2) := by
  have hPrg := CALL(prgGenOpBudget_fsAuth_le)
  dsimp only [fsAuthRouterQBudget, routerQueryMacroBudgetOfKd, routerQueryLocalBudgetOfKd,
    senderKeyBudget, chainFromBudget, FsAuthBext] at hPrg ⊢
  have hMul : (2 * qR + 4) * prgGenOpBudget (w := w) (fsAuthCapK ℓ) OPW ≤ (4 * (q + 2)) * 12000000 :=
    Nat.mul_le_mul (by linarith) hPrg
  simp only [max_self]; exact max_le (by linarith) (by linarith)

private theorem fsAuthRouterQBudget_tr_le [BitCodec Pt] [SampleableType Pt] (n q qR : ℕ)
    (idOf : Party → IdentityKey) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) :
    fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf .tr ≤ 500000 * ℓ + 3000000000000 * (q + 2) := by
  have hGen := CALL(genUpToBudget_fsAuth_le)
  have hKE := CALL(aeadKEnc_fsAuth_le) idOf
  have hRE := CALL(aeadREncBudget_fsAuth_le) idOf
  have hIdeal := CALL(sampleIdealBudget_fsAuth_le) hℓ
  have hKeyEnc := CALL(slotKeyBudget_fsAuth_le) q qR idOf
    (Γ := [.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain)])
    (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w), (fsAuthCapK ℓ + 2, fsAuthCapK ℓ)) .nil)
  have hBext : FsAuthBext ℓ w n q .tr ≤ 6756 * ℓ + 4300000000 := by dsimp only [FsAuthBext]; linarith
  have hSlotEnc : slotSaltEncBudget (idOf := idOf) (w := w) (fsAuthCapK ℓ) (2 * q) qR 6 6 OPW ≤
      270000 * ℓ + 2000000 * (q + 2) + 5700000000 := by
    dsimp only [slotSaltEncBudget] at hKE hKeyEnc ⊢; linarith
  dsimp only [fsAuthRouterQBudget, routerQueryMacroBudgetOfKd, routerQueryLocalBudgetOfKd,
    realTrStepBudget, slotTrStepBudget, encIdxRealBudget, encIdxSlotBudget,
    slotOtccaAsymBudget, slotOtccaOfKdBudget] at hRE hIdeal hGen hSlotEnc ⊢
  exact max_le (hBext.trans (by linarith)) (max_le (by linarith) (by linarith))

private theorem fsAuthRouterQBudget_dlIj_core [BitCodec Pt] [SampleableType Pt] {n q qR : ℕ}
    (idOf : Party → IdentityKey) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (isIj : Bool) :
    fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf (if isIj then .ij else .dl) ≤
      540 * n + 90000 * ℓ + 900000000 * (q + 2) + 400000000000 := by
  have hw64 := hWin.1; have hw192 := hWin.2
  have hCapMax : max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) = fsAuthCapIn ℓ n + 72 :=
    Nat.max_eq_right (by dsimp only [fsAuthCapK, fsAuthCapIn]; linarith)
  have hGen := CALL(genUpToBudget_fsAuth_le)
  have hPub : lPubZeroBudget (w := w) (fsAuthCapIn ℓ n) OPW ≤ 58 * n + 1100 * ℓ + 241000000 := by
    refine (CALL(lPubZeroBudget_fsAuth_le) (fsAuthCapIn ℓ n)).trans ?_
    dsimp only [fsAuthCapIn]; have := Nat.div_mul_le_self (2 * n + 36 * ℓ + 2 ^ 23) 288
    have := Nat.div_mul_le_self ℓ 32; linarith
  have hParse : aeadKDecParseBudget w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) OPW ≤
      58 * n + 1100 * ℓ + 241000000 := by
    refine (CALL(aeadKDecParseBudget_fsAuth_le) n).trans ?_
    dsimp only [fsAuthCapIn]; have := Nat.div_mul_le_self (2 * n + 36 * ℓ + 2 ^ 23 + 72) 288
    have := Nat.div_mul_le_self ℓ 32; linarith
  let Bkd := aeadKDecParseBudget w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) OPW + fsAuthBsome ℓ n
  have hRDec := CALL(aeadRDecOfKdBudget_fsAuth_le) n Bkd
  have hKeyDec := CALL(slotKeyBudget_fsAuth_le) q qR idOf
    (Γ := [.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ)])
    (.cons (slotAdShp (fsAuthCapIn ℓ n + 72) (maxWNat w), wireSaltCtShp (fsAuthCapIn ℓ n + 72)) .nil)
  have hBeqA := CALL(eqSlotAd_fsAuth_le) n hw64 hℓ
  have hBeqC : aWorkL w (RH(fsAuthCapIn ℓ n + 72, maxWNat w))
      (.cons (wireSaltCtShp (fsAuthCapK ℓ), wireSaltCtShp (fsAuthCapIn ℓ n + 72)) .nil)
      (liftFsExpr (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) ≤ 150000000 :=
    CALL(eqWireSaltCt_wkTop1_fsAuth_le) n .nil hw64 hℓ
  have hEqPl : eqPlainBudget (w := w) (fsAuthCapK ℓ) OPW ≤ 200 * ℓ + 1000000 := by
    dsimp only [eqPlainBudget, eqPlainExpr]; rwork_dsimp
    have := Nat.div_mul_le_self ℓ 32; linarith
  have hBeqS : aWorkL w (RH(fsAuthCapK ℓ, maxWNat w))
      (.cons ((fsAuthCapK ℓ + 2, fsAuthCapK ℓ), (fsAuthCapK ℓ + 2, fsAuthCapK ℓ)) .nil)
      (liftFsExpr (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) ≤ 300000 := by
    dsimp only [eqSaltExpr]; rwork_dsimp; linarith
  have hBsome : fsAuthBsome ℓ n ≤ 415 * n + 62000 * ℓ + 1800000000 := by
    dsimp only [fsAuthBsome, fsAuthCapIn]
    have := Nat.div_mul_le_self (2 * n + 36 * ℓ + 2 ^ 23 + 72) 288
    have := Nat.div_mul_le_self (2 * n + 36 * ℓ + 2 ^ 23 + 72 + 74) 576; linarith
  have hSlotOt : slotOtccaOfKdBudget (idOf := idOf) (w := w) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72)
      (2 * q) qR 6 6 Bkd OPW .dec ≤ 475 * n + 64000 * ℓ + 3000000 * (q + 2) + 2500000000 := by
    dsimp only [slotOtccaOfKdBudget, slotSaltDecOfKdBudget, Bkd] at hBeqS hBeqA hBeqC hKeyDec hParse ⊢
    linarith
  have hRcvMax : max
      (slotOtccaOfKdBudget (idOf := idOf) (w := w) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) (2 * q) qR 6 6 Bkd OPW .dec)
      (aeadRDecOfKdBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
        (fsAuthCapIn ℓ n + 72) Bkd OPW) ≤
      475 * n + 64000 * ℓ + 3000000 * (q + 2) + 2500000000 :=
    max_le hSlotOt (by dsimp only [Bkd] at hRDec ⊢; linarith)
  obtain ⟨hFind, hAny⟩ := CALL(inTransit_fsAuth_le) n q qR idOf hw64 hℓ
  have hBext : FsAuthBext ℓ w n q (if isIj then .ij else .dl) ≤ 400 * n + 10000 * ℓ + 4300000000 := by
    cases isIj <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [FsAuthBext]; linarith)
  cases isIj <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hBext ⊢
    dsimp only [fsAuthRouterQBudget, routerQueryMacroBudgetOfKd, routerQueryLocalBudgetOfKd]
    rw [hCapMax]
    dsimp only [realDlStepOfKdBudget, slotDlStepOfKdBudget, realIjStepOfKdBudget, slotIjStepOfKdBudget,
      receiveRealOfKdBudget, receiveSlotOfKdBudget, decIdxSlotOfKdBudget, Bkd] at hPub hParse hRDec hFind hAny hEqPl hGen hRcvMax ⊢
    exact max_le (hBext.trans (by linarith)) (max_le (by linarith) (by linarith)))

private theorem redFSAuthTrLocalB_le (hw192 : w ≤ 192) {q : ℕ} :
    redFSAuthTrLocalB ℓ w q ≤ 280000 * ℓ + 1000000000 * (q + 2) := by
  have hPtEq : 3002 * 1024 + w + 162000 ≤ 3300000 := by linarith
  have hEqMul : (q + 1) * (3002 * 1024 + w + 162000) ≤ (q + 1) * 3300000 := Nat.mul_le_mul_left _ hPtEq
  have hBcSend : redFSAuthBcSend w ≤ 10000000 := max_le (by linarith) (by linarith)
  have hBroot : redFSAuthBroot w q ≤ 23500000 + (q + 1) * 3300000 := by
    unfold redFSAuthBroot
    have hMax : max ((149 * 1024 + w + 2000) + 6 + ((3002 * 1024 + w + 112000) +
        (3002 * 1024 + w + 38000))) ((q + 1) * (3002 * 1024 + w + 162000) + 6) ≤
        7000000 + (q + 1) * 3300000 := max_le (by linarith) (by linarith)
    linarith
  have hBstart : redFSAuthBstart w q + 65000 ≤ 200000000 * (q + 2) := by
    unfold redFSAuthBstart
    have h28 : 28 * (q + 1) * (3002 * 1024 + w + 162000) ≤ 28 * ((q + 1) * 3300000) := by
      rw [Nat.mul_assoc 28 (q + 1)]; exact Nat.mul_le_mul_left 28 hEqMul
    linarith
  have hBfsSend : redFSAuthBfsSend ℓ w ≤ 140000 * ℓ + 400000000 := by
    unfold redFSAuthBfsSend; dsimp only
    have hDiv9 : (18 * ℓ + 2 ^ 14) / 9 ≤ 2 * ℓ + 2000 := Nat.div_le_of_le_mul (by linarith)
    have hDiv32 : ((18 * ℓ + 2 ^ 14) / 9) / 32 ≤ 2 * ℓ + 2000 := (Nat.div_le_self _ 32).trans hDiv9
    have hMaxPt : max 160000 (3002 * 1024 + w + 90000) ≤ 3200000 := max_le (by norm_num) (by linarith)
    linarith
  unfold redFSAuthTrLocalB; linarith

private theorem fsAuth_trCr_budget_le_fig8XS [BitCodec Pt] [SampleableType Pt] {n q : ℕ}
    (idOf : Party → IdentityKey) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) :
    let qR := min (2 * q) (q + 2)
    let qB := fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf
    qB .cs + qB .tr + redFSAuthTrLocalB ℓ w q ≤ fig8XS ℓ n q := by
  intro qR qB
  have hCs := CALL(fsAuthRouterQBudget_cs_le) n q qR idOf hw192 (Nat.min_le_right _ _)
  have hTr := CALL(fsAuthRouterQBudget_tr_le) n q qR idOf hw192 hℓ
  have hLoc := redFSAuthTrLocalB_le (ℓ := ℓ) (w := w) (q := q) hw192
  unfold fig8XS; linarith

end BudgetLemmas

/-- Step budget expression for `.dl` and `.ij` arms parameterized by constant offset `cIn`. -/
@[expose] def redFSAuthDlIjRecvBOfCap (cIn ℓ w n q : ℕ) (qB : FSHdrTag → ℕ) : ℕ :=
  q * ((3002 * 1024 + w + 162000) + 370000000) +
    ((3002 * 1024 + w + 162000) +
      5 * max (3002 * 1024 + w + 13000) (3002 * 1024 + w + 112000) +
      2 * ((3002 * 1024 + w + 112000) + (3002 * 1024 + w + 38000)) +
      5 * ((q + 1) * (3002 * 1024 + w + 162000)) + 6) +
    max
      (2 * (1377 * (ℓ / 32)) + 1377 * (10 * (((2 * n + 36 * ℓ + cIn) / 9) / 32)) +
        1377 * ((((2 * n + 36 * ℓ + cIn) / 9) + 8) / w) +
        1746 * (((2 * n + 36 * ℓ + cIn) / 9) + 8) +
        25001 * (2 * (3002 * 1024 + w + 40000) + 20000) +
        (3002 * 1024 + w + 66000) + max 160000 (3002 * 1024 + w + 90000) +
        (3002 * 1024 + w + 90000) + (3002 * (18 * ℓ + 2 ^ 14) + w + 50000) + 650000)
      (4 * (q * ((3002 * 1024 + w + 162000) + 370000000)) + qB .cs + max (qB .ij) (qB .dl)) +
    max (1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000)
      (3002 * 1024 + w + 162000)

/-- **Unconditional `.dl`/`.ij` step budget closure into `fig8XS ℓ n q`**. -/
theorem fsAuth_dlIj_budget_le_fig8XS {cIn ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcIn : cIn ≤ 2 ^ 23) :
    let qR := min (2 * q) (q + 2)
    let qB := fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf
    redFSAuthDlIjRecvBOfCap cIn ℓ w n q qB ≤ fig8XS ℓ n q := by
  intro qR qB
  have hw64 := hWin.1; have hw192 := hWin.2
  have hCs := fsAuthRouterQBudget_cs_le (ℓ := ℓ) (w := w) (n := n) (q := q) (qR := qR) (Pt := Pt)
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf hw192 (Nat.min_le_right _ _)
  have hDl : qB .dl ≤ 540 * n + 90000 * ℓ + 900000000 * (q + 2) + 400000000000 :=
    fsAuthRouterQBudget_dlIj_core (ℓ := ℓ) (w := w) (n := n) (q := q) (qR := qR) (Pt := Pt)
      (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf hWin hℓ false
  have hIj : qB .ij ≤ 540 * n + 90000 * ℓ + 900000000 * (q + 2) + 400000000000 :=
    fsAuthRouterQBudget_dlIj_core (ℓ := ℓ) (w := w) (n := n) (q := q) (qR := qR) (Pt := Pt)
      (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf hWin hℓ true
  have hQTerm : q * ((3002 * 1024 + w + 162000) + 370000000) ≤ q * 373300000 :=
    Nat.mul_le_mul_left q (by linarith)
  have hEqMul : (q + 1) * (3002 * 1024 + w + 162000) ≤ (q + 1) * 3300000 :=
    Nat.mul_le_mul_left (q + 1) (by linarith)
  have hM1 : max (3002 * 1024 + w + 13000) (3002 * 1024 + w + 112000) ≤ 3200000 :=
    max_le (by linarith) (by linarith)
  have hMaxPt : max 160000 (3002 * 1024 + w + 90000) ≤ 3200000 := max_le (by linarith) (by linarith)
  have hDivW1 : (((2 * n + 36 * ℓ + cIn) / 9) + 8) / w ≤ (((2 * n + 36 * ℓ + cIn) / 9) + 8) / 64 :=
    Nat.div_le_div_left hw64 (by decide)
  have hDivW2 : (8 * ℓ + 2 ^ 18) / w ≤ (8 * ℓ + 2 ^ 18) / 64 := Nat.div_le_div_left hw64 (by decide)
  have _ := Nat.div_mul_le_self ℓ 32; have _ := Nat.div_mul_le_self (2 * n + 36 * ℓ + cIn) 9
  have _ := Nat.div_mul_le_self ((2 * n + 36 * ℓ + cIn) / 9) 32
  have _ := Nat.div_mul_le_self (((2 * n + 36 * ℓ + cIn) / 9) + 8) 64
  have _ := Nat.div_mul_le_self (8 * ℓ + 2 ^ 18) 64
  have hMaxQD : max (qB .ij) (qB .dl) ≤ 540 * n + 90000 * ℓ + 900000000 * (q + 2) + 400000000000 :=
    max_le hIj hDl
  have hT3 : max
      (2 * (1377 * (ℓ / 32)) + 1377 * (10 * (((2 * n + 36 * ℓ + cIn) / 9) / 32)) +
        1377 * ((((2 * n + 36 * ℓ + cIn) / 9) + 8) / w) +
        1746 * (((2 * n + 36 * ℓ + cIn) / 9) + 8) +
        25001 * (2 * (3002 * 1024 + w + 40000) + 20000) +
        (3002 * 1024 + w + 66000) + max 160000 (3002 * 1024 + w + 90000) +
        (3002 * 1024 + w + 90000) + (3002 * (18 * ℓ + 2 ^ 14) + w + 50000) + 650000)
      (4 * (q * ((3002 * 1024 + w + 162000) + 370000000)) + qB .cs + max (qB .ij) (qB .dl)) ≤
      540 * n + 90000 * ℓ + 3000000000 * (q + 2) + 400000000000 :=
    max_le (by linarith) (by linarith)
  have hT4 : max (1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000)
      (3002 * 1024 + w + 162000) ≤ 1000 * ℓ + 10000000 := max_le (by linarith) (by linarith)
  unfold redFSAuthDlIjRecvBOfCap fig8XS; linarith

/-! ## §5. Closed `hTrCr` (`redFSAuth_hTrCr_closed`) & `#47` Closers Parameterized Only by `hDlIj` -/

/-- **Completely closed `hTrCr` for `#47 redFSAuth`** at `fig8XS ℓ n q`. -/
theorem redFSAuth_hTrCr_closed {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2)) (hj : j < q + 1) :
    ∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq →
      ((∃ p m rOpt, tq = .inl (.inl (.inl (.inl (p, m, rOpt))))) ∨ (∃ p, tq = .inr p)) →
      FsAuthHandleGoal ℓ n q hWin hLawfulPt C K idA idB Dh encPt encT decT lam
        stage la j qep' tL t k (fig8XS ℓ n q) tq := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by omega)
  exact redFSAuth_hTrCr_of_router hWin hℓ hW hLawfulPt hPt768 C K idA idB Dh encPt encT decT lam
    stage la j qep' tL t hqep' htL
    (routerQueryCert_fsAuth hWin hℓ hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam
      stage la j qep' tL t hqep' ht hj)
    fsAuth_rInv_of fsAuth_rInv_to
    (fun _ hu _ _ => ⟨hu, fun _ => fsAuth_wd_cs_le hWin hLawfulPt C K Dh encPt encT decT lam, fun _ => trivial⟩)
    (fun _ hu x _ hhdr hpm hloc =>
      ⟨hu, fun _ => fsAuth_wd_tr_le hWin hLawfulPt hPt768 C K Dh encPt encT decT lam x.2 hhdr hpm, fun _ => hloc⟩)
    (fun _ _ _ _ hq => hq.2) (fun _ _ _ _ hq => hq.2)
    (fsAuth_trCr_budget_le_fig8XS (idsOf idA idB) hWin.2 hℓ)

/-- **`Fig8SimPkg` for `#47 redFSAuth`** parameterized only by `hDlIj`. -/
noncomputable def redFSAuth_fig8SimPkg_of_dlIj {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (j : ℕ) (hj : j < q + 1) (stage la : Bool)
    (hDlIj : ∀ qep' : ℕ, qep' ≤ q + 5 →
      tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep' + 2) →
      ∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq →
        ((∃ p c, tq = .inl (.inl (.inr (p, c)))) ∨ (∃ p c, tq = .inl (.inr (p, c)))) →
        FsAuthHandleGoal ℓ n q hWin hLawfulPt C K idA idB Dh encPt encT decT lam
          stage la j qep' tL t k (fig8XS ℓ n q) tq) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.redFSAuth stage la j tL t) := by
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hlen⟩ := hPtF; exact fun p => (hlen p).trans_le hk
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt512 p).trans (by omega)
  have hqFits : Fits w (q + 9) := by
    have h := sessionRAMTimeMax_fits_headroom64 hWin.1 hW; unfold Fits at h ⊢; omega
  exact (redFSAuth_pkg26_of_core hWin hℓ hLawfulPt qep hW stage la j tL t htL ht
    fun qep' hqep' htL' ht' =>
      ((redFSAuth4ArmCert_of_arms hWin hLawfulPt C K idA idB Dh encPt encT decT lam stage la j
        qep' tL t (redFSAuthBInit w q) (fig8XI ℓ q) (fig8XS ℓ n q) (redFSAuthBInit_le_fig8XI hWin.2)
        (redFSAuth_init_substSrcOK hWin hℓ hW hLawfulPt hPt768 C K idA idB Dh encPt encT decT lam
          stage la j qep' tL t hqep' htL')
        (redFSAuth_hTrCr_closed hWin hℓ hW hLawfulPt hPt512 C K idA idB Dh encPt encT decT lam
          stage la j qep' tL t hqep' htL' ht' hj) (hDlIj qep' hqep' htL' ht')).toLiveCert).toCoreCert
        hqep' hqFits htL').mono_bounds le_rfl le_rfl (Nat.zero_le fig8XF)

/-- Kernel-checked `RAMWidthOK` witness for **Regime A**. -/
theorem redFSAuth_regimeA_hW :
    RAMWidthOK 64 (2 * sessionRAMTimeMax 64 105 100 (2 ^ 20)) (2 ^ 20) := by
  dsimp only [RAMWidthOK, sessionRAMTimeMax]; decide

/-- Kernel-checked `RAMWidthOK` witness for **Regime B**. -/
theorem redFSAuth_regimeB_hW :
    RAMWidthOK 192 (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) := by
  dsimp only [RAMWidthOK, sessionRAMTimeMax]; decide

end Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst
