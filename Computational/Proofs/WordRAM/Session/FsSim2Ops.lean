/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsSim2Base  -- proof-setup: allow-public-import fsSiteD, PubQIn, and shared 2-stage definitions appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import SessOK, envHd, and envTl appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsIterSum  -- proof-setup: allow-public-import CompXBSum appears in public signatures
public import Computational.Proofs.ReductionDsl.FsAtomicOps  -- proof-setup: allow-public-import atomic macro expressions appear in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import fsEMF0 appears in public fsEMF0_opX_le_fsSiteOpX
import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import ProofLib.Solvers
import Mathlib.Data.Nat.Log

/-!
# Shared Parametric `Fs2LiftKit`, Macro `SessOK` Lemmas, and `sampleIdealComp` `CompXBSum` (`Session/FsSim2Ops`)

**Not trusted.** Parametric lifting kit (`Fs2LiftKit`, instantiated by `coinLiftKit` for
`prgRedZero`/`prgRedAuth` and `slotLiftKit` for `multiRed`/`multiRedAuth`) sharing 100% of pure
operation bounds, lifted `FsAtomicOps` expression macros (`chainGenExpr`, `optPtEqExpr`,
`eqLpubExpr`, `eqFig8PubAdExpr`, `eqPlainExpr`, `eqWireSaltCtExpr`, `eqWireSignalHdrExpr`,
`lHeaderExpr`, `aeadKEncExpr`, `aeadREncExpr`, `aeadKDecExpr`, `aeadRDecExpr`,
`signalEncodeSerOnlyExpr`), `sampleU64Comp`, `sampleIdealComp` (`SessOK` + `CompXBSum`), and the
`SlotG` challenge query macros (`otSpecialEncC`, `otSpecialDecC`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.Ratchet.LibsignalInst (dummyKey lAeadR lChainPRG lIdeal)
open CryptoVerification.E2E (Bytes vecU8)
open CryptoVerification.E2E.RAM (FsPubG SlotG sessionRAMTimeMax)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort AtomicSymOp B BV128 BV256 Comp Env Expr
  IdKey Iface OTCCATag Ops PK PlainT PtT Samplers Sig Ty U32 U64 U8 UniformSamplerTag Var
  atomicBaseSamplers atomicFsOps atomicPureOps atomicSig bits coinOnlyBaseIface derivedMsgKeysT
  fig8PubAdOfV fig8PubAdT fig8PubAdV fsaeadRatchetCodec lctOfV lctT lctV liftRen lpubOfV lpubT
  lpubV salt32OfV signalParsedT slotAdOfV slotAdT slotOtccaTargetIface wireSaltCtOfV wireSaltCtT
  wireSaltCtV wireSignalHdrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (multiMacroBundle prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compWkTop1 compilePureComp compilePureExpr)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqPlainExpr
  eqSaltExpr eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk
  opPure opSym optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleU64Comp
  signalEncodeSerOnlyExpr toLEBytes8_length)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed TEmbed.mid TEmbed.primL guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov padRestC padRestL primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_some_len encode_prod_len
  encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK compMFOpB compSz encode_plain_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length encode_pk_length)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length encode_pbytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (TblPostOps compOps_inlR exprOps_liftE
  exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sLay_opt_map_layEnc
  sLay_wireSaltCt_layEnc slotOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (layNoNatTag valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl exprFitsW_renameM
  exprWork_renameM)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsPadIface)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsCovPrimCode fsPrimAnsCap
  fsSlotAnsCap slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsCoinSampCode fsEMF fsEMF0
  fsOpB fsPureOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum compXBSum_sampleIdealBlocksC envRen
  fsEMF_eq_fsEMF0 sampleIdealBlocksC sampleIdealBlocksC_gsupp_len)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsCoinPadIfaceR fsSampFn slotOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn compXBSum_le_dynX_of_fsOpB
  fits_of_lt_2pow64 fsCovPrimCode_aes256CbcDec_le fsCovPrimCode_aes256CbcEnc_le
  fsCovPrimCode_deriveMsgKeys_le fsCovPrimCode_hmac1_le fsCovPrimCode_ptEnc_le
  fsCovPrimCode_signalMsgEncode_le fsCovPrimCode_aes256CbcDec_le_tight fsCovPrimCode_signalMsgVerifyMac_le
  fsCovPrimCode_signalMsgVerifyMac_le_tight fsSiteD
  gsuppFiniteAll_fsCoinPadA gsuppFiniteAll_fsSlotPadA liftE_of_qFree pubQueryFit_encode_le
  slotOtccaQC_dec_le slotOtccaQC_enc_le)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsCoinPadA fsCovPrimAns fsSlotPadA
  valFitsW_of_fsSlotPadA)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.LinkSlices (pubQueryFit sessQueryMaxPub sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48 sessSendMaxPub sessSendMaxSlot)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)

namespace Computational.Proofs.WordRAM.Session.FsSim2Ops

/-! ## 1. Bit-length Predicates, `PubQIn` Unpackers, and Width Helpers -/

/-- Encoded-bytes bound on the variable-length fields (`pq`, `addrs`) of a `fig8PubAdT` value. -/
@[expose] def Fig8PubAdBound {ℓ : ℕ} {Pt : Type} (cap : ℕ)
    (a : (fig8PubAdT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  9 * a.2.2.1.length + 1 ≤ cap ∧
  (∀ ad ∈ a.2.2.2.2, 9 * ad.length + 1 ≤ cap)

/-- Encoded-bytes bound on the variable-length fields (`pq`, `addrs`) of a `slotAdT` value. -/
@[expose] def SlotAdBound {ℓ : ℕ} {Pt : Type} (cap : ℕ)
    (a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  9 * a.2.2.2.1.length + 1 ≤ cap ∧
  (∀ ad ∈ a.2.2.2.2.2, 9 * ad.length + 1 ≤ cap)

/-- Encoded-bytes bound on the ciphertext slice `ser` of a `wireSaltCtT` value. -/
@[expose] def WireSaltCtBound {ℓ : ℕ} {Pt : Type} (cap : ℕ)
    (c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  9 * c.1.1.length + 1 ≤ cap

theorem fig8PubAdBound_mono {ℓ c₁ c₂ : ℕ} {Pt : Type} (hc : c₁ ≤ c₂)
    {a : (fig8PubAdT (ℓ := ℓ) (Pt := Pt)).denote} (ha : Fig8PubAdBound c₁ a) :
    Fig8PubAdBound c₂ a :=
  ⟨ha.1.trans hc, fun ad had => (ha.2 ad had).trans hc⟩

theorem slotAdBound_mono {ℓ c₁ c₂ : ℕ} {Pt : Type} (hc : c₁ ≤ c₂)
    {a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote} (ha : SlotAdBound c₁ a) :
    SlotAdBound c₂ a :=
  ⟨ha.1.trans hc, fun ad had => (ha.2 ad had).trans hc⟩

theorem wireSaltCtBound_mono {ℓ c₁ c₂ : ℕ} {Pt : Type} (hc : c₁ ≤ c₂)
    {c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote} (h : WireSaltCtBound c₁ c) :
    WireSaltCtBound c₂ c :=
  h.trans hc

theorem wireSaltCtBound_24_imp_slotEnc {ℓ : ℕ} {Pt : Type}
    {c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hc : WireSaltCtBound (24 * ℓ + 2 ^ 16) c) :
    WireSaltCtBound (fsSlotAnsCap ℓ .enc) c := by
  dsimp only [WireSaltCtBound, fsSlotAnsCap] at hc ⊢; omega

theorem wireSaltCtBound_slotEnc_ser_le {ℓ : ℕ} {Pt : Type}
    {c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hc : WireSaltCtBound (fsSlotAnsCap ℓ .enc) c) :
    c.1.1.length ≤ 6 * ℓ + 2 ^ 20 := by
  dsimp only [WireSaltCtBound, fsSlotAnsCap] at hc; omega

theorem encode_wireSaltCtOfV_len {ℓ : ℕ} {Pt : Type}
    (c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) :
    (BitCodec.encode (wireSaltCtOfV c)).length = 9 * c.1.1.length + 1 + 64 + 256 := by
  rcases c with ⟨⟨ser, tag⟩, s⟩
  change (BitCodec.encode ((ser, tag), salt32OfV s)).length = _
  rw [encode_prod_len, encode_prod_len, encode_bytes_length, encode_bitVec_length]
  have hs : (BitCodec.encode (salt32OfV s)).length = 256 := encode_plain_length 32 _
  rw [hs]

theorem fig8PubAdBound_of_enc_len {Pt : Type} [BitCodec Pt] {ℓ cap : ℕ}
    (a : (fig8PubAdT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (fig8PubAdOfV a)).length ≤ cap) :
    Fig8PubAdBound cap a := by
  rcases a with ⟨⟨t, T?⟩, pn, pq, s, addrs⟩
  have heq : (BitCodec.encode (fig8PubAdOfV (ℓ := ℓ) (Pt := Pt)
        ((t, T?), (pn, pq, s, addrs)))).length =
      (BitCodec.encode (t, T?)).length +
        ((BitCodec.encode pn).length +
          ((9 * pq.length + 1) + ((BitCodec.encode (salt32OfV s)).length +
            (BitCodec.encode addrs).length))) := by
    change (BitCodec.encode (t, T?) ++
      (BitCodec.encode pn ++ (BitCodec.encode (pq : Bytes) ++
        (BitCodec.encode (salt32OfV s) ++ BitCodec.encode addrs)))).length = _
    have hpq_enc : (BitCodec.encode (pq : Bytes)).length = 9 * pq.length + 1 :=
      encode_bytes_length pq
    simp only [List.length_append, hpq_enc]
  refine ⟨by change 9 * pq.length + 1 ≤ cap; omega, fun ad had => ?_⟩
  cases addrs with
  | none => cases had
  | some ad' =>
    have hmem : ad' = ad := Option.some.inj had
    subst hmem
    have hadL : (BitCodec.encode (some ad' : Option Bytes)).length = 1 + (9 * ad'.length + 1) := by
      change (true :: BitCodec.encode ad').length = _
      rw [List.length_cons, encode_bytes_length]; omega
    rw [heq, hadL] at h
    omega

theorem slotAdBound_of_pub_enc_len {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (i : ℕ)
    (a : (fig8PubAdT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : (BitCodec.encode (fig8PubAdOfV a)).length ≤ sessSendMaxPub ℓ) :
    SlotAdBound (sessSendMaxSlot ℓ) (i, a) :=
  fig8PubAdBound_mono (by dsimp only [sessSendMaxPub, sessSendMaxSlot]; omega)
    (fig8PubAdBound_of_enc_len a h)

private theorem fig8PubAdOfV_fig8PubAdV_id {Pt : Type} {ℓ : ℕ}
    (a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) :
    fig8PubAdOfV (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a) = a := by
  rcases a with ⟨⟨t, T?⟩, ⟨pn, pq, s, addrs⟩⟩
  simp [fig8PubAdV, fig8PubAdOfV, lpubV, lpubOfV,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.salt32OfV_salt32V]

private theorem wireSaltCtOfV_wireSaltCtV_id {Pt : Type} {ℓ : ℕ}
    (c : CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32) :
    wireSaltCtOfV (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c) = c := by
  rcases c with ⟨⟨ser, tag⟩, s⟩
  simp [wireSaltCtV, wireSaltCtOfV,
    Computational.Proofs.ReductionDsl.FsAtomicMacros.salt32OfV_salt32V]

private theorem pubQIn_send_aux {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    {a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart}
    {q : (FsPubG Pt ℓ).Domain}
    (hfit : (BitCodec.encode q).length ≤ sessSendMaxPub ℓ)
    (hlen : (BitCodec.encode a).length ≤ (BitCodec.encode q).length)
    (ha60 : a.1.1 < 2 ^ 60) :
    (BitCodec.encode (fig8PubAdOfV (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a))).length ≤ sessSendMaxPub ℓ ∧
      (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a).1.1 < 2 ^ 60 := by
  rw [fig8PubAdOfV_fig8PubAdV_id]
  exact ⟨hlen.trans hfit, ha60⟩

theorem pubQIn_transmit {Pt : Type} [BitCodec Pt] {ℓ w n : ℕ}
    {a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart}
    {m : Plain ℓ}
    (hq : PubQIn Pt ℓ w n (.inl (.inl (.inl (.inl (.inl (a, m))))))) :
    (BitCodec.encode (fig8PubAdOfV (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a))).length ≤ sessSendMaxPub ℓ ∧
      (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a).1.1 < 2 ^ 60 :=
  pubQIn_send_aux hq.1
    (by simp only [encode_sum_inl_len, encode_prod_len]; omega) hq.2.1.1.1.1

theorem pubQIn_challenge {Pt : Type} [BitCodec Pt] {ℓ w n : ℕ}
    {a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart}
    {m₀ m₁ : Plain ℓ}
    (hq : PubQIn Pt ℓ w n (.inl (.inl (.inl (.inl (.inr (a, (m₀, m₁)))))))) :
    (BitCodec.encode (fig8PubAdOfV (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a))).length ≤ sessSendMaxPub ℓ ∧
      (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a).1.1 < 2 ^ 60 :=
  pubQIn_send_aux hq.1
    (by simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len]; omega)
    hq.2.1.1.1.1

private theorem pubQIn_recv_aux {Pt : Type} [BitCodec Pt] {ℓ w n : ℕ}
    {a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart}
    {c : ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32}
    {q : (FsPubG Pt ℓ).Domain} (hq : PubQIn Pt ℓ w n q)
    (hlen : (BitCodec.encode a).length + (BitCodec.encode c.2).length ≤ (BitCodec.encode q).length)
    (hc60 : c.1 < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60) :
    let aV := fig8PubAdV (ℓ := ℓ) (Pt := Pt) a
    let cV := lctV (ℓ := ℓ) (Pt := Pt) c
    cV.1 < 2 ^ 60 ∧ aV.1.1 < 2 ^ 60 ∧
      (BitCodec.encode (fig8PubAdOfV aV)).length + 9 * cV.2.1.1.length + 1 ≤ sessQueryMaxPub ℓ n ∧
      Fig8PubAdBound (sessQueryMaxSlot ℓ n) aV ∧
      WireSaltCtBound (sessQueryMaxSlot ℓ n) cV.2 := by
  have hmax : sessQueryMaxPub ℓ n ≤ sessQueryMaxSlot ℓ n := by
    dsimp only [sessQueryMaxPub, sessQueryMaxSlot]; omega
  have hsum : (BitCodec.encode a).length + (BitCodec.encode c.2).length ≤ sessQueryMaxPub ℓ n :=
    hlen.trans (pubQueryFit_encode_le hq.1)
  have hcw := encode_wireSaltCtOfV_len (ℓ := ℓ) (Pt := Pt) (wireSaltCtV c.2)
  rw [wireSaltCtOfV_wireSaltCtV_id] at hcw
  intro aV cV
  have ha_id : fig8PubAdOfV aV = a := fig8PubAdOfV_fig8PubAdV_id a
  refine ⟨hc60, ha60, by rw [ha_id]; dsimp only [cV, lctV]; omega,
    fig8PubAdBound_mono hmax (fig8PubAdBound_of_enc_len aV (by rw [ha_id]; omega)),
    by dsimp only [WireSaltCtBound, cV, lctV]; omega⟩

theorem pubQIn_deliver {Pt : Type} [BitCodec Pt] {ℓ w n : ℕ}
    {a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart}
    {c : ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32}
    (hq : PubQIn Pt ℓ w n (.inl (.inr (a, c)))) :
    let aV := fig8PubAdV (ℓ := ℓ) (Pt := Pt) a
    let cV := lctV (ℓ := ℓ) (Pt := Pt) c
    cV.1 < 2 ^ 60 ∧ aV.1.1 < 2 ^ 60 ∧
      (BitCodec.encode (fig8PubAdOfV aV)).length + 9 * cV.2.1.1.length + 1 ≤ sessQueryMaxPub ℓ n ∧
      Fig8PubAdBound (sessQueryMaxSlot ℓ n) aV ∧
      WireSaltCtBound (sessQueryMaxSlot ℓ n) cV.2 :=
  pubQIn_recv_aux hq
    (by simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len]; omega)
    hq.2.1.2.1 hq.2.1.1.1.1

theorem pubQIn_inject {Pt : Type} [BitCodec Pt] {ℓ w n : ℕ}
    {a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart}
    {c : ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32}
    (hq : PubQIn Pt ℓ w n (.inr (a, c))) :
    let aV := fig8PubAdV (ℓ := ℓ) (Pt := Pt) a
    let cV := lctV (ℓ := ℓ) (Pt := Pt) c
    cV.1 < 2 ^ 60 ∧ aV.1.1 < 2 ^ 60 ∧
      (BitCodec.encode (fig8PubAdOfV aV)).length + 9 * cV.2.1.1.length + 1 ≤ sessQueryMaxPub ℓ n ∧
      Fig8PubAdBound (sessQueryMaxSlot ℓ n) aV ∧
      WireSaltCtBound (sessQueryMaxSlot ℓ n) cV.2 :=
  pubQIn_recv_aux hq
    (by simp only [encode_sum_inr_len, encode_prod_len]; omega)
    hq.2.1.2.1 hq.2.1.1.1.1

theorem fits_opFitsK_of_headroom {ℓ w n qep q k : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hk : k ≤ 64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)) :
    Fits w (opFitsK * w * k) := by
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have ho : opFitsK = 16 := rfl
  rw [ho]
  exact lt_of_le_of_lt (by nlinarith) h48

theorem fits_bytes_of_len {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (bs : Bytes) (hbs : 9 * bs.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    Fits w (BitCodec.encode bs).length := by
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hw64 : 64 ≤ w := hWin.1
  rw [encode_bytes_length]
  exact lt_of_le_of_lt (hbs.trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ 1024 * w))) h48

private theorem valFitsW_of_enc_lt {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    {b : AtomicSort} (v : (atomicSig ℓ Pt).den b) (h : (aEnc ℓ Pt b v).length < 2 ^ 64) :
    ValFitsW w (aEnc ℓ Pt) (.base b) v :=
  fits_of_lt_2pow64 hWin h

theorem valFitsW_pk {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w) (pk : PublicKey) :
    ValFitsW w (aEnc ℓ Pt) PK pk :=
  valFitsW_of_enc_lt hWin (b := .pk) pk (by change (BitCodec.encode pk).length < _; rw [encode_pk_length]; decide)

theorem valFitsW_idKey {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (ik : IdentityKey) : ValFitsW w (aEnc ℓ Pt) IdKey ik :=
  valFitsW_of_enc_lt hWin (b := .idKey) ik
    (by change (BitCodec.encode ik).length < _; rw [encode_idKey_length]; decide)

theorem valFitsW_bv256 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (x : BitVec 256) : ValFitsW w (aEnc ℓ Pt) BV256 x :=
  valFitsW_of_enc_lt hWin (b := .bv256) x
    (by change (BitCodec.encode x).length < _; rw [encode_bitVec_length]; decide)

theorem valFitsW_bv128 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (x : BitVec 128) : ValFitsW w (aEnc ℓ Pt) BV128 x :=
  valFitsW_of_enc_lt hWin (b := .bv128) x
    (by change (BitCodec.encode x).length < _; rw [encode_bitVec_length]; decide)

theorem valFitsW_u64 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (x : BitVec 64) : ValFitsW w (aEnc ℓ Pt) U64 x :=
  valFitsW_of_enc_lt hWin (b := .u64) x
    (by change (BitCodec.encode x).length < _; rw [encode_bitVec_length]; decide)

theorem valFitsW_u32 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (x : BitVec 32) : ValFitsW w (aEnc ℓ Pt) U32 x :=
  valFitsW_of_enc_lt hWin (b := .u32) x
    (by change (BitCodec.encode x).length < _; rw [encode_bitVec_length]; decide)

theorem valFitsW_u8 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (x : BitVec 8) : ValFitsW w (aEnc ℓ Pt) U8 x :=
  valFitsW_of_enc_lt hWin (b := .u8) x
    (by change (BitCodec.encode x).length < _; rw [encode_bitVec_length]; decide)

theorem valFitsW_plain {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (m : Plain ℓ) : ValFitsW w (aEnc ℓ Pt) PlainT m :=
  valFitsW_of_enc_lt hWin (b := .plain) m
    (by change (BitCodec.encode m).length < _; rw [encode_plain_length ℓ m]; omega)

/-! ## 2. `SessOK` Branch Combinators & Renaming Invariance -/

theorem sessOK_ite_max {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {Q : Env Γ → t.denote → Prop}
    {Bb Bt Bf : ℕ}
    (hb : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc b ρ ∧ exprWork W.f b ρ ≤ Bb)
    (hc : SessOK w enc A W (fun ρ => P ρ ∧ b.eval ρ = true) c Q Bt)
    (hd : SessOK w enc A W (fun ρ => P ρ ∧ b.eval ρ = false) d Q Bf) :
    SessOK w enc A W P (.ite b c d) Q (Bb + max Bt Bf) :=
  SessOK.ite hb (hc.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_left Bt Bf))
    (hd.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_right Bt Bf))

theorem sessOK_caseOpt_max {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop} {e : Expr O Γ (.opt a)}
    {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bn Bs : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      ∀ x, e.eval ρ = some x → Qa ρ x)
    (hn : SessOK w enc A W (fun ρ => P ρ ∧ e.eval ρ = none) n Q Bn)
    (hs : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Q (envTl ρ') y) Bs) :
    SessOK w enc A W P (.caseOpt e n s) Q (Be + max Bn Bs) :=
  SessOK.caseOpt he (hn.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_left Bn Bs))
    (hs.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_right Bn Bs))

theorem sessOK_caseSum_max {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bl Br : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      (∀ x, e.eval ρ = .inl x → Qa ρ x) ∧ (∀ y, e.eval ρ = .inr y → Qb ρ y))
    (hl : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l
      (fun ρ' z => Q (envTl ρ') z) Bl)
    (hr : SessOK w enc A W (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r
      (fun ρ' z => Q (envTl ρ') z) Br) :
    SessOK w enc A W P (.caseSum e l r) Q (Be + max Bl Br) :=
  SessOK.caseSum he (hl.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_left Bl Br))
    (hr.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_right Bl Br))

theorem sessOK_wk1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W P cm Q B) :
    SessOK w enc A W (fun ρ' : Env (a :: Γ) => P (envTl ρ')) (cm.wk1 (a := a))
      (fun ρ' y => Q (envTl ρ') y) B :=
  h.renameM (fun ⦃_⦄ v => Var.succ v) fun ρ' hp' hρ' => by
    cases ρ' with
    | cons _ ρ => exact ⟨ρ, hp', hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩

@[expose] def wkTop1Ren {S : Sig} {Γ : List (Ty S)} {a : Ty S} :
    ∀ ⦃u : Ty S⦄, Var [a] u → Var (a :: Γ) u
  | _, .zero => .zero
  | _, .succ u => nomatch u

theorem sessOK_wkTop1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a t : Ty S} {P : a.denote → Prop} {cm : Comp O I [a] t}
    {Q : a.denote → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W (fun ρ => P (envHd ρ)) cm (fun ρ y => Q (envHd ρ) y) B) :
    SessOK w enc A W (fun ρ' : Env (a :: Γ) => P (envHd ρ'))
      (cm.renameM (wkTop1Ren (Γ := Γ) (a := a)))
      (fun ρ' y => Q (envHd ρ') y) B :=
  h.renameM (wkTop1Ren (Γ := Γ) (a := a)) fun ρ' hp' hρ' => by
    cases ρ' with
    | cons x _ =>
      refine ⟨.cons x .nil, hp', ⟨hρ'.1, trivial⟩, ?_, fun _ hy => hy⟩
      intro _ v; cases v with | zero => rfl | succ u => exact nomatch u

theorem sessOK_drop2_top {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a b t : Ty S} {P : Env (a :: Γ) → Prop} {cm : Comp O I (a :: Γ) t}
    {Q : Env (a :: Γ) → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W P cm Q B) :
    SessOK w enc A W
      (fun ρ' : Env (a :: b :: Γ) => P (.cons (envHd ρ') (envTl (envTl ρ'))))
      (cm.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) => (Var.succ v : Var (b :: Γ) _))))
      (fun ρ' y => Q (.cons (envHd ρ') (envTl (envTl ρ'))) y) B :=
  h.renameM _ fun ρ' hp' hρ' => by
    cases ρ' with
    | cons x ρ1 =>
      cases ρ1 with
      | cons _ ρ =>
        refine ⟨.cons x ρ, hp', ⟨hρ'.1, hρ'.2.2⟩, ?_, fun _ hy => hy⟩
        intro _ v; cases v <;> rfl

theorem qFree_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      qFree tbl (e.renameM ξ) = qFree tbl e := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | _ => simp only [Expr.renameM, qFree, *]

theorem comp_renameM_comp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ Θ : List (Ty S)} {t : Ty S}
    (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Θ u) (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    (c.renameM ξ₁).renameM ξ₂ = c.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) :=
  FsSim2Base.comp_renameM_comp c ξ₁ ξ₂

private theorem wk1_renameM_comm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp O I Γ t) :
    (c.renameM ξ).wk1 (a := a) = c.wk1.renameM (liftRen ξ) := by
  simp only [Comp.wk1, comp_renameM_comp]; rfl

private theorem renameM_liftRen_succ_comm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a b t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp O I (a :: Γ) t) :
    (c.renameM (liftRen ξ)).renameM (liftRen (fun ⦃_⦄ (v : Var Δ _) =>
        (Var.succ v : Var (b :: Δ) _))) =
      (c.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) =>
        (Var.succ v : Var (b :: Γ) _)))).renameM (liftRen (liftRen ξ)) := by
  simp only [comp_renameM_comp]
  congr 1; funext _ v; cases v <;> rfl

theorem inlR_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I' : Iface S T) (Rt : RestQ S T) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I' Γ t),
      (Comp.inlR I' Rt c).renameM ξ = Comp.inlR I' Rt (c.renameM ξ) := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | _ => simp only [Comp.inlR, Comp.renameM, *]; try rfl

theorem liftE_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (_hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) {Γ Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (((tbl o).get h).postE Γ).renameM (liftRen (liftRen ξ)) = ((tbl o).get h).postE Δ)
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    liftE I Emb tbl stbl (e.renameM ξ) = (liftE I Emb tbl stbl e).renameM ξ :=
  FsSim2Base.liftE_renameM_gen I Emb tbl stbl e ξ

theorem liftC_noStbl_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) {Γ Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (((tbl o).get h).postE Γ).renameM (liftRen (liftRen ξ)) = ((tbl o).get h).postE Δ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      liftC I Emb tbl (noStbl I) (c.renameM ξ) = (liftC I Emb tbl (noStbl I) c).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret e => exact liftE_renameM I Emb tbl (noStbl I) hpost ξ e
  | sample s e =>
    dsimp only [Comp.renameM, liftC, noStbl]; rw [qFree_renameM tbl ξ e]
    cases qFree tbl e
    · simp only [Bool.false_eq_true, ↓reduceIte,
        liftE_renameM I Emb tbl (noStbl I) hpost ξ e]; rfl
    · simp only [↓reduceIte]; rfl
  | query g e =>
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ e]
    cases qFree tbl e
    · simp only [Bool.false_eq_true, ↓reduceIte,
        liftE_renameM I Emb tbl (noStbl I) hpost ξ e]; rfl
    · simp only [↓reduceIte]; rfl
  | consumeFirstM K l p mk ih =>
    dsimp only [Comp.renameM, liftC]
    rw [qFree_renameM tbl ξ l, qFree_renameM tbl (liftRen ξ) mk]
    split_ifs
    · simp only [Comp.renameM, ih]
    · dsimp only [Comp.renameM, Expr.renameM]
      rw [liftE_renameM I Emb tbl (noStbl I) hpost ξ l,
        liftE_renameM I Emb tbl (noStbl I) hpost (liftRen ξ) mk, ih]
      congr 1; congr 1
      · congr 1; simp only [comp_renameM_comp]
        refine congrArg (fun c => Comp.bind c _)
          (congrArg (fun f => Comp.renameM f (liftE I Emb tbl (noStbl I) mk))
            (by funext _ v; cases v <;> rfl))
      · congr 1; congr 1; simp only [comp_renameM_comp]
        refine congrArg (fun c => Comp.bind _ c)
          (congrArg (fun f => Comp.renameM f (liftC I Emb tbl (noStbl I) p))
            (by funext _ v; cases v <;> rfl))
  | foldM K l z f ih =>
    dsimp only [Comp.renameM, liftC]
    rw [qFree_renameM tbl ξ l, qFree_renameM tbl ξ z]
    split_ifs
    · simp only [Comp.renameM, ih]
    · dsimp only [Comp.renameM, Expr.renameM]
      rw [liftE_renameM I Emb tbl (noStbl I) hpost ξ l,
        liftE_renameM I Emb tbl (noStbl I) hpost ξ z, ih, wk1_renameM_comm]
      congr 1; congr 1; congr 1
      simp only [comp_renameM_comp]
      congr 1; funext _ v; cases v with | zero => rfl | succ v' => cases v' <;> rfl
  | _ =>
    dsimp only [Comp.renameM, liftC]
    try rw [qFree_renameM]
    try split_ifs
    all_goals
      simp only [Comp.renameM, Expr.renameM, liftE_renameM I Emb tbl (noStbl I) hpost,
        wk1_renameM_comm, renameM_liftRen_succ_comm, liftRen, *]

/-! ## 3. Pure Atomic Op Bounds under `fsSiteOpX` (`1377 * cost + 1377 * compSz`) -/

/-- Exact `opX` function of `fsSiteD (w := w) EC` (independent of `J` and `EC`). -/
@[expose, reducible] def fsSiteOpX (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey)
    (w : ℕ) : (o : (atomicFsOps ℓ Pt C encT).Op) →
      ((atomicFsOps ℓ Pt C encT).dom o).denote → ℕ :=
  (SiteD.ofSize (O := atomicFsOps ℓ Pt C encT)
    (I := coinOnlyBaseIface ℓ Pt) 1377 1377
    (fun o => match o with | .inl o₁ => compSz ℓ Pt w o₁ | .inr _ => fun _ => 0)
    (fun _ _ => 0) (fun g _ => g.elim)).f

/-- `fsEMF0.opX` is pointwise bounded by `fsSiteOpX` (shared by `FsSimSlotOps` and
`FsSimSlotAeadOps` via `FsSim2Base.fsEMF_sigParse_eq_fsEMF0`). -/
theorem fsEMF0_opX_le_fsSiteOpX {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (o : (atomicFsOps ℓ Pt C encT).Op)
    (x : ((atomicFsOps ℓ Pt C encT).dom o).denote) :
    (fsEMF0 ℓ Pt C encT w).opX o x ≤ fsSiteOpX ℓ Pt C encT w o x := by
  rcases o with o₁ | _
  · cases hio : Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w o₁ with
    | none =>
      exact (Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE_opX_none _ _ hio x).le.trans
        (Nat.zero_le _)
    | some io =>
      exact FsExtCode.fsEMF0_opTableOKSize ℓ Pt C encT w hw64 (.inl o₁)
        (by show Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w o₁ ≠ none
            rw [hio]; exact Option.some_ne_none io) x
  · exact Nat.zero_le _

section PureOpBounds

variable {Pt : Type} [BitCodec Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (encT : Pt → PublicKey)

private theorem bits_div_256_of_fits (hw192 : w ≤ 192) (k : ℕ) (hk : Fits w k) :
    bits k / 256 = 0 := by
  have hlog : Nat.log 2 k < 192 := by
    have hk' : k < 2 ^ 192 := lt_of_lt_of_le hk (by bound_solve)
    by_cases hz : k = 0
    · subst hz; simp
    · exact (Nat.log_lt_iff_lt_pow (by decide) hz).mpr hk'
  have : bits k = Nat.log 2 k + 1 := rfl
  omega

private theorem cbc_len_le_headroom (k : ℕ) (hk : k ≤ 24 * ℓ + 2 ^ 16) :
    k ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
  unfold sessQueryMaxSlot; omega

include hWin in
private theorem valFitsW_pbytes32 (bs : List UInt8) (hbs : bs.length = 32) :
    ValFitsW w (aEnc ℓ Pt) (.base (.pbytes 32)) bs := by
  show Fits w (BitCodec.encode bs).length
  rw [encode_pbytes_length, hbs]
  exact fits_of_lt_2pow64 hWin (by decide)

private theorem mul1377_div32 (m : ℕ) : 1377 * (m / 32) ≤ 44 * m := by
  have h2 : 32 * (m / 32) ≤ m := Nat.mul_div_le m 32
  bound_solve

omit [BitCodec Pt] in
include hWin hℓ hW in
private theorem pureOp_const_ok (o : AtomicPureOp) (v : (o.dom ℓ Pt).denote) {B : ℕ}
    (hio : (atomicPureOps ℓ Pt).ioW o v ≤ 8)
    (hsz : fsSiteOpX ℓ Pt C encT w (.inl o) v ≤ B) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW o v + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl o) v ≤ B :=
  ⟨fits_opFitsK_of_headroom hWin hℓ hW (by omega), hsz⟩

include hWin hℓ hW in
private theorem pureOp_bytesConst_ok (o : AtomicPureOp) (v : (o.dom ℓ Pt).denote) (k : ℕ+)
    (out : Bytes) (hout : out.length ≤ 16)
    (hio : (atomicPureOps ℓ Pt).ioW o v ≤ 8)
    (hsz : fsSiteOpX ℓ Pt C encT w (.inl o) v ≤ 2 ^ 16) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW o v + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B k) out ∧
      fsSiteOpX ℓ Pt C encT w (.inl o) v ≤ 2 ^ 16 :=
  ⟨fits_opFitsK_of_headroom hWin hℓ hW (by omega),
    fits_bytes_of_len hWin hℓ hW out (by unfold sessQueryMaxSlot; omega), hsz⟩

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem u8Lit_op_ok (v : BitVec 8) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.u8Lit v) () + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl (.u8Lit v)) () ≤ 2 ^ 16 :=
  pureOp_const_ok hWin hℓ hW C encT (.u8Lit v) () (by change 2 ≤ 8; decide)
    (by change 1377 * 1 + 1377 * 2 ≤ 2 ^ 16; decide)

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem u32Lit_op_ok (v : BitVec 32) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.u32Lit v) () + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl (.u32Lit v)) () ≤ 2 ^ 16 :=
  pureOp_const_ok hWin hℓ hW C encT (.u32Lit v) () (by change 2 ≤ 8; decide)
    (by change 1377 * 1 + 1377 * 2 ≤ 2 ^ 16; decide)

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem bv256Lit_op_ok (v : BitVec 256) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bv256Lit v) () + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl (.bv256Lit v)) () ≤ 2 ^ 16 :=
  pureOp_const_ok hWin hℓ hW C encT (.bv256Lit v) () (by change 2 ≤ 8; decide)
    (by change 1377 * 2 + 1377 * 2 ≤ 2 ^ 16; decide)

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem u32OfNat_op_ok (k : ℕ) (hk : Fits w k) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u32OfNat k + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .u32OfNat) k ≤ 2 ^ 16 := by
  have hb := bits_div_256_of_fits hWin.2 k hk
  have hio : (atomicPureOps ℓ Pt).ioW .u32OfNat k = 2 := by
    change (bits k / 256 + 1) + 1 = 2; omega
  exact pureOp_const_ok hWin hℓ hW C encT .u32OfNat k (by omega)
    (by change 1377 * 1 + 1377 * (atomicPureOps ℓ Pt).ioW .u32OfNat k ≤ _; rw [hio]; omega)

include hWin hℓ hW in
theorem u64LeBytes_op_ok (v : BitVec 64) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u64LeBytes v + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 8) (AtomicPureOp.u64LeBytes.eval ℓ Pt v) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .u64LeBytes) v ≤ 2 ^ 16 := by
  have hlen : (AtomicPureOp.u64LeBytes.eval ℓ Pt v).length = 8 := toLEBytes8_length v
  have hio : (atomicPureOps ℓ Pt).ioW .u64LeBytes v = 3 := by
    change 1 + (((AtomicPureOp.u64LeBytes.eval ℓ Pt v).length + 31) / 32 + 1) = 3; rw [hlen]
  exact pureOp_bytesConst_ok hWin hℓ hW C encT .u64LeBytes v 8 _ (by omega) (by omega)
    (by change 1377 * 8 + 1377 * (atomicPureOps ℓ Pt).ioW .u64LeBytes v ≤ _; rw [hio]; omega)

include hWin hℓ hW in
theorem bv128ToBytes16_op_ok (v : BitVec 128) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .bv128ToBytes16 v + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 16) (AtomicPureOp.bv128ToBytes16.eval ℓ Pt v) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .bv128ToBytes16) v ≤ 2 ^ 16 := by
  have hlen : (AtomicPureOp.bv128ToBytes16.eval ℓ Pt v).length = 16 := by
    change (ReductionDsl.toLEBytes 16 v).length = 16; simp [ReductionDsl.toLEBytes]
  have hio : (atomicPureOps ℓ Pt).ioW .bv128ToBytes16 v = 3 := by
    change 1 + (((AtomicPureOp.bv128ToBytes16.eval ℓ Pt v).length + 31) / 32 + 1) = 3; rw [hlen]
  exact pureOp_bytesConst_ok hWin hℓ hW C encT .bv128ToBytes16 v 16 _ (by omega) (by omega)
    (by change 1377 * 16 + 1377 * (atomicPureOps ℓ Pt).ioW .bv128ToBytes16 v ≤ _; rw [hio]; omega)

include hWin hℓ hW in
theorem bytesTakeK16_8_op_ok (bs : Bytes) (hbs : bs.length = 16) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) bs + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 8) (bs.take 8) ∧
      fsSiteOpX ℓ Pt C encT w (.inl (.bytesTakeK 16 8)) bs ≤ 2 ^ 16 := by
  have ht : (bs.take 8).length ≤ 8 := List.length_take_le 8 bs
  have hio : (atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) bs ≤ 4 := by
    change ((bs.length + 31) / 32 + 1) + (((bs.take 8).length + 31) / 32 + 1) ≤ _; rw [hbs]; omega
  exact pureOp_bytesConst_ok hWin hℓ hW C encT (.bytesTakeK 16 8) bs 8 _ (by omega) (by omega)
    (by change 1377 * 24 + 1377 * (atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) bs ≤ _; omega)

include hWin hℓ hW in
theorem bytesLit1_op_ok (b : BitVec 8) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesLit 1 [b]) () + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 1) [b] ∧
      fsSiteOpX ℓ Pt C encT w (.inl (.bytesLit 1 [b])) () ≤ 2 ^ 16 := by
  have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit 1 [b]) () ≤ 4 := by
    have := List.length_take_le 1 [b]
    change 1 + ((([b].take 1).length + 31) / 32 + 1) ≤ 4; omega
  exact pureOp_bytesConst_ok hWin hℓ hW C encT (.bytesLit 1 [b]) () 1 [b]
    (by dsimp only [List.length]; decide) (by omega)
    (by change 1377 * 2 + 1377 * (atomicPureOps ℓ Pt).ioW (.bytesLit 1 [b]) () ≤ _; omega)

include hWin hℓ hW in
theorem bytesLit32_nil_op_ok :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesLit 32 []) () + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 32) [] ∧
      fsSiteOpX ℓ Pt C encT w (.inl (.bytesLit 32 [])) () ≤ 2 ^ 16 := by
  have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit 32 []) () = 2 := by
    change 1 + (((([] : Bytes).take 32).length + 31) / 32 + 1) = 2; rfl
  exact pureOp_bytesConst_ok hWin hℓ hW C encT (.bytesLit 32 []) () 32 [] (by decide)
    (by rw [hio]; decide)
    (by change 1377 * 32 + 1377 * (atomicPureOps ℓ Pt).ioW (.bytesLit 32 []) () ≤ 2 ^ 16
        rw [hio]; decide)

include hWin hℓ hW in
theorem bytesAppend16_op_ok (acc blk : Bytes) (hacc : acc.length ≤ 16 * nBlocks ℓ)
    (hblk : blk.length = 16) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .bytesAppend16 (acc, blk) + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 32) (acc ++ blk.take 16) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .bytesAppend16) (acc, blk) ≤ 90 * ℓ + 2 ^ 16 := by
  have hnb : nBlocks ℓ = ℓ / 16 + 1 := rfl
  have hAppLen : (acc ++ blk.take 16).length = acc.length + 16 := by
    rw [List.length_append, List.take_of_length_le (by omega), hblk]
  have hio : (atomicPureOps ℓ Pt).ioW .bytesAppend16 (acc, blk) ≤ 2 * (acc.length / 32) + 8 := by
    change (1 + ((acc.length + 31) / 32 + 1) + ((blk.length + 31) / 32 + 1)) +
      (((acc ++ blk.take 16).length + 31) / 32 + 1) ≤ _
    rw [hAppLen, hblk]; omega
  have hdiv16 := Nat.mul_div_le ℓ 16
  have hmul := mul1377_div32 acc.length
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by unfold sessQueryMaxSlot; omega),
    fits_bytes_of_len hWin hℓ hW _ (by rw [hAppLen]; unfold sessQueryMaxSlot; omega), ?_⟩
  change 1377 * 2 + 1377 * (atomicPureOps ℓ Pt).ioW .bytesAppend16 (acc, blk) ≤ _; omega

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem bytesLen32_op_ok (bs : Bytes)
    (hbs : 9 * bs.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesLen 32) bs + 1)) ∧
      Fits w bs.length ∧
      fsSiteOpX ℓ Pt C encT w (.inl (.bytesLen 32)) bs ≤ 44 * bs.length + 2 ^ 16 := by
  have hfitLen : Fits w bs.length := by
    have hfb := fits_bytes_of_len hWin hℓ hW bs hbs
    rw [encode_bytes_length] at hfb; exact lt_of_le_of_lt (by omega) hfb
  have hb := bits_div_256_of_fits hWin.2 bs.length hfitLen
  have hio : (atomicPureOps ℓ Pt).ioW (.bytesLen 32) bs = (bs.length + 31) / 32 + 2 := by
    change ((bs.length + 31) / 32 + 1) + (bits bs.length / 256 + 1) = _; omega
  have hc : (atomicPureOps ℓ Pt).cost (.bytesLen 32) ≤ 10 := by
    change ((32 : ℕ) + 31) / 32 + bits 32 + 1 ≤ 10; decide
  have hmul := mul1377_div32 bs.length
  have h1 : (bs.length + 31) / 32 ≤ bs.length / 32 + 1 := by omega
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by rw [hio]; omega), hfitLen, ?_⟩
  change 1377 * (atomicPureOps ℓ Pt).cost (.bytesLen 32) +
    1377 * (atomicPureOps ℓ Pt).ioW (.bytesLen 32) bs ≤ _
  rw [hio]; omega

include hWin hℓ hW in
private theorem bytesSlice32_common (op : AtomicPureOp) (v : (op.dom ℓ Pt).denote) (bs out : Bytes)
    (hbs : 9 * bs.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hout : out.length ≤ bs.length)
    (hio : (atomicPureOps ℓ Pt).ioW op v ≤ 2 * (bs.length / 32) + 8)
    (hcost : fsSiteOpX ℓ Pt C encT w (.inl op) v = 1377 * 33 + 1377 * (atomicPureOps ℓ Pt).ioW op v) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW op v + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 32) out ∧
      fsSiteOpX ℓ Pt C encT w (.inl op) v ≤ 88 * bs.length + 2 ^ 17 := by
  have hmul := mul1377_div32 bs.length
  exact ⟨fits_opFitsK_of_headroom hWin hℓ hW (by omega),
    fits_bytes_of_len hWin hℓ hW out (by omega), by omega⟩

include hWin hℓ hW in
theorem bytesTake32_op_ok (k : ℕ) (hk : Fits w k) (bs : Bytes)
    (hbs : 9 * bs.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesTake 32) (k, bs) + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 32) (bs.take k) ∧
      fsSiteOpX ℓ Pt C encT w (.inl (.bytesTake 32)) (k, bs) ≤ 88 * bs.length + 2 ^ 17 := by
  have hb := bits_div_256_of_fits hWin.2 k hk
  have ht : (bs.take k).length ≤ bs.length := by rw [List.length_take]; exact Nat.min_le_right _ _
  exact bytesSlice32_common hWin hℓ hW C encT (.bytesTake 32) (k, bs) bs (bs.take k) hbs ht
    (by change (1 + (bits k / 256 + 1) + ((bs.length + 31) / 32 + 1)) +
        (((bs.take k).length + 31) / 32 + 1) ≤ _; omega) rfl

include hWin hℓ hW in
theorem bytesDrop32_op_ok (k : ℕ) (hk : Fits w k) (bs : Bytes)
    (hbs : 9 * bs.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesDrop 32) (k, bs) + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 32) (bs.drop k) ∧
      fsSiteOpX ℓ Pt C encT w (.inl (.bytesDrop 32)) (k, bs) ≤ 88 * bs.length + 2 ^ 17 := by
  have hb := bits_div_256_of_fits hWin.2 k hk
  have hd : (bs.drop k).length ≤ bs.length := by simp [List.length_drop]
  exact bytesSlice32_common hWin hℓ hW C encT (.bytesDrop 32) (k, bs) bs (bs.drop k) hbs hd
    (by change (1 + (bits k / 256 + 1) + ((bs.length + 31) / 32 + 1)) +
        (((bs.drop k).length + 31) / 32 + 1) ≤ _; omega) rfl

include hWin hℓ hW in
theorem bytesTakeK8_op_ok (bs : Bytes)
    (hbs : 9 * bs.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesTakeK 32 8) bs + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 8) (bs.take 8) ∧
      fsSiteOpX ℓ Pt C encT w (.inl (.bytesTakeK 32 8)) bs ≤ 44 * bs.length + 2 ^ 17 := by
  have ht := List.length_take_le 8 bs
  have hio : (atomicPureOps ℓ Pt).ioW (.bytesTakeK 32 8) bs ≤ bs.length / 32 + 6 := by
    change ((bs.length + 31) / 32 + 1) + (((bs.take 8).length + 31) / 32 + 1) ≤ _; omega
  have hmul := mul1377_div32 bs.length
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by omega),
    fits_bytes_of_len hWin hℓ hW _ (by omega), ?_⟩
  change 1377 * 40 + 1377 * (atomicPureOps ℓ Pt).ioW (.bytesTakeK 32 8) bs ≤ _; omega

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem bytesToU64Le_op_ok (bs : Bytes) (hbs : bs.length ≤ 8) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .bytesToU64Le bs + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .bytesToU64Le) bs ≤ 2 ^ 16 := by
  have hio : (atomicPureOps ℓ Pt).ioW .bytesToU64Le bs ≤ 3 := by
    change ((bs.length + 31) / 32 + 1) + 1 ≤ _; omega
  exact pureOp_const_ok hWin hℓ hW C encT .bytesToU64Le bs (by omega)
    (by change 1377 * 8 + 1377 * (atomicPureOps ℓ Pt).ioW .bytesToU64Le bs ≤ _; omega)

include hWin hℓ hW in
theorem bytesLit8_zero_op_ok :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesLit 8 (List.replicate 8 0#8)) () + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 8) (List.replicate 8 0#8) ∧
      fsSiteOpX ℓ Pt C encT w (.inl (.bytesLit 8 (List.replicate 8 0#8))) () ≤ 2 ^ 16 :=
  pureOp_bytesConst_ok hWin hℓ hW C encT (.bytesLit 8 (List.replicate 8 0#8)) () 8
    (List.replicate 8 0#8) (by decide)
    (by change 1 + (((List.replicate 8 (0#8 : BitVec 8)).length + 31) / 32 + 1) ≤ 8; decide)
    (by change 1377 * 16 + 1377 * (1 + (((List.replicate 8 (0#8 : BitVec 8)).length + 31) / 32 + 1)) ≤ 2 ^ 16
        decide)

include hWin hℓ hW in
theorem bytesAppend8_op_ok (ser suf : Bytes) (hsuf : suf.length = 8)
    (hser : 9 * ser.length + 1 ≤ sessQueryMaxSlot ℓ n) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .bytesAppend8 (ser, suf) + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 32) (ser ++ suf.take 8) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .bytesAppend8) (ser, suf) ≤
        10 * (9 * ser.length + 1) + 2 ^ 16 := by
  have hAppLen : (ser ++ suf.take 8).length = ser.length + 8 := by
    rw [List.length_append, List.take_of_length_le (by omega), hsuf]
  have hio : (atomicPureOps ℓ Pt).ioW .bytesAppend8 (ser, suf) ≤ 2 * (ser.length / 32) + 8 := by
    change (1 + ((ser.length + 31) / 32 + 1) + ((suf.length + 31) / 32 + 1)) +
      (((ser ++ suf.take 8).length + 31) / 32 + 1) ≤ _
    rw [hAppLen, hsuf]; omega
  have hmul := mul1377_div32 ser.length
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by omega),
    fits_bytes_of_len hWin hℓ hW _ (by rw [hAppLen]; omega), ?_⟩
  change 1377 * 2 + 1377 * (atomicPureOps ℓ Pt).ioW .bytesAppend8 (ser, suf) ≤ _; omega

include hWin hℓ hW in
theorem signalMsgParse_op_ok (wire : Bytes)
    (hwire : 9 * wire.length + 1 ≤ sessQueryMaxSlot ℓ n + 100) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .signalMsgParse wire + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (.opt signalParsedT)
        (AtomicPureOp.signalMsgParse.eval ℓ Pt wire) ∧
      (∀ p, AtomicPureOp.signalMsgParse.eval ℓ Pt wire = some p →
        p.2.1.length ≤ wire.length ∧ p.2.2.1.length ≤ wire.length ∧
          (∀ ad ∈ p.2.2.2, ad.length ≤ wire.length)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .signalMsgParse) wire ≤
        20 * (9 * wire.length + 1) + 44 * ℓ + 2 ^ 18 := by
  have hOutFit : ValFitsW w (aEnc ℓ Pt) (.opt signalParsedT)
      (AtomicPureOp.signalMsgParse.eval ℓ Pt wire) := by
    dsimp only [AtomicPureOp.eval]; split
    · rename_i m _
      refine ⟨⟨valFitsW_u8 hWin _, valFitsW_pk hWin _, valFitsW_u32 hWin _, valFitsW_u32 hWin _⟩,
        fits_bytes_of_len hWin hℓ hW (m.ciphertext.take wire.length)
          (by have := List.length_take_le wire.length m.ciphertext; omega),
        fits_bytes_of_len hWin hℓ hW (m.pqRatchet.take wire.length)
          (by have := List.length_take_le wire.length m.pqRatchet; omega), ?_⟩
      rcases m.addresses with _ | ad
      · trivial
      · exact fits_bytes_of_len hWin hℓ hW (ad.take wire.length)
          (by have := List.length_take_le wire.length ad; omega)
    · trivial
  have hOutLen : ∀ p, AtomicPureOp.signalMsgParse.eval ℓ Pt wire = some p →
      p.2.1.length ≤ wire.length ∧ p.2.2.1.length ≤ wire.length ∧
        (∀ ad ∈ p.2.2.2, ad.length ≤ wire.length) := by
    intro p hp; dsimp only [AtomicPureOp.eval] at hp; split at hp
    · rename_i m _; injection hp with hpeq; subst hpeq
      refine ⟨List.length_take_le _ _, List.length_take_le _ _, fun ad had => ?_⟩
      rcases hAd : m.addresses with _ | a'
      · simp [hAd] at had
      · simp only [hAd, Option.map_some, Option.mem_def, Option.some.injEq] at had
        subst had; exact List.length_take_le _ _
    · cases hp
  have hio : (atomicPureOps ℓ Pt).ioW .signalMsgParse wire ≤ 4 * (wire.length / 32) + 40 := by
    dsimp only [Ops.ioW, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval]; split
    · rename_i m _
      have h1 := List.length_take_le wire.length m.ciphertext
      have h2 := List.length_take_le wire.length m.pqRatchet
      rcases m.addresses with _ | ad
      · simp only [Option.map_none, B, Ty.io, atomicSig, AtomicSort.io] at h1 h2 ⊢; omega
      · have h3 := List.length_take_le wire.length ad
        simp only [Option.map_some, B, Ty.io, atomicSig, AtomicSort.io] at h1 h2 h3 ⊢; omega
    · simp only [Ty.io, AtomicSort.io]; omega
  have hmulW := mul1377_div32 wire.length
  have hmulℓ := mul1377_div32 ℓ
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by omega), hOutFit, hOutLen, ?_⟩
  change 1377 * (ℓ / 32 + 18) + 1377 * (atomicPureOps ℓ Pt).ioW .signalMsgParse wire ≤ _; omega

include hWin hℓ hW in
private theorem pbytesLit32_ok {Γ : List (Ty (atomicSig ℓ Pt))} (bs : List UInt8)
    (hlen : bs.length = 32) (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (opPure ℓ Pt C encT (.pbytesLit 32 bs) .unit) ρ ∧
      exprWork (fsSiteOpX ℓ Pt C encT w) (opPure ℓ Pt C encT (.pbytesLit 32 bs) .unit) ρ ≤
        1377 * 68 := by
  have hpbl : (atomicPureOps ℓ Pt).ioW (.pbytesLit 32 bs) () ≤ 4 := by
    simp only [Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval, hlen]; omega
  refine ⟨⟨trivial, valFitsW_pbytes32 hWin _ hlen,
    fits_opFitsK_of_headroom hWin hℓ hW (by
      change (atomicPureOps ℓ Pt).ioW (.pbytesLit 32 bs) () + 1 ≤ _; omega)⟩, ?_⟩
  change 0 + (1377 * (32 + bs.length) + 1377 * (atomicPureOps ℓ Pt).ioW (.pbytesLit 32 bs) ()) ≤ _
  omega

include hWin hℓ hW in
theorem pkLitExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (pkLitExpr ℓ Pt C encT pk) ρ ∧
      exprWork (fsSiteOpX ℓ Pt C encT w) (pkLitExpr ℓ Pt C encT pk) ρ ≤ 2 ^ 19 := by
  let bs := vecU8 pk.bytes
  have hlen : bs.length = 32 := by
    change (pk.bytes.toList.map fun b => UInt8.ofBitVec b).length = 32
    rw [List.length_map, pk.bytes.toList_length]
  have hp := pbytesLit32_ok hWin hℓ hW C encT bs hlen ρ
  have hio : (atomicPureOps ℓ Pt).ioW .pkOfPbytes bs ≤ 4 := by
    simp only [Ops.ioW, Ty.io, AtomicSort.io]; omega
  refine ⟨⟨hp.1, valFitsW_pk hWin _, fits_opFitsK_of_headroom hWin hℓ hW (by
    change (atomicPureOps ℓ Pt).ioW .pkOfPbytes bs + 1 ≤ _; omega)⟩, ?_⟩
  have h1 := hp.2
  change exprWork (fsSiteOpX ℓ Pt C encT w) (opPure ℓ Pt C encT (.pbytesLit 32 bs) .unit) ρ +
    (1377 * 33 + 1377 * (atomicPureOps ℓ Pt).ioW .pkOfPbytes bs) ≤ 2 ^ 19; omega

include hWin hℓ hW in
theorem idKeyLitExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (idKeyLitExpr ℓ Pt C encT ik) ρ ∧
      exprWork (fsSiteOpX ℓ Pt C encT w) (idKeyLitExpr ℓ Pt C encT ik) ρ ≤ 2 ^ 19 := by
  let bs := vecU8 ik.publicKey.bytes
  have hlen : bs.length = 32 := by
    change (ik.publicKey.bytes.toList.map fun b => UInt8.ofBitVec b).length = 32
    rw [List.length_map, ik.publicKey.bytes.toList_length]
  have hp := pbytesLit32_ok hWin hℓ hW C encT bs hlen ρ
  have hio : (atomicPureOps ℓ Pt).ioW .idKeyOfPbytes bs ≤ 4 := by
    simp only [Ops.ioW, Ty.io, AtomicSort.io]; omega
  refine ⟨⟨hp.1, valFitsW_idKey hWin _, fits_opFitsK_of_headroom hWin hℓ hW (by
    change (atomicPureOps ℓ Pt).ioW .idKeyOfPbytes bs + 1 ≤ _; omega)⟩, ?_⟩
  have h1 := hp.2
  change exprWork (fsSiteOpX ℓ Pt C encT w) (opPure ℓ Pt C encT (.pbytesLit 32 bs) .unit) ρ +
    (1377 * 33 + 1377 * (atomicPureOps ℓ Pt).ioW .idKeyOfPbytes bs) ≤ 2 ^ 19; omega

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem bytesEq_op_ok (a b : Bytes) (cap : ℕ)
    (ha : 9 * a.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hb : 9 * b.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hmin : min a.length b.length ≤ cap) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (a, b) + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl (.bytesEq 32 32)) (a, b) ≤ 22 * cap + 2 ^ 17 := by
  have hw64 : 64 ≤ w := hWin.1
  have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (a, b) ≤
      a.length / 32 + b.length / 32 + 8 := by
    simp only [Ops.ioW, Ty.io, AtomicSort.io]; omega
  have hdiv : min a.length b.length / w ≤ cap / 64 :=
    (Nat.div_le_div_left hw64 (by omega)).trans (Nat.div_le_div_right hmin)
  have hm := Nat.mul_le_mul_left 1377 hdiv
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by omega), ?_⟩
  change 1377 * 64 + 1377 * (min a.length b.length / w + 1) ≤ 22 * cap + 2 ^ 17; omega

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem bv256Eq_op_ok (x y : BitVec 256) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .bv256Eq (x, y) + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .bv256Eq) (x, y) ≤ 2 ^ 16 :=
  pureOp_const_ok hWin hℓ hW C encT .bv256Eq (x, y) (by change 4 ≤ 8; decide)
    (by change 1377 * 2 + 1377 * 4 ≤ 2 ^ 16; decide)

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem u64Eq_op_ok (x y : BitVec 64) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u64Eq (x, y) + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .u64Eq) (x, y) ≤ 2 ^ 16 :=
  pureOp_const_ok hWin hℓ hW C encT .u64Eq (x, y) (by change 4 ≤ 8; decide)
    (by change 1377 * 2 + 1377 * 4 ≤ 2 ^ 16; decide)

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem u32Eq_op_ok (x y : BitVec 32) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u32Eq (x, y) + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .u32Eq) (x, y) ≤ 2 ^ 16 :=
  pureOp_const_ok hWin hℓ hW C encT .u32Eq (x, y) (by change 4 ≤ 8; decide)
    (by change 1377 * 1 + 1377 * 4 ≤ 2 ^ 16; decide)

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem u8Eq_op_ok (x y : BitVec 8) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u8Eq (x, y) + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .u8Eq) (x, y) ≤ 2 ^ 16 :=
  pureOp_const_ok hWin hℓ hW C encT .u8Eq (x, y) (by change 4 ≤ 8; decide)
    (by change 1377 * 1 + 1377 * 4 ≤ 2 ^ 16; decide)

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem pkEq_op_ok (x y : PublicKey) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .pkEq (x, y) + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .pkEq) (x, y) ≤ 2 ^ 17 :=
  pureOp_const_ok hWin hℓ hW C encT .pkEq (x, y) (by change 6 ≤ 8; decide)
    (by change 1377 * 2 + 1377 * 6 ≤ 2 ^ 17; decide)

omit [BitCodec Pt] in
include hWin hℓ hW in
theorem plainEq_op_ok (x y : Plain ℓ) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .plainEq (x, y) + 1)) ∧
      fsSiteOpX ℓ Pt C encT w (.inl .plainEq) (x, y) ≤ 200 * ℓ + 2 ^ 16 := by
  have hio : (atomicPureOps ℓ Pt).ioW .plainEq (x, y) = (1 + (ℓ / 32 + 1) + (ℓ / 32 + 1)) + 1 := rfl
  have hmul := mul1377_div32 ℓ
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by rw [hio]; unfold sessQueryMaxSlot; omega), ?_⟩
  change 1377 * (ℓ / 32 + 2) + 1377 * ((1 + (ℓ / 32 + 1) + (ℓ / 32 + 1)) + 1) ≤ _; omega

include hWin hℓ hW in
theorem optBytesEqExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (B 32))) (ρ : Env Γ) (cap : ℕ)
    (hxf : exprFitsW w (aEnc ℓ Pt) x ρ) (hyf : exprFitsW w (aEnc ℓ Pt) y ρ)
    (hxB : ∀ a ∈ x.eval ρ, 9 * a.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyB : ∀ b ∈ y.eval ρ, 9 * b.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hmin : ∀ a ∈ x.eval ρ, ∀ b ∈ y.eval ρ, min a.length b.length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (optBytesEqExpr ℓ Pt C encT x y) ρ ∧
      exprWork (fsSiteOpX ℓ Pt C encT w) (optBytesEqExpr ℓ Pt C encT x y) ρ ≤
        exprWork (fsSiteOpX ℓ Pt C encT w) x ρ +
          exprWork (fsSiteOpX ℓ Pt C encT w) y ρ + (22 * cap + 2 ^ 17) := by
  dsimp only [optBytesEqExpr]
  cases hx : x.eval ρ with
  | none =>
    cases hy : y.eval ρ <;>
      exact ⟨⟨hxf, by rw [hx]; exact ⟨hyf, by rw [hy]; trivial⟩⟩,
        by simp only [exprWork, hx, hy, Option.elim]; omega⟩
  | some a =>
    have hyr_eval : (y.renameM (fun ⦃_⦄ v => Var.succ v)).eval (.cons a ρ) = y.eval ρ :=
      Expr.renameM_eval y (fun _ _ => rfl)
    have hyr_fit :=
      (exprFitsW_renameM w (aEnc ℓ Pt) y (fun ⦃_⦄ v => Var.succ v) ρ (.cons a ρ) (fun _ _ => rfl)).mpr hyf
    have hyr_wk :=
      exprWork_renameM (fsSiteOpX ℓ Pt C encT w) y (fun ⦃_⦄ v => Var.succ v) ρ (.cons a ρ) (fun _ _ => rfl)
    cases hy : y.eval ρ with
    | none =>
      refine ⟨⟨hxf, by rw [hx]; exact ⟨hyr_fit, by rw [hyr_eval, hy]; trivial⟩⟩, ?_⟩
      simp only [exprWork, hx, hyr_eval, hy, hyr_wk, Option.elim]; omega
    | some b =>
      have hop := bytesEq_op_ok hWin hℓ hW C encT a b cap
        (hxB a (hx ▸ rfl)) (hyB b (hy ▸ rfl)) (hmin a (hx ▸ rfl) b (hy ▸ rfl))
      refine ⟨⟨hxf, by rw [hx]; exact ⟨hyr_fit, by rw [hyr_eval, hy]; exact ⟨⟨trivial, trivial⟩, trivial, hop.1⟩⟩⟩, ?_⟩
      have h2 := hop.2
      simp only [exprWork, hx, hyr_eval, hy, hyr_wk, Option.elim, opPure, Expr.eval, Env.get]
      omega

include hWin hℓ hW in
theorem eqLpubExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ lpubT) (ρ : Env Γ) (cap : ℕ)
    (hxf : exprFitsW w (aEnc ℓ Pt) x ρ) (hyf : exprFitsW w (aEnc ℓ Pt) y ρ)
    (hxPQ : 9 * (x.eval ρ).2.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyPQ : 9 * (y.eval ρ).2.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hxAd : ∀ a ∈ (x.eval ρ).2.2.2,
      9 * a.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyAd : ∀ b ∈ (y.eval ρ).2.2.2,
      9 * b.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hminPQ : min (x.eval ρ).2.1.length (y.eval ρ).2.1.length ≤ cap)
    (hminAd : ∀ a ∈ (x.eval ρ).2.2.2, ∀ b ∈ (y.eval ρ).2.2.2, min a.length b.length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (eqLpubExpr ℓ Pt C encT x y) ρ ∧
      exprWork (fsSiteOpX ℓ Pt C encT w) (eqLpubExpr ℓ Pt C encT x y) ρ ≤
        exprWork (fsSiteOpX ℓ Pt C encT w) x ρ +
          exprWork (fsSiteOpX ℓ Pt C encT w) y ρ + (44 * cap + 2 ^ 20) := by
  have hu := u32Eq_op_ok hWin hℓ hW C encT (x.eval ρ).1 (y.eval ρ).1
  have hpq := bytesEq_op_ok hWin hℓ hW C encT (x.eval ρ).2.1 (y.eval ρ).2.1 cap hxPQ hyPQ hminPQ
  have hs := bv256Eq_op_ok hWin hℓ hW C encT (x.eval ρ).2.2.1 (y.eval ρ).2.2.1
  have had := optBytesEqExpr_ok hWin hℓ hW C encT
    (Γ := .prod lpubT lpubT :: Γ)
    (.snd (.snd (.snd (.fst (.var .zero))))) (.snd (.snd (.snd (.snd (.var .zero)))))
    (.cons (x.eval ρ, y.eval ρ) ρ) cap trivial trivial hxAd hyAd hminAd
  refine ⟨⟨⟨hxf, hyf⟩, ⟨⟨⟨trivial, trivial⟩, trivial, hu.1⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, hpq.1⟩, ⟨⟨⟨trivial, trivial⟩, trivial, hs.1⟩, had.1⟩⟩⟩⟩, ?_⟩
  have h1 := hu.2; have h2 := hpq.2; have h3 := hs.2; have h4 := had.2
  dsimp only [eqLpubExpr, exprWork, opPure, Expr.eval, Env.get] at h4 ⊢
  refine Nat.add_le_add_left ?_ _
  simp only [Nat.zero_add, Nat.add_zero] at h4 ⊢
  change fsSiteOpX ℓ Pt C encT w (.inl .u32Eq) ((x.eval ρ).1, (y.eval ρ).1) +
    (fsSiteOpX ℓ Pt C encT w (.inl (.bytesEq 32 32)) ((x.eval ρ).2.1, (y.eval ρ).2.1) +
      (fsSiteOpX ℓ Pt C encT w (.inl .bv256Eq) ((x.eval ρ).2.2.1, (y.eval ρ).2.2.1) +
        exprWork (fsSiteOpX ℓ Pt C encT w)
          (optBytesEqExpr ℓ Pt C encT (Γ := .prod lpubT lpubT :: Γ)
            (.snd (.snd (.snd (.fst (.var .zero))))) (.snd (.snd (.snd (.snd (.var .zero))))))
          (.cons (x.eval ρ, y.eval ρ) ρ))) ≤ 44 * cap + 2 ^ 20
  omega

include hWin hℓ hW in
theorem eqWireSaltCtExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) (ρ : Env Γ) (cap : ℕ)
    (hxf : exprFitsW w (aEnc ℓ Pt) x ρ) (hyf : exprFitsW w (aEnc ℓ Pt) y ρ)
    (hxS : 9 * (x.eval ρ).1.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyS : 9 * (y.eval ρ).1.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hminS : min (x.eval ρ).1.1.length (y.eval ρ).1.1.length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (eqWireSaltCtExpr ℓ Pt C encT x y) ρ ∧
      exprWork (fsSiteOpX ℓ Pt C encT w) (eqWireSaltCtExpr ℓ Pt C encT x y) ρ ≤
        exprWork (fsSiteOpX ℓ Pt C encT w) x ρ +
          exprWork (fsSiteOpX ℓ Pt C encT w) y ρ + (22 * cap + 2 ^ 19) := by
  have hser := bytesEq_op_ok hWin hℓ hW C encT (x.eval ρ).1.1 (y.eval ρ).1.1 cap hxS hyS hminS
  have htag := u64Eq_op_ok hWin hℓ hW C encT (x.eval ρ).1.2 (y.eval ρ).1.2
  have hs := bv256Eq_op_ok hWin hℓ hW C encT (x.eval ρ).2 (y.eval ρ).2
  refine ⟨⟨⟨hxf, hyf⟩, ⟨⟨⟨trivial, trivial⟩, trivial, hser.1⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, htag.1⟩, ⟨⟨trivial, trivial⟩, trivial, hs.1⟩⟩⟩⟩, ?_⟩
  have h1 := hser.2; have h2 := htag.2; have h3 := hs.2
  dsimp only [eqWireSaltCtExpr, exprWork, opPure, Expr.eval, Env.get]
  refine Nat.add_le_add_left ?_ _
  change (0 + fsSiteOpX ℓ Pt C encT w (.inl (.bytesEq 32 32)) ((x.eval ρ).1.1, (y.eval ρ).1.1)) +
    ((0 + fsSiteOpX ℓ Pt C encT w (.inl .u64Eq) ((x.eval ρ).1.2, (y.eval ρ).1.2)) +
      (0 + fsSiteOpX ℓ Pt C encT w (.inl .bv256Eq) ((x.eval ρ).2, (y.eval ρ).2))) ≤ 22 * cap + 2 ^ 19
  omega

include hWin hℓ hW in
theorem eqWireSignalHdrExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSignalHdrT) (ρ : Env Γ) (cap : ℕ)
    (hxf : exprFitsW w (aEnc ℓ Pt) x ρ) (hyf : exprFitsW w (aEnc ℓ Pt) y ρ)
    (hxPQ : 9 * (x.eval ρ).2.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyPQ : 9 * (y.eval ρ).2.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hxAd : ∀ a ∈ (x.eval ρ).2.2,
      9 * a.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyAd : ∀ b ∈ (y.eval ρ).2.2,
      9 * b.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hminPQ : min (x.eval ρ).2.1.length (y.eval ρ).2.1.length ≤ cap)
    (hminAd : ∀ a ∈ (x.eval ρ).2.2, ∀ b ∈ (y.eval ρ).2.2, min a.length b.length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (eqWireSignalHdrExpr ℓ Pt C encT x y) ρ ∧
      exprWork (fsSiteOpX ℓ Pt C encT w) (eqWireSignalHdrExpr ℓ Pt C encT x y) ρ ≤
        exprWork (fsSiteOpX ℓ Pt C encT w) x ρ +
          exprWork (fsSiteOpX ℓ Pt C encT w) y ρ + (44 * cap + 2 ^ 20) := by
  have hv := u8Eq_op_ok hWin hℓ hW C encT (x.eval ρ).1.1 (y.eval ρ).1.1
  have hrk := pkEq_op_ok hWin hℓ hW C encT (x.eval ρ).1.2.1 (y.eval ρ).1.2.1
  have hctr := u32Eq_op_ok hWin hℓ hW C encT (x.eval ρ).1.2.2.1 (y.eval ρ).1.2.2.1
  have hpctr := u32Eq_op_ok hWin hℓ hW C encT (x.eval ρ).1.2.2.2 (y.eval ρ).1.2.2.2
  have hpq := bytesEq_op_ok hWin hℓ hW C encT (x.eval ρ).2.1 (y.eval ρ).2.1 cap hxPQ hyPQ hminPQ
  have had := optBytesEqExpr_ok hWin hℓ hW C encT
    (Γ := .prod wireSignalHdrT wireSignalHdrT :: Γ)
    (.snd (.snd (.fst (.var .zero)))) (.snd (.snd (.snd (.var .zero))))
    (.cons (x.eval ρ, y.eval ρ) ρ) cap trivial trivial hxAd hyAd hminAd
  refine ⟨⟨⟨hxf, hyf⟩, ⟨⟨⟨trivial, trivial⟩, trivial, hv.1⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, hrk.1⟩, ⟨⟨⟨trivial, trivial⟩, trivial, hctr.1⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, hpctr.1⟩, ⟨⟨⟨trivial, trivial⟩, trivial, hpq.1⟩, had.1⟩⟩⟩⟩⟩⟩, ?_⟩
  have h1 := hv.2; have h2 := hrk.2; have h3 := hctr.2; have h4 := hpctr.2
  have h5 := hpq.2; have h6 := had.2
  dsimp only [eqWireSignalHdrExpr, exprWork, opPure, Expr.eval, Env.get] at h6 ⊢
  refine Nat.add_le_add_left ?_ _
  simp only [Nat.zero_add, Nat.add_zero] at h6 ⊢
  change fsSiteOpX ℓ Pt C encT w (.inl .u8Eq) ((x.eval ρ).1.1, (y.eval ρ).1.1) +
    (fsSiteOpX ℓ Pt C encT w (.inl .pkEq) ((x.eval ρ).1.2.1, (y.eval ρ).1.2.1) +
      (fsSiteOpX ℓ Pt C encT w (.inl .u32Eq) ((x.eval ρ).1.2.2.1, (y.eval ρ).1.2.2.1) +
        (fsSiteOpX ℓ Pt C encT w (.inl .u32Eq) ((x.eval ρ).1.2.2.2, (y.eval ρ).1.2.2.2) +
          (fsSiteOpX ℓ Pt C encT w (.inl (.bytesEq 32 32)) ((x.eval ρ).2.1, (y.eval ρ).2.1) +
            exprWork (fsSiteOpX ℓ Pt C encT w)
              (optBytesEqExpr ℓ Pt C encT (Γ := .prod wireSignalHdrT wireSignalHdrT :: Γ)
                (.snd (.snd (.fst (.var .zero)))) (.snd (.snd (.snd (.var .zero)))))
              (.cons (x.eval ρ, y.eval ρ) ρ))))) ≤ 44 * cap + 2 ^ 20
  omega

end PureOpBounds

/-! ## 4. Parametric Two-Stage Lifting Kit (`Fs2LiftKit`, `coinLiftKit`, `slotLiftKit`) -/

/-- Shared lifting interface for all 4 two-stage FS reductions: `I₀` has `smp := atomicBaseSamplers ℓ Pt`
definitionally (`rfl`), matching both `coinOnlyBaseIface ℓ Pt` and `slotOtccaTargetIface ℓ Pt`. -/
structure Fs2LiftKit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) where
  ι : Type
  T : OracleSpec ι
  fwdU : (k : ℕ) → OracleComp T (Fin (k + 1))
  Tag : Type
  dom : Tag → Ty (atomicSig ℓ Pt)
  cod : Tag → Ty (atomicSig ℓ Pt)
  enc : (g : Tag) → (dom g).denote → T.Domain
  dec : (g : Tag) → (x : (dom g).denote) → T.Range (enc g x) → (cod g).denote
  qCost : Tag → ℕ
  ι' : Type
  T' : OracleSpec ι'
  Emb : TEmbed T T'
  pe : TEmbed (sessPrimSpec ℓ Pt) T'
  Rt : RestQ (atomicSig ℓ Pt) T'
  pre : List Bool
  hpre : pre.length ≤ 1
  A : AnsPred (Iface.addRest
        (withOpQ (reSampI
          { fwdU := fwdU, uCost := 1, Tag := Tag, dom := dom, cod := cod,
            enc := enc, dec := dec, qCost := qCost, smp := atomicBaseSamplers ℓ Pt }
          (fsSampFn ℓ Pt w hw))
          Emb (fsTbl ℓ Pt pe C encT)
          (noStbl (reSampI
            { fwdU := fwdU, uCost := 1, Tag := Tag, dom := dom, cod := cod,
              enc := enc, dec := dec, qCost := qCost, smp := atomicBaseSamplers ℓ Pt }
            (fsSampFn ℓ Pt w hw)))) Rt)
  EC : ExtCodeC (atomicFsOps ℓ Pt C encT)
        (Iface.addRest
          (withOpQ (reSampI
            { fwdU := fwdU, uCost := 1, Tag := Tag, dom := dom, cod := cod,
              enc := enc, dec := dec, qCost := qCost, smp := atomicBaseSamplers ℓ Pt }
            (fsSampFn ℓ Pt w hw))
            Emb (fsTbl ℓ Pt pe C encT)
            (noStbl (reSampI
              { fwdU := fwdU, uCost := 1, Tag := Tag, dom := dom, cod := cod,
                enc := enc, dec := dec, qCost := qCost, smp := atomicBaseSamplers ℓ Pt }
              (fsSampFn ℓ Pt w hw)))) Rt)
  hA_prim : ∀ o x y, A (.inl (.inl o)) x y → fsCovPrimAns ℓ Pt n o y
  hEC_prim : ∀ o x, EC.queryX (.inl (.inl o)) x =
    (fsCovPrimCode ℓ Pt (pe := pe) w hw n pre o).2.2.2 x + 6
  hEC_samp : ∀ s x, EC.sampX s x = 6
  hfin : GsuppFiniteAll _ A

namespace Fs2LiftKit

section KitDefs

variable {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
  {C : Crypto} {encT : Pt → PublicKey} {hw : 0 < w}
  (K : Fs2LiftKit ℓ Pt C encT w hw n)

@[expose, reducible] def I₀ : Iface (atomicSig ℓ Pt) K.T where
  fwdU := K.fwdU
  uCost := 1
  Tag := K.Tag
  dom := K.dom
  cod := K.cod
  enc := K.enc
  dec := K.dec
  qCost := K.qCost
  smp := atomicBaseSamplers ℓ Pt

@[expose, reducible] def I₀R : Iface (atomicSig ℓ Pt) K.T :=
  reSampI K.I₀ (fsSampFn ℓ Pt w hw)

@[expose, reducible] def tbl : OpQTbl (atomicFsOps ℓ Pt C encT) K.T' :=
  fsTbl ℓ Pt K.pe C encT

@[expose, reducible] def padI : Iface (atomicSig ℓ Pt) K.T' :=
  Iface.addRest (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)) K.Rt

@[expose, reducible] def siteD : SiteD (atomicFsOps ℓ Pt C encT) K.padI :=
  fsSiteD (w := w) K.EC

@[expose, reducible] def liftE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) K.padI Γ t :=
  Comp.inlR _ K.Rt (Computational.Proofs.ReductionDsl.OpQuery.liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e)

@[expose, reducible] def liftC {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) K.I₀ Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) K.padI Γ t :=
  Comp.inlR _ K.Rt
    (Computational.Proofs.ReductionDsl.OpQuery.liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
      (reSampC (fsSampFn ℓ Pt w hw) c))

@[expose, reducible] def ok {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop) (cm : Comp (atomicFsOps ℓ Pt C encT) K.padI Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop :=
  SessOK w (aEnc ℓ Pt) K.A K.siteD P cm Q B

theorem tbl_postE_renameM (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : (K.tbl o).isSome = true)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (((K.tbl o).get h).postE Γ).renameM (liftRen (liftRen ξ)) =
      ((K.tbl o).get h).postE Δ := by
  rcases o with _ | ptOp | _
  · exact nomatch h
  · cases ptOp; rfl
  · rfl

theorem liftE_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    K.liftE (e.renameM ξ) = (K.liftE e).renameM ξ := by
  dsimp only [Fs2LiftKit.liftE]
  rw [FsSim2Ops.liftE_renameM _ _ _ _ K.tbl_postE_renameM ξ e, inlR_renameM]

theorem liftC_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp (atomicFsOps ℓ Pt C encT) K.I₀ Γ t) :
    K.liftC (c.renameM ξ) = (K.liftC c).renameM ξ := by
  dsimp only [Fs2LiftKit.liftC]
  rw [FsSim2Base.reSampC_renameM (fsSampFn ℓ Pt w hw) c ξ,
    liftC_noStbl_renameM _ _ _ K.tbl_postE_renameM ξ _, inlR_renameM]

theorem liftE_exprWkTop1 {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) [a] b) :
    K.liftE (exprWkTop1 ℓ Pt C encT (Γ := Γ) e) =
      (K.liftE e).renameM (wkTop1Ren (Γ := Γ) (a := a)) := by
  have heq : exprWkTop1 ℓ Pt C encT (Γ := Γ) e = e.renameM (wkTop1Ren (Γ := Γ) (a := a)) := by
    dsimp only [exprWkTop1]
    congr 1; funext u v; cases v with | zero => rfl | succ z => nomatch z
  rw [heq]
  exact K.liftE_renameM (wkTop1Ren (Γ := Γ) (a := a)) e

theorem liftC_compWkTop1 {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) K.I₀ [a] b) :
    K.liftC (compWkTop1 (Γ := Γ) c) =
      (K.liftC c).renameM (wkTop1Ren (Γ := Γ) (a := a)) := by
  have heq : compWkTop1 (Γ := Γ) c = c.renameM (wkTop1Ren (Γ := Γ) (a := a)) := rfl
  rw [heq]
  exact K.liftC_renameM (wkTop1Ren (Γ := Γ) (a := a)) c

theorem liftE_ret_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ t} (hq : qFree K.tbl e = true)
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hwork : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprWork (fsSiteOpX ℓ Pt C encT w) e ρ ≤ B) :
    K.ok P (K.liftE e) Q B := by
  have heq : K.liftE e = .ret e := by
    dsimp only [Fs2LiftKit.liftE]
    rw [liftE_of_qFree K.I₀R K.Emb K.tbl hq]; rfl
  rw [heq]
  exact SessOK.ret _ _ hfits hpost hwork

private theorem liftE_ret_qFree_all {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ t} (hq : qFree K.tbl e = true)
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hall : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ Q ρ (e.eval ρ) ∧
        exprWork (fsSiteOpX ℓ Pt C encT w) e ρ ≤ B) :
    K.ok P (K.liftE e) Q B :=
  K.liftE_ret_of_qFree hq (fun ρ hp hρ => (hall ρ hp hρ).1)
    (fun ρ hp hρ => (hall ρ hp hρ).2.1) (fun ρ hp hρ => (hall ρ hp hρ).2.2)

private theorem liftE_ret_zero {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ t} (hq : qFree K.tbl e = true)
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hwork : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprWork (fsSiteOpX ℓ Pt C encT w) e ρ = 0) :
    K.ok P (K.liftE e) Q 0 :=
  K.liftE_ret_of_qFree hq hfits hpost (fun ρ hp hρ => (hwork ρ hp hρ).le)

theorem liftE_letE_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ a)
    (body : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) b)
    (hq : qFree K.tbl (.letE e body) = false) :
    K.liftE (.letE e body) = .bind (K.liftE e) (K.liftE body) := by
  dsimp only [Fs2LiftKit.liftE, Computational.Proofs.ReductionDsl.OpQuery.liftE, guardQ]
  change Comp.inlR _ _ (if qFree K.tbl (.letE e body) = true then _ else _) = _
  rw [hq]; rfl

theorem liftE_pair_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (x : Expr (atomicFsOps ℓ Pt C encT) Γ a) (y : Expr (atomicFsOps ℓ Pt C encT) Γ b)
    (hq : qFree K.tbl (.pair x y) = false) :
    K.liftE (.pair x y) =
      .bind (K.liftE x)
        (.bind (K.liftE y).wk1 (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
  dsimp only [Fs2LiftKit.liftE, Computational.Proofs.ReductionDsl.OpQuery.liftE, guardQ]
  change Comp.inlR _ _ (if qFree K.tbl (.pair x y) = true then _ else _) = _
  rw [hq]; simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM]

theorem liftE_and_eq {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ .bool)
    (hq : qFree K.tbl (.and x y) = false) :
    K.liftE (.and x y) =
      .bind (K.liftE x)
        (.bind (K.liftE y).wk1 (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
  dsimp only [Fs2LiftKit.liftE, Computational.Proofs.ReductionDsl.OpQuery.liftE, guardQ]
  change Comp.inlR _ _ (if qFree K.tbl (.and x y) = true then _ else _) = _
  rw [hq]; simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM]

theorem liftE_ite_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Expr (atomicFsOps ℓ Pt C encT) Γ .bool)
    (a b : Expr (atomicFsOps ℓ Pt C encT) Γ t)
    (hq : qFree K.tbl (.ite c a b) = false) :
    K.liftE (.ite c a b) =
      .bind (K.liftE c) (.ite (.var .zero) (K.liftE a).wk1 (K.liftE b).wk1) := by
  dsimp only [Fs2LiftKit.liftE, Computational.Proofs.ReductionDsl.OpQuery.liftE, guardQ]
  change Comp.inlR _ _ (if qFree K.tbl (.ite c a b) = true then _ else _) = _
  rw [hq]; simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM]

theorem liftE_caseOpt_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt a))
    (nBr : Expr (atomicFsOps ℓ Pt C encT) Γ t)
    (sBr : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) t)
    (hq : qFree K.tbl (.caseOpt e nBr sBr) = false) :
    K.liftE (.caseOpt e nBr sBr) =
      .bind (K.liftE e)
        (.caseOpt (.var .zero) (K.liftE nBr).wk1
          ((K.liftE sBr).renameM
            (liftRen (fun ⦃_⦄ v => (Var.succ v : Var (.opt a :: Γ) _))))) := by
  dsimp only [Fs2LiftKit.liftE, Computational.Proofs.ReductionDsl.OpQuery.liftE, guardQ]
  change Comp.inlR _ _ (if qFree K.tbl (.caseOpt e nBr sBr) = true then _ else _) = _
  rw [hq]; simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM]

theorem liftE_opPure_eq {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicPureOp) (a : Expr (atomicFsOps ℓ Pt C encT) Γ (o.dom ℓ Pt))
    (hq : qFree K.tbl (opPure ℓ Pt C encT o a) = false) :
    K.liftE (opPure ℓ Pt C encT o a) =
      .bind (K.liftE a) (.ret (opPure ℓ Pt C encT o (.var .zero))) := by
  dsimp only [Fs2LiftKit.liftE, opPure, Computational.Proofs.ReductionDsl.OpQuery.liftE, guardQ]
  change Comp.inlR _ _ (dite ((K.tbl (Sum.inl o)).isSome = true) _ _) = _
  have hnone : (K.tbl (Sum.inl o)).isSome = false := rfl
  simp only [hnone, Bool.false_eq_true, ↓reduceDIte]
  change Comp.inlR _ _ (if qFree K.tbl (.op (Sum.inl o) a) = true then _ else _) = _
  rw [show qFree K.tbl (.op (Sum.inl o) a) = false from hq]; rfl

theorem liftE_pair {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {x : Expr (atomicFsOps ℓ Pt C encT) Γ a} {y : Expr (atomicFsOps ℓ Pt C encT) Γ b}
    {P : Env Γ → Prop} {Qx : Env Γ → a.denote → Prop} {Qy : Env Γ → b.denote → Prop}
    {Bx By : ℕ}
    (hq : qFree K.tbl (.pair x y) = false)
    (hx : K.ok P (K.liftE x) Qx Bx) (hy : K.ok P (K.liftE y) Qy By) :
    K.ok P (K.liftE (.pair x y)) (fun ρ p => Qx ρ p.1 ∧ Qy ρ p.2) (Bx + By) := by
  rw [K.liftE_pair_eq x y hq]
  refine (SessOK.bind hx
    (SessOK.bind ((sessOK_wk1 hy).conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (SessOK.ret K.A K.siteD (e := Expr.pair (.var (.succ .zero)) (.var .zero))
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ' ⟨⟨_, hqx⟩, hqy⟩ _ => by
          cases ρ' with | cons _ ρ1 => cases ρ1 with | cons _ _ => exact ⟨hqx, hqy⟩)
        (fun _ _ _ => le_refl 0)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem liftE_and {Γ : List (Ty (atomicSig ℓ Pt))}
    {x y : Expr (atomicFsOps ℓ Pt C encT) Γ .bool} {P : Env Γ → Prop} {Bx By : ℕ}
    (hq : qFree K.tbl (.and x y) = false)
    (hx : K.ok P (K.liftE x) (fun _ _ => True) Bx)
    (hy : K.ok P (K.liftE y) (fun _ _ => True) By) :
    K.ok P (K.liftE (.and x y)) (fun _ _ => True) (Bx + By) := by
  rw [K.liftE_and_eq x y hq]
  exact (SessOK.bind (Qb := fun _ _ => True) hx
    (SessOK.bind (Qb := fun _ _ => True)
      ((sessOK_wk1 hy).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
      (SessOK.ret _ _ (e := Expr.and (.var (.succ .zero)) (.var .zero))
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

theorem liftE_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt a)}
    {nBr : Expr (atomicFsOps ℓ Pt C encT) Γ t}
    {sBr : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) t}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop}
    {Be Bn Bs : ℕ}
    (hq : qFree K.tbl (.caseOpt e nBr sBr) = false)
    (he : K.ok P (K.liftE e) (fun ρ o => ∀ x, o = some x → Qa ρ x) Be)
    (hn : K.ok P (K.liftE nBr) Q Bn)
    (hs : K.ok (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (K.liftE sBr) (fun ρ' y => Q (envTl ρ') y) Bs) :
    K.ok P (K.liftE (.caseOpt e nBr sBr)) Q (Be + max Bn Bs) := by
  rw [K.liftE_caseOpt_eq e nBr sBr hq]
  refine (SessOK.bind he
    (sessOK_caseOpt_max
      (e := (Expr.var .zero : Expr _ (.opt a :: Γ) (.opt a)))
      (Qa := fun ρ' x => Qa (envTl ρ') x)
      (fun ρ' hp' _ => ⟨trivial, le_refl 0, fun x hx => by
        cases ρ' with | cons _ _ => exact hp'.2 x hx⟩)
      ((sessOK_wk1 hn).conseq (fun _ h => h.1.1) (fun _ _ _ hy => hy) le_rfl)
      ((sessOK_drop2_top hs).conseq
        (fun _ ⟨⟨hP, _⟩, hqa⟩ => ⟨hP, hqa⟩)
        (fun _ _ _ hy => hy) le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ hy => hy) (by omega)

private theorem liftE_prim_query {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicFsOps ℓ Pt C encT).Op) (hIs : (K.tbl o).isSome = true)
    {P : Env Γ → Prop}
    {Q : Env Γ → (K.padI.cod (.inl (.inl ⟨o, hIs⟩))).denote → Prop}
    {Qa : Env Γ → (K.padI.dom (.inl (.inl ⟨o, hIs⟩))).denote → Prop}
    {a : Expr (atomicFsOps ℓ Pt C encT) Γ (K.padI.dom (.inl (.inl ⟨o, hIs⟩)))} {Ba Bq : ℕ}
    (ha : K.ok P (K.liftE a) Qa Ba)
    (hQ : ∀ ρ x, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qa ρ x →
      K.EC.queryX (.inl (.inl ⟨o, hIs⟩)) x ≤ Bq)
    (hAns : ∀ ρ x y, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qa ρ x →
      fsCovPrimAns ℓ Pt n ⟨o, hIs⟩ y →
      ValFitsW w (aEnc ℓ Pt) (K.padI.cod (.inl (.inl ⟨o, hIs⟩))) y ∧ Q ρ y) :
    K.ok P (.bind (K.liftE a)
      (.bind (.query (I := K.padI) (.inl (.inl ⟨o, hIs⟩)) (.var .zero)) (.ret (.var .zero))))
      Q (Ba + Bq) := by
  let g : K.padI.Tag := .inl (.inl ⟨o, hIs⟩)
  have hq : K.ok (fun ρ' : Env (K.padI.dom g :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (.query (I := K.padI) g (.var .zero)) (fun ρ' y => Q (envTl ρ') y) (0 + Bq) :=
    ⟨fun ρ' hp hρ' => ⟨trivial, fun y hy => by
        cases ρ' with | cons x ρ0 => exact (hAns ρ0 x y hp.1 hρ'.2 hp.2 (K.hA_prim _ x y hy)).1⟩,
     fun ρ' hp hρ' y hy => by
        cases ρ' with | cons x ρ0 =>
          exact (hAns ρ0 x y hp.1 hρ'.2 hp.2 (K.hA_prim _ x y (gsupp_query_inr_subset K.A g x hy))).2,
     fun ρ' hp hρ' => by
        cases ρ' with | cons x ρ0 =>
          dsimp only [dynX, exprWork, Fs2LiftKit.siteD, fsSiteD, SiteD.ofSize]
          exact Nat.add_le_add (le_refl 0) (hQ ρ0 x hp.1 hρ'.2 hp.2)⟩
  have hret : K.ok
      (fun ρ'' : Env (K.padI.cod g :: K.padI.dom g :: Γ) =>
        (P (envTl (envTl ρ'')) ∧ Qa (envTl (envTl ρ'')) (envHd (envTl ρ''))) ∧
          Q (envTl (envTl ρ'')) (envHd ρ''))
      (.ret (.var .zero)) (fun ρ'' y => Q (envTl (envTl ρ'')) y) 0 :=
    SessOK.ret _ _ (fun _ _ _ => trivial)
      (fun ρ'' hp _ => by cases ρ'' with | cons _ _ => exact hp.2) (fun _ _ _ => le_refl 0)
  exact (SessOK.bind (Qb := Q) ha
    (SessOK.bind (Qb := fun ρ' y => Q (envTl ρ') y) hq hret)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem liftE_sym_query {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : AtomicSymOp) (hIs : (K.tbl (.inr (.inr s))).isSome = true)
    {P : Env Γ → Prop} {Q : Env Γ → (AtomicSymOp.cod ℓ Pt s).denote → Prop}
    {Qa : Env Γ → (AtomicSymOp.dom ℓ Pt s).denote → Prop}
    {a : Expr (atomicFsOps ℓ Pt C encT) Γ (AtomicSymOp.dom ℓ Pt s)} {Ba Bq : ℕ}
    (ha : K.ok P (K.liftE a) Qa Ba)
    (hQ : ∀ ρ x, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qa ρ x →
      K.EC.queryX (.inl (.inl ⟨.inr (.inr s), hIs⟩)) x ≤ Bq)
    (hAns : ∀ ρ x y, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qa ρ x →
      fsCovPrimAns ℓ Pt n ⟨.inr (.inr s), hIs⟩ y →
      ValFitsW w (aEnc ℓ Pt) (AtomicSymOp.cod ℓ Pt s) y ∧ Q ρ y) :
    K.ok P (K.liftE (opSym ℓ Pt C encT s a)) Q (Ba + Bq) :=
  K.liftE_prim_query (.inr (.inr s)) hIs ha hQ hAns

theorem liftE_opPtEncPk {Γ : List (Ty (atomicSig ℓ Pt))}
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {P : Env Γ → Prop} {a : Expr (atomicFsOps ℓ Pt C encT) Γ PtT} {Ba : ℕ}
    (ha : K.ok P (K.liftE a) (fun _ _ => True) Ba) :
    K.ok P (K.liftE (opPtEncPk ℓ Pt C encT a)) (fun _ _ => True) (Ba + 2 ^ 20) :=
  K.liftE_prim_query (.inr (.inl .ptEncPk)) rfl ha
    (fun _ x _ _ _ => by
      change K.EC.queryX (.inl (.inl ⟨.inr (.inl .ptEncPk), rfl⟩)) x ≤ 2 ^ 20
      erw [K.hEC_prim]
      have hq0 := fsCovPrimCode_ptEnc_le (C := C) (encT := encT) (pe := K.pe) (n := n)
        hw hPtF K.hpre x
      omega)
    (fun _ _ pk _ _ _ _ => ⟨valFitsW_pk hWin pk, trivial⟩)

theorem liftE_hmac1 {Γ : List (Ty (atomicSig ℓ Pt))} (hWin : RAMWordWindow w)
    {P : Env Γ → Prop}
    {a : Expr (atomicFsOps ℓ Pt C encT) Γ ((AtomicSymOp.hmacSha256Op 1).dom ℓ Pt)} {Ba : ℕ}
    (ha : K.ok P (K.liftE a) (fun _ x => x.2.length ≤ 1) Ba) :
    K.ok P (K.liftE (opSym ℓ Pt C encT (.hmacSha256Op 1) a)) (fun _ _ => True) (Ba + 550000) :=
  K.liftE_sym_query (.hmacSha256Op 1) rfl ha
    (fun _ x _ _ hx => by
      erw [K.hEC_prim]
      have hq := fsCovPrimCode_hmac1_le (C := C) (encT := encT) (pe := K.pe) (n := n)
        hw K.hpre x hx
      omega)
    (fun _ _ y _ _ _ _ => ⟨valFitsW_bv256 hWin y, trivial⟩)

theorem liftE_deriveMsgKeys {Γ : List (Ty (atomicSig ℓ Pt))} (hWin : RAMWordWindow w)
    {P : Env Γ → Prop}
    {a : Expr (atomicFsOps ℓ Pt C encT) Γ (AtomicSymOp.deriveMsgKeys.dom ℓ Pt)} {Ba : ℕ}
    (ha : K.ok P (K.liftE a) (fun _ _ => True) Ba) :
    K.ok P (K.liftE (opSym ℓ Pt C encT .deriveMsgKeys a)) (fun _ _ => True) (Ba + 2 ^ 20) :=
  K.liftE_sym_query .deriveMsgKeys rfl ha
    (fun _ x _ _ _ => by
      erw [K.hEC_prim]
      have hq := fsCovPrimCode_deriveMsgKeys_le (C := C) (encT := encT) (pe := K.pe) (n := n)
        hw K.hpre x
      omega)
    (fun _ _ y _ _ _ _ => ⟨⟨valFitsW_bv256 hWin y.1, valFitsW_bv256 hWin y.2.1,
      valFitsW_bv128 hWin y.2.2.1, valFitsW_u32 hWin y.2.2.2⟩, trivial⟩)

theorem liftE_aes256CbcEnc {Γ : List (Ty (atomicSig ℓ Pt))} {qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {P : Env Γ → Prop}
    {a : Expr (atomicFsOps ℓ Pt C encT) Γ (AtomicSymOp.aes256CbcEnc.dom ℓ Pt)} {Ba : ℕ}
    (ha : K.ok P (K.liftE a) (fun _ _ => True) Ba) :
    K.ok P (K.liftE (opSym ℓ Pt C encT .aes256CbcEnc a))
      (fun _ ct => 9 * ct.length + 1 ≤ 24 * ℓ + 2 ^ 16) (Ba + (2400 * ℓ + 2 ^ 24)) :=
  K.liftE_sym_query .aes256CbcEnc rfl ha
    (fun _ x _ _ _ => by
      erw [K.hEC_prim]
      have hq := fsCovPrimCode_aes256CbcEnc_le (C := C) (encT := encT) (pe := K.pe) (n := n)
        hw K.hpre x
      omega)
    (fun _ _ ct _ _ _ hct => by
      have hct' : (@BitCodec.encode (List (BitVec 8)) _ ct).length ≤ 24 * ℓ + 2 ^ 16 := hct
      erw [encode_bytes_length] at hct'
      exact ⟨fits_bytes_of_len hWin hℓ hW ct (cbc_len_le_headroom (n := n) _ hct'), hct'⟩)

theorem liftE_signalMsgEncode {Γ : List (Ty (atomicSig ℓ Pt))} {qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {P : Env Γ → Prop}
    {a : Expr (atomicFsOps ℓ Pt C encT) Γ (AtomicSymOp.signalMsgEncode.dom ℓ Pt)} {Ba : ℕ}
    (ha : K.ok P (K.liftE a)
      (fun _ x => 9 * x.2.1.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧ x.2.2.1.length ≤ 96 ∧
        ∀ ad ∈ x.2.2.2.1, ad.length ≤ 128) Ba) :
    K.ok P (K.liftE (opSym ℓ Pt C encT .signalMsgEncode a))
      (fun _ raw => 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16) (Ba + (4200 * ℓ + 2 ^ 25)) :=
  K.liftE_sym_query .signalMsgEncode rfl ha
    (fun _ x _ _ hx => by
      erw [K.hEC_prim]
      have hq := fsCovPrimCode_signalMsgEncode_le (C := C) (encT := encT) (pe := K.pe) (n := n)
        hw K.hpre x hx.1 hx.2.1 hx.2.2
      omega)
    (fun _ _ raw _ _ _ hraw => by
      have hraw' : (@BitCodec.encode (List (BitVec 8)) _ raw).length ≤ 24 * ℓ + 2 ^ 16 := hraw
      erw [encode_bytes_length] at hraw'
      exact ⟨fits_bytes_of_len hWin hℓ hW raw (cbc_len_le_headroom (n := n) _ hraw'), hraw'⟩)

theorem liftE_signalMsgVerifyMac_tight {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    {a : Expr (atomicFsOps ℓ Pt C encT) Γ (AtomicSymOp.signalMsgVerifyMac.dom ℓ Pt)}
    {Ba Lw La : ℕ}
    (ha : K.ok P (K.liftE a)
      (fun _ x => x.1.length ≤ Lw ∧ ∀ ad ∈ x.2.1, ad.length ≤ La) Ba) :
    K.ok P (K.liftE (opSym ℓ Pt C encT .signalMsgVerifyMac a))
      (fun _ _ => True) (Ba + (880 * (Lw + La) + 2 ^ 21)) :=
  K.liftE_sym_query .signalMsgVerifyMac rfl ha
    (fun _ x _ _ hx => by
      erw [K.hEC_prim]
      have hq := fsCovPrimCode_signalMsgVerifyMac_le_tight (C := C) (encT := encT) (pe := K.pe) (n := n)
        hw K.hpre x hx.1 hx.2
      omega)
    (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)


theorem liftE_aes256CbcDec_tight {Γ : List (Ty (atomicSig ℓ Pt))}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {P : Env Γ → Prop}
    {a : Expr (atomicFsOps ℓ Pt C encT) Γ (AtomicSymOp.aes256CbcDec.dom ℓ Pt)}
    {Ba Lc : ℕ}
    (ha : K.ok P (K.liftE a) (fun _ x => x.2.2.length ≤ Lc) Ba) :
    K.ok P (K.liftE (opSym ℓ Pt C encT .aes256CbcDec a))
      (fun _ _ => True) (Ba + (880 * Lc + 700 * ℓ + 2 ^ 21)) :=
  K.liftE_sym_query .aes256CbcDec rfl ha
    (fun _ x _ _ hx => by
      erw [K.hEC_prim]
      have hq := fsCovPrimCode_aes256CbcDec_le_tight (C := C) (encT := encT) (pe := K.pe) (n := n)
        hw K.hpre x hx
      omega)
    (fun _ _ om _ _ _ _ => ⟨by
      cases om with
      | none => trivial
      | some m => exact valFitsW_plain hWin hℓ m, trivial⟩)


/-! ### Concrete Lifted Expression Macros over `Fs2LiftKit` -/

section ConcreteMacros

variable {qep q : ℕ}
  (hWin : RAMWordWindow w)
  (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)

include hWin hPtF hℓ hW in
private theorem liftE_srk_ok {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop)
    (eOpt : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt PtT)) (hq : qFree K.tbl eOpt = true)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) eOpt ρ)
    (hwk : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprWork (fsSiteOpX ℓ Pt C encT w) eOpt ρ = 0) :
    K.ok P (K.liftE (.caseOpt eOpt (pkLitExpr ℓ Pt C encT dummyKey)
        (opPtEncPk ℓ Pt C encT (.var .zero))))
      (fun _ _ => True) (0 + max (2 ^ 19) (0 + 2 ^ 20)) :=
  K.liftE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True)
    (by dsimp only [qFree, opPtEncPk, pkLitExpr, opPure]; rw [hq]; rfl)
    (K.liftE_ret_zero hq hfit (fun _ _ _ _ _ => trivial) hwk)
    (K.liftE_ret_of_qFree rfl (fun ρ _ _ => (pkLitExpr_ok hWin hℓ hW C encT dummyKey ρ).1)
      (fun _ _ _ => trivial) (fun ρ _ _ => (pkLitExpr_ok hWin hℓ hW C encT dummyKey ρ).2))
    (K.liftE_opPtEncPk hWin hPtF
      (K.liftE_ret_zero rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => rfl)))

include hWin hℓ hW in
private theorem liftE_u8Ver_ok {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) :
    K.ok P (K.liftE (opPure ℓ Pt C encT (.u8Lit currentVersion) .unit : Expr _ Γ U8))
      (fun _ _ => True) (2 ^ 16) :=
  K.liftE_ret_of_qFree rfl
    (fun _ _ _ => ⟨trivial, valFitsW_u8 hWin _, (u8Lit_op_ok hWin hℓ hW C encT currentVersion).1⟩)
    (fun _ _ _ => trivial)
    (fun _ _ _ => (Nat.zero_add _).trans_le (u8Lit_op_ok hWin hℓ hW C encT currentVersion).2)

include hWin hℓ hW in
private theorem liftE_u32Sub1Pair_ok {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop)
    (iE : Expr (atomicFsOps ℓ Pt C encT) Γ .nat) (pnE : Expr (atomicFsOps ℓ Pt C encT) Γ U32)
    (hqi : qFree K.tbl iE = true) (hqp : qFree K.tbl pnE = true)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) iE ρ ∧ exprFitsW w (aEnc ℓ Pt) pnE ρ ∧ Fits w (iE.eval ρ))
    (hwk : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprWork (fsSiteOpX ℓ Pt C encT w) iE ρ = 0 ∧
        exprWork (fsSiteOpX ℓ Pt C encT w) pnE ρ = 0) :
    K.ok P (K.liftE (.pair (opPure ℓ Pt C encT .u32OfNat (.sub iE (.nat 1))) pnE))
      (fun _ _ => True) (2 ^ 16) :=
  K.liftE_ret_qFree_all (by dsimp only [qFree, opPure]; rw [hqi, hqp]; rfl) fun ρ hp hρ => by
    obtain ⟨hfi, hfp, hi⟩ := hfit ρ hp hρ
    obtain ⟨hwi, hwp⟩ := hwk ρ hp hρ
    have hSub : Fits w (iE.eval ρ - 1) := lt_of_le_of_lt (Nat.sub_le _ _) hi
    have hu := u32OfNat_op_ok hWin hℓ hW C encT (iE.eval ρ - 1) hSub
    refine ⟨⟨⟨⟨hfi, fits_of_lt_2pow64 hWin (by decide)⟩, valFitsW_u32 hWin _, hu.1⟩, hfp⟩,
      trivial, ?_⟩
    have h2 := hu.2
    dsimp only [exprWork, opPure, Expr.eval]; omega

omit [Zero Pt] in
include hWin hℓ hW in
private theorem idsPairExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (idOf : Party → IdentityKey)
    (idxE : Expr (atomicFsOps ℓ Pt C encT) Γ .nat) (ρ : Env Γ)
    (hfit : exprFitsW w (aEnc ℓ Pt) idxE ρ)
    (hwk : exprWork (fsSiteOpX ℓ Pt C encT w) idxE ρ = 0) :
    let idsE : Expr (atomicFsOps ℓ Pt C encT) Γ (.prod IdKey IdKey) :=
      Expr.ite (.eqN (.modK 2 idxE) (.nat 1))
        (.pair (idKeyLitExpr ℓ Pt C encT (idOf .A)) (idKeyLitExpr ℓ Pt C encT (idOf .B)))
        (.pair (idKeyLitExpr ℓ Pt C encT (idOf .B)) (idKeyLitExpr ℓ Pt C encT (idOf .A)))
    exprFitsW w (aEnc ℓ Pt) idsE ρ ∧
      exprWork (fsSiteOpX ℓ Pt C encT w) idsE ρ ≤ 2 ^ 21 := by
  have hA := idKeyLitExpr_ok hWin hℓ hW C encT (idOf .A) ρ
  have hB := idKeyLitExpr_ok hWin hℓ hW C encT (idOf .B) ρ
  have h1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have h2 : Fits w 2 := fits_of_lt_2pow64 hWin (by decide)
  refine ⟨⟨⟨⟨h2, hfit⟩, h1⟩, ?_⟩, ?_⟩
  · cases (Expr.eqN (.modK 2 idxE) (.nat 1)).eval ρ <;> [exact ⟨hB.1, hA.1⟩; exact ⟨hA.1, hB.1⟩]
  · dsimp only [exprWork]
    cases (Expr.eqN (.modK 2 idxE) (.nat 1)).eval ρ <;>
      (have := hA.2; have := hB.2; omega)

include hWin hℓ hW in
private theorem liftE_deriveMsgKeys_wrap {payT outT : Ty (atomicSig ℓ Pt)}
    {P0 : (Ty.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) payT).denote → Prop} {Q : outT.denote → Prop} {Bk : ℕ}
    (innerE : Expr (atomicFsOps ℓ Pt C encT) [.prod derivedMsgKeysT (.prod slotAdT payT)] outT)
    (hqInner : qFree K.tbl innerE = false)
    (hInner : K.ok (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT payT)] => P0 (envHd ρ).2)
      (K.liftE innerE) (fun _ y => Q y) Bk) :
    let argT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod slotAdT payT)
    K.ok (fun ρ : Env [argT] => P0 (envHd ρ).2)
      (K.liftE (.letE
        (opSym ℓ Pt C encT .deriveMsgKeys (.pair (.fst (.var .zero))
          (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
            (.some (saltOfSlotAdExpr ℓ Pt C encT (.fst (.snd (.var .zero))))))))
        (.letE (.pair (.pair (.pair (.fst (.var .zero)) (.fst (.snd (.snd (.var .zero)))))
            (.fst (.snd (.var .zero)))) (.snd (.var (.succ .zero))))
          (exprWkTop1 ℓ Pt C encT innerE))))
      (fun _ y => Q y) ((2 ^ 16 + 2 ^ 20) + (0 + Bk)) := by
  intro argT
  let mksT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod BV256 (.prod BV128 U32))
  let dmkArgT : Ty (atomicSig ℓ Pt) := .prod derivedMsgKeysT (.prod slotAdT payT)
  let mksIn : Expr (atomicFsOps ℓ Pt C encT) [argT] (AtomicSymOp.deriveMsgKeys.dom ℓ Pt) :=
    .pair (.fst (.var .zero))
      (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
        (.some (saltOfSlotAdExpr ℓ Pt C encT (.fst (.snd (.var .zero))))))
  have hMks := K.liftE_deriveMsgKeys hWin
    (K.liftE_ret_of_qFree (e := mksIn) (P := fun ρ : Env [argT] => P0 (envHd ρ).2) rfl
      (fun _ _ _ => ⟨trivial, ⟨⟨trivial, valFitsW_u32 hWin _,
        (u32Lit_op_ok hWin hℓ hW C encT 0#32).1⟩, trivial⟩⟩)
      (fun _ _ _ => trivial)
      (fun _ _ _ => by
        show 0 + ((0 + fsSiteOpX ℓ Pt C encT w (.inl (.u32Lit 0#32)) ()) + 0) ≤ 2 ^ 16
        have := (u32Lit_op_ok hWin hℓ hW C encT 0#32).2; omega))
  have hPair : K.ok (fun ρ' : Env [mksT, argT] => P0 (envHd (envTl ρ')).2 ∧ True)
      (K.liftE (.pair
        (.pair (.pair (.fst (.var .zero)) (.fst (.snd (.snd (.var .zero)))))
          (.fst (.snd (.var .zero))))
        (.snd (.var (.succ .zero))) : Expr _ [mksT, argT] dmkArgT))
      (fun _ x => P0 x.2) 0 :=
    K.liftE_ret_zero rfl (fun _ _ _ => ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩)
      (fun ρ' hp _ => by cases ρ' with | cons _ ρ0 => cases ρ0 with | cons _ _ => exact hp.1)
      (fun _ _ _ => rfl)
  have hK : K.ok
      (fun ρ'' : Env [dmkArgT, mksT, argT] =>
        (P0 (envHd (envTl (envTl ρ''))).2 ∧ True) ∧ P0 (envHd ρ'').2)
      (K.liftE (exprWkTop1 ℓ Pt C encT innerE)) (fun _ y => Q y) Bk := by
    rw [K.liftE_exprWkTop1 innerE]
    exact (sessOK_wkTop1 (P := fun x : dmkArgT.denote => P0 x.2) (Q := fun _ y => Q y)
      (Γ := [mksT, argT]) hInner).conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl
  rw [K.liftE_letE_eq _ _ (by dsimp only [qFree, opSym]; rfl)]
  refine SessOK.bind (Qb := fun _ y => Q y) hMks ?_
  rw [K.liftE_letE_eq _ _
    (by dsimp only [qFree, exprWkTop1]; rw [qFree_renameM, hqInner, Bool.and_false])]
  exact SessOK.bind (Qb := fun _ y => Q y) hPair hK

include hWin hℓ hW in
theorem liftE_chainGenExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFsOps ℓ Pt C encT) Γ BV256)
    (hck_q : qFree K.tbl ck = true)
    {P : Env Γ → Prop} {Bck : ℕ}
    (hck : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) ck ρ ∧ exprWork (fsSiteOpX ℓ Pt C encT w) ck ρ ≤ Bck) :
    K.ok P (K.liftE (chainGenExpr ℓ Pt C encT ck)) (fun _ _ => True) (Bck + 1250000) := by
  have hCk : K.ok P (K.liftE ck) (fun _ _ => True) Bck :=
    K.liftE_ret_of_qFree hck_q (fun ρ hp hρ => (hck ρ hp hρ).1) (fun _ _ _ => trivial)
      (fun ρ hp hρ => (hck ρ hp hρ).2)
  have hSeed : ∀ b : BitVec 8,
      K.ok (fun ρ' : Env (BV256 :: Γ) => P (envTl ρ') ∧ True)
        (K.liftE (opSym ℓ Pt C encT (.hmacSha256Op 1)
          (.pair (.var .zero) (opPure ℓ Pt C encT (.bytesLit 1 [b]) .unit))))
        (fun _ _ => True) (2 ^ 16 + 550000) := fun b =>
    K.liftE_hmac1 hWin
      (K.liftE_ret_of_qFree rfl
        (fun _ _ _ => ⟨trivial, ⟨trivial, (bytesLit1_op_ok hWin hℓ hW C encT b).2.1,
          (bytesLit1_op_ok hWin hℓ hW C encT b).1⟩⟩)
        (fun _ _ _ => List.length_take_le 1 [b])
        (fun _ _ _ => by
          show 0 + (0 + fsSiteOpX ℓ Pt C encT w (.inl (.bytesLit 1 [b])) ()) ≤ 2 ^ 16
          have := (bytesLit1_op_ok hWin hℓ hW C encT b).2.2; omega))
  dsimp only [chainGenExpr]
  rw [K.liftE_letE_eq _ _ (by dsimp only [qFree, opSym]; cases qFree K.tbl ck <;> rfl)]
  exact (SessOK.bind (Qb := fun _ _ => True) hCk
    ((K.liftE_pair (by dsimp only [qFree, opSym]; rfl) (hSeed chainKeySeed)
      (hSeed messageKeySeed)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

include hWin hPtF hℓ hW in
theorem liftE_optPtEqExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt PtT))
    (hxq : qFree K.tbl x = true) (hyq : qFree K.tbl y = true)
    {P : Env Γ → Prop} {Bx By : ℕ}
    (hx : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) x ρ ∧ exprWork (fsSiteOpX ℓ Pt C encT w) x ρ ≤ Bx)
    (hy : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) y ρ ∧ exprWork (fsSiteOpX ℓ Pt C encT w) y ρ ≤ By) :
    K.ok P (K.liftE (optPtEqExpr ℓ Pt C encT x y)) (fun _ _ => True) (Bx + By + 2 ^ 22) := by
  have hqOuter : qFree K.tbl (optPtEqExpr ℓ Pt C encT x y) = false := by
    dsimp only [optPtEqExpr, qFree, opPure, opPtEncPk]; rw [qFree_renameM, hxq, hyq]; rfl
  have hqNone : qFree K.tbl (Expr.caseOpt y (.bool true) (.bool false)) = true := by
    dsimp only [qFree]; rw [hyq]; rfl
  have hqInner : qFree K.tbl
      (Expr.caseOpt (y.renameM (fun ⦃_⦄ v => Var.succ v)) (.bool false)
        (opPure ℓ Pt C encT .pkEq
          (.pair (opPtEncPk ℓ Pt C encT (.var (.succ .zero)))
            (opPtEncPk ℓ Pt C encT (.var .zero))))) = false := by
    dsimp only [qFree, opPure, opPtEncPk]; rw [qFree_renameM, hyq]; rfl
  have hpair : K.ok
      (fun ρ' : Env (PtT :: PtT :: Γ) => (P (envTl (envTl ρ')) ∧ True) ∧ True)
      (K.liftE (opPure ℓ Pt C encT .pkEq
        (.pair (opPtEncPk ℓ Pt C encT (.var (.succ .zero)))
          (opPtEncPk ℓ Pt C encT (.var .zero)))))
      (fun _ _ => True) ((0 + 2 ^ 20) + (0 + 2 ^ 20) + 2 ^ 17) := by
    rw [K.liftE_opPure_eq .pkEq _ rfl]
    refine SessOK.bind
      (K.liftE_pair rfl
        (K.liftE_opPtEncPk hWin hPtF (K.liftE_ret_zero rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => rfl)))
        (K.liftE_opPtEncPk hWin hPtF (K.liftE_ret_zero rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => rfl))))
      (SessOK.ret _ _
        (fun ρ' _ _ => ⟨trivial, trivial, (pkEq_op_ok hWin hℓ hW C encT (envHd ρ').1 (envHd ρ').2).1⟩)
        (fun _ _ _ => trivial)
        (fun ρ' _ _ => by
          cases ρ' with | cons p _ =>
            have hk := (pkEq_op_ok hWin hℓ hW C encT p.1 p.2).2
            dsimp only [exprWork, Fs2LiftKit.siteD, fsSiteD, SiteD.ofSize, opPure, Expr.eval]
            exact (Nat.zero_add _).trans_le hk))
  have hInner : K.ok (fun ρ' : Env (PtT :: Γ) => P (envTl ρ') ∧ True)
      (K.liftE (Expr.caseOpt (y.renameM (fun ⦃_⦄ v => Var.succ v)) (.bool false)
        (opPure ℓ Pt C encT .pkEq
          (.pair (opPtEncPk ℓ Pt C encT (.var (.succ .zero)))
            (opPtEncPk ℓ Pt C encT (.var .zero))))))
      (fun _ _ => True) (By + max 0 ((0 + 2 ^ 20) + (0 + 2 ^ 20) + 2 ^ 17)) :=
    K.liftE_caseOpt (Qa := fun _ _ => True) hqInner
      (K.liftE_ret_of_qFree (by rw [qFree_renameM]; exact hyq)
        (fun ρ' hp' hρ' => by
          cases ρ' with | cons a ρ =>
            exact (exprFitsW_renameM w (aEnc ℓ Pt) y _ ρ (.cons a ρ) (fun _ _ => rfl)).mpr (hy ρ hp'.1 hρ'.2).1)
        (fun _ _ _ _ _ => trivial)
        (fun ρ' hp' hρ' => by
          cases ρ' with | cons a ρ =>
            rw [exprWork_renameM (fsSiteOpX ℓ Pt C encT w) y _ ρ (.cons a ρ) (fun _ _ => rfl)]
            exact (hy ρ hp'.1 hρ'.2).2))
      (K.liftE_ret_zero rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => rfl))
      hpair
  have hNone : K.ok P (K.liftE (Expr.caseOpt y (.bool true) (.bool false))) (fun _ _ => True) By :=
    K.liftE_ret_of_qFree hqNone
      (fun ρ hp hρ => ⟨(hy ρ hp hρ).1, by cases y.eval ρ <;> trivial⟩)
      (fun _ _ _ => trivial)
      (fun ρ hp hρ => by
        have hwy := (hy ρ hp hρ).2
        dsimp only [exprWork]; cases y.eval ρ <;> (dsimp only [Option.elim, exprWork]; omega))
  dsimp only [optPtEqExpr]
  exact (K.liftE_caseOpt (Qa := fun _ _ => True) hqOuter
    (K.liftE_ret_of_qFree hxq (fun ρ hp hρ => (hx ρ hp hρ).1) (fun _ _ _ _ _ => trivial)
      (fun ρ hp hρ => (hx ρ hp hρ).2))
    hNone hInner).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

include hWin hPtF hℓ hW in
theorem liftE_eqFig8PubAdExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ fig8PubAdT)
    (hxq : qFree K.tbl x = true) (hyq : qFree K.tbl y = true)
    {P : Env Γ → Prop} {Bx By : ℕ}
    (hx : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) x ρ ∧ exprWork (fsSiteOpX ℓ Pt C encT w) x ρ ≤ Bx ∧
        Fig8PubAdBound (sessSendMaxSlot ℓ) (x.eval ρ))
    (hy : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) y ρ ∧ exprWork (fsSiteOpX ℓ Pt C encT w) y ρ ≤ By ∧
        Fig8PubAdBound (sessQueryMaxSlot ℓ n) (y.eval ρ)) :
    K.ok P (K.liftE (eqFig8PubAdExpr ℓ Pt C encT x y))
      (fun _ _ => True) (Bx + By + (500 * ℓ + 2 ^ 24)) := by
  have hPair : K.ok P (K.liftE (.pair x y))
      (fun _ xy => Fig8PubAdBound (sessSendMaxSlot ℓ) xy.1 ∧
        Fig8PubAdBound (sessQueryMaxSlot ℓ n) xy.2) (Bx + By) :=
    K.liftE_ret_of_qFree (by dsimp only [qFree]; rw [hxq, hyq]; rfl)
      (fun ρ hp hρ => ⟨(hx ρ hp hρ).1, (hy ρ hp hρ).1⟩)
      (fun ρ hp hρ => ⟨(hx ρ hp hρ).2.2, (hy ρ hp hρ).2.2⟩)
      (fun ρ hp hρ => Nat.add_le_add (hx ρ hp hρ).2.1 (hy ρ hp hρ).2.1)
  let Γ₁ := Ty.prod (fig8PubAdT (ℓ := ℓ) (Pt := Pt)) fig8PubAdT :: Γ
  let P₁ : Env Γ₁ → Prop := fun ρ' =>
    P (envTl ρ') ∧ Fig8PubAdBound (sessSendMaxSlot ℓ) (envHd ρ').1 ∧
      Fig8PubAdBound (sessQueryMaxSlot ℓ n) (envHd ρ').2
  have hEqN : K.ok P₁ (K.liftE (.eqN (.fst (.fst (.fst (.var .zero))))
      (.fst (.fst (.snd (.var .zero)))))) (fun _ _ => True) 0 :=
    K.liftE_ret_zero rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => rfl)
  have hOptPt := K.liftE_optPtEqExpr_ok hWin hPtF hℓ hW (P := P₁)
    (.snd (.fst (.fst (.var .zero)))) (.snd (.fst (.snd (.var .zero)))) rfl rfl
    (fun _ _ _ => ⟨trivial, le_refl 0⟩) (fun _ _ _ => ⟨trivial, le_refl 0⟩)
  have hLpub : K.ok P₁
      (K.liftE (eqLpubExpr ℓ Pt C encT (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))))
      (fun _ _ => True) (44 * (4 * ℓ + 2 ^ 18) + 2 ^ 20) :=
    K.liftE_ret_qFree_all rfl fun ρ' hp' _ => by
      dsimp only [Γ₁] at ρ'; cases ρ' with | cons xy ρ =>
      have hSM : sessSendMaxSlot ℓ ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
        unfold sessSendMaxSlot sessQueryMaxSlot; omega
      have hQM : sessQueryMaxSlot ℓ n ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by omega
      have hx1 : 9 * xy.1.2.2.1.length + 1 ≤ sessSendMaxSlot ℓ := hp'.2.1.1
      have hx2 : ∀ ad ∈ xy.1.2.2.2.2, 9 * ad.length + 1 ≤ sessSendMaxSlot ℓ := hp'.2.1.2
      have hok := eqLpubExpr_ok hWin hℓ hW C encT
        (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))
        (.cons xy ρ) (4 * ℓ + 2 ^ 18) trivial trivial
        (hx1.trans hSM) (hp'.2.2.1.trans hQM)
        (fun a ha => (hx2 a ha).trans hSM) (fun b hb => (hp'.2.2.2 b hb).trans hQM)
        ((Nat.min_le_left _ _).trans (by
          change xy.1.2.2.1.length ≤ 4 * ℓ + 2 ^ 18; unfold sessSendMaxSlot at hx1; omega))
        (fun a ha _ _ => (Nat.min_le_left _ _).trans
          (by have := hx2 a ha; unfold sessSendMaxSlot at this; omega))
      exact ⟨hok.1, trivial, hok.2.trans (by change 0 + 0 + _ ≤ _; omega)⟩
  have hBody := K.liftE_and (by dsimp only [qFree, optPtEqExpr, opPure, opPtEncPk]; rfl)
    hEqN (K.liftE_and (by dsimp only [qFree, optPtEqExpr, opPure, opPtEncPk]; rfl) hOptPt hLpub)
  dsimp only [eqFig8PubAdExpr]
  rw [K.liftE_letE_eq _ _ (by dsimp only [qFree, optPtEqExpr, opPure, opPtEncPk]; rw [hxq, hyq]; rfl)]
  exact (SessOK.bind (Qb := fun _ _ => True) hPair hBody).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

include hWin hℓ hW in
theorem liftE_eqPlainExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ PlainT)
    (hxq : qFree K.tbl x = true) (hyq : qFree K.tbl y = true)
    {P : Env Γ → Prop} {Bx By : ℕ}
    (hx : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) x ρ ∧ exprWork (fsSiteOpX ℓ Pt C encT w) x ρ ≤ Bx)
    (hy : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) y ρ ∧ exprWork (fsSiteOpX ℓ Pt C encT w) y ρ ≤ By) :
    K.ok P (K.liftE (eqPlainExpr ℓ Pt C encT x y))
      (fun _ _ => True) (Bx + By + (200 * ℓ + 2 ^ 16)) :=
  K.liftE_ret_of_qFree (by dsimp only [eqPlainExpr, qFree, opPure]; rw [hxq, hyq]; rfl)
    (fun ρ hp hρ => ⟨⟨(hx ρ hp hρ).1, (hy ρ hp hρ).1⟩, trivial,
      (plainEq_op_ok hWin hℓ hW C encT (x.eval ρ) (y.eval ρ)).1⟩)
    (fun _ _ _ => trivial)
    (fun ρ hp hρ => by
      have h1 := (hx ρ hp hρ).2; have h2 := (hy ρ hp hρ).2
      have h3 := (plainEq_op_ok hWin hℓ hW C encT (x.eval ρ) (y.eval ρ)).2
      dsimp only [eqPlainExpr, opPure, exprWork, Expr.eval]; omega)

include hWin hPtF hℓ hW in
theorem liftE_lHeaderExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT)
    (haq : qFree K.tbl aE = true)
    {P : Env Γ → Prop} {Ba : ℕ}
    (ha : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) aE ρ ∧ exprWork (fsSiteOpX ℓ Pt C encT w) aE ρ ≤ Ba) :
    K.ok P (K.liftE (lHeaderExpr ℓ Pt C encT aE))
      (fun ρ h => h.2.1 = (aE.eval ρ).2.2.2.1 ∧ h.2.2 = (aE.eval ρ).2.2.2.2.2)
      (Ba + 2 ^ 21) := by
  let P₁ : Env (slotAdT :: Γ) → Prop := fun ρ' => P (envTl ρ') ∧ envHd ρ' = aE.eval (envTl ρ')
  have hA : K.ok P (K.liftE aE) (fun ρ v => v = aE.eval ρ) Ba :=
    K.liftE_ret_of_qFree haq (fun ρ hp hρ => (ha ρ hp hρ).1)
      (fun _ _ _ => rfl) (fun ρ hp hρ => (ha ρ hp hρ).2)
  have hSrk := K.liftE_srk_ok hWin hPtF hℓ hW P₁ (.snd (.fst (.snd (.var .zero)))) rfl
    (fun _ _ _ => trivial) (fun _ _ _ => rfl)
  have hu32 := K.liftE_u32Sub1Pair_ok hWin hℓ hW P₁
    (.fst (.var .zero)) (.fst (.snd (.snd (.var .zero)))) rfl rfl
    (fun ρ' _ hρ' => by cases ρ' with | cons _ _ => exact ⟨trivial, trivial, hρ'.1.1⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩)
  have hTail : K.ok P₁
      (K.liftE (.pair (.fst (.snd (.snd (.snd (.var .zero)))))
        (.snd (.snd (.snd (.snd (.snd (.var .zero)))))) :
        Expr _ (slotAdT :: Γ) (.prod (B 32) (.opt (B 32)))))
      (fun ρ' p => p.1 = (aE.eval (envTl ρ')).2.2.2.1 ∧ p.2 = (aE.eval (envTl ρ')).2.2.2.2.2) 0 :=
    K.liftE_ret_zero rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ' hp _ => by cases ρ' with | cons _ _ =>
        exact ⟨congrArg (fun x => x.2.2.2.1) hp.2, congrArg (fun x => x.2.2.2.2.2) hp.2⟩)
      (fun _ _ _ => rfl)
  have hBody := (K.liftE_pair rfl
    (K.liftE_pair rfl (K.liftE_u8Ver_ok hWin hℓ hW P₁) (K.liftE_pair rfl hSrk hu32)) hTail).conseq
    (fun _ h => h) (fun _ _ _ h => h.2) le_rfl
  dsimp only [lHeaderExpr]
  rw [K.liftE_letE_eq _ _
    (by dsimp only [qFree, opPure, opPtEncPk, pkLitExpr]; cases qFree K.tbl aE <;> rfl)]
  exact (SessOK.bind
    (Qb := fun ρ (h : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote) =>
      h.2.1 = (aE.eval ρ).2.2.2.1 ∧ h.2.2 = (aE.eval ρ).2.2.2.2.2) hA hBody).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.add_le_add_left (by decide) Ba)

include hWin hPtF hℓ hW in
theorem liftE_aeadKEncExpr_ok_tight (idOf : Party → IdentityKey) :
    K.ok
      (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT PlainT)] =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).2.1)
      (K.liftE (aeadKEncExpr ℓ Pt C encT idOf))
      (fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c)
      (20000 * ℓ + 2 ^ 27) := by
  let argT : Ty (atomicSig ℓ Pt) := .prod derivedMsgKeysT (.prod slotAdT PlainT)
  let Γ₀ : List (Ty (atomicSig ℓ Pt)) := [argT]
  let Γ₁ : List (Ty (atomicSig ℓ Pt)) := B 32 :: Γ₀
  let P0 : Env Γ₀ → Prop := fun ρ => SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).2.1
  let vArg : Expr (atomicFsOps ℓ Pt C encT) Γ₀ argT := .var .zero
  let mk := Expr.fst vArg; let ad := Expr.fst (Expr.snd vArg); let m := Expr.snd (Expr.snd vArg)
  let i := Expr.fst ad; let hdr := Expr.fst (Expr.snd ad); let pub := Expr.snd (Expr.snd ad)
  let ctE := opSym ℓ Pt C encT .aes256CbcEnc
    (.pair (Expr.fst (Expr.fst mk)) (.pair (Expr.snd (Expr.fst mk)) m))
  let srkE : Expr (atomicFsOps ℓ Pt C encT) Γ₀ PK :=
    Expr.caseOpt (Expr.snd hdr) (pkLitExpr ℓ Pt C encT dummyKey)
      (opPtEncPk ℓ Pt C encT (.var .zero))
  let idsE : Expr (atomicFsOps ℓ Pt C encT) Γ₀ (.prod IdKey IdKey) :=
    Expr.ite (.eqN (.modK 2 (Expr.fst hdr)) (.nat 1))
      (.pair (idKeyLitExpr ℓ Pt C encT (idOf .A)) (idKeyLitExpr ℓ Pt C encT (idOf .B)))
      (.pair (idKeyLitExpr ℓ Pt C encT (idOf .B)) (idKeyLitExpr ℓ Pt C encT (idOf .A)))
  let pqClampE := opPure ℓ Pt C encT (.bytesTake 32) (.pair (.nat 96) (Expr.fst (Expr.snd pub)))
  let addrsClampE : Expr (atomicFsOps ℓ Pt C encT) Γ₀ (.opt (B 32)) :=
    Expr.caseOpt (Expr.snd (Expr.snd (Expr.snd pub))) .none
      (.some (opPure ℓ Pt C encT (.bytesTake 32) (.pair (.nat 128) (.var .zero))))
  let sHdrE := Expr.pair (opPure ℓ Pt C encT (.u8Lit currentVersion) .unit)
    (.pair srkE (.pair (opPure ℓ Pt C encT .u32OfNat (.sub i (.nat 1))) (Expr.fst pub)))
  have hSrk := K.liftE_srk_ok hWin hPtF hℓ hW P0 (Expr.snd hdr) rfl
    (fun _ _ _ => trivial) (fun _ _ _ => rfl)
  have hu32 := K.liftE_u32Sub1Pair_ok hWin hℓ hW P0 i (Expr.fst pub) rfl rfl
    (fun ρ _ hρ => by dsimp only [Γ₀] at ρ; cases ρ with | cons _ _ => exact ⟨trivial, trivial, hρ.1.2.1.1⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩)
  have hSHdr := (K.liftE_pair rfl (K.liftE_u8Ver_ok hWin hℓ hW P0) (K.liftE_pair rfl hSrk hu32)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  have hCt := K.liftE_aes256CbcEnc hWin hℓ hW
    (K.liftE_ret_zero (P := P0) (e := .pair (Expr.fst (Expr.fst mk)) (.pair (Expr.snd (Expr.fst mk)) m))
      rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩) (fun _ _ _ => trivial) (fun _ _ _ => rfl))
  have hRest : K.ok P0
      (K.liftE (.pair pqClampE
        (.pair addrsClampE (.pair (Expr.fst idsE) (.pair (Expr.snd idsE) (Expr.snd mk))))))
      (fun _ r => r.1.length ≤ 96 ∧ ∀ a ∈ r.2.1, a.length ≤ 128)
      (800 * ℓ + 2 ^ 25) :=
    K.liftE_ret_qFree_all rfl fun ρ hp _ => by
      dsimp only [Γ₀] at ρ
      match ρ with
      | .cons x .nil =>
        rcases x with ⟨mkv, ⟨iv, hdrv, pnv, pqv, saltv, addrs⟩, mv⟩
        have hSM : sessSendMaxSlot ℓ ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
          unfold sessSendMaxSlot sessQueryMaxSlot; omega
        have h96 : Fits w 96 := fits_of_lt_2pow64 hWin (by decide)
        have h128 : Fits w 128 := fits_of_lt_2pow64 hWin (by decide)
        have hp1 : 9 * pqv.length + 1 ≤ sessSendMaxSlot ℓ := hp.1
        have hpqLen : pqv.length ≤ 4 * ℓ + 140000 := by unfold sessSendMaxSlot at hp1; omega
        have hTpq := bytesTake32_op_ok hWin hℓ hW C encT 96 h96 pqv (hp1.trans hSM)
        have hIds := idsPairExpr_ok hWin hℓ hW idOf (Expr.fst hdr)
          (.cons (mkv, (iv, hdrv, pnv, pqv, saltv, addrs), mv) .nil) trivial rfl
        have hTpqW := hTpq.2.2
        have hIdsW : exprWork (fsSiteOpX ℓ Pt C encT w) idsE
            (.cons (mkv, (iv, hdrv, pnv, pqv, saltv, addrs), mv) .nil) ≤ 2 ^ 21 := hIds.2
        cases addrs with
        | none =>
          refine ⟨⟨⟨⟨h96, trivial⟩, hTpq.2.1, hTpq.1⟩, ⟨trivial, trivial⟩, hIds.1, hIds.1, trivial⟩,
            ⟨List.length_take_le 96 _, fun _ ha => nomatch ha⟩, ?_⟩
          change ((0 + 0) + fsSiteOpX ℓ Pt C encT w (.inl (.bytesTake 32)) (96, pqv)) +
            ((0 + 0) + (exprWork (fsSiteOpX ℓ Pt C encT w) idsE
                (.cons (mkv, (iv, hdrv, pnv, pqv, saltv, none), mv) .nil) +
              (exprWork (fsSiteOpX ℓ Pt C encT w) idsE
                (.cons (mkv, (iv, hdrv, pnv, pqv, saltv, none), mv) .nil) + 0))) ≤ 800 * ℓ + 2 ^ 25
          omega
        | some ad' =>
          have hadB : 9 * ad'.length + 1 ≤ sessSendMaxSlot ℓ := hp.2 ad' rfl
          have hadLen : ad'.length ≤ 4 * ℓ + 140000 := by unfold sessSendMaxSlot at hadB; omega
          have hTad := bytesTake32_op_ok hWin hℓ hW C encT 128 h128 ad' (hadB.trans hSM)
          have hTadW := hTad.2.2
          refine ⟨⟨⟨⟨h96, trivial⟩, hTpq.2.1, hTpq.1⟩, ⟨trivial, ⟨⟨h128, trivial⟩, hTad.2.1, hTad.1⟩⟩,
              hIds.1, hIds.1, trivial⟩,
            ⟨List.length_take_le 96 _, fun a ha => by
              have := Option.some.inj ha; subst this; exact List.length_take_le 128 ad'⟩, ?_⟩
          change ((0 + 0) + fsSiteOpX ℓ Pt C encT w (.inl (.bytesTake 32)) (96, pqv)) +
            ((0 + ((0 + 0) + fsSiteOpX ℓ Pt C encT w (.inl (.bytesTake 32)) (128, ad'))) +
              (exprWork (fsSiteOpX ℓ Pt C encT w) idsE
                (.cons (mkv, (iv, hdrv, pnv, pqv, saltv, some ad'), mv) .nil) +
              (exprWork (fsSiteOpX ℓ Pt C encT w) idsE
                (.cons (mkv, (iv, hdrv, pnv, pqv, saltv, some ad'), mv) .nil) + 0))) ≤ 800 * ℓ + 2 ^ 25
          omega
  have hEncIn : K.ok P0
      (K.liftE (.pair sHdrE (.pair ctE
        (.pair pqClampE (.pair addrsClampE (.pair (Expr.fst idsE)
          (.pair (Expr.snd idsE) (Expr.snd mk))))))))
      (fun _ x => 9 * x.2.1.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧ x.2.2.1.length ≤ 96 ∧
        ∀ a ∈ x.2.2.2.1, a.length ≤ 128) (3200 * ℓ + 2 ^ 26) :=
    (K.liftE_pair (by dsimp only [sHdrE, srkE, ctE, qFree, opPure, opPtEncPk, pkLitExpr, opSym]; rfl)
      hSHdr (K.liftE_pair (by dsimp only [ctE, qFree, opSym]; rfl) hCt hRest)).conseq
      (fun _ h => h) (fun _ _ _ h => ⟨h.2.1, h.2.2.1, h.2.2.2⟩) (by omega)
  have hRaw := K.liftE_signalMsgEncode hWin hℓ hW hEncIn
  let nE : Expr (atomicFsOps ℓ Pt C encT) Γ₁ .nat :=
    .sub (opPure ℓ Pt C encT (.bytesLen 32) (.var .zero)) (.nat 8)
  let serE : Expr (atomicFsOps ℓ Pt C encT) Γ₁ (B 32) :=
    opPure ℓ Pt C encT (.bytesTake 32) (.pair nE (.var .zero))
  let tagE : Expr (atomicFsOps ℓ Pt C encT) Γ₁ U64 :=
    opPure ℓ Pt C encT .bytesToU64Le
      (opPure ℓ Pt C encT (.bytesTakeK 32 8)
        (opPure ℓ Pt C encT (.bytesDrop 32) (.pair nE (.var .zero))))
  let postE : Expr (atomicFsOps ℓ Pt C encT) Γ₁ wireSaltCtT :=
    .pair (.pair serE tagE) (saltOfSlotAdExpr ℓ Pt C encT (.fst (.snd (.var (.succ .zero)))))
  have hPost : K.ok
      (fun ρ' : Env Γ₁ => P0 (envTl ρ') ∧ 9 * (envHd ρ').length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (K.liftE postE) (fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c) (1200 * ℓ + 2 ^ 24) :=
    K.liftE_ret_qFree_all rfl fun ρ' hp _ => by
      dsimp only [Γ₁, Γ₀] at ρ'
      match ρ' with
      | .cons raw (.cons _ .nil) =>
        have hraw : 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16 := hp.2
        have hrawH := cbc_len_le_headroom (n := n) _ hraw
        have hLen := bytesLen32_op_ok hWin hℓ hW C encT raw hrawH
        have hSub : Fits w (raw.length - 8) := lt_of_le_of_lt (Nat.sub_le _ _) hLen.2.1
        have h8 : Fits w 8 := fits_of_lt_2pow64 hWin (by decide)
        have hTk := bytesTake32_op_ok hWin hℓ hW C encT (raw.length - 8) hSub raw hrawH
        have hDr := bytesDrop32_op_ok hWin hℓ hW C encT (raw.length - 8) hSub raw hrawH
        have hDrLen : (raw.drop (raw.length - 8)).length ≤ raw.length := by
          rw [List.length_drop]; exact Nat.sub_le _ _
        have hTkK := bytesTakeK8_op_ok hWin hℓ hW C encT (raw.drop (raw.length - 8)) (by omega)
        have hU64 := bytesToU64Le_op_ok hWin hℓ hW C encT ((raw.drop (raw.length - 8)).take 8)
          (List.length_take_le 8 _)
        have ht := List.length_take_le (raw.length - 8) raw
        have h1 := hLen.2.2; have h2 := hTk.2.2; have h3 := hDr.2.2
        have h4 := hTkK.2.2; have h5 := hU64.2
        refine ⟨⟨⟨⟨⟨⟨⟨trivial, hLen.2.1, hLen.1⟩, h8⟩, trivial⟩, hTk.2.1, hTk.1⟩,
            ⟨⟨⟨⟨⟨⟨trivial, hLen.2.1, hLen.1⟩, h8⟩, trivial⟩, hDr.2.1, hDr.1⟩,
              hTkK.2.1, hTkK.1⟩, valFitsW_u64 hWin _, hU64.1⟩⟩, trivial⟩,
          by change 9 * (raw.take (raw.length - 8)).length + 1 ≤ 24 * ℓ + 2 ^ 16; omega, ?_⟩
        dsimp only [postE, serE, tagE, nE, saltOfSlotAdExpr, opPure, exprWork, Expr.eval,
          Env.get, AtomicPureOp.eval, Fs2LiftKit.siteD]
        change (((0 + fsSiteOpX ℓ Pt C encT w (.inl (.bytesLen 32)) raw + 0 + 0) +
              fsSiteOpX ℓ Pt C encT w (.inl (.bytesTake 32)) (raw.length - 8, raw)) +
            ((((0 + fsSiteOpX ℓ Pt C encT w (.inl (.bytesLen 32)) raw + 0 + 0) +
              fsSiteOpX ℓ Pt C encT w (.inl (.bytesDrop 32)) (raw.length - 8, raw)) +
              fsSiteOpX ℓ Pt C encT w (.inl (.bytesTakeK 32 8)) (raw.drop (raw.length - 8))) +
              fsSiteOpX ℓ Pt C encT w (.inl .bytesToU64Le)
                ((raw.drop (raw.length - 8)).take 8))) + 0 ≤
            1200 * ℓ + 2 ^ 24
        omega
  dsimp only [aeadKEncExpr]
  rw [K.liftE_letE_eq _ _ (by dsimp only [qFree, opSym]; rfl)]
  exact (SessOK.bind (Qb := fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c) hRaw hPost).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

include hWin hPtF hℓ hW in
theorem liftE_aeadREncExpr_ok_tight (idOf : Party → IdentityKey) :
    K.ok
      (fun ρ : Env [.prod BV256 (.prod slotAdT PlainT)] =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).2.1)
      (K.liftE (aeadREncExpr ℓ Pt C encT idOf))
      (fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c)
      (20000 * ℓ + 2 ^ 28) :=
  (K.liftE_deriveMsgKeys_wrap hWin hℓ hW (P0 := fun p => SlotAdBound (sessSendMaxSlot ℓ) p.1)
    (aeadKEncExpr ℓ Pt C encT idOf) rfl
    (K.liftE_aeadKEncExpr_ok_tight hWin hPtF hℓ hW idOf)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

include hWin hPtF hℓ hW in
theorem liftE_aeadREncExpr_ok (idOf : Party → IdentityKey) :
    K.ok
      (fun ρ : Env [.prod BV256 (.prod slotAdT PlainT)] =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).2.1)
      (K.liftE (aeadREncExpr ℓ Pt C encT idOf))
      (fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c)
      (20000 * ℓ + 2 ^ 29) :=
  (K.liftE_aeadREncExpr_ok_tight hWin hPtF hℓ hW idOf).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private abbrev aeadKDecArgT (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] : Ty (atomicSig ℓ Pt) :=
  .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)

private def aeadKDecP0 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (cap : ℕ)
    (ρ : Env [aeadKDecArgT ℓ Pt]) : Prop :=
  SlotAdBound cap (envHd ρ).2.1 ∧ WireSaltCtBound cap (envHd ρ).2.2

private def aeadKDecQa {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (ρ : Env [aeadKDecArgT ℓ Pt]) (p : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  p.2.1.length ≤ (envHd ρ).2.2.1.1.length + 8 ∧
  p.2.2.1.length ≤ (envHd ρ).2.2.1.1.length + 8 ∧
  ∀ ad ∈ p.2.2.2, ad.length ≤ (envHd ρ).2.2.1.1.length + 8

private def aeadKDecP1 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (cap : ℕ)
    (ρ' : Env (signalParsedT :: [aeadKDecArgT ℓ Pt])) : Prop :=
  aeadKDecP0 cap (envTl ρ') ∧ aeadKDecQa (envTl ρ') (envHd ρ')

private abbrev aeadKDecIdsE (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Expr (atomicFsOps ℓ Pt C encT) (signalParsedT :: [aeadKDecArgT ℓ Pt]) (.prod IdKey IdKey) :=
  let ad1 : Expr (atomicFsOps ℓ Pt C encT) (signalParsedT :: [aeadKDecArgT ℓ Pt]) slotAdT :=
    .fst (.snd (.var (.succ .zero)))
  let hdr1 := Expr.fst (Expr.snd ad1)
  Expr.ite (.eqN (.modK 2 (Expr.fst hdr1)) (.nat 1))
    (.pair (idKeyLitExpr ℓ Pt C encT (idOf .A)) (idKeyLitExpr ℓ Pt C encT (idOf .B)))
    (.pair (idKeyLitExpr ℓ Pt C encT (idOf .B)) (idKeyLitExpr ℓ Pt C encT (idOf .A)))

include hWin hℓ hW in
private theorem aeadKDec_parse_ok (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    K.ok (aeadKDecP0 cap)
      (K.liftE (opPure ℓ Pt C encT .signalMsgParse
        (opPure ℓ Pt C encT .bytesAppend8
          (.pair (.fst (.fst (.snd (.snd (.var .zero)))))
            (opPure ℓ Pt C encT (.bytesLit 8 (List.replicate 8 0#8)) .unit)))))
      (fun ρ op => ∀ p, op = some p → aeadKDecQa ρ p)
      (30 * cap + 44 * ℓ + 2 ^ 20) :=
  K.liftE_ret_qFree_all rfl fun ρ hp _ => by
    match ρ with
    | .cons x .nil =>
      have hserC : 9 * x.2.2.1.1.length + 1 ≤ cap := hp.2
      have hL := bytesLit8_zero_op_ok hWin hℓ hW C encT
      have hA := bytesAppend8_op_ok hWin hℓ hW C encT x.2.2.1.1
        (List.replicate 8 0#8) List.length_replicate (hserC.trans hcap)
      have hAppLen : (x.2.2.1.1 ++ List.replicate 8 0#8).length = x.2.2.1.1.length + 8 := by
        rw [List.length_append, List.length_replicate]
      have hP := signalMsgParse_op_ok hWin hℓ hW C encT
        (x.2.2.1.1 ++ List.replicate 8 0#8) (by rw [hAppLen]; omega)
      have hTake : (List.replicate 8 (0#8 : BitVec 8)).take 8 = List.replicate 8 0#8 :=
        List.take_of_length_le (by rw [List.length_replicate])
      have hLw := hL.2.2; have hAw := hA.2.2; have hPw := hP.2.2.2; rw [hAppLen] at hPw
      refine ⟨⟨⟨⟨trivial, ⟨trivial, hL.2.1, hL.1⟩⟩, hA.2.1, hA.1⟩, ?_, ?_⟩, ?_, ?_⟩
      · change ValFitsW w (aEnc ℓ Pt) (.opt signalParsedT)
          (AtomicPureOp.signalMsgParse.eval ℓ Pt (x.2.2.1.1 ++ (List.replicate 8 0#8).take 8))
        rw [hTake]; exact hP.2.1
      · change Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .signalMsgParse
          (x.2.2.1.1 ++ (List.replicate 8 0#8).take 8) + 1))
        rw [hTake]; exact hP.1
      · intro p hpeq
        have hres := hP.2.2.1 p (by rw [← hTake]; exact hpeq)
        rw [hAppLen] at hres; exact hres
      · change ((0 + (0 + fsSiteOpX ℓ Pt C encT w (.inl (.bytesLit 8 (List.replicate 8 0#8))) ())) +
          fsSiteOpX ℓ Pt C encT w (.inl .bytesAppend8) (x.2.2.1.1, List.replicate 8 0#8)) +
          fsSiteOpX ℓ Pt C encT w (.inl .signalMsgParse)
            (x.2.2.1.1 ++ (List.replicate 8 0#8).take 8) ≤ 30 * cap + 44 * ℓ + 2 ^ 20
        rw [hTake]; omega

include hWin hℓ hW in
private theorem aeadKDec_macArg_ok (idOf : Party → IdentityKey) (cap : ℕ)
    (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    let vP : Expr (atomicFsOps ℓ Pt C encT) (signalParsedT :: [aeadKDecArgT ℓ Pt]) signalParsedT :=
      .var .zero
    let vArg1 : Expr (atomicFsOps ℓ Pt C encT) (signalParsedT :: [aeadKDecArgT ℓ Pt])
      (aeadKDecArgT ℓ Pt) := .var (.succ .zero)
    let mk1 := Expr.fst vArg1
    let w1 := Expr.fst (Expr.snd (Expr.snd vArg1))
    let idsE := aeadKDecIdsE ℓ Pt C encT idOf
    let fullWireE := opPure ℓ Pt C encT .bytesAppend8
      (.pair (Expr.fst w1) (opPure ℓ Pt C encT .u64LeBytes (Expr.snd w1)))
    K.ok (aeadKDecP1 cap)
      (K.liftE (.pair fullWireE (.pair (Expr.snd (Expr.snd (Expr.snd vP)))
        (.pair (Expr.fst idsE) (.pair (Expr.snd idsE) (Expr.snd mk1))))))
      (fun _ x => x.1.length ≤ cap / 9 + 8 ∧ ∀ ad ∈ x.2.1, ad.length ≤ cap / 9 + 8)
      (10 * cap + 2 ^ 23) :=
  K.liftE_ret_qFree_all rfl fun ρ' hp _ => by
    match ρ' with
    | .cons p (.cons x .nil) =>
      have hserC : 9 * x.2.2.1.1.length + 1 ≤ cap := hp.1.2
      have hU := u64LeBytes_op_ok hWin hℓ hW C encT x.2.2.1.2
      have hlen8 : (AtomicPureOp.u64LeBytes.eval ℓ Pt x.2.2.1.2).length = 8 :=
        toLEBytes8_length x.2.2.1.2
      have hA := bytesAppend8_op_ok hWin hℓ hW C encT x.2.2.1.1 _ hlen8 (hserC.trans hcap)
      let ad1 : Expr (atomicFsOps ℓ Pt C encT) (signalParsedT :: [aeadKDecArgT ℓ Pt]) slotAdT :=
        .fst (.snd (.var (.succ .zero)))
      have hIds := idsPairExpr_ok hWin hℓ hW idOf (Expr.fst (Expr.fst (Expr.snd ad1)))
        (.cons p (.cons x .nil)) (by dsimp only [exprFitsW]; trivial) rfl
      have hUw := hU.2.2; have hAw := hA.2.2
      have hIw : exprWork (fsSiteOpX ℓ Pt C encT w) (aeadKDecIdsE ℓ Pt C encT idOf)
          (.cons p (.cons x .nil)) ≤ 2 ^ 21 := hIds.2
      refine ⟨⟨⟨⟨trivial, ⟨trivial, hU.2.1, hU.1⟩⟩, hA.2.1, hA.1⟩, trivial, hIds.1, hIds.1, trivial⟩,
        ⟨by change (x.2.2.1.1 ++ (AtomicPureOp.u64LeBytes.eval ℓ Pt x.2.2.1.2).take 8).length ≤ _
            rw [List.length_append, List.take_of_length_le hlen8.le, hlen8]; omega,
          fun ad had => by have hAd : ad.length ≤ x.2.2.1.1.length + 8 := hp.2.2.2 ad had; omega⟩, ?_⟩
      change ((0 + (0 + fsSiteOpX ℓ Pt C encT w (.inl .u64LeBytes) x.2.2.1.2)) +
        fsSiteOpX ℓ Pt C encT w (.inl .bytesAppend8)
          (x.2.2.1.1, AtomicPureOp.u64LeBytes.eval ℓ Pt x.2.2.1.2)) +
        (0 + (exprWork (fsSiteOpX ℓ Pt C encT w) (aeadKDecIdsE ℓ Pt C encT idOf) (.cons p (.cons x .nil)) +
          (exprWork (fsSiteOpX ℓ Pt C encT w) (aeadKDecIdsE ℓ Pt C encT idOf) (.cons p (.cons x .nil)) + 0))) ≤
        10 * cap + 2 ^ 23
      omega

include hWin hPtF hℓ hW in
private theorem aeadKDec_hdrOk_ok (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    let vP : Expr (atomicFsOps ℓ Pt C encT) (signalParsedT :: [aeadKDecArgT ℓ Pt]) signalParsedT :=
      .var .zero
    let ad1 : Expr (atomicFsOps ℓ Pt C encT) (signalParsedT :: [aeadKDecArgT ℓ Pt]) slotAdT :=
      .fst (.snd (.var (.succ .zero)))
    K.ok (aeadKDecP1 cap)
      (K.liftE (eqWireSignalHdrExpr ℓ Pt C encT
        (.pair (Expr.fst vP) (Expr.snd (Expr.snd vP))) (lHeaderExpr ℓ Pt C encT ad1)))
      (fun _ _ => True) (0 + (0 + 2 ^ 21) + (5 * cap + 2 ^ 21)) := by
  intro vP ad1
  have hLHdr := K.liftE_lHeaderExpr_ok hWin hPtF hℓ hW
    (P := aeadKDecP1 cap) ad1 rfl (fun _ _ _ => ⟨trivial, le_refl 0⟩)
  have hqLHdr : qFree K.tbl (lHeaderExpr ℓ Pt C encT ad1) = false := rfl
  have hHdrPair : K.ok (aeadKDecP1 cap)
      (K.liftE (.pair (.pair (Expr.fst vP) (Expr.snd (Expr.snd vP)))
        (lHeaderExpr ℓ Pt C encT ad1)))
      (fun ρ' xy =>
        xy.1.2.1 = (envHd ρ').2.2.1 ∧ xy.1.2.2 = (envHd ρ').2.2.2 ∧
        xy.2.2.1 = (envHd (envTl ρ')).2.1.2.2.2.1 ∧
        xy.2.2.2 = (envHd (envTl ρ')).2.1.2.2.2.2.2)
      (0 + (0 + 2 ^ 21)) :=
    (K.liftE_pair (by dsimp only [qFree]; rw [hqLHdr]; simp)
      (K.liftE_ret_zero (e := .pair (Expr.fst vP) (Expr.snd (Expr.snd vP)))
        (Q := fun ρ' h => h.2.1 = (envHd ρ').2.2.1 ∧ h.2.2 = (envHd ρ').2.2.2)
        rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ' _ _ => by cases ρ' with | cons _ _ => exact ⟨rfl, rfl⟩) (fun _ _ _ => rfl))
      hLHdr).conseq (fun _ h => h)
      (fun ρ' _ _ h => by
        cases ρ' with | cons _ ρ0 => cases ρ0 with | cons _ _ =>
          exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩) le_rfl
  dsimp only [eqWireSignalHdrExpr]
  rw [K.liftE_letE_eq _ _ (by dsimp only [qFree]; rw [hqLHdr]; simp)]
  let Γ₂ : List (Ty (atomicSig ℓ Pt)) :=
    .prod wireSignalHdrT wireSignalHdrT :: signalParsedT :: [aeadKDecArgT ℓ Pt]
  let hx0 : Expr (atomicFsOps ℓ Pt C encT) Γ₂ wireSignalHdrT := .fst (.var .zero)
  let hy0 : Expr (atomicFsOps ℓ Pt C encT) Γ₂ wireSignalHdrT := .snd (.var .zero)
  refine SessOK.bind (Qb := fun _ _ => True) hHdrPair
    (K.liftE_ret_qFree_all rfl fun ρ'' hp _ => by
      match ρ'' with
      | .cons xy (.cons p (.cons x .nil)) =>
        change ((SlotAdBound cap x.2.1 ∧ 9 * x.2.2.1.1.length + 1 ≤ cap) ∧
          (p.2.1.length ≤ x.2.2.1.1.length + 8 ∧ p.2.2.1.length ≤ x.2.2.1.1.length + 8 ∧
            ∀ ad ∈ p.2.2.2, ad.length ≤ x.2.2.1.1.length + 8)) ∧
          xy.1.2.1 = p.2.2.1 ∧ xy.1.2.2 = p.2.2.2 ∧
          xy.2.2.1 = x.2.1.2.2.2.1 ∧ xy.2.2.2 = x.2.1.2.2.2.2.2 at hp
        have hserC : 9 * x.2.2.1.1.length + 1 ≤ cap := hp.1.1.2
        have hok := eqWireSignalHdrExpr_ok hWin hℓ hW C encT hx0 hy0
          (.cons xy (.cons p (.cons x .nil))) (cap / 9 + 8) trivial trivial
          (by change 9 * xy.1.2.1.length + 1 ≤ _; have := hp.1.2.2.1; rw [hp.2.1]; omega)
          (by change 9 * xy.2.2.1.length + 1 ≤ _; have := hp.1.1.1.1; rw [hp.2.2.2.1]; omega)
          (fun a ha => by
            change a ∈ xy.1.2.2 at ha; rw [hp.2.2.1] at ha; have := hp.1.2.2.2 a ha; omega)
          (fun b hb => by
            change b ∈ xy.2.2.2 at hb; rw [hp.2.2.2.2] at hb; have := hp.1.1.1.2 b hb; omega)
          (by change min xy.1.2.1.length xy.2.2.1.length ≤ _
              have := hp.1.2.2.1; rw [hp.2.1]; exact (Nat.min_le_left _ _).trans (by omega))
          (fun a ha _ _ => by
            change a ∈ xy.1.2.2 at ha; rw [hp.2.2.1] at ha; have := hp.1.2.2.2 a ha
            exact (Nat.min_le_left _ _).trans (by omega))
        have h2 := hok.2
        have hdiv9 := Nat.mul_div_le cap 9
        refine ⟨hok.1.2, trivial, ?_⟩
        have hsame : exprWork (fsSiteOpX ℓ Pt C encT w)
            (.and (opPure ℓ Pt C encT .u8Eq (.pair (.fst (.fst hx0)) (.fst (.fst hy0))))
              (.and (opPure ℓ Pt C encT .pkEq
                  (.pair (.fst (.snd (.fst hx0))) (.fst (.snd (.fst hy0)))))
                (.and (opPure ℓ Pt C encT .u32Eq
                    (.pair (.fst (.snd (.snd (.fst hx0)))) (.fst (.snd (.snd (.fst hy0))))))
                  (.and (opPure ℓ Pt C encT .u32Eq
                      (.pair (.snd (.snd (.snd (.fst hx0)))) (.snd (.snd (.snd (.fst hy0))))))
                    (.and (opPure ℓ Pt C encT (.bytesEq 32 32)
                        (.pair (.fst (.snd hx0)) (.fst (.snd hy0))))
                      (optBytesEqExpr ℓ Pt C encT (.snd (.snd hx0)) (.snd (.snd hy0))))))))
            (.cons xy (.cons p (.cons x .nil))) ≤
            exprWork (fsSiteOpX ℓ Pt C encT w) (eqWireSignalHdrExpr ℓ Pt C encT hx0 hy0)
              (.cons xy (.cons p (.cons x .nil))) := by
          change _ ≤ (0 + 0) + _; rw [Nat.zero_add]; exact le_rfl
        have hwx : exprWork (fsSiteOpX ℓ Pt C encT w) hx0 (.cons xy (.cons p (.cons x .nil))) = 0 := rfl
        have hwy : exprWork (fsSiteOpX ℓ Pt C encT w) hy0 (.cons xy (.cons p (.cons x .nil))) = 0 := rfl
        rw [hwx, hwy] at h2
        exact (hsame.trans h2).trans (by omega))

include hWin hPtF hℓ hW in
theorem liftE_aeadKDecExpr_ok_tight (idOf : Party → IdentityKey) (cap : ℕ)
    (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    K.ok
      (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
        SlotAdBound cap (envHd ρ).2.1 ∧ WireSaltCtBound cap (envHd ρ).2.2)
      (K.liftE (aeadKDecExpr ℓ Pt C encT idOf))
      (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 26) := by
  let vP : Expr (atomicFsOps ℓ Pt C encT) (signalParsedT :: [aeadKDecArgT ℓ Pt]) signalParsedT :=
    .var .zero
  let vArg1 : Expr (atomicFsOps ℓ Pt C encT) (signalParsedT :: [aeadKDecArgT ℓ Pt])
    (aeadKDecArgT ℓ Pt) := .var (.succ .zero)
  let mk1 := Expr.fst vArg1; let ad1 := Expr.fst (Expr.snd vArg1)
  let w1 := Expr.fst (Expr.snd (Expr.snd vArg1)); let idsE := aeadKDecIdsE ℓ Pt C encT idOf
  let fullWireE := opPure ℓ Pt C encT .bytesAppend8
    (.pair (Expr.fst w1) (opPure ℓ Pt C encT .u64LeBytes (Expr.snd w1)))
  let macOkE := opSym ℓ Pt C encT .signalMsgVerifyMac
    (.pair fullWireE (.pair (Expr.snd (Expr.snd (Expr.snd vP)))
      (.pair (Expr.fst idsE) (.pair (Expr.snd idsE) (Expr.snd mk1)))))
  let hdrOkE := eqWireSignalHdrExpr ℓ Pt C encT
    (.pair (Expr.fst vP) (Expr.snd (Expr.snd vP))) (lHeaderExpr ℓ Pt C encT ad1)
  let decE := opSym ℓ Pt C encT .aes256CbcDec
    (.pair (Expr.fst (Expr.fst mk1)) (.pair (Expr.snd (Expr.fst mk1)) (Expr.fst (Expr.snd vP))))
  have hCond := K.liftE_and (by dsimp only [macOkE, qFree, opSym]; rfl)
    (K.liftE_signalMsgVerifyMac_tight (K.aeadKDec_macArg_ok hWin hℓ hW idOf cap hcap))
    (K.aeadKDec_hdrOk_ok hWin hPtF hℓ hW cap hcap)
  have hDec := K.liftE_aes256CbcDec_tight hWin hℓ (Lc := cap / 9 + 8) (P := aeadKDecP1 cap)
    (a := .pair (Expr.fst (Expr.fst mk1))
      (.pair (Expr.snd (Expr.fst mk1)) (Expr.fst (Expr.snd vP))))
    (K.liftE_ret_zero rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩)
      (fun ρ' hp _ => by
        match ρ' with
        | .cons p (.cons x .nil) =>
          have h1 : 9 * x.2.2.1.1.length + 1 ≤ cap := hp.1.2
          have h2 : p.2.1.length ≤ x.2.2.1.1.length + 8 := hp.2.1
          change p.2.1.length ≤ cap / 9 + 8; omega)
      (fun _ _ _ => rfl))
  have hSome : K.ok (aeadKDecP1 cap) (K.liftE (.ite (.and macOkE hdrOkE) decE .none))
      (fun _ _ => True)
      ((((10 * cap + 2 ^ 23) + (880 * ((cap / 9 + 8) + (cap / 9 + 8)) + 2 ^ 21)) +
          (0 + (0 + 2 ^ 21) + (5 * cap + 2 ^ 21))) +
        max (0 + (880 * (cap / 9 + 8) + 700 * ℓ + 2 ^ 21)) 0) := by
    rw [K.liftE_ite_eq _ _ _ (by dsimp only [macOkE, qFree, opSym]; rfl)]
    exact (SessOK.bind (Qb := fun _ _ => True) hCond
      (sessOK_ite_max (b := (Expr.var .zero : Expr _ (.bool :: signalParsedT :: [aeadKDecArgT ℓ Pt]) .bool))
        (Bb := 0) (fun _ _ _ => ⟨trivial, le_refl 0⟩)
        ((sessOK_wk1 hDec).conseq (fun _ h => h.1.1) (fun _ _ _ _ => trivial) le_rfl)
        (SessOK.ret _ _ (e := (.none : Expr _ (.bool :: signalParsedT :: [aeadKDecArgT ℓ Pt]) (.opt PlainT)))
          (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  dsimp only [aeadKDecExpr]
  have hqOuter : qFree K.tbl
      (Expr.caseOpt (opPure ℓ Pt C encT .signalMsgParse
        (opPure ℓ Pt C encT .bytesAppend8
          (.pair (.fst (.fst (.snd (.snd (.var .zero)))))
            (opPure ℓ Pt C encT (.bytesLit 8 (List.replicate 8 0#8)) .unit))))
        .none (.ite (.and macOkE hdrOkE) decE .none)) = false := by
    have h : ∀ (a b c d e f : Bool), c = false → ((a && b) && (((c && d) && e) && f)) = false := by
      intro _ _ c _ _ _ hc; subst hc; simp
    exact h _ _ _ _ _ _ rfl
  have hdiv9 := Nat.mul_div_le cap 9
  exact (K.liftE_caseOpt (Qa := aeadKDecQa) (Q := fun _ _ => True) hqOuter
    (K.aeadKDec_parse_ok hWin hℓ hW cap hcap)
    (K.liftE_ret_zero rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => rfl))
    hSome).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

include hWin hPtF hℓ hW in
theorem liftE_aeadKDecExpr_ok (idOf : Party → IdentityKey) (cap : ℕ)
    (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    K.ok
      (fun ρ : Env [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] =>
        SlotAdBound cap (envHd ρ).2.1 ∧ WireSaltCtBound cap (envHd ρ).2.2)
      (K.liftE (aeadKDecExpr ℓ Pt C encT idOf))
      (fun _ _ => True) (350 * cap + 2000 * ℓ + 2 ^ 26) :=
  (K.liftE_aeadKDecExpr_ok_tight hWin hPtF hℓ hW idOf cap hcap).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

include hWin hPtF hℓ hW in
theorem liftE_aeadRDecExpr_ok_tight (idOf : Party → IdentityKey) (cap : ℕ)
    (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    K.ok
      (fun ρ : Env [.prod BV256 (.prod slotAdT wireSaltCtT)] =>
        SlotAdBound cap (envHd ρ).2.1 ∧ WireSaltCtBound cap (envHd ρ).2.2)
      (K.liftE (aeadRDecExpr ℓ Pt C encT idOf))
      (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 27) := by
  let argT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod slotAdT wireSaltCtT)
  let P0 : Env [argT] → Prop := fun ρ =>
    SlotAdBound cap (envHd ρ).2.1 ∧ WireSaltCtBound cap (envHd ρ).2.2
  have hCond : K.ok P0
      (K.liftE (opPure ℓ Pt C encT .bv256Eq
        (.pair (.snd (.snd (.snd (.var .zero))))
          (saltOfSlotAdExpr ℓ Pt C encT (.fst (.snd (.var .zero)))))))
      (fun _ _ => True) (2 ^ 16) :=
    K.liftE_ret_qFree_all rfl fun ρ _ _ => by
      match ρ with
      | .cons x .nil =>
        have h := bv256Eq_op_ok hWin hℓ hW C encT x.2.2.2 x.2.1.2.2.2.2.1
        exact ⟨⟨⟨trivial, trivial⟩, trivial, h.1⟩, trivial,
          by change (0 + 0) + fsSiteOpX ℓ Pt C encT w (.inl .bv256Eq)
              (x.2.2.2, x.2.1.2.2.2.2.1) ≤ 2 ^ 16; have := h.2; omega⟩
  have hqKDec : qFree K.tbl (aeadKDecExpr ℓ Pt C encT idOf) = false := by
    have h : ∀ (a b c d e f : Bool), c = false → ((a && b) && (((c && d) && e) && f)) = false := by
      intro _ _ c _ _ _ hc; subst hc; simp
    exact h _ _ _ _ _ _ rfl
  have hTrue := K.liftE_deriveMsgKeys_wrap hWin hℓ hW
    (P0 := fun p => SlotAdBound cap p.1 ∧ WireSaltCtBound cap p.2)
    (aeadKDecExpr ℓ Pt C encT idOf) hqKDec
    (K.liftE_aeadKDecExpr_ok_tight hWin hPtF hℓ hW idOf cap hcap)
  have hqRDec : qFree K.tbl (aeadRDecExpr ℓ Pt C encT idOf) = false := by
    have h : ∀ (a b c d : Bool), b = false → ((a && (b && c)) && d) = false := by
      intro _ b _ _ hb; subst hb; simp
    exact h _ _ _ _ rfl
  dsimp only [aeadRDecExpr]
  rw [K.liftE_ite_eq _ _ _ hqRDec]
  exact (SessOK.bind (Qb := fun _ _ => True) hCond
    (sessOK_ite_max (b := (Expr.var .zero : Expr _ (.bool :: [argT]) .bool))
      (Bb := 0) (fun _ _ _ => ⟨trivial, le_refl 0⟩)
      ((sessOK_wk1 hTrue).conseq (fun _ h => h.1.1) (fun _ _ _ _ => trivial) le_rfl)
      (SessOK.ret _ _ (e := (.none : Expr _ (.bool :: [argT]) (.opt PlainT)))
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

include hWin hPtF hℓ hW in
theorem liftE_aeadRDecExpr_ok (idOf : Party → IdentityKey) (cap : ℕ)
    (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    K.ok
      (fun ρ : Env [.prod BV256 (.prod slotAdT wireSaltCtT)] =>
        SlotAdBound cap (envHd ρ).2.1 ∧ WireSaltCtBound cap (envHd ρ).2.2)
      (K.liftE (aeadRDecExpr ℓ Pt C encT idOf))
      (fun _ _ => True) (350 * cap + 2000 * ℓ + 2 ^ 27) :=
  (K.liftE_aeadRDecExpr_ok_tight hWin hPtF hℓ hW idOf cap hcap).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

include hWin hℓ hW in
theorem liftE_signalEncodeSerOnlyExpr_ok :
    K.ok
      (fun ρ : Env [.prod wireSignalHdrT (B 32)] =>
        (9 * (envHd ρ).1.2.1.length + 1 ≤ sessSendMaxSlot ℓ ∧
          ∀ ad ∈ (envHd ρ).1.2.2, 9 * ad.length + 1 ≤ sessSendMaxSlot ℓ) ∧
        9 * (envHd ρ).2.length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (K.liftE (signalEncodeSerOnlyExpr ℓ Pt C encT))
      (fun _ ser => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (6000 * ℓ + 2 ^ 27) := by
  let argT : Ty (atomicSig ℓ Pt) := .prod wireSignalHdrT (B 32)
  let P0 : Env [argT] → Prop := fun ρ =>
    (9 * (envHd ρ).1.2.1.length + 1 ≤ sessSendMaxSlot ℓ ∧
      ∀ ad ∈ (envHd ρ).1.2.2, 9 * ad.length + 1 ≤ sessSendMaxSlot ℓ) ∧
    9 * (envHd ρ).2.length + 1 ≤ 24 * ℓ + 2 ^ 16
  let hdr := Expr.fst (.var .zero : Expr (atomicFsOps ℓ Pt C encT) [argT] argT)
  let ctBody := Expr.snd (.var .zero : Expr (atomicFsOps ℓ Pt C encT) [argT] argT)
  let pq96 := opPure ℓ Pt C encT (.bytesTake 32) (.pair (.nat 96) (Expr.fst (Expr.snd hdr)))
  let addrs128 : Expr (atomicFsOps ℓ Pt C encT) [argT] (.opt (B 32)) :=
    Expr.caseOpt (Expr.snd (Expr.snd hdr)) .none
      (.some (opPure ℓ Pt C encT (.bytesTake 32) (.pair (.nat 128) (.var .zero))))
  let dId : IdentityKey := ⟨dummyKey⟩
  let inE := Expr.pair (Expr.fst hdr) (.pair ctBody (.pair pq96 (.pair addrs128
    (.pair (idKeyLitExpr ℓ Pt C encT dId)
      (.pair (idKeyLitExpr ℓ Pt C encT dId) (opPure ℓ Pt C encT (.bv256Lit 0#256) .unit))))))
  have hIn : K.ok P0 (K.liftE inE)
      (fun _ x => 9 * x.2.1.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧ x.2.2.1.length ≤ 96 ∧
        ∀ ad ∈ x.2.2.2.1, ad.length ≤ 128) (800 * ℓ + 2 ^ 25) :=
    K.liftE_ret_qFree_all rfl fun ρ hp _ => by
      match ρ with
      | .cons x .nil =>
        rcases x with ⟨⟨sHdr, pqv, addrs⟩, ctv⟩
        have hSM : sessSendMaxSlot ℓ ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
          unfold sessSendMaxSlot sessQueryMaxSlot; omega
        have h96 : Fits w 96 := fits_of_lt_2pow64 hWin (by decide)
        have h128 : Fits w 128 := fits_of_lt_2pow64 hWin (by decide)
        have hp1 : 9 * pqv.length + 1 ≤ sessSendMaxSlot ℓ := hp.1.1
        have hpqLen : pqv.length ≤ 4 * ℓ + 140000 := by unfold sessSendMaxSlot at hp1; omega
        have hTpq := bytesTake32_op_ok hWin hℓ hW C encT 96 h96 pqv (hp1.trans hSM)
        have hId := idKeyLitExpr_ok hWin hℓ hW C encT dId
          (Env.cons (t := argT) ((sHdr, pqv, addrs), ctv) .nil)
        have hBv := bv256Lit_op_ok hWin hℓ hW C encT 0#256
        have hTpqW := hTpq.2.2; have hIdW := hId.2; have hBvW := hBv.2
        cases addrs with
        | none =>
          refine ⟨⟨trivial, trivial, ⟨⟨h96, trivial⟩, hTpq.2.1, hTpq.1⟩, ⟨trivial, trivial⟩,
              hId.1, hId.1, ⟨trivial, valFitsW_bv256 hWin 0#256, hBv.1⟩⟩,
            ⟨hp.2, List.length_take_le 96 pqv, fun _ ha => nomatch ha⟩, ?_⟩
          change 0 + (0 + (((0 + 0) + fsSiteOpX ℓ Pt C encT w (.inl (.bytesTake 32)) (96, pqv)) +
            ((0 + 0) + (exprWork (fsSiteOpX ℓ Pt C encT w) (idKeyLitExpr ℓ Pt C encT dId)
              (Env.cons (t := argT) ((sHdr, pqv, none), ctv) .nil) +
              (exprWork (fsSiteOpX ℓ Pt C encT w) (idKeyLitExpr ℓ Pt C encT dId)
                (Env.cons (t := argT) ((sHdr, pqv, none), ctv) .nil) +
                (0 + fsSiteOpX ℓ Pt C encT w (.inl (.bv256Lit 0#256)) ())))))) ≤ 800 * ℓ + 2 ^ 25
          omega
        | some ad' =>
          have hadB : 9 * ad'.length + 1 ≤ sessSendMaxSlot ℓ := hp.1.2 ad' rfl
          have hadLen : ad'.length ≤ 4 * ℓ + 140000 := by unfold sessSendMaxSlot at hadB; omega
          have hTad := bytesTake32_op_ok hWin hℓ hW C encT 128 h128 ad' (hadB.trans hSM)
          have hTadW := hTad.2.2
          refine ⟨⟨trivial, trivial, ⟨⟨h96, trivial⟩, hTpq.2.1, hTpq.1⟩,
              ⟨trivial, ⟨⟨h128, trivial⟩, hTad.2.1, hTad.1⟩⟩,
              hId.1, hId.1, ⟨trivial, valFitsW_bv256 hWin 0#256, hBv.1⟩⟩,
            ⟨hp.2, List.length_take_le 96 pqv, fun ad had => by
              have := Option.some.inj had; subst this; exact List.length_take_le 128 ad'⟩, ?_⟩
          change 0 + (0 + (((0 + 0) + fsSiteOpX ℓ Pt C encT w (.inl (.bytesTake 32)) (96, pqv)) +
            ((0 + ((0 + 0) + fsSiteOpX ℓ Pt C encT w (.inl (.bytesTake 32)) (128, ad'))) +
              (exprWork (fsSiteOpX ℓ Pt C encT w) (idKeyLitExpr ℓ Pt C encT dId)
                (Env.cons (t := argT) ((sHdr, pqv, some ad'), ctv) .nil) +
                (exprWork (fsSiteOpX ℓ Pt C encT w) (idKeyLitExpr ℓ Pt C encT dId)
                  (Env.cons (t := argT) ((sHdr, pqv, some ad'), ctv) .nil) +
                  (0 + fsSiteOpX ℓ Pt C encT w (.inl (.bv256Lit 0#256)) ())))))) ≤ 800 * ℓ + 2 ^ 25
          omega
  have hTake : K.ok
      (fun ρ' : Env (B 32 :: [argT]) => P0 (envTl ρ') ∧ 9 * (envHd ρ').length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (K.liftE (opPure ℓ Pt C encT (.bytesTake 32)
        (.pair (.sub (opPure ℓ Pt C encT (.bytesLen 32) (.var .zero)) (.nat 8)) (.var .zero))))
      (fun _ ser => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16) (500 * ℓ + 2 ^ 21) :=
    K.liftE_ret_qFree_all rfl fun ρ' hp _ => by
      match ρ' with
      | .cons raw _ =>
        have hraw : 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16 := hp.2
        have hrawH := cbc_len_le_headroom (n := n) _ hraw
        have hLen := bytesLen32_op_ok hWin hℓ hW C encT raw hrawH
        have hSub : Fits w (raw.length - 8) := lt_of_le_of_lt (Nat.sub_le _ _) hLen.2.1
        have hTk := bytesTake32_op_ok hWin hℓ hW C encT (raw.length - 8) hSub raw hrawH
        have ht : (raw.take (raw.length - 8)).length ≤ raw.length := by
          rw [List.length_take]; exact Nat.min_le_right _ _
        have h1 := hLen.2.2; have h2 := hTk.2.2
        refine ⟨⟨⟨⟨⟨trivial, hLen.2.1, hLen.1⟩, fits_of_lt_2pow64 hWin (by decide)⟩, trivial⟩,
            hTk.2.1, hTk.1⟩,
          by change 9 * (raw.take (raw.length - 8)).length + 1 ≤ _; omega, ?_⟩
        change (((0 + fsSiteOpX ℓ Pt C encT w (.inl (.bytesLen 32)) raw) + 0) + 0) +
          fsSiteOpX ℓ Pt C encT w (.inl (.bytesTake 32)) (raw.length - 8, raw) ≤
          500 * ℓ + 2 ^ 21
        omega
  dsimp only [signalEncodeSerOnlyExpr]
  rw [K.liftE_letE_eq _ _ (by dsimp only [qFree, opSym]; rfl)]
  exact (SessOK.bind (Qb := fun _ (ser : Bytes) => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
    (K.liftE_signalMsgEncode hWin hℓ hW hIn) hTake).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-! ### Samplers & `sampleIdealComp` (`SessOK` + `CompXBSum`) -/

private theorem liftC_sampleUnif_ok {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop)
    (tag : UniformSamplerTag AtomicBaseUnif)
    (hfit : ∀ y, ValFitsW w (aEnc ℓ Pt) (K.I₀.smp.sTy tag) y) :
    K.ok P (K.liftC (Comp.sample (I := K.I₀) tag .unit)) (fun _ _ => True) 6 :=
  ⟨fun _ _ _ => ⟨trivial, fun y _ => hfit y⟩,
   fun _ _ _ _ _ => trivial,
   fun _ _ _ => by
     change 0 + K.EC.sampX (tag : K.padI.smp.Samp) () ≤ 6
     have hs := K.hEC_samp tag (); omega⟩

theorem liftC_sampleBool_ok {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) :
    K.ok P (K.liftC (Comp.sample (I := K.I₀) UniformSamplerTag.bool .unit)) (fun _ _ => True) 6 :=
  K.liftC_sampleUnif_ok P .bool fun _ => trivial

include hWin in
theorem liftC_sampleBv256_ok {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) :
    K.ok P (K.liftC (Comp.sample (I := K.I₀) (UniformSamplerTag.base .bv256) .unit))
      (fun _ _ => True) 6 :=
  K.liftC_sampleUnif_ok P (.base .bv256) (valFitsW_bv256 hWin)

include hWin in
theorem liftC_sampleBv128_ok {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) :
    K.ok P (K.liftC (Comp.sample (I := K.I₀) (UniformSamplerTag.base .bv128) .unit))
      (fun _ _ => True) 6 :=
  K.liftC_sampleUnif_ok P (.base .bv128) (valFitsW_bv128 hWin)

include hWin hℓ hW in
theorem liftC_sampleU64Comp_ok {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) :
    K.ok P (K.liftC (sampleU64Comp ℓ Pt C encT
        (fun b => Comp.sample (I := K.I₀) (UniformSamplerTag.base b) .unit)))
      (fun _ _ => True) (2 ^ 18) := by
  have hr : K.ok (fun ρ' : Env (BV128 :: Γ) => P (envTl ρ') ∧ True)
      (K.liftE (opPure ℓ Pt C encT .bytesToU64Le
        (opPure ℓ Pt C encT (.bytesTakeK 16 8)
          (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero)))))
      (fun _ _ => True) (3 * 2 ^ 16) :=
    K.liftE_ret_qFree_all rfl fun ρ' _ _ => by
      match ρ' with
      | .cons v _ =>
        have h1 := bv128ToBytes16_op_ok hWin hℓ hW C encT v
        have hlen16 : (AtomicPureOp.bv128ToBytes16.eval ℓ Pt v).length = 16 := by
          change (ReductionDsl.toLEBytes 16 v).length = 16; simp [ReductionDsl.toLEBytes]
        have h2 := bytesTakeK16_8_op_ok hWin hℓ hW C encT _ hlen16
        have h3 := bytesToU64Le_op_ok hWin hℓ hW C encT
          ((AtomicPureOp.bv128ToBytes16.eval ℓ Pt v).take 8) (List.length_take_le 8 _)
        have hw1 := h1.2.2; have hw2 := h2.2.2; have hw3 := h3.2
        refine ⟨⟨⟨⟨trivial, h1.2.1, h1.1⟩, h2.2.1, h2.1⟩, valFitsW_u64 hWin _, h3.1⟩, trivial, ?_⟩
        change ((0 + fsSiteOpX ℓ Pt C encT w (.inl .bv128ToBytes16) v) +
          fsSiteOpX ℓ Pt C encT w (.inl (.bytesTakeK 16 8))
            (AtomicPureOp.bv128ToBytes16.eval ℓ Pt v)) +
          fsSiteOpX ℓ Pt C encT w (.inl .bytesToU64Le)
            ((AtomicPureOp.bv128ToBytes16.eval ℓ Pt v).take 8) ≤ 3 * 2 ^ 16
        omega
  change K.ok P (.bind (K.liftC (Comp.sample (I := K.I₀) (UniformSamplerTag.base .bv128) .unit)) _) _ _
  exact (SessOK.bind (Qb := fun _ _ => True) (K.liftC_sampleBv128_ok hWin P) hr).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

include hWin hPtF hℓ hW in
theorem liftC_sampleIdealComp_tail_ok :
    let tailE : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] wireSaltCtT :=
      let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT :=
        .var (.succ (.succ .zero))
      let hdr := lHeaderExpr ℓ Pt C encT a
      let ser := .letE (.pair hdr (.var (.succ .zero)))
        (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
      .pair (.pair ser (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT a)
    K.ok
      (fun ρ'' : Env [U64, B 32, slotAdT] =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl ρ''))) ∧
        (envHd (envTl ρ'')).length = 16 * nBlocks ℓ)
      (K.liftE tailE)
      (fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c)
      (10000 * ℓ + 2 ^ 28) := by
  intro tailE
  let Γ₂ : List (Ty (atomicSig ℓ Pt)) := [U64, B 32, slotAdT]
  let P₂ : Env Γ₂ → Prop := fun ρ'' =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl ρ''))) ∧
    (envHd (envTl ρ'')).length = 16 * nBlocks ℓ
  let aE : Expr (atomicFsOps ℓ Pt C encT) Γ₂ slotAdT := .var (.succ (.succ .zero))
  have hHdr := K.liftE_lHeaderExpr_ok hWin hPtF hℓ hW (P := P₂) aE rfl
    (fun _ _ _ => ⟨trivial, le_refl 0⟩)
  have hCtVar : K.ok P₂ (K.liftE (.var (.succ .zero) : Expr _ Γ₂ (B 32)))
      (fun _ ct => 9 * ct.length + 1 ≤ 24 * ℓ + 2 ^ 16) 0 :=
    K.liftE_ret_of_qFree rfl (fun _ _ _ => trivial)
      (fun ρ'' hp _ => by
        dsimp only [Γ₂] at ρ''
        cases ρ'' with | cons _ ρ1 => cases ρ1 with | cons ct _ =>
          have hlen : ct.length = 16 * nBlocks ℓ := hp.2
          have hnb : nBlocks ℓ = ℓ / 16 + 1 := rfl
          have hdiv16 : 16 * (ℓ / 16) ≤ ℓ := Nat.mul_div_le ℓ 16
          change 9 * ct.length + 1 ≤ 24 * ℓ + 2 ^ 16
          rw [hlen, hnb]; omega)
      (fun _ _ _ => le_refl 0)
  have hqHdr : qFree K.tbl (lHeaderExpr ℓ Pt C encT aE) = false := by
    dsimp only [lHeaderExpr, qFree, opPure, opPtEncPk, pkLitExpr]; rfl
  let pairT : Ty (atomicSig ℓ Pt) := .prod wireSignalHdrT (B 32)
  let Pser : pairT.denote → Prop := fun p =>
    (9 * p.1.2.1.length + 1 ≤ sessSendMaxSlot ℓ ∧
      ∀ ad ∈ p.1.2.2, 9 * ad.length + 1 ≤ sessSendMaxSlot ℓ) ∧
    9 * p.2.length + 1 ≤ 24 * ℓ + 2 ^ 16
  have hHdrCt : K.ok P₂
      (K.liftE (.pair (lHeaderExpr ℓ Pt C encT aE) (.var (.succ .zero)) : Expr _ Γ₂ pairT))
      (fun _ p => Pser p) ((0 + 2 ^ 21) + 0) :=
    (K.liftE_pair (by dsimp only [qFree]; rw [hqHdr]; rfl) hHdr hCtVar).conseq
      (fun _ h => h)
      (fun ρ'' p hp h => by
        dsimp only [Γ₂] at ρ''
        cases ρ'' with
        | cons _ ρ1 => cases ρ1 with
          | cons _ ρ0 => cases ρ0 with
            | cons a ρn =>
              cases ρn
              have h1 : 9 * p.1.2.1.length + 1 ≤ sessSendMaxSlot ℓ := by
                rw [h.1.1]; exact hp.1.1
              have h2 : ∀ ad ∈ p.1.2.2, 9 * ad.length + 1 ≤ sessSendMaxSlot ℓ := by
                rw [h.1.2]; exact hp.1.2
              exact ⟨⟨h1, h2⟩, h.2⟩)
      le_rfl
  have hSerBase := K.liftE_signalEncodeSerOnlyExpr_ok hWin hℓ hW
  have hSerBody : K.ok (fun ρ3 : Env (pairT :: Γ₂) => P₂ (envTl ρ3) ∧ Pser (envHd ρ3))
      (K.liftE (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT)))
      (fun _ ser => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16) (6000 * ℓ + 2 ^ 27) := by
    rw [K.liftE_exprWkTop1 (signalEncodeSerOnlyExpr ℓ Pt C encT)]
    exact (sessOK_wkTop1 (P := Pser)
      (Q := fun _ (ser : (B (ℓ := ℓ) (Pt := Pt) 32).denote) =>
        9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (Γ := Γ₂) hSerBase).conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl
  let serE : Expr (atomicFsOps ℓ Pt C encT) Γ₂ (B 32) :=
    .letE (.pair (lHeaderExpr ℓ Pt C encT aE) (.var (.succ .zero)))
      (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
  have hSer : K.ok P₂ (K.liftE serE) (fun _ ser => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (((0 + 2 ^ 21) + 0) + (6000 * ℓ + 2 ^ 27)) := by
    dsimp only [serE]
    rw [K.liftE_letE_eq _ _ (by dsimp only [qFree]; rw [hqHdr]; rfl)]
    exact SessOK.bind
      (Qb := fun _ (ser : (B (ℓ := ℓ) (Pt := Pt) 32).denote) =>
        9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16) hHdrCt hSerBody
  have hTag : K.ok P₂ (K.liftE (.var .zero : Expr _ Γ₂ U64)) (fun _ _ => True) 0 :=
    K.liftE_ret_of_qFree rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => le_refl 0)
  have hSalt : K.ok P₂ (K.liftE (saltOfSlotAdExpr ℓ Pt C encT aE)) (fun _ _ => True) 0 :=
    K.liftE_ret_of_qFree rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => le_refl 0)
  have hqSer : qFree K.tbl serE = false := by
    dsimp only [serE, qFree]; rw [hqHdr]; rfl
  have hSerTag := K.liftE_pair (by dsimp only [qFree]; rw [hqSer]; rfl) hSer hTag
  have hAll := K.liftE_pair (by dsimp only [qFree]; rw [hqSer]; rfl) hSerTag hSalt
  exact hAll.conseq (fun _ h => h) (fun _ _ _ h => h.1.1) (by omega)

include hWin hPtF hℓ hW in
theorem liftC_sampleIdealComp_ok :
    K.ok (fun ρ : Env [slotAdT (ℓ := ℓ) (Pt := Pt)] => SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ))
      (K.liftC (sampleIdealComp ℓ Pt C encT
        (fun b => Comp.sample (I := K.I₀) (UniformSamplerTag.base b) .unit)))
      (fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c)
      (2 ^ 16 + nBlocks ℓ * (90 * ℓ + 2 ^ 18) + (2 ^ 18 + (10000 * ℓ + 2 ^ 28))) := by
  let P0 : Env [slotAdT (ℓ := ℓ) (Pt := Pt)] → Prop :=
    fun ρ => SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ)
  let initE : Expr (atomicFsOps ℓ Pt C encT) [slotAdT] (B 32) :=
    opPure ℓ Pt C encT (.bytesLit 32 []) .unit
  let appE : Expr (atomicFsOps ℓ Pt C encT) [BV128, B 32, slotAdT] (B 32) :=
    opPure ℓ Pt C encT .bytesAppend16
      (.pair (.var (.succ .zero)) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero)))
  let bodyC : Comp (atomicFsOps ℓ Pt C encT) K.padI [B 32, slotAdT] (B 32) :=
    .bind (K.liftC (Comp.sample (I := K.I₀) (UniformSamplerTag.base .bv128) .unit)) (.ret appE)
  have hnB : Fits w (nBlocks ℓ) := fits_of_lt_2pow64 hWin (by unfold nBlocks; omega)
  have hInit : ∀ ρ : Env [slotAdT (ℓ := ℓ) (Pt := Pt)], P0 ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) initE ρ ∧
      exprWork (fsSiteOpX ℓ Pt C encT w) initE ρ ≤ 2 ^ 16 ∧
      (initE.eval ρ).length = 16 * 0 := fun _ _ _ => by
    have hL := bytesLit32_nil_op_ok hWin hℓ hW C encT
    refine ⟨⟨trivial, hL.2.1, hL.1⟩, ?_, rfl⟩
    change 0 + fsSiteOpX ℓ Pt C encT w (.inl (.bytesLit 32 [])) () ≤ 2 ^ 16
    have := hL.2.2; omega
  have hStep : ∀ j < nBlocks ℓ,
      K.ok (fun ρ' : Env [B 32, slotAdT (ℓ := ℓ) (Pt := Pt)] =>
          P0 (envTl ρ') ∧ (envHd ρ').length = 16 * j)
        bodyC (fun _ y => y.length = 16 * (j + 1)) (90 * ℓ + 2 ^ 18) := by
    intro j hj
    let Pj : Env [B 32, slotAdT (ℓ := ℓ) (Pt := Pt)] → Prop :=
      fun ρ' => P0 (envTl ρ') ∧ (envHd ρ').length = 16 * j
    have hs := K.liftC_sampleBv128_ok hWin Pj
    have hr : K.ok (fun ρ'' : Env [BV128, B 32, slotAdT] => Pj (envTl ρ'') ∧ True)
        (.ret appE) (fun _ y => y.length = 16 * (j + 1)) (90 * ℓ + 2 ^ 17) :=
      K.liftE_ret_qFree_all (e := appE) rfl fun ρ'' hp _ => by
        match ρ'' with
        | .cons v (.cons acc (.cons _ .nil)) =>
          have hacc : acc.length = 16 * j := hp.1.2
          have h1 := bv128ToBytes16_op_ok hWin hℓ hW C encT v
          have hlen16 : (AtomicPureOp.bv128ToBytes16.eval ℓ Pt v).length = 16 := by
            change (ReductionDsl.toLEBytes 16 v).length = 16; simp [ReductionDsl.toLEBytes]
          have h2 := bytesAppend16_op_ok hWin hℓ hW C encT acc _ (by omega) hlen16
          have hw1 := h1.2.2; have hw2 := h2.2.2
          refine ⟨⟨⟨trivial, ⟨trivial, h1.2.1, h1.1⟩⟩, h2.2.1, h2.1⟩, ?_, ?_⟩
          · change (acc ++ (AtomicPureOp.bv128ToBytes16.eval ℓ Pt v).take 16).length = 16 * (j + 1)
            rw [List.length_append, hacc, List.length_take, hlen16]; omega
          · change (0 + (0 + fsSiteOpX ℓ Pt C encT w (.inl .bv128ToBytes16) v)) +
              fsSiteOpX ℓ Pt C encT w (.inl .bytesAppend16)
                (acc, AtomicPureOp.bv128ToBytes16.eval ℓ Pt v) ≤ 90 * ℓ + 2 ^ 17; omega
    exact (SessOK.bind
      (Qb := fun (_ : Env [B 32, slotAdT (ℓ := ℓ) (Pt := Pt)])
        (y : (B (ℓ := ℓ) (Pt := Pt) 32).denote) => y.length = 16 * (j + 1))
      hs hr).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hBlocks := SessOK.iter (nBlocks ℓ) initE bodyC (fun _ j acc => acc.length = 16 * j)
    hnB hInit hStep
  let P1 : Env [B 32, slotAdT (ℓ := ℓ) (Pt := Pt)] → Prop :=
    fun ρ' => P0 (envTl ρ') ∧ (envHd ρ').length = 16 * nBlocks ℓ
  have hU64 := K.liftC_sampleU64Comp_ok hWin hℓ hW P1
  have hTail := (K.liftC_sampleIdealComp_tail_ok hWin hPtF hℓ hW).conseq
    (fun ρ'' (h : P1 (envTl ρ'') ∧ True) => h.1) (fun _ _ _ h => h) le_rfl
  have hRest := SessOK.bind (Qb := fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c) hU64 hTail
  change K.ok P0 (.bind (.iter (nBlocks ℓ) initE bodyC) _) _ _
  exact SessOK.bind (Qb := fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c) hBlocks hRest

end ConcreteMacros

end KitDefs

end Fs2LiftKit

/-! ### Generic `CompXBSum` Bind-over-Finite-Support Helper and `sampleIdealComp` `CompXBSum` -/

section CompXBSumHelpers

open Classical in
/-- Noncomputable `CompXBSum` upper bound for `Comp.bind c k`: equals `Xc ρ + Bk ρ` on the
reachable/well-fitted invariant `P ρ`, and uses `sSup` over the finite `gsupp` outside `P ρ`. -/
@[expose] noncomputable def bindSumBound {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (J : Iface S T) (A : AnsPred J) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O J Γ t) (Xc : Env Γ → Nat) (Xk : Env (t :: Γ) → Nat)
    (P : Env Γ → Prop) (Bk : Env Γ → Nat) (ρ : Env Γ) : Nat :=
  if P ρ then Xc ρ + Bk ρ
  else max (Xc ρ) (sSup ((fun x => Xc ρ + Xk (.cons x ρ)) '' gsupp J A (wireEval c ρ)))

/-- Combine `CompXBSum` certificates across `Comp.bind c k` using a conditional bound `Bk` on `P`,
avoiding any cost reasoning outside `P`. -/
theorem compXBSum_bind_of_finite {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O}
    {EC : ExtCodeC O J} (hfin : GsuppFiniteAll J A)
    {Γ : List (Ty S)} {t u : Ty S}
    {c : Comp O J Γ t} {k : Comp O J (t :: Γ) u}
    {Xc : Env Γ → Nat} {Xk : Env (t :: Γ) → Nat}
    (hc : CompXBSum A E EC c Xc) (hk : CompXBSum A E EC k Xk)
    (P : Env Γ → Prop) (Q : Env Γ → t.denote → Prop) (Bk : Env Γ → Nat)
    (hQ : ∀ ρ, P ρ → ∀ x ∈ gsupp J A (wireEval c ρ), Q ρ x)
    (hBk : ∀ ρ, P ρ → ∀ x, Q ρ x → Xk (.cons x ρ) ≤ Bk ρ) :
    CompXBSum A E EC (.bind c k) (bindSumBound J A c Xc Xk P Bk) ∧
      ∀ ρ, P ρ → bindSumBound J A c Xc Xk P Bk ρ = Xc ρ + Bk ρ := by
  classical
  refine ⟨.bind c k Xc Xk _ hc hk fun ρ => ?_, fun ρ hp => by dsimp only [bindSumBound]; simp [hp]⟩
  dsimp only [bindSumBound]
  split_ifs with hp
  · exact ⟨Nat.le_add_right _ _, fun x hx => Nat.add_le_add_left (hBk ρ hp x (hQ ρ hp x hx)) _⟩
  · refine ⟨le_max_left _ _, fun x hx => ?_⟩
    have hS : ((fun y => Xc ρ + Xk (.cons y ρ)) '' gsupp J A (wireEval c ρ)).Finite :=
      (hfin (wireEval c ρ)).image _
    exact (le_csSup hS.bddAbove ⟨x, hx, rfl⟩).trans (le_max_right _ _)

end CompXBSumHelpers

namespace Fs2LiftKit

section IdealSum

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {encT : Pt → PublicKey} {hw : 0 < w}
  (K : Fs2LiftKit ℓ Pt C encT w hw n)

omit [DecidableEq Pt] in
private theorem tblPostOps_kit {P : (atomicFsOps ℓ Pt C encT).Op → Prop} :
    TblPostOps P K.tbl := by
  rintro (o | o | o) h
  · exact nomatch h
  · cases o; trivial
  · cases o <;> trivial

omit [DecidableEq Pt] in
private theorem exprOps_sampleIdealTail :
    let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT := .var (.succ (.succ .zero))
    let hdr := lHeaderExpr ℓ Pt C encT a
    let ser := .letE (.pair hdr (.var (.succ .zero)))
      (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
    ExprOps (fun o => (K.tbl o).isSome = true ∨ fsOpB o)
      (.pair (.pair ser (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT a)) := by
  have hpk : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey),
      ExprOps (fun o => (K.tbl o).isSome = true ∨ fsOpB o)
        (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) := fun pk => by
    refine ⟨Or.inr (rfl : fsPureOpB _ = true), ?_, trivial⟩
    refine Or.inr ?_
    show fsPureOpB (.pbytesLit 32 _) = true
    simp [fsPureOpB, compMFOpB, compLitK, vecU8, CryptoVerification.E2E.toU8, pk.bytes.toList_length]
  have hid : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey),
      ExprOps (fun o => (K.tbl o).isSome = true ∨ fsOpB o)
        (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) := fun ik => by
    refine ⟨Or.inr (rfl : fsPureOpB _ = true), ?_, trivial⟩
    refine Or.inr ?_
    show fsPureOpB (.pbytesLit 32 _) = true
    simp [fsPureOpB, compMFOpB, compLitK, vecU8, CryptoVerification.E2E.toU8,
      ik.publicKey.bytes.toList_length]
  have hHdr : ExprOps (fun o => (K.tbl o).isSome = true ∨ fsOpB o)
      (lHeaderExpr ℓ Pt C encT (.var (.succ (.succ .zero)) :
        Expr _ [U64, B 32, slotAdT] slotAdT)) := by
    dsimp only [lHeaderExpr, opPure, opPtEncPk, ExprOps]
    refine ⟨trivial,
      ⟨⟨Or.inr (rfl : fsPureOpB (.u8Lit currentVersion) = true), trivial⟩,
        ⟨⟨trivial, hpk _, Or.inl rfl, trivial⟩,
          ⟨⟨Or.inr (rfl : fsPureOpB .u32OfNat = true), trivial, trivial⟩, trivial⟩⟩⟩,
      ⟨trivial, trivial⟩⟩
  have hSer0 : ExprOps (fun o => (K.tbl o).isSome = true ∨ fsOpB o)
      (signalEncodeSerOnlyExpr ℓ Pt C encT) := by
    dsimp only [signalEncodeSerOnlyExpr, opPure, opSym, ExprOps]
    refine ⟨⟨Or.inl rfl,
      ⟨trivial,
        ⟨trivial,
          ⟨⟨Or.inr (rfl : fsPureOpB (.bytesTake 32) = true), trivial, trivial⟩,
            ⟨⟨trivial, trivial, ⟨Or.inr (rfl : fsPureOpB (.bytesTake 32) = true), trivial, trivial⟩⟩,
              ⟨hid _, ⟨hid _, ⟨Or.inr (rfl : fsPureOpB (.bv256Lit 0#256) = true), trivial⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨Or.inr (rfl : fsPureOpB (.bytesTake 32) = true),
        ⟨⟨⟨Or.inr (rfl : fsPureOpB (.bytesLen 32) = true), trivial⟩, trivial⟩, trivial⟩⟩⟩
  have hSerWk : ExprOps (fun o => (K.tbl o).isSome = true ∨ fsOpB o)
      (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT)
        (Γ := [U64, B 32, slotAdT])) :=
    (exprOps_renameM (signalEncodeSerOnlyExpr ℓ Pt C encT) _).2 hSer0
  exact ⟨⟨⟨⟨hHdr, trivial⟩, hSerWk⟩, trivial⟩, trivial⟩

/-- **Linear `CompXBSum` certificate (`≤ 1,210,000 * ℓ + 2 ^ 30`) for `K.liftC (sampleIdealComp ...)`**,
combining `FsIterSum.compXBSum_sampleIdealBlocksC` on the `nBlocks ℓ` loop with `SessOK` on the
loop-free continuation via `compXBSum_bind_of_finite`. -/
theorem compXBSum_sampleIdealComp
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∃ X : Env [slotAdT (ℓ := ℓ) (Pt := Pt)] → Nat,
      CompXBSum K.A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) K.EC
        (K.liftC (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := K.I₀) (UniformSamplerTag.base b) .unit))) X ∧
      ∀ ρ : Env [slotAdT (ℓ := ℓ) (Pt := Pt)],
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ) →
        EnvFitsW w (aEnc ℓ Pt) ρ →
        X ρ ≤ 1210000 * ℓ + 2 ^ 30 := by
  let samp128 : Comp (atomicFsOps ℓ Pt C encT) K.padI [B 32, slotAdT] (.base .bv128) :=
    K.liftC (Comp.sample (I := K.I₀) (UniformSamplerTag.base .bv128) .unit)
  have hsamp128 : CompXBSum K.A (fsEMF0 ℓ Pt C encT w) K.EC samp128 (fun _ => 64) :=
    .sample _ _ _ fun _ => by
      let tag : K.padI.smp.Samp := UniformSamplerTag.base .bv128
      change 0 + K.EC.sampX tag () ≤ 64
      have hs := K.hEC_samp tag ()
      omega
  obtain ⟨Xb, hBlocksSum, hXb_le⟩ :=
    compXBSum_sampleIdealBlocksC C encT hWin.1 hℓ K.A K.EC samp128 hsamp128
  let tailE : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] wireSaltCtT :=
    let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT :=
      .var (.succ (.succ .zero))
    let hdr := lHeaderExpr ℓ Pt C encT a
    let ser := .letE (.pair hdr (.var (.succ .zero)))
      (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
    .pair (.pair ser (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT a)
  let restC : Comp (atomicFsOps ℓ Pt C encT) K.padI [B 32, slotAdT] wireSaltCtT :=
    .bind (K.liftC (sampleU64Comp ℓ Pt C encT
        (fun b => Comp.sample (I := K.I₀) (UniformSamplerTag.base b) .unit)))
      (K.liftE tailE)
  have hOpsU64 : CompOps fsOpB
      (K.liftC (sampleU64Comp ℓ Pt C encT
        (fun b => Comp.sample (I := K.I₀) (UniformSamplerTag.base b) .unit)
        (Γ := [B 32, slotAdT]))) :=
    ⟨trivial, rfl, rfl, rfl, trivial⟩
  have hOpsTail : CompOps fsOpB (K.liftE tailE) :=
    (compOps_inlR _ _ _).2 (exprOps_liftE K.tblPostOps_kit tailE K.exprOps_sampleIdealTail)
  have hRestSum : CompXBSum K.A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) K.EC
      restC (dynX K.A K.siteD restC) :=
    compXBSum_le_dynX_of_fsOpB hWin.1 K.A K.hfin K.EC restC ⟨hOpsU64, hOpsTail⟩
  let P1 : Env [B 32, slotAdT (ℓ := ℓ) (Pt := Pt)] → Prop := fun ρ' =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')) ∧
    (envHd ρ').length = 16 * nBlocks ℓ
  have hRestOK : K.ok P1 restC (fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c)
      (2 ^ 18 + (10000 * ℓ + 2 ^ 28)) :=
    SessOK.bind (Qb := fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c)
      (K.liftC_sampleU64Comp_ok hWin hℓ hW P1)
      ((K.liftC_sampleIdealComp_tail_ok hWin hPtF hℓ hW).conseq
        (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
  let P0 : Env [slotAdT (ℓ := ℓ) (Pt := Pt)] → Prop := fun ρ =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ) ∧ EnvFitsW w (aEnc ℓ Pt) ρ
  have hComb := compXBSum_bind_of_finite K.hfin hBlocksSum hRestSum P0
    (fun _ ct => ct.length = 16 * nBlocks ℓ)
    (fun _ => 2 ^ 18 + (10000 * ℓ + 2 ^ 28))
    (fun ρ _ ct hct => sampleIdealBlocksC_gsupp_len C encT K.A samp128 ρ hct)
    (fun ρ hp ct hct => by
      have hnb : nBlocks ℓ = ℓ / 16 + 1 := rfl
      have hdiv16 : 16 * (ℓ / 16) ≤ ℓ := Nat.mul_div_le ℓ 16
      have hctH : 9 * ct.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
        unfold sessQueryMaxSlot; omega
      have hvCt : ValFitsW w (aEnc ℓ Pt) (B 32) ct := fits_bytes_of_len hWin hℓ hW ct hctH
      exact hRestOK.dyn (.cons ct ρ) ⟨hp.1, hct⟩ ⟨hvCt, hp.2⟩)
  refine ⟨bindSumBound K.padI K.A (sampleIdealBlocksC ℓ Pt C encT samp128)
      Xb (dynX K.A K.siteD restC) P0 (fun _ => 2 ^ 18 + (10000 * ℓ + 2 ^ 28)),
    hComb.1, fun ρ hsa hρ => ?_⟩
  rw [hComb.2 ρ ⟨hsa, hρ⟩]
  have h1 := hXb_le ρ
  omega

/-- Renamed (`compWkTop1`) `CompXBSum` certificate for `sampleIdealComp` in any context `slotAdT :: Γ`. -/
theorem compXBSum_compWkTop1_sampleIdealComp {Γ : List (Ty (atomicSig ℓ Pt))}
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∃ X : Env (slotAdT (ℓ := ℓ) (Pt := Pt) :: Γ) → Nat,
      CompXBSum K.A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) K.EC
        (K.liftC (compWkTop1 (Γ := Γ) (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := K.I₀) (UniformSamplerTag.base b) .unit)))) X ∧
      ∀ ρ : Env (slotAdT (ℓ := ℓ) (Pt := Pt) :: Γ),
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ) →
        ValFitsW w (aEnc ℓ Pt) slotAdT (envHd ρ) →
        X ρ ≤ 1210000 * ℓ + 2 ^ 30 := by
  obtain ⟨X0, hX0, hle⟩ := K.compXBSum_sampleIdealComp hWin hPtF hℓ hW
  rw [K.liftC_compWkTop1]
  refine ⟨fun ρ => X0 (envRen (wkTop1Ren (Γ := Γ) (a := slotAdT)) ρ),
    hX0.renameM (wkTop1Ren (Γ := Γ) (a := slotAdT)), fun ρ hsa hv => ?_⟩
  cases ρ with
  | cons a _ =>
    exact hle (.cons a .nil) hsa ⟨hv, trivial⟩

end IdealSum

end Fs2LiftKit

/-! ## 5. Concrete `coinLiftKit`, `slotLiftKit`, and `SlotG` Challenge Query Macros -/


/-- Pointwise monotonicity of `exprWork` in the operator work function. -/
theorem exprWork_le_of_le {S : Sig} {O : Ops S}
    {f₁ f₂ : (o : O.Op) → (O.dom o).denote → ℕ}
    (hf : ∀ o x, f₁ o x ≤ f₂ o x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      exprWork f₁ e ρ ≤ exprWork f₂ e ρ := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; exact le_rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih => intro ρ; exact ih ρ
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb =>
    intro ρ; exact Nat.add_le_add (iha ρ) (ihb ρ)
  | letE a b iha ihb =>
    intro ρ; exact Nat.add_le_add (iha ρ) (ihb (.cons (a.eval ρ) ρ))
  | ite c a b ihc iha ihb =>
    intro ρ
    exact Nat.add_le_add (ihc ρ)
      (Nat.max_le.mpr ⟨(iha ρ).trans (Nat.le_max_left _ _), (ihb ρ).trans (Nat.le_max_right _ _)⟩)
  | caseOpt c a b ihc iha ihb =>
    intro ρ; refine Nat.add_le_add (ihc ρ) ?_
    cases c.eval ρ with | none => exact iha ρ | some x => exact ihb (.cons x ρ)
  | caseSum c a b ihc iha ihb =>
    intro ρ; refine Nat.add_le_add (ihc ρ) ?_
    cases c.eval ρ with | inl x => exact iha (.cons x ρ) | inr y => exact ihb (.cons y ρ)
  | tset c a b ihc iha ihb =>
    intro ρ; exact Nat.add_le_add (Nat.add_le_add (ihc ρ) (iha ρ)) (ihb ρ)
  | op o a iha =>
    intro ρ; exact Nat.add_le_add (iha ρ) (hf o (a.eval ρ))
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    intro ρ
    refine Nat.add_le_add (ihl ρ) (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K _ _ _ ?_)
    intro x _; exact ihp (.cons x ρ)
  | foldrB K l z f ihl ihz ihf =>
    intro ρ
    refine Nat.add_le_add (Nat.add_le_add (ihl ρ) (ihz ρ)) ?_
    have hfold : ∀ (xs : List _) (z0 : _),
        Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
          (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun x acc => exprWork f₁ f (.cons x (.cons acc ρ))) xs z0 ≤
        Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
          (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun x acc => exprWork f₂ f (.cons x (.cons acc ρ))) xs z0 := by
      intro xs z0
      induction xs with
      | nil => exact le_rfl
      | cons x rest ih =>
        exact Nat.add_le_add (ihf _) ih
    exact hfold ((l.eval ρ).take K) (z.eval ρ)

private theorem sSup_set_mono {S₁ S₂ : Set ℕ} (hfin : S₂.Finite)
    (hle : ∀ v ∈ S₁, ∃ w ∈ S₂, v ≤ w) : sSup S₁ ≤ sSup S₂ := by
  by_cases hne : S₁.Nonempty
  · exact csSup_le hne fun v hv => by
      obtain ⟨w, hw, hvw⟩ := hle v hv
      exact hvw.trans (le_csSup hfin.bddAbove hw)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

/-- Direct pointwise monotonicity of `dynX` in `SiteD`, requiring only `GsuppFiniteAll I A`. -/
theorem dynX_le_of_siteD_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (hfin : GsuppFiniteAll I A)
    {W₁ W₂ : SiteD O I}
    (hf : ∀ o x, W₁.f o x ≤ W₂.f o x)
    (hs : ∀ s x, W₁.s s x ≤ W₂.s s x)
    (hq : ∀ g x, W₁.q g x ≤ W₂.q g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      dynX A W₁ cm ρ ≤ dynX A W₂ cm ρ := by
  intro Γ t cm
  induction cm with
  | ret e => intro ρ; exact exprWork_le_of_le hf e ρ
  | sample s e => intro ρ; exact Nat.add_le_add (exprWork_le_of_le hf e ρ) (hs s _)
  | query g e => intro ρ; exact Nat.add_le_add (exprWork_le_of_le hf e ρ) (hq g _)
  | bind c k ihc ihk =>
    intro ρ
    exact Nat.add_le_add (ihc ρ) (sSup_set_mono ((hfin (wireEval c ρ)).image _) fun _ ⟨x, hx, h⟩ =>
      ⟨_, ⟨x, hx, rfl⟩, h ▸ ihk (.cons x ρ)⟩)
  | ite b _ _ ihc ihd =>
    intro ρ; refine Nat.add_le_add (exprWork_le_of_le hf b ρ) ?_
    cases b.eval ρ <;> [exact ihd ρ; exact ihc ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ; refine Nat.add_le_add (exprWork_le_of_le hf e ρ) ?_
    cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    intro ρ; refine Nat.add_le_add (exprWork_le_of_le hf e ρ) ?_
    cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | iter n e body ih =>
    intro ρ
    refine Nat.add_le_add (exprWork_le_of_le hf e ρ) (Nat.mul_le_mul_left n (sSup_set_mono ?_ ?_))
    · refine ((Set.finite_Iio n).biUnion fun k _ =>
        (hfin (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ))).image
          (fun a => dynX A W₂ body (.cons a ρ))).subset ?_
      rintro v ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩
    · rintro _ ⟨k, hk, a, ha, rfl⟩; exact ⟨_, ⟨k, hk, a, ha, rfl⟩, ih (.cons a ρ)⟩
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
    intro ρ
    refine Nat.add_le_add (exprWork_le_of_le hf l ρ)
      (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K _ _ _ fun x _ => ih (.cons x ρ))
  | consumeFirstM K l p m ih =>
    intro ρ
    refine Nat.add_le_add (exprWork_le_of_le hf l ρ)
      (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K _ _ _ fun x _ =>
        Nat.add_le_add (ih (.cons x ρ)) (exprWork_le_of_le hf m (.cons x ρ)))
  | foldM K l z f ih =>
    intro ρ
    refine Nat.add_le_add (Nat.add_le_add (exprWork_le_of_le hf l ρ) (exprWork_le_of_le hf z ρ))
      (Nat.mul_le_mul_left K (sSup_set_mono ?_ ?_))
    · refine ((Set.finite_Iio K).biUnion fun k _ =>
        (List.finite_toSet ((l.eval ρ).take K)).biUnion fun x _ =>
          (hfin (_root_.ReductionDsl.foldML
            (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k))).image
            (fun acc => dynX A W₂ f (.cons x (.cons acc ρ)))).subset ?_
      rintro v ⟨k, hk, x, hx, acc, ha, rfl⟩
      exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, ha, rfl⟩)
    · rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩
      exact ⟨_, ⟨k, hk, x, hx, acc, ha, rfl⟩, ih (.cons x (.cons acc ρ))⟩

/-- Pointwise `SiteD` monotonicity for `SessOK` under `GsuppFiniteAll I A`. -/
theorem sessOK_mono_siteD {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hfin : GsuppFiniteAll I A)
    {W₁ W₂ : SiteD O I}
    (hf : ∀ o x, W₁.f o x ≤ W₂.f o x)
    (hs : ∀ s x, W₁.s s x ≤ W₂.s s x)
    (hq : ∀ g x, W₁.q g x ≤ W₂.q g x)
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W₂ P cm Q B) :
    SessOK w enc A W₁ P cm Q B where
  fits := h.fits
  post := h.post
  dyn ρ hp hρ := (dynX_le_of_siteD_le A hfin hf hs hq cm ρ).trans (h.dyn ρ hp hρ)

section ConcreteKits

/-- Concrete `Fs2LiftKit` for `prgRedZero` and `prgRedAuth` (`fsCoinPadIfaceR`, `fsCoinPadA`, `fsCoinQC`). -/
@[expose, reducible] def coinLiftKit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    Fs2LiftKit ℓ Pt C encT w hw n where
  ι := ℕ
  T := unifSpec
  fwdU := (coinOnlyBaseIface ℓ Pt).fwdU
  Tag := Empty
  dom := (coinOnlyBaseIface ℓ Pt).dom
  cod := (coinOnlyBaseIface ℓ Pt).cod
  enc := (coinOnlyBaseIface ℓ Pt).enc
  dec := (coinOnlyBaseIface ℓ Pt).dec
  qCost := (coinOnlyBaseIface ℓ Pt).qCost
  ι' := ℕ ⊕ (sessPrimSpec ℓ Pt).Domain
  T' := unifSpec + sessPrimSpec ℓ Pt
  Emb := coinEmb (sessPrimSpec ℓ Pt)
  pe := primEmbR (sessPrimSpec ℓ Pt)
  Rt := padRestC ℓ Pt fsCov
  pre := []
  hpre := Nat.zero_le 1
  A := fsCoinPadA ℓ Pt C encT w hw n
  EC := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw) (fsCoinQC ℓ Pt C encT w hw n)
    concreteCompMapCfmCode
  hA_prim _ _ _ h := h
  hEC_prim _ _ := rfl
  hEC_samp _ _ := rfl
  hfin := gsuppFiniteAll_fsCoinPadA (ℓ := ℓ) (n := n) C encT hw

/-- Concrete `Fs2LiftKit` for `multiRed` and `multiRedAuth` (`fsPadIface ... slotOtccaTargetIfaceR`,
`fsSlotPadA`, `slotOtccaQC`). -/
@[expose, reducible] def slotLiftKit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    Fs2LiftKit ℓ Pt C encT w hw n where
  ι := ℕ ⊕ (SlotG Pt ℓ).Domain
  T := unifSpec + SlotG Pt ℓ
  fwdU := (slotOtccaTargetIface ℓ Pt).fwdU
  Tag := OTCCATag
  dom := (slotOtccaTargetIface ℓ Pt).dom
  cod := (slotOtccaTargetIface ℓ Pt).cod
  enc := (slotOtccaTargetIface ℓ Pt).enc
  dec := (slotOtccaTargetIface ℓ Pt).dec
  qCost := (slotOtccaTargetIface ℓ Pt).qCost
  ι' := ℕ ⊕ ((sessPrimSpec ℓ Pt).Domain ⊕ (SlotG Pt ℓ).Domain)
  T' := unifSpec + (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
  Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  Rt := padRestL ℓ Pt (SlotG Pt ℓ) fsCov
  pre := [false]
  hpre := le_rfl
  A := fsSlotPadA ℓ Pt C encT w hw n
  EC := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw)
    (slotOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
  hA_prim _ _ _ h := h
  hEC_prim _ _ := rfl
  hEC_samp _ _ := rfl
  hfin := @gsuppFiniteAll_fsSlotPadA ℓ w n Pt _ ⟨0⟩ _ C encT hw

private theorem slotLiftKit_query_ok {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w) (tag : OTCCATag)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qa : ((slotOtccaTargetIface ℓ Pt).dom tag).denote → Prop}
    {Qb : ((slotOtccaTargetIface ℓ Pt).cod tag).denote → Prop}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ ((slotOtccaTargetIface ℓ Pt).dom tag)} {Be Bq : ℕ}
    (he : (slotLiftKit ℓ Pt C encT w hw n).ok P
      ((slotLiftKit ℓ Pt C encT w hw n).liftE e) (fun _ x => Qa x) Be)
    (hPost : ∀ x y, Qa x → fsSlotPadA ℓ Pt C encT w hw n (.inl (.inr (.inr tag))) x y → Qb y)
    (hCost : ∀ x, Qa x →
      (slotOtccaQC ℓ Pt C encT w hw n).XQ (.inl (.inr (.inr tag))) x + 6 ≤ Bq) :
    (slotLiftKit ℓ Pt C encT w hw n).ok P
      (.bind ((slotLiftKit ℓ Pt C encT w hw n).liftE e)
        (((slotLiftKit ℓ Pt C encT w hw n).liftC
          (Comp.query (I := slotOtccaTargetIface ℓ Pt) tag (.var .zero))).renameM
          (wkTop1Ren (Γ := Γ) (a := (slotOtccaTargetIface ℓ Pt).dom tag))))
      (fun _ y => Qb y) (Be + Bq) := by
  let K := slotLiftKit ℓ Pt C encT w hw n
  let gTag : K.padI.Tag := .inl (.inr (.inr tag))
  have hQ0 : K.ok (fun ρ' : Env [(slotOtccaTargetIface ℓ Pt).dom tag] => Qa (envHd ρ'))
      (K.liftC (Comp.query (I := slotOtccaTargetIface ℓ Pt) tag (.var .zero)))
      (fun _ y => Qb y) Bq := by
    change K.ok _ (.query (I := K.padI) gTag
      (.var .zero : Expr (atomicFsOps ℓ Pt C encT) [K.padI.dom gTag] (K.padI.dom gTag))) _ _
    refine
      ⟨fun ρ' _ _ => ⟨trivial, fun y hy =>
         valFitsW_of_fsSlotPadA (fits_fsPrimAnsCap hWin hℓ hW)
           (fits_fsSlotAnsCap hWin hℓ hW) (g := gTag)
           ((Expr.var .zero : Expr (atomicFsOps ℓ Pt C encT) [K.padI.dom gTag] (K.padI.dom gTag)).eval ρ')
           y hy⟩,
       fun ρ' hp _ y hy0 => by
         cases ρ' with | cons x _ =>
         exact hPost x y hp (gsupp_query_inr_subset K.A gTag x hy0),
       fun ρ' hp _ => by
         cases ρ' with | cons x _ =>
         change 0 + ((slotOtccaQC ℓ Pt C encT w hw n).XQ (.inl (.inr (.inr tag))) x + 6) ≤ Bq
         have := hCost x hp; omega⟩
  exact (SessOK.bind (Qb := fun _ y => Qb y) he
    ((sessOK_wkTop1 (P := Qa) (Q := fun _ y => Qb y) (Γ := Γ) hQ0).conseq
      (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem slotLiftKit_queryEnc_ok {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ (.prod slotAdT PlainT)} {Be : ℕ}
    (he : (slotLiftKit ℓ Pt C encT w hw n).ok P
      ((slotLiftKit ℓ Pt C encT w hw n).liftE e)
      (fun _ x => x.1.1 < 2 ^ 64 ∧ (BitCodec.encode (fig8PubAdOfV x.1.2)).length ≤ sessSendMaxPub ℓ)
      Be) :
    (slotLiftKit ℓ Pt C encT w hw n).ok P
      (.bind ((slotLiftKit ℓ Pt C encT w hw n).liftE e)
        (((slotLiftKit ℓ Pt C encT w hw n).liftC
          (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))).renameM
          (wkTop1Ren (Γ := Γ) (a := .prod slotAdT PlainT))))
      (fun _ oc => ∀ c, oc = some c → WireSaltCtBound (fsSlotAnsCap ℓ .enc) c)
      (Be + (8000 * ℓ + 2 ^ 31)) :=
  slotLiftKit_query_ok hWin hℓ hW C encT hw .enc he
    (fun _ _ _ hy c hc => by
      subst hc
      have hlay : (layEnc (aEnc ℓ Pt)
          (Computational.Proofs.WordRAM.Native.SessLayPt.sLayPt ℓ Pt (.opt wireSaltCtT)
            (adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) .enc))) (some c)).length ≤
          fsSlotAnsCap ℓ .enc := hy
      rw [sLayPt_layEnc_eq_sLay] at hlay
      erw [sLay_opt_map_layEnc (adm_noTbl wireSaltCtT rfl)
        wireSaltCtOfV (sLay_wireSaltCt_layEnc _) (some c)] at hlay
      dsimp only [Option.map] at hlay
      rw [encode_option_some_len, encode_wireSaltCtOfV_len] at hlay
      dsimp only [WireSaltCtBound]; omega)
    (fun x hx => by have := slotOtccaQC_enc_le (n := n) C encT hw x hx.1 hx.2; omega)

theorem slotLiftKit_queryDec_ok {ℓ w n qep q Lad Lser : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ (.prod slotAdT wireSaltCtT)} {Be : ℕ}
    (he : (slotLiftKit ℓ Pt C encT w hw n).ok P
      ((slotLiftKit ℓ Pt C encT w hw n).liftE e)
      (fun _ x => x.1.1 < 2 ^ 64 ∧ (BitCodec.encode (fig8PubAdOfV x.1.2)).length ≤ Lad ∧
        x.2.1.1.length ≤ Lser)
      Be) :
    (slotLiftKit ℓ Pt C encT w hw n).ok P
      (.bind ((slotLiftKit ℓ Pt C encT w hw n).liftE e)
        (((slotLiftKit ℓ Pt C encT w hw n).liftC
          (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))).renameM
          (wkTop1Ren (Γ := Γ) (a := .prod slotAdT wireSaltCtT))))
      (fun _ _ => True)
      (Be + (100 * Lad + 900 * Lser + 1000 * ℓ + 2 ^ 23)) :=
  slotLiftKit_query_ok hWin hℓ hW C encT hw .dec he
    (fun _ _ _ _ => trivial)
    (fun x hx => by have := slotOtccaQC_dec_le (n := n) C encT hw x hx.1 hx.2.1 hx.2.2; omega)

end ConcreteKits

end Computational.Proofs.WordRAM.Session.FsSim2Ops

