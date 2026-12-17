/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import prngSampMacro and prngPureAuxBundle appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import mkSessQueryCodeOfChal_cap, prngSessQueryCode_tight, and sLayPtK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE  -- proof-setup: allow-public-import liftReE and liftReC appear in exported signatures
public import LibsignalBinary.Specifications.LibsignalSignalMessage  -- proof-setup: allow-public-import SignalMessage, ProtoSignalMessage, and protoSignalCodec appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen

/-!
# Shared Lifted `SessOK` Macro Certificates for `Fig8Atomic` (`OuterDFPrngOps`)

**Not trusted.** Provides reusable, game-parametric `liftReE` `SessOK` certificates
(over arbitrary `{ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}`,
answer predicate `A`, and site cost model `Wd`) for `CKAOp` operator macros, `fsSendExpr`,
additive protobuf conservation (`signalMsgParse_eval_sum_le`), fixed-width `ValFitsW` helpers,
`PrimAnsOk`/`PrimQueryBnd`, and `PrngChalBnd`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoGames.CBC (Plain)
open CryptoVerification.E2E (Bytes vecU8)
open CryptoVerification.E2E.RAM (PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits OracleRangeCodec)
open ReductionDsl (AtomicPureOp AtomicSymOp AtomicGroupOp AtomicUnifBase B BV128 BV256 Comp Env
  Expr IdKey Iface PK PRNGTag PlainT PtT Ty U32 U64 U8 UniformSamplerTag Var atomicFig8Ops
  atomicPureOps atomicSessionOps atomicSig bits ckaStT fig8HdrT fsRecvStT fsSendStT lctT lpubT
  prngTargetIface signalParsedT toLEBytes)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngOps

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (appAux chainGenExpr ckaInitAExpr ckaInitBExpr
  ckaRecvExpr ckaSendExpr defaultEExpr eqEExpr eqMExpr eqPtExpr fsInitRecvExpr fsInitSendExpr
  fsSendExpr idKeyLitExpr lamIExpr lctEqBody opPure optBytesEqExpr pkLitExpr prngInitExpr
  prngUpExpr toLEBytes8_length)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length
  encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (chainGenExpr_sessOK ckaInitAExpr_sessOK
  ckaInitBExpr_sessOK ckaRecvExpr_sessOK ckaSendExpr_sessOK defaultEExpr_sessOK
  fsInitRecvExpr_sessOK fsInitSendExpr_sessOK fsSendExpr_core lamIExpr_sessOK pkLitExpr_sessOK
  prngInitExpr_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_letE liftReE_of_qFree
  liftReE_op_grp liftReE_renameM_ok liftReE_var)

local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

/-! ## §1. Additive byte-length conservation for `signalMsgParse` -/

section ProtoLen

/-- Optional byte-list length (`0` for `none`). -/
@[expose] def optBytesLen : Option (List (BitVec 8)) → ℕ
  | none => 0
  | some v => v.length

/-- **Additive conservation for `atomicPureOps.eval .signalMsgParse`**: when parsing `body`
succeeds with `some (_, ct, pq, addr?)`, the sum of payload byte lengths satisfies
`ct.length + pq.length + optBytesLen addr? ≤ body.length`. -/
theorem signalMsgParse_eval_sum_le (ℓ : ℕ) (Pt : Type) (body : List (BitVec 8))
    {hdr : (ReductionDsl.signalHdrT (ℓ := ℓ) (Pt := Pt)).denote}
    {ct pq : List (BitVec 8)} {addr? : Option (List (BitVec 8))}
    (h : (atomicPureOps ℓ Pt).eval .signalMsgParse body = some (hdr, ct, pq, addr?)) :
    ct.length + pq.length + optBytesLen addr? ≤ body.length :=
  Computational.Proofs.WordRAM.Session.Fig8ProtoLen.signalMsgParse_eval_sum_le ℓ Pt body h

end ProtoLen

/-! ## §2. `BitCodec` / `aEnc` lengths & fixed-width `ValFitsW` helpers -/

section CodecLengths

theorem fits_mono {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a := lt_of_le_of_lt h hb

theorem fits_const_le {w k : ℕ} (hw : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw)

private theorem fits_mul_w {w k : ℕ} (hw : 64 ≤ w) (hk : k ≤ 2 ^ 50) : Fits w (k * w) := by
  have hw2 : ∀ m : ℕ, 64 ≤ m → 2 ^ 50 * m < 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h | h
      · rw [← h]; norm_num
      · have := ih (by omega)
        have : 2 ^ 50 ≤ 2 ^ 50 * m := Nat.le_mul_of_pos_right _ (by omega)
        rw [Nat.pow_succ]; omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_right w hk) (hw2 w hw)

theorem encode_opt_bytes_le (o : Option (List (BitVec 8))) :
    (BitCodec.encode o).length ≤ 9 * optBytesLen o + 2 := by
  cases o with
  | none => change ([false] : List Bool).length ≤ _; simp [optBytesLen]
  | some bs =>
    change (true :: BitCodec.encode bs).length ≤ _
    rw [List.length_cons, encode_bytes_length bs]; dsimp [optBytesLen]; omega

theorem encode_opt_bv_length {m : ℕ} (o : Option (BitVec m)) : (BitCodec.encode o).length ≤ m + 1 := by
  cases o with
  | none => change ([false] : List Bool).length ≤ _; simp
  | some v => change (true :: BitCodec.encode v).length ≤ _; rw [List.length_cons, encode_bitVec_length v]

theorem encode_idKey_length (ik : IdentityKey) : (BitCodec.encode ik).length = 256 :=
  encode_publicKey_length ik.publicKey

private theorem encode_nat_le10 (n : ℕ) (hn : n < 16) : (BitCodec.encode n).length ≤ 10 := by
  have h := Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le n
  have hb : ReductionDsl.bits n ≤ 4 := by interval_cases n <;> decide
  omega

theorem sessOpTag_len_sym_hmac1 :
    (BitCodec.encode (SessionPrim.SessOp.sym (.hmacSha256Op 1))).length ≤ 40 := by
  change (BitCodec.encode (0 : ℕ) ++ (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (1 : ℕ))).length ≤ 40
  simp only [List.length_append]
  have := encode_nat_le10 0 (by decide); have := encode_nat_le10 1 (by decide); omega

theorem sessOpTag_len_sym_nonHmac (o : AtomicSymOp) (ho : ∀ k, o ≠ .hmacSha256Op k) :
    (BitCodec.encode (SessionPrim.SessOp.sym o)).length ≤ 40 := by
  change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode o).length ≤ 40
  rw [List.length_append]; have h0 := encode_nat_le10 0 (by decide)
  cases o with
  | hmacSha256Op k => exact (ho k rfl).elim
  | _ => exact (Nat.add_le_add h0 (encode_nat_le10 _ (by decide))).trans (by omega)

theorem sessOpTag_len_ptEnc : (BitCodec.encode SessionPrim.SessOp.ptEnc).length ≤ 40 :=
  (encode_nat_le10 3 (by decide)).trans (by omega)

theorem sessOpTag_len_samplePt : (BitCodec.encode SessionPrim.SessOp.samplePt).length ≤ 40 :=
  (encode_nat_le10 6 (by decide)).trans (by omega)

theorem sessOpTag_len_grp (o : AtomicGroupOp) :
    (BitCodec.encode (SessionPrim.SessOp.grp o)).length ≤ 40 := by
  change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode o).length ≤ 40
  rw [List.length_append]
  have h1 := encode_nat_le10 1 (by decide)
  have hidx : (BitCodec.encode (SessionPrim.grpOpList.idxOf o)).length ≤ 10 := by
    cases o <;> exact encode_nat_le10 _ (by decide)
  exact (Nat.add_le_add h1 hidx).trans (by omega)

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]

theorem aEnc_bv_len_u32 (x : BitVec 32) : (aEnc ℓ Pt .u32 x).length = 32 := encode_bitVec_length x

theorem aEnc_bv_len_bv256 (x : BitVec 256) : (aEnc ℓ Pt .bv256 x).length = 256 := encode_bitVec_length x

theorem aEnc_plain_len (m : Plain ℓ) : (aEnc ℓ Pt .plain m).length = 8 * ℓ := encode_plain_length ℓ m

private theorem valFitsW_le {b : (atomicSig ℓ Pt).Base} {x : (atomicSig ℓ Pt).den b} {k : ℕ}
    (hw : 64 ≤ w) (hl : (aEnc ℓ Pt b x).length ≤ k) (hk : k < 2 ^ 64) :
    ValFitsW w (aEnc ℓ Pt) (.base b) x :=
  fits_mono hl (fits_const_le hw hk)

theorem valFitsW_u8 (hw : 64 ≤ w) (x : BitVec 8) : ValFitsW w (aEnc ℓ Pt) U8 x :=
  valFitsW_le hw (encode_bitVec_length x).le (by norm_num)

theorem valFitsW_u32 (hw : 64 ≤ w) (x : BitVec 32) : ValFitsW w (aEnc ℓ Pt) U32 x :=
  valFitsW_le hw (encode_bitVec_length x).le (by norm_num)

theorem valFitsW_u64 (hw : 64 ≤ w) (x : BitVec 64) : ValFitsW w (aEnc ℓ Pt) U64 x :=
  valFitsW_le hw (encode_bitVec_length x).le (by norm_num)

theorem valFitsW_bv128 (hw : 64 ≤ w) (x : BitVec 128) : ValFitsW w (aEnc ℓ Pt) BV128 x :=
  valFitsW_le hw (encode_bitVec_length x).le (by norm_num)

theorem valFitsW_bv256 (hw : 64 ≤ w) (x : BitVec 256) : ValFitsW w (aEnc ℓ Pt) BV256 x :=
  valFitsW_le hw (encode_bitVec_length x).le (by norm_num)

theorem valFitsW_pk (hw : 64 ≤ w) (pk : PublicKey) : ValFitsW w (aEnc ℓ Pt) PK pk :=
  valFitsW_le hw (encode_publicKey_length pk).le (by norm_num)

theorem valFitsW_idKey (hw : 64 ≤ w) (ik : IdentityKey) : ValFitsW w (aEnc ℓ Pt) IdKey ik :=
  valFitsW_le hw (encode_idKey_length ik).le (by norm_num)

theorem valFitsW_pt (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (p : Pt) :
    ValFitsW w (aEnc ℓ Pt) PtT p :=
  valFitsW_le hw (hPt p) (by norm_num)

theorem valFitsW_bytes (k : ℕ+) (bs : List (BitVec 8)) (h : Fits w (9 * bs.length + 1)) :
    ValFitsW w (aEnc ℓ Pt) (B k) bs := by
  show Fits w (aEnc ℓ Pt (.bytes k) bs).length
  rwa [show (aEnc ℓ Pt (.bytes k) bs).length = 9 * bs.length + 1 from encode_bytes_length bs]

theorem valFitsW_plain (m : Plain ℓ) (h : Fits w (8 * ℓ)) : ValFitsW w (aEnc ℓ Pt) PlainT m := by
  show Fits w (aEnc ℓ Pt .plain m).length
  rwa [aEnc_plain_len]

end CodecLengths

/-! ## §3. Parametric `PrimAnsOk` & `PrimQueryBnd` -/

section PrimBounds

/-- Answer-length interface for the two variable-length `atomicFig8Ops` oracle codomains
(`.aes256CbcEnc` and `.signalMsgEncode`), instantiated once via `sessWireAnsA`. -/
structure PrimAnsOk {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (capEnc capRaw : ℕ) : Prop where
  aesEnc_len : ∀ x y,
    A (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcEnc)))), rfl⟩) x y → y.length ≤ capEnc
  sigEnc_len : ∀ x y,
    A (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgEncode)))), rfl⟩) x y → y.length ≤ capRaw

/-- Universal instantiation of `PrimAnsOk` from `sessWireAnsA hI cap`. -/
theorem primAnsOk_of_sessWireAnsA {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w) :
    PrimAnsOk C K Dh encPt encT decT lam I hw0
      (sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI cap)
      (cap / 9) (cap / 9) :=
  have hBytes : ∀ y : List (BitVec 8), (BitCodec.encode y).length ≤ cap → y.length ≤ cap / 9 :=
    fun y hy => by rw [encode_bytes_length y] at hy; omega
  ⟨fun _ y hy => hBytes y hy, fun _ y hy => hBytes y hy⟩

/-- Per-tag dynamic query-weight parameters for tabled `atomicFig8Ops` operators used in
`ckaOpMacro` (plus `samplePt`), parametric in `{ιW} {W} {I}`. -/
structure PrimQueryBnd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hw0 : 0 < w)
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))) where
  qPtEnc : ℕ
  qHmac1 : ℕ
  qDerive : ℕ
  qAesEnc : ℕ
  qSigEncBase : ℕ
  qSigEncSlope : ℕ
  qMacBase : ℕ
  qMacSlope : ℕ
  qAesDecBase : ℕ
  qAesDecSlope : ℕ
  qPtBase : ℕ
  qPtLam : ℕ
  qPtDh : ℕ
  qExtractPrf : ℕ
  qRootExpand : ℕ
  qPtEq : ℕ
  qSamplePt : ℕ
  ok_pure : ∀ (p : AtomicPureOp) (x : (AtomicPureOp.dom ℓ Pt p).denote),
    Wd.f (.inl (.inl (.inl (.inl p)))) x ≤
      1377 * (atomicPureOps ℓ Pt).cost p + 1377 * compSz ℓ Pt w p x
  ok_ptEnc : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), rfl⟩) x ≤ qPtEnc
  ok_hmac1 : ∀ (ck : BitVec 256) (bs : List (BitVec 8)), bs.length ≤ 1 →
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op 1))))), rfl⟩) (ck, bs) ≤ qHmac1
  ok_derive : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .deriveMsgKeys)))), rfl⟩) x ≤ qDerive
  ok_aesEnc : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcEnc)))), rfl⟩) x ≤ qAesEnc
  ok_sigEnc : ∀ hdr ct pq addr idA idB mk,
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgEncode)))), rfl⟩)
        (hdr, ct, pq, addr, idA, idB, mk) ≤
      qSigEncSlope * (ct.length + pq.length + optBytesLen addr) + qSigEncBase
  ok_mac : ∀ wire addr idA idB mk,
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgVerifyMac)))), rfl⟩)
        (wire, addr, idA, idB, mk) ≤
      qMacSlope * (wire.length + optBytesLen addr) + qMacBase
  ok_aesDec : ∀ k iv ct,
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcDec)))), rfl⟩) (k, iv, ct) ≤
      qAesDecSlope * ct.length + qAesDecBase
  ok_ptBase : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inr .ptBase)), rfl⟩) x ≤ qPtBase
  ok_ptLam : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inr .ptLam)), rfl⟩) x ≤ qPtLam
  ok_ptDh : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inr .ptDh)), rfl⟩) x ≤ qPtDh
  ok_extractPrf : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inr .extractPrfTag)), rfl⟩) x ≤ qExtractPrf
  ok_rootExpand : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inr .rootExpandPrg)), rfl⟩) x ≤ qRootExpand
  ok_ptEq : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) x ≤ qPtEq
  ok_samplePt : ∀ x,
    Wd.q (.inr (.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) x ≤ qSamplePt

end PrimBounds

/-! ## §4. Game-parametric `liftReE` `SessOK` certificates for `Fig8Atomic` (`ckaOpMacro`) -/

section Fig8Macros

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "AOp" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "lRE" => liftReE C K Dh encPt encT decT lam
local notation "SOK" => SessOK w (aEnc ℓ Pt) A Wd
local notation "QB" => PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd
local notation:max "opF" p:arg => SiteD.f Wd (Sum.inl (Sum.inl (Sum.inl (Sum.inl p))))

/-- Compact helper: headroom bound `Fits w (16 * w * (byteCap + 2 * (ℓ / 32) + 256))` at `64 ≤ w`. -/
@[expose] def FitsBytesHead (w ℓ byteCap : ℕ) : Prop :=
  Fits w (16 * w * (byteCap + 2 * (ℓ / 32) + 256))

private theorem fitsBytesHead_scale (hw : 64 ≤ w) {byteCap k : ℕ}
    (hH : FitsBytesHead w ℓ byteCap) (hk : k ≤ 1024 * (byteCap + 2 * (ℓ / 32) + 256)) :
    Fits w k :=
  fits_mono (hk.trans (Nat.mul_le_mul_right _ (by omega))) hH

theorem fitsBytesHead_bytes {k : ℕ} (hw : 64 ≤ w) {byteCap : ℕ}
    (hH : FitsBytesHead w ℓ byteCap) (hk : k ≤ byteCap + 64) : Fits w (9 * k + 1) :=
  fitsBytesHead_scale hw hH (by omega)

theorem fitsBytesHead_plain (hw : 64 ≤ w) {byteCap : ℕ} (hH : FitsBytesHead w ℓ byteCap) :
    Fits w (8 * ℓ) :=
  fitsBytesHead_scale hw hH (by omega)

theorem fitsBytesHead_io {io byteCap : ℕ} (hH : FitsBytesHead w ℓ byteCap)
    (hio : io + 1 ≤ byteCap + 2 * (ℓ / 32) + 256) : Fits w (opFitsK * w * (io + 1)) :=
  fits_mono (Nat.mul_le_mul_left (16 * w) hio) hH

theorem fits_opFitsK_mul {k : ℕ} (hw : 64 ≤ w) (hk : 16 * k ≤ 2 ^ 50) :
    Fits w (opFitsK * w * k) := by
  rw [show opFitsK * w * k = (16 * k) * w by change 16 * w * k = _; ring]
  exact fits_mul_w hw hk

/-- `liftReE` transfer through `Fig8Atomic.appAux f arg vAux`. -/
theorem liftReE_appAux {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {f : Expr AOp [a, .prod IdKey IdKey] b} {arg : Expr AOp Γ a} (vAux : Var Γ (.prod IdKey IdKey))
    {Qa : Env Γ → a.denote → Prop} {Pf : Env [a, .prod IdKey IdKey] → Prop}
    {Qf : Env [a, .prod IdKey IdKey] → b.denote → Prop} {Ba Bf : ℕ}
    (harg : SOK P (lRE I hw0 arg) Qa Ba)
    (hP : ∀ ρ x, P ρ → Qa ρ x → Pf (.cons x (.cons (ρ.get vAux) .nil)))
    (hf : SOK Pf (lRE I hw0 f) Qf Bf) :
    SOK P (lRE I hw0 (appAux ℓ Pt C Dh encPt encT lam f arg vAux))
      (fun ρ y => ∃ x, Qa ρ x ∧ Qf (.cons x (.cons (ρ.get vAux) .nil)) y) (Ba + Bf) :=
  liftReE_letE (hw0 := hw0) harg <|
    liftReE_renameM_ok (fun ⦃_⦄ v => match v with | .zero => .zero | .succ .zero => .succ vAux) hf
      fun ρ' h hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact ⟨.cons x (.cons (ρ.get vAux) .nil), hP ρ x h.1 h.2,
          ⟨hρ'.1, Computational.Proofs.WordRAM.Compile.Fits.envFitsW_get w (aEnc ℓ Pt) ρ vAux hρ'.2,
            trivial⟩,
          fun _ v => by rcases v with _ | (_ | ⟨⟨⟩⟩) <;> rfl, fun y hy => ⟨x, h.2, hy⟩⟩

private theorem vecU8_pk_len (pk : PublicKey) : (vecU8 pk.bytes).length = 32 := by
  have htu : ∀ l : List (BitVec 8), (CryptoVerification.E2E.toU8 l).length = l.length := fun l => by
    induction l with | nil => rfl | cons _ _ _ => simp [CryptoVerification.E2E.toU8]
  rw [vecU8, htu]; exact pk.bytes.toList_length

private theorem qb_pure_const (qb : QB) {p : AtomicPureOp} {x : (AtomicPureOp.dom ℓ Pt p).denote}
    (c s : ℕ) {B : ℕ} (hc : (atomicPureOps ℓ Pt).cost p = c) (hs : compSz ℓ Pt w p x = s)
    (hb : 1377 * c + 1377 * s ≤ B) : opF p x ≤ B :=
  (qb.ok_pure p x).trans (by rw [hc, hs]; exact hb)

private theorem qb_pure_le (qb : QB) {p : AtomicPureOp} {x : (AtomicPureOp.dom ℓ Pt p).denote}
    (c s : ℕ) {B : ℕ} (hc : (atomicPureOps ℓ Pt).cost p = c) (hs : compSz ℓ Pt w p x ≤ s)
    (hb : 1377 * c + 1377 * s ≤ B) : opF p x ≤ B :=
  (qb.ok_pure p x).trans (by rw [hc]; omega)

/-- Pure-op work helpers induced by `PrimQueryBnd.ok_pure` (shared with `OuterDFPrngOpsRecv`). -/
theorem qb_pbytesLit32_le (qb : QB) (bs : List UInt8) (hlen : bs.length = 32) :
    opF (.pbytesLit 32 bs) () ≤ 95000 :=
  qb_pure_const qb 64 3 (by change 32 + bs.length = 64; rw [hlen])
    (by change 1 + ((bs.length + 31) / 32 + 1) = 3; rw [hlen]) (by omega)

theorem qb_pkOfPbytes_le (qb : QB) (bs : List UInt8) (hlen : bs.length = 32) :
    opF .pkOfPbytes bs ≤ 65000 :=
  qb_pure_const qb 33 4 rfl (by change ((bs.length + 31) / 32 + 1) + 2 = 4; rw [hlen]) (by omega)

theorem qb_bytesLit1_le (qb : QB) (b : BitVec 8) : opF (.bytesLit 1 [b]) () ≤ 10000 :=
  qb_pure_const qb 2 3 rfl (by change 1 + (([b].length + 31) / 32 + 1) = 3; simp) (by omega)

theorem qb_bytesLit8_le (qb : QB) : opF (.bytesLit 8 (List.replicate 8 0#8)) () ≤ 28000 :=
  qb_pure_const qb 16 3 rfl
    (by change 1 + ((List.length (List.replicate 8 (0#8 : BitVec 8)) + 31) / 32 + 1) = 3
        rw [List.length_replicate]) (by omega)

theorem qb_bytesAppend8_le (qb : QB) {serB : ℕ} (ser suf : List (BitVec 8))
    (hser : ser.length ≤ serB) (hsuf : suf.length = 8) :
    opF .bytesAppend8 (ser, suf) ≤ 1377 * (2 * (serB / 32)) + 16000 :=
  qb_pure_le qb 2 (2 * (serB / 32) + 8) rfl (by
    have htake : suf.take 8 = suf := List.take_of_length_le (by omega)
    have hlen : (ser ++ suf.take 8).length = ser.length + 8 := by rw [htake, List.length_append, hsuf]
    change (1 + ((ser.length + 31) / 32 + 1) + ((suf.length + 31) / 32 + 1)) +
      (((ser ++ suf.take 8).length + 31) / 32 + 1) ≤ _
    rw [hsuf, hlen]; omega) (by omega)

theorem qb_u32Lit0_le (qb : QB) : opF (.u32Lit 0#32) () ≤ 5000 :=
  qb_pure_const qb 1 2 rfl rfl (by omega)

theorem qb_u8Lit_le (qb : QB) (v : BitVec 8) : opF (.u8Lit v) () ≤ 5000 :=
  qb_pure_const qb 1 2 rfl rfl (by omega)

theorem qb_u64LeBytes_le (qb : QB) (tag : BitVec 64) : opF .u64LeBytes tag ≤ 16000 :=
  qb_pure_const qb 8 3 rfl
    (by have hl : (AtomicPureOp.eval ℓ Pt .u64LeBytes tag).length = 8 := toLEBytes8_length tag
        change 1 + (((AtomicPureOp.eval ℓ Pt .u64LeBytes tag).length + 31) / 32 + 1) = 3; rw [hl])
    (by omega)

theorem qb_bv256Eq_le (qb : QB) (p : BitVec 256 × BitVec 256) : opF .bv256Eq p ≤ 10000 :=
  qb_pure_const qb 2 4 rfl rfl (by omega)

theorem qb_u8Eq_le (qb : QB) (p : BitVec 8 × BitVec 8) : opF .u8Eq p ≤ 8000 :=
  qb_pure_const qb 1 4 rfl rfl (by omega)

theorem qb_pkEq_le (qb : QB) (p : PublicKey × PublicKey) : opF .pkEq p ≤ 12000 :=
  qb_pure_const qb 2 6 rfl rfl (by omega)

theorem qb_u32Eq_le (qb : QB) (p : BitVec 32 × BitVec 32) : opF .u32Eq p ≤ 8000 :=
  qb_pure_const qb 1 4 rfl rfl (by omega)

/-- `pkLitExpr pk` (2 pure ops, zero queries). -/
theorem pkLitExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w) (qb : QB) (P : Env Γ → Prop)
    (pk : PublicKey) :
    SOK P (lRE I hw0 (pkLitExpr ℓ Pt C Dh encPt encT lam pk)) (fun _ y => y = pk) 160000 :=
  (pkLitExpr_sessOK hw pk (qb_pbytesLit32_le qb _ (vecU8_pk_len pk))
    (qb_pkOfPbytes_le qb _ (vecU8_pk_len pk))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `idKeyLitExpr ik` (2 pure ops, zero queries). -/
theorem idKeyLitExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w) (qb : QB) (P : Env Γ → Prop)
    (ik : IdentityKey) :
    SOK P (lRE I hw0 (idKeyLitExpr ℓ Pt C Dh encPt encT lam ik)) (fun _ y => y = ik) 160000 := by
  have hbs : (vecU8 ik.publicKey.bytes).length = 32 := vecU8_pk_len ik.publicKey
  refine liftReE_of_qFree (hw0 := hw0) (idKeyLitExpr ℓ Pt C Dh encPt encT lam ik) rfl
    (fun _ _ _ => by
      dsimp only [idKeyLitExpr, opPure, exprFitsW, Expr.eval]
      have hbf : ValFitsW w (aEnc ℓ Pt) (.base (.pbytes 32)) (vecU8 ik.publicKey.bytes) :=
        valFitsW_le hw (by rw [show (aEnc ℓ Pt (.pbytes 32) _).length = 9 * _ + 1 from
          Computational.Proofs.WordRAM.Native.PqLay.bytes_encode_length _, hbs]) (by norm_num)
      have hio1 : (atomicPureOps ℓ Pt).ioW (.pbytesLit 32 (vecU8 ik.publicKey.bytes)) () = 3 := by
        change 1 + (((vecU8 ik.publicKey.bytes).length + 31) / 32 + 1) = 3; rw [hbs]
      have hio2 : (atomicPureOps ℓ Pt).ioW .idKeyOfPbytes (vecU8 ik.publicKey.bytes) = 4 := by
        change (((vecU8 ik.publicKey.bytes).length + 31) / 32 + 1) + 2 = 4; rw [hbs]
      exact ⟨⟨trivial, hbf, hio1 ▸ fits_opFitsK_mul hw (by norm_num)⟩,
        valFitsW_idKey hw _, hio2 ▸ fits_opFitsK_mul hw (by norm_num)⟩)
    (fun ρ _ _ => Computational.Proofs.ReductionDsl.Fig8Atomic.idKeyLitExpr_eval
      ℓ Pt C Dh encPt encT lam ik ρ)
    (fun _ _ _ => by
      have h1 := qb_pbytesLit32_le qb (vecU8 ik.publicKey.bytes) hbs
      have h2 : opF .idKeyOfPbytes (vecU8 ik.publicKey.bytes) ≤ 65000 :=
        qb_pure_const qb 33 4 rfl (by change ((_ + 31) / 32 + 1) + 2 = 4; rw [hbs]) (by omega)
      change (0 + opF (.pbytesLit 32 (vecU8 ik.publicKey.bytes)) ()) +
        opF .idKeyOfPbytes (vecU8 ik.publicKey.bytes) ≤ 160000
      omega)

/-- `chainGenExpr ck`: runs **two** `.hmacSha256Op 1` queries. -/
theorem chainGenExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w) (qb : QB)
    {P : Env Γ → Prop} {ck : Expr AOp Γ BV256} {Bck : ℕ}
    (hck : SOK P (lRE I hw0 ck) (fun _ _ => True) Bck) :
    SOK P (lRE I hw0 (chainGenExpr ℓ Pt C Dh encPt encT lam ck))
      (fun _ _ => True) (Bck + (2 * qb.qHmac1 + 20000)) :=
  (chainGenExpr_sessOK hw ck hck (qb_bytesLit1_le qb _) (qb_bytesLit1_le qb _)
    (fun k s hs => qb.ok_hmac1 k s hs.le)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- Exact `bytesEq` pure-op helper (`min`-gated at `mB / w`). -/
theorem bytesEq_work_le (qb : QB) (a b : List (BitVec 8)) :
    opF (.bytesEq 32 32) (a, b) ≤ 1377 * (min a.length b.length / w) + 90000 :=
  qb_pure_const qb 64 (min a.length b.length / w + 1) rfl rfl (by omega)

/-- Fast helper: lift any pure zero-work projection `e` (`LiftQFree`, no `op` nodes). -/
theorem liftReE_proj {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop)
    (e : Expr AOp Γ a) (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hf : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hwk : ∀ ρ, P ρ → exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ = 0) :
    SOK P (lRE I hw0 e) (fun ρ y => y = e.eval ρ) 0 :=
  liftReE_of_qFree (hw0 := hw0) e hq hf (fun _ _ _ => rfl) (fun ρ hp _ => by rw [hwk ρ hp])

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem signalMsgParse_cost_io_le {serB : ℕ} (body : List (BitVec 8))
    (hb : body.length ≤ serB + 8) :
    1377 * (atomicPureOps ℓ Pt).cost .signalMsgParse + 1377 * compSz ℓ Pt w .signalMsgParse body ≤
      1377 * (ℓ / 32) + 1377 * (2 * (serB / 32)) + 66000 := by
  have hioLe : (atomicPureOps ℓ Pt).ioW .signalMsgParse body ≤ 2 * (body.length / 32) + 24 := by
    have hioEq : (atomicPureOps ℓ Pt).ioW .signalMsgParse body = ((body.length + 31) / 32 + 1) +
        (ReductionDsl.Ty.opt signalParsedT).io ((atomicPureOps ℓ Pt).eval .signalMsgParse body) := rfl
    cases hres : (atomicPureOps ℓ Pt).eval .signalMsgParse body with
    | none => rw [hioEq, hres]; change ((body.length + 31) / 32 + 1) + 1 ≤ _; omega
    | some parsed =>
      rcases parsed with ⟨⟨v, rk, cnt, pn⟩, ct, pq, addr?⟩
      have hsum := signalMsgParse_eval_sum_le ℓ Pt body hres
      have haio : (ReductionDsl.Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io addr? ≤
          (optBytesLen addr? + 31) / 32 + 2 := by
        cases addr? with
        | none => change 1 ≤ _; dsimp [optBytesLen]; omega
        | some a => change 1 + ((a.length + 31) / 32 + 1) ≤ _; dsimp [optBytesLen]; omega
      rw [hioEq, hres]
      change ((body.length + 31) / 32 + 1) + (1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) +
        (1 + ((ct.length + 31) / 32 + 1) + (1 + ((pq.length + 31) / 32 + 1) +
          (ReductionDsl.Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io addr?)))) ≤ _
      omega
  change 1377 * (ℓ / 32 + 18) + 1377 * (atomicPureOps ℓ Pt).ioW .signalMsgParse body ≤ _
  omega

/-! ### Simple `ckaOpMacro` certificates -/

theorem ckaInitAExpr_ok (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : QB) (P : Env [BV256, .prod IdKey IdKey] → Prop) :
    SOK P (lRE I hw0 (ckaInitAExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (qb.qPtBase + qb.qPtDh) :=
  (ckaInitAExpr_sessOK (ptCap := 768) (fits_const_le hw (by norm_num)) (qb.ok_ptBase ())
    (fun p _ => hPt p) (fun k p _ => qb.ok_ptDh (k, p)) (fun _ _ q _ _ => hPt q)).conseq
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl

theorem ckaInitBExpr_ok (P : Env [BV256, .prod IdKey IdKey] → Prop) :
    SOK P (lRE I hw0 (ckaInitBExpr ℓ Pt C Dh encPt encT lam)) (fun _ _ => True) 0 :=
  ckaInitBExpr_sessOK.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl

theorem ckaSendExpr_ok (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : QB) (P : Env [.prod ckaStT BV256, .prod IdKey IdKey] → Prop) :
    SOK P (lRE I hw0 (ckaSendExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh)) :=
  (ckaSendExpr_sessOK (ptCap := 768) (fits_const_le hw (by norm_num)) (qb.ok_ptBase ())
    (fun p _ => hPt p) (fun k p _ => qb.ok_ptDh (k, p)) (fun _ _ q _ _ => hPt q)).conseq
    (fun ρ _ => by cases (envHd ρ).1 with | inl p => exact hPt p | inr _ => trivial)
    (fun _ _ _ _ => trivial) (by omega)

theorem ckaRecvExpr_ok (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : QB) (P : Env [.prod ckaStT PtT, .prod IdKey IdKey] → Prop) :
    SOK P (lRE I hw0 (ckaRecvExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (max qb.qPtBase qb.qPtDh) :=
  (ckaRecvExpr_sessOK (ptCap := 768) (fits_const_le hw (by norm_num)) (qb.ok_ptBase ())
    (fun p _ => hPt p) (fun k p _ => qb.ok_ptDh (k, p)) (fun _ _ q _ _ => hPt q)).conseq
    (fun ρ _ => hPt (envHd ρ).2) (fun _ _ _ _ => trivial) le_rfl

theorem prngInitExpr_ok (P : Env [BV256, .prod IdKey IdKey] → Prop) :
    SOK P (lRE I hw0 (prngInitExpr ℓ Pt C Dh encPt encT lam)) (fun _ _ => True) 0 :=
  prngInitExpr_sessOK.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl

theorem prngUpExpr_ok (hw : 64 ≤ w) (qb : QB) (P : Env [.prod BV256 PtT, .prod IdKey IdKey] → Prop) :
    SOK P (lRE I hw0 (prngUpExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (qb.qExtractPrf + qb.qRootExpand) :=
  (liftReE_op_grp (hw0 := hw0) .rootExpandPrg
    (liftReE_op_grp (hw0 := hw0) .extractPrfTag (liftReE_var (hw0 := hw0) P .zero)
      (Bq := qb.qExtractPrf) (fun _ x _ _ _ => qb.ok_extractPrf x)
      (fun _ _ y _ _ _ _ => ⟨valFitsW_bv256 hw y, trivial⟩))
    (Bq := qb.qRootExpand) (fun _ x _ _ _ => qb.ok_rootExpand x)
    (fun _ _ y _ _ _ _ => ⟨⟨valFitsW_bv256 hw y.1, valFitsW_bv256 hw y.2⟩, trivial⟩)) <~T (by omega)

theorem fsInitSendExpr_ok (_hw : 64 ≤ w) (P : Env [BV256, .prod IdKey IdKey] → Prop) :
    SOK P (lRE I hw0 (fsInitSendExpr ℓ Pt C Dh encPt encT lam)) (fun _ s => s.2 = 0) 0 :=
  fsInitSendExpr_sessOK.conseq (fun _ _ => trivial) (fun _ _ _ h => by rw [h]) le_rfl

theorem fsInitRecvExpr_ok (_hw : 64 ≤ w) (P : Env [BV256, .prod IdKey IdKey] → Prop) :
    SOK P (lRE I hw0 (fsInitRecvExpr ℓ Pt C Dh encPt encT lam))
      (fun _ s => s.2.1 = 0 ∧ s.2.2 = []) 0 :=
  fsInitRecvExpr_sessOK.conseq (fun _ _ => trivial) (fun _ _ _ h => by rw [h]; exact ⟨rfl, rfl⟩) le_rfl

theorem lamIExpr_ok (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : QB) (P : Env [.unit, .prod IdKey IdKey] → Prop) :
    SOK P (lRE I hw0 (lamIExpr ℓ Pt C Dh encPt encT lam)) (fun _ _ => True) qb.qPtLam :=
  (lamIExpr_sessOK (ptCap := 768) (fits_const_le hw (by norm_num)) (qb.ok_ptLam ())
    (fun p _ => hPt p)).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl

theorem eqPtExpr_ok (qb : QB) (P : Env [.prod PtT PtT, .prod IdKey IdKey] → Prop) :
    SOK P (lRE I hw0 (eqPtExpr ℓ Pt C Dh encPt encT lam)) (fun _ _ => True) qb.qPtEq :=
  (liftReE_op_grp (hw0 := hw0) .ptEq (liftReE_var (hw0 := hw0) P .zero)
    (Bq := qb.qPtEq) (fun _ x _ _ _ => qb.ok_ptEq x)
    (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)) <~T (by omega)

theorem defaultEExpr_ok (hw : 64 ≤ w) (qb : QB) (P : Env [.unit, .prod IdKey IdKey] → Prop) :
    SOK P (lRE I hw0 (defaultEExpr ℓ Pt C Dh encPt encT lam))
      (fun _ e => e.1 = 0 ∧ e.2.1.1 = []) 65000 :=
  (defaultEExpr_sessOK hw (bBL := 50000) (bU64 := 7500) (bBV := 7500)
    (qb_pure_const qb 32 2 rfl
      (by change 1 + ((List.length ([] : List (BitVec 8)) + 31) / 32 + 1) = 2; rfl) (by omega))
    (qb_pure_const qb 2 2 rfl rfl (by omega))
    (qb_pure_const qb 2 2 rfl rfl (by omega))).conseq
    (fun _ _ => trivial) (fun _ _ _ h => by rw [h]; exact ⟨rfl, rfl⟩) (by omega)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem fits_bytesEq_io {hB : ℕ} (hHead : FitsBytesHead w ℓ (2 * hB))
    {s1 s2 : List (BitVec 8)} (h1 : s1.length ≤ hB) (h2 : s2.length ≤ hB) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (s1, s2) + 1)) :=
  fitsBytesHead_io hHead (by
    change (1 + ((s1.length + 31) / 32 + 1) + ((s2.length + 31) / 32 + 1) + 1) + 1 ≤ _; omega)

/-- `eqEExpr` (`lctEqBody`): **pure**, zero queries, **`min`-gated**. -/
theorem eqEExpr_ok (hw : 64 ≤ w) (qb : QB) {P : Env [.prod lctT lctT, .prod IdKey IdKey] → Prop}
    {mB hB : ℕ} (hmin : ∀ ρ, P ρ →
      min (envHd ρ).1.2.1.1.length (envHd ρ).2.2.1.1.length ≤ mB ∧
      (envHd ρ).1.2.1.1.length ≤ hB ∧ (envHd ρ).2.2.1.1.length ≤ hB)
    (hHead : FitsBytesHead w ℓ (2 * hB)) :
    SOK P (lRE I hw0 (eqEExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (1377 * (mB / w) + 120000) := by
  have hio4 : Fits w (opFitsK * w * (4 + 1)) := fits_opFitsK_mul hw (by norm_num)
  refine liftReE_of_qFree (hw0 := hw0) (eqEExpr ℓ Pt C Dh encPt encT lam) rfl
    (fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨⟨_, ⟨s1, _⟩, _⟩, ⟨_, ⟨s2, _⟩, _⟩⟩, _ | ⟨_, _⟩⟩
      have hm := hmin _ hp
      exact ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial,
          fits_bytesEq_io hHead hm.2.1 hm.2.2⟩,
        ⟨⟨⟨trivial, trivial⟩, trivial, hio4⟩, ⟨⟨trivial, trivial⟩, trivial, hio4⟩⟩⟩⟩)
    (fun _ _ _ => trivial)
    (fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨⟨_, ⟨s1, t1⟩, b1⟩, ⟨_, ⟨s2, t2⟩, b2⟩⟩, _ | ⟨_, _⟩⟩
      have hm : min s1.length s2.length ≤ mB ∧ s1.length ≤ hB ∧ s2.length ≤ hB := hmin _ hp
      have hbe := bytesEq_work_le qb s1 s2
      have := Nat.div_le_div_right (c := w) hm.1
      have hb64 : opF .u64Eq (t1, t2) ≤ 10000 := qb_pure_const qb 2 4 rfl rfl (by omega)
      have hb256 := qb_bv256Eq_le qb (b1, b2)
      change 0 + ((0 + opF (.bytesEq 32 32) (s1, s2)) +
        ((0 + opF .u64Eq (t1, t2)) + (0 + opF .bv256Eq (b1, b2)))) ≤ _
      omega)

private theorem div_add_div_le' (a b c : ℕ) : a / c + b / c ≤ (a + b) / c := by
  rcases c with _ | c
  · simp
  · rw [Nat.le_div_iff_mul_le (Nat.succ_pos c), Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a (c + 1)) (Nat.div_mul_le_self b (c + 1))

/-- `eqMExpr`: **pure**, zero queries, **`min`-gated** on both `pq` and `addr?` byte fields. -/
theorem eqMExpr_ok (hw : 64 ≤ w) (qb : QB)
    {P : Env [.prod (.prod lpubT PlainT) (.prod lpubT PlainT), .prod IdKey IdKey] → Prop} {mB hB : ℕ}
    (hmin : ∀ ρ, P ρ →
      let p1 := (envHd ρ).1.1; let p2 := (envHd ρ).2.1
      min p1.2.1.length p2.2.1.length + min (optBytesLen p1.2.2.2) (optBytesLen p2.2.2.2) ≤ mB ∧
      p1.2.1.length ≤ hB ∧ p2.2.1.length ≤ hB ∧
      optBytesLen p1.2.2.2 ≤ hB ∧ optBytesLen p2.2.2.2 ≤ hB)
    (hHead : FitsBytesHead w ℓ (2 * hB)) :
    SOK P (lRE I hw0 (eqMExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (1377 * (3 * (ℓ / 32)) + 1377 * (mB / w) + 230000) := by
  have hio4 : Fits w (opFitsK * w * (4 + 1)) := fits_opFitsK_mul hw (by norm_num)
  refine liftReE_of_qFree (hw0 := hw0) (eqMExpr ℓ Pt C Dh encPt encT lam) rfl
    (fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨⟨⟨_, pq1, _, a1⟩, pl1⟩, ⟨⟨_, pq2, _, a2⟩, pl2⟩⟩, _ | ⟨_, _⟩⟩
      have hm := hmin _ hp
      have hioP : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .plainEq (pl1, pl2) + 1)) :=
        fitsBytesHead_io hHead (by change (1 + (ℓ / 32 + 1) + (ℓ / 32 + 1) + 1) + 1 ≤ _; omega)
      refine ⟨⟨⟨trivial, trivial⟩, trivial, hio4⟩,
        ⟨⟨⟨trivial, trivial⟩, trivial, fits_bytesEq_io hHead hm.2.1 hm.2.2.1⟩,
        ⟨⟨⟨trivial, trivial⟩, trivial, hio4⟩,
        ⟨⟨trivial, ?_⟩, ⟨⟨trivial, trivial⟩, trivial, hioP⟩⟩⟩⟩⟩
      cases a1 with
      | none => cases a2 <;> trivial
      | some x1 =>
        cases a2 with
        | none => trivial
        | some x2 => exact ⟨trivial, ⟨trivial, trivial⟩, trivial,
            fits_bytesEq_io hHead hm.2.2.2.1 hm.2.2.2.2⟩)
    (fun _ _ _ => trivial)
    (fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨⟨⟨pn1, pq1, s1, a1⟩, pl1⟩, ⟨⟨pn2, pq2, s2, a2⟩, pl2⟩⟩, _ | ⟨_, _⟩⟩
      have hm : min pq1.length pq2.length + min (optBytesLen a1) (optBytesLen a2) ≤ mB :=
        (hmin _ hp).1
      have hb1 := qb_u32Eq_le qb (pn1, pn2)
      have h2 := bytesEq_work_le qb pq1 pq2
      have hb3 := qb_bv256Eq_le qb (s1, s2)
      have hb4 : opF .plainEq (pl1, pl2) ≤ 1377 * (3 * (ℓ / 32)) + 10000 :=
        qb_pure_const qb (ℓ / 32 + 2) (1 + (ℓ / 32 + 1) + (ℓ / 32 + 1) + 1) rfl rfl (by omega)
      cases a1 with
      | none =>
        have := Nat.div_le_div_right (c := w) (show min pq1.length pq2.length ≤ mB by
          dsimp [optBytesLen] at hm; omega)
        cases a2 <;> (change (0 + 0) + opF .u32Eq (pn1, pn2) + ((0 + 0) + opF (.bytesEq 32 32) (pq1, pq2) +
          ((0 + 0) + opF .bv256Eq (s1, s2) + ((0 + 0) + ((0 + 0) + opF .plainEq (pl1, pl2))))) ≤ _; omega)
      | some x1 =>
        cases a2 with
        | none =>
          have := Nat.div_le_div_right (c := w) (show min pq1.length pq2.length ≤ mB by
            dsimp [optBytesLen] at hm; omega)
          change (0 + 0) + opF .u32Eq (pn1, pn2) + ((0 + 0) + opF (.bytesEq 32 32) (pq1, pq2) +
            ((0 + 0) + opF .bv256Eq (s1, s2) + ((0 + 0) + ((0 + 0) + opF .plainEq (pl1, pl2))))) ≤ _
          omega
        | some x2 =>
          have h5 := bytesEq_work_le qb x1 x2
          have hd := (div_add_div_le' (min pq1.length pq2.length) (min x1.length x2.length) w).trans
            (Nat.div_le_div_right hm)
          have := Nat.mul_le_mul_left 1377 hd
          change (0 + 0) + opF .u32Eq (pn1, pn2) + ((0 + 0) + opF (.bytesEq 32 32) (pq1, pq2) +
            ((0 + 0) + opF .bv256Eq (s1, s2) + ((0 + (0 + ((0 + 0) + opF (.bytesEq 32 32) (x1, x2)))) +
              ((0 + 0) + opF .plainEq (pl1, pl2))))) ≤ _
          omega)

/-! ### Exact helpers for `fsSendExpr` and `OuterDFPrngOpsRecv.fsRecvExpr_ok` -/

private theorem bits_le_succ' (n : ℕ) : bits n ≤ n + 1 := by
  dsimp only [bits]
  by_cases hn : n = 0
  · subst hn; simp
  · have := Nat.pow_log_le_self 2 hn; have := Nat.lt_two_pow_self (n := Nat.log 2 n); omega

theorem qb_u32OfNat_le (qb : QB) {n : ℕ} (hn : n < 2 ^ 60) : opF .u32OfNat n ≤ 5000 := by
  have hbt : bits n ≤ 60 := by
    dsimp only [bits]; by_cases h0 : n = 0; · subst h0; simp
    · have := Nat.log_lt_of_lt_pow h0 hn; omega
  exact qb_pure_le qb 1 2 rfl (by change bits n / 256 + 2 ≤ 2; omega) (by omega)

theorem qb_signalMsgParse_le (qb : QB) {serB : ℕ} (ser : List (BitVec 8))
    (hser : ser.length ≤ serB) :
    opF .signalMsgParse (ser ++ List.replicate 8 0#8) ≤
      1377 * (ℓ / 32) + 1377 * (2 * (serB / 32)) + 66000 :=
  (qb.ok_pure .signalMsgParse _).trans (signalMsgParse_cost_io_le _
    (by rw [List.length_append, List.length_replicate]; omega))

private theorem qb_bytesLen_le (qb : QB) {capRaw : ℕ} (raw : List (BitVec 8))
    (hr : raw.length ≤ capRaw) :
    opF (.bytesLen 32) raw ≤ 1377 * (capRaw / 32) + 1377 * (capRaw / 256) + 20000 :=
  qb_pure_le qb 8 (capRaw / 32 + capRaw / 256 + 4) rfl (by
    have := bits_le_succ' raw.length
    change ((raw.length + 31) / 32 + 1) + (bits raw.length / 256 + 1) ≤ _; omega) (by omega)

private theorem qb_bytesTake_le (qb : QB) {capRaw : ℕ} (n : ℕ) (raw : List (BitVec 8))
    (hn : n ≤ capRaw) (hr : raw.length ≤ capRaw) :
    opF (.bytesTake 32) (n, raw) ≤ 1377 * (2 * (capRaw / 32)) + 1377 * (capRaw / 256) + 60000 :=
  qb_pure_le qb 33 (2 * (capRaw / 32) + capRaw / 256 + 7) rfl (by
    have := bits_le_succ' n; have := (List.length_take_le' n raw).trans hr
    change (1 + (bits n / 256 + 1) + ((raw.length + 31) / 32 + 1)) +
      (((raw.take n).length + 31) / 32 + 1) ≤ _; omega) (by omega)

private theorem qb_bytesDrop_le (qb : QB) {capRaw : ℕ} (n : ℕ) (raw : List (BitVec 8))
    (hne : n = raw.length - 8) (hr : raw.length ≤ capRaw) :
    opF (.bytesDrop 32) (n, raw) ≤ 1377 * (capRaw / 32) + 1377 * (capRaw / 256) + 60000 :=
  qb_pure_le qb 33 (capRaw / 32 + capRaw / 256 + 7) rfl (by
    have := bits_le_succ' n
    have : (raw.drop n).length ≤ 8 := by rw [List.length_drop, hne]; omega
    change (1 + (bits n / 256 + 1) + ((raw.length + 31) / 32 + 1)) +
      (((raw.drop n).length + 31) / 32 + 1) ≤ _; omega) (by omega)

private theorem qb_bytesTakeK8_le (qb : QB) (bs : List (BitVec 8)) (hbs : bs.length ≤ 8) :
    opF (.bytesTakeK 32 8) bs ≤ 62000 :=
  qb_pure_le qb 40 4 rfl (by
    have := List.length_take_le 8 bs
    change ((bs.length + 31) / 32 + 1) + (((bs.take 8).length + 31) / 32 + 1) ≤ 4; omega) (by omega)

private theorem qb_bytesToU64Le_le (qb : QB) (bs : List (BitVec 8)) (hbs : bs.length ≤ 8) :
    opF .bytesToU64Le bs ≤ 17000 :=
  qb_pure_le qb 8 3 rfl
    (by change ((bs.length + 31) / 32 + 1) + 1 ≤ 3; omega) (by omega)

/-- Joint `aeadDecExpr` conservation bound (`verifyMac + bytesEq pq + optBytesEq ad + aes256CbcDec`)
shared with `OuterDFPrngOpsRecv.fsRecvExpr_ok`. -/
theorem qb_aeadDec_joint_le (qb : QB) {serB : ℕ} (ser : List (BitVec 8)) (tag : BitVec 64)
    (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8))) (pqPub : List (BitVec 8))
    (adPub? : Option (List (BitVec 8))) (idS idR : IdentityKey) (macKey encKey : BitVec 256)
    (iv : BitVec 128) (hser : ser.length ≤ serB)
    (hsum : ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8) :
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgVerifyMac)))), rfl⟩)
        (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
      opF (.bytesEq 32 32) (pqP, pqPub) +
      (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b => opF (.bytesEq 32 32) (a, b)) +
      Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcDec)))), rfl⟩) (encKey, (iv, ct)) ≤
    1377 * ((serB + 8) / w) + (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) +
      qb.qMacBase + qb.qAesDecBase + 180000 := by
  have hMac := qb.ok_mac (ser ++ toLEBytes 8 tag) adP? idS idR macKey
  rw [List.length_append, toLEBytes8_length] at hMac
  have hPq : opF (.bytesEq 32 32) (pqP, pqPub) ≤ 1377 * (pqP.length / w) + 90000 :=
    (bytesEq_work_le qb pqP pqPub).trans
      (by have := Nat.div_le_div_right (c := w) (Nat.min_le_left pqP.length pqPub.length); omega)
  have hAd : (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
      opF (.bytesEq 32 32) (a, b)) ≤ 1377 * (optBytesLen adP? / w) + 90000 := by
    cases adP? with
    | none => exact Nat.zero_le _
    | some a =>
      cases adPub? with
      | none => exact Nat.zero_le _
      | some b =>
        exact (bytesEq_work_le qb a b).trans (by
          have := Nat.div_le_div_right (c := w) (Nat.min_le_left a.length b.length)
          change _ ≤ 1377 * (a.length / w) + 90000; omega)
  have hDec := qb.ok_aesDec encKey iv ct
  have hdivSum := (div_add_div_le' pqP.length (optBytesLen adP?) w).trans
    (Nat.div_le_div_right (show pqP.length + optBytesLen adP? ≤ serB + 8 by omega))
  set M := max qb.qMacSlope qb.qAesDecSlope
  have hSlope : qb.qMacSlope * (ser.length + 8 + optBytesLen adP?) + qb.qAesDecSlope * ct.length ≤
      (qb.qMacSlope + M) * (serB + 8) := by
    have : qb.qMacSlope * (ser.length + 8) ≤ qb.qMacSlope * (serB + 8) :=
      Nat.mul_le_mul_left _ (by omega)
    have : qb.qMacSlope * optBytesLen adP? ≤ M * optBytesLen adP? :=
      Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    have : qb.qAesDecSlope * ct.length ≤ M * ct.length :=
      Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
    have : M * (optBytesLen adP? + ct.length) ≤ M * (serB + 8) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  omega

/-- **`fsSendExpr` (CKAOp `.fsSend`)**: 1× `chainGenExpr` (`2 * qHmac1`) + 1× `aeadEncExpr`. -/
theorem fsSendExpr_ok (hw : 64 ≤ w) (qb : QB) {capEnc capRaw pqB addrB : ℕ}
    (pa : PrimAnsOk C K Dh encPt encT decT lam I hw0 A capEnc capRaw)
    {P : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] → Prop}
    (hidx : ∀ ρ, P ρ → (envHd ρ).1.2 + 1 < 2 ^ 60)
    (hpub : ∀ ρ, P ρ → (envHd ρ).2.2.1.2.1.length ≤ pqB ∧
      optBytesLen (envHd ρ).2.2.1.2.2.2 ≤ addrB)
    (hHead : FitsBytesHead w ℓ (max (capEnc + pqB + addrB) capRaw)) :
    SOK P (lRE I hw0 (fsSendExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ res => res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
        res.2.2.1.1.length ≤ capRaw)
      ((2 * qb.qHmac1 + 20000) + (qb.qDerive + qb.qAesEnc + max 160000 qb.qPtEnc +
          (qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase) +
          1377 * (6 * (capRaw / 32)) + 260000)) :=
  (fsSendExpr_core hw (PtPre := fun _ => True) (IdxPre := fun n => n < 2 ^ 60)
    (pqCap := pqB) (adCap := addrB) (ctCap := capEnc) (rawCap := capRaw)
    (bSigEnc := qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase)
    (fitsBytesHead_bytes hw hHead (by omega)) (fitsBytesHead_bytes hw hHead (by omega))
    (fitsBytesHead_io hHead (by have := Nat.min_le_right (w / 256) ((capRaw + 1) / 256); omega))
    (qb_bytesLit1_le qb _) (qb_bytesLit1_le qb _) (fun k s hs => qb.ok_hmac1 k s hs.le)
    (qb_u32Lit0_le qb) qb.ok_derive qb.ok_aesEnc pa.aesEnc_len
    (qb_pbytesLit32_le qb _ (vecU8_pk_len dummyKey)) (qb_pkOfPbytes_le qb _ (vecU8_pk_len dummyKey))
    (fun p _ => qb.ok_ptEnc p) (qb_u8Lit_le qb currentVersion) (fun _ _ hn => qb_u32OfNat_le qb hn)
    (fun hdr ct pq ad? idS idR mk hct hpq had =>
      (qb.ok_sigEnc hdr ct pq ad? idS idR mk).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hct hpq) had)) _))
    pa.sigEnc_len (qb_bytesLen_le qb) (qb_bytesTake_le qb) (qb_bytesDrop_le qb)
    (qb_bytesTakeK8_le qb) (qb_bytesToU64Le_le qb)).conseq
    (fun ρ h => ⟨fits_mono (le_of_lt (hidx ρ h)) (fits_const_le hw (by norm_num)),
      Nat.lt_of_le_of_lt (Nat.le_succ _) (hidx ρ h),
      by rcases ρ with _ | ⟨⟨_, ⟨_, x⟩, _⟩, _⟩; cases x <;> trivial,
      (hpub ρ h).1, (hpub ρ h).2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (by
      have : 4 * (capRaw / 256) ≤ capRaw / 32 := by omega
      omega)

/-- Exact `≤ 489 * n + 15000` wire-slope witness for `OuterDFPrngOpsRecv.fsRecvExpr_ok`. -/
theorem fsRecv_n_slope_exact {w serB n : ℕ} (hw : 64 ≤ w) (hser : 9 * serB ≤ 2 * n) :
    1377 * (10 * (serB / 32)) + 1377 * ((serB + 8) / w) + (873 + max 873 873) * (serB + 8) ≤
      489 * n + 15000 := by
  have := Nat.div_le_div_left (a := serB + 8) hw (by norm_num)
  rw [max_self]; omega

end Fig8Macros

/-! ## §5. `PRNG` Challenger Query Weight Bundle -/

/-- Parametric challenger query weight bundle for `prngTargetIface ℓ Pt`. -/
structure PrngChalBnd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)))
    where
  qBound : PRNGTag → ℕ
  ok : ∀ g x, Wd.q (.inr (.inr g)) x ≤ qBound g

end Computational.Proofs.WordRAM.Session.OuterDFPrngOps
