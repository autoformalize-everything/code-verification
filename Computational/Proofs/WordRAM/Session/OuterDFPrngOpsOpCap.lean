/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaOpMacro and fSortCKA appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts  -- proof-setup: allow-public-import ckaTagTightXQ and ckaSrcSig appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK  -- proof-setup: allow-public-import CkaOpCerts appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import EngineWordFit appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import PrimAnsOk, PrimQueryBnd, PrngChalBnd, FitsBytesHead, and optBytesLen appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv  -- proof-setup: allow-public-import ckaOpMacro_fsReceive_ok appears in exported proofs
public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerDFXI, outerDFXS, outerDFXF, and outerPrimCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessAnsPred_opCap, mkSessQueryCodeOfChal_opCap, and family *_opCap aliases appear in exported signatures

/-!
# Per-`SessOp` `PrimAnsOk`, `PrimQueryBnd`, & Concrete `ShiftedCkaOpCerts` (`OuterDFPrngOpsOpCap`)

**Not trusted.** Bridges the game-parametric `ckaOpMacro` / `prngSampMacro` / `prngQueryMacro`
certificate suite in `OuterDFPrngOps` + `OuterDFPrngOpsRecv` and `ShiftedCkaOpCerts` in
`OuterDFCkaShiftedSOK` to the per-`SessOp` answer predicate (`sessAnsPred_opCap`) and per-`SessOp`
`QueryCode` (`mkSessQueryCodeOfChal_opCap`) of `SessOpAnsCap`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG FsG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits OracleRangeCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (CKATag FSAEADTag Iface atomicSessionOps atomicSig ckaTargetIface fsRecvStT
  fsSendStT fsaeadHeaderIface lctT lpubT prngTargetIface)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length
  encode_sum_inl encode_sum_inr encode_unit_length)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length
  encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessBaseWireBij sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSessQueryCode_tight_chal_le
  ckaTagTightXQ)
open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (CkaOpCerts)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
  (prngSessQueryCode_tight_chal_XQ_le)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimAnsOk PrimQueryBnd
  PrngChalBnd ckaInitAExpr_ok ckaInitBExpr_ok ckaRecvExpr_ok ckaSendExpr_ok encode_idKey_length
  encode_opt_bv_length encode_opt_bytes_le eqPtExpr_ok fsInitRecvExpr_ok fsInitSendExpr_ok
  fsRecv_n_slope_exact fsSendExpr_ok lamIExpr_ok optBytesLen primAnsOk_of_sessWireAnsA
  prngInitExpr_ok prngUpExpr_ok sessOpTag_len_grp sessOpTag_len_ptEnc sessOpTag_len_samplePt
  sessOpTag_len_sym_hmac1 sessOpTag_len_sym_nonHmac)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv (ckaOpMacro_fsReceive_ok)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap fsChalAnsA_opCap fsSessQueryCode_opCap mkSessQueryCodeOfChal_opCap
  mkSessQueryCodeOfChal_opCap_prim_XQ_le prngChalAnsA_opCap prngSessQueryCode_opCap
  sessAnsPred_opCap sessOpAnsCap)

local notation:25 h:25 " <~ " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ hq => hq) hB
local notation:25 h:25 " <~T " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB

/-! ## §1. `PrimAnsOk` for `sessAnsPred_opCap` (`primAnsOk_of_sessAnsPred_opCap`) -/

section PrimAnsOpCap

/-- Tight per-message byte-length cap `(18 * ℓ + 2 ^ 14) / 9 = 2 * ℓ + 1820` on `.aes256CbcEnc`
and `.signalMsgEncode` answers under `sessOpAnsCap ℓ`. -/
@[expose] def sessOpByteCap (ℓ : ℕ) : ℕ := (18 * ℓ + 2 ^ 14) / 9

theorem sessOpByteCap_eq (ℓ : ℕ) : sessOpByteCap ℓ = 2 * ℓ + 1820 := by
  dsimp only [sessOpByteCap]; omega

/-- Monotonicity of `PrimAnsOk` in `(capEnc, capRaw)`. -/
theorem PrimAnsOk.mono {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {capEnc capEnc' capRaw capRaw' : ℕ} (h : PrimAnsOk C K Dh encPt encT decT lam I hw0 A capEnc capRaw)
    (hEnc : capEnc ≤ capEnc') (hRaw : capRaw ≤ capRaw') :
    PrimAnsOk C K Dh encPt encT decT lam I hw0 A capEnc' capRaw' where
  aesEnc_len x y hy := (h.aesEnc_len x y hy).trans hEnc
  sigEnc_len x y hy := (h.sigEnc_len x y hy).trans hRaw

/-- **Universal `PrimAnsOk` for `sessAnsPred_opCap`.** -/
theorem primAnsOk_of_sessAnsPred_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w) (capOp : SessOp → ℕ)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop) :
    PrimAnsOk C K Dh encPt encT decT lam I hw0
      (sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI capOp A_chal)
      (capOp (.sym .aes256CbcEnc) / 9) (capOp (.sym .signalMsgEncode) / 9) where
  aesEnc_len x y hy :=
    (primAnsOk_of_sessWireAnsA (cap := capOp (.sym .aes256CbcEnc)) C K Dh encPt encT decT lam
      hI hw0).aesEnc_len x y hy
  sigEnc_len x y hy :=
    (primAnsOk_of_sessWireAnsA (cap := capOp (.sym .signalMsgEncode)) C K Dh encPt encT decT lam
      hI hw0).sigEnc_len x y hy

theorem primAnsOk_cka_opCap {ℓ w capChal : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (hw0 : 0 < w) :
    PrimAnsOk C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
      (ckaChalAnsA_opCap (sessOpAnsCap ℓ) capChal) (sessOpByteCap ℓ) (sessOpByteCap ℓ) :=
  primAnsOk_of_sessAnsPred_opCap C K Dh encPt encT decT lam (ckaWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) _

theorem primAnsOk_prng_opCap {ℓ w capChal : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (hw0 : 0 < w) :
    PrimAnsOk C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
      (prngChalAnsA_opCap (sessOpAnsCap ℓ) capChal) (sessOpByteCap ℓ) (sessOpByteCap ℓ) :=
  primAnsOk_of_sessAnsPred_opCap C K Dh encPt encT decT lam (prngWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) _

theorem primAnsOk_fs_opCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (capTag : FSAEADTag → ℕ) : PrimAnsOk C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (fsChalAnsA_opCap w (sessOpAnsCap ℓ) capTag capNat) (sessOpByteCap ℓ) (sessOpByteCap ℓ) :=
  primAnsOk_of_sessAnsPred_opCap C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) _

end PrimAnsOpCap

/-! ## §2. `PrimQueryBnd` for `mkSessQueryCodeOfChal_opCap` (`primQueryBnd_of_sessDynKit_opCap`) -/

section PrimQueryOpCap

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "sWB" => sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I
local notation "primXQ_le" => mkSessQueryCodeOfChal_opCap_prim_XQ_le
  (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

/-- **Per-`SessOp` `PrimQueryBnd` for `sessDynKit` paired with `mkSessQueryCodeOfChal_opCap`.** -/
@[expose] noncomputable def primQueryBnd_of_sessDynKit_opCap
    (hI : WireBij W I) (hw0 : 0 < w) (capOp : SessOp → ℕ) (chalQC : QueryCode I) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred (reSampI sBaseI (sReFn hw0))} (hfin : GsuppFiniteAll (reSampI sBaseI (sReFn hw0)) A)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) : PrimQueryBnd C K Dh encPt encT decT lam I hw0
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (mkSessQueryCodeOfChal_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hI w hw0 capOp chalQC)).W where
  qPtEnc := 3002 * capOp .ptEnc + w + 90000
  qHmac1 := 3002 * capOp (.sym (.hmacSha256Op 1)) + w + 40000
  qDerive := 3002 * capOp (.sym .deriveMsgKeys) + w + 70000
  qAesEnc := 776 * ℓ + 3002 * capOp (.sym .aes256CbcEnc) + w + 50000
  qSigEncBase := 3002 * capOp (.sym .signalMsgEncode) + w + 130000
  qSigEncSlope := 873
  qMacBase := 3002 * capOp (.sym .signalMsgVerifyMac) + w + 90000
  qMacSlope := 873
  qAesDecBase := 3002 * capOp (.sym .aes256CbcDec) + w + 50000
  qAesDecSlope := 873
  qPtBase := 3002 * capOp (.grp .ptBase) + w + 15000
  qPtLam := 3002 * capOp (.grp .ptLam) + w + 15000
  qPtDh := 3002 * capOp (.grp .ptDh) + w + 115000
  qExtractPrf := 3002 * capOp (.grp .extractPrfTag) + w + 115000
  qRootExpand := 3002 * capOp (.grp .rootExpandPrg) + w + 40000
  qPtEq := 3002 * capOp (.grp .ptEq) + w + 165000
  qSamplePt := 3002 * capOp .samplePt + w + 15000
  ok_pure _ _ := le_rfl
  ok_ptEnc x := by
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), rfl⟩) .ptEnc rfl x
    have hlen : (BitCodec.encode ((sWB hI).toQ (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), rfl⟩) x)).length ≤ 809 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.ptEnc, x⟩ : (sessPrimSpec ℓ Pt + W).Domain)).length ≤ 809
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode SessOp.ptEnc ++ BitCodec.encode (α := Pt) x).length + 1 ≤ 809
      rw [List.length_append]; have := sessOpTag_len_ptEnc; have := hPt x; omega
    exact h.trans (by omega)
  ok_hmac1 ck bs hbs := by
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op 1))))), rfl⟩)
      (.sym (.hmacSha256Op 1)) rfl (ck, bs)
    have hlen : (BitCodec.encode ((sWB hI).toQ
        (.inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op 1))))), rfl⟩) (ck, bs))).length ≤ 310 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.sym (.hmacSha256Op 1), (ck, bs)⟩ :
        (sessPrimSpec ℓ Pt + W).Domain)).length ≤ 310
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode (SessOp.sym (.hmacSha256Op 1)) ++ BitCodec.encode (ck, bs)).length + 1 ≤ 310
      simp only [List.length_append, encode_prod_length]
      have := sessOpTag_len_sym_hmac1; have := encode_bitVec_length ck; have := encode_bytes_length bs; omega
    exact h.trans (by omega)
  ok_derive x := by
    rcases x with ⟨seed, idx, salt⟩
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inl (.inr (.inr .deriveMsgKeys)))), rfl⟩)
      (.sym .deriveMsgKeys) rfl (seed, idx, salt)
    have hlen : (BitCodec.encode ((sWB hI).toQ
        (.inl ⟨.inl (.inl (.inl (.inr (.inr .deriveMsgKeys)))), rfl⟩) (seed, idx, salt))).length ≤ 590 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.sym .deriveMsgKeys, (seed, idx, salt)⟩ :
        (sessPrimSpec ℓ Pt + W).Domain)).length ≤ 590
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode (SessOp.sym .deriveMsgKeys) ++ BitCodec.encode (seed, idx, salt)).length + 1 ≤ 590
      simp only [List.length_append, encode_prod_length]
      have := sessOpTag_len_sym_nonHmac .deriveMsgKeys (fun _ hc => by cases hc)
      have := encode_bitVec_length seed; have := encode_bitVec_length idx
      have := encode_opt_bv_length salt; omega
    exact h.trans (by omega)
  ok_aesEnc x := by
    rcases x with ⟨k, iv, m⟩
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcEnc)))), rfl⟩)
      (.sym .aes256CbcEnc) rfl (k, iv, m)
    have hlen : (BitCodec.encode ((sWB hI).toQ
        (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcEnc)))), rfl⟩) (k, iv, m))).length ≤ 8 * ℓ + 430 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.sym .aes256CbcEnc, (k, iv, m)⟩ :
        (sessPrimSpec ℓ Pt + W).Domain)).length ≤ 8 * ℓ + 430
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode (SessOp.sym .aes256CbcEnc) ++ BitCodec.encode (k, iv, m)).length + 1 ≤ 8 * ℓ + 430
      simp only [List.length_append, encode_prod_length]
      have := sessOpTag_len_sym_nonHmac .aes256CbcEnc (fun _ hc => by cases hc)
      have := encode_bitVec_length k; have := encode_bitVec_length iv; have := encode_plain_length ℓ m; omega
    exact h.trans (by omega)
  ok_sigEnc hdr ct pq addr idA idB mk := by
    rcases hdr with ⟨ver, rk, cnt, prev⟩
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgEncode)))), rfl⟩)
      (.sym .signalMsgEncode) rfl ((ver, rk, cnt, prev), ct, pq, addr, idA, idB, mk)
    have hlen : (BitCodec.encode ((sWB hI).toQ
        (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgEncode)))), rfl⟩)
        ((ver, rk, cnt, prev), ct, pq, addr, idA, idB, mk))).length ≤
        9 * (ct.length + pq.length + optBytesLen addr) + 1200 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.sym .signalMsgEncode,
        ((ver, rk, cnt, prev), ct, pq, addr, idA, idB, mk)⟩ : (sessPrimSpec ℓ Pt + W).Domain)).length ≤ _
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode (SessOp.sym .signalMsgEncode) ++
        BitCodec.encode ((ver, rk, cnt, prev), ct, pq, addr, idA, idB, mk)).length + 1 ≤ _
      simp only [List.length_append, encode_prod_length]
      have := encode_bitVec_length ver; have := encode_publicKey_length rk
      have := encode_bitVec_length cnt; have := encode_bitVec_length prev
      have := encode_bytes_length ct; have := encode_bytes_length pq
      have := encode_idKey_length idA; have := encode_idKey_length idB; have := encode_bitVec_length mk
      have := sessOpTag_len_sym_nonHmac .signalMsgEncode (fun _ hc => by cases hc)
      have := encode_opt_bytes_le addr; omega
    exact h.trans (by omega)
  ok_mac wire addr idA idB mk := by
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgVerifyMac)))), rfl⟩)
      (.sym .signalMsgVerifyMac) rfl (wire, addr, idA, idB, mk)
    have hlen : (BitCodec.encode ((sWB hI).toQ
        (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgVerifyMac)))), rfl⟩)
        (wire, addr, idA, idB, mk))).length ≤ 9 * (wire.length + optBytesLen addr) + 820 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.sym .signalMsgVerifyMac,
        (wire, addr, idA, idB, mk)⟩ : (sessPrimSpec ℓ Pt + W).Domain)).length ≤ _
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode (SessOp.sym .signalMsgVerifyMac) ++
        BitCodec.encode (wire, addr, idA, idB, mk)).length + 1 ≤ _
      simp only [List.length_append, encode_prod_length]
      have := encode_bytes_length wire; have := encode_idKey_length idA
      have := encode_idKey_length idB; have := encode_bitVec_length mk
      have := sessOpTag_len_sym_nonHmac .signalMsgVerifyMac (fun _ hc => by cases hc)
      have := encode_opt_bytes_le addr; omega
    exact h.trans (by omega)
  ok_aesDec k iv ct := by
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcDec)))), rfl⟩)
      (.sym .aes256CbcDec) rfl (k, iv, ct)
    have hlen : (BitCodec.encode ((sWB hI).toQ
        (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcDec)))), rfl⟩) (k, iv, ct))).length ≤
        9 * ct.length + 430 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.sym .aes256CbcDec, (k, iv, ct)⟩ :
        (sessPrimSpec ℓ Pt + W).Domain)).length ≤ _
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode (SessOp.sym .aes256CbcDec) ++ BitCodec.encode (k, iv, ct)).length + 1 ≤ _
      simp only [List.length_append, encode_prod_length]
      have := sessOpTag_len_sym_nonHmac .aes256CbcDec (fun _ hc => by cases hc)
      have := encode_bitVec_length k; have := encode_bitVec_length iv; have := encode_bytes_length ct; omega
    exact h.trans (by omega)
  ok_ptBase x := by
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inr .ptBase)), rfl⟩) (.grp .ptBase) rfl x
    have hlen : (BitCodec.encode ((sWB hI).toQ (.inl ⟨.inl (.inl (.inr .ptBase)), rfl⟩) x)).length ≤ 41 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.grp .ptBase, x⟩ : (sessPrimSpec ℓ Pt + W).Domain)).length ≤ 41
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode (SessOp.grp .ptBase) ++ BitCodec.encode (α := Unit) x).length + 1 ≤ 41
      erw [List.length_append, encode_unit_length]; have := sessOpTag_len_grp .ptBase; omega
    exact h.trans (by omega)
  ok_ptLam x := by
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inr .ptLam)), rfl⟩) (.grp .ptLam) rfl x
    have hlen : (BitCodec.encode ((sWB hI).toQ (.inl ⟨.inl (.inl (.inr .ptLam)), rfl⟩) x)).length ≤ 41 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.grp .ptLam, x⟩ : (sessPrimSpec ℓ Pt + W).Domain)).length ≤ 41
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode (SessOp.grp .ptLam) ++ BitCodec.encode (α := Unit) x).length + 1 ≤ 41
      erw [List.length_append, encode_unit_length]; have := sessOpTag_len_grp .ptLam; omega
    exact h.trans (by omega)
  ok_ptDh x := by
    rcases x with ⟨sk, p⟩
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inr .ptDh)), rfl⟩) (.grp .ptDh) rfl (sk, p)
    have hlen : (BitCodec.encode ((sWB hI).toQ (.inl ⟨.inl (.inl (.inr .ptDh)), rfl⟩) (sk, p))).length ≤ 1065 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.grp .ptDh, (sk, p)⟩ : (sessPrimSpec ℓ Pt + W).Domain)).length ≤ 1065
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode (SessOp.grp .ptDh) ++ BitCodec.encode (sk, p)).length + 1 ≤ 1065
      simp only [List.length_append, encode_prod_length]
      have := sessOpTag_len_grp .ptDh; have := encode_bitVec_length sk; have := hPt p; omega
    exact h.trans (by omega)
  ok_extractPrf x := by
    rcases x with ⟨sk, p⟩
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inr .extractPrfTag)), rfl⟩)
      (.grp .extractPrfTag) rfl (sk, p)
    have hlen : (BitCodec.encode ((sWB hI).toQ (.inl ⟨.inl (.inl (.inr .extractPrfTag)), rfl⟩) (sk, p))).length ≤ 1065 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.grp .extractPrfTag, (sk, p)⟩ :
        (sessPrimSpec ℓ Pt + W).Domain)).length ≤ 1065
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode (SessOp.grp .extractPrfTag) ++ BitCodec.encode (sk, p)).length + 1 ≤ 1065
      simp only [List.length_append, encode_prod_length]
      have := sessOpTag_len_grp .extractPrfTag; have := encode_bitVec_length sk; have := hPt p; omega
    exact h.trans (by omega)
  ok_rootExpand x := by
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inr .rootExpandPrg)), rfl⟩)
      (.grp .rootExpandPrg) rfl x
    have hlen : (BitCodec.encode ((sWB hI).toQ (.inl ⟨.inl (.inl (.inr .rootExpandPrg)), rfl⟩) x)).length ≤ 297 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.grp .rootExpandPrg, x⟩ :
        (sessPrimSpec ℓ Pt + W).Domain)).length ≤ 297
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode (SessOp.grp .rootExpandPrg) ++ BitCodec.encode (α := BitVec 256) x).length + 1 ≤ 297
      rw [List.length_append]; have := encode_bitVec_length x; have := sessOpTag_len_grp .rootExpandPrg; omega
    exact h.trans (by omega)
  ok_ptEq x := by
    rcases x with ⟨a, b⟩
    have h := primXQ_le hI hw0 capOp chalQC (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (.grp .ptEq) rfl (a, b)
    have hlen : (BitCodec.encode ((sWB hI).toQ (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (a, b))).length ≤ 1580 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.grp .ptEq, (a, b)⟩ : (sessPrimSpec ℓ Pt + W).Domain)).length ≤ 1580
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode (SessOp.grp .ptEq) ++ BitCodec.encode (a, b)).length + 1 ≤ 1580
      simp only [List.length_append, encode_prod_length]
      have := sessOpTag_len_grp .ptEq; have := hPt a; have := hPt b; omega
    exact h.trans (by omega)
  ok_samplePt x := by
    have h := primXQ_le hI hw0 capOp chalQC (.inr (.inl ⟨.base .pt, rfl⟩)) .samplePt rfl x
    have hlen : (BitCodec.encode ((sWB hI).toQ (.inr (.inl ⟨.base .pt, rfl⟩)) x)).length ≤ 41 := by
      change (BitCodec.encode (Sum.inl ⟨SessOp.samplePt, ()⟩ : (sessPrimSpec ℓ Pt + W).Domain)).length ≤ 41
      rw [encode_sum_inl, List.length_cons]
      change (BitCodec.encode SessOp.samplePt ++ BitCodec.encode ()).length + 1 ≤ 41
      rw [List.length_append, encode_unit_length]; have := sessOpTag_len_samplePt; omega
    exact h.trans (by omega)

/-- Closed equations for all 17 `PrimQueryBnd` parameters of `primQueryBnd_of_sessDynKit_opCap`
at `capOp = sessOpAnsCap ℓ`. -/
theorem primQueryBnd_opCap_eqs (hI : WireBij W I) (hw0 : 0 < w) (chalQC : QueryCode I)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {A : AnsPred (reSampI sBaseI (sReFn hw0))}
    (hfin : GsuppFiniteAll (reSampI sBaseI (sReFn hw0)) A) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    let qb := primQueryBnd_of_sessDynKit_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI hw0 (sessOpAnsCap ℓ) chalQC hw64 hw192 hfin hPt
    qb.qPtEnc = 3164048 + w ∧
    qb.qHmac1 = 3114048 + w ∧
    qb.qDerive = 3144048 + w ∧
    qb.qAesEnc = 54812 * ℓ + 49234768 + w ∧
    qb.qSigEncBase = 54036 * ℓ + 49314768 + w ∧
    qb.qSigEncSlope = 873 ∧
    qb.qMacBase = 3164048 + w ∧
    qb.qMacSlope = 873 ∧
    qb.qAesDecBase = 54036 * ℓ + 49234768 + w ∧
    qb.qAesDecSlope = 873 ∧
    qb.qPtBase = 3089048 + w ∧
    qb.qPtLam = 3089048 + w ∧
    qb.qPtDh = 3189048 + w ∧
    qb.qExtractPrf = 3189048 + w ∧
    qb.qRootExpand = 3114048 + w ∧
    qb.qPtEq = 3239048 + w ∧
    qb.qSamplePt = 3089048 + w := by
  dsimp only [primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end PrimQueryOpCap

/-! ### Family specializations (`cka`, `prng`, `fs`, `df`, `f8`) & challenger query bridges -/

section FamilyOpCap

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Concrete `PrimQueryBnd` for `ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap`. -/
@[expose] noncomputable def primQueryBnd_cka_opCap [Inhabited Pt]
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0) A)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)).W :=
  primQueryBnd_of_sessDynKit_opCap (ckaWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) _ hw64 hw192 hfin hPt

/-- Concrete `PrimQueryBnd` for `prngSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap`. -/
@[expose] noncomputable def primQueryBnd_prng_opCap
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0) A)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    PrimQueryBnd C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)).W :=
  primQueryBnd_of_sessDynKit_opCap (prngWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) _ hw64 hw192 hfin hPt

/-- Concrete `PrimQueryBnd` for `fsSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) capTag capNat`. -/
@[expose] noncomputable def primQueryBnd_fs_opCap {capNat : ℕ}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (capTag : FSAEADTag → ℕ) {A : AnsPred
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0) A)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag capNat)).W :=
  primQueryBnd_of_sessDynKit_opCap (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) _ hw64 hw192 hfin hPt

/-- Challenger `.XQ + 6` bound on `ckaSessQueryCode_opCap`. -/
theorem ckaSessQueryCode_opCap_chal_le [Inhabited Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {capChal : ℕ} (hw0 : 0 < w) (capOp : SessOp → ℕ) (g₀ : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g₀).denote) :
    (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 capOp capChal).XQ (.inr (.inr g₀)) x + 6 ≤
      ckaTagTightXQ w capChal g₀ :=
  ckaSessQueryCode_tight_chal_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (cap := capChal) hw0 g₀ x

/-- `PrngChalBnd` for `prngSessQueryCode_opCap`. -/
@[expose] noncomputable def prngChalBnd_of_opCap {capChal : ℕ}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (capOp : SessOp → ℕ)
    {A : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)}
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0) A)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) : PrngChalBnd C K Dh encPt encT decT lam hw0
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capChal)).W where
  qBound _ := 2002 * capChal + w + 82000
  ok g x := by
    have h := prngSessQueryCode_tight_chal_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (cap := capChal) (w := w) hw0 g x
    have hlen : (BitCodec.encode (.inr ((prngWireBij ℓ Pt).toQ g x) :
        (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length ≤ 776 := by
      rw [encode_sum_inr, List.length_cons]
      cases g with
      | process =>
        cases x with
        | none => change ([false, false, false, false] : List Bool).length + 1 ≤ 776; decide
        | some p =>
          have := hPt p
          change (false :: false :: false :: true :: BitCodec.encode (α := Pt) p).length + 1 ≤ 776
          simp only [List.length_cons]; omega
      | challPrng =>
        cases x with
        | none => change ([false, false, true, false] : List Bool).length + 1 ≤ 776; decide
        | some p =>
          have := hPt p
          change (false :: false :: true :: true :: BitCodec.encode (α := Pt) p).length + 1 ≤ 776
          simp only [List.length_cons]; omega
      | challPrf =>
        have := hPt (x : Pt)
        change (false :: true :: BitCodec.encode (α := Pt) x).length + 1 ≤ 776
        simp only [List.length_cons]; omega
      | corr =>
        cases x
        change ([true] : List Bool).length + 1 ≤ 776; decide
    exact h.trans (by omega)

end FamilyOpCap

/-! ## §3. `FitsBytesHead` from `RAMWidthOK` & Zero-Residual `ShiftedCkaOpCerts` -/

section ShiftedOpCertsInst

/-- Discharges `FitsBytesHead w ℓ byteCap` directly from `RAMWordWindow w`, `ℓ < 10 ^ 6`, and
`RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n` for any `byteCap ≤ 256 * n + 7600 * ℓ + 2 ^ 30`. -/
theorem fitsBytesHead_of_ramWidthOK {ℓ w n qep q byteCap : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hb : byteCap ≤ 256 * n + 7600 * ℓ + 2 ^ 30) :
    FitsBytesHead w ℓ byteCap := by
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  unfold FitsBytesHead
  show 16 * w * (byteCap + 2 * (ℓ / 32) + 256) < 2 ^ w
  have hinner : byteCap + 2 * (ℓ / 32) + 256 ≤ 64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    dsimp only [sessQueryMaxSlot]; omega
  have hle : 16 * w * (byteCap + 2 * (ℓ / 32) + 256) ≤
      1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    calc 16 * w * (byteCap + 2 * (ℓ / 32) + 256)
        ≤ 16 * w * (64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)) := Nat.mul_le_mul_left (16 * w) hinner
      _ = 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
            rw [← Nat.mul_assoc, Nat.mul_right_comm 16 w 64]
  exact lt_of_le_of_lt hle h48

/-- Concrete `SsInitPost` produced by `fsInitSender` (`ss.2 = 0`). -/
@[expose] def shiftedSsInitPost {ℓ : ℕ} {Pt : Type}
    (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ss.2 = 0

/-- Concrete `RsInitPost` produced by `fsInitReceiver` (`rs.2.1 = 0 ∧ rs.2.2 = []`). -/
@[expose] def shiftedRsInitPost {ℓ : ℕ} {Pt : Type}
    (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  rs.2.1 = 0 ∧ rs.2.2 = []

/-- Concrete `FsSendPre` for `fsSend`. -/
@[expose] def shiftedFsSendPre {ℓ : ℕ} {Pt : Type} (pqB addrB : ℕ)
    (x : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) : Prop :=
  x.1.2 + 1 < 2 ^ 60 ∧ x.2.2.1.2.1.length ≤ pqB ∧ optBytesLen x.2.2.1.2.2.2 ≤ addrB

/-- Concrete `FsSendPost` for `fsSend`. -/
@[expose] def shiftedFsSendPost {ℓ : ℕ} {Pt : Type} (capRaw : ℕ)
    (x : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))
    (res : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  res.1.2 = x.1.2 + 1 ∧ res.2.1 = x.1.2 + 1 ∧ res.2.2.1.1.length ≤ capRaw

/-- Concrete `FsRecvPre` for `fsReceive B`. -/
@[expose] def shiftedFsRecvPre {ℓ : ℕ} {Pt : Type} (serB : ℕ)
    (x : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  x.2.2.2.1.1.length ≤ serB ∧ x.2.2.1 < 2 ^ 60 ∧ x.1.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.1.2.2, p.1 < 2 ^ 60

/-- Concrete `FsRecvPost` for `fsReceive B`. -/
@[expose] def shiftedFsRecvPost {ℓ : ℕ} {Pt : Type} (B0 B serB : ℕ)
    (x : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) → Prop
  | none => True
  | some (rs', (idx', (pub, _))) =>
      rs'.2.1 < 2 ^ 60 ∧ (∀ p ∈ rs'.2.2, p.1 < 2 ^ 60) ∧
      rs'.2.2.length ≤ min B0 x.1.2.2.length + maxForwardJumps ∧
      idx' ≤ B ∧ idx' < 2 ^ 60 ∧ pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8

/-- **Generic zero-residual `CkaOpCerts` constructor** from `PrimAnsOk` + `PrimQueryBnd`. -/
theorem ckaOpCerts_of_prim {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (idOf : Party → IdentityKey) (B0 B capEnc capRaw pqB addrB serB : ℕ)
    (pa : PrimAnsOk C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 A capEnc capRaw)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 Wd)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hHeadSend : FitsBytesHead w ℓ (max (capEnc + pqB + addrB) capRaw))
    (hHeadRecv : FitsBytesHead w ℓ (2 * serB + 80))
    {BinitA BckaSend BckaRecv BprngUp BfsSend BfsRecv BeqT BlamI : ℕ}
    (hbInitA : qb.qPtBase + qb.qPtDh ≤ BinitA)
    (hbSend : max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh) ≤ BckaSend)
    (hbRecv : max qb.qPtBase qb.qPtDh ≤ BckaRecv) (hbPrngUp : qb.qExtractPrf + qb.qRootExpand ≤ BprngUp)
    (hbFsSend : (2 * qb.qHmac1 + 20000) + (qb.qDerive + qb.qAesEnc + max 160000 qb.qPtEnc +
        (qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase) +
        1377 * (6 * (capRaw / 32)) + 260000) ≤ BfsSend)
    (hbFsRecv : 2 * (1377 * (ℓ / 32)) + 1377 * (10 * (serB / 32)) + 1377 * ((serB + 8) / w) +
      (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) +
      25001 * (2 * qb.qHmac1 + 20000) +
      qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 510000 ≤ BfsRecv)
    (hbEqT : qb.qPtEq ≤ BeqT) (hbLamI : qb.qPtLam ≤ BlamI) :
    CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := A) (Wd := Wd)
      idOf B0 B shiftedSsInitPost shiftedRsInitPost
      (shiftedFsSendPre pqB addrB) (shiftedFsSendPost capRaw)
      (shiftedFsRecvPre serB) (shiftedFsRecvPost B0 B serB)
      BinitA 0 BckaSend BckaRecv 0 BprngUp 0 0 BfsSend BfsRecv BeqT BlamI where
  ckaInitA := (ckaInitAExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    hw64 hPt qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))) <~T hbInitA
  ckaInitB := ckaInitBExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
  ckaSend := (ckaSendExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    hw64 hPt qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))) <~T hbSend
  ckaReceive := (ckaRecvExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    hw64 hPt qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))) <~T hbRecv
  prngInit := prngInitExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
  prngUp := (prngUpExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    hw64 qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))) <~T hbPrngUp
  fsInitSender := fsInitSendExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    hw64 (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
  fsInitReceiver := fsInitRecvExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    hw64 (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
  fsSend := (fsSendExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) hw64 qb pa
    (P := fun ρ => shiftedFsSendPre pqB addrB (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (fun _ h => h.1.1) (fun _ h => h.1.2) hHeadSend) <~ hbFsSend
  fsReceive := ckaOpMacro_fsReceive_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    hw64 idOf qb B0 B serB BfsRecv hB0 hB hHeadRecv (fun _ h => h)
    (fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => ⟨h1, h2, h3, h4, h5, h6⟩) (fun _ _ => trivial) hbFsRecv
  eqT := (eqPtExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))) <~T hbEqT
  lamI := (lamIExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
    hw64 hPt qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))) <~T hbLamI

/-- Closed `fsSend` work bound under `sessOpAnsCap ℓ`. -/
@[expose] def shiftedBfsSendOpCap (ℓ pqB addrB : ℕ) : ℕ := 112000 * ℓ + 873 * (pqB + addrB) + 120000000

/-- Closed `fsReceive` work bound under `sessOpAnsCap ℓ` for wire ciphertext cap `serB`. -/
@[expose] def shiftedBfsRecvOpCap (ℓ w serB : ℕ) : ℕ :=
  1377 * (10 * (serB / 32)) + 1377 * ((serB + 8) / w) + (873 + max 873 873) * (serB + 8) +
    55000 * ℓ + 157000000000

theorem shiftedBfsRecvOpCap_le_489n {ℓ w serB n : ℕ} (hw64 : 64 ≤ w) (hser : 9 * serB ≤ 2 * n) :
    shiftedBfsRecvOpCap ℓ w serB ≤ 489 * n + 55000 * ℓ + 157000015000 := by
  have h := fsRecv_n_slope_exact hw64 hser
  dsimp only [shiftedBfsRecvOpCap]; omega

/-- **Concrete zero-residual `CkaOpCerts` instance** on `ckaChalAnsA_opCap (sessOpAnsCap ℓ)
ckaPrngAnsCap` and `(sessDynKit … (ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)).W`. -/
theorem ckaOpCerts_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) (B0 B pqB addrB serB : ℕ)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hHeadSend : FitsBytesHead w ℓ (max (sessOpByteCap ℓ + pqB + addrB) (sessOpByteCap ℓ)))
    (hHeadRecv : FitsBytesHead w ℓ (2 * serB + 80)) :
    CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0)
      (A := ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      idOf B0 B shiftedSsInitPost shiftedRsInitPost
      (shiftedFsSendPre pqB addrB) (shiftedFsSendPost (sessOpByteCap ℓ))
      (shiftedFsRecvPre serB) (shiftedFsRecvPost B0 B serB)
      6360000 0 9500000 3200000 0 6350000 0 0
      (shiftedBfsSendOpCap ℓ pqB addrB) (shiftedBfsRecvOpCap ℓ w serB) 3250000 3100000 := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let pa := primAnsOk_cka_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  let qb := primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw0 hw64 hw192 hfin hPt768
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  refine ckaOpCerts_of_prim hw64 hPt768 idOf B0 B (sessOpByteCap ℓ) (sessOpByteCap ℓ)
    pqB addrB serB pa qb hB0 hB hHeadSend hHeadRecv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [shiftedBfsSendOpCap, shiftedBfsRecvOpCap, qb, primQueryBnd_cka_opCap,
      primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; (try rw [hbc]); omega)

end ShiftedOpCertsInst

end Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
