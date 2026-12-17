/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.SokD  -- proof-setup: allow-public-import SOKD, Shp, Sat, Caps, OpHooks, IfHooks, and compSum appear in public signatures
public import Computational.Proofs.WordRAM.Session.AtomicT1  -- proof-setup: allow-public-import DynKit and HioD appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8AstOps  -- proof-setup: allow-public-import sessDynKit and sessPureOpB appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fsChalAnsA and fig8ChalAnsA appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import SessAdvUnliftSimHoles appears in public signatures
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.IoCapTables
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Session `SOKD`, `min`-Gated Blob-Equality Excess, and `SessAdvUnliftSimHoles` Bridge (`Session/SessLiftSOK`)

**Not trusted.** Reusable value-range + site-reach (`SOKD`) and simulation-hole layer for
`atomicSessionOps` reductions lifted via `sessTblL` + `ptStbl` + `reSampR`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessage aesCbcEncrypt)
open CryptoVerification.E2E (Bytes ofU8 toU8 wireWhisper)
open CryptoVerification.E2E.Abstract (ckaAnsBudget prngAnsBudget sessPrimAnsBudget)
open CryptoVerification.E2E.RAM (CkaG Fig8G FsG PrngG SessPrimArgs advDflt advWire)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes_length)
open MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRangeCodec RAMMacros
  RAMSnapshot ansBudgetSum natToBits)
open ReductionDsl (AtomicPureOp AtomicSort Comp CostedReduction Env Expr FSAEADTag GameCodec Iface
  Ops SMTag Sig Ty atomicPureOps atomicSessionOps atomicSig atomicSig_ioCapSound binStIo_le bits
  fig8SmIface fig8StOfV fsaeadHeaderIface ghostStIo_le toLEBytes)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod sessPrimImpl sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec lawfulBitCodec_list
  lawfulBitCodec_nat lawfulBitCodec_option lawfulBitCodec_prod lawfulBitCodec_sum
  lawfulBitCodec_vector)
open Computational.Proofs.ReductionDsl.AtomicSizeHonest (pbVarint_length_le_bits)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)

namespace Computational.Proofs.WordRAM.Session.SessLiftSOK

open Abstract.ShortAnsWitness (cka_shortAnsAt_all encode_bitvec_len encode_bool_len
  encode_bv8_list_len encode_option_len_le encode_option_none_len encode_plain_len encode_prod_len
  prng_shortAnsAt_all sessPrimImpl_shortAnsAt shortAnsAt_sessPrimSigma_iff
  shortAnsAt_singleOracleSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Compile.CompileSim (AllGameQueries RedHolesRB compQFit)
open Compile.DynSites (SiteD dynX)
open Compile.ExtAssembleC (QueryCode)
open Compile.GsuppFiniteA (GsuppFiniteAll)
open Compile.Interface (AnsPred gsupp numRegs opFitsK wireEval)
open Compile.MacroWordAtomic (atomicLeafIO pk_len)
open Compile.NatRange (AEnv Caps EnvSat IfHooks OpHooks Sat Shp aExpr_sound)
open Compile.NatRangeHooks (CapSound fitB fits_of_sat genOpHooks genOpHooks_sound lenCap
  lenCap_sound ofB overrideHooks override_sound sat_of_fits)
open Compile.ReSamp (SampFn reSampI reSampR)
open DslBitCodecProofs (encodeList_const_length)
open Form1.BlobLenLe (CallLe Ty.LeafLe bigW bits_mono dynX_le_compSum_opCharge ioW_le_opCapL
  opCapL)
open Form1.ByteRange (RX aExpr_calls)
open Form1.SessionCodecsLawful (lawful_fsG_sigma lawful_libsignalMsgPublicPart lawful_party
  lawful_sessCod lawful_via)
open Form1.SokD (SOKD)
open Native.Layout (Lay layEnc)
open Native.PqLay (aEnc pb_encode_length)
open Native.SessAnsBridge (adm_noTbl)
open Native.SessLay (aFrame adm)
open Native.SessLayPt (sLayPt)
open Native.SessQuerySer (layNoNatTag length_lt_layEncList mem_layEnc_le_layEncList)
open Session.Fig8AstOps (gsuppFiniteAll_of_injOn_sessWireAnsA
  gsuppFiniteAll_of_lawfulSigma_sessWireAnsA sessDynKit sessPureOpSz_le_ioW
  sessReSampI_sampSizeHonest)
open Session.Fig8ChallCodecs (encode_nat_length_eq fig8ChalAnsA fig8ChalAnsA_at fsChalAnsA
  fsChalAnsA_at)
open Session.Fig8Compile (SessRedParams liftSessBaseRed reSampEC sessBaseIface sessBaseWireBij
  sessReSampFn sessReSampWireBij withAtomicSmp)
open Session.Fig8ExtCode (fsG_sigma_split primAddAnsBits sessPureOpSz sessWireAnsA)
open Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Session.Fig8WireBij (fig8SmWireBij fsaeadHeaderWireBij)
open Session.LiftCompile (wireBridgeT)
open Session.LinkSlices (NatLeavesLt)

/-! ## §1. Universal `compQFit`, `sessPrimImpl` / `advDflt` Bounds, `GsuppFiniteAll`, & Sim Bridge -/

section SimBridge

theorem compQFit_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit A (fun _ _ => True) cm ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ => ⟨compQFit_true A c ρ, fun x _ => compQFit_true A k (.cons x ρ)⟩
  | _, _, .ite _ c d, ρ => by
      dsimp only [compQFit]; split; exact compQFit_true A c ρ; exact compQFit_true A d ρ
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [compQFit]; cases e.eval ρ
      · exact compQFit_true A n ρ
      · exact compQFit_true A s (.cons _ ρ)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [compQFit]; cases e.eval ρ
      · exact compQFit_true A l (.cons _ ρ)
      · exact compQFit_true A r (.cons _ ρ)
  | _, _, .iter _ _ b, ρ => fun _ _ a _ => compQFit_true A b (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ
  | _, _, .consumeFirstM _ _ p _, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .foldM _ _ _ f, ρ => fun _ _ x _ acc _ => compQFit_true A f (.cons x (.cons acc ρ))

theorem sessPrimImpl_sym_large_le (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (o : ReductionDsl.AtomicSymOp)
    (ho : o = .aes256CbcEnc ∨ o = .aes256CbcDec ∨ o = .signalMsgEncode)
    (x : (sessPrimSpec ℓ Pt).Domain) (hx : x.1 = .sym o) (a : (sessPrimSpec ℓ Pt).Range x)
    (ha : a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam x)) :
    ((instBitCodecSessCod ℓ Pt x.1).encode a).length ≤ 18 * ℓ + 2 ^ 14 := by
  have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
  rcases x with ⟨ox, xv⟩; dsimp only at hx; subst hx
  rcases ho with rfl | rfl | rfl
  · simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
    obtain ⟨k, iv, pt⟩ := xv
    change (BitCodec.encode ((aesCbcEncrypt C.E k iv pt.toList).take
      (32 * (ℓ / 32 + 2)))).length ≤ 18 * ℓ + 2 ^ 14
    rw [encode_bv8_list_len]
    have := List.length_take_le (32 * (ℓ / 32 + 2)) (aesCbcEncrypt C.E k iv pt.toList); omega
  · change (BitCodec.encode (a : Option (Plain ℓ))).length ≤ 18 * ℓ + 2 ^ 14
    exact (encode_option_len_le a (8 * ℓ) fun _ _ => by rw [encode_plain_len]).trans (by omega)
  · simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
    obtain ⟨⟨mv, rk, ctr, pctr⟩, ct, pqMsg, addr?, idS, idR, macK⟩ := xv
    change (BitCodec.encode ((SignalMessage.new C.F protoSignalCodec mv macK addr? rk ctr pctr
      ct idS idR pqMsg).serialized.take (32 * (2 * (ℓ / 32) + 24)))).length ≤ 18 * ℓ + 2 ^ 14
    rw [encode_bv8_list_len]
    have := List.length_take_le (32 * (2 * (ℓ / 32) + 24))
      (SignalMessage.new C.F protoSignalCodec mv macK addr? rk ctr pctr ct idS idR pqMsg).serialized
    omega

theorem sessPrimImpl_ans_bits_le (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q : SessPrimQuery ℓ Pt) (a : (sessPrimSpec ℓ Pt).Range q)
    (ha : a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q)) :
    ((instBitCodecSessCod ℓ Pt q.1).encode a).length ≤ 18 * ℓ + 2 ^ 23 := by
  have hshort := sessPrimImpl_shortAnsAt ℓ Pt hPt C K Dh encPt encT decT lam q a ha
  rw [shortAnsAt_sessPrimSigma_iff] at hshort
  rcases q with ⟨o | o | o | ⟨⟩ | ⟨⟩ | o | ⟨⟩, x⟩
  · cases o with
    | aes256CbcEnc =>
        exact (sessPrimImpl_sym_large_le ℓ Pt C K Dh encPt encT decT lam .aes256CbcEnc
          (Or.inl rfl) _ rfl a ha).trans (by omega)
    | aes256CbcDec =>
        exact (sessPrimImpl_sym_large_le ℓ Pt C K Dh encPt encT decT lam .aes256CbcDec
          (Or.inr (Or.inl rfl)) _ rfl a ha).trans (by omega)
    | signalMsgEncode =>
        exact (sessPrimImpl_sym_large_le ℓ Pt C K Dh encPt encT decT lam .signalMsgEncode
          (Or.inr (Or.inr rfl)) _ rfl a ha).trans (by omega)
    | _ => dsimp only [sessPrimAnsBudget] at hshort; omega
  all_goals first | (cases o <;> (dsimp only [sessPrimAnsBudget] at hshort; omega))
                  | (dsimp only [sessPrimAnsBudget] at hshort; omega)

theorem sessPrimDefault_ans_bits_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (o : SessOp) :
    ((instBitCodecSessCod ℓ Pt o).encode default).length ≤ 1024 := by
  have hB : (BitCodec.encode false).length ≤ 1024 := by rw [encode_bool_len]; decide
  have hNil : (BitCodec.encode ([] : Bytes)).length ≤ 1024 := by rw [encode_bv8_list_len]; decide
  have hNone : ∀ {α : Type} [BitCodec α], (BitCodec.encode (none : Option α)).length ≤ 1024 :=
    fun {_} _ => by rw [encode_option_none_len]; decide
  have hFNone : ∀ {α : Type} [BitCodec α],
      (BitCodec.encode (false, (none : Option α))).length ≤ 1024 :=
    fun {_} _ => by rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
  cases o with
  | sym o =>
      cases o with
      | sessionKeyPairGen =>
          change (BitCodec.encode (default : PublicKey × BitVec 256)).length ≤ 1024
          rw [encode_prod_len, pk_len, encode_bitvec_len]; decide
      | deriveMsgKeys =>
          change (BitCodec.encode
            (default : BitVec 256 × BitVec 256 × BitVec 128 × BitVec 32)).length ≤ 1024
          rw [encode_prod_len, encode_prod_len, encode_prod_len, encode_bitvec_len,
            encode_bitvec_len, encode_bitvec_len, encode_bitvec_len]; decide
      | sessionRootCreateChain | chainStep | aes256CbcDec => exact hNone
      | aes256CbcEnc | signalMsgEncode => exact hNil
      | signalMsgVerifyMac => exact hB
      | hmacSha256Op _ | aes256EncBlock | aes256DecBlock =>
          change (BitCodec.encode (default : BitVec _)).length ≤ 1024; rw [encode_bitvec_len]; decide
  | grp o =>
      cases o with
      | ptBase | ptLam | ptDh => exact (hPt default).trans (by decide)
      | ptIsZero | ptEq => exact hB
      | ptEncBytes => exact hNil
      | extractPrfTag =>
          change (BitCodec.encode (default : BitVec 256)).length ≤ 1024; rw [encode_bitvec_len]; decide
      | rootExpandPrg =>
          change (BitCodec.encode (default : BitVec 256 × BitVec 256)).length ≤ 1024
          rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]; decide
  | spqr o =>
      cases o with
      | spqrV1InitOp => exact hNil
      | spqrNegotiateInit | spqrBraidSend | spqrChainAddEpoch | spqrChainNextKey => exact hFNone
      | spqrBraidRecv => change ([false, false, false] : List Bool).length ≤ 1024; decide
      | spqrChainFromVn | kem768Encaps1 | kem768Encaps2 | kem768Decaps => exact hNone
      | kem768FromSeed =>
          change (BitCodec.encode (([] : Bytes), ([] : Bytes), ([] : Bytes))).length ≤ 1024
          rw [encode_prod_len, encode_prod_len]; dsimp only; rw [encode_bv8_list_len]; decide
      | kem768ValidPk => exact hB
  | ptEnc => change (BitCodec.encode (default : PublicKey)).length ≤ 1024; rw [pk_len]; decide
  | ptDec => exact hNone
  | curve o => cases o <;> exact hB
  | samplePt => exact (hPt default).trans (by decide)

theorem cka_range_bits_le {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (q : (CkaG Pt).Domain) (y : (CkaG Pt).Range q) :
    ((OracleRangeCodec.codec (G := CkaG Pt) q).encode y).length ≤ 2 ^ 17 := by
  have h := cka_shortAnsAt_all hPt q y
  have hcEq : (ckaAnsBudget (Pt := Pt)) =
      ansBudgetSum (ansBudgetSum (ansBudgetSum (ansBudgetSum (fun _ => 2 ^ 17) (fun _ => 2 ^ 17))
        (fun _ => 2 ^ 17)) (fun _ => 2 ^ 17)) (fun _ => 2 ^ 17) := by
    funext x; rcases x with (((x | x) | x) | x) | x <;> rfl
  rw [hcEq] at h
  rcases q with (((q | q) | q) | q) | q <;>
    simpa only [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff] using h

theorem prng_range_bits_le {Pt : Type} [BitCodec Pt]
    (q : (PrngG Pt).Domain) (y : (PrngG Pt).Range q) :
    ((OracleRangeCodec.codec (G := PrngG Pt) q).encode y).length ≤ 2 ^ 17 := by
  have h := prng_shortAnsAt_all q y
  have hpEq : (prngAnsBudget (Pt := Pt)) =
      ansBudgetSum (ansBudgetSum (ansBudgetSum (fun _ => 2 ^ 17) (fun _ => 2 ^ 17))
        (fun _ => 2 ^ 17)) (fun _ => 2 ^ 17) := by
    funext x; rcases x with ((x | x) | x) | x <;> rfl
  rw [hpEq] at h
  rcases q with ((q | q) | q) | q <;>
    simpa only [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff] using h

abbrev SessReI {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) :=
  reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)

section BaseWireHelpers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sBase" => sessBaseIface ℓ Pt
local notation "sOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sWireA" => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
  (decT := decT) (lam := lam)

private theorem sessBase_toQ_inl_is_prim {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g₁ : _) (x' : ((sBase W C K Dh encPt encT decT lam I).dom (.inl g₁)).denote) :
    ∃ pq : SessPrimQuery ℓ Pt,
      (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inl g₁) x' = .inl pq := by
  rcases g₁ with ⟨((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o), h⟩
  · exact nomatch h
  all_goals exact ⟨_, rfl⟩

private theorem sessBase_toQ_smp_eq {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (g₂ : _)
    (x' : ((sBase W C K Dh encPt encT decT lam I).dom (.inr (.inl g₂))).denote) :
    (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inl g₂)) x' =
      .inl ⟨.samplePt, ()⟩ := by
  rcases g₂ with ⟨(_ | _ | (_ | _ | _ | _)), h⟩ <;> first | rfl | exact nomatch h

private theorem sessBase_apply_wire {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g' : (sBase W C K Dh encPt encT decT lam I).Tag)
    (x' : ((sBase W C K Dh encPt encT decT lam I).dom g').denote)
    {P_ans : ((sBase W C K Dh encPt encT decT lam I).cod g').denote → Prop}
    {F : (i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain) →
      (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → Prop}
    (h : ∀ u : (sessPrimSpec ℓ Pt + W).Range
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g' x'),
      F (.inr ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g' x')) u →
      P_ans ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansBack g' x' u)) :
    ∀ u : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range
        ((sBase W C K Dh encPt encT decT lam I).enc g' x'),
      F ((sBase W C K Dh encPt encT decT lam I).enc g' x') u →
      P_ans ((sBase W C K Dh encPt encT decT lam I).dec g' x' u) := by
  let J := sBase W C K Dh encPt encT decT lam I
  let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
  have hi : J.enc g' x' = .inr (B.toQ g' x') := B.enc_eq g' x'
  have hdec : HEq (J.dec g' x') (B.ansBack g' x') := B.dec_heq g' x'
  revert hdec; generalize J.dec g' x' = dec; revert dec
  generalize J.enc g' x' = i at hi ⊢; subst hi
  intro dec hdec; rw [eq_of_heq hdec]; exact h

variable [BitCodec Pt]

theorem fsDefault_chalAns {w cap capNat : ℕ} (hcap : 1 ≤ cap) (g₀ : FSAEADTag)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) :
    fsChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w cap capNat (.inr (.inr g₀)) x
      ((fsaeadHeaderWireBij ℓ Pt).ansBack g₀ x default) := by
  have hfb := (fsaeadHeaderWireBij ℓ Pt).fwd_back g₀ x default
  cases g₀ <;>
    (refine ⟨?_, trivial, trivial⟩
     change ((OracleRangeCodec.codec (G := FsG Pt ℓ) _).encode
       ((fsaeadHeaderWireBij ℓ Pt).ansFwd _ x
         ((fsaeadHeaderWireBij ℓ Pt).ansBack _ x default))).length ≤ cap
     rw [hfb]; exact hcap)

theorem f8Default_chalAns [Inhabited Pt] {w cap capNat : ℕ} (hcap : 1 ≤ cap) (g₀ : SMTag)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    fig8ChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w cap capNat (.inr (.inr g₀)) x
      ((fig8SmWireBij ℓ Pt).ansBack g₀ x default) := by
  have hfb := (fig8SmWireBij ℓ Pt).fwd_back g₀ x default
  have hlen : sWireA (fig8SmWireBij ℓ Pt) cap (.inr (.inr g₀)) x
      ((fig8SmWireBij ℓ Pt).ansBack g₀ x default) := by
    change ((OracleRangeCodec.codec (G := Fig8G Pt ℓ) _).encode
      ((fig8SmWireBij ℓ Pt).ansFwd g₀ x ((fig8SmWireBij ℓ Pt).ansBack g₀ x default))).length ≤ cap
    rw [hfb]; cases g₀ <;> exact hcap
  cases g₀ with
  | tr | ch | dl | ij => exact ⟨hlen, trivial, trivial⟩
  | cr => exact ⟨hlen, trivial, trivial, fun _ hyps => by rw [hfb] at hyps; cases hyps⟩

theorem fsDefault_chalAns_at {w capPrim capNat : ℕ} {capTag : FSAEADTag → ℕ} (g₀ : FSAEADTag)
    (hcap : 1 ≤ capTag g₀) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fsaeadHeaderWireBij ℓ Pt).ansBack g₀ x default) :=
  fsDefault_chalAns hcap g₀ x

theorem f8Default_chalAns_at [Inhabited Pt] {w capPrim capNat : ℕ} {capTag : SMTag → ℕ} (g₀ : SMTag)
    (hcap : 1 ≤ capTag g₀) (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fig8SmWireBij ℓ Pt).ansBack g₀ x default) := by
  have h := f8Default_chalAns (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (w := w) (capNat := capNat) hcap g₀ x
  cases g₀ <;> exact h

private theorem encode_inj_of_lawful {α : Type} [BitCodec α] (hL : LawfulBitCodec α) :
    Function.Injective (BitCodec.encode (α := α)) := fun a₁ a₂ heq => by
  have h1 := hL a₁ []; have h2 := hL a₂ []
  rw [List.append_nil] at h1 h2; rw [heq, h2] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

private def psToTuple {Γ T Sig SS RS : Type} :
    CryptoGames.SM.Construction.PartyState Γ T Sig SS RS →
      CryptoGames.Party × Sig × Option SS × List (Option RS) × Γ × Option T × ℕ
  | ⟨p, rk, vS, vR, γ, cur, tc⟩ => (p, rk, vS, (List.range (tc + 1)).map vR, γ, cur, tc)

private theorem partyState_encode_injOn {Γ T Sig SS RS : Type} [BitCodec Γ] [BitCodec T]
    [BitCodec Sig] [BitCodec SS] [BitCodec RS]
    (hΓ : LawfulBitCodec Γ) (hT : LawfulBitCodec T) (hSig : LawfulBitCodec Sig)
    (hSS : LawfulBitCodec SS) (hRS : LawfulBitCodec RS)
    {s₁ s₂ : CryptoGames.SM.Construction.PartyState Γ T Sig SS RS}
    (hv₁ : ∀ k > s₁.tcur, s₁.vR k = none) (hv₂ : ∀ k > s₂.tcur, s₂.vR k = none)
    (heq : BitCodec.encode s₁ = BitCodec.encode s₂) : s₁ = s₂ := by
  have hL : LawfulBitCodec (CryptoGames.Party × Sig × Option SS × List (Option RS) × Γ ×
      Option T × ℕ) :=
    lawfulBitCodec_prod lawful_party (lawfulBitCodec_prod hSig
      (lawfulBitCodec_prod (lawfulBitCodec_option hSS)
        (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_option hRS))
          (lawfulBitCodec_prod hΓ (lawfulBitCodec_prod (lawfulBitCodec_option hT) lawfulBitCodec_nat)))))
  rcases s₁ with ⟨p₁, rk₁, vS₁, vR₁, γ₁, cur₁, tc₁⟩
  rcases s₂ with ⟨p₂, rk₂, vS₂, vR₂, γ₂, cur₂, tc₂⟩
  dsimp only at hv₁ hv₂
  have hTup : psToTuple ⟨p₁, rk₁, vS₁, vR₁, γ₁, cur₁, tc₁⟩ =
      psToTuple ⟨p₂, rk₂, vS₂, vR₂, γ₂, cur₂, tc₂⟩ := encode_inj_of_lawful hL heq
  simp only [psToTuple, Prod.mk.injEq] at hTup
  rcases hTup with ⟨rfl, rfl, rfl, hmap, rfl, rfl, rfl⟩
  congr 1; funext k
  by_cases hk : k ≤ tc₁
  · simpa [List.getElem?_range (show k < tc₁ + 1 by omega)] using
      congrArg (fun l : List (Option RS) => l[k]?) hmap
  · rw [hv₁ k (by omega), hv₂ k (by omega)]

theorem f8_gsuppFiniteAll_of_wire_cr {capMax : ℕ} [Inhabited Pt] (hLawfulPt : LawfulBitCodec Pt)
    (f : SampFn (sBase (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    {A : AnsPred (sBase (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    (hWire : ∀ g x y, A g x y → sWireA (fig8SmWireBij ℓ Pt) capMax g x y)
    (hCr : ∀ x y s, A (.inr (.inr .cr)) x y →
      (fig8SmWireBij ℓ Pt).ansFwd .cr x y = some s → ∀ k > s.tcur, s.vR k = none) :
    GsuppFiniteAll (reSampI (sBase (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f)
      A := by
  refine gsuppFiniteAll_of_injOn_sessWireAnsA (fig8SmWireBij ℓ Pt) f hWire ?_
  intro g x B y₁ hy₁ y₂ hy₂ heq; dsimp only at heq
  have hPrimInj : ∀ (q : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain) (pq : SessPrimQuery ℓ Pt),
      q = .inl pq → Function.Injective (primAddAnsBits (ℓ := ℓ) (Pt := Pt) q) := by
    rintro _ pq rfl a b hab; exact encode_inj_of_lawful (lawful_sessCod ℓ Pt hLawfulPt pq.1) hab
  suffices hfwd : B.ansFwd g x y₁ = B.ansFwd g x y₂ by
    rw [← B.back_fwd g x y₁, ← B.back_fwd g x y₂, hfwd]
  rcases g with o | (s | g₀)
  · obtain ⟨pq, hpq⟩ := sessBase_toQ_inl_is_prim (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) o x
    exact hPrimInj _ pq hpq heq
  · exact hPrimInj _ ⟨.samplePt, ()⟩ (sessBase_toQ_smp_eq (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) s x) heq
  · cases g₀ with
    | tr | ch =>
        exact encode_inj_of_lawful (lawfulBitCodec_option
          (lawfulBitCodec_prod (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_option hLawfulPt))
            (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_prod
              (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_bitVec 8))
                (lawfulBitCodec_bitVec 64)) (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8)))))) heq
    | dl | ij =>
        exact encode_inj_of_lawful (lawfulBitCodec_option (lawful_via
          (lawfulBitCodec_option (lawfulBitCodec_prod lawfulBitCodec_nat
            (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_option
              (lawfulBitCodec_prod lawful_libsignalMsgPublicPart
                (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)))))))
          (fun x => by cases x <;> rfl))) heq
    | cr =>
        have hCkaSt : LawfulBitCodec (CryptoGames.CKA.DDH.State (BitVec 256) Pt) :=
          lawful_via (lawfulBitCodec_sum hLawfulPt (lawfulBitCodec_bitVec 256)) (fun s => by cases s <;> rfl)
        have hFsSend : LawfulBitCodec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) := by
          delta MainSecurity.instBitCodecRatchetSenderState
          exact lawful_via (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) lawfulBitCodec_nat) (fun _ => rfl)
        have hFsRecv : LawfulBitCodec (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) := by
          delta MainSecurity.instBitCodecRatchetReceiverState
          exact lawful_via (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256)
            (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_list
              (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_bitVec 256))))) (fun _ => rfl)
        change BitCodec.encode (Option.map (fig8StOfV (ℓ := ℓ) (Pt := Pt)) y₁) =
          BitCodec.encode (Option.map (fig8StOfV (ℓ := ℓ) (Pt := Pt)) y₂) at heq
        rcases y₁ with _ | v₁ <;> rcases y₂ with _ | v₂
        · rfl
        · cases heq
        · cases heq
        · change true :: BitCodec.encode (fig8StOfV (ℓ := ℓ) (Pt := Pt) v₁) =
            true :: BitCodec.encode (fig8StOfV (ℓ := ℓ) (Pt := Pt) v₂) at heq
          injection heq with _ hs
          exact congrArg some (partyState_encode_injOn hCkaSt hLawfulPt (lawfulBitCodec_bitVec 256)
            hFsSend hFsRecv (hCr x (some v₁) _ hy₁ rfl) (hCr x (some v₂) _ hy₂ rfl) hs)

theorem f8_gsuppFiniteAll {w cap capNat : ℕ} [Inhabited Pt] (hLawfulPt : LawfulBitCodec Pt)
    (f : SampFn (sBase (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    {A : AnsPred (sBase (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    (hImp : ∀ g x y, A g x y →
      fig8ChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat g x y) :
    GsuppFiniteAll (reSampI (sBase (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f)
      A :=
  f8_gsuppFiniteAll_of_wire_cr (capMax := cap) hLawfulPt f
    (fun g x y hy => by
      have h := hImp g x y hy; rcases g with _ | (_ | g₀); exact h; exact h; cases g₀ <;> exact h.1)
    (fun x y s hy ha => (hImp (.inr (.inr .cr)) x y hy).2.2.2 s ha)

theorem fs_gsuppFiniteAll_at {w capPrim capNat : ℕ} (hLawfulPt : LawfulBitCodec Pt)
    (capTag : FSAEADTag → ℕ)
    (f : SampFn (sBase (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))) :
    GsuppFiniteAll (reSampI (sBase (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f)
      (fsChalAnsA_at w capPrim capTag capNat) :=
  let capMax := max capPrim (max (capTag .tr) (max (capTag .ch)
    (max (capTag .cs) (max (capTag .cr) (max (capTag .dl) (capTag .ij))))))
  gsuppFiniteAll_of_lawfulSigma_sessWireAnsA (cap := capMax)
    (A := fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim capTag capNat)
    hLawfulPt (lawful_fsG_sigma Pt ℓ hLawfulPt) fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) f
    fun g x y hy => by
      rcases g with _ | (_ | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · have hlen : sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y := hy.1
        dsimp only [sessWireAnsA] at hlen ⊢; cases g₀ <;> dsimp only [capMax] <;> omega

theorem f8_gsuppFiniteAll_at {w capPrim capNat : ℕ} [Inhabited Pt] (hLawfulPt : LawfulBitCodec Pt)
    (capTag : SMTag → ℕ)
    (f : SampFn (sBase (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) :
    GsuppFiniteAll (reSampI (sBase (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f)
      (fig8ChalAnsA_at w capPrim capTag capNat) :=
  let capMax := max capPrim (max (capTag .tr) (max (capTag .ch)
    (max (capTag .dl) (max (capTag .ij) (capTag .cr)))))
  f8_gsuppFiniteAll_of_wire_cr (capMax := capMax)
    (A := fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim capTag capNat) hLawfulPt f
    (fun g x y hy => by
      rcases g with _ | (_ | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · have hlen : sessWireAnsA (fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y := by
          cases g₀ <;> exact hy.1
        dsimp only [sessWireAnsA] at hlen ⊢; cases g₀ <;> dsimp only [capMax] <;> omega)
    (fun _ _ s hy ha => hy.2.2.2 s ha)

theorem sessAdvSimHoles_of_redHolesRB_gen [Inhabited Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} (hI : WireBij W I) (g : GameWireCodec G)
    {w qF : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I) (hpB : p.B = 35)
    (R : CostedReduction sOps (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (Ans : AnsPred (sBase W C K Dh encPt encT decT lam I))
    (Q_in : G.Domain → Prop) (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach : ℕ → R.σ.denote → Prop)
    (hRB :
      let hw0 : 0 < w := by omega
      let J := sBase W C K Dh encPt encT decT lam I
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      @RedHolesRB _ _ _ _ (reSampI J f) _ _ _ _ _ _ _
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
        p.B w RAMMacros.none (aEnc ℓ Pt) Ans Q_in p.E (reSampEC f p.EC)
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) p.rc
        ((advWire ℓ Pt W g () ()).withBridge (wireBridgeT (reSampI J f))) InvN Reach () qF)
    (capOf : SessOp → ℕ)
    (hPrimA : ∀ g' x' y (pq : SessPrimQuery ℓ Pt),
      (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g' x' = .inl pq →
      sWireA hI (capOf pq.1) g' x' y → Ans g' x' y)
    (hDflt : ∀ o : SessOp, ((instBitCodecSessCod ℓ Pt o).encode default).length ≤ capOf o)
    (hImpl : ∀ (pq : SessPrimQuery ℓ Pt) (v : (sessPrimSpec ℓ Pt).Range pq),
      v ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam pq) →
      ((instBitCodecSessCod ℓ Pt pq.1).encode v).length ≤ capOf pq.1)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (hAdv : ∀ X, AdvOK X →
      IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X) :
    SessAdvUnliftSimHoles WFit hI g w qF AdvOK p R where
  hw0 := by omega
  hB28 := by omega
  hw := by omega
  holes := by
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let J := sBase W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    have hPrimStep : ∀ (g' : J.Tag) (x' : (J.dom g').denote) (pq : SessPrimQuery ℓ Pt)
        (F : (i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain) →
          (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → Prop),
        B.toQ g' x' = .inl pq →
        (∀ v : (sessPrimSpec ℓ Pt).Range pq, F (.inr (.inl pq)) v →
          ((instBitCodecSessCod ℓ Pt pq.1).encode v).length ≤ capOf pq.1) →
        ∀ u : (sessPrimSpec ℓ Pt + W).Range (B.toQ g' x'), F (.inr (B.toQ g' x')) u →
          Ans g' x' (B.ansBack g' x' u) := by
      intro g' x' pq F hpq hlen u hu; refine hPrimA g' x' _ pq hpq ?_
      have hfb := B.fwd_back g' x' u
      change (primAddAnsBits (B.toQ g' x') (B.ansFwd g' x' (B.ansBack g' x' u))).length ≤ capOf pq.1
      rw [hfb]; clear hfb; revert u hu
      change ∀ u : (sessPrimSpec ℓ Pt + W).Range (B.toQ g' x'), F (.inr (B.toQ g' x')) u →
        (primAddAnsBits (B.toQ g' x') u).length ≤ capOf pq.1
      rw [hpq]; exact hlen
    have hSimPrim : ∀ (pq : SessPrimQuery ℓ Pt) (v : (sessPrimSpec ℓ Pt).Range pq),
        v ∈ support (P.simAdv W (.inr (.inl pq))) →
        ((instBitCodecSessCod ℓ Pt pq.1).encode v).length ≤ capOf pq.1 := by
      intro pq v hv
      change v ∈ support (liftM (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam pq) :
        OracleComp (unifSpec + W) _) at hv
      rw [← liftComp_eq_liftM, support_liftComp] at hv; exact hImpl pq v hv
    refine ⟨aEnc ℓ Pt, Ans, Q_in, fun _ _ => True, InvN, Reach, hRB,
      compQFit_true (I := reSampI J f) Ans R_re.init (.cons () .nil),
      fun _ t s _ _ _ =>
        compQFit_true (I := reSampI J f) Ans R_re.handle (.cons s (.cons (Cd.qenc t) .nil)),
      fun _ s b _ _ =>
        compQFit_true (I := reSampI J f) Ans R_re.finish (.cons s (.cons b .nil)),
      ?_, ?_, ?_, fun g₀ x' _ y hy => hChWFit g₀ x' y hy, hAdv⟩
    · intro g' x' _
      refine sessBase_apply_wire hI g' x' (F := fun i u => u = advDflt ℓ Pt W i)
        (fun u hu => ?_) (advDflt ℓ Pt W (J.enc g' x')) rfl
      rcases g' with g₁ | (g₂ | g₀)
      · obtain ⟨pq, hpq⟩ := sessBase_toQ_inl_is_prim (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hI g₁ x'
        exact hPrimStep (.inl g₁) x' pq (fun i u => u = advDflt ℓ Pt W i) hpq
          (fun v hv => hv ▸ hDflt pq.1) u hu
      · exact hPrimStep (.inr (.inl g₂)) x' ⟨.samplePt, ()⟩ (fun i u => u = advDflt ℓ Pt W i)
          (sessBase_toQ_smp_eq (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hI g₂ x') (fun v hv => hv ▸ hDflt .samplePt) u hu
      · subst hu; exact hChDflt g₀ x'
    · intro g₁ x' _ u hu
      obtain ⟨pq, hpq⟩ := sessBase_toQ_inl_is_prim (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hI g₁ x'
      exact sessBase_apply_wire hI (.inl g₁) x' (F := fun i u => u ∈ support (P.simAdv W i))
        (hPrimStep (.inl g₁) x' pq (fun i u => u ∈ support (P.simAdv W i)) hpq (hSimPrim pq)) u hu
    · intro g₂ x' _ u hu
      exact sessBase_apply_wire hI (.inr (.inl g₂)) x' (F := fun i u => u ∈ support (P.simAdv W i))
        (hPrimStep (.inr (.inl g₂)) x' ⟨.samplePt, ()⟩ (fun i u => u ∈ support (P.simAdv W i))
          (sessBase_toQ_smp_eq (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) hI g₂ x') (hSimPrim ⟨.samplePt, ()⟩)) u hu

theorem sessAdvSimHoles_of_redHolesRB [Inhabited Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} (hI : WireBij W I) (g : GameWireCodec G)
    {w qF : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I) (hpB : p.B = 35)
    (R : CostedReduction sOps (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (Ans : AnsPred (sBase W C K Dh encPt encT decT lam I))
    (Q_in : G.Domain → Prop) (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach : ℕ → R.σ.denote → Prop)
    (hRB :
      let hw0 : 0 < w := by omega
      let J := sBase W C K Dh encPt encT decT lam I
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      @RedHolesRB _ _ _ _ (reSampI J f) _ _ _ _ _ _ _
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
        p.B w RAMMacros.none (aEnc ℓ Pt) Ans Q_in p.E (reSampEC f p.EC)
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) p.rc
        ((advWire ℓ Pt W g () ()).withBridge (wireBridgeT (reSampI J f))) InvN Reach () qF)
    (hPrimA : ∀ g' x' y, (∀ g₀, g' ≠ .inr (.inr g₀)) → sWireA hI (18 * ℓ + 2 ^ 23) g' x' y →
      Ans g' x' y)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (hAdv : ∀ X, AdvOK X →
      IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X) :
    SessAdvUnliftSimHoles WFit hI g w qF AdvOK p R :=
  sessAdvSimHoles_of_redHolesRB_gen hI g hw64 hw192 AdvOK p hpB R Ans Q_in InvN Reach hRB
    (fun _ => 18 * ℓ + 2 ^ 23)
    (fun g' x' y _ hpq h => hPrimA g' x' y (by intro g₀ hg; subst hg; cases hpq) h)
    (fun o => (sessPrimDefault_ans_bits_le ℓ Pt hPt o).trans (by omega))
    (fun pq v hv => sessPrimImpl_ans_bits_le ℓ Pt hPt C K Dh encPt encT decT lam pq v hv)
    hChDflt hChWFit hAdv

end BaseWireHelpers

end SimBridge

/-! ## §2. Nat-Precise & Byte-Precise `OpHooks` (`sessOpHooks`) and Per-Tag `IfHooks` -/

section Hooks

@[expose] def sessCap (ℓ : ℕ) (Pt : Type) : (atomicSig ℓ Pt).Base → ℕ → ℕ :=
  lenCap (S := atomicSig ℓ Pt) 768

theorem sessCap_sound (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    CapSound (aEnc ℓ Pt) (sessCap ℓ Pt) :=
  lenCap_sound (aEnc ℓ Pt) 768 (atomicLeafIO ℓ Pt hPt).len_le (atomicSig_ioCapSound ℓ Pt)

theorem aEnc_bytes_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ+)
    (x : (atomicSig ℓ Pt).den (.bytes w)) :
    (aEnc ℓ Pt (.bytes w) x).length = 9 * x.length + 1 := by
  change (BitCodec.encode (α := List (BitVec 8)) x).length = 9 * x.length + 1
  rw [encodeList_const_length (α := BitVec 8) 8 (fun _ => by simp) x]; ring

theorem aEnc_pbytes_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ+)
    (x : (atomicSig ℓ Pt).den (.pbytes w)) :
    (aEnc ℓ Pt (.pbytes w) x).length = 9 * x.length + 1 :=
  pb_encode_length (ℓ := ℓ) (Pt := Pt) w x

private theorem len_le_blocks (n w : ℕ) (hw : 0 < w) : n ≤ w * ((n + w - 1) / w) := by
  have := Nat.div_add_mod (n + w - 1) w; have := Nat.mod_lt (n + w - 1) hw; omega

@[expose] def setBaseE {ℓ : ℕ} {Pt : Type} : (t : Ty (atomicSig ℓ Pt)) → Shp t → ℕ → Shp t
  | .base _, s, e => (s.1, e)
  | _, s, _ => s

@[expose] def isSessPureOverride : AtomicPureOp → Bool
  | .pbytesLen _ | .bytesLen _ | .finVal _ | .pu32ToNat | .u8ToNat | .u32ToNat | .u64ToNat
  | .pbytesLit _ _ | .bytesLit _ _ | .pbytesTake _ | .bytesTake _ | .pbytesTakeK _ _
  | .bytesTakeK _ _ | .pbytesDrop _ | .bytesDrop _ | .pbytesCat _ _ | .bytesCat _ _
  | .bytesAppend8 | .bytesAppend16 | .pbytesCons _ _ | .bytesCons _ _ | .pbytesWiden _ _
  | .bytesWiden _ _ | .pbytesToBytes _ | .bytesToPbytes _ | .pbVarint
  | .u32BeBytes | .u64LeBytes | .bv128ToBytes16 | .bv256ToPbytes32 | .bv256ToBytes32
  | .bv512ToBytes64 | .bv512ToPbytes64 | .idKeySerialize | .pkSerialize
  | .plainToBytes | .wrapWhisperWire | .wrapPreKeyWire | .spqrAssembleMsg
  | .splitWhisperWire | .signalMsgParse => true
  | _ => false

@[expose] def sessPureShp (ℓ : ℕ) (Pt : Type) :
    (o : AtomicPureOp) → Shp ((atomicPureOps ℓ Pt).dom o) → Shp ((atomicPureOps ℓ Pt).cod o)
  | .pbytesLen w, s | .bytesLen w, s => (w : ℕ) * (show ℕ × ℕ from s).1
  | .finVal n, _ => n - 1
  | .u8ToNat, _ => 255
  | .pu32ToNat, _ | .u32ToNat, _ => 2 ^ 32 - 1
  | .u64ToNat, _ => 2 ^ 64 - 1
  | .pbytesLit w v, _ | .bytesLit w v, _ => (((v.length + w.val - 1) / w.val : ℕ), 9 * v.length + 1)
  | .pbytesTake w, s | .bytesTake w, s =>
      let m : ℕ := (show ℕ × (ℕ × ℕ) from s).1
      let xs : ℕ × ℕ := (show ℕ × (ℕ × ℕ) from s).2
      ((min ((m + w.val - 1) / w.val) xs.1 : ℕ), min (9 * m + 1) xs.2)
  | .pbytesTakeK _ k, s | .bytesTakeK _ k, s => ((1 : ℕ), min (9 * k.val + 1) (show ℕ × ℕ from s).2)
  | .pbytesDrop _, s | .bytesDrop _, s => (show ℕ × (ℕ × ℕ) from s).2
  | .pbytesCat m n, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod (.pbytesCat m n))
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp (.pbytesCat m n) s)
        ((show (ℕ × ℕ) × (ℕ × ℕ) from s).1.2 + (show (ℕ × ℕ) × (ℕ × ℕ) from s).2.2 - 1)
  | .bytesCat m n, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod (.bytesCat m n))
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp (.bytesCat m n) s)
        ((show (ℕ × ℕ) × (ℕ × ℕ) from s).1.2 + (show (ℕ × ℕ) × (ℕ × ℕ) from s).2.2 - 1)
  | .bytesAppend8, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod .bytesAppend8)
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp .bytesAppend8 s)
        ((show (ℕ × ℕ) × (ℕ × ℕ) from s).1.2 + 72)
  | .bytesAppend16, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod .bytesAppend16)
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp .bytesAppend16 s)
        ((show (ℕ × ℕ) × (ℕ × ℕ) from s).1.2 + 144)
  | .pbytesCons b w, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod (.pbytesCons b w))
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp (.pbytesCons b w) s)
        ((show ℕ × ℕ from s).2 + 9)
  | .bytesCons b w, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod (.bytesCons b w))
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp (.bytesCons b w) s)
        ((show ℕ × ℕ from s).2 + 9)
  | .pbytesWiden w d, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod (.pbytesWiden w d))
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp (.pbytesWiden w d) s)
        (show ℕ × ℕ from s).2
  | .bytesWiden w d, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod (.bytesWiden w d))
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp (.bytesWiden w d) s)
        (show ℕ × ℕ from s).2
  | .pbytesToBytes _, s | .bytesToPbytes _, s => ((show ℕ × ℕ from s).1, (show ℕ × ℕ from s).2)
  | .pbVarint, s =>
      setBaseE ((atomicPureOps ℓ Pt).cod .pbVarint)
        ((genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp .pbVarint s)
        (9 * (bits (show ℕ from s) + 1) + 1)
  | .u32BeBytes, _ => ((1 : ℕ), 9 * 4 + 1)
  | .u64LeBytes, _ => ((1 : ℕ), 9 * 8 + 1)
  | .bv128ToBytes16, _ => ((1 : ℕ), 9 * 16 + 1)
  | .bv256ToPbytes32, _ | .bv256ToBytes32, _ => ((1 : ℕ), 9 * 32 + 1)
  | .bv512ToBytes64, _ | .bv512ToPbytes64, _ => ((1 : ℕ), 9 * 64 + 1)
  | .idKeySerialize, _ | .pkSerialize, _ => ((1 : ℕ), 9 * 33 + 1)
  | .plainToBytes, _ => (((ℓ + 31) / 32 : ℕ), 9 * ℓ + 1)
  | .wrapWhisperWire, _ => (((2 * ℓ + 832 + 31) / 32 : ℕ), 9 * (2 * ℓ + 832) + 1)
  | .wrapPreKeyWire, _ => (((2 * ℓ + 2688 + 31) / 32 : ℕ), 9 * (2 * ℓ + 2688) + 1)
  | .spqrAssembleMsg, _ => ((3 : ℕ), 9 * 96 + 1)
  | .splitWhisperWire, s => (show ℕ × ℕ from s)
  | .signalMsgParse, s =>
      let bs : ℕ × ℕ := (show ℕ × ℕ from s)
      (((1, 8), ((2, 256), ((1, 32), (1, 32)))), (bs, (bs, bs)))
  | o, s => (genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)).opShp o s

@[expose] def sessPureHooks (ℓ : ℕ) (Pt : Type) : OpHooks (atomicPureOps ℓ Pt) :=
  let H0 := genOpHooks (atomicPureOps ℓ Pt) (sessCap ℓ Pt)
  overrideHooks H0 { opShp := sessPureShp ℓ Pt, opIo := H0.opIo } isSessPureOverride

theorem sessPureHooks_sound (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    (sessPureHooks ℓ Pt).Sound (aEnc ℓ Pt) := by
  have hG := genOpHooks_sound (aEnc ℓ Pt) (atomicPureOps ℓ Pt) (sessCap ℓ Pt)
    (sessCap_sound ℓ Pt hPt) (ReductionDsl.atomicPureOps_sizeHonest ℓ Pt) (atomicSig_ioCapSound ℓ Pt)
  have hTake : ∀ {α : Type} (w : ℕ+) (m sm sb se : ℕ) (xs : List α),
      m ≤ sm → (xs.length + w - 1) / w ≤ sb → 9 * xs.length + 1 ≤ se →
      ((xs.take m).length + w - 1) / w ≤ min ((sm + w - 1) / w) sb ∧
      9 * (xs.take m).length + 1 ≤ min (9 * sm + 1) se := fun w m sm sb se xs hm hb he => by
    rw [List.length_take]
    refine ⟨le_min (Nat.div_le_div_right (by omega))
      ((Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
        (Nat.min_le_right _ _) _) 1)).trans hb), ?_⟩
    rcases le_total m xs.length with hle | hle
    · rw [Nat.min_eq_left hle]; omega
    · rw [Nat.min_eq_right hle]; omega
  have hTakeK : ∀ {α : Type} (k : ℕ+) (se : ℕ) (xs : List α), 9 * xs.length + 1 ≤ se →
      ((xs.take k).length + k - 1) / k ≤ 1 ∧ 9 * (xs.take k).length + 1 ≤ min (9 * k.val + 1) se :=
    fun k se xs he => by
      have hk := k.pos; have := List.length_take_le k.val xs
      have : (xs.take k).length ≤ xs.length := by rw [List.length_take]; exact Nat.min_le_right _ _
      exact ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).2 (by omega)), by omega⟩
  have hDrop : ∀ {α : Type} (w : ℕ+) (m sb se : ℕ) (xs : List α),
      (xs.length + w - 1) / w ≤ sb → 9 * xs.length + 1 ≤ se →
      ((xs.drop m).length + w - 1) / w ≤ sb ∧ 9 * (xs.drop m).length + 1 ≤ se :=
    fun w m sb se xs hb he => by
      rw [List.length_drop]; exact ⟨(Nat.div_le_div_right (by omega)).trans hb, by omega⟩
  have hWire : ∀ (ys : Bytes) (B : ℕ), ys.length ≤ B →
      (ys.length + 31) / 32 ≤ (B + 31) / 32 ∧ (aEnc ℓ Pt (.bytes 32) ys).length ≤ 9 * B + 1 :=
    fun ys B hlen => ⟨Nat.div_le_div_right (Nat.add_le_add_right hlen 31),
      by rw [aEnc_bytes_length]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 9 hlen) 1⟩
  refine override_sound (aEnc ℓ Pt) _ _ isSessPureOverride hG fun p ho s x hx => ?_
  have hgp := hG p s x hx; refine ⟨?_, hgp.2⟩
  cases p <;> simp only [isSessPureOverride, Bool.false_eq_true] at ho <;>
    dsimp only [atomicPureOps, AtomicPureOp.eval, sessPureShp, setBaseE, Sat] at hx ⊢
  case pbytesLen w | bytesLen w => exact (len_le_blocks x.length w w.pos).trans (Nat.mul_le_mul_left _ hx.1)
  case finVal _ | u8ToNat | u32ToNat | u64ToNat => exact Nat.le_sub_one_of_lt x.isLt
  case pu32ToNat => exact Nat.le_sub_one_of_lt x.toBitVec.isLt
  case pbytesLit _ _ | bytesLit _ _ => exact ⟨le_rfl, by first | rw [aEnc_pbytes_length] | rw [aEnc_bytes_length]⟩
  case pbytesTake w | bytesTake w =>
    first | rw [aEnc_pbytes_length] at hx ⊢ | rw [aEnc_bytes_length] at hx ⊢
    exact hTake w x.1 s.1 s.2.1 s.2.2 x.2 hx.1 hx.2.1 hx.2.2
  case pbytesTakeK _ k | bytesTakeK _ k =>
    first | rw [aEnc_pbytes_length] at hx ⊢ | rw [aEnc_bytes_length] at hx ⊢
    exact hTakeK k s.2 x hx.2
  case pbytesDrop w | bytesDrop w =>
    first | rw [aEnc_pbytes_length] at hx ⊢ | rw [aEnc_bytes_length] at hx ⊢
    exact hDrop w x.1 s.2.1 s.2.2 x.2 hx.2.1 hx.2.2
  case pbytesCat _ _ | bytesCat _ _ =>
    have h1 := hx.1.2; have h2 := hx.2.2
    first | (rw [aEnc_pbytes_length] at h1 h2; exact ⟨hgp.1.1, by rw [aEnc_pbytes_length, List.length_append]; omega⟩)
          | (rw [aEnc_bytes_length] at h1 h2; exact ⟨hgp.1.1, by rw [aEnc_bytes_length, List.length_append]; omega⟩)
  case bytesAppend8 | bytesAppend16 =>
    have h1 := hx.1.2; rw [aEnc_bytes_length] at h1
    have := List.length_take_le 8 x.2; have := List.length_take_le 16 x.2
    exact ⟨hgp.1.1, by rw [aEnc_bytes_length, List.length_append]; omega⟩
  case pbytesCons _ _ | bytesCons _ _ =>
    have h1 := hx.2
    first | (rw [aEnc_pbytes_length] at h1; exact ⟨hgp.1.1, by rw [aEnc_pbytes_length, List.length_cons]; omega⟩)
          | (rw [aEnc_bytes_length] at h1; exact ⟨hgp.1.1, by rw [aEnc_bytes_length, List.length_cons]; omega⟩)
  case pbytesWiden _ _ | bytesWiden _ _ =>
    exact ⟨hgp.1.1, by
      have h1 := hx.2
      (first | rw [aEnc_pbytes_length] at h1 ⊢ | rw [aEnc_bytes_length] at h1 ⊢); exact h1⟩
  case pbytesToBytes w =>
    obtain ⟨hb, he⟩ := hx; rw [aEnc_pbytes_length] at he
    have hl : (ofU8 x).length = x.length := by simp [ofU8]
    exact ⟨by show ((ofU8 x).length + w - 1) / w ≤ s.1; rw [hl]; exact hb,
      by rw [aEnc_bytes_length, hl]; exact he⟩
  case bytesToPbytes w =>
    obtain ⟨hb, he⟩ := hx; rw [aEnc_bytes_length] at he
    have hl : (toU8 x).length = x.length := by simp [toU8]
    exact ⟨by show ((toU8 x).length + w - 1) / w ≤ s.1; rw [hl]; exact hb,
      by rw [aEnc_pbytes_length, hl]; exact he⟩
  case pbVarint =>
    have := pbVarint_length_le_bits x; have := bits_mono hx
    exact ⟨hgp.1.1, by show (aEnc ℓ Pt (.pbytes 8) _).length ≤ _; rw [aEnc_pbytes_length]; omega⟩
  case u32BeBytes | u64LeBytes | bv128ToBytes16 | bv256ToBytes32 | bv512ToBytes64
     | idKeySerialize | pkSerialize | plainToBytes =>
    exact ⟨by simp [CryptoGames.HMAC.toBEBytes, toLEBytes, CryptoGames.HMAC.keyToBytes32,
        coinBytes_length, IdentityKey.serialize, PublicKey.serialize, AtomicSort.blocks],
      by rw [aEnc_bytes_length]; simp [CryptoGames.HMAC.toBEBytes, toLEBytes,
        CryptoGames.HMAC.keyToBytes32, coinBytes_length, IdentityKey.serialize, PublicKey.serialize]⟩
  case bv256ToPbytes32 | bv512ToPbytes64 =>
    exact ⟨by simp [SignalPqxdh.word256ToBytes, toU8, coinBytes_length, AtomicSort.blocks],
      by rw [aEnc_pbytes_length]; simp [SignalPqxdh.word256ToBytes, toU8, coinBytes_length]⟩
  case wrapWhisperWire =>
    have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
    exact hWire _ (2 * ℓ + 832) (by
      split; · simp
      · have := List.length_take_le (32 * (2 * (ℓ / 32) + 26)) (wireWhisper :: x); omega)
  case wrapPreKeyWire =>
    have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
    exact hWire _ (2 * ℓ + 2688) (by
      split; · simp
      · exact (List.length_take_le (32 * (2 * (ℓ / 32) + 84)) _).trans (by omega))
  case spqrAssembleMsg => exact hWire _ 96 (List.length_take_le 96 _)
  case splitWhisperWire =>
    rcases s with ⟨sb, se⟩; obtain ⟨hb, he⟩ := hx; rw [aEnc_bytes_length] at he
    cases x with
    | nil => exact trivial
    | cons b body =>
        dsimp only; split
        · refine ⟨(Nat.div_le_div_right (by simp : body.length + 31 ≤ (b :: body).length + 31)).trans hb,
            by show (aEnc ℓ Pt (.bytes 32) body).length ≤ se
               rw [aEnc_bytes_length]; simp only [List.length_cons] at he; omega⟩
        · exact trivial
  case signalMsgParse =>
    obtain ⟨hb, he⟩ := hx; rw [aEnc_bytes_length] at he
    split
    · rename_i m _
      have hsub : ∀ ys : Bytes, ys.length ≤ x.length →
          Sat (aEnc ℓ Pt) (.base (.bytes 32)) (s.1, s.2) ys := fun ys hys =>
        ⟨(Nat.div_le_div_right (Nat.add_le_add_right hys 31)).trans hb,
          by show (aEnc ℓ Pt (.bytes 32) ys).length ≤ s.2; rw [aEnc_bytes_length]; omega⟩
      refine ⟨⟨⟨le_rfl, (encode_bitvec_len 8 m.messageVersion).le⟩,
        ⟨⟨le_rfl, (pk_len m.senderRatchetKey).le⟩,
         ⟨⟨le_rfl, (encode_bitvec_len 32 m.counter).le⟩,
          ⟨le_rfl, (encode_bitvec_len 32 m.previousCounter).le⟩⟩⟩⟩,
        ⟨hsub _ (List.length_take_le x.length m.ciphertext),
         ⟨hsub _ (List.length_take_le x.length m.pqRatchet), ?_⟩⟩⟩
      cases m.addresses with | none => exact trivial | some ad => exact hsub _ (List.length_take_le x.length ad)
    · exact trivial

@[expose] def sumOpHooks {S : Sig} {O₁ O₂ : Ops S} (H₁ : OpHooks O₁) (H₂ : OpHooks O₂) :
    OpHooks (Ops.sum O₁ O₂) where
  opShp | .inl o₁, s => H₁.opShp o₁ s | .inr o₂, s => H₂.opShp o₂ s
  opIo  | .inl o₁, s => H₁.opIo o₁ s  | .inr o₂, s => H₂.opIo o₂ s

theorem sumOpHooks_sound {S : Sig} {O₁ O₂ : Ops S}
    {enc : (b : S.Base) → S.den b → List Bool} {H₁ : OpHooks O₁} {H₂ : OpHooks O₂}
    (h₁ : H₁.Sound enc) (h₂ : H₂.Sound enc) : (sumOpHooks H₁ H₂).Sound enc
  | .inl o₁, s, x, hx => h₁ o₁ s x hx
  | .inr o₂, s, x, hx => h₂ o₂ s x hx

@[expose] def sessOpHooks (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OpHooks (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  sumOpHooks (sumOpHooks (sumOpHooks (sumOpHooks (sessPureHooks ℓ Pt)
    (genOpHooks _ (sessCap ℓ Pt))) (genOpHooks _ (sessCap ℓ Pt)))
    (genOpHooks _ (sessCap ℓ Pt))) (genOpHooks _ (sessCap ℓ Pt))

@[expose] def ofCapAndNat {ℓ : ℕ} {Pt : Type} (capBits capNat : ℕ) :
    (t : Ty (atomicSig ℓ Pt)) → Shp t
  | .base _ => ((capBits + 2 : ℕ), capBits)
  | .unit | .bool => ()
  | .nat => capNat
  | .opt t | .tbl t => ofCapAndNat capBits capNat t
  | .prod t u | .sum t u => (ofCapAndNat capBits capNat t, ofCapAndNat capBits capNat u)
  | .list t => (capBits, ofCapAndNat capBits capNat t)

theorem caps_ofCapAndNat {ℓ w capBits capNat : ℕ} {Pt : Type}
    (hb : Fits w capBits) (hn : Fits w capNat) :
    ∀ t : Ty (atomicSig ℓ Pt), Caps w t (ofCapAndNat capBits capNat t)
  | .base _ => hb
  | .unit | .bool => trivial
  | .nat => hn
  | .opt t | .tbl t => caps_ofCapAndNat hb hn t
  | .prod t u | .sum t u => ⟨caps_ofCapAndNat hb hn t, caps_ofCapAndNat hb hn u⟩
  | .list t => ⟨hb, caps_ofCapAndNat hb hn t⟩

theorem natLeavesLt_of_layNoNatTag {ℓ : ℕ} {Pt : Type} (B : ℕ) :
    ∀ {t : Ty (atomicSig ℓ Pt)} (L : Lay t), layNoNatTag L = true → ∀ v : t.denote, NatLeavesLt B t v
  | _, .unit, _, _ | _, .bool, _, _ | _, .base _ _, _, _ | _, .opt _, _, none => trivial
  | _, .nat, h, _ | _, .natFix _, h, _ | _, .tag _, h, _ => Bool.noConfusion h
  | _, .opt L, h, some a => natLeavesLt_of_layNoNatTag B L h a
  | _, .prod Lt Lu, h, (a, b) =>
      ⟨natLeavesLt_of_layNoNatTag B Lt (Bool.and_eq_true_iff.1 h).1 a,
       natLeavesLt_of_layNoNatTag B Lu (Bool.and_eq_true_iff.1 h).2 b⟩
  | _, .sum Lt _, h, .inl a => natLeavesLt_of_layNoNatTag B Lt (Bool.and_eq_true_iff.1 h).1 a
  | _, .sum _ Lu, h, .inr b => natLeavesLt_of_layNoNatTag B Lu (Bool.and_eq_true_iff.1 h).2 b
  | _, .list L, h, _ => fun x _ => natLeavesLt_of_layNoNatTag B L h x

private theorem natToBits_length_pos : ∀ n : ℕ, 0 < n → (natToBits n).length = bits n := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn; cases n with
    | zero => omega
    | succ k =>
      rw [natToBits, List.length_cons]; unfold bits
      rcases Nat.lt_or_ge (k + 1) 2 with hlt | hge
      · have hk0 : k = 0 := by omega
        subst hk0; simp [natToBits]
      · have h1 := ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by omega))
          ((Nat.le_div_iff_mul_le (by omega)).2 (by omega))
        unfold bits at h1; rw [Nat.log_of_one_lt_of_le (by omega) hge, h1]

private theorem adm_base_blocks_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (b : (atomicSig ℓ Pt).Base) (ha : adm ℓ Pt (.base b) = true) (v : (atomicSig ℓ Pt).den b) :
    (atomicSig ℓ Pt).sz b v ≤ (aEnc ℓ Pt b v).length + 2 := by
  have hDiv : ∀ (n : ℕ) (w : ℕ+), (n + (w : ℕ) - 1) / (w : ℕ) ≤ n := fun n w => by
    have hw := w.pos; have := Nat.mul_le_mul_left n hw
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hw).2 (by rw [Nat.succ_mul]; omega))
  cases b with
  | pbytes w => rw [aEnc_pbytes_length]; have := hDiv v.length w; show (v.length + w - 1) / w ≤ _; omega
  | bytes w => rw [aEnc_bytes_length]; have := hDiv v.length w; show (v.length + w - 1) / w ≤ _; omega
  | plain => change ℓ / 32 + 1 ≤ (BitCodec.encode v).length + 2; rw [encode_plain_len]; omega
  | fin _ =>
      change max 1 (bits v.val) ≤ (BitCodec.encode v.val).length + 2; rw [encode_nat_length_eq]
      by_cases hv0 : v.val = 0
      · rw [hv0]; simp [bits, natToBits]
      · have := natToBits_length_pos v.val (Nat.pos_of_ne_zero hv0); omega
  | pu32 | u8 | u32 | u64 | bv128 | bv256 | pt | bv512 | pk | idKey =>
      dsimp only [atomicSig, AtomicSort.blocks]; omega
  | ghostSt | binSt => simp [adm, aFrame] at ha

theorem sat_ofCapAndNat_of_layEnc {ℓ capBits capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (v : t.denote),
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v).length ≤ capBits →
      NatLeavesLt (capNat + 1) t v → Sat (aEnc ℓ Pt) t (ofCapAndNat capBits capNat t) v
  | .base b, ha, v, hlen, _ => by
      simp only [sLayPt, layEnc] at hlen
      exact ⟨(adm_base_blocks_le b ha v).trans (Nat.add_le_add_right hlen 2), hlen⟩
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .opt _, _, none, _, _ => trivial
  | .nat, _, _, _, hnl => Nat.lt_succ_iff.mp hnl
  | .opt t, ha, some a, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact sat_ofCapAndNat_of_layEnc t ha a (Nat.le_of_succ_le hlen) hnl
  | .prod t u, ha, (a, b), hlen, hnl => by
      obtain ⟨hat, hau⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layEnc, List.length_append] at hlen
      exact ⟨sat_ofCapAndNat_of_layEnc t hat a (by omega) hnl.1,
             sat_ofCapAndNat_of_layEnc u hau b (by omega) hnl.2⟩
  | .sum t _, ha, .inl a, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact sat_ofCapAndNat_of_layEnc t (Bool.and_eq_true_iff.1 ha).1 a (Nat.le_of_succ_le hlen) hnl
  | .sum _ u, ha, .inr b, hlen, hnl => by
      simp only [sLayPt, layEnc, List.length_cons] at hlen
      exact sat_ofCapAndNat_of_layEnc u (Bool.and_eq_true_iff.1 ha).2 b (Nat.le_of_succ_le hlen) hnl
  | .list t, ha, l, hlen, hnl => by
      simp only [sLayPt, layEnc] at hlen
      exact ⟨(Nat.le_of_lt (length_lt_layEncList (sLayPt ℓ Pt t (adm_noTbl t ha)) l)).trans hlen,
        fun x hx => sat_ofCapAndNat_of_layEnc t ha x
          ((mem_layEnc_le_layEncList (sLayPt ℓ Pt t (adm_noTbl t ha)) l x hx).trans hlen) (hnl x hx)⟩
  | .tbl _, ha, _, _, _ => (adm_noTbl _ ha).elim

section IfHooksAt

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReI" => SessReI W C K Dh encPt encT decT lam I w

@[expose] def sessIfHooksAt (hw0 : 0 < w)
    (ansShpTag : (g : (sBaseI).Tag) → Shp ((sBaseI).cod g)) : IfHooks (sReI hw0) where
  smpShp s sx :=
    let J := sReI hw0
    ofB (sessCap ℓ Pt) (fitB _ sx + J.smp.sCost s) (J.smp.sTy s)
  ansShp g _ := ansShpTag g

theorem sessIfHooksAt_smpSound (hw0 : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (ansShpTag : (g : (sBaseI).Tag) → Shp ((sBaseI).cod g)) :
    (sessIfHooksAt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hw0 ansShpTag).SmpSound (aEnc ℓ Pt) :=
  fun s sx x hx y hy =>
    sat_of_fits (aEnc ℓ Pt) (sessCap ℓ Pt) (sessCap_sound ℓ Pt hPt) _ _ _
      (sessReSampI_sampSizeHonest ℓ Pt W C K Dh encPt encT decT lam I hw0 s x _
        (fits_of_sat (aEnc ℓ Pt) _ sx x hx) y hy)

theorem sessIfHooksAt_ansSound (hw0 : 0 < w) {A : AnsPred (sReI hw0)}
    (ansShpTag : (g : (sBaseI).Tag) → Shp ((sBaseI).cod g))
    (hAns : ∀ g x y, A g x y → Sat (aEnc ℓ Pt) ((sBaseI).cod g) (ansShpTag g) y) :
    (sessIfHooksAt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hw0 ansShpTag).AnsSound (aEnc ℓ Pt) A :=
  fun g _ x y _ hy => hAns g x y hy

end IfHooksAt

end Hooks

/-! ## §3. `min`-Gated `.bytesEq`/`.pbytesEq` Excess (`sessGateHooks`) & `dynX` Bounds -/

section MinGateAndDynX

@[expose] def sessLeaf (ℓ L G : ℕ) {Pt : Type} :
    (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → Prop
  | .pbytes _, x | .bytes _, x => x.length ≤ L
  | .ghostSt, g => ReductionDsl.ghostStIo g ≤ G
  | .binSt, bs => ReductionDsl.binStIo bs ≤ G
  | _, _ => True

@[expose] def sessLeafCap (ℓ L G : ℕ) : AtomicSort → ℕ
  | .pbytes _ | .bytes _ => (L + 31) / 32 + 1
  | .plain => ℓ / 32 + 1
  | .bv512 | .pk | .idKey => 2
  | .fin n => bits n / 256 + 1
  | .ghostSt | .binSt => G
  | _ => 1

theorem sessLeaf_io_le (ℓ L G : ℕ) {Pt : Type} :
    ∀ (b : (atomicSig ℓ Pt).Base) (x : (atomicSig ℓ Pt).den b),
      sessLeaf ℓ L G b x → (atomicSig ℓ Pt).io b x ≤ sessLeafCap ℓ L G b := by
  intro b x h; cases b with
  | pbytes _ | bytes _ =>
      have := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right h 31)
      show (x.length + 31) / 32 + 1 ≤ (L + 31) / 32 + 1; omega
  | fin n =>
      have := Nat.div_le_div_right (c := 256) (bits_mono (Nat.le_of_lt x.isLt))
      show bits x.val / 256 + 1 ≤ bits n / 256 + 1; omega
  | ghostSt | binSt => exact h
  | _ => exact le_rfl

@[expose] def sessExcB (L G : ℕ) : AtomicSort → ℕ × ℕ → ℕ
  | .pbytes w, s | .bytes w, s => min ((w : ℕ) * s.1 - L) (s.2 - (9 * L + 1))
  | .ghostSt, s => 64 * (s.1 + 1) ^ 3 - G
  | .binSt, s => 8 * (s.1 + 1) ^ 2 - G
  | _, _ => 0

@[expose] def sessExc {ℓ : ℕ} {Pt : Type} (L G Nb K : ℕ) :
    (t : Ty (atomicSig ℓ Pt)) → Shp t → ℕ
  | .base b, s => sessExcB L G b s
  | .unit, _ | .bool, _ | .tbl _, _ => 0
  | .nat, s => bits (show ℕ from s) - Nb
  | .opt t, s => sessExc L G Nb K t s
  | .prod t u, s | .sum t u, s => sessExc L G Nb K t s.1 + sessExc L G Nb K u s.2
  | .list t, s => ((show ℕ from s.1) - K) + sessExc L G Nb K t s.2

private theorem blob_le_of_exc_zero (L n w s1 s2 : ℕ) (hw : 0 < w)
    (hb : (n + w - 1) / w ≤ s1) (he : 9 * n + 1 ≤ s2)
    (hx : min (w * s1 - L) (s2 - (9 * L + 1)) = 0) : n ≤ L := by
  have := len_le_blocks n w hw; have := Nat.mul_le_mul_left w hb
  rcases Nat.min_eq_zero_iff.mp hx with h | h <;> omega

theorem sessLeafLe_of_sat {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (L G Nb K : ℕ) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (s : Shp t) (v : t.denote),
      Sat (aEnc ℓ Pt) t s v → sessExc L G Nb K t s = 0 → Ty.LeafLe (sessLeaf ℓ L G) Nb K t v
  | .base b, s, v, hv, hx => by
      cases b with
      | pbytes w =>
          have he := hv.2; rw [aEnc_pbytes_length] at he
          exact blob_le_of_exc_zero L v.length w s.1 s.2 w.pos hv.1 he hx
      | bytes w =>
          have he := hv.2; rw [aEnc_bytes_length] at he
          exact blob_le_of_exc_zero L v.length w s.1 s.2 w.pos hv.1 he hx
      | ghostSt =>
          have h1 : ReductionDsl.ghostStBlocks v ≤ s.1 := hv.1
          have := ghostStIo_le v (le_refl _)
          have : (ReductionDsl.ghostStBlocks v + 1) ^ 3 ≤ (s.1 + 1) ^ 3 :=
            Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) 3
          have : 64 * (s.1 + 1) ^ 3 - G = 0 := hx; show ReductionDsl.ghostStIo v ≤ G; omega
      | binSt =>
          have h1 : ReductionDsl.binStBlocks v ≤ s.1 := hv.1
          have := binStIo_le v (le_refl _)
          have : (ReductionDsl.binStBlocks v + 1) ^ 2 ≤ (s.1 + 1) ^ 2 :=
            Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) 2
          have : 8 * (s.1 + 1) ^ 2 - G = 0 := hx; show ReductionDsl.binStIo v ≤ G; omega
      | _ => trivial
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .tbl _, _, _, _, _ | .opt _, _, none, _, _ => trivial
  | .nat, s, n, hv, hx => by
      have := bits_mono (a := n) (b := s) hv; have : bits s - Nb = 0 := hx; show bits n ≤ Nb; omega
  | .opt t, s, some a, hv, hx => sessLeafLe_of_sat L G Nb K t s a hv hx
  | .prod t u, s, v, hv, hx => by
      have : sessExc L G Nb K t s.1 + sessExc L G Nb K u s.2 = 0 := hx
      exact ⟨sessLeafLe_of_sat L G Nb K t s.1 v.1 hv.1 (by omega),
             sessLeafLe_of_sat L G Nb K u s.2 v.2 hv.2 (by omega)⟩
  | .sum t u, s, .inl a, hv, hx => by
      have : sessExc L G Nb K t s.1 + sessExc L G Nb K u s.2 = 0 := hx
      exact sessLeafLe_of_sat L G Nb K t s.1 a hv (by omega)
  | .sum t u, s, .inr b, hv, hx => by
      have : sessExc L G Nb K t s.1 + sessExc L G Nb K u s.2 = 0 := hx
      exact sessLeafLe_of_sat L G Nb K u s.2 b hv (by omega)
  | .list t, s, l, hv, hx => by
      have : ((show ℕ from s.1) - K) + sessExc L G Nb K t s.2 = 0 := hx
      have : l.length ≤ (show ℕ from s.1) := hv.1
      exact ⟨by omega, fun x hx => sessLeafLe_of_sat L G Nb K t s.2 x (hv.2 x hx) (by omega)⟩

section GateOps

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sOps" => atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam

@[expose] def sessCallExc (L G Nb K : ℕ) (H : OpHooks sOps) (o : (sOps).Op)
    (s : Shp ((sOps).dom o)) : ℕ :=
  match o, s with
  | .inl (.inl (.inl (.inl (.bytesEq m₁ m₂)))), s' =>
      min (sessExcB L G (.bytes m₁) (show (ℕ × ℕ) × (ℕ × ℕ) from s').1)
          (sessExcB L G (.bytes m₂) (show (ℕ × ℕ) × (ℕ × ℕ) from s').2)
  | .inl (.inl (.inl (.inl (.pbytesEq m₁ m₂)))), s' =>
      min (sessExcB L G (.pbytes m₁) (show (ℕ × ℕ) × (ℕ × ℕ) from s').1)
          (sessExcB L G (.pbytes m₂) (show (ℕ × ℕ) × (ℕ × ℕ) from s').2)
  | o', s' => sessExc L G Nb K _ s' + sessExc L G Nb K _ (H.opShp o' s')

@[expose] def sessGateHooks (w L G Nb K : ℕ) (H : OpHooks sOps) : OpHooks sOps where
  opShp := H.opShp
  opIo o s := H.opIo o s + 2 ^ w * sessCallExc L G Nb K H o s

theorem sessGateHooks_sound [BitCodec Pt] (w L G Nb K : ℕ) (H : OpHooks sOps)
    (hH : H.Sound (aEnc ℓ Pt)) : (sessGateHooks w L G Nb K H).Sound (aEnc ℓ Pt) :=
  fun o s x hx => let ⟨h1, h2⟩ := hH o s x hx; ⟨h1, h2.trans (Nat.le_add_right _ _)⟩

private theorem sessCallExc_zero_of_fits (w L G Nb K : ℕ) (hw : 0 < w) (H : OpHooks sOps)
    (o : (sOps).Op) (s : Shp ((sOps).dom o))
    (hf : Fits w (opFitsK * w * ((sessGateHooks w L G Nb K H).opIo o s + 1))) :
    sessCallExc L G Nb K H o s = 0 := by
  have hf' : opFitsK * w * (H.opIo o s + 2 ^ w * sessCallExc L G Nb K H o s + 1) < 2 ^ w := hf
  rcases Nat.eq_zero_or_pos (sessCallExc L G Nb K H o s) with h0 | hpos
  · exact h0
  · have := Nat.le_mul_of_pos_right (2 ^ w) hpos
    have := Nat.le_mul_of_pos_left (H.opIo o s + 2 ^ w * sessCallExc L G Nb K H o s + 1)
      (Nat.mul_pos (by decide : 0 < opFitsK) hw)
    omega

end GateOps

@[expose] def sessCw (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K_ml : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (L G Nb K : ℕ)
    (o : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).Op) : ℕ :=
  let O := atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam
  1377 * (O.cost o + opCapL O (sessLeafCap ℓ L G) Nb K o)

section GateDynX

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sOps" => atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam

theorem sessOpWeight_le_of_gate (hw64 : 64 ≤ w) (L G Nb K : ℕ) (H : OpHooks sOps)
    (hH : H.Sound (aEnc ℓ Pt)) (o : (sOps).Op) (s : Shp ((sOps).dom o)) (x : ((sOps).dom o).denote)
    (hx : Sat (aEnc ℓ Pt) _ s x)
    (hf : Fits w (opFitsK * w * ((sessGateHooks w L G Nb K H).opIo o s + 1))) :
    1377 * (sOps).cost o +
      1377 * sessPureOpSz ℓ Pt (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w o x ≤
      sessCw ℓ Pt C K_ml Dh encPt encT decT lam L G Nb K o := by
  have hex := sessCallExc_zero_of_fits w L G Nb K (by omega) H o s hf
  have hBlobEq : ∀ (n₁ n₂ : ℕ) (m₁ m₂ : ℕ+) (s₁ s₂ : ℕ × ℕ),
      (n₁ + m₁ - 1) / m₁ ≤ s₁.1 → 9 * n₁ + 1 ≤ s₁.2 →
      (n₂ + m₂ - 1) / m₂ ≤ s₂.1 → 9 * n₂ + 1 ≤ s₂.2 →
      min (min ((m₁ : ℕ) * s₁.1 - L) (s₁.2 - (9 * L + 1)))
          (min ((m₂ : ℕ) * s₂.1 - L) (s₂.2 - (9 * L + 1))) = 0 →
      min n₁ n₂ / w + 1 ≤ (L + 31) / 32 + 1 := fun n₁ n₂ m₁ m₂ s₁ s₂ ha1 ha2 hb1 hb2 hmin => by
    have hminL : min n₁ n₂ ≤ L := by
      rcases Nat.min_eq_zero_iff.mp hmin with h1 | h2
      · exact (Nat.min_le_left _ _).trans (blob_le_of_exc_zero L n₁ m₁ s₁.1 s₁.2 m₁.pos ha1 ha2 h1)
      · exact (Nat.min_le_right _ _).trans (blob_le_of_exc_zero L n₂ m₂ s₂.1 s₂.2 m₂.pos hb1 hb2 h2)
    have := Nat.div_le_div_right (c := w) hminL
    have := Nat.div_le_div_left (a := L) hw64 (by norm_num)
    have := (Nat.div_le_div_left (a := L) (by norm_num : 32 ≤ 64) (by norm_num)).trans
      (Nat.div_le_div_right (by omega : L ≤ L + 31))
    omega
  rcases o with (((p | _) | _) | _) | _
  · cases p with
    | bytesEq m₁ m₂ | pbytesEq m₁ m₂ =>
        rcases x with ⟨a, b⟩; dsimp only [sessCallExc, sessExcB] at hex
        have ha := hx.1.2; have hb := hx.2.2
        first | rw [aEnc_bytes_length] at ha hb | rw [aEnc_pbytes_length] at ha hb
        have := hBlobEq a.length b.length m₁ m₂ s.1 s.2 hx.1.1 ha hx.2.1 hb hex
        change 1377 * _ + 1377 * (min a.length b.length / w + 1) ≤
          1377 * (_ + (((L + 31) / 32 + 1 + ((L + 31) / 32 + 1) + 1) + 1)); omega
    | _ =>
        dsimp only [sessCallExc] at hex
        have hCall : CallLe (O := sOps) (sessLeaf ℓ L G) Nb K (.inl (.inl (.inl (.inl _)))) x :=
          ⟨sessLeafLe_of_sat L G Nb K _ s x hx (by omega),
           sessLeafLe_of_sat L G Nb K _ _ _ (hH _ s x hx).1 (by omega)⟩
        have := ioW_le_opCapL (O := sOps) (sessLeaf_io_le ℓ L G) _ x hCall
        have := sessPureOpSz_le_ioW (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hw64 _ x
        dsimp only [sessCw]; omega
  all_goals change 1377 * _ + 1377 * 0 ≤ _; dsimp only [sessCw]; omega

end GateDynX

@[expose] def sessBigL {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (C : Crypto) (K_ml : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (L G Nb K : ℕ) (wq : I.Tag → ℕ) :
    SiteW (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam) I :=
  bigW (sessCw ℓ Pt C K_ml Dh encPt encT decT lam L G Nb K) (fun _ => 6) wq

theorem dynX_sess_le_of_sokd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (M : RAMMacros)
    {A : AnsPred (SessReI W C K_ml Dh encPt encT decT lam I w (by omega))}
    (hfin : GsuppFiniteAll (SessReI W C K_ml Dh encPt encT decT lam I w (by omega)) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)) (L G Nb K : ℕ)
    (wq : (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I).Tag → ℕ)
    (H : OpHooks (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (hH : H.Sound (aEnc ℓ Pt))
    (PG : (t : Ty (atomicSig ℓ Pt)) → Shp t → Prop)
    (hq : ∀ g (sh : Shp ((sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I).dom g)) v,
      Sat (aEnc ℓ Pt) _ sh v → PG _ sh → qc.XQ g v + 6 ≤ wq g)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)
      (SessReI W C K_ml Dh encPt encT decT lam I w (by omega)) Γ t)
    (ε : AEnv Γ) (U : Shp t)
    (hD : SOKD w (aEnc ℓ Pt) A (sessGateHooks w L G Nb K H) PG ε cm U)
    (ρ : Env Γ) (hρ : EnvSat (aEnc ℓ Pt) ε ρ) :
    dynX A (sessDynKit hw64 hw192 M hfin qc).W cm ρ ≤
      compSum (sessBigL (SessReI W C K_ml Dh encPt encT decT lam I w (by omega))
        C K_ml Dh encPt encT decT lam L G Nb K wq) cm := by
  have hH' := sessGateHooks_sound w L G Nb K H hH
  refine dynX_le_compSum_opCharge A (sessDynKit hw64 hw192 M hfin qc).W
    (sessCw ℓ Pt C K_ml Dh encPt encT decT lam L G Nb K) (fun _ => 6) wq
    (fun e ρ => RX w (aEnc ℓ Pt) (sessGateHooks w L G Nb K H) PG e ρ)
    ?_ (fun _ _ _ _ _ => le_rfl) ?_ cm ρ (hD ρ hρ).2
  · intro _ _ e ρ' ⟨ε', hε', hok, _⟩
    exact aExpr_calls w (aEnc ℓ Pt) _ hH' _
      (fun o s x hx hf => sessOpWeight_le_of_gate hw64 L G Nb K H hH o s x hx hf) e ε' ρ' hε' hok
  · intro g _ e ρ' ⟨ε', hε', hok, hpg⟩
    exact hq g _ _ (aExpr_sound w (aEnc ℓ Pt) _ hH' e ε' ρ' hε' hok).2 hpg

section DynXComb

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem dynX_bind_le (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {a b : Ty S}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) {Bc Bk : ℕ}
    (hc : dynX A W c ρ ≤ Bc)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), dynX A W k (.cons x ρ) ≤ Bk) :
    dynX A W (.bind c k) ρ ≤ Bc + Bk := by
  refine Nat.add_le_add hc ?_
  by_cases hne : (gsupp I A (wireEval c ρ)).Nonempty
  · exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hk x hx)
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

theorem dynX_caseSum_le (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {a b t : Ty S}
    (e : Expr O Γ (.sum a b)) (l : Comp O I (a :: Γ) t) (r : Comp O I (b :: Γ) t) (ρ : Env Γ)
    {Be Bbody : ℕ} (he : exprWork W.f e ρ ≤ Be)
    (hl : ∀ va, e.eval ρ = .inl va → dynX A W l (.cons va ρ) ≤ Bbody)
    (hr : ∀ vb, e.eval ρ = .inr vb → dynX A W r (.cons vb ρ) ≤ Bbody) :
    dynX A W (.caseSum e l r) ρ ≤ Be + Bbody := by
  refine Nat.add_le_add he ?_
  cases hx : e.eval ρ with | inl va => exact hl va hx | inr vb => exact hr vb hx

theorem dynX_caseOpt_le (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {a t : Ty S}
    (e : Expr O Γ (.opt a)) (n : Comp O I Γ t) (s : Comp O I (a :: Γ) t) (ρ : Env Γ)
    {Be Bbody : ℕ} (he : exprWork W.f e ρ ≤ Be)
    (hn : e.eval ρ = none → dynX A W n ρ ≤ Bbody)
    (hs : ∀ va, e.eval ρ = some va → dynX A W s (.cons va ρ) ≤ Bbody) :
    dynX A W (.caseOpt e n s) ρ ≤ Be + Bbody := by
  refine Nat.add_le_add he ?_
  cases hx : e.eval ρ with | none => exact hn hx | some va => exact hs va hx

theorem dynX_ite_le (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {t : Ty S}
    (b : Expr O Γ .bool) (c d : Comp O I Γ t) (ρ : Env Γ) {Bb Bbody : ℕ}
    (hb : exprWork W.f b ρ ≤ Bb) (hc : b.eval ρ = true → dynX A W c ρ ≤ Bbody)
    (hd : b.eval ρ = false → dynX A W d ρ ≤ Bbody) :
    dynX A W (.ite b c d) ρ ≤ Bb + Bbody := by
  refine Nat.add_le_add hb ?_
  cases hx : b.eval ρ with | false => exact hd hx | true => exact hc hx

end DynXComb

end MinGateAndDynX

end Computational.Proofs.WordRAM.Session.SessLiftSOK
