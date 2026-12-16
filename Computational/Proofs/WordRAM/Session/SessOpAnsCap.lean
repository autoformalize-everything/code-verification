/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8TightCodecs  -- proof-setup: allow-public-import mkSessQueryCodeOfChal_cap, mkSessQueryCodeAll_cap, f8ChalQC_tight, and fsChalQC_tight appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import DFSimPkg, dfStepTD, dfStepTS, and sLayPtK appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import SessAdvUnliftSimHoles and sessPrimDefault_ans_bits_le appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Per-`SessOp` Primitive Answer Caps (`sessOpAnsCap`) and Tight `QueryCode`s (`Session/SessOpAnsCap`)

**Not trusted.** Implements per-`SessOp` primitive answer caps `sessOpAnsCap ℓ`, `AnsPred`s,
`GsuppFiniteAll`, `SessAdvUnliftSimHoles` bridges, and `mkSessQueryCode{OfChal,All}_opCap`
with `QueryCodeOKOn` and `RedGenOK1 35` across C7 and C8.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (sessPrimAnsBudget)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG advWire gameOf)
open CryptoVerification.LibsignalSpqrV1 (MlKem ChainEpochDirection spqrHkdfWith)
open MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRangeCodec RAMMacros
  RAMSnapshot)
open ReductionDsl (CKATag CostedReduction FSAEADTag GameCodec Iface PK PRNGTag PlainT PtT SMTag
  SMTagDF Ty atomicFig8Ops atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface fig8CtOfV
  fig8CtT fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsRecvStOfV fsRecvStT fsRrDec fsRrT fsSendStOfV
  fsSendStT fsaeadHeaderIface lctOfV lctT lpubOfV lpubT prngTargetIface smRrDec smRrT)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod sessPrimImpl sessPrimSpec
  spqrChainNextKeyEval)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)

namespace Computational.Proofs.WordRAM.Session.SessOpAnsCap

open Abstract.ShortAnsWitness (encode_bitvec_len encode_bool_len encode_bv8_list_len
  encode_option_len_le encode_option_none_len encode_option_some_len encode_prod_len
  encode_sum_inl_len encode_sum_inr_len sessPrimImpl_shortAnsAt shortAnsAt_sessPrimSigma_iff)
open Compile.CodeSizeDepth (RedOps)
open Compile.CompCompile (compReq)
open Compile.CompCompileOn (QueryCodeOKOn)
open Compile.CompGen (PrimOKC)
open Compile.CompileSim (AllGameQueries RedGenOK1 RedHolesRB)
open Compile.ExtAssembleC (QueryCode QueryR)
open Compile.GsuppFiniteA (GsuppFiniteAll)
open Compile.Interface (AnsPred numRegs)
open Compile.MacroWordAtomic (pk_len)
open Compile.Phase (Hmax InvN LayoutOK fits_mono)
open Compile.QueryG (PrimOKC.mono_time regQ)
open Compile.ReSamp (SampFn reSampI reSampR)
open Form1.SessionCodecsLawful (lawful_ckaG_sigma lawful_fig8DFG_domain lawful_fig8G_domain
  lawful_fsG_domain lawful_fsG_sigma lawful_primAdd_domain lawful_prngG_sigma)
open Native.DesComb (layEnc_prod)
open Native.DesCost (ndesTD)
open Native.Layout (layEnc)
open Native.PqLay (aEnc)
open Native.SerI (NSerI)
open Native.SessAnsBridge (adm_noTbl ckaCod_adm fsaeadHeaderCod_adm grpCod_adm grpCod_layEnc
  prngCod_adm sLay_ckaSt_layEnc sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc sLay_fsRr_layEnc
  sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc
  spqrCod_adm spqrCod_layEnc symCod_adm symCod_layEnc)
open Native.SessLay (adm sLay sLay_layEnc)
open Native.SessLayPt (ptBitsOf sLayPt)
open Native.SessQuerySer (ckaChalSer ckaChalSer_bits_inr curveOpDomSer curveOpDomSer_bits
  fig8SmChalSer fig8SmChalSer_bits_inr fig8SmDFChalSer fig8SmDFChalSer_bits_inr
  fsaeadHeaderChalSer fsaeadHeaderChalSer_bits_inr grpOpDomSer grpOpDomSer_bits layNoNatTag
  prngChalSer prngChalSer_bits_inr ptDecDomSer ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits
  regQ_ge13 samplePtDomSer samplePtDomSer_bits spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat
  symOpDomSer symOpDomSer_bits)
open Session.Fig8AstOps (gsuppFiniteAll_of_lawfulSigma_sessWireAnsA mkSessQueryCodeOfChal_queryR)
open Session.Fig8ChallCodecs (fig8CapNat fig8ChalAnsA_at fig8Cod_adm_ne_cr fig8DFCod_adm_ne_cr
  fsCapNat fsChalAnsA_at)
open Session.Fig8Compile (SessRedParams cka_primAdd_domain fig8ToSessOps liftSessBaseRed
  prng_primAdd_domain reSampEC sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij
  withAtomicSmp)
open Session.Fig8ExtCode (ChalTargetPrimOK ckaG_sigma_split fig8DFG_sigma_split fig8G_sigma_split
  fig8ToSessOps_redOps fig8UnliftedOpB fsG_sigma_split mkNativeChalQueryCode mkSessQueryCodeOfChal
  primAddAnsBits prngG_sigma_split reSampQC reSamp_liftFig8_queriesIn_flat sessBaseExtCodeC
  sessFlatTag sessPureExtCode sessRedGenOK1_of_queryCodeOKOn sessWireAnsA)
open Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Session.Fig8PhaseCodecs (fig8SmDFCodecCode)
open Session.Fig8TightCodecs (f8ChalQC_tight fsChalQC_tight mkSessQueryCodeAll_cap
  mkSessQueryCodeOfChal_cap sessTag_primOKC_at_cap sessTag_primOKC_capNat_tight)
open Session.Fig8WireBij (ckaWireBij fig8AnsFwd fig8DFAnsFwd fig8DFToQ fig8SmDFWireBij
  fig8SmWireBij fig8ToQ fsHdrAnsFwd fsHdrToQ fsaeadHeaderWireBij prngWireBij)
open Session.LiftCompile (wireBridgeT)
open Session.LinkSlices (sessQueryMaxF8)
open Session.NatFieldsFit (natFieldsFit)
open Session.OuterDFChalAt (dfChalAnsA_at dfChalQC_at dfChalQC_at_cr_primOKC f8ChalQC_at
  f8ChalQC_at_cr_primOKC)
open Session.OuterDFDeliverForgeLift (DFSimPkg dfSimPkg_to_natCodecHolesRB dfStepTD dfStepTS
  mkSessQueryCodeOfChal_cap_prim_XQ_le)
open Session.OuterDFNativeKit (mkSessQueryCodeAll_queryR)
open Session.OuterDFNativeKitSpqr (spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits)
open Session.OuterDFPhaseCap (df_gsuppFiniteAll_of_wire_cr)
open Session.SessLiftSOK (f8_gsuppFiniteAll_of_wire_cr sessAdvSimHoles_of_redHolesRB_gen
  sessPrimDefault_ans_bits_le sessPrimImpl_sym_large_le)
open Session.SpkExtCode (nativeRC)

/-! ## §1. Per-`SessOp` Answer Cap (`sessOpAnsCap`) & `sessPrimImpl` / `default` Bounds -/

@[expose] def sessOpAnsCap (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcEnc | .sym .aes256CbcDec | .sym .signalMsgEncode => 18 * ℓ + 2 ^ 14
  | .spqr .spqrChainNextKey => 1024
  | .spqr _ => 2 ^ 23
  | _ => 1024

theorem sessOpAnsCap_ge_1024 (ℓ : ℕ) (o : SessOp) : 1024 ≤ sessOpAnsCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _ <;>
    first | (cases o <;> dsimp only [sessOpAnsCap] <;> omega) | (dsimp only [sessOpAnsCap]; omega)

theorem sessOpAnsCap_le_primCap (ℓ : ℕ) (o : SessOp) : sessOpAnsCap ℓ o ≤ 18 * ℓ + 2 ^ 23 := by
  rcases o with o | o | o | _ | _ | o | _ <;>
    first | (cases o <;> dsimp only [sessOpAnsCap] <;> omega) | (dsimp only [sessOpAnsCap]; omega)

theorem fits_sessOpAnsCap {ℓ w : ℕ} (h : Fits w (18 * ℓ + 2 ^ 23)) (o : SessOp) :
    Fits w (sessOpAnsCap ℓ o) :=
  fits_mono (sessOpAnsCap_le_primCap ℓ o) h

theorem sessPrimDefault_ans_bits_le_opCap (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (o : SessOp) :
    ((instBitCodecSessCod ℓ Pt o).encode default).length ≤ sessOpAnsCap ℓ o :=
  (sessPrimDefault_ans_bits_le ℓ Pt hPt o).trans (sessOpAnsCap_ge_1024 ℓ o)

theorem sessPrimImpl_ans_bits_le_opCap (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q : SessPrimQuery ℓ Pt) (a : (sessPrimSpec ℓ Pt).Range q)
    (ha : a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q)) :
    ((instBitCodecSessCod ℓ Pt q.1).encode a).length ≤ sessOpAnsCap ℓ q.1 := by
  have hshort := sessPrimImpl_shortAnsAt ℓ Pt hPt C K Dh encPt encT decT lam q a ha
  rw [shortAnsAt_sessPrimSigma_iff] at hshort
  have hBool : ∀ b : Bool, (BitCodec.encode b).length ≤ 1024 := fun _ => by rw [encode_bool_len]; decide
  have hBv : ∀ {n : ℕ} (v : BitVec n), n ≤ 1024 → (BitCodec.encode v).length ≤ 1024 :=
    fun v hn => by rw [encode_bitvec_len]; exact hn
  rcases q with ⟨o | o | o | ⟨⟩ | ⟨⟩ | o | ⟨⟩, x⟩
  · cases o with
    | sessionKeyPairGen =>
        change (BitCodec.encode a).length ≤ 1024; rw [encode_prod_len, pk_len, encode_bitvec_len]; decide
    | sessionRootCreateChain =>
        change (BitCodec.encode a).length ≤ 1024
        exact (encode_option_len_le a 512 fun _ _ => by
          rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]).trans (by decide)
    | chainStep =>
        change (BitCodec.encode a).length ≤ 1024
        exact (encode_option_len_le a 544 fun _ _ => by
          rw [encode_prod_len, encode_prod_len, encode_bitvec_len, encode_bitvec_len,
            encode_bitvec_len]).trans (by decide)
    | deriveMsgKeys =>
        change (BitCodec.encode a).length ≤ 1024
        rw [encode_prod_len, encode_prod_len, encode_prod_len, encode_bitvec_len,
          encode_bitvec_len, encode_bitvec_len, encode_bitvec_len]; decide
    | aes256CbcEnc | aes256CbcDec | signalMsgEncode =>
        exact sessPrimImpl_sym_large_le ℓ Pt C K Dh encPt encT decT lam _ (by simp) _ rfl a ha
    | signalMsgVerifyMac => exact hBool a
    | hmacSha256Op _ | aes256EncBlock | aes256DecBlock => exact hBv a (by decide)
  · cases o with
    | ptBase | ptLam | ptDh => exact (hPt a).trans (by dsimp only [sessOpAnsCap]; decide)
    | ptIsZero | ptEq => exact hBool a
    | ptEncBytes =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        change (BitCodec.encode ((encPt x).take 32)).length ≤ 1024
        rw [encode_bv8_list_len]; have := List.length_take_le 32 (encPt x); omega
    | extractPrfTag => exact hBv a (by decide)
    | rootExpandPrg =>
        change (BitCodec.encode a).length ≤ 1024
        rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]; decide
  · cases o with
    | spqrChainNextKey =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        change (BitCodec.encode (spqrChainNextKeyEval C.F x.1 x.2)).length ≤ 1024
        dsimp only [spqrChainNextKeyEval]
        rcases ChainEpochDirection.nextKeyInternal (spqrHkdfWith C.F) x.1 x.2 with _ | ⟨next', _, _, _⟩
        · dsimp only; rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
        · dsimp only
          rw [encode_prod_len, encode_bool_len, encode_option_some_len, encode_prod_len, encode_prod_len]
          dsimp only; rw [encode_bv8_list_len, encode_bitvec_len, encode_bitvec_len]
          have := List.length_take_le 32 next'; omega
    | _ => dsimp only [sessPrimAnsBudget, sessOpAnsCap] at hshort ⊢; omega
  · change (BitCodec.encode a).length ≤ 1024; rw [pk_len]; decide
  · change (BitCodec.encode a).length ≤ 1024
    exact (encode_option_len_le a 512 fun p _ => hPt p).trans (by decide)
  · cases o <;> exact hBool a
  · exact (hPt a).trans (by dsimp only [sessOpAnsCap]; decide)

/-! ## §2. Tag Mapping (`sessOpOfBaseTag`), `AnsPred`s, `GsuppFiniteAll`, & Sim Bridges -/

@[expose] def ckaPrngAnsCap : ℕ := 2048

theorem fits_ckaPrngAnsCap {w : ℕ} (hw64 : 64 ≤ w) : Fits w ckaPrngAnsCap :=
  lt_of_lt_of_le (by decide : 2048 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)

theorem cka_range_bits_le_2048 {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (q : (CkaG Pt).Domain) (a : (CkaG Pt).Range q) :
    ((OracleRangeCodec.codec (G := CkaG Pt) q).encode a).length ≤ ckaPrngAnsCap := by
  have hPair : ∀ x : Option (Pt × Pt), (BitCodec.encode x).length ≤ ckaPrngAnsCap := fun x =>
    (encode_option_len_le x 1024 fun p _ => by
      rw [encode_prod_len]; have := hPt p.1; have := hPt p.2; omega).trans (by decide)
  rcases q with (((q | q) | q) | q) | q
  · exact hPair a
  · exact hPair a
  · exact hPair a
  · exact (encode_option_len_le a 0 fun u _ => by cases u; rfl).trans (by decide)
  · refine (encode_option_len_le a 513 fun st _ => ?_).trans (by decide)
    cases st with
    | pub h => change (BitCodec.encode (Sum.inl h : Pt ⊕ BitVec 256)).length ≤ 513
               rw [encode_sum_inl_len]; have := hPt h; omega
    | exp x => change (BitCodec.encode (Sum.inr x : Pt ⊕ BitVec 256)).length ≤ 513
               rw [encode_sum_inr_len, encode_bitvec_len]; omega

theorem prng_range_bits_le_2048 {Pt : Type} [BitCodec Pt]
    (q : (PrngG Pt).Domain) (a : (PrngG Pt).Range q) :
    ((OracleRangeCodec.codec (G := PrngG Pt) q).encode a).length ≤ ckaPrngAnsCap := by
  have hB256 : ∀ x : Option (BitVec 256), (BitCodec.encode x).length ≤ ckaPrngAnsCap := fun x =>
    (encode_option_len_le x 256 fun v _ => (encode_bitvec_len 256 v).le).trans (by decide)
  rcases q with ((q | q) | q) | q
  · exact hB256 a
  · exact hB256 a
  · exact (encode_option_len_le a 512 fun _ _ => by
      rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]).trans (by decide)
  · exact hB256 a

@[expose] def sessOpOfBaseTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Option SessOp
  | .inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
  | .inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ => some .ptEnc
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => some (.sym o)
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => some (.grp o)
  | .inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ => some .ptDec
  | .inl ⟨.inl (.inr (.inr o)), _⟩ => some (.curve o)
  | .inl ⟨.inr o, _⟩ => some (.spqr o)
  | .inr (.inl ⟨.base .pt, _⟩) => some .samplePt
  | .inr (.inl ⟨.bool, h⟩) | .inr (.inl ⟨.index _, h⟩) | .inr (.inl ⟨.base .bv128, h⟩)
  | .inr (.inl ⟨.base .bv256, h⟩) | .inr (.inl ⟨.base .bv512, h⟩) => nomatch h
  | .inr (.inr _) => none

section OpCapContext

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sBase" W:max I:max => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" W:max I:max w:max hw0:max =>
  sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
local notation "sBaseB" W:max I:max hI:max =>
  sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
local notation "sReB" W:max I:max w:max hw0:max hI:max =>
  sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
local notation "sOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "af8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sTagOp" I:max g:max => sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (I := I) g
local notation "sWireA" => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
  (decT := decT) (lam := lam)

private theorem sessBase_toQ_inl_op {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g₁ : _) (x' : ((sBase W I).dom (.inl g₁)).denote) :
    ∃ pq : SessPrimQuery ℓ Pt, sTagOp I (.inl g₁) = some pq.1 ∧
      (sBaseB W I hI).toQ (.inl g₁) x' = .inl pq := by
  rcases g₁ with ⟨((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o), h⟩
  · exact nomatch h
  all_goals exact ⟨_, rfl, rfl⟩

private theorem sessBase_toQ_smp_op {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g₂ : _) (x' : ((sBase W I).dom (.inr (.inl g₂))).denote) :
    sTagOp I (.inr (.inl g₂)) = some .samplePt ∧
    (sBaseB W I hI).toQ (.inr (.inl g₂)) x' = .inl ⟨.samplePt, ()⟩ := by
  rcases g₂ with ⟨_ | _ | (_ | _ | _ | _), h⟩ <;> first | exact ⟨rfl, rfl⟩ | exact nomatch h

section WithCodec

variable [BitCodec Pt]

@[expose] def sessAnsPred_opCap {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (capOp : SessOp → ℕ)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop) :
    AnsPred (sBase W I) := fun g x y =>
  match g, x, y with
  | .inl g₁, x₁, y₁ =>
      sessWireAnsA hI (match sTagOp I (.inl g₁) with | some o => capOp o | none => 0)
        (.inl g₁) x₁ y₁
  | .inr (.inl g₂), x₂, y₂ => sessWireAnsA hI (capOp .samplePt) (.inr (.inl g₂)) x₂ y₂
  | .inr (.inr g₀), x₀, y₀ => A_chal g₀ x₀ y₀

abbrev simpleChalAnsA_opCap {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (capOp : SessOp → ℕ) (capChal : ℕ) : AnsPred (sBase W I) :=
  sessAnsPred_opCap hI capOp fun g₀ x y => sWireA hI capChal (.inr (.inr g₀)) x y

@[expose] def ckaChalAnsA_opCap (capOp : SessOp → ℕ) (capChal : ℕ) :
    AnsPred (sBase (CkaG Pt) (ckaTargetIface ℓ Pt)) :=
  simpleChalAnsA_opCap (ckaWireBij ℓ Pt) capOp capChal

@[expose] def prngChalAnsA_opCap (capOp : SessOp → ℕ) (capChal : ℕ) :
    AnsPred (sBase (PrngG Pt) (prngTargetIface ℓ Pt)) :=
  simpleChalAnsA_opCap (prngWireBij ℓ Pt) capOp capChal

private theorem simple_chalAns_opCap {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (capOp : SessOp → ℕ)
    (hLen : ∀ q a, ((OracleRangeCodec.codec (G := W) q).encode a).length ≤ ckaPrngAnsCap)
    (g₀ : I.Tag) (x : (I.dom g₀).denote) (y : W.Range (hI.toQ g₀ x)) :
    simpleChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI capOp ckaPrngAnsCap (.inr (.inr g₀)) x (hI.ansBack g₀ x y) := by
  change ((OracleRangeCodec.codec (G := W) _).encode (hI.ansFwd g₀ x (hI.ansBack g₀ x y))).length ≤ _
  rw [hI.fwd_back g₀ x y]; exact hLen _ y

theorem cka_chalAns_opCap (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (capOp : SessOp → ℕ) (g₀ : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g₀).denote)
    (y : (CkaG Pt).Range ((ckaWireBij ℓ Pt).toQ g₀ x)) :
    ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) capOp ckaPrngAnsCap (.inr (.inr g₀)) x ((ckaWireBij ℓ Pt).ansBack g₀ x y) :=
  simple_chalAns_opCap (ckaWireBij ℓ Pt) capOp (cka_range_bits_le_2048 hPt) g₀ x y

theorem prng_chalAns_opCap (capOp : SessOp → ℕ) (g₀ : PRNGTag)
    (x : ((prngTargetIface ℓ Pt).dom g₀).denote)
    (y : (PrngG Pt).Range ((prngWireBij ℓ Pt).toQ g₀ x)) :
    prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) capOp ckaPrngAnsCap (.inr (.inr g₀)) x ((prngWireBij ℓ Pt).ansBack g₀ x y) :=
  simple_chalAns_opCap (prngWireBij ℓ Pt) capOp prng_range_bits_le_2048 g₀ x y

@[expose] def fsChalAnsA_opCap (w : ℕ) (capOp : SessOp → ℕ) (capTag : FSAEADTag → ℕ) (capNat : ℕ) :
    AnsPred (sBase (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) :=
  sessAnsPred_opCap (fsaeadHeaderWireBij ℓ Pt) capOp fun g₀ x y =>
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w 0 capTag capNat (.inr (.inr g₀)) x y

@[expose] def fig8ChalAnsA_opCap [Inhabited Pt] (w : ℕ) (capOp : SessOp → ℕ)
    (capTag : SMTag → ℕ) (capNat : ℕ) :
    AnsPred (sBase (Fig8G Pt ℓ) (fig8SmIface ℓ Pt)) :=
  sessAnsPred_opCap (fig8SmWireBij ℓ Pt) capOp fun g₀ x y =>
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w 0 capTag capNat (.inr (.inr g₀)) x y

@[expose] def dfChalAnsA_opCap [Inhabited Pt] (w : ℕ) (capOp : SessOp → ℕ)
    (capTag : SMTagDF → ℕ) (capNat : ℕ) :
    AnsPred (sBase (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) :=
  sessAnsPred_opCap (fig8SmDFWireBij ℓ Pt) capOp fun g₀ x y =>
    dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w 0 capTag capNat (.inr (.inr g₀)) x y

private theorem sessAnsPred_opCap_wire_le {capMax : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [OracleRangeCodec W] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {capOp : SessOp → ℕ} (hcap : ∀ o, capOp o ≤ capMax)
    {A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop}
    (hChal : ∀ g₀ x y, A_chal g₀ x y → sWireA hI capMax (.inr (.inr g₀)) x y)
    (g : (sBase W I).Tag) (x y)
    (hy : sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI capOp A_chal g x y) :
    sessWireAnsA hI capMax g x y := by
  rcases g with g₁ | (_ | g₀)
  · dsimp only [sessAnsPred_opCap] at hy
    cases h : sTagOp I (.inl g₁) with
    | none => rw [h] at hy; exact le_trans hy (Nat.zero_le _)
    | some o => rw [h] at hy; exact le_trans hy (hcap o)
  · exact le_trans hy (hcap .samplePt)
  · exact hChal g₀ x y hy

private theorem sessAnsPred_opCap_prim_iff {ιW : Type} {W : OracleSpec ιW}
    [OracleRangeCodec W] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (capOp : SessOp → ℕ) (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop)
    (g : (sBase W I).Tag) (x y) (o : SessOp) (ho : sTagOp I g = some o) :
    sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI capOp A_chal g x y ↔ sessWireAnsA hI (capOp o) g x y := by
  rcases g with _ | (g₂ | _)
  · dsimp only [sessAnsPred_opCap]; rw [ho]
  · obtain ⟨hop, _⟩ := sessBase_toQ_smp_op (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI g₂ x
    rw [hop] at ho; injection ho with hEq; subst hEq; rfl
  · cases ho

theorem cka_gsuppFiniteAll_opCap {capChal capMax : ℕ} [Inhabited Pt]
    (hLawfulPt : LawfulBitCodec Pt) {capOp : SessOp → ℕ}
    (hOp : ∀ o, capOp o ≤ capMax) (hCh : capChal ≤ capMax)
    (f : SampFn (sBase (CkaG Pt) (ckaTargetIface ℓ Pt))) :
    GsuppFiniteAll (reSampI _ f) (ckaChalAnsA_opCap capOp capChal) :=
  gsuppFiniteAll_of_lawfulSigma_sessWireAnsA (cap := capMax)
    hLawfulPt (lawful_ckaG_sigma Pt hLawfulPt) ckaG_sigma_split (ckaWireBij ℓ Pt) f
    (sessAnsPred_opCap_wire_le (ckaWireBij ℓ Pt) hOp fun _ _ _ hy => le_trans hy hCh)

theorem prng_gsuppFiniteAll_opCap {capChal capMax : ℕ} (hLawfulPt : LawfulBitCodec Pt)
    {capOp : SessOp → ℕ} (hOp : ∀ o, capOp o ≤ capMax) (hCh : capChal ≤ capMax)
    (f : SampFn (sBase (PrngG Pt) (prngTargetIface ℓ Pt))) :
    GsuppFiniteAll (reSampI _ f) (prngChalAnsA_opCap capOp capChal) :=
  gsuppFiniteAll_of_lawfulSigma_sessWireAnsA (cap := capMax)
    hLawfulPt (lawful_prngG_sigma Pt hLawfulPt) prngG_sigma_split (prngWireBij ℓ Pt) f
    (sessAnsPred_opCap_wire_le (prngWireBij ℓ Pt) hOp fun _ _ _ hy => le_trans hy hCh)

theorem fs_gsuppFiniteAll_opCap {w capNat capMax : ℕ} (hLawfulPt : LawfulBitCodec Pt)
    {capOp : SessOp → ℕ} (hOp : ∀ o, capOp o ≤ capMax) (capTag : FSAEADTag → ℕ)
    (f : SampFn (sBase (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))) :
    GsuppFiniteAll (reSampI _ f) (fsChalAnsA_opCap w capOp capTag capNat) :=
  gsuppFiniteAll_of_lawfulSigma_sessWireAnsA
    (cap := max capMax (max (capTag .tr) (max (capTag .ch)
      (max (capTag .cs) (max (capTag .cr) (max (capTag .dl) (capTag .ij)))))))
    hLawfulPt (lawful_fsG_sigma Pt ℓ hLawfulPt) fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) f
    (sessAnsPred_opCap_wire_le (fsaeadHeaderWireBij ℓ Pt) (fun o => le_trans (hOp o) (le_max_left _ _))
      fun g₀ _ _ hy => by cases g₀ <;> exact le_trans hy.1 (by omega))

theorem f8_gsuppFiniteAll_opCap {w capNat capMax : ℕ} [Inhabited Pt]
    (hLawfulPt : LawfulBitCodec Pt) {capOp : SessOp → ℕ}
    (hOp : ∀ o, capOp o ≤ capMax) (capTag : SMTag → ℕ)
    (f : SampFn (sBase (Fig8G Pt ℓ) (fig8SmIface ℓ Pt))) :
    GsuppFiniteAll (reSampI _ f) (fig8ChalAnsA_opCap w capOp capTag capNat) :=
  f8_gsuppFiniteAll_of_wire_cr
    (capMax := max capMax (max (capTag .tr) (max (capTag .ch)
      (max (capTag .dl) (max (capTag .ij) (capTag .cr))))))
    (A := fig8ChalAnsA_opCap w capOp capTag capNat) hLawfulPt f
    (sessAnsPred_opCap_wire_le (fig8SmWireBij ℓ Pt) (fun o => le_trans (hOp o) (le_max_left _ _))
      fun g₀ _ _ hy => by cases g₀ <;> exact le_trans hy.1 (by omega))
    (fun _ _ s hy ha => hy.2.2.2 s ha)

theorem df_gsuppFiniteAll_opCap {w capNat capMax : ℕ} [Inhabited Pt]
    (hLawfulPt : LawfulBitCodec Pt) {capOp : SessOp → ℕ}
    (hOp : ∀ o, capOp o ≤ capMax) (capTag : SMTagDF → ℕ)
    (f : SampFn (sBase (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt))) :
    GsuppFiniteAll (reSampI _ f) (dfChalAnsA_opCap w capOp capTag capNat) :=
  fun oa => df_gsuppFiniteAll_of_wire_cr
    (capMax := max capMax (max (capTag .tr) (max (capTag .ch) (max (capTag .dl)
      (max (capTag .ij) (max (capTag .df) (capTag .cr)))))))
    (A := dfChalAnsA_opCap w capOp capTag capNat) hLawfulPt f
    (sessAnsPred_opCap_wire_le (fig8SmDFWireBij ℓ Pt) (fun o => le_trans (hOp o) (le_max_left _ _))
      fun g₀ _ _ hy => by cases g₀ <;> exact le_trans hy.1 (by omega))
    (fun _ _ s hy ha => hy.2.2.2 s ha) oa

abbrev SessFig8RedGenOK1 {w : ℕ} {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (hw0 : 0 < w) (hI : WireBij W I)
    (A : AnsPred (sBase W I)) (qc : QueryCode (sBase W I))
    (R₀ : CostedReduction af8Ops (withAtomicSmp I) G Cd rIn aIn aOut out) : Prop :=
  let f := sReFn W I w hw0
  let J_re := reSampI (sBase W I) f
  let BR := sReB W I w hw0 hI
  @RedGenOK1 _ sOps _ _ J_re _ _ _ _ _ _ _
    BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) A
    (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
    (reSampEC f (sessBaseExtCodeC w hw0 qc))
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)))

theorem sessAdvSimHoles_of_redHolesRB_opCap [Inhabited Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} (hI : WireBij W I) (g : GameWireCodec G)
    {w qF : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I) (hpB : p.B = 35)
    (R : CostedReduction sOps (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (Ans : AnsPred (sBase W I)) (Q_in : G.Domain → Prop)
    (InvN' : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : ℕ → R.σ.denote → Prop)
    (hRB :
      let hw0 : 0 < w := by omega
      let J := sBase W I
      let f := sReFn W I w hw0
      @RedHolesRB _ _ _ _ (reSampI J f) _ _ _ _ _ _ _
        (sReB W I w hw0 hI).domCodec (sReB W I w hw0 hI).pairCodec
        p.B w RAMMacros.none (aEnc ℓ Pt) Ans Q_in p.E (reSampEC f p.EC)
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) p.rc
        ((advWire ℓ Pt W g () ()).withBridge (wireBridgeT (reSampI J f))) InvN' Reach () qF)
    (hPrimA : ∀ g' x' y o, sessOpOfBaseTag g' = some o →
      sessWireAnsA hI (sessOpAnsCap ℓ o) g' x' y → Ans g' x' y)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (hAdv : ∀ X, AdvOK X →
      IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X) :
    SessAdvUnliftSimHoles WFit hI g w qF AdvOK p R :=
  sessAdvSimHoles_of_redHolesRB_gen hI g hw64 hw192 AdvOK p hpB R Ans Q_in InvN' Reach hRB
    (sessOpAnsCap ℓ)
    (fun g' x' y pq hpq h => by
      rcases g' with g₁ | (g₂ | g₀)
      · obtain ⟨pq', hop, hpq'⟩ := sessBase_toQ_inl_op hI g₁ x'
        rw [hpq'] at hpq; injection hpq with hEq; subst hEq; exact hPrimA _ x' y pq'.1 hop h
      · obtain ⟨hop, hpq'⟩ := sessBase_toQ_smp_op hI g₂ x'
        rw [hpq'] at hpq; injection hpq with hEq; subst hEq; exact hPrimA _ x' y .samplePt hop h
      · cases hpq)
    (sessPrimDefault_ans_bits_le_opCap ℓ Pt hPt)
    (fun pq v hv => sessPrimImpl_ans_bits_le_opCap ℓ Pt hPt C K Dh encPt encT decT lam pq v hv)
    hChDflt hChWFit hAdv

theorem dfSimPkg_to_sessAdvSimHoles_opCap {w : ℕ} [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    (AdvOK : OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool → Prop)
    {Ans : AnsPred (sBase W I)} (qc : QueryCode (sBase W I))
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    (R₀ : CostedReduction af8Ops (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (hp :
      let hw0 : 0 < w := by omega
      let f := sReFn W I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      let cc := fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
      p.B = 35 ∧ p.E = E_sess ∧ reSampEC f p.EC = EC_re ∧
        p.rc = nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀)
    (hGen : SessFig8RedGenOK1 (w := w) (by omega) hI Ans qc R₀)
    (hQin : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n))
    (htD : dfStepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS) (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS)
    (hLay :
      let hw0 : 0 < w := by omega
      let f := sReFn W I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔ :
      let hw0 : 0 < w := by omega
      let f := sReFn W I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧ tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ)
    (hPrimA : ∀ g' x' y o, sessOpOfBaseTag g' = some o →
      sessWireAnsA hI (sessOpAnsCap ℓ o) g' x' y → Ans g' x' y)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (hAdv : ∀ X, AdvOK X →
      IsQueryBoundP X (fun q => q.isRight = true) qFuel ∧ AllGameQueries Q_in X) :
    SessAdvUnliftSimHoles WFit hI (gameOf (Fig8DFG Pt ℓ)) w qFuel AdvOK p (fig8ToSessOps K decT R₀) := by
  let hw0 : 0 < w := by omega
  let BR := sReB W I w hw0 hI
  let _ := BR.domCodec; let _ := BR.pairCodec
  obtain ⟨hpB, hpE, hpEC, hprc⟩ := hp
  have hRB := (dfSimPkg_to_natCodecHolesRB hw64 hw192 hLawfulPt hPt hI R₀ pkg hGen hQin hQMaxFit
    htD htS_min htS hLay hWidth hΔ).toRB (by decide) (by omega)
  exact sessAdvSimHoles_of_redHolesRB_opCap hI (gameOf (Fig8DFG Pt ℓ)) hw64 hw192 AdvOK
    p hpB (fig8ToSessOps K decT R₀) Ans Q_in
    (fun k snap s => InvN w (aEnc ℓ Pt) HB Δ qFuel R₀.σ k snap s) pkg.Reach
    (by dsimp only; rw [hpB, hpE, hpEC, hprc]; exact hRB) hPrimA hPt512 hChDflt hChWFit hAdv

/-! ## §3. Per-`SessOp` `mkSessQueryCodeOfChal_opCap` & `mkSessQueryCodeAll_opCap` -/

abbrev SessQCOKOn {w B : ℕ} {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hw0 : 0 < w) (hI : WireBij W I) (A : AnsPred (sBase W I)) (P : (sBase W I).Tag → Prop)
    (qc : QueryCode (sBase W I)) (M : RAMMacros) : Prop :=
  let f := sReFn W I w hw0
  let J_re := reSampI (sBase W I) f
  let BR := sReB W I w hw0 hI
  letI := BR.domCodec; letI := BR.pairCodec
  QueryCodeOKOn (O := sOps) (I := J_re) w M (aEnc ℓ Pt) A B P (reSampQC f qc)

@[expose] def mkSessQueryCodeOfChal_opCap {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (chalQC : QueryCode I) : QueryCode (sBase W I) :=
  let capAt g := match sessOpOfBaseTag g with | some o => capOp o | none => 0
  { gQ := fun g => (mkSessQueryCodeOfChal_cap hI w hw0 (capAt g) chalQC).gQ g
    lQ := fun g => (mkSessQueryCodeOfChal_cap hI w hw0 (capAt g) chalQC).lQ g
    rQ := fun g => (mkSessQueryCodeOfChal_cap hI w hw0 (capAt g) chalQC).rQ g
    XQ := fun g => (mkSessQueryCodeOfChal_cap hI w hw0 (capAt g) chalQC).XQ g }

@[expose] def mkSessQueryCodeAll_opCap {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (chalQC : QueryCode I) : QueryCode (sBase W I) :=
  let capAt g := match sessOpOfBaseTag g with | some o => capOp o | none => 0
  { gQ := fun g => (mkSessQueryCodeAll_cap hI w hw0 (capAt g) chalQC).gQ g
    lQ := fun g => (mkSessQueryCodeAll_cap hI w hw0 (capAt g) chalQC).lQ g
    rQ := fun g => (mkSessQueryCodeAll_cap hI w hw0 (capAt g) chalQC).rQ g
    XQ := fun g => (mkSessQueryCodeAll_cap hI w hw0 (capAt g) chalQC).XQ g }

theorem mkSessQueryCodeOfChal_opCap_queryR {w C_R : ℕ} (hw0 : 0 < w) (hC : 3 ≤ C_R)
    {capOp : SessOp → ℕ} {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (hChal : ∀ g₀ : I.Tag, chalQC.rQ g₀ + 2 ≤ C_R) :
    QueryR C_R (reSampQC (sReFn W I w hw0) (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)) where
  req_le g :=
    (mkSessQueryCodeOfChal_queryR (cap := match sessOpOfBaseTag g with | some o => capOp o | none => 0)
      hw0 hC hI chalQC hChal).req_le g

theorem mkSessQueryCodeAll_opCap_queryR {w C_R : ℕ} (hw0 : 0 < w) (hC : 3 ≤ C_R)
    {capOp : SessOp → ℕ} {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (hChal : ∀ g₀ : I.Tag, chalQC.rQ g₀ + 2 ≤ C_R) :
    QueryR C_R (reSampQC (sReFn W I w hw0) (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)) where
  req_le g :=
    (mkSessQueryCodeAll_queryR (primCap := match sessOpOfBaseTag g with | some o => capOp o | none => 0)
      hw0 hC hI chalQC hChal).req_le g

theorem mkSessQueryCodeOfChal_opCap_okOn {w B : ℕ} {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcap : ∀ o, Fits w (capOp o))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A : AnsPred (sBase W I)}
    (hAprim : ∀ g x y o, sessOpOfBaseTag g = some o → (A g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (chalQC : QueryCode I) (M : RAMMacros) (hChal : ChalTargetPrimOK (B := B) hw0 hI A chalQC M) :
    SessQCOKOn (B := B) hw0 hI A (fun g => sessFlatTag g = true)
      (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC) M := by
  dsimp only [SessQCOKOn]
  let BR := sReB W I w hw0 hI
  let _ := BR.domCodec; let _ := BR.pairCodec
  let stepTag (g : (sBase W I).Tag) (o : SessOp) (hop : sessOpOfBaseTag g = some o)
      (hadm : adm ℓ Pt ((sBase W I).cod g) = true)
      (hnl : layNoNatTag (sLay ℓ Pt ((sBase W I).cod g) (adm_noTbl _ hadm)) = true)
      (S0 : NSerI w (aEnc ℓ Pt) regQ ((sBase W I).dom g) [])
      (hS0 : ∀ x, S0.bits x = BitCodec.encode ((sBaseB W I hI).toQ g x))
      (hEnc : ∀ x y, primAddAnsBits ((sBaseB W I hI).toQ g x) ((sBaseB W I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((sBase W I).cod g) (adm_noTbl _ hadm)) y) :=
    sessTag_primOKC_at_cap hw0 (hcap o) hPt hLawful hSplitW hI M g
      (fun x y => hAprim g x y o hop) hadm hnl S0 hS0 hEnc
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) hU
  · exact nomatch h
  · exact PrimOKC.mono_time (stepTag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) .ptEnc
      rfl rfl rfl (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (fun _ y => (sLay_layEnc PK _ y).symm)) (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time (stepTag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) (.sym o)
      rfl (symCod_adm o) (by cases o <;> rfl)
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (fun _ y => (symCod_layEnc o _ y).symm)) (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time (stepTag (.inl ⟨.inl (.inl (.inr o)), h⟩) (.grp o)
      rfl (grpCod_adm o) (by cases o <;> rfl)
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (fun _ y => (grpCod_layEnc o _ y).symm)) (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time (stepTag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) .ptDec
      rfl rfl rfl (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (fun _ y => (sLay_layEnc (.opt PtT) _ y).symm)) (fun _ => Nat.le_add_left _ _)
  · cases o with
    | decEncCheck =>
        exact PrimOKC.mono_time (stepTag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩)
          (.curve .decEncCheck) rfl rfl rfl
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
          (fun _ y => (sLay_layEnc .bool _ y).symm)) (fun _ => Nat.le_add_left _ _)
    | checkRatchetKeyOnCurve =>
        exact PrimOKC.mono_time (stepTag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩)
          (.curve .checkRatchetKeyOnCurve) rfl rfl rfl
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
          (fun _ y => (sLay_layEnc .bool _ y).symm)) (fun _ => Nat.le_add_left _ _)
  · have ho : spqrOpFlat o = true := hU
    dsimp only [reSampQC, mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap,
      mkSessQueryCodeOfChal, sessOpOfBaseTag]
    simp only [ho, ↓reduceDIte]
    exact PrimOKC.mono_time (stepTag (.inl ⟨.inr o, h⟩) (.spqr o) rfl (spqrCod_adm o)
      (by cases o <;> rfl) (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
      (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
      (fun _ y => (spqrCod_layEnc o _ y).symm)) (fun _ => Nat.le_add_left _ _)
  · rcases s with _ | _ | (_ | _ | _ | _) <;> first
      | exact Bool.noConfusion h
      | exact PrimOKC.mono_time (stepTag (.inr (.inl ⟨.base .pt, h⟩)) .samplePt rfl rfl rfl
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
          (fun _ y => (sLay_layEnc PtT _ y).symm)) (fun _ => Nat.le_add_left _ _)
  · exact hChal.chal_ok g₀

private theorem mkSessQueryCodeAll_opCap_eq_ofChal {w : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (hI : WireBij W I) (chalQC : QueryCode I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (hflat : sessFlatTag g = true) :
    (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC).gQ g =
      (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC).gQ g ∧
    (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC).lQ g =
      (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC).lQ g ∧
    (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC).rQ g =
      (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC).rQ g ∧
    (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC).XQ g =
      (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC).XQ g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | _)
  · exact nomatch h
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · cases o <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · cases o <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact Bool.noConfusion hflat
  · rcases s with _ | _ | (_ | _ | _ | _) <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem mkSessQueryCodeAll_opCap_ok {w B : ℕ} {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcap : ∀ o, Fits w (capOp o))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hAprim : ∀ g x y o, sessOpOfBaseTag g = some o → (A g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (chalQC : QueryCode I) (M : RAMMacros)
    (hChal : ChalTargetPrimOK (B := B) hw0 hI A chalQC M) :
    SessQCOKOn (B := B) hw0 hI A (fun _ => True)
      (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC) M := by
  dsimp only [SessQCOKOn]
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let _ := BR.domCodec; let _ := BR.pairCodec
  have hFlat := mkSessQueryCodeOfChal_opCap_okOn (B := B) hw0 hcap hPt hLawful hSplitW hI hAprim
    chalQC M hChal
  intro g _
  by_cases hfl : sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := I) g = true
  · obtain ⟨h1, h2, h3, h4⟩ := mkSessQueryCodeAll_opCap_eq_ofChal hw0 capOp hI chalQC g hfl
    have hfg := hFlat g hfl; dsimp only [reSampQC] at hfg ⊢; rwa [h1, h2, h3, h4]
  · rcases g with ⟨(op | o), h⟩ | (⟨_, _⟩ | _)
    · rcases op with (((p | (⟨⟩ | _)) | _) | (⟨⟩ | _))
      · exact nomatch h
      all_goals exact absurd rfl hfl
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl hfl
      subst ho'
      exact PrimOKC.mono_time (sessTag_primOKC_at_cap hw0 (hcap (.spqr .spqrChainAddEpoch)) hPt hLawful
        hSplitW hI M (.inl ⟨.inr .spqrChainAddEpoch, h⟩)
        (fun x y => hAprim _ x y (.spqr .spqrChainAddEpoch) rfl)
        (spqrCod_adm .spqrChainAddEpoch) rfl
        (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (spqrCod_layEnc .spqrChainAddEpoch _ y).symm)) (fun _ => Nat.le_add_left _ _)
    · exact absurd rfl hfl
    · exact absurd rfl hfl

theorem mkSessQueryCodeOfChal_opCap_prim_XQ_le {w : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (chalQC : QueryCode I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (o : SessOp) (ho : sessOpOfBaseTag g = some o)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) :
    (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC).XQ g x + 6 ≤
      97 * (BitCodec.encode
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length +
        (3002 * capOp o + w + 8000) := by
  have hne : ∀ g₀, g ≠ .inr (.inr g₀) := fun g₀ hg => by subst hg; cases ho
  dsimp only [mkSessQueryCodeOfChal_opCap]; rw [ho]
  exact mkSessQueryCodeOfChal_cap_prim_XQ_le (cap := capOp o) hI hw0 chalQC g hne x

/-! ## §4. Concrete `*_opCap` `QueryCode`s & `RedGenOK1 35` Across C7 & C8 -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sLay_lpub_plain_layEnc
    (p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
      BitCodec.encode (lpubOfV p.1, p.2) := by
  rcases p with ⟨pv, m⟩
  rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl

omit [DecidableEq Pt] [Zero Pt] in
private theorem fsHdrAns_layEnc_opCap (g₀ : FSAEADTag)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (.inr (fsHdrToQ ℓ Pt g₀ x))
        (fsHdrAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y := by
  cases g₀ with
  | tr | ch => exact (sLay_opt_map_layEnc (msgT := lctT) _ lctOfV (sLay_lct_layEnc _) y).symm
  | cs => exact (sLay_opt_map_layEnc (msgT := fsSendStT) _ fsSendStOfV (sLay_fsSendSt_layEnc _) y).symm
  | cr =>
      exact (sLay_opt_map_layEnc (msgT := .prod fsSendStT fsRecvStT)
        (adm_noTbl (.prod fsSendStT fsRecvStT) rfl)
        (fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs))
        (fun ⟨ss, rs⟩ => by rw [sLay, layEnc_prod, sLay_fsSendSt_layEnc _ ss, sLay_fsRecvSt_layEnc _ rs]; rfl)
        y).symm
  | dl | ij =>
      exact (sLay_opt_map_layEnc (msgT := fsRrT (.prod lpubT PlainT)) _
        (fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_fsRr_layEnc (msgT := .prod lpubT PlainT) _ (fun p => (lpubOfV p.1, p.2))
          sLay_lpub_plain_layEnc) y).symm

omit [DecidableEq Pt] [Zero Pt] in
private theorem fig8SmAns_layEnc_ne_cr_opCap [Inhabited Pt] (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (y : ((fig8SmIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ) (.inr (fig8ToQ ℓ Pt g₀ x))
        (fig8AnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) (adm_noTbl _ (fig8Cod_adm_ne_cr g₀ hne))) y := by
  cases g₀ with
  | tr | ch => exact (sLay_opt_map_layEnc (msgT := fig8CtT) _ fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
  | dl | ij => exact (sLay_opt_map_layEnc (msgT := smRrT (.prod lpubT PlainT)) _
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (msgT := .prod lpubT PlainT) _ (fun p => (lpubOfV p.1, p.2))
        sLay_lpub_plain_layEnc) y).symm
  | cr => exact absurd rfl hne

omit [DecidableEq Pt] [Zero Pt] in
private theorem fig8SmDFAns_layEnc_ne_cr_opCap [Inhabited Pt] (g₀ : SMTagDF) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (y : ((fig8SmIfaceDF ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ) (.inr (fig8DFToQ ℓ Pt g₀ x))
        (fig8DFAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) (adm_noTbl _ (fig8DFCod_adm_ne_cr g₀ hne))) y := by
  cases g₀ with
  | tr | ch => exact (sLay_opt_map_layEnc (msgT := fig8CtT) _ fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
  | dl | ij | df => exact (sLay_opt_map_layEnc (msgT := smRrT (.prod lpubT PlainT)) _
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (msgT := .prod lpubT PlainT) _ (fun p => (lpubOfV p.1, p.2))
        sLay_lpub_plain_layEnc) y).symm
  | cr => exact absurd rfl hne

@[expose] def f8ChalQC_tight35 (w : ℕ) (hw0 : 0 < w) (capTag : SMTag → ℕ)
    (capNat : ℕ := fig8CapNat) : QueryCode (fig8SmIface ℓ Pt) :=
  let base := f8ChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  let crBase := f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := fun | .cr => crBase.XQ .cr | g₀ => base.XQ g₀ }

@[expose] def dfChalQC_tight (w : ℕ) (hw0 : 0 < w) (capTag : SMTagDF → ℕ)
    (capNat : ℕ := fig8CapNat) : QueryCode (fig8SmIfaceDF ℓ Pt) :=
  let base := dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ,
    XQ := (OuterDFDeliverForgeLift.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ }

abbrev mkSimpleChalQC {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hadm : ∀ g₀, adm ℓ Pt (I.cod g₀) = true) (w : ℕ) (hw0 : 0 < w) (capChal : ℕ)
    (S : ∀ g₀ : I.Tag, NSerI w (aEnc ℓ Pt) regQ (I.dom g₀) []) : QueryCode I :=
  let base := mkNativeChalQueryCode hI hadm w hw0 capChal S
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ,
    XQ := fun g₀ x =>
      let Lx := (BitCodec.encode (.inr (hI.toQ g₀ x) : (sessPrimSpec ℓ Pt + W).Domain)).length + capChal
      2 * (5 + (S g₀).time x + 5) + Lx + 4 +
        ndesTD (sLayPt ℓ Pt (I.cod g₀) (adm_noTbl _ (hadm g₀))) w capChal + 12 }

end WithCodec

end OpCapContext

-- Preserve exact positional/implicit binder order on `ckaSessQueryCode_opCap` (used with `@`).
@[expose] def ckaSessQueryCode_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (capChal : ℕ) :
    QueryCode (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) :=
  mkSessQueryCodeOfChal_opCap (ckaWireBij ℓ Pt) w hw0 capOp
    (mkSimpleChalQC (ckaWireBij ℓ Pt) ckaCod_adm w hw0 capChal
      (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]))

section ConcreteQueryCodesAndOK

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sBase" W:max I:max => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "af8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sQCOK" B:max => SessQCOKOn (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

@[expose] def prngSessQueryCode_opCap (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (capChal : ℕ) :
    QueryCode (sBase (PrngG Pt) (prngTargetIface ℓ Pt)) :=
  mkSessQueryCodeOfChal_opCap (prngWireBij ℓ Pt) w hw0 capOp
    (mkSimpleChalQC (prngWireBij ℓ Pt) prngCod_adm w hw0 capChal
      (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]))

@[expose] def fsSessQueryCode_opCap (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ)
    (capTag : FSAEADTag → ℕ) (capNat : ℕ := fsCapNat) :
    QueryCode (sBase (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) :=
  mkSessQueryCodeOfChal_opCap (fsaeadHeaderWireBij ℓ Pt) w hw0 capOp (fsChalQC_tight w hw0 capTag capNat)

@[expose] def f8SessQueryCode_opCap [Inhabited Pt] (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ)
    (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sBase (Fig8G Pt ℓ) (fig8SmIface ℓ Pt)) :=
  mkSessQueryCodeOfChal_opCap (fig8SmWireBij ℓ Pt) w hw0 capOp (f8ChalQC_tight35 w hw0 capTag capNat)

@[expose] def dfSessQueryCode_opCap [Inhabited Pt] (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ)
    (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sBase (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeOfChal_opCap (fig8SmDFWireBij ℓ Pt) w hw0 capOp (dfChalQC_tight w hw0 capTag capNat)

@[expose] def f8SessQueryCodeAll_opCap [Inhabited Pt] (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ)
    (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sBase (Fig8G Pt ℓ) (fig8SmIface ℓ Pt)) :=
  mkSessQueryCodeAll_opCap (fig8SmWireBij ℓ Pt) w hw0 capOp (f8ChalQC_tight35 w hw0 capTag capNat)

@[expose] def dfSessQueryCodeAll_opCap [Inhabited Pt] (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ)
    (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sBase (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeAll_opCap (fig8SmDFWireBij ℓ Pt) w hw0 capOp (dfChalQC_tight w hw0 capTag capNat)

theorem f8ChalQC_tight35_ok_opCap {w capNat B : ℕ} [Inhabited Pt] {capOp : SessOp → ℕ}
    {capTag : SMTag → ℕ} (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt)
      (fig8ChalAnsA_opCap w capOp capTag capNat) (f8ChalQC_tight35 w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro _ _ BR; let _ := BR.domCodec; let _ := BR.pairCodec
    have hL := lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
    have hNonCr (t : SMTag) (hne : t ≠ .cr) :=
      sessTag_primOKC_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapTag t) hcapNat hPt hL fig8G_sigma_split
        (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_opCap w capOp capTag capNat)
        M (.inr (.inr t)) (fig8Cod_adm_ne_cr t hne)
        (fun _ _ => by cases t <;> first | exact absurd rfl hne | exact Iff.rfl)
        (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] t)
        (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 t)
        (fig8SmAns_layEnc_ne_cr_opCap t hne)
    cases g₀ with
    | cr =>
      exact f8ChalQC_at_cr_primOKC (B := B) (A := fig8ChalAnsA_opCap w capOp capTag capNat)
        hw0 (hcapTag .cr) hcapNat hLawfulPt hPt (fun _ _ => Iff.rfl) M
    | tr => exact PrimOKC.mono_time (hNonCr .tr (by decide)) (fun _ => Nat.le_add_left _ _)
    | ch => exact PrimOKC.mono_time (hNonCr .ch (by decide)) (fun _ => Nat.le_add_left _ _)
    | dl => exact PrimOKC.mono_time (hNonCr .dl (by decide)) (fun _ => Nat.le_add_left _ _)
    | ij => exact PrimOKC.mono_time (hNonCr .ij (by decide)) (fun _ => Nat.le_add_left _ _)

theorem dfChalQC_tight_ok_opCap {w capNat B : ℕ} [Inhabited Pt] {capOp : SessOp → ℕ}
    {capTag : SMTagDF → ℕ} (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmDFWireBij ℓ Pt)
      (dfChalAnsA_opCap w capOp capTag capNat) (dfChalQC_tight w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro _ _ BR; let _ := BR.domCodec; let _ := BR.pairCodec
    have hL := lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
    have hNonCr (t : SMTagDF) (hne : t ≠ .cr) :=
      sessTag_primOKC_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 (hcapTag t) hcapNat hPt hL fig8DFG_sigma_split
        (fig8SmDFWireBij ℓ Pt) (A := dfChalAnsA_opCap w capOp capTag capNat)
        M (.inr (.inr t)) (fig8DFCod_adm_ne_cr t hne)
        (fun _ _ => by cases t <;> first | exact absurd rfl hne | exact Iff.rfl)
        (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] t)
        (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 t)
        (fig8SmDFAns_layEnc_ne_cr_opCap t hne)
    cases g₀ with
    | cr =>
      exact dfChalQC_at_cr_primOKC (B := B) (A := dfChalAnsA_opCap w capOp capTag capNat)
        hw0 (hcapTag .cr) hcapNat hLawfulPt hPt (fun _ _ => Iff.rfl) M
    | tr => exact PrimOKC.mono_time (hNonCr .tr (by decide)) (fun _ => Nat.le_add_left _ _)
    | ch => exact PrimOKC.mono_time (hNonCr .ch (by decide)) (fun _ => Nat.le_add_left _ _)
    | dl => exact PrimOKC.mono_time (hNonCr .dl (by decide)) (fun _ => Nat.le_add_left _ _)
    | ij => exact PrimOKC.mono_time (hNonCr .ij (by decide)) (fun _ => Nat.le_add_left _ _)
    | df => exact PrimOKC.mono_time (hNonCr .df (by decide)) (fun _ => Nat.le_add_left _ _)

theorem fsChalQC_tight_ok_opCap {w capNat B : ℕ} {capOp : SessOp → ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap w capOp capTag capNat) (fsChalQC_tight w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro _ _ BR; let _ := BR.domCodec; let _ := BR.pairCodec
    have hL := lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
    exact PrimOKC.mono_time (sessTag_primOKC_capNat_tight hw0 (hcapTag g₀) hcapNat hPt
      hL fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) (A := fsChalAnsA_opCap w capOp capTag capNat)
      M (.inr (.inr g₀)) (fsaeadHeaderCod_adm g₀) (fun _ _ => Iff.rfl)
      (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
      (fsHdrAns_layEnc_opCap g₀)) (fun _ => Nat.le_add_left _ _)

private theorem simpleChal_okOn {w capChal B : ℕ} {capOp : SessOp → ℕ}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hadm : ∀ g₀, adm ℓ Pt (I.cod g₀) = true)
    (hnl : ∀ g₀, layNoNatTag (sLay ℓ Pt (I.cod g₀) (adm_noTbl _ (hadm g₀))) = true)
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSp : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (S : ∀ g₀ : I.Tag, NSerI w (aEnc ℓ Pt) regQ (I.dom g₀) [])
    (hS : ∀ g₀ x, (S g₀).bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inr g₀)) x))
    (hEnc : ∀ g₀ (x : (I.dom g₀).denote) (y : (I.cod g₀).denote),
        primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := W) (.inr (hI.toQ g₀ x)) (hI.ansFwd g₀ x y) =
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (I.cod g₀) (adm_noTbl _ (hadm g₀))) y)
    (M : RAMMacros) :
    (sQCOK B) hw0 hI (simpleChalAnsA_opCap hI capOp capChal) (fun g => sessFlatTag g = true)
      (mkSessQueryCodeOfChal_opCap hI w hw0 capOp (mkSimpleChalQC hI hadm w hw0 capChal S)) M :=
  mkSessQueryCodeOfChal_opCap_okOn hw0 hcapOp hPt hL hSp hI (sessAnsPred_opCap_prim_iff hI capOp _) _ M
    ⟨fun g₀ => by
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      let _ := BR.domCodec; let _ := BR.pairCodec
      exact PrimOKC.mono_time (sessTag_primOKC_at_cap (A := simpleChalAnsA_opCap hI capOp capChal)
        hw0 hcapChal hPt hL hSp hI M (.inr (.inr g₀)) (fun _ _ => Iff.rfl) (hadm g₀) (hnl g₀)
        (S g₀) (hS g₀) (hEnc g₀)) (fun _ => Nat.le_add_left _ _)⟩

theorem ckaSessQueryCode_opCap_okOn {w capChal B : ℕ} [Inhabited Pt] {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    (sQCOK B) hw0 (ckaWireBij ℓ Pt) (ckaChalAnsA_opCap capOp capChal)
      (fun g => sessFlatTag g = true) (ckaSessQueryCode_opCap w hw0 capOp capChal) M :=
  simpleChal_okOn (ckaWireBij ℓ Pt) ckaCod_adm (fun g₀ => by cases g₀ <;> rfl) hw0 hcapOp hcapChal
    hPt (cka_primAdd_domain ℓ Pt hLawfulPt) ckaG_sigma_split
    (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
    (fun g₀ => ckaChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
    (fun g₀ _ y => by
      cases g₀ with
      | corr => exact (sLay_opt_map_layEnc (msgT := ckaStT) _ ckaStOfV (sLay_ckaSt_layEnc _) y).symm
      | _ => exact (sLay_layEnc ((ckaTargetIface ℓ Pt).cod _) _ y).symm) M

theorem prngSessQueryCode_opCap_okOn {w capChal B : ℕ} {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    (sQCOK B) hw0 (prngWireBij ℓ Pt) (prngChalAnsA_opCap capOp capChal)
      (fun g => sessFlatTag g = true) (prngSessQueryCode_opCap w hw0 capOp capChal) M :=
  simpleChal_okOn (prngWireBij ℓ Pt) prngCod_adm (fun g₀ => by cases g₀ <;> rfl) hw0 hcapOp hcapChal
    hPt (prng_primAdd_domain ℓ Pt hLawfulPt) prngG_sigma_split
    (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
    (fun g₀ => prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
    (fun g₀ _ y => by cases g₀ <;> exact (sLay_layEnc ((prngTargetIface ℓ Pt).cod _) _ y).symm) M

theorem fsSessQueryCode_opCap_okOn {w capNat B : ℕ} {capOp : SessOp → ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    (sQCOK B) hw0 (fsaeadHeaderWireBij ℓ Pt) (fsChalAnsA_opCap w capOp capTag capNat)
      (fun g => sessFlatTag g = true) (fsSessQueryCode_opCap w hw0 capOp capTag capNat) M :=
  mkSessQueryCodeOfChal_opCap_okOn hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt))
    fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt)
    (sessAnsPred_opCap_prim_iff (fsaeadHeaderWireBij ℓ Pt) capOp _) _ M
    (fsChalQC_tight_ok_opCap hw0 hcapTag hcapNat hLawfulPt hPt M)

theorem f8SessQueryCode_opCap_okOn {w capNat B : ℕ} [Inhabited Pt] {capOp : SessOp → ℕ}
    {capTag : SMTag → ℕ} (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o))
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    (sQCOK B) hw0 (fig8SmWireBij ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat)
      (fun g => sessFlatTag g = true) (f8SessQueryCode_opCap w hw0 capOp capTag capNat) M :=
  mkSessQueryCodeOfChal_opCap_okOn hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
    fig8G_sigma_split (fig8SmWireBij ℓ Pt) (sessAnsPred_opCap_prim_iff (fig8SmWireBij ℓ Pt) capOp _)
    _ M (f8ChalQC_tight35_ok_opCap hw0 hcapTag hcapNat hLawfulPt hPt M)

theorem dfSessQueryCode_opCap_okOn {w capNat B : ℕ} [Inhabited Pt] {capOp : SessOp → ℕ}
    {capTag : SMTagDF → ℕ} (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o))
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    (sQCOK B) hw0 (fig8SmDFWireBij ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat)
      (fun g => sessFlatTag g = true) (dfSessQueryCode_opCap w hw0 capOp capTag capNat) M :=
  mkSessQueryCodeOfChal_opCap_okOn hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
    fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt)
    (sessAnsPred_opCap_prim_iff (fig8SmDFWireBij ℓ Pt) capOp _) _ M
    (dfChalQC_tight_ok_opCap hw0 hcapTag hcapNat hLawfulPt hPt M)

theorem f8SessQueryCodeAll_opCap_ok {w capNat B : ℕ} [Inhabited Pt] {capOp : SessOp → ℕ}
    {capTag : SMTag → ℕ} (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o))
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    (sQCOK B) hw0 (fig8SmWireBij ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat)
      (fun _ => True) (f8SessQueryCodeAll_opCap w hw0 capOp capTag capNat) M :=
  mkSessQueryCodeAll_opCap_ok hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
    fig8G_sigma_split (fig8SmWireBij ℓ Pt) _
    (sessAnsPred_opCap_prim_iff (fig8SmWireBij ℓ Pt) capOp _) _ M
    (f8ChalQC_tight35_ok_opCap hw0 hcapTag hcapNat hLawfulPt hPt M)

theorem dfSessQueryCodeAll_opCap_ok {w capNat B : ℕ} [Inhabited Pt] {capOp : SessOp → ℕ}
    {capTag : SMTagDF → ℕ} (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o))
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    (sQCOK B) hw0 (fig8SmDFWireBij ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat)
      (fun _ => True) (dfSessQueryCodeAll_opCap w hw0 capOp capTag capNat) M :=
  mkSessQueryCodeAll_opCap_ok hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
    fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) _
    (sessAnsPred_opCap_prim_iff (fig8SmDFWireBij ℓ Pt) capOp _) _ M
    (dfChalQC_tight_ok_opCap hw0 hcapTag hcapNat hLawfulPt hPt M)

section RedGenOK1Section

variable {w : ℕ} {capOp : SessOp → ℕ} {κ : Type} {G : OracleSpec κ}
  {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}

local notation "sRedOK" => SessFig8RedGenOK1 (w := w) (K := K) (decT := decT)

private theorem fig8RedGenOK1_of_qcOK {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hI : WireBij W I)
    {A : AnsPred (sBase W I)} (qc : QueryCode (sBase W I))
    (R₀ : CostedReduction af8Ops (withAtomicSmp I) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (hQC : SessQCOKOn (w := w) (B := 35) (by omega) hI A (fun g => sessFlatTag g = true) qc
      RAMMacros.none) : sRedOK (by omega) hI A qc R₀ :=
  sessRedGenOK1_of_queryCodeOKOn hw64 hw192 hI qc (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀) (fig8ToSessOps_redOps K decT hOps)
    (reSamp_liftFig8_queriesIn_flat (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
      R₀) hQC

theorem fig8RedGenOK1_cka_opCap {capChal : ℕ} [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (R₀ : CostedReduction af8Ops (withAtomicSmp (ckaTargetIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    sRedOK (by omega) (ckaWireBij ℓ Pt) (ckaChalAnsA_opCap capOp capChal)
      (ckaSessQueryCode_opCap w (by omega) capOp capChal) R₀ :=
  fig8RedGenOK1_of_qcOK hw64 hw192 (ckaWireBij ℓ Pt) _ R₀ hOps
    (ckaSessQueryCode_opCap_okOn (by omega) hcapOp hcapChal hLawfulPt hPt RAMMacros.none)

theorem fig8RedGenOK1_prng_opCap {capChal : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (R₀ : CostedReduction af8Ops (withAtomicSmp (prngTargetIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    sRedOK (by omega) (prngWireBij ℓ Pt) (prngChalAnsA_opCap capOp capChal)
      (prngSessQueryCode_opCap w (by omega) capOp capChal) R₀ :=
  fig8RedGenOK1_of_qcOK hw64 hw192 (prngWireBij ℓ Pt) _ R₀ hOps
    (prngSessQueryCode_opCap_okOn (by omega) hcapOp hcapChal hLawfulPt hPt RAMMacros.none)

theorem fig8RedGenOK1_fs_opCap {capNat : ℕ} {capTag : FSAEADTag → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcapOp : ∀ o, Fits w (capOp o))
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (R₀ : CostedReduction af8Ops (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    sRedOK (by omega) (fsaeadHeaderWireBij ℓ Pt) (fsChalAnsA_opCap w capOp capTag capNat)
      (fsSessQueryCode_opCap w (by omega) capOp capTag capNat) R₀ :=
  fig8RedGenOK1_of_qcOK hw64 hw192 (fsaeadHeaderWireBij ℓ Pt) _ R₀ hOps
    (fsSessQueryCode_opCap_okOn (by omega) hcapOp hcapTag hcapNat hLawfulPt hPt RAMMacros.none)

theorem fig8RedGenOK1_f8_opCap {capNat : ℕ} [Inhabited Pt] {capTag : SMTag → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcapOp : ∀ o, Fits w (capOp o))
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (R₀ : CostedReduction af8Ops (withAtomicSmp (fig8SmIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    sRedOK (by omega) (fig8SmWireBij ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat)
      (f8SessQueryCode_opCap w (by omega) capOp capTag capNat) R₀ :=
  fig8RedGenOK1_of_qcOK hw64 hw192 (fig8SmWireBij ℓ Pt) _ R₀ hOps
    (f8SessQueryCode_opCap_okOn (by omega) hcapOp hcapTag hcapNat hLawfulPt hPt RAMMacros.none)

theorem fig8RedGenOK1_df_opCap {capNat : ℕ} [Inhabited Pt] {capTag : SMTagDF → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcapOp : ∀ o, Fits w (capOp o))
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (R₀ : CostedReduction af8Ops (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    sRedOK (by omega) (fig8SmDFWireBij ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat)
      (dfSessQueryCode_opCap w (by omega) capOp capTag capNat) R₀ :=
  fig8RedGenOK1_of_qcOK hw64 hw192 (fig8SmDFWireBij ℓ Pt) _ R₀ hOps
    (dfSessQueryCode_opCap_okOn (by omega) hcapOp hcapTag hcapNat hLawfulPt hPt RAMMacros.none)

end RedGenOK1Section

end ConcreteQueryCodesAndOK

end Computational.Proofs.WordRAM.Session.SessOpAnsCap
