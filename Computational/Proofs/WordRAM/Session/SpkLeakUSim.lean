/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.HeadlineSpkSession  -- proof-setup: allow-public-import spkLeakRedUAtomicProg appears in @[expose] spkLeakRedUParams
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessionClassesAbs/sessionRAMTimeMax/RAMWordWindow appear in spkLeakRedU_simHoles
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import CodecCode/sessPureExtCode/nativeRC/preReSampAtomicSampCode appear in spkLeakRedUParams
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge

/-!
# Concrete Word-RAM Simulation Witness for `spkLeakRedU` (`Session/SpkLeakUSim`)

**Not trusted.** Provides:
1. Reusable point-width-polymorphic flat `CodecCode` (`flatPtCodecCode`) and `nativeWire_decodeOut`
   shared across all 6 `SpkOuterCoinSlice` reductions.
2. `sessRest_ptPrf_adm`, `sessRest_ptPrf_pair_split`, and `spkPureRestQueryCode` (`QueryCodeOKOn`
   for `extractPtPrfBaseIface ℓ Pt` over `sessIface` at `cap = 2 ^ 25 + 2 ^ 20`).
3. Concrete `spkLeakRedUParams` (`B = 35`, `sessPureExtCode`, `nativeRC`) and unconditional
   `spkLeakRedU_simHoles` closing `SpkSimHoles.spkLeakRedU` on `v1SessionRedsHaltedClamped` under
   `RAMMacros.none` and `std3` axioms.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (PtPrfG SessPrimArgs advWire gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRangeCodec RAMMacros RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow TransducerWireSpec WireCodec nativeGameCodecR packBits)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (AtomicBaseUnif AtomicGroupOp AtomicSpqrKemOp AtomicSymOp BV256 Comp
  CostedReduction Env Expr GameCodec Iface Ops PK PtT Ty UniformSamplerTag Var atomicCurveCheckOps
  atomicGroupOps atomicPtDecOps atomicPtEncOps atomicPureOps atomicSessionOps atomicSig
  atomicSpqrKemOps atomicSymOps extractPtPrfBaseIface extractPtPrfCodec)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_sum_inr encode_unit_length lawfulBitCodec_bitVec lawfulBitCodec_bool lawfulBitCodec_unit)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl TEmbed WireBij
  inlRed liftAnsFwd liftC liftRed liftToQ ptag withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (grpIn grpOutInv noStbl sampRest sessAnsFwd
  sessIface sessPrimBij sessTbl sessTblL sessToP sessWireBij spqrIn spqrOutInv symIn symOutInv)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1 RedHolesRB compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode asmExtCodeC
  concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp numRegs
  wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK fits_mono
  regLen regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (Frame layEnc)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nwSerCode nwSerCode_length)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm grpCod_layEnc
  sessPrimAdd_encode_inl sessPrimAdd_encode_inr singleOracleSigma_encode_split spqrCod_adm
  spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (nativeQueryPrimOKNPt ptBitsOf ptBitsOf_spec
  sLayPt sLayPtDesCode sLayPtDesLen sLayPt_layEnc sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (extractPtPrfChalSer
  extractPtPrfChalSer_bits flatSer flatTimeConst layNoNatTag lawful_wireBij_domCodec
  prefixedFlatSer_time_le regQ_ge13 sEnc_eq_aEnc tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (inlOpsC inlOpsRed pureToSessOps
  reSampEC sessRestReSampFn sessRestReSampWireBij withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.SpkCompile (PureRestAdvSimHoles SessRestRedParams
  extractPtPrfBaseWireBij ptPrf_primAdd_domain)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB SerNatOKP blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  compileExpr_sessPureExtCode_ok gen_of_exprGen_asmOn nativeRC preReSampAtomicSampCode
  reSampEC_sessRest_eq regLen_ge13 sLayPtPhaseDesCode sLayPtPhaseDesCode_length sLayPtPhaseDesLen
  sLayPt_phaseDesOK_of_fits serNatOKP_of_flatSer sessInlineExtCode_extOKOn_false sessLiftOpPred
  sessPureExtCode sessionRAMTimeMax_fits_headroom v1SessionRedsHaltedClamped_spkLeakRedU)

namespace Computational.Proofs.WordRAM.Session.SpkLeakUSim

/-! ## 1. Reusable Wire & Flat-Type Phase Codec Helpers -/

/-- `nativeWire d` decodes `BitCodec.encode v` back to `v` for any `LawfulBitCodec`. -/
theorem nativeWire_decodeOut {α : Type} [BitCodec α] (hα : LawfulBitCodec α) (d v : α) :
    (nativeWire d).decodeOut (BitCodec.encode v) = v := by
  have h := hα v []
  rw [List.append_nil] at h
  simp [nativeWire, WireCodec.decodeOut, h]

/-- `AllGameQueries (fun _ => True)` holds vacuously for every `OracleComp (unifSpec + G)`. -/
theorem allGameQueries_true {ι α : Type} {G : OracleSpec ι} (oa : OracleComp (unifSpec + G) α) :
    AllGameQueries (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind qy _ ih =>
    cases qy with
    | inl _ => exact ih
    | inr _ => exact ⟨trivial, ih⟩

/-- Convert `(· matches Sum.inr _)` query bounds to `(fun q => q.isRight = true)`. -/
theorem isQueryBoundP_isRight_of_matches_inr {ι α : Type} {G : OracleSpec ι}
    {oa : OracleComp (unifSpec + G) α} {k : ℕ}
    (h : oa.IsQueryBoundP (· matches Sum.inr _) k) :
    oa.IsQueryBoundP (fun q => q.isRight = true) k := by
  refine (isQueryBound_congr (fun t _ => ?_) (fun t b => ?_)).mp h
  · cases t <;> simp
  · cases t <;> simp

/-- Point-width-polymorphic `CodecCode` handling all `adm` deserializable types via
`sLayPtPhaseDesCode` and all `tyFlat` serializable types via `nwSerCode (flatSer ...)`. -/
@[expose] def flatPtCodecCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw0 : 0 < w) (tD tS : ℕ) : CodecCode (atomicSig ℓ Pt) where
  des t o :=
    if h : adm ℓ Pt t = true then
      sLayPtPhaseDesCode ℓ Pt w hw0 t (adm_noTbl t h) o
    else []
  desLen t :=
    if h : adm ℓ Pt t = true then
      sLayPtPhaseDesLen ℓ Pt w hw0 t (adm_noTbl t h)
    else 0
  des_length t o := by
    split_ifs with h
    · exact sLayPtPhaseDesCode_length ℓ Pt w hw0 t (adm_noTbl t h) o
    · rfl
  ser t o :=
    if h : tyFlat t = true then
      nwSerCode (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t h []) regX o
    else []
  serLen t :=
    if h : tyFlat t = true then
      5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t h []).len + 5
    else 0
  ser_length t o := by
    split_ifs with h
    · exact nwSerCode_length _ regX o
    · rfl
  tD := tD
  tS := tS

/-- Closed `DesOK` for `flatPtCodecCode` on any `adm` + `layNoNatTag` type. -/
theorem flatPtCodecCode_desOK_of_fits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw0 : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {tD tS : ℕ} (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB : ℕ) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = (t.bitCodec (adm_noTbl t ha)).encode v ∧
      Fits w bs.length ∧
      4 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ tD)
    (hT3 : 3 ≤ tD)
    (hc : BlockAt p o ((flatPtCodecCode ℓ Pt w hw0 tD tS).des t o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o ((flatPtCodecCode ℓ Pt w hw0 tD tS).desLen t)
      HB tD t In := by
  dsimp only [flatPtCodecCode] at hc ⊢
  rw [dite_eq_left_of_eq_true (eq_true ha)] at hc ⊢
  exact sLayPt_phaseDesOK_of_fits (spec := spec) hw0 hPt t ha hno M p o HB tD In
    (fun bs v hin => by
      obtain ⟨h1, h2, h3⟩ := hIn bs v hin
      exact ⟨h1.trans (sLayPt_layEnc t (adm_noTbl t ha) v).symm, h2, h3⟩)
    hT3 hc

/-- Closed `SerNatOKP` for `flatPtCodecCode` on any `tyFlat` type. -/
theorem flatPtCodecCode_serNatOKP {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw0 : 0 < w) {tD tS : ℕ} (t : Ty (atomicSig ℓ Pt)) (hf : tyFlat t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) (P : t.denote → Prop) (Extra : MainSecurity.RAMCfg numRegs → Prop)
    (htS : ∀ v, P v →
      2 * (5 + (48 * ((t.bitCodec (tyFlat_noTbl t hf)).encode v).length +
        flatTimeConst t []) + 5) ≤ tS)
    (hc : BlockAt p o ((flatPtCodecCode ℓ Pt w hw0 tD tS).ser t o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o ((flatPtCodecCode ℓ Pt w hw0 tD tS).serLen t)
      HB Hmax tS t P Extra (fun bs v => bs = (t.bitCodec (tyFlat_noTbl t hf)).encode v) := by
  dsimp only [flatPtCodecCode] at hc ⊢
  rw [dite_eq_left_of_eq_true (eq_true hf)] at hc ⊢
  exact serNatOKP_of_flatSer (spec := spec) (M := M) hw0 t hf (P := P) (Extra := Extra)
    (HB := HB) (Hmax := Hmax) (tS := tS) htS hc

/-! ## 2. `sessIface` + `extractPtPrfBaseIface` Admissibility, Pair Split, and `QueryCodeOKOn` -/

section PureRestQuery

theorem sessRest_ptPrf_adm (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w)
    (g' : (reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0)).Tag) :
    adm ℓ Pt ((reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0)).cod g') = true := by
  rcases g' with ((⟨(((p | ⟨⟩ | o) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | ⟨_, h⟩ | ⟨⟩) | ⟨⟩)
  · exact nomatch h
  · rfl
  · exact symCod_adm o
  · exact grpCod_adm o
  · rfl
  · rfl
  · rfl
  · exact spqrCod_adm o
  · exact nomatch h
  · rfl
  · rfl

theorem sessRest_ptPrf_pair_split (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    let B := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := B.domCodec
    letI := B.pairCodec
    let J_rs := reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0)
    ∀ (g' : J_rs.Tag) (x : (J_rs.dom g').denote) (y : (J_rs.cod g').denote),
      BitCodec.encode (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : J_rs.Tag, (J_rs.dom g'').denote),
          (wireSpec J_rs).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : J_rs.Tag, (J_rs.dom g'').denote) ++
          layEnc (aEnc ℓ Pt)
            (sLayPt ℓ Pt (J_rs.cod g')
              (adm_noTbl (J_rs.cod g') (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0 g')))
            y := by
  intro B
  let _ := B.domCodec
  let _ := B.pairCodec
  intro J_rs g' x y
  change BitCodec.encode (⟨B.toQ g' x, B.ansFwd g' x y⟩ :
      Σ q : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain, (sessPrimSpec ℓ Pt + PtPrfG Pt).Range q) =
    BitCodec.encode (B.toQ g' x) ++
      layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt (J_rs.cod g')
          (adm_noTbl (J_rs.cod g') (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0 g'))) y
  rw [sLayPt_layEnc_eq_sLay]
  rcases g' with ((⟨(((p | ⟨⟩ | o) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | ⟨_, h⟩ | ⟨⟩) | ⟨⟩)
  · exact nomatch h
  · exact (sessPrimAdd_encode_inl (W := PtPrfG Pt) ⟨.ptEnc, x⟩ y).trans
      (congrArg _ (sLay_layEnc (PK (ℓ := ℓ) (Pt := Pt)) trivial y).symm)
  · exact (sessPrimAdd_encode_inl (W := PtPrfG Pt) ⟨.sym o, symIn ℓ Pt o x⟩
      (symOutInv ℓ Pt o y)).trans (congrArg _ (symCod_layEnc o _ y).symm)
  · exact (sessPrimAdd_encode_inl (W := PtPrfG Pt) ⟨.grp o, grpIn ℓ Pt o x⟩
      (grpOutInv ℓ Pt o y)).trans (congrArg _ (grpCod_layEnc o _ y).symm)
  · exact (sessPrimAdd_encode_inl (W := PtPrfG Pt) ⟨.ptDec, x⟩ y).trans
      (congrArg _ (sLay_layEnc (.opt (PtT (ℓ := ℓ) (Pt := Pt))) trivial y).symm)
  · exact (sessPrimAdd_encode_inl (W := PtPrfG Pt) ⟨.curve .decEncCheck, x⟩ y).trans
      (congrArg _ (sLay_layEnc .bool trivial y).symm)
  · exact (sessPrimAdd_encode_inl (W := PtPrfG Pt) ⟨.curve .checkRatchetKeyOnCurve, x⟩ y).trans
      (congrArg _ (sLay_layEnc .bool trivial y).symm)
  · exact (sessPrimAdd_encode_inl (W := PtPrfG Pt) ⟨.spqr o, spqrIn ℓ Pt o x⟩
      (spqrOutInv ℓ Pt o y)).trans (congrArg _ (spqrCod_layEnc o _ y).symm)
  · exact nomatch h
  · let y' : (BV256 (ℓ := ℓ) (Pt := Pt)).denote := y
    exact (sessPrimAdd_encode_inr (W := PtPrfG Pt) x y' (BitCodec.encode y')
      (singleOracleSigma_encode_split x y')).trans
      (congrArg _ (sLay_layEnc (BV256 (ℓ := ℓ) (Pt := Pt)) trivial y').symm)
  · exact (sessPrimAdd_encode_inl (W := PtPrfG Pt) ⟨.samplePt, ()⟩ y).trans
      (congrArg _ (sLay_layEnc (PtT (ℓ := ℓ) (Pt := Pt)) trivial y).symm)

/-- `QueryCode` for `spkLeakRedU` on `sessIface … (withBaseSmp (extractPtPrfBaseIface ℓ Pt))`:
compiles the `.inl (.inr (.inr ()))` `PtPrfG Pt` challenger tag via `codeQueryN` at answer guard
`cap`, and uses trivial placeholders on unqueried primitive tags. -/
@[expose] def spkPureRestQueryCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ) :
    QueryCode (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) where
  gQ
    | .inl (.inr (.inr ())) =>
        let S0 := extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]
        codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
          (sLayPtDesCode w hw0 (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) (5 + S0.len + 5) 5
    | _ => fun _ _ _ => []
  lQ
    | .inl (.inr (.inr ())) =>
        let S0 := extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]
        (5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (BV256 (ℓ := ℓ) (Pt := Pt)) trivial + 12
    | _ => 0
  rQ _ := 1
  XQ
    | .inl (.inr (.inr ())), x =>
        let S0 := extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]
        let Lx := (BitCodec.encode (.inr x : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) w Lx + 12
    | _, _ => 0

theorem spkPureRestQueryCode_okOn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w cap B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap) (M : RAMMacros) :
    let wb := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := wb.domCodec
    letI := wb.pairCodec
    let J_rs := reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0)
    let qc0 := spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) w M (aEnc ℓ Pt)
      (fun g' _ y =>
        (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt (J_rs.cod g')
            (adm_noTbl (J_rs.cod g') (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0 g')))
          y).length ≤ cap)
      B (fun g => g = .inl (.inr (.inr ())))
      ({ gQ := qc0.gQ, lQ := qc0.lQ, rQ := qc0.rQ, XQ := qc0.XQ } : QueryCode J_rs) := by
  intro wb
  let _ := wb.domCodec
  let _ := wb.pairCodec
  intro J_rs qc0 g hg
  subst hg
  have hDomLaw := lawful_wireBij_domCodec wb (ptPrf_primAdd_domain ℓ Pt hLaw)
  have hPrim := nativeQueryPrimOKNPt
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs) (M := M)
    hw0 hcap hPt (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0)
    (.inl (.inr (.inr ()))) rfl
    (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
    (fun x => extractPtPrfChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] x)
    (fun x => by
      have h := hDomLaw ⟨.inl (.inr (.inr ())), x⟩ []
      rwa [List.append_nil] at h)
    (sessRest_ptPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0)
  exact PrimOKC.mono_time hPrim (fun _ => Nat.le_add_left _ _)

end PureRestQuery

/-! ## 3. Concrete `spkLeakRedUParams` and Unconditional `spkLeakRedU_simHoles` -/

/-- Challenger answer guard cap (`2 ^ 25 + 2 ^ 20` bits) for `spkLeakRedU`, with `+ 2 ^ 25` slack
above `ptPrfAnsBudget = 2 ^ 17`. -/
@[expose] def spkLeakUCap : ℕ := 2 ^ 25 + 2 ^ 20

/-- Uniform primitive answer guard cap (`2 * n + 32 * ℓ + 2 ^ 26` bits) with `+ 2 ^ 25` slack
above `ansBudgetSum (sessPrimAnsBudget ℓ) ptPrfAnsBudget`. -/
@[expose] def spkPrimCap (ℓ n : ℕ) : ℕ := 2 * n + 32 * ℓ + 2 ^ 26

/-- Uniform phase/heap slack (`64 * (n + 36 * ℓ + 2 ^ 25)`) for `TargetRAMWithin` worst-case
answer budgets in `ChainLink`. -/
@[expose] def spkPhaseSlack (ℓ n : ℕ) : ℕ := 64 * (n + 36 * ℓ + 2 ^ 25)

theorem spkHmax_fits {ℓ w n q qF baseΔ baseTS : ℕ} (hℓ : ℓ < 10 ^ 6) (hqF : qF ≤ q + 1)
    (hbΔ : baseΔ ≤ 2 ^ 40) (hbTS : baseTS ≤ 2 ^ 38)
    (hHead : 2 ^ 43 * (q + 3) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) < 2 ^ w) :
    Fits w (Hmax 2048 (baseΔ + 4 * spkPhaseSlack ℓ n) qF + (baseTS + spkPhaseSlack ℓ n)) := by
  unfold Fits Hmax spkPhaseSlack
  have hw1 : 1 ≤ w + 1 := Nat.succ_pos w
  have hn : 2048 * 1 * (q + 3) * (n + 1) ≤ 2048 * (w + 1) * (q + 3) * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_right (q + 3) (Nat.mul_le_mul_left 2048 hw1))
  have hSl : 64 * (n + 36 * ℓ + 2 ^ 25) ≤ 64 * (n + 1) + 2 ^ 33 := by linarith
  have hStep : baseΔ + 4 * (64 * (n + 36 * ℓ + 2 ^ 25)) ≤ 2 ^ 41 + 256 * (n + 1) := by linarith
  have hMul : (qF + 2) * (baseΔ + 4 * (64 * (n + 36 * ℓ + 2 ^ 25))) ≤
      (q + 3) * (2 ^ 41 + 256 * (n + 1)) :=
    Nat.mul_le_mul (by linarith) hStep
  have hPoly : 2048 + (q + 3) * (2 ^ 41 + 256 * (n + 1)) +
      (baseTS + 64 * (n + 36 * ℓ + 2 ^ 25)) ≤
      2 ^ 43 * (q + 3) ^ 2 + 2048 * 1 * (q + 3) * (n + 1) := by nlinarith
  have hTot : 2048 + (qF + 2) * (baseΔ + 4 * (64 * (n + 36 * ℓ + 2 ^ 25))) +
      (baseTS + 64 * (n + 36 * ℓ + 2 ^ 25)) ≤
      2 ^ 43 * (q + 3) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) := by linarith
  exact lt_of_le_of_lt hTot hHead

/-- Concrete macro-free `SessRestRedParams` for `spkLeakRedU` (`B = 35`, uniform `ChainLink` slack). -/
@[expose] def spkLeakRedUParams (ℓ n : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    SessRestRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) :=
  let sl := spkPhaseSlack ℓ n
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC := asmExtCodeC
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap)
    concreteCompMapCfmCode
  let R_lift := liftRestRed (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
    (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
    (sampRest ℓ Pt (PtPrfG Pt))
    (pureToSessOps C K Dh encPt encT decT lam (spkLeakRedUAtomicProg ℓ))
  { B := 35
    E := E
    EC := EC
    rc := nativeRC E EC R_lift (flatPtCodecCode ℓ Pt w hw0 (2 ^ 26 + sl) (2 ^ 26 + sl))
      512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl) }

/-- Explicit `pureToSessOps` normal form of `spkLeakRedUAtomicProg ℓ` over an abstract `Ops`. -/
@[expose] def spkLeakUPureSessProg (ℓ : ℕ) (Pt : Type) (O : Ops (atomicSig ℓ Pt)) :
    CostedReduction O (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
      (PtPrfG Pt) (extractPtPrfCodec ℓ Pt) .unit BV256 .bool .bool where
  σ := .unit
  init := .bind (.sample (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
    (.ret (.pair (.var .zero) .unit))
  handle := .bind (.query () (.var (.succ .zero)))
    (.ret (.pair (.var .zero) .unit))
  finish := .ret (.var (.succ .zero))

private theorem inlOps4_spkLeakU_eq (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (O₁ O₂ O₃ O₄ : Ops (atomicSig ℓ Pt)) :
    inlOpsRed (O₂ := O₄) (inlOpsRed (O₂ := O₃) (inlOpsRed (O₂ := O₂)
      (inlOpsRed (O₂ := O₁) (spkLeakRedUAtomicProg (Pt := Pt) ℓ)))) =
    spkLeakUPureSessProg ℓ Pt
      (Ops.sum (Ops.sum (Ops.sum (Ops.sum (atomicPureOps ℓ Pt) O₁) O₂) O₃) O₄) :=
  rfl

private theorem pureToSessOps_spkLeakU_eq (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    pureToSessOps C K Dh encPt encT decT lam (spkLeakRedUAtomicProg (Pt := Pt) ℓ) =
      spkLeakUPureSessProg ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  inlOps4_spkLeakU_eq ℓ Pt _ _ _ _

/-- Explicit pre-`reSampR` normal form of `liftRestRed … tbl … (spkLeakUPureSessProg ℓ Pt O)`,
parameterized over abstract `O` and `tbl` so neither `atomicSessionOps` nor `sessTblL` is unfolded
during `isDefEq`. -/
@[expose] def spkLeakUPreReSampProg (ℓ : ℕ) (Pt : Type) (O : Ops (atomicSig ℓ Pt))
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + PtPrfG Pt))) :
    CostedReduction O
      (Iface.addRest
        (withOpQ (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) tbl
          (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt))))
        (sampRest ℓ Pt (PtPrfG Pt)))
      (PtPrfG Pt) (extractPtPrfCodec ℓ Pt) .unit BV256 .bool .bool where
  σ := .unit
  init := .bind (.sample (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
    (.ret (.pair (.var .zero) .unit))
  handle := .bind (.query (Sum.inl (Sum.inr (Sum.inr ()))) (.var (.succ .zero)))
    (.ret (.pair (.var .zero) .unit))
  finish := .ret (.var (.succ .zero))

private theorem liftRestRed_spkLeakUPure_eq (ℓ : ℕ) (Pt : Type) (O : Ops (atomicSig ℓ Pt))
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + PtPrfG Pt))) :
    liftRestRed (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) tbl
      (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) (sampRest ℓ Pt (PtPrfG Pt))
      (spkLeakUPureSessProg ℓ Pt O) =
    spkLeakUPreReSampProg ℓ Pt O tbl :=
  rfl

theorem liftRestRed_spkLeakU_eq (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (unifSpec + (sessPrimSpec ℓ Pt + PtPrfG Pt))) :
    liftRestRed (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) tbl
      (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) (sampRest ℓ Pt (PtPrfG Pt))
      (pureToSessOps C K Dh encPt encT decT lam (spkLeakRedUAtomicProg ℓ)) =
    spkLeakUPreReSampProg ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) tbl := by
  rw [pureToSessOps_spkLeakU_eq]
  exact liftRestRed_spkLeakUPure_eq ℓ Pt _ tbl

/-- Explicit normal form of `reSampR … (liftRestRed … (pureToSessOps … (spkLeakRedUAtomicProg ℓ)))`
avoiding expensive kernel WHNF on `atomicSessionOps` and `sessTblL`. -/
@[expose] def spkLeakUReSampProg (ℓ : ℕ) (Pt : Type) (O : Ops (atomicSig ℓ Pt))
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + PtPrfG Pt)))
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn
      (Iface.addRest
        (withOpQ (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) tbl
          (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt))))
        (sampRest ℓ Pt (PtPrfG Pt)))) :
    CostedReduction O
      (reSampI
        (Iface.addRest
          (withOpQ (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) tbl
            (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt))))
          (sampRest ℓ Pt (PtPrfG Pt))) f)
      (PtPrfG Pt) (extractPtPrfCodec ℓ Pt) .unit BV256 .bool .bool where
  σ := .unit
  init := .bind (.sample (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
    (.ret (.pair (.var .zero) .unit))
  handle := .bind (.query (Sum.inl (Sum.inr (Sum.inr ()))) (.var (.succ .zero)))
    (.ret (.pair (.var .zero) .unit))
  finish := .ret (.var (.succ .zero))

private theorem reSampR_spkLeakUPre_eq (ℓ : ℕ) (Pt : Type) (O : Ops (atomicSig ℓ Pt))
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + PtPrfG Pt)))
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn
      (Iface.addRest
        (withOpQ (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) tbl
          (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt))))
        (sampRest ℓ Pt (PtPrfG Pt)))) :
    reSampR f (spkLeakUPreReSampProg ℓ Pt O tbl) = spkLeakUReSampProg ℓ Pt O tbl f :=
  rfl

theorem spkLeakUReSampProg_eq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    reSampR (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0)
      (liftRestRed (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) (sampRest ℓ Pt (PtPrfG Pt))
        (pureToSessOps C K Dh encPt encT decT lam (spkLeakRedUAtomicProg ℓ))) =
    spkLeakUReSampProg ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0) := by
  rw [liftRestRed_spkLeakU_eq]
  exact reSampR_spkLeakUPre_eq ℓ Pt _ _ _

private theorem nativeRC_spkLeakU_eq (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (O : Ops (atomicSig ℓ Pt)) (w : ℕ) (hw0 : 0 < w)
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + PtPrfG Pt)))
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O)
    (qc0 : QueryCode
      (Iface.addRest
        (withOpQ (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) tbl
          (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt))))
        (sampRest ℓ Pt (PtPrfG Pt))))
    (cc : CodecCode (atomicSig ℓ Pt)) (xI xS xF : ℕ) :
    let J₀ := Iface.addRest
      (withOpQ (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) tbl
        (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt))))
      (sampRest ℓ Pt (PtPrfG Pt))
    let f₀ : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn J₀ :=
      fun s _ => Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSampR
        ReductionDsl.AtomicBaseUnif.cost (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w hw0) s
    nativeRC E
      (asmExtCodeC (O := O)
        (preReSampAtomicSampCode (J := J₀) rfl w hw0) qc0 concreteCompMapCfmCode)
      (spkLeakUPreReSampProg ℓ Pt O tbl)
      cc 512 2048 2 xI xS xF =
    nativeRC E
      (asmExtCodeC (O := O) (I := reSampI J₀ f₀)
        (atomicSampCodeR (I := reSampI J₀ f₀) w hw0 rfl)
        { gQ := qc0.gQ, lQ := qc0.lQ, rQ := qc0.rQ, XQ := qc0.XQ }
        concreteCompMapCfmCode)
      (spkLeakUReSampProg ℓ Pt O tbl f₀)
      cc 512 2048 2 xI xS xF :=
  rfl

/-- Polymorphic constructor for `PureRestAdvSimHoles` over an abstract `R₀`, transporting
`RedHolesRB` and `compQFit` from a concrete normal form `R₂` along `hR` without unfolding
`atomicSessionOps` or `sessTblL` on a specialized `R₀`. -/
theorem pureRestAdvSimHoles_of_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W (withBaseSmp I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {aIn : Ty (atomicSig ℓ Pt)} [BitCodec aIn.denote]
    (g : GameWireCodec G) (dA : aIn.denote) {w : ℕ} (hw0 : 0 < w) (qF : ℕ)
    (AdvFam : (aIn.denote → OracleComp (unifSpec + G) Bool) → Prop)
    (p : SessRestRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R₀ : CostedReduction (atomicPureOps ℓ Pt) (withBaseSmp I) G Cd .unit aIn .bool .bool)
    (hB : 28 ≤ p.B) (hw : 23 * w + 30 ≤ 128 * p.B)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (A : AnsPred (reSampI (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))
      (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Q_in : G.Domain → Prop)
    (Q : ∀ g' : (reSampI (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))
        (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag,
      ((reSampI (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))
        (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).dom g').denote → Prop)
    {EC₂ : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))
        (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {R₂ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))
        (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      G Cd .unit aIn .bool .bool}
    {rc₂ : RedCode}
    {InvN : ℕ → RAMSnapshot numRegs → R₂.σ.denote → Prop}
    {Reach : ℕ → R₂.σ.denote → Prop}
    (hEC : reSampEC (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) p.EC = EC₂)
    (hR : reSampR (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (liftRestRed (withBaseSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (noStbl (withBaseSmp I)) (sampRest ℓ Pt W)
        (pureToSessOps C K Dh encPt encT decT lam R₀)) = R₂)
    (hrc : p.rc = rc₂)
    (H :
      let wb := sessRestReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      let J_rs := reSampI (sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I))
        (sessRestReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      @RedHolesRB _ _ _ _ J_rs _ _ _ _ _ _ _ wb.domCodec wb.pairCodec
        p.B w RAMMacros.none enc A Q_in p.E EC₂ R₂ rc₂
        ((advWire ℓ Pt W g () dA).withBridge (wireBridgeT J_rs)) InvN Reach () qF)
    (hQi : compQFit A Q R₂.init (.cons () .nil))
    (hQs : ∀ n t s, n < qF → Q_in t → Reach (n + 1) s →
      compQFit A Q R₂.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQf : ∀ n s b, n ≤ qF → Reach n s → compQFit A Q R₂.finish (.cons s (.cons b .nil)))
    (hQ : ∀ F, AdvFam F → ∀ a, IsQueryBoundP (F a) (fun q => q.isRight = true) qF)
    (hG : ∀ F, AdvFam F → ∀ a, AllGameQueries Q_in (F a))
    (himpl :
      let J := sessIface ℓ Pt W C K Dh encPt encT decT lam (withBaseSmp I)
      ∀ g' x', Q g' x' →
        ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
            (J.enc g' x')),
          A g' x' (J.dec g' x' u)) :
    PureRestAdvSimHoles hI g dA hw0 qF AdvFam p R₀ := by
  subst hEC; subst hR; subst hrc
  exact ⟨hB, hw, ⟨enc, A, Q_in, Q, InvN, Reach, H, hQi, hQs, hQf, hQ, hG, himpl⟩⟩

private theorem spkLeakRedUParams_rc_eq (ℓ n : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : ℕ) (hw0 : 0 < w) :
    let sl := spkPhaseSlack ℓ n
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let qc0 := spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap
    let f := sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let J_rs := reSampI
      (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) f
    let EC_asm := asmExtCodeC
      (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
      (atomicSampCodeR (I := J_rs) w hw0 rfl)
      { gQ := qc0.gQ, lQ := qc0.lQ, rQ := qc0.rQ, XQ := qc0.XQ }
      concreteCompMapCfmCode
    let R_rs := spkLeakUReSampProg ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) f
    let cc := flatPtCodecCode ℓ Pt w hw0 (2 ^ 26 + sl) (2 ^ 26 + sl)
    (spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT lam w hw0).rc =
      nativeRC E EC_asm R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl) := by
  dsimp only [spkLeakRedUParams]
  rw [liftRestRed_spkLeakU_eq]
  exact nativeRC_spkLeakU_eq ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) w hw0
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) _ _ _ _ _ _

private theorem spkLeakRedU_natHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    {w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let wb := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    let J := sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
      (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
    let f := sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let J_rs := reSampI J f
    let R_rs := spkLeakUReSampProg ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT 0)
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0) f
    let A : AnsPred J_rs := fun g' _ y =>
      (layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt (J_rs.cod g')
          (adm_noTbl (J_rs.cod g') (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT 0 w hw0 g')))
        y).length ≤ spkLeakUCap
    let sl := spkPhaseSlack ℓ n
    let cc := flatPtCodecCode ℓ Pt w hw0 (2 ^ 26 + sl) (2 ^ 26 + sl)
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT 0 w
    let qc0 := spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT 0 w hw0 spkLeakUCap
    let EC_asm := asmExtCodeC
      (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT 0) (I := J_rs)
      (atomicSampCodeR (I := J_rs) w hw0 rfl)
      { gQ := qc0.gQ, lQ := qc0.lQ, rQ := qc0.rQ, XQ := qc0.XQ }
      concreteCompMapCfmCode
    @NatCodecHolesRB _ _ _ _ J_rs _ _ _ _ _ _ _ wb.domCodec wb.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) A (fun _ => True) E EC_asm R_rs
      cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl) (2 ^ 35 + 4 * sl)
      ((advWire ℓ Pt (PtPrfG Pt) (gameOf (PtPrfG Pt)) () (0 : BitVec 256)).withBridge
        (wireBridgeT J_rs))
      (fun _ _ => True) () (q + 1) := by
  intro hw0 wb J f J_rs R_rs A sl cc E qc0 EC_asm
  let _ : BitCodec (Σ g : J_rs.Tag, (J_rs.dom g).denote) := wb.domCodec
  let _ : BitCodec (Σ q : (Σ g : J_rs.Tag, (J_rs.dom g).denote), (wireSpec J_rs).Range q) :=
    wb.pairCodec
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hHead := sessionRAMTimeMax_fits_headroom hWRAM
  clear hWRAM
  have h2pow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hw128 : 23 * w + 30 ≤ 128 * 35 := by omega
  have hFit256 : Fits w 256 := (show 256 < 2 ^ 64 by decide).trans_le h2pow64
  have hCapFit : Fits w spkLeakUCap :=
    (show 2 ^ 25 + 2 ^ 20 < 2 ^ 64 by decide).trans_le h2pow64
  have hWidth : Fits w (Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1) + (2 ^ 26 + sl)) :=
    spkHmax_fits hℓ le_rfl (by decide) (by decide) hHead
  have hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A E EC_asm R_rs :=
    gen_of_exprGen_asmOn E
      (atomicSampCodeR (I := J_rs) w hw0 rfl)
      { gQ := qc0.gQ, lQ := qc0.lQ, rQ := qc0.rQ, XQ := qc0.XQ }
      concreteCompMapCfmCode (fun g => g = .inl (.inr (.inr ()))) R_rs
      (P := sessLiftOpPred (fun o => compMFOpB o = true))
      (fun e he => compileExpr_sessPureExtCode_ok hw64 (by decide) hw128 e he)
      (by
        rw [← sEnc_eq_aEnc ℓ Pt]
        exact atomicSampCodeR_ok35' (I := J_rs) (qc := wb.domCodec) (ac := wb.pairCodec)
          A hw64 rfl)
      (spkPureRestQueryCode_okOn ℓ Pt hLaw hPtEq C K Dh encPt encT decT 0 hw0 hCapFit
        RAMMacros.none)
      (concreteCompMapCfmCode_ok (by decide))
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩
      ⟨⟨trivial, trivial⟩, ⟨rfl, trivial⟩, trivial⟩
      (by decide)
  have hXI : CompXB A E EC_asm R_rs.init (fun _ => 10) :=
    CompXB.bind _ _ (fun _ => 6) (fun _ => 4) (fun _ => 10)
      (CompXB.sample _ _ _ (fun _ => show 0 + 6 ≤ 6 by decide))
      (CompXB.ret _ _ (fun _ => show 0 ≤ 4 by decide))
      (fun _ => ⟨by decide, fun _ _ => by decide⟩)
  have hXS : CompXB A E EC_asm R_rs.handle
      (fun ρ => qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 10) :=
    CompXB.bind _ _
      (fun ρ => qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 6)
      (fun _ => 4)
      (fun ρ => qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 10)
      (CompXB.query _ _ _ (fun ρ => by
        change 0 + (qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 6) ≤
          qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 6
        omega))
      (CompXB.ret _ _ (fun _ => show 0 ≤ 4 by decide))
      (fun _ => ⟨by omega, fun _ _ => by omega⟩)
  have hXF : CompXB A E EC_asm R_rs.finish (fun _ => 2) :=
    CompXB.ret _ _ (fun _ => show 0 ≤ 2 by decide)
  refine
    { hw0 := hw0
      extOK := sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen
      xInit := ⟨fun _ => 10, hXI, by change 10 ≤ 2 ^ 32 + sl; omega⟩
      xStep := ⟨fun ρ => qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 10, hXS, ?_⟩
      xFin := ⟨fun _ => 2, hXF, fun _ _ _ _ _ _ _ => by change 2 ≤ 2 ^ 32 + sl; omega⟩
      layInit := ⟨by decide, by decide, Nat.le_of_ble_eq_true rfl⟩
      layStep := ⟨by decide, by decide, Nat.le_of_ble_eq_true rfl⟩
      layFin := ⟨by decide, by decide, Nat.le_of_ble_eq_true rfl⟩
      width := hWidth
      ΔInit := by
        have hc : R_rs.init.cost ≤ 20 := Nat.le_of_ble_eq_true rfl
        change (2 ^ 26 + sl) + (35 * R_rs.init.cost + (2 ^ 32 + sl)) ≤ 2 ^ 35 + 4 * sl
        omega
      ΔStep := by
        have hc : R_rs.handle.cost ≤ 20 := Nat.le_of_ble_eq_true rfl
        change (2 ^ 26 + sl) + (35 * R_rs.handle.cost + (2 ^ 34 + sl)) ≤ 2 ^ 35 + 4 * sl
        omega
      ΔFin := by
        have hc : R_rs.finish.cost ≤ 20 := Nat.le_of_ble_eq_true rfl
        change (2 ^ 26 + sl) + (35 * R_rs.finish.cost + (2 ^ 32 + sl)) ≤ 2 ^ 35 + 4 * sl
        omega
      desInit := ?_
      desStep := ?_
      desFin := ?_
      serInit := ?_
      serStep := ?_
      serFin := ?_
      fitsInit := ?_
      fitsStep := ?_
      fitsFin := fun _ _ _ _ _ _ _ => trivial
      reachInit := fun _ _ => trivial
      reachStep := fun _ _ _ _ _ _ _ _ => trivial }
  · intro _ p _ _ _ _ _ _
    change qc0.XQ (.inl (.inr (.inr ()))) p + 10 ≤ 2 ^ 34 + sl
    dsimp only [qc0, spkPureRestQueryCode]
    have hpLen : (BitCodec.encode p).length ≤ 512 := (hPtEq p).le.trans hPtLe
    have hencInr : (BitCodec.encode (.inr p : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length =
        (BitCodec.encode p).length + 1 := by
      rw [encode_sum_inr, List.length_cons]
    have hSerTime : (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).time p ≤
        48 * ((BitCodec.encode p).length + 1) + flatTimeConst (PtT (ℓ := ℓ) (Pt := Pt)) [] := by
      have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 [true]
        (PtT (ℓ := ℓ) (Pt := Pt)) rfl p
      rw [← extractPtPrfChalSer, extractPtPrfChalSer_bits] at ht
      simpa using ht
    have hFlatC : flatTimeConst (PtT (ℓ := ℓ) (Pt := Pt)) [] = 18 := rfl
    have hLayK : layK (sLayPt ℓ Pt (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) = 147 := rfl
    dsimp only [ndesTD, spkLeakUCap]
    rw [hencInr, hLayK]
    rw [hFlatC] at hSerTime
    omega
  · refine ⟨fun bs v => bs = [] ∧ v = (),
      flatPtCodecCode_desOK_of_fits hw0 hPtEq .unit rfl rfl RAMMacros.none _ 1 2048 _
        (fun bs v ⟨hbs, hv⟩ => by
          subst hbs; subst hv
          refine ⟨rfl, by rw [List.length_nil]; exact Nat.two_pow_pos w, ?_⟩
          dsimp [ndesTD, sLayPt, layK]; omega)
        (by change 3 ≤ 2 ^ 26 + sl; omega)
        (blockAt_initN_des w E EC_asm R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl)),
      ⟨rfl, rfl⟩, ?_⟩
    have hpk := packBits_length_le hw0 (BitCodec.encode ())
    rw [encode_unit_length] at hpk
    exact ⟨by unfold Fits; simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge,
        encode_unit_length]; omega,
      by simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]; omega⟩
  · refine ⟨fun bs v => bs = BitCodec.encode v,
      flatPtCodecCode_desOK_of_fits hw0 hPtEq (PtT (ℓ := ℓ) (Pt := Pt)) rfl rfl RAMMacros.none _ 0
        2048 _
        (fun bs v hbs => by
          subst hbs; have hvLen : (BitCodec.encode v).length ≤ 512 := (hPtEq v).le.trans hPtLe
          have hLayK : layK (sLayPt ℓ Pt (PtT (ℓ := ℓ) (Pt := Pt)) trivial) = 147 := rfl
          refine ⟨rfl, by unfold Fits; omega, ?_⟩; dsimp only [ndesTD]; rw [hLayK]; omega)
        (by change 3 ≤ 2 ^ 26 + sl; omega)
        (blockAt_stepN_des w E EC_asm R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl)),
      fun p _ => ⟨rfl, ?_⟩⟩
    have hpLen : (BitCodec.encode p).length ≤ 512 := (hPtEq p).le.trans hPtLe
    have hpk := packBits_length_le hw0 (BitCodec.encode p)
    exact ⟨by unfold Fits; simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec,
        MainSecurity.TransducerWireSpec.withBridge]; omega,
      by simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec,
        MainSecurity.TransducerWireSpec.withBridge]; omega⟩
  · refine ⟨fun bs v => bs = BitCodec.encode v,
      flatPtCodecCode_desOK_of_fits hw0 hPtEq .bool rfl rfl RAMMacros.none _ 0 2048 _
        (fun bs v hbs => by
          subst hbs
          refine ⟨rfl, by unfold Fits; rw [encode_bool_length]; omega, ?_⟩
          rw [encode_bool_length]; dsimp [ndesTD, sLayPt, layK]; omega)
        (by change 3 ≤ 2 ^ 26 + sl; omega)
        (blockAt_finN_des w E EC_asm R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl)),
      fun b => ⟨rfl, ?_⟩⟩
    have hpk := packBits_length_le hw0 (BitCodec.encode b)
    rw [encode_bool_length] at hpk
    exact ⟨by unfold Fits; simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge,
        encode_bool_length]; omega,
      by simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]; omega⟩
  · refine ⟨fun bs r => bs = BitCodec.encode r,
      flatPtCodecCode_serNatOKP hw0 (BV256 (ℓ := ℓ) (Pt := Pt)) rfl RAMMacros.none _ _ 2048
        (Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1)) (fun _ => True) (fun _ => True)
        (fun v _ => by
          change 2 * (5 + (48 * (BitCodec.encode v).length + 18) + 5) ≤ 2 ^ 26 + sl
          rw [encode_bitVec_length]; omega)
        (blockAt_initN_ser w E EC_asm R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl)
          ((hGen.init hXI).1 [1] 2 (1 + cc.desLen .unit + 5))),
      fun bs r hbs => hbs ▸ nativeWire_decodeOut (lawfulBitCodec_bitVec 256) (0 : BitVec 256) r⟩
  · intro _ p _ _ _ _
    exact ⟨fun _ => True, fun bs r => bs = BitCodec.encode r, fun _ _ => trivial,
      flatPtCodecCode_serNatOKP hw0 (BV256 (ℓ := ℓ) (Pt := Pt)) rfl RAMMacros.none _ _ 2048
        (Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1)) (fun _ => True) _
        (fun v _ => by
          change 2 * (5 + (48 * (BitCodec.encode v).length + 18) + 5) ≤ 2 ^ 26 + sl
          rw [encode_bitVec_length]; omega)
        (blockAt_stepN_ser w E EC_asm R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl)
          ((hGen.handle hXS).1 [0, 1] 2 (cc.desLen (extractPtPrfCodec ℓ Pt).Q + 5))),
      fun bs v _ hbs => hbs ▸ nativeWire_decodeOut (lawfulBitCodec_bitVec 256) (0 : BitVec 256) v.1⟩
  · intro _ _ _ _ _
    exact ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial,
      flatPtCodecCode_serNatOKP hw0 .bool rfl RAMMacros.none _ _ 2048
        (Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1)) (fun _ => True) (fun _ => True)
        (fun v _ => by
          change 2 * (5 + (48 * (BitCodec.encode v).length + 13) + 5) ≤ 2 ^ 26 + sl
          rw [encode_bool_length]; omega)
        (blockAt_finN_ser w E EC_asm R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl)
          ((hGen.finish hXF).1 [0, 1] 2 (cc.desLen .bool + 5))),
      fun bs v _ hbs => hbs ▸ nativeWire_decodeOut lawfulBitCodec_bool false v⟩
  · have hF : ∀ v : BitVec 256, Fits w (BitCodec.encode v).length := fun v => by
      rw [encode_bitVec_length]; exact hFit256
    exact ⟨⟨trivial, fun v _ => hF v⟩, fun v _ => ⟨hF v, trivial, trivial⟩⟩
  · intro _ _ _ _ _ _ _ _
    have hF : ∀ v : BitVec 256, Fits w (BitCodec.encode v).length := fun v => by
      rw [encode_bitVec_length]; exact hFit256
    exact ⟨⟨trivial, fun y _ => hF y⟩, fun y _ => ⟨hF y, trivial, trivial⟩⟩

/-- `PureRestAdvSimHoles` witness directly on `spkLeakRedUAtomicProg ℓ` (pre-clamp). -/
theorem spkLeakRedUAtomic_simHoles {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    {w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    PureRestAdvSimHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (PtPrfG Pt))
      (0 : BitVec 256) (pos_of_ramWordWindow hWin) (q + 1)
      (sessionClassesAbs Pt ℓ w n q).prfFam
      (spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin))
      (spkLeakRedUAtomicProg (Pt := Pt) ℓ) := by
  have hw192 : w ≤ 192 := hWin.2
  have hw128 : 23 * w + 30 ≤ 128 * 35 := by omega
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  let wb := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
    (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
  let J := sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
    (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
  let f := sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
    (extractPtPrfBaseIface ℓ Pt) w hw0
  let J_rs := reSampI J f
  let R_rs := spkLeakUReSampProg ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT 0)
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0) f
  let A : AnsPred J_rs := fun g' _ y =>
    (layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt (J_rs.cod g')
        (adm_noTbl (J_rs.cod g') (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT 0 w hw0 g')))
      y).length ≤ spkLeakUCap
  let Q : ∀ g' : J_rs.Tag, (J_rs.dom g').denote → Prop :=
    fun g' _ => g' = .inl (.inr (.inr ()))
  let qc0 := spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT 0 w hw0 spkLeakUCap
  have hHolesN := spkLeakRedU_natHoles hLaw hPtFixed C K Dh encPt encT decT hWin hℓ hWRAM
  refine pureRestAdvSimHoles_of_eq (I := extractPtPrfBaseIface ℓ Pt) (aIn := BV256)
    (extractPtPrfBaseWireBij ℓ Pt)
    (gameOf (PtPrfG Pt)) (0 : BitVec 256) hw0 (q + 1) (sessionClassesAbs Pt ℓ w n q).prfFam
    (spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT 0 w hw0) (spkLeakRedUAtomicProg ℓ)
    (show 28 ≤ 35 by decide) hw128 (aEnc ℓ Pt) A (fun _ => True) Q
    (reSampEC_sessRest_eq (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := 0) w hw0 qc0)
    (spkLeakUReSampProg_eq ℓ Pt C K Dh encPt encT decT 0 w hw0)
    (spkLeakRedUParams_rc_eq ℓ n Pt C K Dh encPt encT decT 0 w hw0)
    (@NatCodecHolesRB.toRB _ _ _ _ J_rs _ _ _ _ _ _ _ wb.domCodec wb.pairCodec
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hHolesN (show 28 ≤ 35 by decide) hw128)
    ⟨trivial, fun _ _ => trivial⟩
    (fun _ _ _ _ _ _ => ⟨rfl, fun _ _ => trivial⟩)
    (fun _ _ _ _ _ => trivial)
    (fun F hF a => isQueryBoundP_isRight_of_matches_inr (hF.1.1 a))
    (fun F _ a => allGameQueries_true (F a))
    ?_
  dsimp only [A]
  intro g'
  rcases g' with ((_ | _ | u0) | _) <;> intro x' hQ u _ <;> try cases hQ
  cases u0
  let y' : BitVec 256 := J.dec (.inl (.inr (.inr ()))) x' u
  have h1 : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) y' =
      BitCodec.encode y' :=
    (sLayPt_layEnc_eq_sLay (BV256 (ℓ := ℓ) (Pt := Pt)) trivial y').trans
      (sLay_layEnc (BV256 (ℓ := ℓ) (Pt := Pt)) trivial y')
  exact (congrArg List.length h1).le.trans (by rw [encode_bitVec_length]; decide)

end Computational.Proofs.WordRAM.Session.SpkLeakUSim
