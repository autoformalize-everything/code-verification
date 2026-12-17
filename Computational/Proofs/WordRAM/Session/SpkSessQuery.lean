/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AtomicT1  -- proof-setup: allow-public-import DynKit and HioD appear in exported simulation reduction wrappers
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr  -- proof-setup: allow-public-import sessAllOpDomSer and QueryCode combinators appear in exported QueryCode definitions
public import Computational.Proofs.WordRAM.Session.SpkSessCodec  -- proof-setup: allow-public-import sessGameCodecCode, smRBits, and SpkExtCode/SpkCompile types appear in exported parameter constructors
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
public import Computational.Proofs.WordRAM.Session.Fig8AstOps  -- proof-setup: allow-public-import exprCalls_of_exprOps appears in @[expose] DynKit definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Per-Tag `QueryCode`s, Sharp `smQT` Deserialization, and Budget Constants (`Session/SpkSessQuery`)

**Not trusted.** Provides the shared Word-RAM query/codec/fuel assembly for the `SessG ℓ`
reductions:

1. **Sharp `smQDesCode_desOK_sharp` & `nativeRC_reSampR_eq` (§1)**:
   * Bounds `Des.ndes` allocation + step count on `smQLOfQ q` branch-by-branch (`184 * |bs|` on
     `Deliver`/`Inject` rather than the `1460 * |bs|` sum of all 5 branches).
   * Proves `nativeRC_reSampR_eq`: `reSampEC` + `reSampR` leaves `nativeRC` unchanged.
2. **Sharp answer-cap `nativeQueryPrimOKNPt_cap` & parametric all-tag `QueryCode`s (§2–§3)**:
   * Evaluates `ndesTD` on the per-tag answer cap `capf g` (`0 * n`).
   * Parameterizes per-tag caps, `QueryCode`, `QueryCodeOKOn`, and `himpl` over any `SessOp → ℕ`
     cap function (shared between `spkOpCap` here and `spkOpCapTight` in `SpkSessOKLib`), plus
     AST node bounds across `liftC` / `dropSamplePtC`.
3. **Concrete budget constants & `SpkFlatInputTy` (§4)**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (sessPrimAnsBudget)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessPrimArgs)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMInstr RAMMacros RAMProgram packBits)
open ReductionDsl (BV256 Comp CostedReduction Env Expr GameCodec Iface Ops PK PtT Sig Ty
  atomicSessionOps atomicSig e2eSessionCodec extractPtPrfBaseIface top2Ren)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod sessPrimImpl sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed WireBij guardQ liftC
  liftE withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bv8_list_len
  encode_option_len_le encode_plain_len encode_prod_len encode_publicKey_len
  sessPrimImpl_shortAnsAt shortAnsAt_sessPrimSigma_iff)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DescBits (one_le_bits)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs regFp wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK fits_mono regC regSt regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time exact_to_loose
  queryPrimOK_gen regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN qSeg3N_length queryTailN)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK)
open Computational.Proofs.WordRAM.DslBitCodecProofs (Ty.lawful_bitCodec atomicSig_lawful)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Native.Des (ndes)
open Computational.Proofs.WordRAM.Native.DesComb (ndesSum ndesSumAlloc ndesSumTime)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono ndes_cost)
open Computational.Proofs.WordRAM.Native.DesFOKN (ndes_desFOKN)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm grpCod_layEnc
  sessPrimAdd_encode_inl sessPrimAdd_encode_inr singleOracleSigma_encode_split spqrCod_adm
  spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (aFramePt layNoNatTag_sLayPt ptBitsOf
  ptBitsOf_spec sLayPt sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_desFOKN_of_fits
  sLayPt_layEnc sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits
  extractPtPrfChalSer extractPtPrfChalSer_bits grpOpDomSer grpOpDomSer_bits layNoNatTag
  lawful_wireBij_domCodec ptDecDomSer ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits regQ_ge13
  samplePtDomSer samplePtDomSer_bits spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat
  symOpDomSer symOpDomSer_bits valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits reSampQC)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt noSamp
  reSampEC sessBaseIface sessBaseReSampFn sessBaseReSampWireBij sessBaseWireBij sessCoinBaseIface
  sessCoinBaseReSampFn sessCoinBaseReSampWireBij sessCoinBaseWireBij withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (spqrChainAddEpochDomSer
  spqrChainAddEpochDomSer_bits)
open Computational.Proofs.WordRAM.Session.SpkCompile (coin_prim_domain extractPtPrfBaseWireBij
  ptPrf_primAdd_domain)
open Computational.Proofs.WordRAM.Session.SpkExtCode (desFOK_of_constZero_desFOKN keep_regSt
  nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (assoc5Val assoc5Val_smQLOfQ
  sessGameCodecCode smQ0 smQ1 smQ23 smQDesCode smQDesLen smQL smQLOfQ smQL_layEnc smQL_noTbl)

namespace Computational.Proofs.WordRAM.Session.SpkSessQuery

/-! ## 1. Sharp `smQDesCode_desOK_sharp` (`186 * |bs|`) and `nativeRC_reSampR_eq` -/

section SharpSmQDes

/-- Value-sensitive `DesFOKN` for `sLayPtDesCode` keeping `regSt`, bounding `alloc + time` on the
actual value `v` rather than worst-case `layK` across unexecuted `.sum` arms. -/
theorem sLayPt_desFOKN_sharp_keepSt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (tD : Nat → Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      Fits w bs.length ∧
      (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t (adm_noTbl t ha))
          (sLayPt_layW w t (adm_noTbl t ha))).alloc v +
        (ndes w (aEnc ℓ Pt) hw (sLayPt ℓ Pt t (adm_noTbl t ha))
          (sLayPt_layW w t (adm_noTbl t ha))).time v + bs.length + w + 16 ≤ tD bs.length)
    (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regSt) t tD In :=
  ndes_desFOKN (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p o hb
    regC regQ regT regX (· = regSt) tD In nwRegs_regC_regQ regX_ne_regHp keep_regSt
    (fun bs v h => by
      obtain ⟨hbs, hfit, ht⟩ := hIn bs v h
      exact ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v,
        valFitsW_of_layNoNatTag _ hno v (hbs ▸ hfit), ht⟩)
    hc

private theorem smQL_layK_eq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    layK (sLayPt ℓ Pt (smQL ℓ Pt) (smQL_noTbl ℓ Pt)) = 1460 := by
  simp [smQL, SpkSessCodec.sumL5, smQ0, smQ1, smQ23, sLayPt, aFramePt,
    Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, layK]

private theorem smQ23_layK_eq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    layK (sLayPt ℓ Pt (smQ23 ℓ Pt) ⟨trivial, trivial⟩) = 184 := by
  simp [smQ23, sLayPt, aFramePt, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, layK]

private theorem smQL_alloc_time_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (q : (SessG ℓ).Domain) :
    let L := sLayPt ℓ Pt (smQL ℓ Pt) (smQL_noTbl ℓ Pt)
    let hL := sLayPt_layW w (smQL ℓ Pt) (smQL_noTbl ℓ Pt)
    let v := smQLOfQ (Pt := Pt) q
    (ndes w (aEnc ℓ Pt) hw L hL).alloc v + (ndes w (aEnc ℓ Pt) hw L hL).time v ≤
      184 * (BitCodec.encode q).length + 24000 * ℓ + 800000 := by
  intro L hL v
  have henc : (layEnc (aEnc ℓ Pt) L v).length = (BitCodec.encode q).length := by rw [smQL_layEnc]
  have hcost := ndes_cost (enc := aEnc ℓ Pt) hw L hL v
  rw [smQL_layK_eq, henc] at hcost
  have hopt : ∀ optR : Option (BitVec 512), (BitCodec.encode optR).length ≤ 513
    | none => by decide
    | some bv => by change (true :: BitCodec.encode bv).length ≤ 513; simp [encode_bitVec_length]
  have h23 : ∀ (k : ℕ) (par : CryptoGames.Party) (ct : Bytes),
      let L23 := sLayPt ℓ Pt (smQ23 ℓ Pt) ⟨trivial, trivial⟩
      let hL23 := sLayPt_layW w (smQ23 ℓ Pt) ⟨trivial, trivial⟩
      let q23 : (smQ23 ℓ Pt).denote := (ReductionDsl.partyToBool par, ct)
      (ndes w (aEnc ℓ Pt) hw L hL).alloc v + (ndes w (aEnc ℓ Pt) hw L hL).time v =
        k * 38 + ((ndes w (aEnc ℓ Pt) hw L23 hL23).alloc q23 +
          (ndes w (aEnc ℓ Pt) hw L23 hL23).time q23) →
      (layEnc (aEnc ℓ Pt) L23 q23).length + k = (BitCodec.encode q).length → k ≤ 3 →
      (ndes w (aEnc ℓ Pt) hw L hL).alloc v + (ndes w (aEnc ℓ Pt) hw L hL).time v ≤
        184 * (BitCodec.encode q).length + 24000 * ℓ + 800000 := by
    intro k par ct L23 hL23 q23 _ _ _
    have hc23 := ndes_cost (enc := aEnc ℓ Pt) hw L23 hL23 q23; rw [smQ23_layK_eq] at hc23; omega
  rcases q with ((((⟨par, m, optR⟩ | ⟨par, m0, m1, optR⟩) | ⟨par, ct⟩) | ⟨par, ct⟩) | par)
  · have hm := vector_bv8_length (n := ℓ) m; have ho := hopt optR
    have hlen : (BitCodec.encode (.inl (.inl (.inl (.inl (par, m, optR)))) :
        (SessG ℓ).Domain)).length ≤ 8 * ℓ + 520 := by
      cases par <;> (change (_ :: _ :: _ :: _ :: _ :: (BitCodec.encode m ++ BitCodec.encode optR)).length ≤ _; simp [hm]; omega)
    omega
  · have hm0 := vector_bv8_length (n := ℓ) m0; have hm1 := vector_bv8_length (n := ℓ) m1
    have ho := hopt optR
    have hlen : (BitCodec.encode (.inl (.inl (.inl (.inr (par, m0, m1, optR)))) :
        (SessG ℓ).Domain)).length ≤ 16 * ℓ + 520 := by
      cases par <;> (change (_ :: _ :: _ :: _ :: _ ::
        (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode optR))).length ≤ _; simp [hm0, hm1]; omega)
    omega
  · refine h23 3 par ct
      (by dsimp only [L, v, smQLOfQ, smQL, SpkSessCodec.sumL5, sLayPt, ndes, ndesSum, ndesSumAlloc, ndesSumTime]; omega)
      (by rw [sLayPt_layEnc (smQ23 ℓ Pt) ⟨trivial, trivial⟩]; cases par <;>
        (change (_ :: BitCodec.encode ct).length + 3 = (_ :: _ :: _ :: _ :: BitCodec.encode ct).length; simp only [List.length_cons]))
      (by omega)
  · refine h23 2 par ct
      (by dsimp only [L, v, smQLOfQ, smQL, SpkSessCodec.sumL5, sLayPt, ndes, ndesSum, ndesSumAlloc, ndesSumTime]; omega)
      (by rw [sLayPt_layEnc (smQ23 ℓ Pt) ⟨trivial, trivial⟩]; cases par <;>
        (change (_ :: BitCodec.encode ct).length + 2 = (_ :: _ :: _ :: BitCodec.encode ct).length; simp only [List.length_cons]))
      (by omega)
  · have hlen : (BitCodec.encode (.inr par : (SessG ℓ).Domain)).length = 2 := by cases par <;> rfl
    rw [hlen] at hcost ⊢; omega

/-- **Sharp `DesOK` for `smQDesCode`**: charges `186 * bs.length + 25000 * ℓ + w + 850000`
(`186 * n` on `Deliver`/`Inject` rather than `1461 * n`). -/
theorem smQDesCode_desOK_sharp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw0 : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : Nat) (In : List Bool → (e2eSessionCodec ℓ Pt).Q.denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ q : (SessG ℓ).Domain,
      bs = BitCodec.encode q ∧
      vR = (e2eSessionCodec ℓ Pt).qenc q ∧
      Fits w bs.length ∧
      186 * bs.length + 25000 * ℓ + w + 850000 ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (smQDesCode ℓ Pt w hw0 o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o (smQDesLen ℓ Pt w hw0) HB T
      (e2eSessionCodec ℓ Pt).Q In := by
  set lD := sLayPtDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (smQL ℓ Pt) (smQL_noTbl ℓ Pt)
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc (rfl : Compile.Codec.desPrologue.length = 3)
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + Compile.Codec.desPrologue.length + ([RAMInstr.const regQ 0]).length = o + 4 by
    simp [Compile.Codec.desPrologue]] at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2
    (sLayPtDesCode_length w hw0 (smQL ℓ Pt) (smQL_noTbl ℓ Pt) (o + 4))
  obtain ⟨ha1, ha23⟩ := blockAt_app haAll (SpkSessCodec.assocSumCode_length _)
  obtain ⟨ha2, ha3⟩ := blockAt_app ha23 (SpkSessCodec.assocSumCode_length _)
  let tSharp : Nat → Nat := fun m => 185 * m + 24000 * ℓ + w + 800020
  let In0 : List Bool → (smQL ℓ Pt).denote → Prop := fun bs v =>
    ∃ q : (SessG ℓ).Domain,
      bs = BitCodec.encode q ∧ v = smQLOfQ (Pt := Pt) q ∧ Fits w bs.length
  have hFOKN := sLayPt_desFOKN_sharp_keepSt (spec := spec) hw0 hPt (smQL ℓ Pt) rfl rfl M p
    (o + 4) HB tSharp In0
    (fun bs v ⟨q, hbs, hv, hfit⟩ => by
      subst hv; have := smQL_alloc_time_le (Pt := Pt) hw0 q
      refine ⟨hbs.trans (smQL_layEnc q).symm, hfit, ?_⟩
      dsimp only [tSharp]; rw [hbs]; omega)
    hdes
  have hF0 := desFOK_of_constZero_desFOKN hw0
    (by simpa [Compile.Codec.desPrologue] using h0) hFOKN (by decide)
  let In1 : List Bool → _ → Prop := fun bs v1 =>
    ∃ v0, In0 bs v0 ∧ SpkSessCodec.assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 =>
    ∃ v1, In1 bs v1 ∧ SpkSessCodec.assocSumVal v1 = v2
  have hF1 := SpkSessCodec.desFOK_assocSum (spec := spec) hw0 (In' := In1) hF0
    (by rw [show o + 3 + (1 + lD) = o + 4 + lD by omega]; exact ha1) (fun _ _ h => h)
  have hF2 := SpkSessCodec.desFOK_assocSum (spec := spec) hw0 (In' := In2) hF1
    (by rw [show o + 3 + (1 + lD + 26) = o + 4 + lD + 26 by omega]; exact ha2) (fun _ _ h => h)
  have hF3 := SpkSessCodec.desFOK_assocSum (spec := spec) hw0 (In' := In) hF2
    (by rw [show o + 3 + (1 + lD + 26 + 26) = o + 4 + lD + 26 + 26 by omega]; exact ha3)
    (fun bs vR hvR => by
      obtain ⟨q, hbs, rfl, hfit, -⟩ := hIn bs vR hvR
      refine ⟨SpkSessCodec.assocSumVal (SpkSessCodec.assocSumVal (smQLOfQ q)),
        ⟨SpkSessCodec.assocSumVal (smQLOfQ q), ⟨smQLOfQ q, ⟨q, hbs, rfl, hfit⟩, rfl⟩, rfl⟩, ?_⟩
      rw [show ∀ x : (smQL ℓ Pt).denote,
          SpkSessCodec.assocSumVal (SpkSessCodec.assocSumVal (SpkSessCodec.assocSumVal x)) =
            assoc5Val x from fun x => by rcases x with (((_ | _) | _) | _) | _ <;> rfl,
        assoc5Val_smQLOfQ])
  have hDOK := Compile.Codec.DesFOK.toDesOK
    (tD := fun m => ((1 + tSharp m) + 26 + 26) + 26) (T := T - 3) hpro hF3 rfl
    (fun bs vR hvR => by
      obtain ⟨_, -, -, -, hT⟩ := hIn bs vR hvR
      refine Nat.le_sub_of_add_le ?_; dsimp only [tSharp]; linarith)
  rw [show 3 + (1 + lD + 26 + 26 + 26) = smQDesLen ℓ Pt w hw0 by dsimp only [smQDesLen, lD]; ring,
    show 3 + (T - 3) = T by exact Nat.add_sub_of_le hT3] at hDOK
  exact hDOK

theorem compReq_reSampC {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O J Γ t) :
    compReq E (reSampEC f EC) (reSampC f cm) = compReq E EC cm := by
  induction cm <;> simp only [reSampC, compReq, *] <;> rfl

theorem compLen_reSampC {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} (f : SampFn J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O J Γ t) :
    compLen E (reSampEC f EC) (reSampC f cm) = compLen E EC cm := by
  show compileComp.compLen E (reSampEC f EC) (reSampC f cm) = compileComp.compLen E EC cm
  induction cm <;> simp only [reSampC, compileComp.compLen, *] <;> rfl

/-- `reSampEC` + `reSampR` preserves `nativeRC` identically for every reduction `R`. -/
theorem nativeRC_reSampR_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (f : SampFn J) (E : ExtCode O) (EC : ExtCodeC O J)
    (R : CostedReduction O J G Cd rIn aIn aOut out) (cc : CodecCode S)
    (FB HB dst xI xS xF : Nat) :
    nativeRC E (reSampEC f EC) (reSampR f R) cc FB HB dst xI xS xF =
      nativeRC E EC R cc FB HB dst xI xS xF := by
  simp only [nativeRC, reSampR, compReq_reSampC, compLen_reSampC]

end SharpSmQDes

/-! ## 2. Sharp Answer-Cap `nativeQueryPrimOKNPt_cap` -/

section SharpQueryPrim

open Classical in
/-- Tag-local `PrimOKC` with sharp `tD cap` deserialization budget (`0 * |encode q|` inside `tD`)
and local guard equivalence `∀ x y, A g x y ↔ A₀ g x y`. -/
theorem queryPrimOKN_cap {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} (hw : 0 < w) (g : I.Tag) (cap : ℕ)
    (hAg : ∀ x y, A g x y ↔ A₀ g x y)
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      Compile.Codec.SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS
        (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w M A₀ p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ cap ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD cap + 12) := by
  refine queryPrimOK_gen (O := O) hw g hlS hlG hlD qSeg3N_length
    (hS := tS) (tS := tS) (L := L) (tD_cap := fun _ => tD cap)
    (Qtime := fun x => 1 + tS x + L x + (tG (L x) + 4 + tD cap + 3))
    (Y := fun x => 2 * tS x + L x + tG (L x) + tD cap + 12)
    hKS2 hS (exact_to_loose hw g hOut hdec)
    (fun p o hblk x y => by simpa only [hAg x y] using hG₀ p o hblk g x y)
    (fun p o hb dst x a hBG hB3 hBD hB4 ha _ => by
      obtain ⟨bs, hIn, hbs, hsp⟩ := hsplitN x a ha
      obtain ⟨gK, hK⟩ := queryTailN hw g x a ((hAg x a).mp ha) (hG₀ p _ hBG) hB3 hKD
        (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
      have := hmG (hL x a ha); have := hmD hbs
      exact ⟨gK, tD bs.length, this, hK.mono (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩)
    hL (fun _ => by omega) (fun _ _ => by omega)
    (fun x a _ ha => by
      have := packBits_length_le hw (Compile.QueryG.aEnc I g x a)
      have : (Compile.QueryG.aEnc I g x a).length ≤ L x := hL x a ha; omega)
    (fun _ _ => by omega) (fun _ => by omega)

/-- Point-width-polymorphic `PrimOKC` with per-tag `capf : I.Tag → ℕ` and sharp `ndesTD … (capf g)`. -/
theorem nativeQueryPrimOKNPt_cap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ιT : Type} {T : OracleSpec ιT}
    {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} (hw : 0 < w)
    (capf : I.Tag → ℕ) (g : I.Tag) (hcap : Fits w (capf g))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hadm : ∀ g' : I.Tag, adm ℓ Pt (I.cod g') = true)
    (hno : layNoNatTag (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) = true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g) [])
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : I.Tag, (I.dom g'').denote) ++
          layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y) :
    PrimOKC (O := O) w M (aEnc ℓ Pt)
      (fun g' _ y =>
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤
          capf g')
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capf g))
        (sLayPtDesCode w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g))) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)) + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capf g
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w (capf g) + 12) :=
  queryPrimOKN_cap (O := O)
    (A := fun g' _ y => (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl _ (hadm g'))) y).length ≤ capf g')
    (A₀ := fun g' _ y => (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl _ (hadm g'))) y).length ≤ capf g)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v =>
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g) (adm_noTbl _ (hadm g))) v ∧ Fits w bs.length)
    hw g (capf g) (fun _ _ => Iff.rfl)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length (capf g))
    (sLayPtDesCode_length w hw (I.cod g) (adm_noTbl _ (hadm g)))
    serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw regQ_ge13 S0 M p o hb regX hblk)
    (fun _ _ x ⟨hws, hn⟩ => by rw [hbits x] at hws hn; exact ⟨hws, hn⟩)
    hdec
    (fun _ _ hblk =>
      lenGuardOK
        (fun g' _ y => (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl _ (hadm g'))) y).length)
        (fun _ _ _ => Iff.rfl)
        (fun g' x y => by rw [hsplit g' x y, List.length_append])
        hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
    (fun p o hb hblk => sLayPt_desFOKN_of_fits hw hPt (I.cod g) (hadm g) hno M p o hb hblk)
    (fun x y hy => ⟨_, ⟨rfl, fits_mono hy hcap⟩, hy, hsplit g x y⟩)
    (fun x y hy => by rw [hsplit g x y, List.length_append]; exact Nat.add_le_add_left hy _)
    (fun _ _ _ => le_rfl)
    (ndesTD_mono (sLayPt ℓ Pt (I.cod g) (adm_noTbl _ (hadm g))) w)

end SharpQueryPrim

/-! ## 3. Per-Tag Caps, Parametric All-Tag `QueryCode`s, `GsuppFiniteAll`, AST Nodes, and `himpl` -/

section AllTagQueryCodes

set_option quotPrecheck false in
set_option hygiene false in
local notation "SOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
set_option quotPrecheck false in
set_option hygiene false in
local notation "BaseIf" =>
  sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
set_option quotPrecheck false in
set_option hygiene false in
local notation "CoinIf" => sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
set_option quotPrecheck false in
set_option hygiene false in
local notation "BaseWB" =>
  sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
    (extractPtPrfBaseWireBij ℓ Pt)
set_option quotPrecheck false in
set_option hygiene false in
local notation "CoinWB" => sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam

/-- Per-`SessOp` encoded-answer bit cap (`spkOpCap`). -/
@[expose] def spkOpCap (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcEnc => 32 * ℓ + 2 ^ 20
  | .sym .aes256CbcDec => 64 * ℓ + 2 ^ 26
  | .sym .signalMsgEncode => 64 * ℓ + 2 ^ 26
  | .grp .ptEncBytes => 2 ^ 18
  | .spqr .spqrBraidSend => 2 ^ 21
  | .spqr _ => 2 ^ 24
  | _ => 2048

theorem spkOpCap_le (ℓ : ℕ) (o : SessOp) : spkOpCap ℓ o ≤ 64 * ℓ + 2 ^ 26 := by
  rcases o with o | o | o | _ | _ | _ | _ <;> (try cases o) <;> dsimp only [spkOpCap] <;> omega

section CapDefs
variable (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Generic per-tag cap on `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
abbrev sessBasePtPrfCapOf (opCap : SessOp → ℕ) (chalCap : ℕ) : (BaseIf).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
  | .inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ => opCap .ptEnc
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => opCap (.sym o)
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => opCap (.grp o)
  | .inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ => opCap .ptDec
  | .inl ⟨.inl (.inr (.inr o)), _⟩ => opCap (.curve o)
  | .inl ⟨.inr o, _⟩ => opCap (.spqr o)
  | .inr (.inl _) => 2048
  | .inr (.inr _) => chalCap

/-- Generic per-tag cap on `sessCoinBaseIface`. -/
abbrev sessCoinBaseCapOf (opCap : SessOp → ℕ) : (CoinIf).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
  | .inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ => opCap .ptEnc
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => opCap (.sym o)
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => opCap (.grp o)
  | .inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ => opCap .ptDec
  | .inl ⟨.inl (.inr (.inr o)), _⟩ => opCap (.curve o)
  | .inl ⟨.inr o, _⟩ => opCap (.spqr o)
  | .inr (.inl _) => 2048
  | .inr (.inr g₀) => nomatch g₀

end CapDefs

section CapLe
variable {ℓ B : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem sessBasePtPrfCapOf_le {opCap : SessOp → ℕ} {chalCap : ℕ} (hOp : ∀ o, opCap o ≤ B)
    (h2048 : 2048 ≤ B) (hChal : chalCap ≤ B) (g : (BaseIf).Tag) :
    sessBasePtPrfCapOf ℓ opCap chalCap g ≤ B := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (_ | _)
  · exact nomatch h
  all_goals first | exact hOp _ | exact h2048 | exact hChal

theorem sessCoinBaseCapOf_le {opCap : SessOp → ℕ} (hOp : ∀ o, opCap o ≤ B) (h2048 : 2048 ≤ B)
    (g : (CoinIf).Tag) : sessCoinBaseCapOf ℓ opCap g ≤ B := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (_ | g₀)
  · exact nomatch h
  all_goals first | exact hOp _ | exact h2048 | exact nomatch g₀

end CapLe

section CapInst
variable (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Per-tag answer cap on `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
@[expose] def sessBasePtPrfCap : (BaseIf).Tag → ℕ :=
  sessBasePtPrfCapOf ℓ (spkOpCap ℓ) (2 ^ 18)

/-- Per-tag answer cap on `sessCoinBaseIface`. -/
@[expose] def sessCoinBaseCap : (CoinIf).Tag → ℕ :=
  sessCoinBaseCapOf ℓ (spkOpCap ℓ)

theorem sessBasePtPrfCap_le (g : (BaseIf).Tag) : sessBasePtPrfCap ℓ g ≤ 64 * ℓ + 2 ^ 26 :=
  sessBasePtPrfCapOf_le (spkOpCap_le ℓ) (by omega) (by omega) g

theorem sessCoinBaseCap_le (g : (CoinIf).Tag) : sessCoinBaseCap ℓ g ≤ 64 * ℓ + 2 ^ 26 :=
  sessCoinBaseCapOf_le (spkOpCap_le ℓ) (by omega) g

end CapInst

section AdmDefs
variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

theorem sessBasePtPrf_adm (g : (BaseIf).Tag) : adm ℓ Pt ((BaseIf).cod g) = true := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
  · exact nomatch h
  all_goals first | rfl | exact symCod_adm o | exact grpCod_adm o | exact spqrCod_adm o |
    (rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | rfl)

theorem sessCoinBase_adm (g : (CoinIf).Tag) : adm ℓ Pt ((CoinIf).cod g) = true := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
  · exact nomatch h
  all_goals first | rfl | exact symCod_adm o | exact grpCod_adm o | exact spqrCod_adm o |
    (rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | rfl) | exact nomatch g₀

end AdmDefs

/-- Build a single-tag `QueryCode` tuple with sharp `ndesTD … cap` (`0 * |encode q|` inside `tD`). -/
@[expose] def mkCapTagEntry {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + T)} (B : WireBij T J)
    (w : ℕ) (hw0 : 0 < w) {g : J.Tag} (cap : ℕ)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (J.dom g) []) (hcod : (J.cod g).NoTbl) :
    Gen × ℕ × ℕ × ((J.dom g).denote → ℕ) :=
  (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
      (sLayPtDesCode w hw0 (J.cod g) hcod) (5 + S0.len + 5) 5,
   (5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (J.cod g) hcod + 12,
   1,
   fun x =>
     let Lx := (BitCodec.encode (B.toQ g x)).length + cap
     2 * (5 + S0.time x + 5) + Lx + 4 +
       ndesTD (sLayPt ℓ Pt (J.cod g) hcod) w cap + 12)

/-- Shared operator-tag (`Sum.inl`) `QueryCode` entry dispatch over `sessTbl`. -/
abbrev sessPrimOpQEntry {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₀ ιT : Type} {T₀ : OracleSpec ι₀} {T : OracleSpec ιT} [BitCodec T.Domain]
    {I₀ : Iface (atomicSig ℓ Pt) T₀} {Emb : TEmbed T₀ (unifSpec + T)}
    {emb : TEmbed (sessPrimSpec ℓ Pt) (unifSpec + T)} {stbl : SampQTbl I₀ (unifSpec + T)}
    (B : WireBij T (withBaseSmp (withOpQ I₀ Emb (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) stbl)))
    (w : ℕ) (hw0 : 0 < w) (pfx : List Bool) (opCap : SessOp → ℕ) :
    (g : { o : (SOps).Op // (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true }) →
    Gen × ℕ × ℕ ×
      (((withBaseSmp (withOpQ I₀ Emb (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) stbl)).dom
        (Sum.inl g)).denote → ℕ)
  | ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
  | ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ =>
      mkCapTagEntry B w hw0 (opCap .ptEnc) (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx) trivial
  | ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ =>
      mkCapTagEntry B w hw0 (opCap (.sym o))
        (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o) (adm_noTbl _ (symCod_adm o))
  | ⟨.inl (.inl (.inr o)), _⟩ =>
      mkCapTagEntry B w hw0 (opCap (.grp o))
        (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o) (adm_noTbl _ (grpCod_adm o))
  | ⟨.inl (.inr (.inl .ptDecPk)), _⟩ =>
      mkCapTagEntry B w hw0 (opCap .ptDec) (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx) trivial
  | ⟨.inl (.inr (.inr .decEncCheck)), _⟩ =>
      mkCapTagEntry B w hw0 (opCap (.curve .decEncCheck))
        (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx .decEncCheck) trivial
  | ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩ =>
      mkCapTagEntry B w hw0 (opCap (.curve .checkRatchetKeyOnCurve))
        (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx .checkRatchetKeyOnCurve) trivial
  | ⟨.inr o, _⟩ =>
      if ho : spqrOpFlat o = true then
        mkCapTagEntry B w hw0 (opCap (.spqr o))
          (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o ho) (adm_noTbl _ (spqrCod_adm o))
      else
        match o, ho with
        | .spqrChainAddEpoch, _ =>
            mkCapTagEntry B w hw0 (opCap (.spqr .spqrChainAddEpoch))
              (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx)
              (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))

section ExplicitSessionDefs
variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- Per-tag `AnsPred` on `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
@[expose] def sessBasePtPrfAnsPred : AnsPred BaseIf :=
  fun g _ y =>
    (layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt _ (adm_noTbl _ (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))) y).length ≤
      sessBasePtPrfCap ℓ g

/-- Per-tag `AnsPred` on `sessCoinBaseIface`. -/
@[expose] def sessCoinBaseAnsPred : AnsPred CoinIf :=
  fun g _ y =>
    (layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt _ (adm_noTbl _ (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))) y).length ≤
      sessCoinBaseCap ℓ g

theorem sessBasePtPrf_ans_layEnc (g' : (BaseIf).Tag) (x : ((BaseIf).dom g').denote)
    (y : ((BaseIf).cod g').denote) (hno : ((BaseIf).cod g').NoTbl) :
    primAddAnsBits ((BaseWB).toQ g' x) ((BaseWB).ansFwd g' x y) =
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((BaseIf).cod g') hno) y := by
  rcases g' with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
  · exact nomatch h
  all_goals first | exact (sLay_layEnc _ hno y).symm |
    exact (symCod_layEnc o hno y).symm | exact (grpCod_layEnc o hno y).symm |
    exact (spqrCod_layEnc o hno y).symm |
    (rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | exact (sLay_layEnc PtT hno y).symm)

theorem sessBasePtPrf_pair_split (w : ℕ) (hw0 : 0 < w) :
    let B := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := B.domCodec
    letI := B.pairCodec
    let J_rs := reSampI BaseIf (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0)
    ∀ (g' : J_rs.Tag) (x : (J_rs.dom g').denote) (y : (J_rs.cod g').denote),
      BitCodec.encode (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : J_rs.Tag, (J_rs.dom g'').denote),
          (wireSpec J_rs).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : J_rs.Tag, (J_rs.dom g'').denote) ++
          layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_rs.cod g')
            (adm_noTbl (J_rs.cod g') (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g'))) y := by
  intro B; let _ := B.domCodec; let _ := B.pairCodec; intro J_rs g' x y
  rw [sLayPt_layEnc_eq_sLay]
  have hsp : ∀ (q : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)
      (a : (sessPrimSpec ℓ Pt + PtPrfG Pt).Range q),
      BitCodec.encode (⟨q, a⟩ :
          Σ q : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain,
            (sessPrimSpec ℓ Pt + PtPrfG Pt).Range q) =
        BitCodec.encode q ++ primAddAnsBits q a := by
    rintro (p | wq) a
    · exact sessPrimAdd_encode_inl p a
    · exact sessPrimAdd_encode_inr (W := PtPrfG Pt) wq a _
        (singleOracleSigma_encode_split (Q := Pt) (R := BitVec 256) wq a)
  change BitCodec.encode (⟨B.toQ g' x, B.ansFwd g' x y⟩ :
      Σ q : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain,
        (sessPrimSpec ℓ Pt + PtPrfG Pt).Range q) = BitCodec.encode (B.toQ g' x) ++ _
  rw [hsp]
  exact congrArg (BitCodec.encode (B.toQ g' x) ++ ·)
    (sessBasePtPrf_ans_layEnc ℓ Pt C K Dh encPt encT decT lam g' x y _)

theorem sessCoinBase_ans_layEnc (g' : (CoinIf).Tag) (x : ((CoinIf).dom g').denote)
    (y : ((CoinIf).cod g').denote) (hno : ((CoinIf).cod g').NoTbl) :
    (instBitCodecSessCod ℓ Pt ((CoinWB).toQ g' x).1).encode ((CoinWB).ansFwd g' x y) =
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((CoinIf).cod g') hno) y := by
  rcases g' with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
  · exact nomatch h
  all_goals first | exact (sLay_layEnc _ hno y).symm |
    exact (symCod_layEnc o hno y).symm | exact (grpCod_layEnc o hno y).symm |
    exact (spqrCod_layEnc o hno y).symm |
    (rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | exact (sLay_layEnc PtT hno y).symm) |
    exact nomatch g₀

theorem sessCoinBase_pair_split (w : ℕ) (hw0 : 0 < w) :
    let B := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := B.domCodec
    letI := B.pairCodec
    let J_rs := reSampI CoinIf (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0)
    ∀ (g' : J_rs.Tag) (x : (J_rs.dom g').denote) (y : (J_rs.cod g').denote),
      BitCodec.encode (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : J_rs.Tag, (J_rs.dom g'').denote),
          (wireSpec J_rs).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : J_rs.Tag, (J_rs.dom g'').denote) ++
          layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_rs.cod g')
            (adm_noTbl (J_rs.cod g') (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g'))) y := by
  intro B; let _ := B.domCodec; let _ := B.pairCodec; intro J_rs g' x y
  rw [sLayPt_layEnc_eq_sLay]
  change BitCodec.encode (B.toQ g' x) ++
      (instBitCodecSessCod ℓ Pt (B.toQ g' x).1).encode (B.ansFwd g' x y) =
    BitCodec.encode (B.toQ g' x) ++ _
  exact congrArg (BitCodec.encode (B.toQ g' x) ++ ·)
    (sessCoinBase_ans_layEnc ℓ Pt C K Dh encPt encT decT lam g' x y _)

/-- Macro expanding to the exact `QueryCode` body expected by downstream `dsimp only [...]` callers. -/
scoped macro "mkSessQC" ℓ:term:arg Pt:term:arg I:term:arg B:term:arg w:term:arg hw0:term:arg
    pfx:term:arg opCap:term:arg chalPat:term:arg chalFn:term:arg : term =>
  `(let B := $B
    let entry : (g : ($I).Tag) → _ × ℕ × ℕ × ((($I).dom g).denote → ℕ)
      | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
      | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ =>
          mkCapTagEntry B $w $hw0 ($opCap .ptEnc) (ptEncDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pfx) trivial
      | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ =>
          mkCapTagEntry B $w $hw0 ($opCap (.sym o)) (symOpDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pfx o) (adm_noTbl _ (symCod_adm o))
      | Sum.inl ⟨.inl (.inl (.inr o)), _⟩ =>
          mkCapTagEntry B $w $hw0 ($opCap (.grp o)) (grpOpDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pfx o) (adm_noTbl _ (grpCod_adm o))
      | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ =>
          mkCapTagEntry B $w $hw0 ($opCap .ptDec) (ptDecDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pfx) trivial
      | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩ =>
          mkCapTagEntry B $w $hw0 ($opCap (.curve .decEncCheck)) (curveOpDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pfx .decEncCheck) trivial
      | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩ =>
          mkCapTagEntry B $w $hw0 ($opCap (.curve .checkRatchetKeyOnCurve)) (curveOpDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pfx .checkRatchetKeyOnCurve) trivial
      | Sum.inl ⟨.inr o, _⟩ =>
          if ho : spqrOpFlat o = true then
            mkCapTagEntry B $w $hw0 ($opCap (.spqr o)) (spqrFlatOpDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pfx o ho) (adm_noTbl _ (spqrCod_adm o))
          else
            match o, ho with
            | .spqrChainAddEpoch, _ =>
                mkCapTagEntry B $w $hw0 ($opCap (.spqr .spqrChainAddEpoch)) (spqrChainAddEpochDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pfx) (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))
      | Sum.inr (Sum.inl ⟨.base .pt, _⟩) =>
          mkCapTagEntry B $w $hw0 2048 (samplePtDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pfx) trivial
      | Sum.inr (Sum.inl ⟨.bool, h⟩) | Sum.inr (Sum.inl ⟨.index _, h⟩)
      | Sum.inr (Sum.inl ⟨.base .bv128, h⟩) | Sum.inr (Sum.inl ⟨.base .bv256, h⟩)
      | Sum.inr (Sum.inl ⟨.base .bv512, h⟩) => nomatch h
      | Sum.inr (Sum.inr $chalPat) => $chalFn B $chalPat
    { gQ := fun g => (entry g).1, lQ := fun g => (entry g).2.1, rQ := fun g => (entry g).2.2.1, XQ := fun g => (entry g).2.2.2 })

/-- Parametric all-tag `QueryCode` on `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
abbrev sessBasePtPrfQCOf (w : ℕ) (hw0 : 0 < w) (opCap : SessOp → ℕ) (chalCap : ℕ) :
    QueryCode BaseIf :=
  mkSessQC ℓ Pt BaseIf BaseWB w hw0 [false] opCap ()
    (fun (B : WireBij _ BaseIf) (_ : Unit) =>
      mkCapTagEntry B w hw0 (g := Sum.inr (Sum.inr ())) chalCap
        (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]) trivial)

/-- Parametric all-tag `QueryCode` on `sessCoinBaseIface`. -/
abbrev sessCoinBaseQCOf (w : ℕ) (hw0 : 0 < w) (opCap : SessOp → ℕ) : QueryCode CoinIf :=
  mkSessQC ℓ Pt CoinIf CoinWB w hw0 [] opCap g₀ (fun _ g₀ => nomatch g₀)

/-- Complete all-tag `QueryCode` for `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)` with sharp
per-tag answer caps `sessBasePtPrfCap ℓ`. -/
@[expose] def sessBasePtPrfQueryCode (w : ℕ) (hw0 : 0 < w) : QueryCode BaseIf :=
  mkSessQC ℓ Pt BaseIf BaseWB w hw0 [false] (spkOpCap ℓ) ()
    (fun (B : WireBij _ BaseIf) (_ : Unit) =>
      mkCapTagEntry B w hw0 (g := Sum.inr (Sum.inr ())) (2 ^ 18)
        (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]) trivial)

/-- Complete all-tag `QueryCode` for `sessCoinBaseIface` with sharp per-tag answer caps
`sessCoinBaseCap ℓ` (using `pre := []` on `sessPrimSpec ℓ Pt`). -/
@[expose] def sessCoinBaseQueryCode (w : ℕ) (hw0 : 0 < w) : QueryCode CoinIf :=
  mkSessQC ℓ Pt CoinIf CoinWB w hw0 [] (spkOpCap ℓ) g₀ (fun _ g₀ => nomatch g₀)

end ExplicitSessionDefs

set_option quotPrecheck false in
set_option hygiene false in
local notation "PrimIf" =>
  withBaseSmp (withOpQ I₀ Emb (sessTbl ℓ Pt emb C K Dh encPt encT decT lam) stbl)
set_option quotPrecheck false in
set_option hygiene false in
local notation "PrimOpTag" =>
  { o : (SOps).Op // (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true }

private theorem sessPrimOpQCOf_ok_core {ℓ w Bmul : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros)
    {ι₀ ιT : Type} {T₀ : OracleSpec ι₀} {T : OracleSpec ιT} [BitCodec T.Domain]
    {I₀ : Iface (atomicSig ℓ Pt) T₀} {Emb : TEmbed T₀ (unifSpec + T)}
    {emb : TEmbed (sessPrimSpec ℓ Pt) (unifSpec + T)} {stbl : SampQTbl I₀ (unifSpec + T)}
    (B : WireBij T PrimIf) (f : SampFn PrimIf) (pfx : List Bool) (opCap : SessOp → ℕ)
    (capf : (reSampI PrimIf f).Tag → ℕ)
    (hadm : ∀ g, adm ℓ Pt ((reSampI PrimIf f).cod g) = true)
    (hcapLe : ∀ g, capf g ≤ 64 * ℓ + 2 ^ 26)
    (hcapOp : ∀ g : PrimOpTag,
      match g with
      | ⟨.inl (.inl (.inl (.inl _))), h⟩ => False.elim (nomatch h)
      | ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ => capf (Sum.inl g) = opCap .ptEnc
      | ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => capf (Sum.inl g) = opCap (.sym o)
      | ⟨.inl (.inl (.inr o)), _⟩ => capf (Sum.inl g) = opCap (.grp o)
      | ⟨.inl (.inr (.inl .ptDecPk)), _⟩ => capf (Sum.inl g) = opCap .ptDec
      | ⟨.inl (.inr (.inr o)), _⟩ => capf (Sum.inl g) = opCap (.curve o)
      | ⟨.inr o, _⟩ => capf (Sum.inl g) = opCap (.spqr o))
    [BitCodec (Σ g : (reSampI PrimIf f).Tag, ((reSampI PrimIf f).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (reSampI PrimIf f).Tag, ((reSampI PrimIf f).dom g).denote),
      (wireSpec (reSampI PrimIf f)).Range q)]
    (hdec : ∀ g x, BitCodec.decode
      (α := Σ g' : (reSampI PrimIf f).Tag, ((reSampI PrimIf f).dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : (reSampI PrimIf f).Tag, ((reSampI PrimIf f).dom g').denote)) =
      some (⟨g, x⟩, []))
    (hsplit : ∀ g' x y,
      BitCodec.encode (⟨⟨g', x⟩, y⟩ :
        Σ q : (Σ g'' : (reSampI PrimIf f).Tag, ((reSampI PrimIf f).dom g'').denote),
          (wireSpec (reSampI PrimIf f)).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : (reSampI PrimIf f).Tag, ((reSampI PrimIf f).dom g'').denote) ++
          layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt _ (adm_noTbl _ (hadm g'))) y)
    (hToQ : ∀ g x, BitCodec.encode (⟨Sum.inl g, x⟩ :
        Σ g' : (reSampI PrimIf f).Tag, ((reSampI PrimIf f).dom g').denote) =
      BitCodec.encode (B.toQ (Sum.inl g) x))
    (hBitsEq : ∀ g : PrimOpTag,
      match g with
      | ⟨.inl (.inl (.inl (.inl _))), h⟩ => False.elim (nomatch h)
      | ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩ =>
          ∀ x, (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx).bits x = BitCodec.encode (B.toQ (Sum.inl ⟨_, h⟩) x)
      | ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩ =>
          ∀ x, (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o).bits x = BitCodec.encode (B.toQ (Sum.inl ⟨_, h⟩) x)
      | ⟨.inl (.inl (.inr o)), h⟩ =>
          ∀ x, (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o).bits x = BitCodec.encode (B.toQ (Sum.inl ⟨_, h⟩) x)
      | ⟨.inl (.inr (.inl .ptDecPk)), h⟩ =>
          ∀ x, (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx).bits x = BitCodec.encode (B.toQ (Sum.inl ⟨_, h⟩) x)
      | ⟨.inl (.inr (.inr .decEncCheck)), h⟩ =>
          ∀ x, (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx .decEncCheck).bits x = BitCodec.encode (B.toQ (Sum.inl ⟨_, h⟩) x)
      | ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩ =>
          ∀ x, (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx .checkRatchetKeyOnCurve).bits x = BitCodec.encode (B.toQ (Sum.inl ⟨_, h⟩) x)
      | ⟨.inr o, h⟩ =>
          (∀ ho : spqrOpFlat o = true, ∀ x, (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o ho).bits x = BitCodec.encode (B.toQ (Sum.inl ⟨_, h⟩) x)) ∧
          (∀ ho : o = .spqrChainAddEpoch, ∀ x, (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx).bits x = BitCodec.encode (B.toQ (Sum.inl ⟨_, ho ▸ h⟩) x)))
    (QC : QueryCode PrimIf)
    (hQC : ∀ g : PrimOpTag,
      QC.gQ (Sum.inl g) = (sessPrimOpQEntry B w hw0 pfx opCap g).1 ∧
      QC.lQ (Sum.inl g) = (sessPrimOpQEntry B w hw0 pfx opCap g).2.1 ∧
      QC.rQ (Sum.inl g) = (sessPrimOpQEntry B w hw0 pfx opCap g).2.2.1 ∧
      QC.XQ (Sum.inl g) = (sessPrimOpQEntry B w hw0 pfx opCap g).2.2.2)
    (g : PrimOpTag) :
    let J_rs := reSampI PrimIf f
    PrimOKC (O := SOps) (I := J_rs) w M (aEnc ℓ Pt)
      (fun g' _ y => (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt _ (adm_noTbl _ (hadm g'))) y).length ≤ capf g')
      (QC.gQ (Sum.inl g)) (QC.lQ (Sum.inl g)) (QC.rQ (Sum.inl g))
      (fun _ => Comp.query (I := J_rs) (Sum.inl g) (.var .zero))
      (fun x => Bmul * J_rs.qCost (Sum.inl g) + QC.XQ (Sum.inl g) x) := by
  intro J_rs
  obtain ⟨hgQ, hlQ, hrQ, hXQ⟩ := hQC g
  rw [hgQ, hlQ, hrQ, hXQ]
  have htag : ∀ (g' : PrimOpTag)
      (hno : layNoNatTag (sLayPt ℓ Pt (J_rs.cod (Sum.inl g')) (adm_noTbl _ (hadm (Sum.inl g')))) = true)
      (S0 : NSerI w (aEnc ℓ Pt) regQ (J_rs.dom (Sum.inl g')) [])
      (hbits : ∀ x, S0.bits x = BitCodec.encode (B.toQ (Sum.inl g') x))
      (c0 : ℕ) (hc : capf (Sum.inl g') = c0),
      let e := mkCapTagEntry B w hw0 (g := Sum.inl g') c0 S0 (adm_noTbl _ (hadm (Sum.inl g')))
      PrimOKC (O := SOps) (I := J_rs) w M (aEnc ℓ Pt)
        (fun g'' _ y => (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt _ (adm_noTbl _ (hadm g''))) y).length ≤ capf g'')
        e.1 e.2.1 e.2.2.1 (fun _ => Comp.query (I := J_rs) (Sum.inl g') (.var .zero))
        (fun x => Bmul * J_rs.qCost (Sum.inl g') + e.2.2.2 x) := fun g' hno S0 hbits c0 hc => by
    subst hc
    exact PrimOKC.mono_time (M := M)
      (nativeQueryPrimOKNPt_cap (O := SOps) (I := J_rs) (M := M) hw0 capf (Sum.inl g')
        (fits_mono (hcapLe (Sum.inl g')) hcap) hPt hadm hno S0 (fun x => (hbits x).trans (hToQ g' x).symm)
        (hdec (Sum.inl g')) hsplit)
      (fun x => by dsimp only [mkCapTagEntry]; rw [hToQ g' x]; exact Nat.le_add_left _ _)
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩
  · exact nomatch h
  · exact htag ⟨_, h⟩ rfl _ (hBitsEq ⟨_, h⟩) _ (hcapOp ⟨_, h⟩)
  · exact htag ⟨_, h⟩ ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)) _ (hBitsEq ⟨_, h⟩) _ (hcapOp ⟨_, h⟩)
  · exact htag ⟨_, h⟩ ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)) _ (hBitsEq ⟨_, h⟩) _ (hcapOp ⟨_, h⟩)
  · exact htag ⟨_, h⟩ rfl _ (hBitsEq ⟨_, h⟩) _ (hcapOp ⟨_, h⟩)
  · exact htag ⟨_, h⟩ rfl _ (hBitsEq ⟨_, h⟩) _ (hcapOp ⟨_, h⟩)
  · exact htag ⟨_, h⟩ rfl _ (hBitsEq ⟨_, h⟩) _ (hcapOp ⟨_, h⟩)
  · by_cases ho : spqrOpFlat o = true
    · dsimp only [sessPrimOpQEntry]; simp only [ho, ↓reduceDIte]
      exact htag ⟨.inr o, h⟩ ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)) _ ((hBitsEq ⟨_, h⟩).1 ho) _ (hcapOp ⟨_, h⟩)
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'; dsimp only [sessPrimOpQEntry]
      simp only [show spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]
      exact htag ⟨.inr .spqrChainAddEpoch, h⟩ rfl _ ((hBitsEq ⟨_, h⟩).2 rfl) _ (hcapOp ⟨_, h⟩)

section QCOk
variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
include hLaw hPt

set_option hygiene false in
local macro "sessOpBitsProof" pfx:term:arg : tactic =>
  `(tactic| (
    rintro ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩
    · exact nomatch h
    · exact ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 $pfx
    · exact symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 $pfx o
    · exact grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 $pfx o
    · exact ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 $pfx
    · exact curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 $pfx .decEncCheck
    · exact curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 $pfx .checkRatchetKeyOnCurve
    · exact ⟨fun ho => spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 $pfx o ho,
        fun ho => by subst ho; exact spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 $pfx⟩))

local macro "sessOpQCProof" : tactic =>
  `(tactic| (
    rintro ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩
    · exact nomatch h
    all_goals first | exact ⟨rfl, rfl, rfl, rfl⟩ |
      (by_cases ho : spqrOpFlat o = true
       · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sessPrimOpQEntry, ho, ↓reduceDIte]
       · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
         subst ho'; exact ⟨rfl, rfl, rfl, rfl⟩)))

theorem sessBasePtPrfQCOf_ok {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26))
    (M : RAMMacros) (opCap : SessOp → ℕ) (chalCap : ℕ)
    (hOpLe : ∀ o, opCap o ≤ 64 * ℓ + 2 ^ 26) (hChalLe : chalCap ≤ 64 * ℓ + 2 ^ 26) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := SOps) (I := reSampI BaseIf f) w M (aEnc ℓ Pt)
      (fun g _ y => (layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt _ (adm_noTbl _ (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g)))
        y).length ≤ sessBasePtPrfCapOf ℓ opCap chalCap g)
      Bmul (fun _ => True)
      (reSampQC f (sessBasePtPrfQCOf ℓ Pt C K Dh encPt encT decT lam w hw0 opCap chalCap)) := by
  intro f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI BaseIf f
  have hdec : ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      BitCodec.decode (α := Σ g' : J_rs.Tag, (J_rs.dom g').denote)
        (BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)) = some (⟨g, x⟩, []) :=
    fun g x => by simpa using lawful_wireBij_domCodec BR (ptPrf_primAdd_domain ℓ Pt hLaw) ⟨g, x⟩ []
  have hsplit := sessBasePtPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0
  have hcapLe : ∀ g : J_rs.Tag, sessBasePtPrfCapOf ℓ opCap chalCap g ≤ 64 * ℓ + 2 ^ 26 :=
    fun g => sessBasePtPrfCapOf_le hOpLe (by omega) hChalLe g
  rintro (g | (⟨s, hs⟩ | ⟨⟩)) _
  · exact sessPrimOpQCOf_ok_core (Bmul := Bmul) (Pt := Pt) hPt hw0 hcap M BaseWB f [false] opCap
      (sessBasePtPrfCapOf ℓ opCap chalCap) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam)
      hcapLe (by rintro ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ <;> first | rfl | exact nomatch h)
      hdec hsplit (fun _ _ => rfl) (by sessOpBitsProof [false])
      (sessBasePtPrfQCOf ℓ Pt C K Dh encPt encT decT lam w hw0 opCap chalCap)
      (by sessOpQCProof) g
  · rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs |
      exact PrimOKC.mono_time (M := M) (nativeQueryPrimOKNPt_cap (O := SOps) (I := J_rs) (M := M)
        hw0 (sessBasePtPrfCapOf ℓ opCap chalCap) (.inr (.inl ⟨.base .pt, hs⟩)) (fits_mono (hcapLe _) hcap) hPt
        (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
        (hdec _) hsplit) (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time (M := M) (nativeQueryPrimOKNPt_cap (O := SOps) (I := J_rs) (M := M)
      hw0 (sessBasePtPrfCapOf ℓ opCap chalCap) (.inr (.inr ())) (fits_mono (hcapLe _) hcap) hPt
      (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam) rfl
      (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
      (extractPtPrfChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]) (hdec _) hsplit)
      (fun _ => Nat.le_add_left _ _)

theorem sessCoinBaseQCOf_ok {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26))
    (M : RAMMacros) (opCap : SessOp → ℕ) (hOpLe : ∀ o, opCap o ≤ 64 * ℓ + 2 ^ 26) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := SOps) (I := reSampI CoinIf f) w M (aEnc ℓ Pt)
      (fun g _ y => (layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt _ (adm_noTbl _ (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g)))
        y).length ≤ sessCoinBaseCapOf ℓ opCap g)
      Bmul (fun _ => True)
      (reSampQC f (sessCoinBaseQCOf ℓ Pt C K Dh encPt encT decT lam w hw0 opCap)) := by
  intro f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI CoinIf f
  have hdec : ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      BitCodec.decode (α := Σ g' : J_rs.Tag, (J_rs.dom g').denote)
        (BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)) = some (⟨g, x⟩, []) :=
    fun g x => by simpa using lawful_wireBij_domCodec BR (coin_prim_domain ℓ Pt hLaw) ⟨g, x⟩ []
  have hsplit := sessCoinBase_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0
  have hcapLe : ∀ g : J_rs.Tag, sessCoinBaseCapOf ℓ opCap g ≤ 64 * ℓ + 2 ^ 26 :=
    fun g => sessCoinBaseCapOf_le hOpLe (by omega) g
  rintro (g | (⟨s, hs⟩ | g₀)) _
  · exact sessPrimOpQCOf_ok_core (Bmul := Bmul) (Pt := Pt) hPt hw0 hcap M CoinWB f [] opCap
      (sessCoinBaseCapOf ℓ opCap) (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam) hcapLe
      (by rintro ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ <;> first | rfl | exact nomatch h)
      hdec hsplit (fun _ _ => rfl) (by sessOpBitsProof [])
      (sessCoinBaseQCOf ℓ Pt C K Dh encPt encT decT lam w hw0 opCap)
      (by sessOpQCProof) g
  · rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs |
      exact PrimOKC.mono_time (M := M) (nativeQueryPrimOKNPt_cap (O := SOps) (I := J_rs) (M := M)
        hw0 (sessCoinBaseCapOf ℓ opCap) (.inr (.inl ⟨.base .pt, hs⟩)) (fits_mono (hcapLe _) hcap) hPt
        (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
        (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] ())
        (hdec _) hsplit) (fun _ => Nat.le_add_left _ _)
  · exact nomatch g₀

theorem sessBasePtPrfQueryCode_ok {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26))
    (M : RAMMacros) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := SOps) (I := reSampI BaseIf f) w M (aEnc ℓ Pt)
      (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
      (reSampQC f (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)) :=
  sessBasePtPrfQCOf_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap M (spkOpCap ℓ) (2 ^ 18)
    (spkOpCap_le ℓ) (by omega)

theorem sessCoinBaseQueryCode_ok {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26))
    (M : RAMMacros) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := SOps) (I := reSampI CoinIf f) w M (aEnc ℓ Pt)
      (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
      (reSampQC f (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)) :=
  sessCoinBaseQCOf_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap M (spkOpCap ℓ)
    (spkOpCap_le ℓ)

end QCOk

/-! ### `GsuppFiniteAll` from `LawfulBitCodec Pt` -/

theorem gsuppFiniteAll_of_layEnc_cap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hLaw : LawfulBitCodec Pt) {ιT : Type} {T : OracleSpec ιT} {I : Iface (atomicSig ℓ Pt) T}
    (hadm : ∀ g : I.Tag, adm ℓ Pt (I.cod g) = true) (capf : I.Tag → ℕ) :
    GsuppFiniteAll I
      (fun g _ y =>
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) y).length ≤
          capf g) := by
  refine gsupp_finite_of_ansFinite _ fun g _ => ?_
  have hno := adm_noTbl (I.cod g) (hadm g)
  have hLawCod := Ty.lawful_bitCodec (atomicSig_lawful ℓ Pt hLaw) (I.cod g) hno
  have hinj : Function.Injective ((I.cod g).bitCodec hno).encode := fun y1 y2 h12 => by
    have h1 := hLawCod y1 []; rw [h12, hLawCod y2 []] at h1
    exact (Prod.mk.inj (Option.some.inj h1)).1.symm
  refine ((List.finite_length_le Bool (capf g)).preimage hinj.injOn).subset fun y hy => ?_
  show (((I.cod g).bitCodec hno).encode y).length ≤ capf g
  rw [← sLayPt_layEnc (I.cod g) hno y]; exact hy

/-! ### `compNodes` & `compReq ≤ 224 * R.size` across `liftC` and `dropSamplePtC` -/

theorem exprNodes_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (f : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
      (e : Expr O Γ t), exprNodes (e.renameM f) = exprNodes e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, f, .mulK _ a | _, _, _, f, .divK _ a | _, _, _, f, .modK _ a | _, _, _, f, .not a
  | _, _, _, f, .fst a | _, _, _, f, .snd a | _, _, _, f, .inl a | _, _, _, f, .inr a
  | _, _, _, f, .some a | _, _, _, f, .len a | _, _, _, f, .tconst a | _, _, _, f, .op _ a => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a]
  | _, _, _, f, .add a b | _, _, _, f, .sub a b | _, _, _, f, .lt a b | _, _, _, f, .eqN a b
  | _, _, _, f, .and a b | _, _, _, f, .pair a b | _, _, _, f, .cons a b | _, _, _, f, .take a b
  | _, _, _, f, .appendL _ a b | _, _, _, f, .tget a b => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a, exprNodes_renameM f b]
  | _, _, _, f, .letE a b | _, _, _, f, .findB _ a b | _, _, _, f, .anyB _ a b
  | _, _, _, f, .mapB _ a b => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a, exprNodes_renameM _ b]
  | _, _, _, f, .ite a b c | _, _, _, f, .tset a b c => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a, exprNodes_renameM f b,
        exprNodes_renameM f c]
  | _, _, _, f, .caseOpt a b c | _, _, _, f, .foldrB _ a b c => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a, exprNodes_renameM f b,
        exprNodes_renameM _ c]
  | _, _, _, f, .caseSum a b c => by
      simp only [Expr.renameM, exprNodes, exprNodes_renameM f a, exprNodes_renameM _ b,
        exprNodes_renameM _ c]

theorem compNodes_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (f : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
      (c : Comp O I Γ t), compNodes (c.renameM f) = compNodes c
  | _, _, _, f, .ret e | _, _, _, f, .sample _ e | _, _, _, f, .query _ e => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f e]
  | _, _, _, f, .bind c k => by
      simp only [Comp.renameM, compNodes, compNodes_renameM f c, compNodes_renameM _ k]
  | _, _, _, f, .ite b c d => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f b, compNodes_renameM f c,
        compNodes_renameM f d]
  | _, _, _, f, .caseOpt e n s => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f e, compNodes_renameM f n,
        compNodes_renameM _ s]
  | _, _, _, f, .caseSum e l r => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f e, compNodes_renameM _ l,
        compNodes_renameM _ r]
  | _, _, _, f, .iter _ e body | _, _, _, f, .findM _ e body | _, _, _, f, .anyM _ e body
  | _, _, _, f, .mapM _ e body => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f e, compNodes_renameM _ body]
  | _, _, _, f, .consumeFirstM _ l p mk => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f l, compNodes_renameM _ p,
        exprNodes_renameM _ mk]
  | _, _, _, f, .foldM _ l z fn => by
      simp only [Comp.renameM, compNodes, exprNodes_renameM f l, exprNodes_renameM f z,
        compNodes_renameM _ fn]

theorem exprNodes_pos {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    1 ≤ exprNodes e := by
  cases e <;> simp only [exprNodes] <;> omega

theorem exprNodes_le_size {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    exprNodes e ≤ e.size := by
  induction e with
  | nat n => simpa only [exprNodes, Expr.size] using one_le_bits n
  | mulK k a ih | divK k a ih | modK k a ih =>
      have := one_le_bits k; simp only [exprNodes, Expr.size]; omega
  | _ => simp only [exprNodes, Expr.size]; omega

theorem compNodes_le_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compNodes c ≤ c.size := by
  induction c with
  | ret e | sample _ e | query _ e =>
      have := exprNodes_le_size e; simp only [compNodes, Comp.size]; omega
  | bind _ _ _ _ => simp only [compNodes, Comp.size]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _ =>
      have := exprNodes_le_size b; simp only [compNodes, Comp.size]; omega
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
      have := exprNodes_le_size e; simp only [compNodes, Comp.size]; omega
  | consumeFirstM _ l _ mk _ =>
      have := exprNodes_le_size l; have := exprNodes_le_size mk
      simp only [compNodes, Comp.size]; omega
  | foldM _ l z _ _ =>
      have := exprNodes_le_size l; have := exprNodes_le_size z
      simp only [compNodes, Comp.size]; omega

theorem exprNodes_inlOps {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) : exprNodes (e.inlOps (O₂ := O₂)) = exprNodes e := by
  induction e with
  | op o a ih => dsimp only [Expr.inlOps, Ops.sum, Sum.elim]; exact congrArg (1 + ·) ih
  | _ => simp only [Expr.inlOps, exprNodes, *]

theorem exprNodes_inrOps {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₂ Γ t) : exprNodes (e.inrOps (O₁ := O₁)) = exprNodes e := by
  induction e with
  | op o a ih => dsimp only [Expr.inrOps, Ops.sum, Sum.elim]; exact congrArg (1 + ·) ih
  | _ => simp only [Expr.inrOps, exprNodes, *]

section LiftNodes
variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}

private theorem compNodes_guardQ_le {I' : Iface S T} (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t) :
    compNodes (guardQ tbl e c) ≤ max (1 + exprNodes e) (compNodes c) := by
  unfold guardQ; split_ifs; exact le_max_left _ _; exact le_max_right _ _

theorem compNodes_liftE_le (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), exprNodes (((tbl o).get h).post) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compNodes (liftE I Emb tbl stbl e) ≤ 16 * exprNodes e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => by
      simp [liftE, compNodes, exprNodes]
  | Γ, _, .op o a => by
      have iha := compNodes_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]; split_ifs with h
      · have hp : exprNodes (((tbl o).get h).postE Γ) ≤ 4 :=
          (exprNodes_renameM top2Ren _).le.trans (hpost o h)
        dsimp only [compNodes, exprNodes]
        exact (Nat.add_le_add (Nat.add_le_add le_rfl iha)
          (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl hp))).trans (by omega)
      · exact (compNodes_guardQ_le tbl (.op o a) _).trans (by simp only [compNodes, exprNodes]; omega)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      have := compNodes_liftE_le I Emb tbl stbl hpost a
      exact (compNodes_guardQ_le tbl _ _).trans (by simp only [compNodes, exprNodes]; omega)
  | _, .sum _ _, .inl a | _, .sum _ _, .inr a => by
      have := compNodes_liftE_le I Emb tbl stbl hpost a
      exact (compNodes_guardQ_le tbl _ _).trans (by simp only [compNodes, exprNodes]; omega)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b
  | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      have := compNodes_liftE_le I Emb tbl stbl hpost a
      have := compNodes_liftE_le I Emb tbl stbl hpost b
      exact (compNodes_guardQ_le tbl _ _).trans
        (by simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega)
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      have := compNodes_liftE_le I Emb tbl stbl hpost a
      have := compNodes_liftE_le I Emb tbl stbl hpost b
      have := compNodes_liftE_le I Emb tbl stbl hpost c
      exact (compNodes_guardQ_le tbl _ _).trans
        (by simp only [Comp.wk1, Comp.wk2, compNodes_renameM, compNodes, exprNodes]; omega)

theorem compNodes_liftC_le (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), exprNodes (((tbl o).get h).post) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compNodes (liftC I Emb tbl stbl c) ≤ 32 * compNodes c
  | _, _, .ret e => by
      have := compNodes_liftE_le I Emb tbl stbl hpost e; simp only [liftC, compNodes]; omega
  | _, _, .bind c k => by
      have := compNodes_liftC_le I Emb tbl stbl hpost c
      have := compNodes_liftC_le I Emb tbl stbl hpost k; simp only [liftC, compNodes]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have := compNodes_liftE_le I Emb tbl stbl hpost b
      have := compNodes_liftC_le I Emb tbl stbl hpost c
      have := compNodes_liftC_le I Emb tbl stbl hpost d
      simp only [liftC]
      split_ifs <;> simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .sample s e => by
      have := compNodes_liftE_le I Emb tbl stbl hpost e; have := exprNodes_pos e
      change compNodes (liftC I Emb tbl stbl (.sample s e)) ≤ 32 * (1 + exprNodes e)
      simp only [liftC]
      by_cases hs : (stbl s).isSome = true <;>
        (simp only [hs, ↓reduceDIte, Bool.false_eq_true];
         by_cases hq : ReductionDsl.OpQuery.qFree tbl e = true <;>
           (simp only [hq, ↓reduceIte, Bool.false_eq_true, compNodes, exprNodes];
            (try dsimp only [ReductionDsl.OpQuery.withOpQ, Sum.elim] at *); omega))
  | _, _, .query g e => by
      have := compNodes_liftE_le I Emb tbl stbl hpost e; have := exprNodes_pos e
      change compNodes (liftC I Emb tbl stbl (.query g e)) ≤ 32 * (1 + exprNodes e)
      simp only [liftC]
      by_cases hq : ReductionDsl.OpQuery.qFree tbl e = true <;>
        (simp only [hq, ↓reduceIte, Bool.false_eq_true, compNodes, exprNodes];
         (try dsimp only [ReductionDsl.OpQuery.withOpQ, Sum.elim] at *); omega)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have := compNodes_liftE_le I Emb tbl stbl hpost e
      have := compNodes_liftC_le I Emb tbl stbl hpost b
      simp only [liftC]; split_ifs <;> simp only [compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have := compNodes_liftE_le I Emb tbl stbl hpost l
      have := compNodes_liftE_le I Emb tbl stbl hpost mk
      have := compNodes_liftC_le I Emb tbl stbl hpost p
      simp only [liftC]; split_ifs <;> simp only [compNodes_renameM, compNodes, exprNodes] <;> omega
  | _, _, .foldM _ l z fn => by
      have := compNodes_liftE_le I Emb tbl stbl hpost l
      have := compNodes_liftE_le I Emb tbl stbl hpost z
      have := compNodes_liftC_le I Emb tbl stbl hpost fn
      simp only [liftC]
      split_ifs <;> simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes] <;> omega

end LiftNodes

theorem compNodes_dropSamplePtC_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      compNodes (dropSamplePtC c h) = compNodes c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s _, h => by
      rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h => by
      simp only [noSamp, Bool.and_eq_true] at h
      simp only [dropSamplePtC, compNodes, compNodes_dropSamplePtC_eq c h.1,
        compNodes_dropSamplePtC_eq k h.2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      simp only [dropSamplePtC, compNodes, compNodes_dropSamplePtC_eq b h]

private theorem opQTbl_sum_post_exprNodes {S : Sig} {O₁ O₂ : Ops S} {ι' : Type}
    {T' : OracleSpec ι'} (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
    (h₁ : ∀ o (h : (t₁ o).isSome = true), exprNodes (((t₁ o).get h).post) ≤ 4)
    (h₂ : ∀ o (h : (t₂ o).isSome = true), exprNodes (((t₂ o).get h).post) ≤ 4) :
    ∀ (o : (Ops.sum O₁ O₂).Op)
      (h : (ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).isSome = true),
      exprNodes (((ReductionDsl.OpQuerySess.OpQTbl.sum t₁ t₂ o).get h).post) ≤ 4
  | .inl o, h => by
      dsimp only [ReductionDsl.OpQuerySess.OpQTbl.sum] at h ⊢
      have h1 := h₁ o; revert h h1; cases t₁ o with
      | none => intro h _; exact nomatch h
      | some io => intro _ h1; exact (exprNodes_inlOps io.post).le.trans (h1 rfl)
  | .inr o, h => by
      dsimp only [ReductionDsl.OpQuerySess.OpQTbl.sum] at h ⊢
      have h2 := h₂ o; revert h h2; cases t₂ o with
      | none => intro h _; exact nomatch h
      | some io => intro _ h2; exact (exprNodes_inrOps io.post).le.trans (h2 rfl)

theorem sessTbl_post_exprNodes {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (SOps).Op) (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprNodes (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) ≤ 4 :=
  opQTbl_sum_post_exprNodes _ _
    (opQTbl_sum_post_exprNodes _ _
      (opQTbl_sum_post_exprNodes _ _
        (opQTbl_sum_post_exprNodes _ _
          (fun _ h => nomatch h)
          (opQTbl_sum_post_exprNodes _ _
            (fun o _ => by cases o; dsimp only [ReductionDsl.OpQuerySess.ptEncTbl, Option.get, exprNodes]; omega)
            (fun _ _ => by dsimp only [ReductionDsl.OpQuerySess.symTbl, Option.get, exprNodes]; omega)))
        (fun _ _ => by dsimp only [ReductionDsl.OpQuerySess.grpTbl, Option.get, exprNodes]; omega))
      (opQTbl_sum_post_exprNodes _ _
        (fun o _ => by cases o; dsimp only [ReductionDsl.OpQuerySess.ptDecTbl, Option.get, exprNodes]; omega)
        (fun o _ => by cases o <;> (dsimp only [ReductionDsl.OpQuerySess.curveTbl, Option.get, exprNodes]; omega))))
    (fun _ _ => by dsimp only [ReductionDsl.OpQuerySess.spqrTbl, Option.get, exprNodes]; omega)

theorem queriesIn_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn (fun _ : I.Tag => True) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_true c, queriesIn_true k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_true b

theorem sessPrimImpl_encode_le_spkOpCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q : SessPrimQuery ℓ Pt) (a : SessOp.Cod ℓ Pt q.1)
    (ha : a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q)) :
    ((instBitCodecSessCod ℓ Pt q.1).encode a).length ≤ spkOpCap ℓ q.1 := by
  have hshort := (shortAnsAt_sessPrimSigma_iff ℓ (sessPrimAnsBudget ℓ) q a).mp
    (sessPrimImpl_shortAnsAt ℓ Pt hPt512 C K Dh encPt encT decT lam q a ha)
  have hbv : ∀ {n} (v : BitVec n), n ≤ 2048 → (BitCodec.encode v).length ≤ 2048 := fun _ h => by
    rw [encode_bitVec_length]; exact h
  have hbool : ∀ b : Bool, (BitCodec.encode b).length ≤ 2048 := fun _ => by
    rw [encode_bool_length]; decide
  rcases q with ⟨o | o | o | _ | _ | o | _, x⟩
  · cases o with
    | sessionKeyPairGen =>
        change (BitCodec.encode a).length ≤ 2048
        rw [encode_prod_len, encode_publicKey_len, encode_bitVec_length]; decide
    | sessionRootCreateChain =>
        exact (encode_option_len_le a 512 fun _ _ => by
          rw [encode_prod_len, encode_bitVec_length, encode_bitVec_length]).trans (by
          dsimp only [spkOpCap]; omega)
    | chainStep =>
        exact (encode_option_len_le a 544 fun _ _ => by
          rw [encode_prod_len, encode_prod_len, encode_bitVec_length, encode_bitVec_length,
            encode_bitVec_length]).trans (by dsimp only [spkOpCap]; omega)
    | deriveMsgKeys =>
        change (BitCodec.encode a).length ≤ 2048
        rw [encode_prod_len, encode_prod_len, encode_prod_len, encode_bitVec_length,
          encode_bitVec_length, encode_bitVec_length, encode_bitVec_length]; decide
    | aes256CbcEnc =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        obtain ⟨k, iv, pt⟩ := x
        change (BitCodec.encode (SessOp.eval ℓ Pt C K Dh encPt encT decT lam
          (.sym .aes256CbcEnc) (k, iv, pt))).length ≤ 32 * ℓ + 2 ^ 20
        dsimp only [SessOp.eval, SessionPrim.symEval]
        rw [encode_bv8_list_len]; simp only [List.length_take]
        have := Nat.mul_div_le ℓ 32; omega
    | aes256CbcDec =>
        exact (encode_option_len_le a (8 * ℓ) fun p _ => (encode_plain_len ℓ p).le).trans (by
          dsimp only [spkOpCap]; omega)
    | signalMsgEncode =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        obtain ⟨⟨msgVer, rk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩ := x
        change (BitCodec.encode (SessOp.eval ℓ Pt C K Dh encPt encT decT lam
          (.sym .signalMsgEncode) ((msgVer, rk, ctr, prevCtr), ct, pqMsg, addr?, idS, idR,
            macKey))).length ≤ 64 * ℓ + 2 ^ 26
        dsimp only [SessOp.eval, SessionPrim.symEval]
        rw [encode_bv8_list_len]; simp only [List.length_take]
        have := Nat.mul_div_le ℓ 32; omega
    | signalMsgVerifyMac => exact hbool a
    | hmacSha256Op _ | aes256EncBlock | aes256DecBlock => exact hbv a (by decide)
  · cases o with
    | ptBase | ptLam | ptDh => exact (hPt512 a).trans (by dsimp only [spkOpCap]; omega)
    | ptIsZero | ptEq => exact hbool a
    | ptEncBytes => dsimp only [sessPrimAnsBudget, spkOpCap] at hshort ⊢; omega
    | extractPrfTag => exact hbv a (by decide)
    | rootExpandPrg =>
        change (BitCodec.encode a).length ≤ 2048
        rw [encode_prod_len, encode_bitVec_length, encode_bitVec_length]; decide
  · cases o <;> (dsimp only [sessPrimAnsBudget, spkOpCap] at hshort ⊢; omega)
  · change (BitCodec.encode a).length ≤ 2048; rw [encode_publicKey_len]; decide
  · exact (encode_option_len_le a 512 fun p _ => hPt512 p).trans (by dsimp only [spkOpCap]; omega)
  · exact hbool a
  · exact (hPt512 a).trans (by dsimp only [spkOpCap]; omega)

theorem wireBij_support_ansFwd_dec {S : Sig} {ιW : Type} {W : OracleSpec ιW}
    {ιM : Type} {M : OracleSpec ιM} (sim : QueryImpl (unifSpec + W) (OracleComp M))
    {J : Iface S (unifSpec + W)} (B : WireBij W J) (g : J.Tag) (x : (J.dom g).denote)
    (u : (unifSpec + W).Range (J.enc g x)) (hu : u ∈ support (sim (J.enc g x))) :
    ∃ (u' : W.Range (B.toQ g x)),
      u' ∈ support (sim (.inr (B.toQ g x))) ∧ B.ansFwd g x (J.dec g x u) = u' := by
  have haux : ∀ {q0 : (unifSpec + W).Domain} (hq : q0 = .inr (B.toQ g x))
      (dec0 : (unifSpec + W).Range q0 → (J.cod g).denote) (hdec : HEq dec0 (B.ansBack g x))
      (u0 : (unifSpec + W).Range q0), u0 ∈ support (sim q0) →
      ∃ u', u' ∈ support (sim (.inr (B.toQ g x))) ∧ B.ansFwd g x (dec0 u0) = u' := by
    intro _ hq _ hdec u0 hu0; subst hq; cases eq_of_heq hdec; exact ⟨u0, hu0, B.fwd_back g x u0⟩
  exact haux (B.enc_eq g x) (J.dec g x) (B.dec_heq g x) u hu

section HimplOfCap
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

theorem sessBasePtPrf_himpl_of_cap (opCap : SessOp → ℕ) (chalCap : ℕ)
    (hSample : opCap .samplePt ≤ 2048) (hChal : 256 ≤ chalCap)
    (hPrim : ∀ (q : SessPrimQuery ℓ Pt) (a : SessOp.Cod ℓ Pt q.1),
      a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q) →
      ((instBitCodecSessCod ℓ Pt q.1).encode a).length ≤ opCap q.1) :
    let J := BaseIf
    ∀ (g' : J.Tag) (x' : (J.dom g').denote)
      (u : ((unifSpec + (sessPrimSpec ℓ Pt + PtPrfG Pt)).Range (J.enc g' x'))),
      u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv (PtPrfG Pt)
          (J.enc g' x')) →
      (layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt (J.cod g') (adm_noTbl _ (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g')))
        (J.dec g' x' u)).length ≤ sessBasePtPrfCapOf ℓ opCap chalCap g' := by
  intro J g' x' u hu
  let B := BaseWB
  obtain ⟨u', hu', hfwd⟩ := wireBij_support_ansFwd_dec
    ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv (PtPrfG Pt)) B g' x' u hu
  rw [sLayPt_layEnc_eq_sLay,
    ← sessBasePtPrf_ans_layEnc ℓ Pt C K Dh encPt encT decT lam g' x' (J.dec g' x' u) _, hfwd]
  clear hfwd
  have hcap : (match B.toQ g' x' with | .inl q => opCap q.1 | .inr _ => 256) ≤
      sessBasePtPrfCapOf ℓ opCap chalCap g' := by
    rcases g' with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
    · exact nomatch h
    all_goals first | exact le_rfl | exact hChal |
      (rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | exact hSample)
  revert u' hu' hcap
  cases B.toQ g' x' with
  | inl q =>
    intro u' hu' hcap
    have hmem : u' ∈ support (liftM (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q) :
        OracleComp (unifSpec + PtPrfG Pt) _) := hu'
    rw [← liftComp_eq_liftM, support_liftComp] at hmem
    exact (hPrim q u' hmem).trans hcap
  | inr _ =>
    intro u' _ hcap
    let u0 : BitVec 256 := u'
    change (BitCodec.encode u0).length ≤ _
    rw [encode_bitVec_length]; exact hcap

theorem sessCoinBase_himpl_of_cap (opCap : SessOp → ℕ) (hSample : opCap .samplePt ≤ 2048)
    (hPrim : ∀ (q : SessPrimQuery ℓ Pt) (a : SessOp.Cod ℓ Pt q.1),
      a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q) →
      ((instBitCodecSessCod ℓ Pt q.1).encode a).length ≤ opCap q.1) :
    let J := CoinIf
    ∀ (g' : J.Tag) (x' : (J.dom g').denote)
      (u : ((unifSpec + sessPrimSpec ℓ Pt).Range (J.enc g' x'))),
      u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simCoin (J.enc g' x')) →
      (layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt (J.cod g') (adm_noTbl _ (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g')))
        (J.dec g' x' u)).length ≤ sessCoinBaseCapOf ℓ opCap g' := by
  intro J g' x' u hu
  let B := CoinWB
  obtain ⟨u', hu', hfwd⟩ := wireBij_support_ansFwd_dec
    ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simCoin) B g' x' u hu
  rw [sLayPt_layEnc_eq_sLay,
    ← sessCoinBase_ans_layEnc ℓ Pt C K Dh encPt encT decT lam g' x' (J.dec g' x' u) _, hfwd]
  have hcap : opCap (B.toQ g' x').1 ≤ sessCoinBaseCapOf ℓ opCap g' := by
    rcases g' with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
    · exact nomatch h
    all_goals first | exact le_rfl |
      (rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | exact hSample) | exact nomatch g₀
  exact (hPrim (B.toQ g' x') u' hu').trans hcap

end HimplOfCap

/-- `compQFit A (fun _ _ => True)` holds vacuously on every computation and environment. -/
theorem compQFit_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit A (fun _ _ => True) cm ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ => ⟨compQFit_true A c ρ, fun x _ => compQFit_true A k (.cons x ρ)⟩
  | _, _, .ite _ c d, ρ => by dsimp only [compQFit]; split_ifs <;> exact compQFit_true A _ ρ
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [compQFit]; cases e.eval ρ with
      | none => exact compQFit_true A n ρ
      | some x => exact compQFit_true A s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [compQFit]; cases e.eval ρ with
      | inl x => exact compQFit_true A l (.cons x ρ)
      | inr y => exact compQFit_true A r (.cons y ρ)
  | _, _, .iter _ _ body, ρ => fun _ _ a _ => compQFit_true A body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ
  | _, _, .consumeFirstM _ _ p _, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .foldM _ _ _ fn, ρ => fun _ _ x _ acc _ => compQFit_true A fn (.cons x (.cons acc ρ))

end AllTagQueryCodes

/-! ## 4. Concrete Budget Constants and `SpkFlatInputTy` -/

section SimHolesReducers

@[expose] def spkSessFB : ℕ := 512

@[expose] def spkSessDst : ℕ := 2

@[expose] def spkSessHB (n : ℕ) : ℕ := n + 2 ^ 36

@[expose] def spkSessRespCap (ℓ : ℕ) : ℕ := 128 * ℓ + 2 ^ 27

@[expose] def spkSessTD (ℓ n : ℕ) : ℕ := 256 * n + 32768 * ℓ + 2 ^ 22

@[expose] def spkSessTS (ℓ : ℕ) : ℕ := 128 * spkSessRespCap ℓ + 2 ^ 24

@[expose] def spkSessXI (ℓ q n : ℕ) : ℕ := 64 * n + 2 ^ 17 * ℓ + 2 ^ 38 * (q + 1)

@[expose] def spkSessXS (ℓ q n : ℕ) : ℕ := 640 * n + 2 ^ 17 * ℓ + 2 ^ 39 * (q + 1)

@[expose] def spkSessXF (ℓ q n : ℕ) : ℕ := 64 * n + 2 ^ 17 * ℓ + 2 ^ 32 * (q + 1)

@[expose] def spkSessDelta (ℓ q n : ℕ) : ℕ := 1024 * n + 2 ^ 18 * ℓ + 2 ^ 41 * (q + 1)

end SimHolesReducers

end Computational.Proofs.WordRAM.Session.SpkSessQuery
