/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.DesSlope  -- proof-setup: allow-public-import NoListLay appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import fig8SmCodecCode, fig8SmDFCodecCode, fig8SmRTSer, and f8SessQueryCode_at appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr  -- proof-setup: allow-public-import mkSessQueryCodeAll and sessUnliftedOpB appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.NatFieldsFit

/-!
# Tight `n`-Slope Phase & Query Codecs for Regime B (`Session/Fig8TightCodecs`)

**Not trusted.**

At `RAMWidthOK` Regime B (`w = 192`, `n = 2 ^ 130`, `q = 2 ^ 30`, `qep = 1`),
`HeadlineAbstract.sessionStepTimeMax ℓ qep q n` allocates a per-step `n`-linear budget of
`1,024 * n`. Without modifying the instruction sequences of `Fig8PhaseCodecs` or `Fig8ChallCodecs`,
this module proves tight `n`-slope bounds on the existing phase and query codec blocks:

1. **Uniform `67`-slope native deserialization on list-free layouts (`ndesTD65`)**:
   * `ndes_cost_65` and `sLayPtCap_cost_65`: for every list-free layout (`NoListLay L = true` /
     `tyNoList t = true`), `alloc v + time v ≤ 65 * |layEnc v| + layConst65 L`, yielding
     `ndesTD65 L w m := 67 * m + layConst65 L + w + 16`.
   * `sLayPt_desFOKN_fpSt_tight` and `sLayPt_desFOKN_clamp_tight`.
2. **Tight `Phase.DesOK` (`67 * |encode q|`) and arm-split `SerNatOKP` (`96 * |bits r|` on arms 0/1)**:
   * `fig8SmCodecCode_step_desOK_tight` (`67 * |encode t| + w + 2098 ≤ tD`) on `fig8SmCodecCode`.
   * `fig8SmDFCodecCode_step_desOK_tight` (`67 * |encode t| + w + 2124 ≤ tD`) on `fig8SmDFCodecCode`.
   * `fig8SmRTSerBound` and `fig8SmRSerCode_serNatOKP_split`: arms 0 and 1 run in
     `2 * (11 + (48 * |bits r| + 512))` steps (`96 * |bits r|`), while arm 2 (`.cr`, whose bit
     length has `0 * n` slope) uses `9 * w + 160`.
3. **Answer-cap-evaluated `PrimOKC` (`queryPrimOKN_clamp_cap`) and tight `QueryCode`s**:
   * Re-exports `Fig8ChallCodecs.queryPrimOKN_clamp_cap`, eliminating the query-length contribution
     from answer deserialization on all 32 primitive tags (`mkSessQueryCodeOfChal_cap`,
     `mkSessQueryCodeAll_cap`) and using `ndesTD65` (`67 * capTag g₀`) on all list-free challenger
     tags (`fsSessQueryCode_tight`, `f8SessQueryCode_tight`, `ckaSessQueryCode_tight`,
     `prngSessQueryCode_tight`). All `gQ`, `lQ`, `rQ` fields remain definitionally equal to the
     underlying `QueryCode`s.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMMacros RAMProgram
  packBits)
open ReductionDsl (Comp CostedReduction FSAEADTag GameCodec Iface Ops PK PlainT PtT SMTag Sig Ty
  atomicFig8Ops atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface fig8CtT fig8SmCodec
  fig8SmCodecDF fig8SmIface fsaeadHeaderIface lpubT prngTargetIface smRrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW numRegs regFp regHp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navStep navSteps rC rONE
  rR rWR rZ)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK regC regSt regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8G_domain lawful_fsG_domain
  lawful_primAdd_domain)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesComb (ndesOpt ndesOptAlloc ndesOptTime ndesProd ndesSum
  ndesSumAlloc ndesSumTime)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs nwCode nw_desFOKN)
open Computational.Proofs.WordRAM.Native.DesI (NScratch ndesBase ndesBool ndesFix ndesNat ndesUnit)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay NoListTag)
open Computational.Proofs.WordRAM.Native.DesTag (ndesTag ntagCons ntagConsAlloc ntagConsTime
  ntagOne)
open Computational.Proofs.WordRAM.Native.Layout (Frame Lay LayOK TagLay layEnc tagPay)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size rdNatT)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl ckaCod_adm fsaeadHeaderCod_adm
  grpCod_adm grpCod_layEnc prngCod_adm sLay_ckaSt_layEnc sLay_opt_map_layEnc spqrCod_adm
  spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (aFramePt layNoNatTag_sLayPt ptBitsOf sLayPt
  sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_desFOKN_of_fits sLayPt_layEnc_eq_sLay
  sLayPt_layOK sLayPt_layW)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalSer ckaChalSer_bits_inr curveOpDomSer
  curveOpDomSer_bits fig8SmChalSer fig8SmChalSer_bits_inr flatSer_time_le flatTimeConst
  fsaeadHeaderChalSer fsaeadHeaderChalSer_bits_inr grpOpDomSer grpOpDomSer_bits layNoNatTag
  lawful_wireBij_domCodec prngChalSer prngChalSer_bits_inr ptDecDomSer ptDecDomSer_bits ptEncDomSer
  ptEncDomSer_bits regQ_ge13 samplePtDomSer samplePtDomSer_bits spqrFlatOpDomSer
  spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer symOpDomSer_bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampNat f8ChalQC_at
  fig8CapNat fig8ChalAnsA_at fig8Cod_adm_ne_cr fig8SmAns_layEnc_ne_cr fsCapNat fsChalAnsA_at
  fsChalAnsA_at_prim fsChalQC_at fsHdrAns_layEnc ndesNatCap ndesOptCap ndesProdCap ndesSumCap
  queryPrimOKN_clamp_cap sLayPtCap sLayPtDesCodeCap sLayPtDesLenCap sLayPt_desFOKN_clamp_gen)
open Computational.Proofs.WordRAM.Session.Fig8Compile (cka_primAdd_domain fig8ToSessOps
  liftSessBaseRed prng_primAdd_domain reSampEC sessBaseIface sessBaseWireBij sessReSampFn
  sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK ckaG_sigma_split
  fig8G_sigma_split fig8ToSessOps_redOps fig8UnliftedOpB fsG_sigma_split mkSessQueryCodeOfChal
  pqLenGuardBlk_sessWireAnsA_ok primAddAnsBits prngG_sigma_split reSampQC
  reSamp_liftFig8_queriesIn_flat sessBaseExtCodeC sessFlatTag sessPureExtCode
  sessRedGenOK1_of_queryCodeOKOn sessUnliftedOpB sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (assoc5Val assoc5Val_fig8SmQLOfQ
  assoc6Val assoc6Val_fig8SmDFQLOfQ clampQueryCode desOK_of_desFOKN_assoc5 desOK_of_desFOKN_assoc6
  f8SessQueryCode_at_queryL f8SessQueryCode_at_queryR f8SessQueryCode_at_queryW fig8SmCodecCode
  fig8SmDFCodecCode fig8SmDFQL fig8SmDFQLOfQ fig8SmDFQL_adm fig8SmDFQL_layEnc fig8SmQL fig8SmQLOfQ
  fig8SmQL_adm fig8SmQL_layEnc fig8SmRSerCode fig8SmRSerLen fig8SmRTSer fig8SmRTSer_time_le
  fsSessQueryCode_at_queryL fsSessQueryCode_at_queryR fsSessQueryCode_at_queryW
  natLeavesFit_fig8SmDFQLOfQ natLeavesFit_fig8SmQLOfQ ofNSerI ofTSerI phaseDesAssoc5Code
  phaseDesAssoc5Len phaseDesAssoc6Code phaseDesAssoc6Len serNatOKP_of_nwTSer4Code sessSmallTag
  sumL5 sumL6 sumR5 sumR6 tser4UntaggedSum valFitsW_of_natLeavesFit_and_len)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8SmWireBij fig8ToQ fsHdrToQ
  fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP)

namespace Computational.Proofs.WordRAM.Session.Fig8TightCodecs

/-! ## 1. Uniform `67`-Slope Native Deserialization on List-Free Layouts (`ndesTD65`) -/

section TightDes65

variable {S : Sig}

mutual

/-- Additive constant of a list-free layout under uniform `65`-per-bit slope (`36` on `.nat` so
both `ndesNat` and `ndesNatCap` are covered). -/
@[expose] def layConst65 : {t : Ty S} → Lay t → Nat
  | _, .unit => 1
  | _, .bool => 25
  | _, .nat => 36
  | _, .natFix k => 16 * k + 9
  | _, .base _ fr => 64 * Frame.size fr + 18
  | _, .opt L => layConst65 L + 35
  | _, .sum L M => max (layConst65 L) (layConst65 M) + 38
  | _, .prod L M => layConst65 L + layConst65 M + 12
  | _, .list L => layConst65 L + 47
  | _, .tag T => tagConst65 T + 46

/-- Additive constant of a tag chain under uniform `65`-per-bit slope. -/
@[expose] def tagConst65 : {t : Ty S} → TagLay t → Nat
  | _, .one L => layConst65 L
  | _, .cons L T => max (layConst65 L) (tagConst65 T) + 15

end

section Cost65

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

mutual

/-- **Uniform `65`-per-bit `alloc + time` bound for list-free `ndes`.** -/
theorem ndes_cost_65 (hw : 0 < w) :
    ∀ {t : Ty S} (L : Lay t) (hL : LayW w L),
      NoListLay L = true → ∀ v : t.denote,
        (ndes w enc hw L hL).alloc v + (ndes w enc hw L hL).time v ≤
          65 * (layEnc enc L v).length + layConst65 L
  | _, .unit, _, _, _ => by simp [ndes, ndesUnit, layConst65]
  | _, .bool, _, _, _ => by simp [ndes, ndesBool, layConst65, layEnc]
  | _, .nat, _, _, v => by simp [ndes, ndesNat, layConst65, layEnc, rdNatT]; omega
  | _, .natFix k, _, _, _ => by simp [ndes, ndesFix, layConst65]
  | _, .base b fr, _, _, v => by
      have hw1 := wordsFor_le_self w (enc b v).length
      simp only [ndes, ndesBase, layConst65, layEnc]; omega
  | _, .opt L, _, _, none => by
      simp [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, layConst65, layEnc]; omega
  | _, .opt L, hL, hn, some a => by
      have ih := ndes_cost_65 hw L hL hn a
      simp only [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, layConst65, layEnc,
        List.length_cons] at ih ⊢; omega
  | _, .sum L M, hL, hn, .inl a => by
      have ih := ndes_cost_65 hw L hL.1 (Bool.and_eq_true_iff.1 hn).1 a
      have hc : layConst65 L ≤ max (layConst65 L) (layConst65 M) := le_max_left _ _
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, layConst65, layEnc,
        List.length_cons] at ih ⊢; omega
  | _, .sum L M, hL, hn, .inr b => by
      have ih := ndes_cost_65 hw M hL.2 (Bool.and_eq_true_iff.1 hn).2 b
      have hc : layConst65 M ≤ max (layConst65 L) (layConst65 M) := le_max_right _ _
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, layConst65, layEnc,
        List.length_cons] at ih ⊢; omega
  | _, .prod L M, hL, hn, v => by
      obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih1 := ndes_cost_65 hw L hL.1 hn1 v.1
      have ih2 := ndes_cost_65 hw M hL.2 hn2 v.2
      simp only [ndes, ndesProd, layConst65, layEnc, List.length_append] at ih1 ih2 ⊢; omega
  | _, .list _, _, hn, _ => Bool.noConfusion hn
  | _, .tag T, hL, hn, v => by
      have ih := ntag_cost_65 hw T hL.2 hn v
      simp only [ndes, ndesTag, layConst65, layEnc, rdNatT, List.length_append] at ih ⊢; omega

/-- **Uniform `65`-per-bit `alloc + time` bound for list-free `ntag`.** -/
theorem ntag_cost_65 (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T),
      NoListTag T = true → ∀ v : t.denote,
        (ntag w enc hw T hT).alloc v + (ntag w enc hw T hT).time v ≤
          65 * (tagPay enc T v).length + tagConst65 T
  | _, .one L, hT, hn, v => by
      simpa only [ntag, ntagOne, tagConst65, tagPay] using ndes_cost_65 hw L hT hn v
  | _, .cons L T, hT, hn, .inl a => by
      have ih := ndes_cost_65 hw L hT.1 (Bool.and_eq_true_iff.1 hn).1 a
      have hc : layConst65 L ≤ max (layConst65 L) (tagConst65 T) := le_max_left _ _
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagConst65, tagPay] at ih ⊢; omega
  | _, .cons L T, hT, hn, .inr b => by
      have ih := ntag_cost_65 hw T hT.2 (Bool.and_eq_true_iff.1 hn).2 b
      have hc : tagConst65 T ≤ max (layConst65 L) (tagConst65 T) := le_max_right _ _
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagConst65, tagPay] at ih ⊢; omega

end

end Cost65

/-- Tight `DesFOKN` step/heap budget `67 * m + layConst65 L + w + 16` on list-free `L`. -/
@[expose] def ndesTD65 {t : Ty S} (L : Lay t) (w m : Nat) : Nat :=
  67 * m + layConst65 L + w + 16

theorem ndesTD65_mono {t : Ty S} (L : Lay t) (w : Nat) : Monotone (ndesTD65 L w) := by
  intro a b hab; unfold ndesTD65; omega

/-- **`ndes` meets `DesFOKN` with tight `67`-slope budget `ndesTD65 L w`.** -/
theorem ndes_desFOKN_65 {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKN (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR
      Keep t (ndesTD65 L w) In := by
  refine nw_desFOKN (ndes w enc hw L hL) hw M p o hb inp off inLen dstR Keep _ In hr hdH hKeep
    (fun bs v hv => ?_) hc
  obtain ⟨rfl, hl, hvf⟩ := hIn bs v hv
  have hcst := ndes_cost_65 (enc := enc) hw L hL hn v
  exact ⟨rfl, hl, hvf, by unfold ndesTD65; omega⟩

/-- Syntactic list-free check on `Ty S` (`false` on `.list` and `.tbl`). -/
@[expose] def tyNoList : Ty S → Bool
  | .unit | .bool | .nat | .base _ => true
  | .opt t => tyNoList t
  | .prod t u | .sum t u => tyNoList t && tyNoList u
  | .list _ | .tbl _ => false

section TightDes65Pt

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]

theorem noListLay_sLayPt_eq :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), NoListLay (sLayPt ℓ Pt t h) = tyNoList t
  | .unit, _ | .bool, _ | .nat, _ | .base _, _ | .list _, _ => rfl
  | .opt t, h => noListLay_sLayPt_eq t h
  | .prod t u, h | .sum t u, h => by
      simp only [sLayPt, NoListLay, tyNoList, noListLay_sLayPt_eq t h.1, noListLay_sLayPt_eq u h.2]
  | .tbl _, h => h.elim

omit [BitCodec Pt] [Zero Pt] in
/-- Closed `Nat` formula for `layConst65 (sLayPt ℓ Pt t h)` on `adm` types (independent of `ℓ`,
`Pt`, and `w`). -/
@[expose] def sLayPtC65 : Ty (atomicSig ℓ Pt) → Nat
  | .unit => 1
  | .bool => 25
  | .nat => 36
  | .base _ => 82
  | .opt t => sLayPtC65 t + 35
  | .prod t u => sLayPtC65 t + sLayPtC65 u + 12
  | .sum t u => max (sLayPtC65 t) (sLayPtC65 u) + 38
  | .list t => sLayPtC65 t + 47
  | .tbl _ => 0

theorem layConst65_sLayPt_eq :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      adm ℓ Pt t = true → layConst65 (sLayPt ℓ Pt t h) = sLayPtC65 t
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => rfl
  | .base b, _, ha => by
      cases b <;> first
        | exact Bool.noConfusion ha
        | simp [sLayPt, aFramePt, Option.getD, layConst65, Frame.size, sLayPtC65]
  | .opt t, h, ha | .list t, h, ha => by
      simp only [sLayPt, layConst65, sLayPtC65, layConst65_sLayPt_eq t h ha]
  | .prod t u, h, ha | .sum t u, h, ha => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayPt, layConst65, sLayPtC65, layConst65_sLayPt_eq t h.1 h1,
        layConst65_sLayPt_eq u h.2 h2]
  | .tbl _, h, _ => h.elim

/-- **Uniform `65`-per-bit `alloc + time` bound for `sLayPtCap` on list-free types.** -/
theorem sLayPtCap_cost_65 {w capNat : ℕ} (hw : 0 < w) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      tyNoList t = true → ∀ v : t.denote,
        (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).alloc v +
          (sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).time v ≤
        65 * (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length +
          layConst65 (sLayPt ℓ Pt t h)
  | .unit, h, _, v | .bool, h, _, v | .base _, h, _, v =>
      ndes_cost_65 hw (sLayPt ℓ Pt _ h) (sLayPt_layW w _ h) rfl v
  | .nat, _, _, v => by
      simp only [sLayPtCap, ndesNatCap, sLayPt, layConst65, layEnc]; dsimp only [rdNatT]; omega
  | .prod t u, h, hn, v => by
      obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih1 := sLayPtCap_cost_65 (capNat := capNat) hw t h.1 hn1 v.1
      have ih2 := sLayPtCap_cost_65 (capNat := capNat) hw u h.2 hn2 v.2
      simp only [sLayPtCap, ndesProdCap, sLayPt, layConst65, layEnc,
        List.length_append] at ih1 ih2 ⊢; omega
  | .opt _, _, _, none => by simp [sLayPtCap, ndesOptCap, sLayPt, layConst65, layEnc]; omega
  | .opt t, h, hn, some a => by
      have ih := sLayPtCap_cost_65 (capNat := capNat) hw t h hn a
      simp only [sLayPtCap, ndesOptCap, sLayPt, layConst65, layEnc, List.length_cons] at ih ⊢; omega
  | .sum t u, h, hn, .inl a => by
      have ih := sLayPtCap_cost_65 (capNat := capNat) hw t h.1 (Bool.and_eq_true_iff.1 hn).1 a
      have hc : layConst65 (sLayPt ℓ Pt t h.1) ≤
          max (layConst65 (sLayPt ℓ Pt t h.1)) (layConst65 (sLayPt ℓ Pt u h.2)) := le_max_left _ _
      simp only [sLayPtCap, ndesSumCap, sLayPt, layConst65, layEnc, List.length_cons] at ih ⊢; omega
  | .sum t u, h, hn, .inr b => by
      have ih := sLayPtCap_cost_65 (capNat := capNat) hw u h.2 (Bool.and_eq_true_iff.1 hn).2 b
      have hc : layConst65 (sLayPt ℓ Pt u h.2) ≤
          max (layConst65 (sLayPt ℓ Pt t h.1)) (layConst65 (sLayPt ℓ Pt u h.2)) := le_max_right _ _
      simp only [sLayPtCap, ndesSumCap, sLayPt, layConst65, layEnc, List.length_cons] at ih ⊢; omega
  | .list _, _, hn, _ => Bool.noConfusion hn
  | .tbl _, h, _, _ => h.elim

private theorem keep_regFp_regSt_tight :
    ∀ i : Fin numRegs, (i = regFp ∨ i = regSt) →
      ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  rintro i (rfl | rfl) <;> decide

section TightDes65Spec

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Tight `sLayPt_desFOKN_fpSt` (`67`-slope `ndesTD65`) on list-free `adm` types. -/
theorem sLayPt_desFOKN_fpSt_tight {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hnl : tyNoList t = true)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (fun i => i = regFp ∨ i = regSt) t
      (ndesTD65 (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
        ValFitsW w (aEnc ℓ Pt) t v) :=
  ndes_desFOKN_65 (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha))
    ((noListLay_sLayPt_eq t (adm_noTbl t ha)).trans hnl) hw M p o hb
    regC regQ regT regX (fun i => i = regFp ∨ i = regSt) _ nwRegs_regC_regQ regX_ne_regHp
    keep_regFp_regSt_tight
    (fun _ v ⟨hbs, hvf⟩ => ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v, hvf⟩) hc

/-- **Tight `67`-slope `DesFOKN` wrapper** around `sLayPtDesCodeCap` on list-free `adm` types. -/
theorem sLayPt_desFOKN_clamp_tight {w capNat : ℕ}
    (hw : 0 < w) (hcapNat : Fits w capNat)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hnl : tyNoList t = true)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (sLayPtDesCodeCap w hw capNat t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLenCap w hw capNat t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t
      (ndesTD65 (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => ∃ y,
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) y ∧
        Fits w bs.length ∧
        v = clampNat capNat t (adm_noTbl t ha) y) :=
  sLayPt_desFOKN_clamp_gen (spec := spec) hw hcapNat hPt t ha
    (ndesTD65 (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
    (fun y => by
      have hcost := sLayPtCap_cost_65 (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw t
        (adm_noTbl t ha) hnl y
      unfold ndesTD65; omega)
    M p o hb hc

end TightDes65Spec

end TightDes65Pt

end TightDes65

/-! ## 2. Tight `Phase.DesOK` (`67 * |encode q|`) and Arm-Split `SerNatOKP` (`96 * |bits r|`) -/

section TightPhaseCodecs

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

section TightPhaseDes

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Tight `Phase.DesOK` for `phaseDesAssoc5Code` on list-free `sumL5`. -/
theorem phaseDesAssoc5Code_desOK_tight [Zero Pt] {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (Q0 Q1 Q2 Q3 Q4 : Ty (atomicSig ℓ Pt))
    (ha : adm ℓ Pt (sumL5 Q0 Q1 Q2 Q3 Q4) = true)
    (hnl : tyNoList (sumL5 Q0 Q1 Q2 Q3 Q4) = true)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → (sumR5 Q0 Q1 Q2 Q3 Q4).denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ vL : (sumL5 Q0 Q1 Q2 Q3 Q4).denote,
      assoc5Val vL = vR ∧
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL5 Q0 Q1 Q2 Q3 Q4) (adm_noTbl _ ha)) vL ∧
      ValFitsW w (aEnc ℓ Pt) (sumL5 Q0 Q1 Q2 Q3 Q4) vL ∧
      4 + ndesTD65 (sLayPt ℓ Pt (sumL5 Q0 Q1 Q2 Q3 Q4) (adm_noTbl _ ha)) w bs.length + 78 ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (phaseDesAssoc5Code w hw Q0 Q1 Q2 Q3 Q4 (adm_noTbl _ ha) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesAssoc5Len w hw Q0 Q1 Q2 Q3 Q4 (adm_noTbl _ ha)) hb T
      (sumR5 Q0 Q1 Q2 Q3 Q4) In :=
  desOK_of_desFOKN_assoc5 hw Q0 Q1 Q2 Q3 Q4 (adm_noTbl _ ha) M p o hb T _ _ In hc
    (fun hdes => sLayPt_desFOKN_fpSt_tight hw hPt (sumL5 Q0 Q1 Q2 Q3 Q4) ha hnl M p (o + 4) hb hdes)
    (fun bs vR hvR => let ⟨vL, hEq, hbs, hvf, hT⟩ := hIn bs vR hvR; ⟨vL, hEq, ⟨hbs, hvf⟩, hT⟩)
    hT3

/-- Tight `Phase.DesOK` for `phaseDesAssoc6Code` on list-free `sumL6`. -/
theorem phaseDesAssoc6Code_desOK_tight [Zero Pt] {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (ha : adm ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) = true)
    (hnl : tyNoList (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) = true)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → (sumR6 Q0 Q1 Q2 Q3 Q4 Q5).denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ vL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).denote,
      assoc6Val vL = vR ∧
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) vL ∧
      ValFitsW w (aEnc ℓ Pt) (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) vL ∧
      4 + ndesTD65 (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) w bs.length + 104 ≤ T)
    (hT3 : 3 ≤ T)
    (hc : BlockAt p o (phaseDesAssoc6Code w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha) o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesAssoc6Len w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha)) hb T
      (sumR6 Q0 Q1 Q2 Q3 Q4 Q5) In :=
  desOK_of_desFOKN_assoc6 hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha) M p o hb T _ _ In hc
    (fun hdes =>
      sLayPt_desFOKN_fpSt_tight hw hPt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) ha hnl M p (o + 4) hb hdes)
    (fun bs vR hvR => let ⟨vL, hEq, hbs, hvf, hT⟩ := hIn bs vR hvR; ⟨vL, hEq, ⟨hbs, hvf⟩, hT⟩)
    hT3

end TightPhaseDes

theorem fig8SmQL_layConst65_le [Zero Pt] :
    layConst65 (sLayPt ℓ Pt (fig8SmQL ℓ Pt) (adm_noTbl _ fig8SmQL_adm)) ≤ 2000 := by
  rw [layConst65_sLayPt_eq _ _ fig8SmQL_adm]; simp only [sLayPtC65]; omega

theorem fig8SmDFQL_layConst65_le [Zero Pt] :
    layConst65 (sLayPt ℓ Pt (fig8SmDFQL ℓ Pt) (adm_noTbl _ fig8SmDFQL_adm)) ≤ 2000 := by
  rw [layConst65_sLayPt_eq _ _ fig8SmDFQL_adm]; simp only [sLayPtC65]; omega

section TightPhaseStep

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **Tight `67`-slope `Phase.DesOK` for `(fig8SmCodec ℓ Pt).Q` on `fig8SmCodecCode`.** -/
theorem fig8SmCodecCode_step_desOK_tight [Zero Pt] {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb tD tS : Nat) (Q_in : (Fig8G Pt ℓ).Domain → Prop)
    (hQ : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
      Fits w (BitCodec.encode t).length ∧
      67 * (BitCodec.encode t).length + w + 2098 ≤ tD)
    (htD3 : 3 ≤ tD)
    (hc : BlockAt p o ((fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).des
      (fig8SmCodec ℓ Pt).Q o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      ((fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).desLen (fig8SmCodec ℓ Pt).Q) hb tD
      (fig8SmCodec ℓ Pt).Q
      (fun bs vR => ∃ t : (Fig8G Pt ℓ).Domain,
        Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodec ℓ Pt).qenc t) :=
  phaseDesAssoc5Code_desOK_tight (spec := spec) hw hPt _ _ _ _ _ fig8SmQL_adm rfl M p o hb tD _
    (fun bs _ ⟨t, hqt, hbs, hvR⟩ => by
      obtain ⟨hnf, hfit, htBound⟩ := hQ t hqt
      have hlay := (fig8SmQL_layEnc (ℓ := ℓ) (Pt := Pt) t).symm
      have hC := fig8SmQL_layConst65_le (ℓ := ℓ) (Pt := Pt)
      refine ⟨fig8SmQLOfQ t, hvR ▸ assoc5Val_fig8SmQLOfQ t, hbs.trans hlay,
        valFitsW_of_natLeavesFit_and_len (fig8SmQL ℓ Pt) (adm_noTbl _ fig8SmQL_adm)
          (fig8SmQLOfQ t) (natLeavesFit_fig8SmQLOfQ t hnf) (by rwa [← hlay]), ?_⟩
      dsimp only [ndesTD65]; dsimp only [fig8SmQL] at hC; rw [hbs]; omega)
    htD3 hc

/-- **Tight `67`-slope `Phase.DesOK` for `(fig8SmCodecDF ℓ Pt).Q` on `fig8SmDFCodecCode`
(reusable directly by `OuterDFSlice`).** -/
theorem fig8SmDFCodecCode_step_desOK_tight [Zero Pt] {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb tD tS : Nat) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (hQ : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      Fits w (BitCodec.encode t).length ∧
      67 * (BitCodec.encode t).length + w + 2124 ≤ tD)
    (htD3 : 3 ≤ tD)
    (hc : BlockAt p o ((fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).des
      (fig8SmCodecDF ℓ Pt).Q o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o
      ((fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).desLen (fig8SmCodecDF ℓ Pt).Q) hb tD
      (fig8SmCodecDF ℓ Pt).Q
      (fun bs vR => ∃ t : (Fig8DFG Pt ℓ).Domain,
        Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodecDF ℓ Pt).qenc t) :=
  phaseDesAssoc6Code_desOK_tight (spec := spec) hw hPt _ _ _ _ _ _ fig8SmDFQL_adm rfl M p o hb tD _
    (fun bs _ ⟨t, hqt, hbs, hvR⟩ => by
      obtain ⟨hnf, hfit, htBound⟩ := hQ t hqt
      have hlay := (fig8SmDFQL_layEnc (ℓ := ℓ) (Pt := Pt) t).symm
      have hC := fig8SmDFQL_layConst65_le (ℓ := ℓ) (Pt := Pt)
      refine ⟨fig8SmDFQLOfQ t, hvR ▸ assoc6Val_fig8SmDFQLOfQ t, hbs.trans hlay,
        valFitsW_of_natLeavesFit_and_len (fig8SmDFQL ℓ Pt) (adm_noTbl _ fig8SmDFQL_adm)
          (fig8SmDFQLOfQ t) (natLeavesFit_fig8SmDFQLOfQ t hnf) (by rwa [← hlay]), ?_⟩
      dsimp only [ndesTD65]; dsimp only [fig8SmDFQL] at hC; rw [hbs]; omega)
    htD3 hc

end TightPhaseStep

/-- Arm-split step bound for `fig8SmRSerCode`: `48 * |bits r|` (`96 * |bits r|` after `2 *`) on
arms 0 and 1, and `(9 * w + 160) * |bits r|` only on arm 2 (`.cr`). -/
@[expose] def fig8SmRTSerBound (w : Nat) (r : (fig8SmCodec ℓ Pt).R.denote) : Nat :=
  match r with
  | .inl ct? =>
      2 * (11 + (48 * ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length + 512))
  | .inr (.inl rr?) =>
      2 * (11 + (48 * ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl rr?))).length + 512))
  | .inr (.inr st?) =>
      2 * (11 + ((9 * w + 160) *
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr st?))).length + 512))

theorem fig8SmRTSer_time_le_arm0 (w : Nat) (ct? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) :
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).time (.inl ct?) ≤
      48 * ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length + 512 := by
  have h1 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.opt fig8CtT) rfl [true] ct?
  have hc : flatTimeConst (Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) [true] ≤ 450 :=
    Nat.le_of_ble_eq_true rfl
  have hnav : (navCode ([] : List Bool)).length = 1 := rfl
  dsimp only [fig8SmRTSer, tser4UntaggedSum, ofTSerI, ofNSerI, Fig8PhaseCodecs.flatNSer]
  rw [hnav]; omega

theorem fig8SmRTSer_time_le_arm1 (w : Nat)
    (rr? : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote) :
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).time (.inr (.inl rr?)) ≤
      48 * ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl rr?))).length + 512 := by
  have h1 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    (.opt (smRrT (.prod lpubT PlainT))) rfl ([true] ++ [true]) rr?
  have hc : flatTimeConst (Ty.opt (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))
      ([true] ++ [true]) ≤ 500 := Nat.le_of_ble_eq_true rfl
  have hnav0 : (navCode ([] : List Bool)).length = 1 := rfl
  have hnav1 : (navCode ([] ++ [true])).length = 3 := rfl
  dsimp only [fig8SmRTSer, tser4UntaggedSum, ofTSerI, ofNSerI, Fig8PhaseCodecs.flatNSer]
  rw [hnav0, hnav1]; omega

/-- **Arm-split `SpkExtCode.SerNatOKP` for `fig8SmRSerCode`** (`96 * |bits r|` on arms 0/1,
`(18 * w + 320) * |bits r|` only on `.cr` arm 2). -/
theorem fig8SmRSerCode_serNatOKP_split {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : (fig8SmCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ r, P r → fig8SmRTSerBound (ℓ := ℓ) (Pt := Pt) w r ≤ tS)
    (hc : BlockAt p o (fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o (fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w)
      HB Hmax tS (fig8SmCodec ℓ Pt).R P Extra
      (fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) :=
  serNatOKP_of_nwTSer4Code (spec := spec) hw (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w)
    (fun r hr => by
      have hb := htS r hr
      rcases r with ct? | (rr? | st?)
      · have h0 := fig8SmRTSer_time_le_arm0 (ℓ := ℓ) (Pt := Pt) w ct?
        dsimp only [fig8SmRTSerBound] at hb; omega
      · have h1 := fig8SmRTSer_time_le_arm1 (ℓ := ℓ) (Pt := Pt) w rr?
        dsimp only [fig8SmRTSerBound] at hb; omega
      · have h2 := fig8SmRTSer_time_le (ℓ := ℓ) (Pt := Pt) w (.inr (.inr st?))
        dsimp only [fig8SmRTSerBound] at hb; omega)
    hc

end TightPhaseCodecs

/-! ## 3. Answer-Cap-Evaluated `PrimOKC` and Tight `QueryCode`s -/

export Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (queryPrimOKN_clamp_cap)

section TightQueryCodecs

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

section TightQueryPrim

variable {ιW : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

/-- Tag-local `PrimOKC` on `sLayPtDesCode` evaluating `ndesTD` at `cap` (answer suffix cap) instead
of `Lx = |query| + cap`. -/
theorem sessTag_primOKC_at_cap {w cap : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (M : RAMMacros)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (hAg : ∀ x y, A g x y ↔ sessWireAnsA hI cap g x y)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hno : layNoNatTag
      (sLay ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) =
      true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y,
      primAddAnsBits
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt
            ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) y) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCode w hw0 (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap + 12) := by
  intro J_base B J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  exact queryPrimOKN_clamp_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
    (A := A) (A₀ := sessWireAnsA hI cap) (capAns := fun _ => cap)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v =>
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) v ∧ Fits w bs.length)
    hw0 (g : J_re.Tag) (fun _ y => y)
    (fun x y hy => ⟨(hAg x y).mp hy, rfl⟩) (fun x y hy0 => (hAg x y).mpr hy0)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCode_length w hw0 (J_base.cod g) (adm_noTbl _ ha)) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 M p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧ n = (BitCodec.encode (B.toQ g x)).length
      rw [← hbits x]; exact ⟨hws, hn⟩)
    (fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ [])
    (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI M p o hblk)
    (fun p o hb hblk =>
      sLayPt_desFOKN_of_fits hw0 hPt (J_base.cod g)
        ha ((layNoNatTag_sLayPt (J_base.cod g) (adm_noTbl _ ha)).trans hno) M p o hb hblk)
    (fun x y hy0 =>
      ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
        ⟨(hlay x y).trans (sLayPt_layEnc_eq_sLay (J_base.cod g) (adm_noTbl _ ha) y).symm,
          fits_mono hcap hy0⟩,
        hy0, sessWire_pair_split hSplitW hI g x y⟩)
    (fun x y hy0 => by
      change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤ (BitCodec.encode (B.toQ g x)).length + cap
      rw [sessWire_pair_split hSplitW hI g x y, List.length_append]
      exact Nat.add_le_add_left hy0 _)
    (fun _ _ _ => le_rfl) (ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w)

/-- Tag-local `PrimOKC` on `sLayPtDesCodeCap` with tight `67 * cap` (`ndesTD65`) on list-free
challenger tags and `ndesTD ... cap` on list-bearing challenger tags. -/
theorem sessTag_primOKC_capNat_tight {w cap capNat : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (M : RAMMacros)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hAg : ∀ x y, A g x y ↔
      sessWireAnsA hI cap g x y ∧
        ValFitsW w (aEnc ℓ Pt) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y ∧
        NatLeavesLt (capNat + 1) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y)
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y,
      primAddAnsBits
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt
            ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) y) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    let tDes := if tyNoList (J_base.cod g) = true then
        ndesTD65 (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap
      else
        ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap
    PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 + tDes + 12) := by
  intro J_base B J_re BR tDes
  let _ := BR.domCodec; let _ := BR.pairCodec
  let hnt := adm_noTbl (J_base.cod g) ha
  let tDesFn : ℕ → ℕ :=
    if tyNoList (J_base.cod g) = true then ndesTD65 (sLayPt ℓ Pt (J_base.cod g) hnt) w
    else ndesTD (sLayPt ℓ Pt (J_base.cod g) hnt) w
  have htDesEq : tDes = tDesFn cap := by dsimp only [tDes, tDesFn]; split_ifs <;> rfl
  rw [htDesEq]
  exact Fig8ChallCodecs.sessTag_primOKC_capNat_gen hw0 hcap hcapNat hPt hLawful hSplitW hI (A := A)
    M g ha hAg S0 hbits hlay tDesFn
    (fun y => by
      dsimp only [tDesFn]
      split_ifs with hnl
      · have hcost := sLayPtCap_cost_65 (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw0
          (J_base.cod g) hnt hnl y
        dsimp only [J_base, sessBaseIface, hnt, ndesTD65] at hcost ⊢; omega
      · have hcost := Fig8ChallCodecs.sLayPtCap_cost (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw0
          (J_base.cod g) hnt y
        unfold ndesTD; nlinarith [hcost])
    (by
      dsimp only [tDesFn]
      split_ifs
      · exact ndesTD65_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w
      · exact ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w)

end TightQueryPrim

/-- Primitive-tag entry evaluating `ndesTD` at `cap` (keeping `gQ`, `lQ`, `rQ` definitionally
equal to `mkSessPrimTagCode` / `mkSessPrimTagCodePt`). -/
@[expose] def primTagXQCap {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (w cap : ℕ)
    {g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    (S0 : NSerI w (aEnc ℓ Pt) regQ ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hcod : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) : ℕ :=
  let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
  let codT := (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g
  let Lx := (BitCodec.encode (B.toQ g x)).length + cap
  2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD (sLayPt ℓ Pt codT hcod) w cap + 12

/-- Tight `mkSessQueryCodeOfChal` with `gQ`, `lQ`, `rQ` definitionally equal to
`mkSessQueryCodeOfChal` and `XQ` evaluating primitive-answer `ndesTD` at `cap`. -/
@[expose] def mkSessQueryCodeOfChal_cap {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ) (chalQC : QueryCode I) :
    QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  let base := mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hI w hw0 cap chalQC
  let xq : (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → ℕ
    | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ =>
        primTagXQCap hI w cap (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ =>
        primTagXQCap hI w cap (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (symCod_adm o))
    | Sum.inl ⟨.inl (.inl (.inr o)), _⟩ =>
        primTagXQCap hI w cap (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (grpCod_adm o))
    | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ =>
        primTagXQCap hI w cap (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩ =>
        primTagXQCap hI w cap
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) trivial
    | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩ =>
        primTagXQCap hI w cap
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) trivial
    | Sum.inl ⟨.inr o, _⟩ =>
        if ho : spqrOpFlat o = true then
          primTagXQCap hI w cap
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
            (adm_noTbl _ (spqrCod_adm o))
        else fun _ => 0
    | Sum.inr (Sum.inl ⟨.base .pt, _⟩) =>
        primTagXQCap hI w cap (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inr (Sum.inl ⟨.bool, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.index _, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv128, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv256, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv512, h⟩) => nomatch h
    | Sum.inr (Sum.inr g₀) => chalQC.XQ g₀
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := xq }

section TightQueryOkOn

variable {ιW : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

/-- **Universal primitive-tag `QueryCodeOKOn` for `mkSessQueryCodeOfChal_cap`.** -/
theorem mkSessQueryCodeOfChal_cap_okOn_at {w cap B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hI : WireBij W I)
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (hAprim : ∀ g x y, (∀ g₀, g ≠ .inr (.inr g₀)) → (A g x y ↔ sessWireAnsA hI cap g x y))
    (chalQC : QueryCode I) (M : RAMMacros)
    (hChal : ∀ g₀ : I.Tag,
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      letI := BR.domCodec
      letI := BR.pairCodec
      PrimOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        w M (aEnc ℓ Pt) A
        (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)
        (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
        (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
        (fun x => B * J_re.qCost (.inr (.inr g₀)) + chalQC.XQ g₀ x)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) g = true)
      (reSampQC f (mkSessQueryCodeOfChal_cap hI w hw0 cap chalQC)) := by
  intro f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  have mkPrim := fun (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
      (hNe : ∀ g₀, g ≠ .inr (.inr g₀))
      (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
      (hno : layNoNatTag (sLay ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g)
        (adm_noTbl _ ha)) = true)
      (S0 : NSerI w (aEnc ℓ Pt) regQ ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
      (hbits : ∀ x, S0.bits x =
        BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
      (hlay : ∀ x y, primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := W)
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g)
          (adm_noTbl _ ha)) y) =>
    PrimOKC.mono_time
      (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hw0 hcap hPt hLawful hSplitW hI M g
        (fun x y => hAprim g x y hNe) ha hno S0 hbits hlay)
      (fun _ => Nat.le_add_left _ (B * J_re.qCost g))
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) hU
  · exact nomatch h
  · exact mkPrim (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩)
      (fun _ hc => nomatch hc) rfl rfl
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (fun _ y => (sLay_layEnc PK _ y).symm)
  · exact mkPrim (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      (fun _ hc => nomatch hc) (symCod_adm o) (by cases o <;> rfl)
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (fun _ y => (symCod_layEnc o _ y).symm)
  · exact mkPrim (.inl ⟨.inl (.inl (.inr o)), h⟩)
      (fun _ hc => nomatch hc) (grpCod_adm o) (by cases o <;> rfl)
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (fun _ y => (grpCod_layEnc o _ y).symm)
  · exact mkPrim (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) (fun _ hc => nomatch hc) rfl rfl
      (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (fun _ y => (sLay_layEnc (.opt PtT) _ y).symm)
  · cases o with
    | decEncCheck =>
        exact mkPrim (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) (fun _ hc => nomatch hc) rfl rfl
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
          (fun _ y => (sLay_layEnc .bool _ y).symm)
    | checkRatchetKeyOnCurve =>
        exact mkPrim (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩)
          (fun _ hc => nomatch hc) rfl rfl
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
          (fun _ y => (sLay_layEnc .bool _ y).symm)
  · have ho : spqrOpFlat o = true := hU
    dsimp only [reSampQC, mkSessQueryCodeOfChal_cap, mkSessQueryCodeOfChal]
    simp only [ho, ↓reduceDIte]
    exact mkPrim (.inl ⟨.inr o, h⟩) (fun _ hc => nomatch hc) (spqrCod_adm o) (by cases o <;> rfl)
      (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
      (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
      (fun _ y => (spqrCod_layEnc o _ y).symm)
  · rcases s with _ | _ | (_ | _ | _ | _) <;> try (cases h; done)
    exact mkPrim (.inr (.inl ⟨.base .pt, h⟩)) (fun _ hc => nomatch hc) rfl rfl
      (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
      (fun _ y => (sLay_layEnc PtT _ y).symm)
  · exact hChal g₀

end TightQueryOkOn

/-- Tight all-tag `mkSessQueryCodeAll` (including `.spqr .spqrChainAddEpoch` for `OuterDFSlice`),
with `gQ`, `lQ`, `rQ` definitionally equal to `mkSessQueryCodeAll` and `XQ` evaluating
primitive-answer `ndesTD` at `primCap`. -/
@[expose] def mkSessQueryCodeAll_cap {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (w : ℕ) (hw0 : 0 < w) (primCap : ℕ) (chalQC : QueryCode I) :
    QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  let base := mkSessQueryCodeAll (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hI w hw0 primCap chalQC
  let xq : (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → ℕ
    | Sum.inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ =>
        primTagXQCap hI w primCap (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ =>
        primTagXQCap hI w primCap (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (symCod_adm o))
    | Sum.inl ⟨.inl (.inl (.inr o)), _⟩ =>
        primTagXQCap hI w primCap (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
          (adm_noTbl _ (grpCod_adm o))
    | Sum.inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ =>
        primTagXQCap hI w primCap (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inl ⟨.inl (.inr (.inr .decEncCheck)), _⟩ =>
        primTagXQCap hI w primCap
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) trivial
    | Sum.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), _⟩ =>
        primTagXQCap hI w primCap
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) trivial
    | Sum.inl ⟨.inr o, _⟩ =>
        if ho : spqrOpFlat o = true then
          primTagXQCap hI w primCap
            (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
            (adm_noTbl _ (spqrCod_adm o))
        else
          match o, ho with
          | .spqrChainAddEpoch, _ =>
              primTagXQCap hI w primCap
                (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
                (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))
    | Sum.inr (Sum.inl ⟨.base .pt, _⟩) =>
        primTagXQCap hI w primCap (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) trivial
    | Sum.inr (Sum.inl ⟨.bool, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.index _, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv128, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv256, h⟩) => nomatch h
    | Sum.inr (Sum.inl ⟨.base .bv512, h⟩) => nomatch h
    | Sum.inr (Sum.inr g₀) => chalQC.XQ g₀
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := xq }

section TightQueryAllOk

variable {ιW : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

/-- **Universal all-tag `QueryCodeOKOn` for `mkSessQueryCodeAll_cap`.** -/
theorem mkSessQueryCodeAll_cap_ok {w primCap B : ℕ} (hw0 : 0 < w) (hprimCap : Fits w primCap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hI : WireBij W I)
    (A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hAprimL : ∀ g₁ x y, A (.inl g₁) x y ↔ sessWireAnsA hI primCap (.inl g₁) x y)
    (hAprimR : ∀ g₂ x y, A (.inr (.inl g₂)) x y ↔ sessWireAnsA hI primCap (.inr (.inl g₂)) x y)
    (chalQC : QueryCode I) (M : RAMMacros)
    (hChal : ChalTargetPrimOK (B := B) hw0 hI A chalQC M) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A B (fun _ => True)
      (reSampQC f (mkSessQueryCodeAll_cap hI w hw0 primCap chalQC)) := by
  intro f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  have hFlat := mkSessQueryCodeOfChal_cap_okOn_at (B := B) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hw0 hprimCap hPt hLawful hSplitW hI
    (fun g x y hg => by
      rcases g with g₁ | (g₂ | g₀)
      · exact hAprimL g₁ x y
      · exact hAprimR g₂ x y
      · exact absurd rfl (hg g₀))
    chalQC M hChal.chal_ok
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) _
  · exact nomatch h
  · exact hFlat _ rfl
  · exact hFlat _ rfl
  · exact hFlat _ rfl
  · exact hFlat _ rfl
  · cases o <;> exact hFlat _ rfl
  · by_cases ho : spqrOpFlat o = true
    · have hF := hFlat (.inl ⟨.inr o, h⟩) ho
      dsimp only [reSampQC, mkSessQueryCodeOfChal_cap, mkSessQueryCodeOfChal,
        mkSessQueryCodeAll_cap, mkSessQueryCodeAll] at hF ⊢
      simp only [ho, ↓reduceDIte] at hF ⊢; exact hF
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      exact PrimOKC.mono_time
        (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 hprimCap hPt hLawful hSplitW hI M
          (.inl ⟨.inr .spqrChainAddEpoch, h⟩) (hAprimL _) (spqrCod_adm .spqrChainAddEpoch) rfl
          (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (fun _ y => (spqrCod_layEnc .spqrChainAddEpoch _ y).symm))
        (fun _ => Nat.le_add_left _ _)
  · rcases s with _ | _ | (_ | _ | _ | _) <;> try (cases h; done)
    exact hFlat _ rfl
  · exact hChal.chal_ok g₀

/-- Closed all-tag `RedGenOK1` at `B = 35` for `mkSessQueryCodeAll_cap`. -/
theorem sessRedGenOK1_allTags_cap {w primCap : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hprimCap : Fits w primCap) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hI : WireBij W I)
    (A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hAprimL : ∀ g₁ x y, A (.inl g₁) x y ↔ sessWireAnsA hI primCap (.inl g₁) x y)
    (hAprimR : ∀ g₂ x y, A (.inr (.inl g₂)) x y ↔ sessWireAnsA hI primCap (.inr (.inl g₂)) x y)
    (chalQC : QueryCode I)
    (hChal : ChalTargetPrimOK (w := w) (B := 35)
      (Nat.lt_of_lt_of_le (by decide : 0 < 64) hw64) hI A chalQC RAMMacros.none)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessUnliftedOpB o = true) R) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hw64
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) A
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (mkSessQueryCodeAll_cap hI w hw0 primCap chalQC)))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  intro hw0 f
  have hAllU : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {Γ' : List (Ty S')} {t' : Ty S'} (cm : Comp O' I' Γ' t'),
      QueriesIn (fun _ : I'.Tag => True) cm := by
    intro _ _ _ _ _ _ _ cm
    induction cm with
    | ret _ | sample _ _ | query _ _ => trivial
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        exact ⟨ih1, ih2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | foldM _ _ _ _ ih
    | consumeFirstM _ _ _ _ ih => exact ih
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 hI
    (mkSessQueryCodeAll_cap hI w hw0 primCap chalQC) (fun _ => True) R hOps
    ⟨hAllU _, hAllU _, hAllU _⟩
    (mkSessQueryCodeAll_cap_ok hw0 hprimCap hPt hLawful hSplitW hI A hAprimL hAprimR chalQC
      RAMMacros.none hChal)

end TightQueryAllOk

/-- Tight challenger `QueryCode` for `ckaTargetIface` (`CkaG Pt`), keeping `gQ`, `lQ`, `rQ`
definitionally equal to `ckaSessQueryCode`. -/
@[expose] def ckaSessQueryCode_tight (w : ℕ) (hw0 : 0 < w) (cap : ℕ) :
    QueryCode (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) :=
  let baseChal := Fig8ExtCode.mkNativeChalQueryCode (ckaWireBij ℓ Pt) ckaCod_adm w hw0 cap
    (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
  let chal : QueryCode (ckaTargetIface ℓ Pt) :=
    { gQ := baseChal.gQ, lQ := baseChal.lQ, rQ := baseChal.rQ,
      XQ := fun g₀ x =>
        let S0 := ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
        let Lx := (BitCodec.encode (.inr ((ckaWireBij ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + CkaG Pt).Domain)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt ((ckaTargetIface ℓ Pt).cod g₀) (adm_noTbl _ (ckaCod_adm g₀))) w cap +
          12 }
  mkSessQueryCodeOfChal_cap (ckaWireBij ℓ Pt) w hw0 cap chal

theorem ckaSessQueryCode_tight_okOn [Inhabited Pt] {w cap B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (sessWireAnsA (ckaWireBij ℓ Pt) cap) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) g = true)
      (reSampQC f (ckaSessQueryCode_tight w hw0 cap)) := by
  intro f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  refine mkSessQueryCodeOfChal_cap_okOn_at hw0 hcap hPt (cka_primAdd_domain ℓ Pt hLawfulPt)
    ckaG_sigma_split (ckaWireBij ℓ Pt) (fun _ _ _ _ => Iff.rfl) _ M fun g₀ => ?_
  refine PrimOKC.mono_time
    (sessTag_primOKC_at_cap hw0 hcap hPt (cka_primAdd_domain ℓ Pt hLawfulPt) ckaG_sigma_split
      (ckaWireBij ℓ Pt) M (.inr (.inr g₀)) (fun _ _ => Iff.rfl)
      (ckaCod_adm g₀) (by cases g₀ <;> rfl)
      (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (ckaChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀) ?_)
    (fun _ => Nat.le_add_left _ _)
  intro _ y
  cases g₀ with
  | send | sendBad | chall | receive =>
      exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) _ _ y).symm
  | corr =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ckaStT) _ ckaStOfV
        (sLay_ckaSt_layEnc _) y).symm

theorem fig8RedGenOK1_cka_tight [Inhabited Pt] {w cap : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hcap : Fits w cap) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (sessWireAnsA (ckaWireBij ℓ Pt) cap)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (ckaSessQueryCode_tight w hw0 cap)))
      (reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (ckaWireBij ℓ Pt)
    (ckaSessQueryCode_tight w hw0 cap) (fun g => sessFlatTag g = true) (fig8ToSessOps K decT R₀)
    (fig8ToSessOps_redOps K decT hOps) (reSamp_liftFig8_queriesIn_flat f R₀)
    (ckaSessQueryCode_tight_okOn hw0 hcap hLawfulPt hPt RAMMacros.none)

/-- Tight challenger `QueryCode` for `prngTargetIface` (`PrngG Pt`), keeping `gQ`, `lQ`, `rQ`
definitionally equal to `prngSessQueryCode`. -/
@[expose] def prngSessQueryCode_tight (w : ℕ) (hw0 : 0 < w) (cap : ℕ) :
    QueryCode (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) :=
  let baseChal := Fig8ExtCode.mkNativeChalQueryCode (prngWireBij ℓ Pt) prngCod_adm w hw0 cap
    (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
  let chal : QueryCode (prngTargetIface ℓ Pt) :=
    { gQ := baseChal.gQ, lQ := baseChal.lQ, rQ := baseChal.rQ,
      XQ := fun g₀ x =>
        let S0 := prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
        let Lx := (BitCodec.encode (.inr ((prngWireBij ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt ((prngTargetIface ℓ Pt).cod g₀) (adm_noTbl _ (prngCod_adm g₀))) w
            cap + 12 }
  mkSessQueryCodeOfChal_cap (prngWireBij ℓ Pt) w hw0 cap chal

theorem prngSessQueryCode_tight_okOn {w cap B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (sessWireAnsA (prngWireBij ℓ Pt) cap) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt) g = true)
      (reSampQC f (prngSessQueryCode_tight w hw0 cap)) := by
  intro f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  refine mkSessQueryCodeOfChal_cap_okOn_at hw0 hcap hPt (prng_primAdd_domain ℓ Pt hLawfulPt)
    prngG_sigma_split (prngWireBij ℓ Pt) (fun _ _ _ _ => Iff.rfl) _ M fun g₀ => ?_
  refine PrimOKC.mono_time
    (sessTag_primOKC_at_cap hw0 hcap hPt (prng_primAdd_domain ℓ Pt hLawfulPt)
      prngG_sigma_split (prngWireBij ℓ Pt) M (.inr (.inr g₀)) (fun _ _ => Iff.rfl)
      (prngCod_adm g₀) (by cases g₀ <;> rfl)
      (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
      (fun _ y => by cases g₀ <;> exact (sLay_layEnc _ _ y).symm))
    (fun _ => Nat.le_add_left _ _)

theorem fig8RedGenOK1_prng_tight {w cap : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hcap : Fits w cap) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (sessWireAnsA (prngWireBij ℓ Pt) cap)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (prngSessQueryCode_tight w hw0 cap)))
      (reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (prngWireBij ℓ Pt)
    (prngSessQueryCode_tight w hw0 cap) (fun g => sessFlatTag g = true) (fig8ToSessOps K decT R₀)
    (fig8ToSessOps_redOps K decT hOps) (reSamp_liftFig8_queriesIn_flat f R₀)
    (prngSessQueryCode_tight_okOn hw0 hcap hLawfulPt hPt RAMMacros.none)

omit [DecidableEq Pt] in
/-- Tight challenger `QueryCode` for `fsaeadHeaderIface` (`FsG Pt ℓ`): `67 * capTag g₀` on all 5
list-free tags (`.send`, `.chall`, `.crS`, `.dl`, `.ij`) and `ndesTD ... (capTag .cr)` on `.cr`. -/
@[expose] def fsChalQC_tight (w : ℕ) (hw0 : 0 < w) (capTag : FSAEADTag → ℕ)
    (capNat : ℕ := fsCapNat) : QueryCode (fsaeadHeaderIface ℓ Pt) :=
  let base := fsChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ,
    XQ := fun g₀ x =>
      let S0 := fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
      let codT := (fsaeadHeaderIface ℓ Pt).cod g₀
      let hnt := adm_noTbl _ (fsaeadHeaderCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
      let Lx := (BitCodec.encode (.inr (fsHdrToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length + capTag g₀
      let tDes := if tyNoList codT = true then
          ndesTD65 (sLayPt ℓ Pt codT hnt) w (capTag g₀)
        else
          ndesTD (sLayPt ℓ Pt codT hnt) w (capTag g₀)
      2 * (5 + S0.time x + 5) + Lx + 4 + tDes + 12 }

@[expose] def fsSessQueryCode_tight (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ) (capTag : FSAEADTag → ℕ)
    (capNat : ℕ := fsCapNat) :
    QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
  mkSessQueryCodeOfChal_cap (fsaeadHeaderWireBij ℓ Pt) w hw0 capPrim
    (fsChalQC_tight w hw0 capTag capNat)

theorem fsChalQC_tight_ok {w capPrim capNat B : ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_at w capPrim capTag capNat) (fsChalQC_tight w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR
    let _ := BR.domCodec; let _ := BR.pairCodec
    have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain :=
      lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
    exact PrimOKC.mono_time
      (sessTag_primOKC_capNat_tight hw0 (hcapTag g₀) hcapNat hPt hL fsG_sigma_split
        (fsaeadHeaderWireBij ℓ Pt) (A := fsChalAnsA_at w capPrim capTag capNat) M (.inr (.inr g₀))
        (fsaeadHeaderCod_adm g₀) (fun _ _ => Iff.rfl)
        (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
        (fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀) (fsHdrAns_layEnc g₀))
      (fun _ => Nat.le_add_left _ _)

theorem fsSessQueryCode_tight_okOn {w capPrim capNat B : ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapPrim : Fits w capPrim) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fsChalAnsA_at w capPrim capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
      (reSampQC f (fsSessQueryCode_tight w hw0 capPrim capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_cap_okOn_at hw0 hcapPrim hPt hL fsG_sigma_split
    (fsaeadHeaderWireBij ℓ Pt) (fsChalAnsA_at_prim capTag) (fsChalQC_tight w hw0 capTag capNat) M
    (fsChalQC_tight_ok (B := B) hw0 hcapTag hcapNat hLawfulPt hPt M).chal_ok

theorem fig8RedGenOK1_fs_tight {w capPrim capNat : ℕ} {capTag : FSAEADTag → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcapPrim : Fits w capPrim)
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (fsChalAnsA_at w capPrim capTag capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode_tight w hw0 capPrim capTag capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (fsaeadHeaderWireBij ℓ Pt)
    (fsSessQueryCode_tight w hw0 capPrim capTag capNat) (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀) (fig8ToSessOps_redOps K decT hOps)
    (reSamp_liftFig8_queriesIn_flat f R₀)
    (fsSessQueryCode_tight_okOn hw0 hcapPrim hcapTag hcapNat hLawfulPt hPt RAMMacros.none)

omit [DecidableEq Pt] in
/-- Tight challenger `QueryCode` for `fig8SmIface` (`Fig8G Pt ℓ`): `67 * capTag g₀` (`ndesTD65`) on
`.tr`, `.ch`, `.dl`, `.ij` and `(f8ChalQC_at ...).XQ .cr` on `.cr` (`0 * n` slope). -/
@[expose] def f8ChalQC_tight (w : ℕ) (hw0 : 0 < w) (capTag : SMTag → ℕ)
    (capNat : ℕ := fig8CapNat) : QueryCode (fig8SmIface ℓ Pt) :=
  let base := f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  let nonCr (g₀ : SMTag) (hne : g₀ ≠ .cr) (x : ((fig8SmIface ℓ Pt).dom g₀).denote) : ℕ :=
    let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
    let hnt := adm_noTbl _ (fig8Cod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) g₀ hne)
    let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag g₀
    2 * (5 + S0.time x + 5) + Lx + 4 +
      ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) hnt) w (capTag g₀) + 12
  let xq : (g₀ : SMTag) → ((fig8SmIface ℓ Pt).dom g₀).denote → ℕ
    | .tr => nonCr .tr (by decide)
    | .ch => nonCr .ch (by decide)
    | .dl => nonCr .dl (by decide)
    | .ij => nonCr .ij (by decide)
    | .cr => base.XQ .cr
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := xq }

@[expose] def f8SessQueryCode_tight [Inhabited Pt] (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ)
    (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  mkSessQueryCodeOfChal_cap (fig8SmWireBij ℓ Pt) w hw0 capPrim (f8ChalQC_tight w hw0 capTag capNat)

theorem f8ChalQC_tight_ok [Inhabited Pt] {w capPrim capNat B : ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt)
      (fig8ChalAnsA_at w capPrim capTag capNat) (f8ChalQC_tight w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR
    let _ := BR.domCodec; let _ := BR.pairCodec
    have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
      lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
    let hne (g₀ : SMTag) (h : g₀ ≠ .cr) (hnl : tyNoList ((fig8SmIface ℓ Pt).cod g₀) = true) :=
      PrimOKC.mono_time
        (sessTag_primOKC_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag g₀) hcapNat hPt hL fig8G_sigma_split
          (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_at w capPrim capTag capNat) M (.inr (.inr g₀))
          (fig8Cod_adm_ne_cr g₀ h)
          (by cases g₀ <;> first | exact absurd rfl h | exact fun _ _ => Iff.rfl)
          (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
          (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
          (fig8SmAns_layEnc_ne_cr g₀ h))
        (fun x => by
          let Lx := (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
            (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length + capTag g₀
          show _ ≤ B * J_re.qCost (.inr (.inr g₀)) +
            (2 * (5 + (fig8SmChalSer w regQ_ge13 [true] g₀).time x + 5) + Lx + 4 +
              ndesTD65 (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) (adm_noTbl _ (fig8Cod_adm_ne_cr g₀ h)))
                w (capTag g₀) + 12)
          have ht : tyNoList ((sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
              (fig8SmIface ℓ Pt)).cod (.inr (.inr g₀))) = true := hnl
          simp only [ht, ↓reduceIte]
          exact Nat.le_add_left _ _)
    cases g₀ with
    | tr => exact hne .tr (by decide) rfl
    | ch => exact hne .ch (by decide) rfl
    | dl => exact hne .dl (by decide) rfl
    | ij => exact hne .ij (by decide) rfl
    | cr =>
        exact (Fig8ChallCodecs.f8ChalQC_at_ok (B := B) (capPrim := capPrim) hw0 hcapTag hcapNat
          hLawfulPt hPt M).chal_ok .cr

/-! ### Definitional `QueryW` / `QueryL` / `QueryR` Transfer for `fsSessQueryCode_tight` and
`f8SessQueryCode_tight` -/

section TightQueryFields

variable {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

private theorem mkSessQueryCodeOfChal_cap_fields {w cap : ℕ} (hw0 : 0 < w)
    (hI : WireBij W I)
    (c1 c2 : QueryCode I) (hg : c1.gQ = c2.gQ) (hl : c1.lQ = c2.lQ) (hr : c1.rQ = c2.rQ) :
    (mkSessQueryCodeOfChal_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap c1).gQ =
      (mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap c2).gQ ∧
    (mkSessQueryCodeOfChal_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap c1).lQ =
      (mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap c2).lQ ∧
    (mkSessQueryCodeOfChal_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap c1).rQ =
      (mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap c2).rQ := by
  refine ⟨funext ?_, funext ?_, funext ?_⟩ <;>
  · rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀))
    · exact nomatch hh
    · rfl
    · rfl
    · rfl
    · rfl
    · cases o <;> rfl
    · rfl
    · rcases s with _ | _ | (_ | _ | _ | _) <;> first | (cases hh; done) | rfl
    · dsimp only [mkSessQueryCodeOfChal_cap, mkSessQueryCodeOfChal]
      first | exact congrFun hg g₀ | exact congrFun hl g₀ | exact congrFun hr g₀

private theorem queryW_of_chal_fields {w cap N : ℕ} (hw0 : 0 < w)
    (hI : WireBij W I)
    (c1 c2 : QueryCode I) (hg : c1.gQ = c2.gQ) (hl : c1.lQ = c2.lQ) (hr : c1.rQ = c2.rQ)
    (h : QueryW N (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (mkSessQueryCodeOfChal hI w hw0 cap c2))) :
    QueryW N (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (mkSessQueryCodeOfChal_cap hI w hw0 cap c1)) := by
  obtain ⟨hg', hl', hr'⟩ := mkSessQueryCodeOfChal_cap_fields hw0 hI c1 c2 hg hl hr
  refine ⟨fun g => ?_⟩
  have h1 := congrFun hg' g; have h2 := congrFun hl' g; have h3 := congrFun hr' g
  dsimp only [reSampQC] at h1 h2 h3 ⊢; rw [h1, h2, h3]; exact h.1 g

private theorem queryL_clamp_of_chal_fields {w cap C_L : ℕ} (hw0 : 0 < w)
    (hI : WireBij W I)
    (c1 c2 : QueryCode I) (hg : c1.gQ = c2.gQ) (hl : c1.lQ = c2.lQ) (hr : c1.rQ = c2.rQ)
    (h : QueryL C_L (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (clampQueryCode sessSmallTag (mkSessQueryCodeOfChal hI w hw0 cap c2)))) :
    QueryL C_L (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (clampQueryCode sessSmallTag (mkSessQueryCodeOfChal_cap hI w hw0 cap c1))) := by
  obtain ⟨-, hl', -⟩ := mkSessQueryCodeOfChal_cap_fields hw0 hI c1 c2 hg hl hr
  refine ⟨fun g => ?_⟩
  have h2 := congrFun hl' g; have hAt := h.1 g
  dsimp only [reSampQC, clampQueryCode] at h2 hAt ⊢; rw [h2]; exact hAt

private theorem queryR_of_chal_fields {w cap C_R : ℕ} (hw0 : 0 < w)
    (hI : WireBij W I)
    (c1 c2 : QueryCode I) (hg : c1.gQ = c2.gQ) (hl : c1.lQ = c2.lQ) (hr : c1.rQ = c2.rQ)
    (h : QueryR C_R (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (mkSessQueryCodeOfChal hI w hw0 cap c2))) :
    QueryR C_R (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (mkSessQueryCodeOfChal_cap hI w hw0 cap c1)) := by
  obtain ⟨-, -, hr'⟩ := mkSessQueryCodeOfChal_cap_fields hw0 hI c1 c2 hg hl hr
  refine ⟨fun g => ?_⟩
  have h3 := congrFun hr' g; have hAt := h.1 g
  dsimp only [reSampQC] at h3 hAt ⊢; rw [h3]; exact hAt

end TightQueryFields

theorem fsSessQueryCode_tight_queryW {w capPrim capNat N : ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcapPrim : capPrim ≤ N) (hcapTag : ∀ g₀, capTag g₀ ≤ N) (hcapNat : capNat ≤ N) :
    QueryW N
      (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (fsSessQueryCode_tight w hw0 capPrim capTag capNat)) :=
  queryW_of_chal_fields hw0 (fsaeadHeaderWireBij ℓ Pt)
    (fsChalQC_tight w hw0 capTag capNat) (fsChalQC_at w hw0 capTag capNat) rfl rfl rfl
    (fsSessQueryCode_at_queryW hw0 hwN h512 hPtN hℓN hcapPrim hcapTag hcapNat)

theorem fsSessQueryCode_tight_queryL {w capPrim capNat C_L : ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hC : 4225 ≤ C_L) :
    QueryL C_L
      (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag (fsSessQueryCode_tight w hw0 capPrim capTag capNat))) :=
  queryL_clamp_of_chal_fields hw0 (fsaeadHeaderWireBij ℓ Pt)
    (fsChalQC_tight w hw0 capTag capNat) (fsChalQC_at w hw0 capTag capNat) rfl rfl rfl
    (fsSessQueryCode_at_queryL hw0 hC)

theorem fsSessQueryCode_tight_queryR {w capPrim capNat C_R : ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hC : 3 ≤ C_R) :
    QueryR C_R
      (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (fsSessQueryCode_tight w hw0 capPrim capTag capNat)) :=
  queryR_of_chal_fields hw0 (fsaeadHeaderWireBij ℓ Pt)
    (fsChalQC_tight w hw0 capTag capNat) (fsChalQC_at w hw0 capTag capNat) rfl rfl rfl
    (fsSessQueryCode_at_queryR hw0 hC)

theorem f8SessQueryCode_tight_queryW [Inhabited Pt] {w capPrim capNat N : ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcapPrim : capPrim ≤ N) (hcapTag : ∀ g₀, capTag g₀ ≤ N) (hcapNat : capNat ≤ N) :
    QueryW N
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (f8SessQueryCode_tight w hw0 capPrim capTag capNat)) :=
  queryW_of_chal_fields hw0 (fig8SmWireBij ℓ Pt)
    (f8ChalQC_tight w hw0 capTag capNat) (f8ChalQC_at w hw0 capTag capNat) rfl rfl rfl
    (f8SessQueryCode_at_queryW hw0 hwN h512 hPtN hℓN hcapPrim hcapTag hcapNat)

theorem f8SessQueryCode_tight_queryL [Inhabited Pt] {w capPrim capNat C_L : ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hC : 4225 ≤ C_L) :
    QueryL C_L
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag (f8SessQueryCode_tight w hw0 capPrim capTag capNat))) :=
  queryL_clamp_of_chal_fields hw0 (fig8SmWireBij ℓ Pt)
    (f8ChalQC_tight w hw0 capTag capNat) (f8ChalQC_at w hw0 capTag capNat) rfl rfl rfl
    (f8SessQueryCode_at_queryL hw0 hC)

theorem f8SessQueryCode_tight_queryR [Inhabited Pt] {w capPrim capNat C_R : ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hC : 32 ≤ C_R) :
    QueryR C_R
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (f8SessQueryCode_tight w hw0 capPrim capTag capNat)) :=
  queryR_of_chal_fields hw0 (fig8SmWireBij ℓ Pt)
    (f8ChalQC_tight w hw0 capTag capNat) (f8ChalQC_at w hw0 capTag capNat) rfl rfl rfl
    (f8SessQueryCode_at_queryR hw0 hC)

end TightQueryCodecs

end Computational.Proofs.WordRAM.Session.Fig8TightCodecs
