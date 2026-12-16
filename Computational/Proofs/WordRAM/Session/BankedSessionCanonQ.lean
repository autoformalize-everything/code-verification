/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CanonLoops -- proof-setup: allow-public-import PrimCanonC and QueryCodeCanonOn appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ -- proof-setup: allow-public-import PrimClampOKC and QueryCodeClampOKOn appear in public signatures
public import Computational.Proofs.WordRAM.Session.LiftCompileSessPt -- proof-setup: allow-public-import sessRestReSampFn, sessRestReSampWireBij, and withBaseSmp appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import sess*QueryCode_opCap and *ChalAnsA_opCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkCompile -- proof-setup: allow-public-import extractPtPrfBaseWireBij appears in public signatures
public import Computational.Proofs.WordRAM.Session.SpkLeakUSim -- proof-setup: allow-public-import spkPureRestQueryCode and sessRest_ptPrf_adm appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib -- proof-setup: allow-public-import sessBasePtPrfQueryCodeTight and sessCoinBaseQueryCodeTight appear in public signatures
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.LenGuard
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Session `QueryCodeCanonOn`, `QueryCodeClampOKOn`, & `stageQBufOK` / `coinQBufOK` Bridges

**Not trusted.** Unified canonical query-buffer and clamped-primitive framework across all 10
Session `QueryCode` tables (slices `s1`, `s3`, `s4`), unconditional in the external answer
predicate `P` (`0` `P → A` assumptions):

1. `QFree` abort discharge (`runCanonWhere_of_qfree_abort`, `qfree_pqLenGuardBlk`) and generic
   `codeQueryN` / `codeQueryNPost` joint `PrimClampOKC` + `PrimCanonC` combinators (§1–§2).
2. Unified `.cr` raw post-processor & `Fig8G`/`Fig8DFG` `.cr` closer (§3).
3. Tag-level `PrimClampOKC` + `PrimCanonC` specializations & clamping defs (§4–§5).
4. All 10 Session `QueryCodeCanonOn` / `QueryCodeClampOKOn` instances & `stageQBufOK` /
   `coinQBufOK` / `advQuerySitesAux_length_le` bridges (§6–§7).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.BankedSessionCanonQ

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG PtPrfG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr
  RAMMacros RAMProgram RAMStep packBits ramInstrPreCost ramStep ramStepWithin unpackWords
  wordsFor writeWords)
open _root_.ReductionDsl (BV256 Comp Env Expr FSAEADTag Iface Ops PK PlainT PtT SMTag SMTagDF
  Sig Ty atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface emptyOps
  extractPtPrfBaseIface fig8CtOfV fig8CtT fig8SmIface fig8SmIfaceDF fig8StOfV fig8StT
  fsRecvStOfV fsRecvStT fsRrDec fsRrT fsSendStOfV fsSendStT fsaeadHeaderIface lctOfV lctT
  lpubOfV lpubT prngTargetIface smRrDec smRrT)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessIface)
open Computational.Proofs.WordRAM.Compile.CanonQueries (PrimCanonC QueryCodeCanonOn
  RunCanonFuel RunCanonWhere WireQDom runCanonWhere_det_seq runCanonWhere_out)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK SerFPost)
open Computational.Proofs.WordRAM.Compile.Compose (ExprOK.mono_time seq_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode blockAt_cast compileExpr
  compileExpr_ok exprExtra exprLen exprReq foldrX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Repr Slots ValFitsW
  ansGuard exprFitsW guardRun numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardBlk lenGuardOK)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree isQuery)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono regC regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_update SafeAll execs loadSlot storeSlot
  straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (JSpec.queryThen TailPost TailPre envHead
  envHead_cons framePre_head mem_gsupp_query qEnc qSeg1 qSeg1_exec qSeg1_length qSeg1_safe
  qSeg4_exec qSeg4_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ runIn_none_of_block
  unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN codeQueryN_length qSeg3N
  qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK CompOKGAt JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyC)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (ramInstrPreCost_pos)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
  (mem_supportWhere_query_inr_bind)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_pure
  supportWhere_subset_support)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_fsG_domain lawful_primAdd_domain lawful_sessPrimQuery)
open Computational.Proofs.WordRAM.Link.BankedChainStages (stageQBufOK)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl ckaCod_adm
  fsaeadHeaderCod_adm grpCod_adm grpCod_layEnc prngCod_adm sLay_ckaSt_layEnc
  sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc sLay_fsRr_layEnc sLay_fsSendSt_layEnc sLay_lct_layEnc
  sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc spqrCod_adm spqrCod_layEnc symCod_adm
  symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (layNoNatTag_sLayPt ptBitsOf sLayPt
  sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_desFOKN_of_fits sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalSer ckaChalSer_bits_inr
  curveOpDomSer curveOpDomSer_bits encode_boolToParty extractPtPrfChalSer
  extractPtPrfChalSer_bits extractPtPrfChalSer_bits_inr fig8SmChalSer fig8SmChalSer_bits_inr
  fig8SmDFChalSer fig8SmDFChalSer_bits_inr fsaeadHeaderChalSer fsaeadHeaderChalSer_bits_inr
  grpOpDomSer grpOpDomSer_bits layNoNatTag lawful_wireBij_domCodec length_lt_layEncList
  prngChalSer prngChalSer_bits_inr ptDecDomSer ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits
  regQ_ge13 samplePtDomSer samplePtDomSer_bits spqrFlatOpDomSer spqrFlatOpDomSer_bits
  spqrOpFlat symOpDomSer symOpDomSer_bits)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryIn queryOK)
open Computational.Proofs.WordRAM.RamLib.Run (InR mem_support_ramStep_of_ramStepWithin
  obind_pure_some ramInstrPreCost_le_of_next runIn runInK runIn_out runIn_step)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (CompClampOKG PrimClampOKC
  QueryCodeClampOKOn clampWire)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampCr clampCrRaw clampCr_eq_self
  clampNat clampNat_eq_self codeQueryNPost codeQueryNPost_length crPostExpr crPostExpr_exprExtra
  crPost_eval_of_len crPost_fitsW_of_len emptyLoopBase_extOK fig8Cod_adm_ne_cr fig8CrRawT
  fig8CrRawT_adm fig8DFCod_adm_ne_cr fig8St_layEnc_toCrRaw layEnc_clampNat_length_le
  natLeavesLt_clampNat natLeavesLt_ofCrRaw ofCrRaw ofCrRawSt ofCrRaw_vR_gt_tcur sLayPtDesCodeCap
  sLayPtDesCodeCap_length sLayPtDesLenCap sLayPt_desFOKN_clamp toCrRaw toCrRawSt
  toCrRaw_clampCr_length_le valFitsW_clampNat valFitsW_ofCrRaw)
open Computational.Proofs.WordRAM.Session.Fig8Compile (cka_primAdd_domain prng_primAdd_domain
  sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ckaG_sigma_split fig8DFG_sigma_split
  fig8G_sigma_split fsG_sigma_split mkSessQueryCodeOfChal pqLenGuardBlk_sessWireAnsA_ok
  primAddAnsBits prngG_sigma_split reSampQC sessFlatTag sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsChalQC_tight
  mkSessQueryCodeAll_cap mkSessQueryCodeOfChal_cap ndesTD65 ndesTD65_mono
  sLayPt_desFOKN_clamp_tight tyNoList)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8AnsFwd fig8DFAnsFwd
  fig8SmDFWireBij fig8SmWireBij fsHdrAnsFwd fsHdrToQ fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (sessBaseReSampFn
  sessBaseReSampWireBij sessCoinBaseIface sessCoinBaseReSampFn sessCoinBaseReSampWireBij
  sessCoinBaseWireBij sessRestReSampFn sessRestReSampWireBij withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (bPost bPost_ge_28 bPost_w_ok)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap
  ckaSessQueryCode_opCap dfChalAnsA_opCap dfChalQC_tight dfSessQueryCodeAll_opCap
  dfSessQueryCode_opCap f8ChalQC_tight35 f8SessQueryCodeAll_opCap f8SessQueryCode_opCap
  fig8ChalAnsA_opCap fsChalAnsA_opCap fsSessQueryCode_opCap mkSessQueryCodeAll_opCap
  mkSessQueryCodeOfChal_opCap prngChalAnsA_opCap prngSessQueryCode_opCap sessAnsPred_opCap
  sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SpkCompile (extractPtPrfBaseWireBij
  ptPrf_primAdd_domain)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (sessRest_ptPrf_adm
  sessRest_ptPrf_pair_split spkPureRestQueryCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (sessBasePtPrfAnsPredTight
  sessBasePtPrfCapTight sessBasePtPrfCapTight_le sessBasePtPrfQueryCodeTight
  sessCoinBaseAnsPredTight sessCoinBaseCapTight sessCoinBaseCapTight_le
  sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (sessBasePtPrf_adm
  sessBasePtPrf_pair_split sessCoinBase_adm sessCoinBase_pair_split)

/-! ## §0. Reducible Signature Abbreviations -/

/-- Tag-wise answer clamping map on an interface `I`. -/
abbrev ClampFnOf {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} (I : Iface S T) : Type :=
  (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote

/-- Joint `PrimClampOKC` + unconditional `PrimCanonC` for a query primitive on tag `g`. -/
abbrev PrimCanonClamp {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (A₀ : AnsPred I) (clampTag : ClampFnOf I) (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (g : I.Tag)
    (code : Slots → ℕ → ℕ → List (RAMInstr numRegs)) (lQ rQ : ℕ)
    (X : (I.dom g).denote → ℕ) : Prop :=
  PrimClampOKC (O := O) A₀ clampTag w enc A code lQ rQ
      (fun _ => Comp.query g (.var .zero)) X ∧
    ∀ (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
      (Q : ∀ g' : I.Tag, (I.dom g').denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ x, Q g x → qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))) →
      PrimCanonC (O := O) P Q qBufOK w enc A code lQ rQ
        (fun _ => Comp.query g (.var .zero)) X

/-- Unconditional `QueryCodeCanonOn` universally quantified over `(P, Q, qBufOK)`. -/
abbrev QCodeCanonForall {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (B : ℕ)
    (U : I.Tag → Prop) (qc : QueryCode I) : Prop :=
  ∀ (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g' : I.Tag, (I.dom g').denote → Prop) (qBufOK : ℕ → List Bool → Prop),
    (∀ (g : I.Tag) x, Q g x → qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length
      (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))) →
    QueryCodeCanonOn (O := O) P Q qBufOK w enc A B U qc

/-- Joint `QueryCodeClampOKOn` + unconditional `QCodeCanonForall` on an interface `I`. -/
abbrev QCodeCanonClamp {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (A₀ : AnsPred I) (clampTag : ClampFnOf I) (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (B : ℕ)
    (U : I.Tag → Prop) (qc : QueryCode I) : Prop :=
  QueryCodeClampOKOn (O := O) A₀ clampTag w enc A B U qc ∧
    QCodeCanonForall (O := O) w enc A B U qc

/-! ## §1. `QFree` Abort Discharge & Monotonicity Helpers -/

section AbortHelpers

private theorem ramStepWithin_mono_next {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {M : RAMMacros} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (p : RAMProgram r)
    {c c' : RAMCfg r}
    (h : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M t₁ p c)) :
    c'.time ≤ t₁ ∧ c.time < c'.time ∧
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M t₂ p c) := by
  have hraw := mem_support_ramStep_of_ramStepWithin w M t₁ p c c' h
  unfold ramStepWithin at h ⊢
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at h
  · simp only [hp] at h ⊢
    split_ifs at h with hpre
    · have hpre2 : c.time + ramInstrPreCost w M instr c.data.regs ≤ t₂ := by omega
      have hpos := ramInstrPreCost_pos w M instr c.data.regs
      have hle_t := ramInstrPreCost_le_of_next w M p hp hraw.1
      simp only [hpre2, ↓reduceIte]
      refine ⟨hraw.2, by omega, (mem_support_bind_iff _ _ _).2 ⟨.next c', hraw.1, ?_⟩⟩
      dsimp only
      simp only [hraw.2.trans hle, ↓reduceIte, support_pure, Set.mem_singleton_iff]
    · simp at h

/-- **Aborting `QFree` guard region**: if `is` is a `QFree` block at `[a, a + is.length)` and
`runIn` over `[a, a + is.length)` with deadline `tLim ≥ maxTime` can NEVER exit with `some x`,
then `c` satisfies `RunCanonWhere` on any outer region `[lo, hi)` at `maxTime` for **every**
answer predicate `P`. -/
theorem runCanonWhere_of_qfree_abort {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r)
    {lo hi a : ℕ} (is : List (RAMInstr r)) (hb : BlockAt p a is) (hqf : QFree is)
    {maxTime tLim : ℕ} (hle : maxTime ≤ tLim) :
    ∀ c : RAMCfg r, InR a (a + is.length) c.pc →
      (∀ x, some x ∉ support (runIn (spec := spec) w RAMMacros.none p a (a + is.length) tLim c)) →
      RunCanonWhere spec P w qBufOK p lo hi maxTime c := by
  suffices hfuel : ∀ (fuel : ℕ) (c : RAMCfg r), InR a (a + is.length) c.pc →
      (∀ x, some x ∉ support (runIn (spec := spec) w RAMMacros.none p a (a + is.length) tLim c)) →
      RunCanonFuel spec P w qBufOK p lo hi maxTime fuel c from fun c hc hab f => hfuel f c hc hab
  intro fuel
  induction fuel with
  | zero => intro _ _ _; trivial
  | succ f ih =>
    intro c hc hab _
    have hk : c.pc - a < is.length := by simp only [InR] at hc; omega
    have hp : p[c.pc]? = some is[c.pc - a] := by
      have h1 := hb (c.pc - a) hk
      rw [show a + (c.pc - a) = c.pc by simp only [InR] at hc; omega,
        List.getElem?_eq_getElem hk] at h1
      exact h1
    refine ⟨?_, fun st hst => ?_⟩
    · have hnq : isQuery is[c.pc - a] = false := hqf is[c.pc - a] (List.getElem_mem hk)
      rw [hp]; cases hins : is[c.pc - a] <;> simp [hins, isQuery] at hnq ⊢
    · cases st with
      | halt _ _ => trivial
      | fault => trivial
      | next c' =>
        obtain ⟨_, hlt, hstep2⟩ := ramStepWithin_mono_next hle p (supportWhere_subset_support P _ hst)
        have hct : c.time < tLim := by omega
        have hab_step := fun x hx => hab x (by
          rw [runIn_step w RAMMacros.none p a (a + is.length) tLim c hc hct]
          exact (mem_support_bind_iff _ _ _).2 ⟨.next c', hstep2, by
            simpa only [runInK, hlt, ↓reduceIte] using hx⟩)
        have hc'in : InR a (a + is.length) c'.pc := by
          by_contra hout
          apply hab_step c'
          rw [runIn_out w RAMMacros.none p a (a + is.length) tLim c' hout]; simp
        exact ih c' hc'in hab_step

theorem qfree_pqLenGuardBlk (cap o : ℕ) : QFree (pqLenGuardBlk cap o) := by
  intro i hi
  simp only [pqLenGuardBlk, lenGuardBlk, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem primCanonC_mono_time {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {g : Computational.Proofs.WordRAM.Compile.ExprCompile.Gen} {len req : ℕ} {d u : Ty S}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y₁ Y₂ : d.denote → ℕ}
    (h : PrimCanonC (O := O) P Q qBufOK w enc A g len req cmP Y₁)
    (hle : ∀ x, Y₁ x ≤ Y₂ x) :
    PrimCanonC (O := O) P Q qBufOK w enc A g len req cmP Y₂ :=
  ⟨h.1, fun Δ => let ⟨t, htb, hok⟩ := h.2 Δ; ⟨t, fun x ρ => (htb x ρ).trans (hle x), hok⟩⟩

private theorem primCanonClamp_mono_time {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {A₀ A : AnsPred I} {clampTag : ClampFnOf I} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {g : I.Tag}
    {code : Slots → ℕ → ℕ → List (RAMInstr numRegs)} {lQ rQ : ℕ} {Y₁ Y₂ : (I.dom g).denote → ℕ}
    (h : PrimCanonClamp (O := O) A₀ clampTag w enc A g code lQ rQ Y₁) (hle : ∀ x, Y₁ x ≤ Y₂ x) :
    PrimCanonClamp (O := O) A₀ clampTag w enc A g code lQ rQ Y₂ :=
  ⟨h.1.mono_time hle, fun P Q qB hB => primCanonC_mono_time (h.2 P Q qB hB) hle⟩

private theorem supportWhere_ramStepWithin_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : ∀ q : spec.Domain, spec.Range q → Prop}
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) {c c' : RAMCfg r}
    {ptr len o ol : Fin r} (hp : p[c.pc]? = some (.query ptr len o ol))
    {q : spec.Domain} {rest : List Bool}
    (hdec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rest))
    (hst : RAMStep.next c' ∈ supportWhere P (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    ∃ a : spec.Range q, P q a ∧
      queryOK (spec := spec) w c o q a ∧
      c' = queryCfg (spec := spec) w c ptr len o ol q a := by
  have hstep : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c =
      (if c.time + ramInstrPreCost w RAMMacros.none (.query ptr len o ol) c.data.regs ≤ maxTime then
        ramStep (spec := spec) w RAMMacros.none p c >>= fun s => match s with
          | .next c'' => if c''.time ≤ maxTime then pure (.next c'') else pure .fault
          | .halt out c'' => if c''.time ≤ maxTime then pure (.halt out c'') else pure .fault
          | .fault => pure .fault
       else pure .fault) := by unfold ramStepWithin; rw [hp]; rfl
  rw [hstep] at hst
  by_cases hpre : c.time + ramInstrPreCost w RAMMacros.none (.query ptr len o ol) c.data.regs ≤ maxTime
  · simp only [hpre, ↓reduceIte] at hst
    have hraw : ramStep (spec := spec) w RAMMacros.none p c =
        (if Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) then
          liftM (OracleSpec.query (spec := unifSpec + spec) (Sum.inr q)) >>= fun a =>
            if Fits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')).length ∧
                Fits w (c.data.regs o + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length)
            then pure (RAMStep.next (queryCfg (spec := spec) w c ptr len o ol q a))
            else pure .fault
         else pure .fault) := by
      simp only [ramStep, hp]; split_ifs <;> [ (simp only [hdec]; rfl); rfl ]
    rw [hraw] at hst
    by_cases hfit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
    · simp only [hfit, ↓reduceIte, bind_assoc] at hst
      obtain ⟨a, hP, ha⟩ := (mem_supportWhere_query_inr_bind q).1 hst
      by_cases hok : Fits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')).length ∧
          Fits w (c.data.regs o + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length)
      · simp only [hok.1, hok.2, and_self, ↓reduceIte, pure_bind] at ha
        by_cases htm : (queryCfg (spec := spec) w c ptr len o ol q a).time ≤ maxTime
        · have ha' : RAMStep.next c' ∈ supportWhere P (pure (RAMStep.next
              (queryCfg (spec := spec) w c ptr len o ol q a))) := by simpa only [htm, ↓reduceIte] using ha
          rw [supportWhere_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at ha'
          exact ⟨a, hP, hok, ha'⟩
        · have ha' : RAMStep.next c' ∈ supportWhere P (pure (RAMStep.fault : RAMStep r)) := by
            simpa only [htm, ↓reduceIte] using ha
          rw [supportWhere_pure, Set.mem_singleton_iff] at ha'; cases ha'
      · simp only [hok, ↓reduceIte, pure_bind, supportWhere_pure, Set.mem_singleton_iff,
          reduceCtorEq] at ha
    · simp only [hfit, ↓reduceIte, pure_bind, supportWhere_pure, Set.mem_singleton_iff,
        reduceCtorEq] at hst
  · simp only [hpre, ↓reduceIte, supportWhere_pure, Set.mem_singleton_iff, reduceCtorEq] at hst

open Classical in
private theorem guardRun_queryThen_clamp_self {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T} (A A₀ : AnsPred I) (g : I.Tag) (x : (I.dom g).denote)
    (clamp : (I.cod g).denote → (I.cod g).denote)
    (hA_imp : ∀ a, A g x a → A₀ g x a ∧ clamp a = a)
    {σ : Type} (G : (I.cod g).denote → σ) :
    Option.map Prod.fst <$> guardRun I A
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
        if A₀ g x a then pure (some (clamp a, G a)) else pure none) =
      (simulateQ (ansGuard I A)
        (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote)).run := by
  simp only [guardRun, simulateQ_bind, OptionT.run_bind, Option.elimM]
  simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
  refine bind_congr fun a => ?_
  by_cases ha : A g x a
  · obtain ⟨ha₀, hcl⟩ := hA_imp a ha; simp [ha, ha₀, hcl]; rfl
  · simp [ha]; rfl

open Classical in
private theorem guardRun_A₀_queryThen_clamp {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T} (A₀ : AnsPred I) (clampTag : ClampFnOf I) (g : I.Tag) (x : (I.dom g).denote)
    (clamp : (I.cod g).denote → (I.cod g).denote) (hClampEq : ∀ a, clampTag g x a = clamp a)
    {Δ : List (Ty S)} (ρ' : Env Δ) {σ : Type} (G : (I.cod g).denote → σ) :
    Option.map Prod.fst <$> guardRun I A₀
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
        if A₀ g x a then pure (some (clamp a, G a)) else pure none) =
      (simulateQ (ansGuard I A₀)
        (simulateQ (clampWire clampTag)
          (wireEval (Comp.query (O := O) g (.var .zero)) (.cons x ρ')))).run := by
  have h1 : simulateQ (clampWire clampTag)
      (wireEval (Comp.query (O := O) g (.var .zero)) (.cons x ρ')) =
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a => pure (clampTag g x a)) := by
    let fClamp : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) →
        OracleComp (unifSpec + wireSpec I) ((unifSpec + wireSpec I).Range (.inr ⟨g, x⟩)) :=
      fun a => pure (clampTag g x a)
    change simulateQ (clampWire clampTag) (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩))) =
      (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= fClamp)
    rw [← bind_pure (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)))]
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, simulateQ_pure]
    exact bind_pure _
  rw [h1]
  simp only [guardRun, simulateQ_bind, OptionT.run_bind, Option.elimM]
  simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
  refine bind_congr fun a => ?_
  by_cases ha₀ : A₀ g x a <;> simp [ha₀, hClampEq a]

end AbortHelpers

/-! ## §2. Unified `codeQueryN` / `codeQueryNPost` `PrimClampOKC` + `PrimCanonC` Engine -/

section CodeQueryCore

private def QTailPre (w : ℕ) (eP eQ : List Bool) (hb dst room tExtra : ℕ)
    (c : RAMCfg numRegs) : Prop :=
  TailPre w eP eQ hb dst tExtra c ∧ c.data.regs regFp + dst + room ≤ hb

private def QTailPost {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (t : Ty S) (v : t.denote) (eP : List Bool) (hb dst room tExtra : ℕ)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regFp = c.data.regs regFp ∧
    c.data.regs regHp ≤ c'.data.regs regHp ∧
    c'.data.regs regHp ≤ c.data.regs regC + eP.length + tExtra ∧
    Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c.data.regs regFp + dst)) ∧
    ∀ i, i < c.data.regs regHp →
      (i < c.data.regs regFp + dst ∨ c.data.regs regFp + dst + room ≤ i) →
      c'.data.mem i = c.data.mem i

private theorem codeQueryN_decomp {p : RAMProgram numRegs}
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD) {offs : Slots} {dst o : ℕ}
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o)) :
    BlockAt p o (qSeg1 (offs.headD 0)) ∧
      BlockAt p (o + 4) (serC (o + 4)) ∧
      p[o + (4 + lS)]? = some (.query regHp regQ regC regT) ∧
      BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) ∧
      BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N ∧
      BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + (lG + 4))) ∧
      BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) := by
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  simp only [codeQueryN] at hblk; rw [hoG] at hblk
  have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] :=
    blockAt_cast _ hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + lG + 4)) :=
    blockAt_cast _ hblk.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)
  rw [show o + (4 + lS) + 1 + lG + 4 = o + (4 + lS) + 1 + (lG + 4) by omega] at hBD
  exact ⟨hblk.left.left.left.left.left.left,
    blockAt_cast _ hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot]),
    by simpa using hBQ 0 (by simp),
    blockAt_cast _ hblk.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega),
    blockAt_cast _ hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega),
    hBD,
    blockAt_cast _ hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)⟩

private theorem queryTailN_clamp_local {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A₀ : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : ℕ} {tG tD : ℕ → ℕ}
    {rawT : Ty S} (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote)
    (v : rawT.denote) (hA₀ : A₀ g x a)
    (hG : AGuardOK w M A₀ p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → rawT.denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (eP eQ bs : List Bool) (hIn : In bs v)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (TailPre w eP eQ hb dst (tD bs.length))
        (fun c c' => c' = gK c ∧ TailPost w enc rawT v eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hlen : eP.length = eQ.length + bs.length := by rw [hsplit, List.length_append]
  have hPk : (packBits w eP).length ≤ eP.length := packBits_length_le hw eP
  obtain ⟨gG, hGB⟩ := hG g x a (spec := wireSpec I); rw [← heP, ← heQ] at hGB
  have hG1 := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp [hA₀]))
    (Pre' := TailPre w eP eQ hb dst (tD bs.length))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧ TailPre w eP eQ hb dst (tD bs.length) c)
    (fun c _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have h12 := det_seq hG1 (straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3)
    (fun _ _ _ _ ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _, _⟩, _, _, _, _, _, hFit⟩ =>
      qSeg3N_safe _ (by omega) (fits_mono (by omega) hFit))
  obtain ⟨gD, hDB⟩ := hD eQ bs v hIn
  have h123 := det_seq h12 hDB fun c _ _ _ ⟨⟨⟨_, hm, hfp, hhp, hC, hT, hQ⟩,
      ⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩, _, _⟩ => by
    obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
    exact ⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; omega,
      by rw [hM3, hC3, hm, hC, ← hsplit]; exact hW,
      by rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; omega, hb0,
      by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩
  have h1234 := det_seq h123 (straight_spec (spec := wireSpec I) w M p (storeSlot regX regD dst) _ hS4)
    fun c _ _ _ ⟨⟨⟨⟨_, _, hfp, _, _, _, _⟩, _, _, _, _, _, _, hFit⟩, _, _⟩, _, _, _, _, _, _, hK⟩ => by
      obtain ⟨-, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
      refine qSeg4_safe dst _ ?_; rw [hK _ hKfp, hFp3, hfp]; exact fits_mono (by omega) hFit
  refine ⟨_, block_mono h1234 (fun _ _ h => h) ?_ (by simp [qSeg3N, storeSlot])⟩
  rintro c c' - ⟨⟨hTl, _, _⟩, _, _, _, _, _, _⟩ -
    ⟨⟨⟨⟨⟨-, hm, hfp, _, hC, hT, _⟩, -⟩, -, -⟩, -, hR, hle, hle', hbelow, -, hK⟩, rfl, -⟩
  obtain ⟨hHp3, hC3, hT3, -, hFp3, hM3⟩ := qSeg3N_exec (gG c)
  obtain ⟨hFp4, hHp4, hM4⟩ := qSeg4_exec dst (gD (execs qSeg3N (gG c)))
  have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
    rw [hK _ hKfp, hFp3, hfp]
  refine ⟨rfl, by rw [hFp4, hfp3], by rw [hHp4]; rw [hHp3, hC, hT] at hle; omega,
    by rw [hHp4]; rw [hHp3, hC, hT, hTl] at hle'; omega,
    by rw [hHp4, hM4, hfp3, Function.update_self]; exact Repr_update w enc (Or.inl (by omega)) _ _ _ hR,
    fun i hi hne => by
      rw [hM4, hfp3, Function.update_of_ne hne, hbelow i (by rw [hHp3, hC, hT]; omega), hM3, hm]⟩

open Classical in
/-- Unified core proving both `PrimClampOKC` and `PrimCanonC` for any query template whose body is
`qSeg1 ++ serC ++ [.query] ++ tail` with an `AGuardOK`/`QFree` prefix `guardC`. -/
private theorem queryPrimCanonClamp_core {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A A₀ A_g : AnsPred I}
    {clampTag : ClampFnOf I} (hw : 0 < w) (g : I.Tag)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (hClampEq : ∀ x a, clampTag g x a = clamp x a)
    (hA₀_eq : ∀ x a, A₀ g x a ↔ A_g g x a)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC : ℕ → List (RAMInstr numRegs)} {lS lG lTail rMin : ℕ}
    (hlG : ∀ o, (guardC o).length = lG) (hqfG : ∀ o, QFree (guardC o))
    (hlGpos : 0 < lG) (hlG_le : lG ≤ lTail) (hrMin : 1 ≤ rMin)
    (code : Slots → ℕ → ℕ → List (RAMInstr numRegs))
    (hCodeLen : ∀ offs dst o, (code offs dst o).length = 4 + lS + 1 + lTail)
    {tS L tTail : (I.dom g).denote → ℕ}
    {KeepS : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w RAMMacros.none enc p o lS hb regX regC regQ KeepS
        (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      ∃ tG, AGuardOK w RAMMacros.none A_g p o lG regQ regC regT tG)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hDecomp : ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o hb : ℕ),
      rMin ≤ room → BlockAt p o (code offs dst o) →
      BlockAt p o (qSeg1 (offs.headD 0)) ∧
      BlockAt p (o + 4) (serC (o + 4)) ∧
      p[o + (4 + lS)]? = some (.query regHp regQ regC regT) ∧
      BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) ∧
      ∀ (x : (I.dom g).denote) (a : (I.cod g).denote), A₀ g x a →
        ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
          BlockSpec (spec := wireSpec I) w RAMMacros.none p (o + (4 + lS) + 1) lTail
            (QTailPre w (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a) (qEnc I g x)
              hb dst room (tTail x))
            (fun c c' => c' = gK c ∧
              QTailPost w enc (I.cod g) (clamp x a)
                (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a) hb dst room (tTail x) c c')
            (tTail x) (fun c => pure (some (gK c)))) :
    PrimCanonClamp (O := O) A₀ clampTag w enc A g code (4 + lS + 1 + lTail) rMin
      (fun x => 2 * tS x + L x + tTail x + 5) := by
  have hOut' : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest) := by
    intro n ws x hO; obtain ⟨hws, hn⟩ := hOut n ws x hO
    refine ⟨congrArg List.length hws, hn, [], ?_⟩
    rw [hws, hn]; obtain ⟨_, -, he⟩ := packBits_spec hw (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    rw [he]; simpa using hdec x
  have hBadGuard : ∀ (p : RAMProgram numRegs) (o lEnd : ℕ)
      (hBG : BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1))) (hlEnd : lG ≤ lEnd)
      (c : RAMCfg numRegs) (x : (I.dom g).denote) (a : (I.cod g).denote),
      c.pc = o + (4 + lS) → ¬ A₀ g x a → c.data.regs regQ = (qEnc I g x).length →
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a →
      ∀ T', runIn (spec := wireSpec I) w RAMMacros.none p (o + (4 + lS) + 1)
          (o + (4 + lS) + 1 + lEnd) T'
          (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
    intro p o lEnd hBG hlEnd c x a hpc ha₀ hQ hok' T'
    have hag : ¬ A_g g x a := fun hg => ha₀ ((hA₀_eq x a).mpr hg)
    obtain ⟨tG, hG⟩ := hG₀ p _ hBG; obtain ⟨_, hGB⟩ := hG g x a (spec := wireSpec I)
    have hne : ∀ i ≠ regT,
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
          c.data.regs i := fun _ hi => queryCfg_regs_ne hi
    refine runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [hag]))
      (by omega) _ (by simp [queryCfg, hpc]) ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_⟩ T'
    · rw [hne regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne regC (by decide)]; exact hok'.2
    · rw [hne regQ (by decide)]; exact hQ
  let timeF : ∀ {Δ : List (Ty S)}, Env ((I.dom g) :: Δ) → ℕ :=
    fun ρ => 2 * tS (envHead ρ) + L (envHead ρ) + tTail (envHead ρ) + 5
  have hHeadBlk : ∀ (Δ : List (Ty S)) (p : RAMProgram numRegs) (offs : Slots) (dst room o hb : ℕ)
      (x : (I.dom g).denote) (ρ' : Env Δ),
      BlockAt p o (qSeg1 (offs.headD 0)) → BlockAt p (o + 4) (serC (o + 4)) →
      ∃ gS : RAMCfg numRegs → RAMCfg numRegs,
        BlockSpec (spec := wireSpec I) w RAMMacros.none p o (4 + lS)
          (FramePre w enc (Env.cons x ρ') offs hb dst room (2 * tS x + L x + tTail x + 5))
          (fun c c' => c' = gS (execs (qSeg1 (offs.headD 0)) c) ∧
            FramePre w enc (Env.cons x ρ') offs hb dst room (2 * tS x + L x + tTail x + 5) c ∧
            SerFPost regC regQ KeepS (tS x) OutS x (execs (qSeg1 (offs.headD 0)) c) c')
          (4 + tS x) (fun c => pure (some (gS (execs (qSeg1 (offs.headD 0)) c)))) := by
    intro Δ p offs dst room o hb x ρ' hB1 hBS
    let Y := 2 * tS x + L x + tTail x + 5
    have hH1 := straight_spec (spec := wireSpec I) w RAMMacros.none p (qSeg1 (offs.headD 0)) o hB1
    rw [qSeg1_length] at hH1; obtain ⟨gS, hSB⟩ := hS p (o + 4) hb hBS x
    refine ⟨gS, block_mono (det_seq (block_mono hH1
        (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
        (Post' := fun d d' => d' = execs (qSeg1 (offs.headD 0)) d ∧
          FramePre w enc (Env.cons x ρ') offs hb dst room Y d)
        (fun d _ hd => by
          obtain ⟨-, hlt⟩ := framePre_head hd
          obtain ⟨-, -, -, hwin, hbhp, hfit, -⟩ := hd
          exact qSeg1_safe _ d (fits_mono (by dsimp only [Y]; omega) hfit))
        (fun _ _ _ hd _ h => ⟨h, hd⟩) le_rfl) hSB
      (fun d _ hd _ _ => by
        obtain ⟨hR, _⟩ := framePre_head hd
        obtain ⟨-, -, -, -, -, hfit, -⟩ := hd
        obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) d
        exact ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
          by rw [hC]; exact fits_mono (by dsimp only [Y]; omega) hfit⟩))
      (fun _ _ hc => hc) (fun _ _ _ hd _ h => ⟨h.2.1, hd, h.2.2⟩) le_rfl⟩
  have hMkTPre : ∀ (x : (I.dom g).denote) (a : (I.cod g).denote) (hb dst room : ℕ)
      (c₁ : RAMCfg numRegs), 1 ≤ room →
      A₀ g x a → c₁.data.regs regQ = (qEnc I g x).length →
      c₁.data.regs regC = c₁.data.regs regHp + (packBits w (qEnc I g x)).length →
      (packBits w (qEnc I g x)).length ≤ tS x → 0 < hb → hb ≤ c₁.data.regs regHp →
      c₁.data.regs regFp + dst + room ≤ hb →
      Fits w (c₁.data.regs regHp + (2 * tS x + L x + tTail x + 5)) →
      QTailPre w (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a) (qEnc I g x)
        hb dst room (tTail x) (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a) := by
    intro x a hb dst room c₁ hrm ha hQ hC hle h0 hbhp hfd hF
    have h1 : (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length ≤ L x := hL x a ha
    have h2 := packBits_length_le hw (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a)
    have hne : ∀ i ≠ regT,
        (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
          c₁.data.regs i := fun _ hi => queryCfg_regs_ne hi
    refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
    · rw [hne regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne regC (by decide)]
      exact fits_mono (show c₁.data.regs regC + (packBits w _).length ≤ _ by omega) hF
    · rw [hne regQ (by decide)]; exact hQ
    · rw [hne regC (by decide), hne regHp (by decide)]; exact hC
    · rw [hne regHp (by decide)]; exact hbhp
    · rw [hne regFp (by decide)]; omega
    · rw [hne regC (by decide)]
      exact fits_mono (show c₁.data.regs regC +
        (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length + tTail x ≤ _ by omega) hF
    · rw [hne regFp (by decide)]; exact hfd
  have hClampCore : ∀ (Δ : List (Ty S)) (p : RAMProgram numRegs) (offs : Slots)
      (dst room o : ℕ), rMin ≤ room → BlockAt p o (code offs dst o) →
      CompClampOKG (O := O) A₀ clampTag w enc A p o (4 + lS + 1 + lTail)
        (Comp.query g (.var .zero)) offs dst room (timeF (Δ := Δ)) := by
    intro Δ p offs dst room o hr hblk ρ hb
    cases ρ with | cons x ρ' =>
    dsimp only [CompClampOKG, CompOKGAt, timeF]; simp only [envHead_cons]
    obtain ⟨hB1, hBS, hIQ, hBG, hTail⟩ := hDecomp p offs dst room o hb hr hblk
    let Y := 2 * tS x + L x + tTail x + 5
    let qEncG := qEnc I g x
    let aEncG := Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x
    have keyK : ∀ a : (I.cod g).denote, ∃ gK : RAMCfg numRegs → RAMCfg numRegs, A₀ g x a →
        BlockSpec (spec := wireSpec I) w RAMMacros.none p (o + (4 + lS) + 1) lTail
          (QTailPre w (aEncG a) qEncG hb dst room (tTail x))
          (fun c c' => c' = gK c ∧ QTailPost w enc (I.cod g) (clamp x a) (aEncG a) hb dst room (tTail x) c c')
          (tTail x) (fun c => pure (some (gK c))) := fun a =>
      if ha : A₀ g x a then let ⟨gK, h⟩ := hTail x a ha; ⟨gK, fun _ => h⟩ else ⟨id, fun h => absurd h ha⟩
    choose gK hgK using keyK
    obtain ⟨gS, hH⟩ := hHeadBlk Δ p offs dst room o hb x ρ' hB1 hBS
    let PreQ : RAMCfg numRegs → Prop := fun c =>
      (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧ c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
      c.data.regs regQ = qEncG.length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w qEncG).length ∧
      (packBits w qEncG).length ≤ tS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst + room ≤ hb ∧ Fits w (c.data.regs regHp + Y)
    have hQT := JSpec.queryThen (spec := wireSpec I) (o := o + (4 + lS)) (lK := lTail)
      (t := tS x + L x + tTail x + 1) (Pre := PreQ) (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ
      (fun c ⟨_, hQ, _, hle, _, _, _, hF⟩ => by
        rw [hQ, ← packBits_length hw]; exact fits_mono (by dsimp only [Y]; omega) hF)
      (fun c ⟨⟨mem0, ws, hO, hm⟩, hQ, _⟩ => by
        obtain ⟨hwsl, _, rest, hdec'⟩ := hOut' _ _ _ hO
        have hwf : wordsFor w (c.data.regs regQ) = ws.length := by rw [hQ, ← packBits_length hw, hwsl]
        exact ⟨rest, by unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ hwf]; exact hdec'⟩)
      (fun a => A₀ g x a)
      (fun c a ⟨_, _, hC, hle, _, _, _, hF⟩ ha => by
        have h1 : (aEncG a).length ≤ L x := hL x a ha; have h2 := packBits_length_le hw (aEncG a)
        exact ⟨fits_mono (show (aEncG a).length ≤ _ by dsimp only [Y]; omega) hF,
          fits_mono (show c.data.regs regC + (packBits w (aEncG a)).length ≤ _ by dsimp only [Y]; omega) hF⟩)
      (fun a ha => JSpec.ofDet (clamp x a) (gK a) (hgK a ha))
      (fun c a _ ⟨_, hQ, hC, hle, h0, hbhp, hfd, hF⟩ ha =>
        hMkTPre x a hb dst room c (le_trans hrMin hr) ha hQ hC hle h0 hbhp hfd hF)
      (fun c a hpc hc ha₀ hok' T' => hBadGuard p o lTail hBG hlG_le c x a hpc ha₀ hc.2.1 hok' T')
      (fun c ⟨_, hQ, _, hle, _⟩ => by rw [hQ, ← packBits_length hw]; omega)
      (fun c a ⟨_, hQ, _, hle, _⟩ ha => by
        rw [hQ, ← packBits_length hw]
        have h1 : (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q)).length ≤ L x := hL x a ha
        have h2 := packBits_length_le hw (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q))
        omega)
    have hAll := JSpec.bind (JSpec.ofDet x (fun c => gS (execs (qSeg1 (offs.headD 0)) c)) hH)
      (fun _ => hQT) fun c _ _ _ _ _ ⟨_, hc₁, hFP, ws, hO, hwsl, hm, hcur, hhp, _, hKp⟩ => by
        obtain ⟨_, _, h0, hwin, hbhp, hfit', -⟩ := hFP
        obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
        obtain ⟨hwslen, hn, -⟩ := hOut' _ _ _ hO; subst hc₁
        have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by rw [hhp, hHp1]
        exact ⟨⟨c.data.mem, ws, hO, by rw [hm, hC1, hM1, hhp']⟩, hn, by rw [hcur, hC1, hhp', hwslen],
          by rw [← hwslen]; exact hwsl, h0, by rw [hhp']; exact hbhp,
          by rw [hKp _ hKS2, hFp1]; exact hwin, by rw [hhp']; exact hfit'⟩
    rw [show 4 + lS + 1 + lTail = 4 + lS + (1 + lTail) by omega]
    refine ⟨_, ⟨fun c => by
        simp only [obind_pure_some]
        exact guardRun_queryThen_clamp_self A A₀ g x (clamp x) (hA_imp x)
          (fun a => gK a (queryCfg (spec := wireSpec I) w
            (gS (execs (qSeg1 (List.headD offs 0)) c)) regHp regQ regC regT ⟨g, x⟩ a)),
      hAll.mono (fun _ h => h.1) ?_ (by omega)⟩, fun c => by
        simp only [obind_pure_some]
        exact guardRun_A₀_queryThen_clamp (O := O) A₀ clampTag g x (clamp x) (hClampEq x) ρ'
          (fun a => gK a (queryCfg (spec := wireSpec I) w
            (gS (execs (qSeg1 (List.headD offs 0)) c)) regHp regQ regC regT ⟨g, x⟩ a))⟩
    rintro c v c₂ ⟨_, -⟩ ⟨_, c₁, -, ⟨-, hc₁, _, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩, -,
      a, ha₀, -, hva, hc₂, ⟨hTfp, hTle, hTle', hTR, hTbelow⟩⟩
    subst v; obtain ⟨hwslen, _, -⟩ := hOut' _ _ _ hO
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c; subst hc₁ hc₂
    have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by rw [hKp _ hKS2, hFp1]
    have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by rw [hhp, hHp1]
    have hcC : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regC =
        c.data.regs regHp + (packBits w qEncG).length := by rw [hcur, hC1, hwslen]
    have hne : ∀ i ≠ regT,
        (queryCfg (spec := wireSpec I) w (gS (execs (qSeg1 (offs.headD 0)) c))
          regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
          (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs i := fun _ hi => queryCfg_regs_ne hi
    have hqfp := hne regFp (by decide); have hqhp := hne regHp (by decide); have hqC := hne regC (by decide)
    have h1 : (aEncG a).length ≤ L x := hL x a ha₀
    have h4 : (packBits w qEncG).length ≤ tS x := by rw [← hwslen]; exact hwsl
    refine ⟨⟨by rw [hTfp, hqfp, hfp], by rw [hqhp, hhp'] at hTle; exact hTle,
      by rw [hqC, hcC] at hTle'; omega, by rw [hqfp, hfp] at hTR; exact hTR, fun i hi hne' => ?_⟩,
      mem_gsupp_query A g x (clamp x a) (hA_clamp x a ha₀)⟩
    rw [hTbelow i (by rw [hqhp, hhp']; exact hi) (by rw [hqfp, hfp]; exact hne')]
    show writeWords _ _ _ i = _
    rw [writeWords_below _ _ _ (by rw [hcC]; omega), hm,
      writeWords_below _ _ _ (by rw [hC1]; exact hi), hM1]
  refine ⟨⟨hCodeLen, fun Δ => ⟨timeF, fun _ _ => le_rfl, hClampCore Δ⟩⟩, fun P Q qBufOK hBuf =>
    ⟨hCodeLen, fun Δ => ⟨timeF, fun _ _ => le_rfl, fun p offs dst room o hr hblk =>
      ⟨(hClampCore Δ p offs dst room o hr hblk).toCompOKG, ?_⟩⟩⟩⟩
  intro ρ hb maxTime c hpc hpre0 _ hQ
  cases ρ with | cons x ρ' =>
  have hQx : Q g x := by simp only [wireEval, Expr.eval, WireQDom] at hQ; exact hQ.1
  let Y := 2 * tS x + L x + tTail x + 5
  have hpreY : FramePre w enc (.cons x ρ') offs hb dst room Y c := by simpa [timeF, envHead_cons, Y] using hpre0
  obtain ⟨hB1, hBS, hIQ, hBG, hTail⟩ := hDecomp p offs dst room o hb hr hblk
  obtain ⟨gS, hH⟩ := hHeadBlk Δ p offs dst room o hb x ρ' hB1 hBS
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by omega⟩ maxTime hH c hpc hpreY
    fun hpc1 ⟨_, hFP, ws, hO, hwsl, hm, hcur, hhp, _, hKp⟩ => ?_
  set c₁ := gS (execs (qSeg1 (offs.headD 0)) c)
  obtain ⟨-, -, h0, hwin, hbhp, hfit0, -⟩ := hFP
  obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
  obtain ⟨hws_eq, hQ_eq⟩ := hOut _ _ _ hO
  have hhp_eq : c₁.data.regs regHp = c.data.regs regHp := by rw [hhp, hHp1]
  have hfp_eq : c₁.data.regs regFp = c.data.regs regFp := by rw [hKp _ hKS2, hFp1]
  have hbuf_eq : unpackWords w c₁.data.mem (c₁.data.regs regHp) (c₁.data.regs regQ) =
      BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain) := by
    have hwf : wordsFor w (c₁.data.regs regQ) = ws.length := by rw [hQ_eq, hws_eq, ← packBits_length hw]
    rw [show c₁.data.mem = writeWords c.data.mem (c₁.data.regs regHp) ws by rw [hm, hC1, hM1, hhp_eq],
      unpackWords_writeWords_take _ _ _ hwf, hws_eq, hQ_eq]
    obtain ⟨_, -, he⟩ := packBits_spec hw (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))
    rw [he]; exact List.take_left
  have hC_eq : c₁.data.regs regC = c₁.data.regs regHp + (packBits w (qEnc I g x)).length := by
    rw [hcur, hC1, hhp_eq, hws_eq]
  have hplen_le : (packBits w (qEnc I g x)).length ≤ tS x := by unfold qEnc; rw [← hws_eq]; exact hwsl
  intro fuel; cases fuel with
  | zero => trivial
  | succ f =>
    intro _; refine ⟨by rw [hpc1, hIQ]; intro _; rw [hbuf_eq, hQ_eq]; exact hBuf x hQx, fun st hst => ?_⟩
    cases st with
    | halt _ _ => trivial
    | fault => trivial
    | next c₂ =>
      obtain ⟨a, _, hok_a, rfl⟩ := supportWhere_ramStepWithin_query w maxTime p
        (by rw [hpc1]; exact hIQ) (by rw [hbuf_eq]; exact hdec x) hst
      change (I.cod g).denote at a
      by_cases ha : A₀ g x a
      · obtain ⟨gK, hKB⟩ := hTail x a ha
        have hTpre := hMkTPre x a hb dst room c₁ (le_trans hrMin hr) ha hQ_eq hC_eq hplen_le h0
          (hhp_eq ▸ hbhp) (hfp_eq ▸ hwin) (hhp_eq ▸ hfit0)
        exact (runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hKB
          (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a)
          (by simp [queryCfg, hpc1]) hTpre fun _ _ =>
            runCanonWhere_out (wireSpec I) P w qBufOK p o (o + (4 + lS + 1 + lTail)) maxTime _
              (by simp [InR]; omega)) f
      · have hbad_run : runIn (spec := wireSpec I) w RAMMacros.none p
            (o + (4 + lS) + 1) (o + (4 + lS) + 1 + lG) maxTime
            (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a) = pure none :=
          hBadGuard p o lG hBG le_rfl c₁ x a hpc1 ha hQ_eq hok_a maxTime
        exact (runCanonWhere_of_qfree_abort (wireSpec I) P w qBufOK p (guardC (o + (4 + lS) + 1))
          hBG (hqfG _) le_rfl (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a)
          (by simp [InR, queryCfg, hpc1, hlG, hlGpos])
          (fun y hy => by rw [hlG, hbad_run] at hy; simp at hy)) f

open Classical in
/-- **Joint `PrimClampOKC` + `PrimCanonC` for `codeQueryN`** with any `QFree` guard `guardC`
(zero `P → A` hypothesis!). -/
theorem queryPrimCanonClamp_cap {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A A₀ A_g : AnsPred I}
    {clampTag : ClampFnOf I} (hw : 0 < w) (g : I.Tag)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (hClampEq : ∀ x a, clampTag g x a = clamp x a)
    (hA₀_eq : ∀ x a, A₀ g x a ↔ A_g g x a)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD) (hqfG : ∀ o, QFree (guardC o)) (hlGpos : 0 < lG)
    {tS L capAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w RAMMacros.none enc p o lS hb regX regC regQ KeepS
        (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w RAMMacros.none A_g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w RAMMacros.none enc p o lD hb regC regQ regT regX KeepD
        (I.cod g) tD In)
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (clamp x a) ∧ bs.length ≤ capAns x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimCanonClamp (O := O) A₀ clampTag w enc A g (codeQueryN serC guardC desC lS lG)
      (lS + lG + lD + 12) 1 (fun x => 2 * tS x + L x + tG (L x) + tD (capAns x) + 12) := by
  have hCore := queryPrimCanonClamp_core (O := O) (A := A) (A₀ := A₀) (A_g := A_g)
    (clampTag := clampTag) (lTail := lG + 4 + lD + 3) hw g clamp hClampEq hA₀_eq hA_imp hA_clamp
    hlG hqfG hlGpos (by omega) le_rfl (codeQueryN serC guardC desC lS lG)
    (fun _ _ _ => by rw [codeQueryN_length hlS hlG hlD]; omega)
    (tTail := fun x => tG (L x) + 4 + tD (capAns x) + 3) hKS2 hS hOut hdec
    (fun p o h => ⟨tG, hG₀ p o h⟩) hL fun p offs dst room o hb _ hblk => by
    obtain ⟨hB1, hBS, hIQ, hBG, hB3, hBD, hB4⟩ := codeQueryN_decomp hlS hlG hlD hblk
    refine ⟨hB1, hBS, hIQ, hBG, fun x a ha => ?_⟩
    obtain ⟨bs, hIn, hbsL, hsp⟩ := hsplitN x a ha
    obtain ⟨gK, hKB⟩ := queryTailN_clamp_local hw g x a (clamp x a) ((hA₀_eq x a).mp ha)
      (hG₀ p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
    have h1 := hmG (hL x a ha); have h2 := hmD hbsL
    have hae : (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length =
        (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length := rfl
    refine ⟨gK, block_mono hKB (fun c _ hc => ?_) (fun c _ _ hc _ ⟨hEq, hTP⟩ => ?_) (by omega)⟩
    · obtain ⟨⟨h1', h2', h3', h4', h5', h6', h7'⟩, _⟩ := hc
      exact ⟨h1', h2', h3', h4', h5', h6', fits_mono (by omega) h7'⟩
    · obtain ⟨hfp, hle, hle', hR, hmem⟩ := hTP
      have hcC := hc.1.2.2.1
      refine ⟨hEq, hfp, hle,
        le_trans hle' (by omega), hR, fun i hi hout => hmem i (by omega) (by omega)⟩
  have hlEq : 4 + lS + 1 + (lG + 4 + lD + 3) = lS + lG + lD + 12 := by omega
  have htEq : (fun x => 2 * tS x + L x + (tG (L x) + 4 + tD (capAns x) + 3) + 5) =
      (fun x => 2 * tS x + L x + tG (L x) + tD (capAns x) + 12) := by funext x; omega
  rw [hlEq, htEq] at hCore; exact hCore

private def TailPrePost (w : ℕ) (eP eQ : List Bool) (hb dst room tDb TPost : ℕ)
    (c : RAMCfg numRegs) : Prop :=
  TailPre w eP eQ hb (dst + 1) (tDb + TPost + 6) c ∧ c.data.regs regFp + dst + room ≤ hb

private theorem queryTailN_post_local {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A₀ : AnsPred I} {p : RAMProgram numRegs} {oG lG lD lPost hb dst room TPost : ℕ}
    {tG tD : ℕ → ℕ} {rawT : Ty S} (hw : 0 < w) (hroom : 3 ≤ room) (g : I.Tag)
    {ePost : Expr (emptyOps S) [rawT] (I.cod g)}
    (x : (I.dom g).denote) (a vOut : (I.cod g).denote) (vRaw : rawT.denote) (hA₀ : A₀ g x a)
    (hvFit : ValFitsW w enc rawT vRaw) (heFit : exprFitsW w enc ePost (.cons vRaw .nil))
    (heVal : ePost.eval (.cons vRaw .nil) = vOut)
    (hG : AGuardOK w M A₀ p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → rawT.denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD (dst + 1)))
    (hPost : ExprOK w M enc p (oG + (lG + 4 + lD + 3)) lPost ePost [dst + 1] (dst + 2) (room - 2)
      (fun _ => TPost))
    (hFin : BlockAt p (oG + (lG + 4 + lD + 3) + lPost) (copyFin (dst + 2) dst))
    (eP eQ bs : List Bool) (hIn : In bs vRaw)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG ((lG + 4 + lD + 3) + lPost + 6)
        (TailPrePost w eP eQ hb dst room (tD bs.length) TPost)
        (fun c c' => c' = gK c ∧
          QTailPost w enc (I.cod g) vOut eP hb dst room (tD bs.length + TPost + 6) c c')
        ((tG eP.length + 4 + tD bs.length + 3) + TPost + 6) (fun c => pure (some (gK c))) := by
  obtain ⟨gK1, hK1⟩ := queryTailN_clamp_local (dst := dst + 1) hw g x a vRaw hA₀ hG hS3 hKfp hD
    hS4 eP eQ bs hIn heP heQ hsplit
  have hK1' := block_mono hK1
    (Pre' := TailPrePost w eP eQ hb dst room (tD bs.length) TPost)
    (Post' := fun c c' => c' = gK1 c ∧
      (TailPrePost w eP eQ hb dst room (tD bs.length) TPost c ∧
        TailPost w enc rawT vRaw eP hb (dst + 1) (tD bs.length) c c'))
    (fun _ _ ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, _⟩ => ⟨h1, h2, h3, h4, h5, h6, fits_mono (by omega) h7⟩)
    (fun _ _ _ hc _ ⟨hEq, hTP⟩ => ⟨hEq, hc, hTP⟩) le_rfl
  obtain ⟨_, hEB⟩ := hPost (.cons vRaw .nil) hb (spec := wireSpec I); dsimp only at hEB
  have hFP_c1 : ∀ c, TailPrePost w eP eQ hb dst room (tD bs.length) TPost c →
      TailPost w enc rawT vRaw eP hb (dst + 1) (tD bs.length) c (gK1 c) →
      FramePre w enc (.cons vRaw .nil) [dst + 1] hb (dst + 2) (room - 2) TPost (gK1 c) :=
    fun _ ⟨⟨_, _, _, hb0, _, _, hFit⟩, _⟩ ⟨hfp1, _, _, hR1, _⟩ =>
      ⟨⟨hfp1 ▸ hR1, trivial⟩, fun _ ho' => by simp at ho'; omega, hb0, by rw [hfp1]; omega,
        by omega, fits_mono (by omega) hFit, ⟨hvFit, trivial⟩⟩
  have h12 := seq_det hK1' hEB fun c _ hc ⟨_, hTP⟩ => ⟨hFP_c1 c hc hTP, heFit⟩
  have hFinB := straight_spec (spec := wireSpec I) w M p (copyFin (dst + 2) dst) _ hFin
  rw [copyFin_length] at hFinB
  have hFinB' : BlockSpec (spec := wireSpec I) w M p (oG + ((lG + 4 + lD + 3) + lPost)) 6
      (SafeAll w (copyFin (dst + 2) dst)) (fun c c' => c' = execs (copyFin (dst + 2) dst) c ∧ True) 6
      (fun c => pure (some (execs (copyFin (dst + 2) dst) c))) := by
    rw [show oG + ((lG + 4 + lD + 3) + lPost) = oG + (lG + 4 + lD + 3) + lPost by omega]
    exact hFinB.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2, trivial⟩) le_rfl
  have h123 := seq_det h12 hFinB' fun c _ hc ⟨⟨_, hTP⟩, _, hDisc⟩ =>
    (bind_keyC (Γ := []) (ρ := .nil) (offs := []) hroom (hFP_c1 c hc hTP) hDisc).1
  refine ⟨_, block_mono h123 (fun _ _ h => h) ?_ (by omega)⟩
  rintro c _ - hc - ⟨rfl, ⟨⟨_, hTP⟩, _, hDisc⟩, _⟩
  have hFinP := (bind_keyC (Γ := []) (ρ := .nil) (offs := []) hroom (hFP_c1 c hc hTP) hDisc).2
  rw [copyFin_length, heVal] at hFinP
  obtain ⟨hfp1, hle1, hle1', _, hmem1⟩ := hTP
  obtain ⟨hfp2, hle2, hle2', _, hmem2⟩ := hDisc
  obtain ⟨hfp3, hle3, hle3', hmem3, hR3⟩ := hFinP
  have hcC := hc.1.2.2.1
  exact ⟨rfl, by rw [hfp3, hfp2, hfp1], by omega, by omega, by rw [hfp2, hfp1] at hR3; exact hR3,
    fun i hi hout => by
      rw [hmem3 i (by omega) (by rw [hfp2, hfp1]; omega), hmem2 i (by omega) (by rw [hfp1]; omega)]
      exact hmem1 i (by omega) (by omega)⟩

open Classical in
private theorem queryPrimCanonClamp_post_bPost {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A A₀ A_g : AnsPred I}
    {clampTag : ClampFnOf I} {rawT : Ty S} (hw : 0 < w) (g : I.Tag)
    (rawClamp : (I.dom g).denote → (I.cod g).denote → rawT.denote)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (hClampEq : ∀ x a, clampTag g x a = clamp x a) (hA₀_eq : ∀ x a, A₀ g x a ↔ A_g g x a)
    (ePost : Expr (emptyOps S) [rawT] (I.cod g))
    (heZero : ∀ v, exprExtra (loopBase (emptyOps S)) ePost (.cons v .nil) = 0)
    (hRawFit : ∀ x a, A₀ g x a → ValFitsW w enc rawT (rawClamp x a))
    (hPostFit : ∀ x a, A₀ g x a → exprFitsW w enc ePost (.cons (rawClamp x a) .nil))
    (hPostEval : ∀ x a, A₀ g x a → ePost.eval (.cons (rawClamp x a) .nil) = clamp x a)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD) (hqfG : ∀ o, QFree (guardC o)) (hlGpos : 0 < lG)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w RAMMacros.none enc p o lS hb regX regC regQ KeepS
        (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w RAMMacros.none A_g p o lG regQ regC regT tG)
    {In : List Bool → rawT.denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w RAMMacros.none enc p o lD hb regC regQ regT regX KeepD
        rawT tD In)
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (rawClamp x a) ∧
      BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let E0 := loopBase (emptyOps S)
    let lPost := exprLen E0 ePost
    let rPost := exprReq E0 ePost
    let TPost := bPost w * ePost.cost
    PrimCanonClamp (O := O) A₀ clampTag w enc A g
      (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
      ((lS + lG + lD + 12) + lPost + 6) (max 3 (rPost + 2))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6) := by
  intro E0 lPost rPost TPost
  obtain ⟨hlP, tPost, htPost, okPost⟩ := compileExpr_ok (M := RAMMacros.none) (enc := enc) E0
    (emptyLoopBase_extOK (bPost_ge_28 w)) (bPost_ge_28 w) (bPost_w_ok w) ePost
  have htPostLe : ∀ ρ : Env [rawT], tPost ρ ≤ TPost := by
    rintro (_ | ⟨v, _ | _⟩); have h1 := htPost (.cons v .nil); rw [heZero v] at h1; omega
  have hCore := queryPrimCanonClamp_core (O := O) (A := A) (A₀ := A₀) (A_g := A_g)
    (clampTag := clampTag) (lTail := (lG + 4 + lD + 3) + lPost + 6) (rMin := max 3 (rPost + 2))
    hw g clamp hClampEq hA₀_eq hA_imp hA_clamp hlG hqfG hlGpos (by omega)
    (le_trans (by decide : 1 ≤ 3) (Nat.le_max_left 3 _))
    (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
    (fun _ _ _ => by rw [codeQueryNPost_length hlS hlG hlD hlP]; omega)
    (tTail := fun x => (tG (L x) + 4 + tD (L x) + 3) + TPost + 6)
    hKS2 hS hOut hdec (fun p o h => ⟨tG, hG₀ p o h⟩) hL fun p offs dst room o hb hr hblk => by
    have hroom3 : 3 ≤ room := le_trans (Nat.le_max_left _ _) hr
    have hroomP : rPost ≤ room - 2 := by have := le_trans (Nat.le_max_right _ _) hr; omega
    let l1 := lS + lG + lD + 12; simp only [codeQueryNPost] at hblk
    obtain ⟨hB1, hBS, hIQ, hBG, hB3, hBD, hB4⟩ := codeQueryN_decomp hlS hlG hlD hblk.left.left
    have hBP : BlockAt p (o + l1) (compileExpr w E0 ePost [dst + 1] (dst + 2) (o + l1)) :=
      blockAt_cast _ hblk.left.right (by rw [codeQueryN_length hlS hlG hlD])
    have hBF : BlockAt p (o + l1 + lPost) (copyFin (dst + 2) dst) :=
      blockAt_cast _ hblk.right (by simp [codeQueryN_length hlS hlG hlD, hlP]; omega)
    have hoL1 : o + (4 + lS) + 1 + (lG + 4 + lD + 3) = o + l1 := by omega
    have hPostOK : ExprOK w RAMMacros.none enc p (o + (4 + lS) + 1 + (lG + 4 + lD + 3)) lPost ePost
        [dst + 1] (dst + 2) (room - 2) (fun _ => TPost) := by
      rw [hoL1]; exact ExprOK.mono_time (okPost p [dst + 1] (dst + 2) (room - 2) (o + l1) hroomP hBP) htPostLe
    refine ⟨hB1, hBS, hIQ, hBG, fun x a ha => ?_⟩
    obtain ⟨bs, hIn, hsp⟩ := hsplitN x a ha
    obtain ⟨gK, hKB⟩ := queryTailN_post_local hw hroom3 g x a (clamp x a) (rawClamp x a)
      ((hA₀_eq x a).mp ha) (hRawFit x a ha) (hPostFit x a ha) (hPostEval x a ha)
      (hG₀ p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 hPostOK (by rw [hoL1]; exact hBF) _ _ _ hIn rfl rfl hsp
    have hLa := hL x a ha
    have hae : (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length =
        (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length := rfl
    have hbsL : bs.length ≤ L x := by have h1 := congrArg List.length hsp; simp only [List.length_append] at h1; omega
    have h1 := hmG hLa; have h2 := hmD hbsL
    refine ⟨gK, block_mono hKB (fun c _ hc => ?_) (fun c _ _ _ _ ⟨hEq, hTP⟩ => ?_) (by omega)⟩
    · obtain ⟨⟨h1', h2', h3', h4', h5', h6', h7'⟩, hwin⟩ := hc
      exact ⟨⟨h1', h2', h3', h4', h5', by omega, fits_mono (by omega) h7'⟩, hwin⟩
    · obtain ⟨hfp, hle, hle', hR, hmem⟩ := hTP
      exact ⟨hEq, hfp, hle, le_trans hle' (by omega), hR, hmem⟩
  have hlEq : 4 + lS + 1 + ((lG + 4 + lD + 3) + lPost + 6) = (lS + lG + lD + 12) + lPost + 6 := by omega
  have htEq : (fun x => 2 * tS x + L x + ((tG (L x) + 4 + tD (L x) + 3) + TPost + 6) + 5) =
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6) := by funext x; omega
  rw [hlEq, htEq] at hCore; exact hCore

end CodeQueryCore

/-! ## §3. Unified `Fig8G` / `Fig8DFG` `.cr` Closer -/

section CrRawCloser

private theorem eq_cast_symm {S : Sig} {u₁ u₂ : Ty S} (h : u₁ = u₂) (a : u₁.denote) :
    (h.symm ▸ (h ▸ a) : u₁.denote) = a := by subst h; rfl

private theorem expr_cast_props {S : Sig} {O : Ops S} {t u₁ u₂ : Ty S} (h : u₁ = u₂)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (E : ExtCode O) (e : Expr O [t] u₂) :
    let e' : Expr O [t] u₁ := h.symm ▸ e
    compileExpr w E e' = compileExpr w E e ∧
    exprLen E e' = exprLen E e ∧
    exprReq E e' = exprReq E e ∧
    e'.cost = e.cost ∧
    (∀ v, exprExtra E e' (.cons v .nil) = exprExtra E e (.cons v .nil)) ∧
    (∀ v, exprFitsW w enc e' (.cons v .nil) ↔ exprFitsW w enc e (.cons v .nil)) ∧
    (∀ v, e'.eval (.cons v .nil) = h.symm ▸ e.eval (.cons v .nil)) := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => Iff.rfl, fun _ => rfl⟩

private theorem nser_cast_props {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {q : Fin numRegs} {t₁ t₂ : Ty S} (h : t₁ = t₂) (S0 : NSerI w enc q t₂ [])
    (r : Fin numRegs) :
    let S0' : NSerI w enc q t₁ [] := h.symm ▸ S0
    nwSerCode S0' r = nwSerCode S0 r ∧ S0'.len = S0.len ∧
    (∀ x, S0'.time x = S0.time (h ▸ x)) ∧ (∀ x, S0'.bits x = S0.bits (h ▸ x)) := by
  subst h; exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- Unified `.cr` `PrimClampOKC` + `PrimCanonC` closer shared by `Fig8G` (`f8ChalQC_at`) and
`Fig8DFG` (`dfChalQC_at`). -/
private theorem smChalQC_cr_canonClamp {ℓ w cap capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [OracleRangeCodec W] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hw0 : 0 < w) (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hLaw : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (crTag : I.Tag) (hDomCr : I.dom crTag = .bool) (hCodCr : I.cod crTag = .opt fig8StT)
    (S0 : NSerI w (aEnc ℓ Pt) regQ .bool [])
    (hbits : ∀ x : (I.dom crTag).denote, S0.bits (hDomCr ▸ x) =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ
        (.inr (.inr crTag)) x))
    (hlay : ∀ (x : (I.dom crTag).denote) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := W)
          (.inr (hI.toQ crTag x)) (hI.ansFwd crTag x (hCodCr.symm ▸ a)) =
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a))
    {A A₀ : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (hA₀ : ∀ x a, A₀ (.inr (.inr crTag)) x a ↔ sessWireAnsA hI cap (.inr (.inr crTag)) x a)
    (hA_eq : ∀ x (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      A (.inr (.inr crTag)) x (hCodCr.symm ▸ a) ↔
        sessWireAnsA hI cap (.inr (.inr crTag)) x (hCodCr.symm ▸ a) ∧
          ValFitsW w (aEnc ℓ Pt) (.opt fig8StT) a ∧
          NatLeavesLt (capNat + 1) (.opt fig8StT) a ∧
          ∀ yps, a.map fig8StOfV = some yps → ∀ k > yps.tcur, yps.vR k = none)
    {clampFn : ClampFnOf (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (hClampCr : ∀ x (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      clampFn (.inr (.inr crTag)) x (hCodCr.symm ▸ a) = hCodCr.symm ▸ clampCr capNat a) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
    let E0 := loopBase (emptyOps (atomicSig ℓ Pt))
    let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) cap
    let gQ := codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk cap)
      (sLayPtDesCodeCap w hw0 capNat fig8CrRawT hntRaw) (compileExpr w E0 ePost)
      (5 + S0.len + 5) 5 (sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw)
    let lQ := ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw + 12) +
      exprLen E0 ePost + 6
    let rQ := max 3 (exprReq E0 ePost + 2)
    let XQ : (J_re.dom (.inr (.inr crTag))).denote → ℕ := fun x =>
      let Lx := (BitCodec.encode (BR.toQ (.inr (.inr crTag)) x)).length + cap
      B * J_re.qCost (.inr (.inr crTag)) +
        (2 * (5 + S0.time (hDomCr ▸ x) + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt fig8CrRawT hntRaw) w Lx + 12 + bPost w * ePost.cost + 6)
    PrimCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      A₀ clampFn w (aEnc ℓ Pt) A (.inr (.inr crTag)) gQ lQ rQ XQ := by
  intro f J_re BR hntRaw E0 ePost gQ lQ rQ XQ
  let _ := BR.domCodec; let _ := BR.pairCodec
  let S0' : NSerI w (aEnc ℓ Pt) regQ (J_re.dom (.inr (.inr crTag))) [] := hDomCr.symm ▸ S0
  let ePost' : Expr (emptyOps (atomicSig ℓ Pt)) [fig8CrRawT] (J_re.cod (.inr (.inr crTag))) :=
    hCodCr.symm ▸ ePost
  obtain ⟨hSc, hSl, hSt, hSb⟩ := nser_cast_props hDomCr S0 regX
  obtain ⟨hEc, hEl, hEr, hEcost, hEx, hEf, hEv⟩ := expr_cast_props hCodCr w (aEnc ℓ Pt) E0 ePost
  have hdec : ∀ x : (J_re.dom (.inr (.inr crTag))).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(.inr (.inr crTag) : J_re.Tag), x⟩ : Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(.inr (.inr crTag) : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hLaw ⟨(.inr (.inr crTag) : J_re.Tag), x⟩ []
  have hlenEq : ∀ x (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      A₀ (.inr (.inr crTag)) x (hCodCr.symm ▸ a) ↔
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a)).length ≤ cap := by
    intro x a; rw [hA₀ x (hCodCr.symm ▸ a)]
    change (primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := W) (.inr (hI.toQ crTag x))
      (hI.ansFwd crTag x (hCodCr.symm ▸ a))).length ≤ cap ↔ _
    rw [hlay x a]
  have hBoth := queryPrimCanonClamp_post_bPost
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
    (A := A) (A₀ := A₀) (A_g := sessWireAnsA hI cap) (clampTag := clampFn) (rawT := fig8CrRawT)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0'.bits x) ∧ n = (S0'.bits x).length)
    (In := fun bs v => ∃ y, bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) y ∧
      Fits w bs.length ∧ v = clampNat capNat fig8CrRawT hntRaw y)
    hw0 (.inr (.inr crTag)) (fun _ a => clampCrRaw capNat (hCodCr ▸ a))
    (fun _ a => hCodCr.symm ▸ clampCr capNat (hCodCr ▸ a))
    (fun x a => by
      have ha : hCodCr.symm ▸ (hCodCr ▸ a) = a := eq_cast_symm hCodCr a
      conv_lhs => rw [← ha]
      exact hClampCr x (hCodCr ▸ a))
    hA₀ ePost'
    (fun v => by dsimp only [ePost']; erw [hEx v]; exact crPostExpr_exprExtra cap v)
    (fun x a ha0 => by
      rw [← eq_cast_symm hCodCr a] at ha0
      exact valFitsW_clampNat hcapNat fig8CrRawT hntRaw (toCrRaw (hCodCr ▸ a))
        (fits_mono ((hlenEq x (hCodCr ▸ a)).mp ha0) hcap))
    (fun x a ha0 => by
      rw [← eq_cast_symm hCodCr a] at ha0
      dsimp only [ePost']; exact (hEf _).mpr (crPost_fitsW_of_len hw0 hcap ((hlenEq x (hCodCr ▸ a)).mp ha0)))
    (fun x a ha0 => by
      rw [← eq_cast_symm hCodCr a] at ha0
      dsimp only [ePost']; erw [hEv]
      exact congrArg (fun z => hCodCr.symm ▸ z) (crPost_eval_of_len ((hlenEq x (hCodCr ▸ a)).mp ha0)))
    (fun x a ha => by
      have heq := eq_cast_symm hCodCr a
      rw [← heq] at ha
      obtain ⟨ha0, _, hnl, hcr⟩ := (hA_eq x (hCodCr ▸ a)).mp ha
      refine ⟨(hA₀ x a).mpr (heq ▸ ha0), ?_⟩
      exact (congrArg (fun z => hCodCr.symm ▸ z) (clampCr_eq_self (hCodCr ▸ a) hnl hcr)).trans heq)
    (fun x a ha0 => by
      rw [← eq_cast_symm hCodCr a] at ha0
      have ha0' := (hlenEq x (hCodCr ▸ a)).mp ha0
      exact (hA_eq x (clampCr capNat (hCodCr ▸ a))).mpr
        ⟨(hA₀ x _).mp ((hlenEq x (clampCr capNat (hCodCr ▸ a))).mpr
            (le_trans (toCrRaw_clampCr_length_le (hCodCr ▸ a)) ha0')),
         valFitsW_ofCrRaw (valFitsW_clampNat hcapNat fig8CrRawT hntRaw (toCrRaw (hCodCr ▸ a))
            (fits_mono ha0' hcap)),
         natLeavesLt_ofCrRaw (natLeavesLt_clampNat capNat fig8CrRawT hntRaw (toCrRaw (hCodCr ▸ a))),
         ofCrRaw_vR_gt_tcur (clampCrRaw capNat (hCodCr ▸ a))⟩)
    (nwSerCode_length S0' regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCodeCap_length w hw0 capNat fig8CrRawT hntRaw)
    (qfree_pqLenGuardBlk cap) (by decide) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0' RAMMacros.none p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by
      have hb' : S0'.bits x = BitCodec.encode (BR.toQ (.inr (.inr crTag)) x) :=
        (hSb x).trans (hbits x)
      rw [hb'] at hws hn; exact ⟨hws, hn⟩)
    hdec
    (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI RAMMacros.none p o hblk)
    (fun p o hb hblk => sLayPt_desFOKN_clamp hw0 hcapNat hPt fig8CrRawT fig8CrRawT_adm RAMMacros.none p o hb hblk)
    (fun x a ha0 => by
      have heq := eq_cast_symm hCodCr a
      rw [← heq] at ha0
      have ha0' := (hlenEq x (hCodCr ▸ a)).mp ha0
      have hlay' : primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := W)
          (.inr (hI.toQ crTag x)) (hI.ansFwd crTag x a) =
          layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw (hCodCr ▸ a)) := by
        conv_lhs => rw [← heq]
        exact hlay x (hCodCr ▸ a)
      exact ⟨primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := W) (.inr (hI.toQ crTag x)) (hI.ansFwd crTag x a),
        ⟨toCrRaw (hCodCr ▸ a), hlay', by rw [hlay']; exact fits_mono ha0' hcap, rfl⟩,
        sessWire_pair_split hSplitW hI (.inr (.inr crTag)) x a⟩)
    (fun x a ha0 => by
      have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hSplitW hI (.inr (.inr crTag)) x a
      have ha0w := (hA₀ x a).mp ha0
      change ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec.encode ⟨⟨.inr (.inr crTag), x⟩, a⟩).length ≤
        (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inr crTag)) x)).length + cap
      rw [hsp, List.length_append]; exact Nat.add_le_add_left ha0w _)
    (fun _ _ _ => le_rfl) (ndesTD_mono (sLayPt ℓ Pt fig8CrRawT hntRaw) w)
  have hBoth' := primCanonClamp_mono_time (Y₂ := XQ) hBoth (fun x => by
    dsimp only [XQ, ePost']; erw [hSt x, hEcost]; exact Nat.le_add_left _ _)
  dsimp only [gQ, lQ, rQ]
  rw [← hSc, ← hSl, ← hEc, ← hEl, ← hEr]
  exact hBoth'

end CrRawCloser

/-! ## §4. Tag-Level `PrimClampOKC` + `PrimCanonC` Specializations -/

section TagSpecializations

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem sessTag_primCanonClamp_at_cap {w cap : ℕ} (hw0 : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A A₀ : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {clampFn : ClampFnOf (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (hAg : ∀ x y, A g x y ↔ sessWireAnsA hI cap g x y)
    (hA₀g : ∀ x y, A₀ g x y ↔ sessWireAnsA hI cap g x y)
    (hClampId : ∀ x y, clampFn g x y = y)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hno : layNoNatTag
      (sLay ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) = true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y,
      primAddAnsBits ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) y) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    PrimCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      A₀ clampFn w (aEnc ℓ Pt) A g
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCode w hw0 (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (fun x => let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap + 12) := by
  intro J_base B J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  exact queryPrimCanonClamp_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
    (A := A) (A₀ := A₀) (A_g := sessWireAnsA hI cap) (clampTag := clampFn) (capAns := fun _ => cap)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) v ∧ Fits w bs.length)
    hw0 (g : J_re.Tag) (fun _ y => y) hClampId hA₀g
    (fun x y hy => ⟨(hA₀g x y).mpr ((hAg x y).mp hy), rfl⟩)
    (fun x y hy0 => (hAg x y).mpr ((hA₀g x y).mp hy0))
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCode_length w hw0 (J_base.cod g) (adm_noTbl _ ha))
    (qfree_pqLenGuardBlk cap) (by decide) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 RAMMacros.none p o hb regX hblk)
    (fun _ _ x ⟨hws, hn⟩ => by
      change _ = packBits w (BitCodec.encode (B.toQ g x)) ∧ _ = (BitCodec.encode (B.toQ g x)).length
      rw [← hbits x]; exact ⟨hws, hn⟩)
    (fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ [])
    (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI RAMMacros.none p o hblk)
    (fun p o hb hblk => sLayPt_desFOKN_of_fits hw0 hPt (J_base.cod g) ha
      ((layNoNatTag_sLayPt _ _).trans hno) RAMMacros.none p o hb hblk)
    (fun x y hy0 => ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
      ⟨(hlay x y).trans (sLayPt_layEnc_eq_sLay (J_base.cod g) (adm_noTbl _ ha) y).symm,
        fits_mono ((hA₀g x y).mp hy0) hcap⟩, (hA₀g x y).mp hy0, sessWire_pair_split hSplitW hI g x y⟩)
    (fun x y hy0 => by
      change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤ (BitCodec.encode (B.toQ g x)).length + cap
      rw [sessWire_pair_split hSplitW hI g x y, List.length_append]
      exact Nat.add_le_add_left ((hA₀g x y).mp hy0) _)
    (fun _ _ _ => le_rfl) (ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w)

private theorem sessTag_primCanonClamp_capNat_tight {w cap capNat : ℕ} (hw0 : 0 < w)
    (hcap : Fits w cap) (hcapNat : Fits w capNat)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A A₀ : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {clampFn : ClampFnOf (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hAg : ∀ x y, A g x y ↔
      sessWireAnsA hI cap g x y ∧
        ValFitsW w (aEnc ℓ Pt) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y ∧
        NatLeavesLt (capNat + 1) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y)
    (hA₀g : ∀ x y, A₀ g x y ↔ sessWireAnsA hI cap g x y)
    (hClampEq : ∀ x y,
      clampFn g x y = clampNat capNat ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g)
        (adm_noTbl _ ha) y)
    (S0 : NSerI w (aEnc ℓ Pt) regQ ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y,
      primAddAnsBits ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) y) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    let tDes := if tyNoList (J_base.cod g) = true then
        ndesTD65 (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap
      else ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap
    PrimCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      A₀ clampFn w (aEnc ℓ Pt) A g
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (fun x => let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 + tDes + 12) := by
  intro J_base B J_re BR tDes; let _ := BR.domCodec; let _ := BR.pairCodec
  let hnt := adm_noTbl (J_base.cod g) ha
  have hlayPt : ∀ x y, primAddAnsBits (B.toQ g x) (B.ansFwd g x y) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y :=
    fun x y => (hlay x y).trans (sLayPt_layEnc_eq_sLay (J_base.cod g) hnt y).symm
  let tDF : ℕ → ℕ := fun m => if tyNoList (J_base.cod g) = true then
    ndesTD65 (sLayPt ℓ Pt (J_base.cod g) hnt) w m else ndesTD (sLayPt ℓ Pt (J_base.cod g) hnt) w m
  exact queryPrimCanonClamp_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
    (A := A) (A₀ := A₀) (A_g := sessWireAnsA hI cap) (clampTag := clampFn) (capAns := fun _ => cap)
    (tD := tDF) (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => ∃ y, bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y ∧
      Fits w bs.length ∧ v = clampNat capNat (J_base.cod g) hnt y)
    hw0 (g : J_re.Tag) (fun _ y => clampNat capNat (J_base.cod g) hnt y) hClampEq hA₀g
    (fun x y hy => let ⟨hy0, _, hnl'⟩ := (hAg x y).mp hy; ⟨(hA₀g x y).mpr hy0, clampNat_eq_self _ hnt y hnl'⟩)
    (fun x y hy0 => by
      have hyw := (hA₀g x y).mp hy0; dsimp only [sessWireAnsA] at hyw; erw [hlayPt x y] at hyw
      refine (hAg x _).mpr ⟨?_, valFitsW_clampNat hcapNat _ hnt y (fits_mono hyw hcap),
        natLeavesLt_clampNat capNat _ hnt y⟩
      dsimp only [sessWireAnsA]; erw [hlayPt x _]; exact le_trans (layEnc_clampNat_length_le _ hnt y) hyw)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCodeCap_length w hw0 capNat (J_base.cod g) hnt)
    (qfree_pqLenGuardBlk cap) (by decide) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 RAMMacros.none p o hb regX hblk)
    (fun _ _ x ⟨hws, hn⟩ => by
      change _ = packBits w (BitCodec.encode (B.toQ g x)) ∧ _ = (BitCodec.encode (B.toQ g x)).length
      rw [← hbits x]; exact ⟨hws, hn⟩)
    (fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ [])
    (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI RAMMacros.none p o hblk)
    (fun p o hb hblk => by
      by_cases hnl : tyNoList (J_base.cod g) = true
      · have hEq : tDF = ndesTD65 (sLayPt ℓ Pt (J_base.cod g) hnt) w := funext fun _ => by simp [tDF, hnl]
        rw [hEq]; exact sLayPt_desFOKN_clamp_tight hw0 hcapNat hPt (J_base.cod g) ha hnl RAMMacros.none p o hb hblk
      · have hEq : tDF = ndesTD (sLayPt ℓ Pt (J_base.cod g) hnt) w := funext fun _ => by simp [tDF, hnl]
        rw [hEq]; exact sLayPt_desFOKN_clamp hw0 hcapNat hPt (J_base.cod g) ha RAMMacros.none p o hb hblk)
    (fun x y hy0 => ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
      ⟨y, hlayPt x y, fits_mono ((hA₀g x y).mp hy0) hcap, rfl⟩,
      (hA₀g x y).mp hy0, sessWire_pair_split hSplitW hI g x y⟩)
    (fun x y hy0 => by
      change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤ (BitCodec.encode (B.toQ g x)).length + cap
      rw [sessWire_pair_split hSplitW hI g x y, List.length_append]
      exact Nat.add_le_add_left ((hA₀g x y).mp hy0) _)
    (fun _ _ _ => le_rfl)
    (fun a b hab => by
      dsimp only [tDF]; split_ifs
      · exact ndesTD65_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w hab
      · exact ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w hab)

end TagSpecializations

private theorem nativeQueryPrimCanonNPt_cap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ιT : Type} {T : OracleSpec ιT} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} (hw : 0 < w) (capf : I.Tag → ℕ) (g : I.Tag) (hcap : Fits w (capf g))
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
          layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y)
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g' : I.Tag, (I.dom g').denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    (hBuf : ∀ x, Q g x →
      qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))) :
    PrimCanonC (O := O) P Q qBufOK w (aEnc ℓ Pt)
      (fun g' _ y =>
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤ capf g')
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capf g))
        (sLayPtDesCode w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g))) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)) + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capf g
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w (capf g) + 12) := by
  let A : AnsPred I := fun g' _ y =>
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤ capf g'
  let A_g : AnsPred I := fun g' _ y =>
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤ capf g
  exact (queryPrimCanonClamp_cap (O := O) (A := A) (A₀ := A) (A_g := A_g)
    (clampTag := fun _ _ y => y) (capAns := fun _ => capf g) (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) v ∧ Fits w bs.length)
    hw g (fun _ y => y) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ hy => ⟨hy, rfl⟩) (fun _ _ hy => hy)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length (capf g))
    (sLayPtDesCode_length w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)))
    (qfree_pqLenGuardBlk (capf g)) (by decide) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw regQ_ge13 S0 RAMMacros.none p o hb regX hblk)
    (fun _ _ x ⟨hws, hn⟩ => by rw [hbits x] at hws hn; exact ⟨hws, hn⟩) hdec
    (fun _ _ hblk => lenGuardOK (fun g' _ y =>
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length)
      (fun _ _ _ => Iff.rfl) (fun g' x y => by rw [hsplit g' x y, List.length_append])
      hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
    (fun p o hb hblk => sLayPt_desFOKN_of_fits hw hPt (I.cod g) (hadm g) hno RAMMacros.none p o hb hblk)
    (fun x y hy => ⟨_, ⟨rfl, fits_mono hy hcap⟩, hy, hsplit g x y⟩)
    (fun x y hy => by rw [hsplit g x y, List.length_append]; exact Nat.add_le_add_left hy _)
    (fun _ _ _ => le_rfl) (ndesTD_mono (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w)).2 P Q qBufOK hBuf

/-! ## §5. Clamping Maps & `A₀` Answer-Length Predicates (`FsG`, `Fig8G`, `Fig8DFG`) -/

section ClampingDefs

/-- Non-challenger tag predicate (`true` on `.inl _` and `.inr (.inl _)`, `false` on `.inr (.inr _)`). -/
@[expose] def isNonChalTag {α β γ : Type} : α ⊕ β ⊕ γ → Prop
  | .inr (.inr _) => False
  | _ => True

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Unclamped length-only `AnsPred` on `FsG Pt ℓ` (`capOp` on primitives, `capTag` on challenger). -/
@[expose] def fsAnsA₀_opCap (capOp : SessOp → ℕ) (capTag : FSAEADTag → ℕ) :
    AnsPred (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
  sessAnsPred_opCap (fsaeadHeaderWireBij ℓ Pt) capOp
    (fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y)

/-- Tag-wise clamping function on `FsG Pt ℓ` (`clampNat capNat` on `.inr (.inr g₀)`, `id` elsewhere). -/
@[expose] def fsClampFn {w : ℕ} (hw0 : 0 < w) (capNat : ℕ) :
    ClampFnOf (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
  | .inr (.inr g₀), _, y =>
      clampNat capNat ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadHeaderCod_adm g₀)) y
  | .inl _, _, y => y
  | .inr (.inl _), _, y => y

theorem fsAnsA₀_eq_on_nonChal {w capNat : ℕ} (capOp : SessOp → ℕ) (capTag : FSAEADTag → ℕ)
    (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag)
    (x : _) (y : _) (hg : isNonChalTag g) :
    fsAnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) capOp capTag g x y ↔
      fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w capOp capTag capNat g x y := by
  rcases g with _ | (_ | _) <;> (first | rfl | exact False.elim hg)

theorem fsClampFn_eq_on_nonChal {w capNat : ℕ} (hw0 : 0 < w)
    (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag)
    (x : _) (y : _) (hg : isNonChalTag g) :
    fsClampFn (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hw0 capNat g x y = y := by
  rcases g with _ | (_ | _) <;> (first | rfl | exact False.elim hg)

section Fig8DFClamps

variable [Inhabited Pt]

/-- Unclamped length-only `AnsPred` on `Fig8G Pt ℓ`. -/
@[expose] def fig8AnsA₀_opCap (capOp : SessOp → ℕ) (capTag : SMTag → ℕ) :
    AnsPred (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  sessAnsPred_opCap (fig8SmWireBij ℓ Pt) capOp
    (fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y)

/-- Tag-wise clamping function on `Fig8G Pt ℓ`. -/
@[expose] def fig8ClampFn {w : ℕ} (hw0 : 0 < w) (capNat : ℕ) :
    ClampFnOf (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
  | .inr (.inr .tr), _, y => clampNat capNat ((fig8SmIface ℓ Pt).cod .tr) (adm_noTbl _ (fig8Cod_adm_ne_cr .tr (by decide))) y
  | .inr (.inr .ch), _, y => clampNat capNat ((fig8SmIface ℓ Pt).cod .ch) (adm_noTbl _ (fig8Cod_adm_ne_cr .ch (by decide))) y
  | .inr (.inr .dl), _, y => clampNat capNat ((fig8SmIface ℓ Pt).cod .dl) (adm_noTbl _ (fig8Cod_adm_ne_cr .dl (by decide))) y
  | .inr (.inr .ij), _, y => clampNat capNat ((fig8SmIface ℓ Pt).cod .ij) (adm_noTbl _ (fig8Cod_adm_ne_cr .ij (by decide))) y
  | .inr (.inr .cr), _, y => clampCr capNat y
  | .inl _, _, y => y
  | .inr (.inl _), _, y => y

/-- Unclamped length-only `AnsPred` on `Fig8DFG Pt ℓ`. -/
@[expose] def dfAnsA₀_opCap (capOp : SessOp → ℕ) (capTag : SMTagDF → ℕ) :
    AnsPred (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  sessAnsPred_opCap (fig8SmDFWireBij ℓ Pt) capOp
    (fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y)

/-- Tag-wise clamping function on `Fig8DFG Pt ℓ`. -/
@[expose] def dfClampFn {w : ℕ} (hw0 : 0 < w) (capNat : ℕ) :
    ClampFnOf (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))
  | .inr (.inr .tr), _, y => clampNat capNat ((fig8SmIfaceDF ℓ Pt).cod .tr) (adm_noTbl _ (fig8DFCod_adm_ne_cr .tr (by decide))) y
  | .inr (.inr .ch), _, y => clampNat capNat ((fig8SmIfaceDF ℓ Pt).cod .ch) (adm_noTbl _ (fig8DFCod_adm_ne_cr .ch (by decide))) y
  | .inr (.inr .dl), _, y => clampNat capNat ((fig8SmIfaceDF ℓ Pt).cod .dl) (adm_noTbl _ (fig8DFCod_adm_ne_cr .dl (by decide))) y
  | .inr (.inr .ij), _, y => clampNat capNat ((fig8SmIfaceDF ℓ Pt).cod .ij) (adm_noTbl _ (fig8DFCod_adm_ne_cr .ij (by decide))) y
  | .inr (.inr .df), _, y => clampNat capNat ((fig8SmIfaceDF ℓ Pt).cod .df) (adm_noTbl _ (fig8DFCod_adm_ne_cr .df (by decide))) y
  | .inr (.inr .cr), _, y => clampCr capNat y
  | .inl _, _, y => y
  | .inr (.inl _), _, y => y

theorem fig8AnsA₀_eq_on_nonChal {w capNat : ℕ} (capOp : SessOp → ℕ) (capTag : SMTag → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag)
    (x : _) (y : _) (hg : isNonChalTag g) :
    fig8AnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) capOp capTag g x y ↔
      fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w capOp capTag capNat g x y := by
  rcases g with _ | (_ | _) <;> (first | rfl | exact False.elim hg)

omit [Inhabited Pt] in
theorem fig8ClampFn_eq_on_nonChal {w capNat : ℕ} (hw0 : 0 < w)
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag)
    (x : _) (y : _) (hg : isNonChalTag g) :
    fig8ClampFn (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hw0 capNat g x y = y := by
  rcases g with _ | (_ | _) <;> (first | rfl | exact False.elim hg)

theorem dfAnsA₀_eq_on_nonChal {w capNat : ℕ} (capOp : SessOp → ℕ) (capTag : SMTagDF → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (x : _) (y : _) (hg : isNonChalTag g) :
    dfAnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) capOp capTag g x y ↔
      dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w capOp capTag capNat g x y := by
  rcases g with _ | (_ | _) <;> (first | rfl | exact False.elim hg)

omit [Inhabited Pt] in
theorem dfClampFn_eq_on_nonChal {w capNat : ℕ} (hw0 : 0 < w)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (x : _) (y : _) (hg : isNonChalTag g) :
    dfClampFn (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hw0 capNat g x y = y := by
  rcases g with _ | (_ | _) <;> (first | rfl | exact False.elim hg)

end Fig8DFClamps
end ClampingDefs

/-! ## §6. All 10 Session `QueryCodeCanonOn` & `QueryCodeClampOKOn` Instances -/

section QueryCodes

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem sessAnsPred_opCap_prim_iff_local {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (capOp : SessOp → ℕ)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (x : _) (y : _) (o : SessOp)
    (ho : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := I) g = some o) :
    sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI capOp A_chal g x y ↔
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (capOp o) g x y := by
  rcases g with _ | (⟨s, hs⟩ | _)
  · dsimp only [sessAnsPred_opCap]; rw [ho]
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · dsimp only [sessOpOfBaseTag] at ho; injection ho with hEq; subst hEq; rfl
  · cases ho

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sLay_lpub_plain_layEnc
    (p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
      BitCodec.encode (lpubOfV p.1, p.2) := by
  rcases p with ⟨pv, m⟩; rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl

omit [DecidableEq Pt] [Zero Pt] in
private theorem fsHdrAns_layEnc (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (.inr (fsHdrToQ ℓ Pt g₀ x))
        (fsHdrAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y := by
  cases g₀ with
  | tr | ch => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := lctT) _ lctOfV (sLay_lct_layEnc _) y).symm
  | cs => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT) _ fsSendStOfV (sLay_fsSendSt_layEnc _) y).symm
  | cr =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod fsSendStT fsRecvStT)
        (adm_noTbl (.prod fsSendStT fsRecvStT) rfl) (fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs))
        (fun ⟨ss, rs⟩ => by rw [sLay, layEnc_prod, sLay_fsSendSt_layEnc _ ss, sLay_fsRecvSt_layEnc _ rs]; rfl) y).symm
  | dl | ij =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRrT (.prod lpubT PlainT)) _
        (fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _ _ sLay_lpub_plain_layEnc) y).symm

private theorem mkSessQueryCodeAll_opCap_canonClamp {w B : ℕ} {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcap : ∀ o, Fits w (capOp o))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A A₀ : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {clampFn : ClampFnOf (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (hAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o → (A g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (hA₀prim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o → (A₀ g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (hClampPrim : ∀ g x y, isNonChalTag g → clampFn g x y = y)
    (chalQC : QueryCode I)
    (hChal : ∀ g₀ : I.Tag,
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      letI := BR.domCodec; letI := BR.pairCodec
      PrimCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        A₀ clampFn w (aEnc ℓ Pt) A (.inr (.inr g₀)) (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)
        (fun x => B * J_re.qCost (.inr (.inr g₀)) + chalQC.XQ g₀ x)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    QCodeCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      A₀ clampFn w (aEnc ℓ Pt) A B (fun _ => True)
      (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)) := by
  intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  have mkTag : ∀ (g : J_re.Tag) (op : SessOp),
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) g = some op →
      isNonChalTag g → (hadm : adm ℓ Pt (J_re.cod g) = true) →
      layNoNatTag (sLay ℓ Pt (J_re.cod g) (adm_noTbl _ hadm)) = true →
      (S0 : NSerI w (aEnc ℓ Pt) regQ (J_re.dom g) []) →
      (∀ x, S0.bits x = BitCodec.encode (BR.toQ g x)) →
      (∀ x y, primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := W) (BR.toQ g x) (BR.ansFwd g x y) =
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt (J_re.cod g) (adm_noTbl _ hadm)) y) →
      PrimCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        A₀ clampFn w (aEnc ℓ Pt) A g
        (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capOp op))
          (sLayPtDesCode w hw0 (J_re.cod g) (adm_noTbl _ hadm)) (5 + S0.len + 5) 5)
        ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (J_re.cod g) (adm_noTbl _ hadm) + 12) 1
        (fun x => B * J_re.qCost g +
          (let Lx := (BitCodec.encode (BR.toQ g x)).length + capOp op
           2 * (5 + S0.time x + 5) + Lx + 4 +
             ndesTD (sLayPt ℓ Pt (J_re.cod g) (adm_noTbl _ hadm)) w (capOp op) + 12)) := by
    intro g op hOp hNC hadm hno S0 hbits hlay
    exact primCanonClamp_mono_time (sessTag_primCanonClamp_at_cap (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (A := A) (A₀ := A₀)
      (clampFn := clampFn) hw0 (hcap op) hPt hLawful hSplitW hI g
      (fun x y => hAprim _ x y op hOp) (fun x y => hA₀prim _ x y op hOp)
      (fun x y => hClampPrim _ x y hNC) hadm hno S0 hbits hlay)
      (fun _ => Nat.le_add_left _ (B * J_re.qCost g))
  have hBothTag : ∀ (g : J_re.Tag),
      let qc := reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)
      PrimCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        A₀ clampFn w (aEnc ℓ Pt) A g (qc.gQ g) (qc.lQ g) (qc.rQ g)
        (fun x => B * J_re.qCost g + qc.XQ g x) := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀))
    · exact nomatch h
    · exact mkTag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) .ptEnc rfl trivial rfl rfl
        (ptEncDomSer w regQ_ge13 [false]) (ptEncDomSer_bits (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (sLay_layEnc PK _ y).symm)
    · exact mkTag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) (.sym o) rfl trivial (symCod_adm o)
        (by cases o <;> rfl) (symOpDomSer w regQ_ge13 [false] o)
        (symOpDomSer_bits w regQ_ge13 [false] o) (fun _ y => (symCod_layEnc o _ y).symm)
    · exact mkTag (.inl ⟨.inl (.inl (.inr o)), h⟩) (.grp o) rfl trivial (grpCod_adm o)
        (by cases o <;> rfl) (grpOpDomSer w regQ_ge13 [false] o)
        (grpOpDomSer_bits w regQ_ge13 [false] o) (fun _ y => (grpCod_layEnc o _ y).symm)
    · exact mkTag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) .ptDec rfl trivial rfl rfl
        (ptDecDomSer w regQ_ge13 [false]) (ptDecDomSer_bits w regQ_ge13 [false])
        (fun _ y => (sLay_layEnc (.opt PtT) _ y).symm)
    · cases o with
      | decEncCheck =>
        exact mkTag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) (.curve .decEncCheck) rfl trivial rfl rfl
          (curveOpDomSer w regQ_ge13 [false] .decEncCheck) (curveOpDomSer_bits w regQ_ge13 [false] .decEncCheck)
          (fun _ y => (sLay_layEnc .bool _ y).symm)
      | checkRatchetKeyOnCurve =>
        exact mkTag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) (.curve .checkRatchetKeyOnCurve)
          rfl trivial rfl rfl (curveOpDomSer w regQ_ge13 [false] .checkRatchetKeyOnCurve)
          (curveOpDomSer_bits w regQ_ge13 [false] .checkRatchetKeyOnCurve)
          (fun _ y => (sLay_layEnc .bool _ y).symm)
    · by_cases ho : spqrOpFlat o = true
      · dsimp only [reSampQC, mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap, mkSessQueryCodeAll, sessOpOfBaseTag]
        simp only [ho, ↓reduceDIte]
        exact mkTag (.inl ⟨.inr o, h⟩) (.spqr o) rfl trivial (spqrCod_adm o) (by cases o <;> rfl)
          (spqrFlatOpDomSer w regQ_ge13 [false] o ho) (spqrFlatOpDomSer_bits w regQ_ge13 [false] o ho)
          (fun _ y => (spqrCod_layEnc o _ y).symm)
      · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
        subst ho'
        exact mkTag (.inl ⟨.inr .spqrChainAddEpoch, h⟩) (.spqr .spqrChainAddEpoch) rfl trivial
          (spqrCod_adm .spqrChainAddEpoch) rfl (spqrChainAddEpochDomSer w regQ_ge13 [false])
          (spqrChainAddEpochDomSer_bits w regQ_ge13 [false])
          (fun _ y => (spqrCod_layEnc .spqrChainAddEpoch _ y).symm)
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact mkTag (.inr (.inl ⟨.base .pt, h⟩)) .samplePt rfl trivial rfl rfl
          (samplePtDomSer w regQ_ge13 [false])
          (fun x => by cases x; exact samplePtDomSer_bits w regQ_ge13 [false] ())
          (fun _ y => (sLay_layEnc PtT _ y).symm)
    · exact hChal g₀
  exact ⟨fun g _ => (hBothTag g).1, fun P Q qBufOK hBuf g _ => (hBothTag g).2 P Q qBufOK (hBuf g)⟩

private theorem mkSessQueryCodeOfChal_opCap_canonClamp {w B : ℕ} {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcap : ∀ o, Fits w (capOp o))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A A₀ : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {clampFn : ClampFnOf (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (hAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o → (A g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (hA₀prim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o → (A₀ g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (hClampPrim : ∀ g x y, isNonChalTag g → clampFn g x y = y)
    (chalQC : QueryCode I)
    (hChal : ∀ g₀ : I.Tag,
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      letI := BR.domCodec; letI := BR.pairCodec
      PrimCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        A₀ clampFn w (aEnc ℓ Pt) A (.inr (.inr g₀)) (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)
        (fun x => B * J_re.qCost (.inr (.inr g₀)) + chalQC.XQ g₀ x)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    QCodeCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      A₀ clampFn w (aEnc ℓ Pt) A B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) g = true)
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)) := by
  intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  have hAll := mkSessQueryCodeAll_opCap_canonClamp (B := B) (A := A) (A₀ := A₀) (clampFn := clampFn)
    hw0 hcap hPt hLawful hSplitW hI hAprim hA₀prim hClampPrim chalQC hChal
  have hEqQC : ∀ g : J_re.Tag, sessFlatTag g = true →
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)).gQ g =
        (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).gQ g ∧
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)).lQ g =
        (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).lQ g ∧
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)).rQ g =
        (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).rQ g ∧
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)).XQ g =
        (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).XQ g := by
    rintro (⟨(((p | (⟨⟩ | _)) | _) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | _)) hU
    · exact nomatch h
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · have ho : spqrOpFlat o = true := hU
      dsimp only [reSampQC, mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap,
        mkSessQueryCodeOfChal, mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap, mkSessQueryCodeAll,
        sessOpOfBaseTag]; simp only [ho, ↓reduceDIte]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _) <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨fun g hU => let ⟨h1, h2, h3, h4⟩ := hEqQC g hU; by rw [h1, h2, h3, h4]; exact hAll.1 g trivial,
    fun P Q qBufOK hBuf g hU => let ⟨h1, h2, h3, h4⟩ := hEqQC g hU; by rw [h1, h2, h3, h4]; exact hAll.2 P Q qBufOK hBuf g trivial⟩

private theorem unclampSessQC_canonOn {w capChal B : ℕ} {capOp : SessOp → ℕ}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLaw : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hadm : ∀ g₀ : I.Tag, adm ℓ Pt (I.cod g₀) = true)
    (hno : ∀ g₀ : I.Tag, layNoNatTag (sLay ℓ Pt (I.cod g₀) (adm_noTbl _ (hadm g₀))) = true)
    (S0 : ∀ g₀ : I.Tag, NSerI w (aEnc ℓ Pt) regQ (I.dom g₀) [])
    (hbits : ∀ g₀ x, (S0 g₀).bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inr g₀)) x))
    (hlay : ∀ g₀ x y,
      primAddAnsBits ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inr g₀)) x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd (.inr (.inr g₀)) x y) =
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt (I.cod g₀) (adm_noTbl _ (hadm g₀))) y)
    (chalQC : QueryCode I)
    (hQC : ∀ g₀, chalQC.gQ g₀ = codeQueryN (nwSerCode (S0 g₀) regX) (pqLenGuardBlk capChal)
        (sLayPtDesCode w hw0 (I.cod g₀) (adm_noTbl _ (hadm g₀))) (5 + (S0 g₀).len + 5) 5 ∧
      chalQC.lQ g₀ = (5 + (S0 g₀).len + 5) + 5 + sLayPtDesLen w hw0 (I.cod g₀) (adm_noTbl _ (hadm g₀)) + 12 ∧
      chalQC.rQ g₀ = 1 ∧
      ∀ x, chalQC.XQ g₀ x =
        let Lx := (BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inr g₀)) x)).length + capChal
        2 * (5 + (S0 g₀).time x + 5) + Lx + 4 + ndesTD (sLayPt ℓ Pt (I.cod g₀) (adm_noTbl _ (hadm g₀))) w capChal + 12) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    let A := sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI capOp
      (fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI capChal (.inr (.inr g₀)) x y)
    QCodeCanonForall (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) w (aEnc ℓ Pt) A B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) g = true)
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)) := by
  intro f J_re BR A; let _ := BR.domCodec; let _ := BR.pairCodec
  have hChal := fun g₀ : I.Tag =>
    sessTag_primCanonClamp_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (A := A) (A₀ := A) (clampFn := fun _ _ y => y)
      hw0 hcapChal hPt hLaw hSplitW hI (.inr (.inr g₀)) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun _ _ => rfl) (hadm g₀) (hno g₀) (S0 g₀) (hbits g₀) (hlay g₀)
  exact (mkSessQueryCodeOfChal_opCap_canonClamp (B := B) (A := A) (A₀ := A) (clampFn := fun _ _ y => y)
    hw0 hcapOp hPt hLaw hSplitW hI (sessAnsPred_opCap_prim_iff_local hI capOp _)
    (sessAnsPred_opCap_prim_iff_local hI capOp _) (fun _ _ _ _ => rfl) chalQC
    (fun g₀ => by
      obtain ⟨h1, h2, h3, h4⟩ := hQC g₀; rw [h1, h2, h3]
      exact primCanonClamp_mono_time (hChal g₀) fun x => by rw [h4 x]; exact Nat.le_add_left _ _)).2

/-- **1. `ckaSessQueryCode_opCap` `QueryCodeCanonOn`.** -/
theorem ckaSessQueryCode_opCap_canonOn [Inhabited Pt] {w capChal B : ℕ} {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) :
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    QCodeCanonForall (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) w (aEnc ℓ Pt)
      (ckaChalAnsA_opCap capOp capChal) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) g = true)
      (reSampQC f (ckaSessQueryCode_opCap w hw0 capOp capChal)) :=
  unclampSessQC_canonOn (ckaWireBij ℓ Pt) hw0 hcapOp hcapChal (cka_primAdd_domain ℓ Pt hLawfulPt)
    ckaG_sigma_split hPt ckaCod_adm (fun g₀ => by cases g₀ <;> rfl)
    (ckaChalSer w regQ_ge13 [true]) (ckaChalSer_bits_inr w regQ_ge13)
    (fun g₀ _ y => by
      cases g₀ with
      | corr => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ckaStT) _ ckaStOfV (sLay_ckaSt_layEnc _) y).symm
      | _ => exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) _ _ y).symm)
    _ (fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩)

/-- **2. `prngSessQueryCode_opCap` `QueryCodeCanonOn`.** -/
theorem prngSessQueryCode_opCap_canonOn {w capChal B : ℕ} {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) :
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    QCodeCanonForall (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re) w (aEnc ℓ Pt)
      (prngChalAnsA_opCap capOp capChal) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt) g = true)
      (reSampQC f (prngSessQueryCode_opCap w hw0 capOp capChal)) :=
  unclampSessQC_canonOn (prngWireBij ℓ Pt) hw0 hcapOp hcapChal (prng_primAdd_domain ℓ Pt hLawfulPt)
    prngG_sigma_split hPt prngCod_adm (fun g₀ => by cases g₀ <;> rfl)
    (prngChalSer w regQ_ge13 [true]) (prngChalSer_bits_inr w regQ_ge13)
    (fun g₀ _ y => by
      rcases g₀ with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
      all_goals exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) _ _ y).symm)
    _ (fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩)

/-- **3. `fsSessQueryCode_opCap` `QueryCodeClampOKOn` + `QueryCodeCanonOn`.** -/
theorem fsSessQueryCode_opCap_canonClamp {w capNat B : ℕ} {capOp : SessOp → ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    QCodeCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (fsAnsA₀_opCap capOp capTag) (fsClampFn hw0 capNat) w (aEnc ℓ Pt)
      (fsChalAnsA_opCap w capOp capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
      (reSampQC f (fsSessQueryCode_opCap w hw0 capOp capTag capNat)) := by
  intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  have hL := lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_opCap_canonClamp (B := B)
    (A := fsChalAnsA_opCap w capOp capTag capNat) (A₀ := fsAnsA₀_opCap capOp capTag)
    (clampFn := fsClampFn hw0 capNat) hw0 hcapOp hPt hL fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt)
    (sessAnsPred_opCap_prim_iff_local (fsaeadHeaderWireBij ℓ Pt) capOp _)
    (sessAnsPred_opCap_prim_iff_local (fsaeadHeaderWireBij ℓ Pt) capOp _)
    (fsClampFn_eq_on_nonChal hw0) (fsChalQC_tight w hw0 capTag capNat) fun g₀ =>
      primCanonClamp_mono_time (sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (A := fsChalAnsA_opCap w capOp capTag capNat) (A₀ := fsAnsA₀_opCap capOp capTag)
        (clampFn := fsClampFn hw0 capNat) hw0 (hcapTag g₀) hcapNat hPt hL fsG_sigma_split
        (fsaeadHeaderWireBij ℓ Pt) (.inr (.inr g₀)) (fsaeadHeaderCod_adm g₀)
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fsaeadHeaderChalSer w regQ_ge13 [true] g₀) (fsaeadHeaderChalSer_bits_inr w regQ_ge13 g₀)
        (fsHdrAns_layEnc g₀)) (fun _ => Nat.le_add_left _ _)

section Fig8DFQueryCodes

variable [Inhabited Pt]

private theorem f8ChalQC_tight35_canonClamp {w capNat B : ℕ} {capOp : SessOp → ℕ}
    {capTag : SMTag → ℕ} (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (g₀ : SMTag) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    let qc := f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    PrimCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (fig8AnsA₀_opCap capOp capTag) (fig8ClampFn hw0 capNat) w (aEnc ℓ Pt)
      (fig8ChalAnsA_opCap w capOp capTag capNat) (.inr (.inr g₀)) (qc.gQ g₀) (qc.lQ g₀) (qc.rQ g₀)
      (fun x => B * J_re.qCost (.inr (.inr g₀)) + qc.XQ g₀ x) := by
  intro f J_re BR qc; let _ := BR.domCodec; let _ := BR.pairCodec
  have hL := lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  have hCt := fun y => (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT)
    (adm_noTbl fig8CtT rfl) fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
  have hRr := fun y => (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT))
    (adm_noTbl (smRrT (.prod lpubT PlainT)) rfl)
    (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
    (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _ _ sLay_lpub_plain_layEnc) y).symm
  cases g₀ with
  | cr =>
      exact smChalQC_cr_canonClamp (B := B) (A := fig8ChalAnsA_opCap w capOp capTag capNat)
        (A₀ := fig8AnsA₀_opCap capOp capTag) (clampFn := fig8ClampFn hw0 capNat)
        (fig8SmWireBij ℓ Pt) hw0 (hcapTag .cr) hcapNat hL fig8G_sigma_split hPt .cr rfl rfl
        (fig8SmChalSer w regQ_ge13 [true] .cr) (fig8SmChalSer_bits_inr w regQ_ge13 .cr)
        (fun _ a => fig8St_layEnc_toCrRaw a) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
  | tr =>
      exact primCanonClamp_mono_time (sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (A := fig8ChalAnsA_opCap w capOp capTag capNat) (A₀ := fig8AnsA₀_opCap capOp capTag)
        (clampFn := fig8ClampFn hw0 capNat) hw0 (hcapTag .tr) hcapNat hPt hL fig8G_sigma_split
        (fig8SmWireBij ℓ Pt) (.inr (.inr .tr)) (fig8Cod_adm_ne_cr .tr (by decide))
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fig8SmChalSer w regQ_ge13 [true] .tr) (fig8SmChalSer_bits_inr w regQ_ge13 .tr) (fun _ y => hCt y))
        (fun _ => Nat.le_add_left _ _)
  | ch =>
      exact primCanonClamp_mono_time (sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (A := fig8ChalAnsA_opCap w capOp capTag capNat) (A₀ := fig8AnsA₀_opCap capOp capTag)
        (clampFn := fig8ClampFn hw0 capNat) hw0 (hcapTag .ch) hcapNat hPt hL fig8G_sigma_split
        (fig8SmWireBij ℓ Pt) (.inr (.inr .ch)) (fig8Cod_adm_ne_cr .ch (by decide))
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fig8SmChalSer w regQ_ge13 [true] .ch) (fig8SmChalSer_bits_inr w regQ_ge13 .ch) (fun _ y => hCt y))
        (fun _ => Nat.le_add_left _ _)
  | dl =>
      exact primCanonClamp_mono_time (sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (A := fig8ChalAnsA_opCap w capOp capTag capNat) (A₀ := fig8AnsA₀_opCap capOp capTag)
        (clampFn := fig8ClampFn hw0 capNat) hw0 (hcapTag .dl) hcapNat hPt hL fig8G_sigma_split
        (fig8SmWireBij ℓ Pt) (.inr (.inr .dl)) (fig8Cod_adm_ne_cr .dl (by decide))
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fig8SmChalSer w regQ_ge13 [true] .dl) (fig8SmChalSer_bits_inr w regQ_ge13 .dl) (fun _ y => hRr y))
        (fun _ => Nat.le_add_left _ _)
  | ij =>
      exact primCanonClamp_mono_time (sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (A := fig8ChalAnsA_opCap w capOp capTag capNat) (A₀ := fig8AnsA₀_opCap capOp capTag)
        (clampFn := fig8ClampFn hw0 capNat) hw0 (hcapTag .ij) hcapNat hPt hL fig8G_sigma_split
        (fig8SmWireBij ℓ Pt) (.inr (.inr .ij)) (fig8Cod_adm_ne_cr .ij (by decide))
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fig8SmChalSer w regQ_ge13 [true] .ij) (fig8SmChalSer_bits_inr w regQ_ge13 .ij) (fun _ y => hRr y))
        (fun _ => Nat.le_add_left _ _)

private theorem dfChalQC_tight_canonClamp {w capNat B : ℕ} {capOp : SessOp → ℕ}
    {capTag : SMTagDF → ℕ} (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (g₀ : SMTagDF) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    let qc := dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    PrimCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (dfAnsA₀_opCap capOp capTag) (dfClampFn hw0 capNat) w (aEnc ℓ Pt)
      (dfChalAnsA_opCap w capOp capTag capNat) (.inr (.inr g₀)) (qc.gQ g₀) (qc.lQ g₀) (qc.rQ g₀)
      (fun x => B * J_re.qCost (.inr (.inr g₀)) + qc.XQ g₀ x) := by
  intro f J_re BR qc; let _ := BR.domCodec; let _ := BR.pairCodec
  have hL := lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  have hCt := fun y => (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT)
    (adm_noTbl fig8CtT rfl) fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
  have hRr := fun y => (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT))
    (adm_noTbl (smRrT (.prod lpubT PlainT)) rfl)
    (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
    (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _ _ sLay_lpub_plain_layEnc) y).symm
  cases g₀ with
  | cr =>
      exact smChalQC_cr_canonClamp (B := B) (A := dfChalAnsA_opCap w capOp capTag capNat)
        (A₀ := dfAnsA₀_opCap capOp capTag) (clampFn := dfClampFn hw0 capNat)
        (fig8SmDFWireBij ℓ Pt) hw0 (hcapTag .cr) hcapNat hL fig8DFG_sigma_split hPt .cr rfl rfl
        (fig8SmDFChalSer w regQ_ge13 [true] .cr) (fig8SmDFChalSer_bits_inr w regQ_ge13 .cr)
        (fun _ a => fig8St_layEnc_toCrRaw a) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
  | tr =>
      exact primCanonClamp_mono_time (sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (A := dfChalAnsA_opCap w capOp capTag capNat) (A₀ := dfAnsA₀_opCap capOp capTag)
        (clampFn := dfClampFn hw0 capNat) hw0 (hcapTag .tr) hcapNat hPt hL fig8DFG_sigma_split
        (fig8SmDFWireBij ℓ Pt) (.inr (.inr .tr)) (fig8DFCod_adm_ne_cr .tr (by decide))
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fig8SmDFChalSer w regQ_ge13 [true] .tr) (fig8SmDFChalSer_bits_inr w regQ_ge13 .tr) (fun _ y => hCt y))
        (fun _ => Nat.le_add_left _ _)
  | ch =>
      exact primCanonClamp_mono_time (sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (A := dfChalAnsA_opCap w capOp capTag capNat) (A₀ := dfAnsA₀_opCap capOp capTag)
        (clampFn := dfClampFn hw0 capNat) hw0 (hcapTag .ch) hcapNat hPt hL fig8DFG_sigma_split
        (fig8SmDFWireBij ℓ Pt) (.inr (.inr .ch)) (fig8DFCod_adm_ne_cr .ch (by decide))
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fig8SmDFChalSer w regQ_ge13 [true] .ch) (fig8SmDFChalSer_bits_inr w regQ_ge13 .ch) (fun _ y => hCt y))
        (fun _ => Nat.le_add_left _ _)
  | dl =>
      exact primCanonClamp_mono_time (sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (A := dfChalAnsA_opCap w capOp capTag capNat) (A₀ := dfAnsA₀_opCap capOp capTag)
        (clampFn := dfClampFn hw0 capNat) hw0 (hcapTag .dl) hcapNat hPt hL fig8DFG_sigma_split
        (fig8SmDFWireBij ℓ Pt) (.inr (.inr .dl)) (fig8DFCod_adm_ne_cr .dl (by decide))
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fig8SmDFChalSer w regQ_ge13 [true] .dl) (fig8SmDFChalSer_bits_inr w regQ_ge13 .dl) (fun _ y => hRr y))
        (fun _ => Nat.le_add_left _ _)
  | ij =>
      exact primCanonClamp_mono_time (sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (A := dfChalAnsA_opCap w capOp capTag capNat) (A₀ := dfAnsA₀_opCap capOp capTag)
        (clampFn := dfClampFn hw0 capNat) hw0 (hcapTag .ij) hcapNat hPt hL fig8DFG_sigma_split
        (fig8SmDFWireBij ℓ Pt) (.inr (.inr .ij)) (fig8DFCod_adm_ne_cr .ij (by decide))
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fig8SmDFChalSer w regQ_ge13 [true] .ij) (fig8SmDFChalSer_bits_inr w regQ_ge13 .ij) (fun _ y => hRr y))
        (fun _ => Nat.le_add_left _ _)
  | df =>
      exact primCanonClamp_mono_time (sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (A := dfChalAnsA_opCap w capOp capTag capNat) (A₀ := dfAnsA₀_opCap capOp capTag)
        (clampFn := dfClampFn hw0 capNat) hw0 (hcapTag .df) hcapNat hPt hL fig8DFG_sigma_split
        (fig8SmDFWireBij ℓ Pt) (.inr (.inr .df)) (fig8DFCod_adm_ne_cr .df (by decide))
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fig8SmDFChalSer w regQ_ge13 [true] .df) (fig8SmDFChalSer_bits_inr w regQ_ge13 .df) (fun _ y => hRr y))
        (fun _ => Nat.le_add_left _ _)

/-- **4. `f8SessQueryCode_opCap` `QueryCodeClampOKOn` + `QueryCodeCanonOn`.** -/
theorem f8SessQueryCode_opCap_canonClamp {w capNat B : ℕ} {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    QCodeCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (fig8AnsA₀_opCap capOp capTag) (fig8ClampFn hw0 capNat) w (aEnc ℓ Pt)
      (fig8ChalAnsA_opCap w capOp capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) g = true)
      (reSampQC f (f8SessQueryCode_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeOfChal_opCap_canonClamp (B := B)
    (A := fig8ChalAnsA_opCap w capOp capTag capNat) (A₀ := fig8AnsA₀_opCap capOp capTag)
    (clampFn := fig8ClampFn hw0 capNat) hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
    fig8G_sigma_split (fig8SmWireBij ℓ Pt) (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _)
    (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _) (fig8ClampFn_eq_on_nonChal hw0)
    (f8ChalQC_tight35 w hw0 capTag capNat) (f8ChalQC_tight35_canonClamp hw0 hcapTag hcapNat hLawfulPt hPt)

/-- **5. `dfSessQueryCode_opCap` `QueryCodeClampOKOn` + `QueryCodeCanonOn`.** -/
theorem dfSessQueryCode_opCap_canonClamp {w capNat B : ℕ} {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    QCodeCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (dfAnsA₀_opCap capOp capTag) (dfClampFn hw0 capNat) w (aEnc ℓ Pt)
      (dfChalAnsA_opCap w capOp capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g = true)
      (reSampQC f (dfSessQueryCode_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeOfChal_opCap_canonClamp (B := B)
    (A := dfChalAnsA_opCap w capOp capTag capNat) (A₀ := dfAnsA₀_opCap capOp capTag)
    (clampFn := dfClampFn hw0 capNat) hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
    fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _)
    (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _) (dfClampFn_eq_on_nonChal hw0)
    (dfChalQC_tight w hw0 capTag capNat) (dfChalQC_tight_canonClamp hw0 hcapTag hcapNat hLawfulPt hPt)

/-- **6. `f8SessQueryCodeAll_opCap` `QueryCodeClampOKOn` + `QueryCodeCanonOn`.** -/
theorem f8SessQueryCodeAll_opCap_canonClamp {w capNat B : ℕ} {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    QCodeCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (fig8AnsA₀_opCap capOp capTag) (fig8ClampFn hw0 capNat) w (aEnc ℓ Pt)
      (fig8ChalAnsA_opCap w capOp capTag capNat) B (fun _ => True)
      (reSampQC f (f8SessQueryCodeAll_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeAll_opCap_canonClamp (B := B)
    (A := fig8ChalAnsA_opCap w capOp capTag capNat) (A₀ := fig8AnsA₀_opCap capOp capTag)
    (clampFn := fig8ClampFn hw0 capNat) hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
    fig8G_sigma_split (fig8SmWireBij ℓ Pt) (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _)
    (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _) (fig8ClampFn_eq_on_nonChal hw0)
    (f8ChalQC_tight35 w hw0 capTag capNat) (f8ChalQC_tight35_canonClamp hw0 hcapTag hcapNat hLawfulPt hPt)

/-- **7. `dfSessQueryCodeAll_opCap` `QueryCodeClampOKOn` + `QueryCodeCanonOn`.** -/
theorem dfSessQueryCodeAll_opCap_canonClamp {w capNat B : ℕ} {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    QCodeCanonClamp (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (dfAnsA₀_opCap capOp capTag) (dfClampFn hw0 capNat) w (aEnc ℓ Pt)
      (dfChalAnsA_opCap w capOp capTag capNat) B (fun _ => True)
      (reSampQC f (dfSessQueryCodeAll_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeAll_opCap_canonClamp (B := B)
    (A := dfChalAnsA_opCap w capOp capTag capNat) (A₀ := dfAnsA₀_opCap capOp capTag)
    (clampFn := dfClampFn hw0 capNat) hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
    fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _)
    (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _) (dfClampFn_eq_on_nonChal hw0)
    (dfChalQC_tight w hw0 capTag capNat) (dfChalQC_tight_canonClamp hw0 hcapTag hcapNat hLawfulPt hPt)

end Fig8DFQueryCodes
end QueryCodes

section TightQueryCodes

local macro "dispatch_tight_prim_tags " pref:term ", " wv:term ", " ptv:term ", " htag:term ", " qcDef:term : tactic =>
  `(tactic| (
    · rename_i h; exact nomatch h
    · rename_i h
      exact $htag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) rfl
        (ptEncDomSer $wv regQ_ge13 $pref) (ptEncDomSer_bits (Pt := $ptv) $wv regQ_ge13 $pref)
    · rename_i o h
      exact $htag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
        ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
        (symOpDomSer $wv regQ_ge13 $pref o) (symOpDomSer_bits $wv regQ_ge13 $pref o)
    · rename_i o h
      exact $htag (.inl ⟨.inl (.inl (.inr o)), h⟩)
        ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
        (grpOpDomSer $wv regQ_ge13 $pref o) (grpOpDomSer_bits $wv regQ_ge13 $pref o)
    · rename_i h
      exact $htag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) rfl
        (ptDecDomSer $wv regQ_ge13 $pref) (ptDecDomSer_bits $wv regQ_ge13 $pref)
    · rename_i h
      exact $htag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) rfl
        (curveOpDomSer $wv regQ_ge13 $pref .decEncCheck) (curveOpDomSer_bits $wv regQ_ge13 $pref .decEncCheck)
    · rename_i h
      exact $htag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) rfl
        (curveOpDomSer $wv regQ_ge13 $pref .checkRatchetKeyOnCurve)
        (curveOpDomSer_bits $wv regQ_ge13 $pref .checkRatchetKeyOnCurve)
    · rename_i o h
      by_cases ho : spqrOpFlat o = true
      · dsimp only [reSampQC, $qcDef:term]; simp only [ho, ↓reduceDIte]
        exact $htag (.inl ⟨.inr o, h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
          (spqrFlatOpDomSer $wv regQ_ge13 $pref o ho) (spqrFlatOpDomSer_bits $wv regQ_ge13 $pref o ho)
      · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
        subst ho'; have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
        dsimp only [reSampQC, $qcDef:term]; simp only [hf, Bool.false_eq_true, ↓reduceDIte]
        exact $htag (.inl ⟨.inr .spqrChainAddEpoch, h⟩) rfl
          (spqrChainAddEpochDomSer $wv regQ_ge13 $pref) (spqrChainAddEpochDomSer_bits $wv regQ_ge13 $pref)
    · rename_i s hs
      rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact $htag (.inr (.inl ⟨.base .pt, hs⟩)) rfl
          (samplePtDomSer $wv regQ_ge13 $pref) (fun x => by cases x; exact samplePtDomSer_bits $wv regQ_ge13 $pref ())))

/-- **8. `sessBasePtPrfQueryCodeTight` `QueryCodeCanonOn`.** -/
theorem sessBasePtPrfQueryCodeTight_canonOn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    let J_rs := reSampI (LiftCompileSessPt.sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f
    QCodeCanonForall (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs) w (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
      (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR; let _ := BR.domCodec; let _ := BR.pairCodec; intro J_rs P Q qBufOK hBuf g _
  have htag := fun (g : J_rs.Tag) hno S0 hbits =>
    primCanonC_mono_time (nativeQueryPrimCanonNPt_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := J_rs) (P := P) (Q := Q) (qBufOK := qBufOK) hw0 (sessBasePtPrfCapTight ℓ) g
      (fits_mono (sessBasePtPrfCapTight_le ℓ g) hcap) hPt (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam)
      hno S0 hbits (fun x => by simpa using lawful_wireBij_domCodec BR (ptPrf_primAdd_domain ℓ Pt hLaw) ⟨g, x⟩ [])
      (sessBasePtPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0) (hBuf g))
      (fun _ => Nat.le_add_left _ (Bmul * J_rs.qCost g))
  rcases g with (⟨(((_ | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _, _⟩ | (⟨_, _⟩ | ⟨⟩))
  dispatch_tight_prim_tags [false], w, Pt, htag, sessBasePtPrfQueryCodeTight
  · exact htag (.inr (.inr ())) rfl (extractPtPrfChalSer w regQ_ge13 [true])
      (extractPtPrfChalSer_bits_inr w regQ_ge13)

/-- **9. `sessCoinBaseQueryCodeTight` `QueryCodeCanonOn`.** -/
theorem sessCoinBaseQueryCodeTight_canonOn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec; letI := BR.pairCodec
    let J_rs := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f
    QCodeCanonForall (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs) w (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
      (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR; let _ := BR.domCodec; let _ := BR.pairCodec; intro J_rs P Q qBufOK hBuf g _
  have htag := fun (g : J_rs.Tag) hno S0 hbits =>
    primCanonC_mono_time (nativeQueryPrimCanonNPt_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := J_rs) (P := P) (Q := Q) (qBufOK := qBufOK) hw0 (sessCoinBaseCapTight ℓ) g
      (fits_mono (sessCoinBaseCapTight_le ℓ g) hcap) hPt (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam)
      hno S0 hbits (fun x => by simpa using lawful_wireBij_domCodec BR (lawful_sessPrimQuery ℓ Pt hLaw) ⟨g, x⟩ [])
      (sessCoinBase_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0) (hBuf g))
      (fun _ => Nat.le_add_left _ (Bmul * J_rs.qCost g))
  rcases g with (⟨(((_ | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _, _⟩ | (⟨_, _⟩ | g₀))
  dispatch_tight_prim_tags [], w, Pt, htag, sessCoinBaseQueryCodeTight
  · exact nomatch g₀

/-- **10. `spkPureRestQueryCode` `QueryCodeCanonOn`.** -/
theorem spkPureRestQueryCode_canonOn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w cap B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap) :
    let wb := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := wb.domCodec; letI := wb.pairCodec
    let J_rs := reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0)
    let qc0 := spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap
    ∀ P Q qBufOK,
      (∀ x, Q (.inl (.inr (.inr ()))) x →
        qBufOK (BitCodec.encode (⟨(.inl (.inr (.inr ())) : J_rs.Tag), x⟩ : (wireSpec J_rs).Domain)).length
          (BitCodec.encode (⟨(.inl (.inr (.inr ())) : J_rs.Tag), x⟩ : (wireSpec J_rs).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        P Q qBufOK w (aEnc ℓ Pt)
        (fun g' _ y => (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_rs.cod g')
            (adm_noTbl (J_rs.cod g') (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0 g'))) y).length ≤ cap)
        B (fun g => g = .inl (.inr (.inr ())))
        ({ gQ := qc0.gQ, lQ := qc0.lQ, rQ := qc0.rQ, XQ := qc0.XQ } : QueryCode J_rs) := by
  intro wb; let _ := wb.domCodec; let _ := wb.pairCodec; intro J_rs qc0 P Q qBufOK hBuf g hg; subst hg
  have hDomLaw := lawful_wireBij_domCodec wb (ptPrf_primAdd_domain ℓ Pt hLaw)
  have hBase := nativeQueryPrimCanonNPt_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (I := J_rs) (P := P) (Q := Q) (qBufOK := qBufOK) hw0 (fun _ => cap) (.inl (.inr (.inr ())))
    hcap hPt (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0) rfl
    (extractPtPrfChalSer w regQ_ge13 [true]) (extractPtPrfChalSer_bits (Pt := Pt) w regQ_ge13 [true])
    (fun x => by have h := hDomLaw ⟨.inl (.inr (.inr ())), x⟩ []; rwa [List.append_nil] at h)
    (sessRest_ptPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0) hBuf
  exact primCanonC_mono_time hBase fun x => by
    dsimp only [qc0, spkPureRestQueryCode]
    have he : (BitCodec.encode (⟨(.inl (.inr (.inr ())) : J_rs.Tag), x⟩ : (wireSpec J_rs).Domain)).length =
        (BitCodec.encode (Sum.inr x : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length := rfl
    have hm := ndesTD_mono (sLayPt ℓ Pt BV256 trivial) w
      (Nat.le_add_left cap (BitCodec.encode (Sum.inr x : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length)
    change 2 * (5 + (extractPtPrfChalSer w regQ_ge13 [true]).time x + 5) +
      ((BitCodec.encode (⟨(.inl (.inr (.inr ())) : J_rs.Tag), x⟩ : (wireSpec J_rs).Domain)).length + cap) + 4 +
      ndesTD (sLayPt ℓ Pt BV256 trivial) w cap + 12 ≤ _
    rw [he]; omega

end TightQueryCodes

/-! ## §7. `stageQBufOK`, `coinQBufOK`, & `advQuerySitesAux_length_le` Bridges -/

section QBufBridges

/-- Challenger query-length predicate on `sessBaseIface` (`≤ n_out` on `.inr (.inr g₀)`, `True` on
primitive/sampler tags). -/
@[expose] def sessChalQDom {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (n_out : ℕ) :
    ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop
  | .inr (.inr g₀), x => (BitCodec.encode (hI.toQ g₀ x)).length ≤ n_out
  | _, _ => True

private theorem stageQBufOK_of_sumEncode {ιP ιG : Type} (Prim : OracleSpec ιP)
    (G_out : OracleSpec ιG) [BitCodec Prim.Domain] [BitCodec G_out.Domain] (n_out : ℕ) :
    ∀ (q : (Prim + G_out).Domain),
      (match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n_out) →
      stageQBufOK Prim G_out n_out
        (BitCodec.encode (α := (Prim + G_out).Domain) q).length
        (BitCodec.encode (α := (Prim + G_out).Domain) q)
  | .inl pq, _ => ⟨pq, rfl⟩
  | .inr gq, h => ⟨Nat.succ_le_succ h, gq, rfl⟩

/-- Every `LiftCompileSessPt.sessBaseIface` (`extractPtPrfBaseIface`) query produces a canonical
`stageQBufOK (sessPrimSpec ℓ Pt) (PtPrfG Pt) n_out` buffer when `ptBitsOf Pt ≤ n_out`. -/
theorem stageQBufOK_of_sessBasePtPrf {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (hn : ptBitsOf Pt ≤ n_out)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
    let J_rs := reSampI (LiftCompileSessPt.sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      stageQBufOK (sessPrimSpec ℓ Pt) (PtPrfG Pt) n_out
        (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain)) := by
  intro f J_rs BR g x
  refine stageQBufOK_of_sumEncode (sessPrimSpec ℓ Pt) (PtPrfG Pt) n_out (BR.toQ g x) ?_
  rcases g with ⟨(((_ | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _, ho⟩ | (⟨s, hs⟩ | ⟨⟩)
  · exact nomatch ho
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · rcases s with _ | _ | (_ | _ | _ | _) <;> trivial
  · exact (hPt x).le.trans hn

/-- `stageQBufOK` on `sessRestReSampWireBij` (`spkLeakRedU`, `.inl (.inr (.inr ()))` query `x : Pt`). -/
theorem stageQBufOK_of_spkPureRest {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hn : ptBitsOf Pt ≤ n_out)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let wb := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := wb.domCodec
    let J_rs := reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0)
    ∀ x : (J_rs.dom (.inl (.inr (.inr ())))).denote,
      stageQBufOK (sessPrimSpec ℓ Pt) (PtPrfG Pt) n_out
        (BitCodec.encode (⟨(.inl (.inr (.inr ())) : J_rs.Tag), x⟩ : (wireSpec J_rs).Domain)).length
        (BitCodec.encode (⟨(.inl (.inr (.inr ())) : J_rs.Tag), x⟩ : (wireSpec J_rs).Domain)) := by
  intro wb J_rs x
  exact stageQBufOK_of_sumEncode (sessPrimSpec ℓ Pt) (PtPrfG Pt) n_out (.inr (x : Pt)) ((hPt x).le.trans hn)

/-- Every `sessCoinBaseIface` query produces a canonical `SessCoin1Spec` query buffer. -/
theorem coinQBufOK_of_sessCoinBase {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec
    let J_rs := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f
    ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      ∃ pq : (sessPrimSpec ℓ Pt).Domain,
        BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain) = BitCodec.encode pq ∧
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain)).length =
            (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain)).length := by
  intro f BR J_rs g x; exact ⟨BR.toQ g x, rfl, rfl⟩

/-- Public length bound `(advQuerySitesAux pc xs).length ≤ xs.length` for `SessAdv*Spec.hSites*`. -/
theorem advQuerySitesAux_length_le {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, instr :: rest => by
      have ih := advQuerySitesAux_length_le (pc + 1) rest
      cases instr <;> (simp only [advQuerySitesAux, List.length_cons]; omega)

end QBufBridges

end Computational.Proofs.WordRAM.Session.BankedSessionCanonQ
