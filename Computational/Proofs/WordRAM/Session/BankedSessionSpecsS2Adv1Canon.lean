/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import PrimClampOKC, QueryCodeClampOKOn, QueryCodeCanonOn, GenCanonC, stageQBufOK appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ -- proof-setup: allow-public-import StagePhaseQBound appears in public signatures
public import Computational.Proofs.WordRAM.Session.FsExtCode -- proof-setup: allow-public-import lWireAd66 and CompSafeAt appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsIterSum -- proof-setup: allow-public-import CompXBSum appears in public signatures
public import Computational.Proofs.WordRAM.Session.FsSimBase -- proof-setup: allow-public-import fsPubPadA, fsSlotPadA, fsSaltPadA, fsWirePadA, padDomCodec, padPairCodec appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap -- proof-setup: allow-public-import sessAllPrimCap appears in public signatures
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Fuel- & `qBufOK`-Polymorphic Canon, Clamping, & Fuel-Monotonicity Infrastructure for Slice `s2` (`BankedSessionSpecsS2Adv1Canon`)

**Not trusted.** Provides §2 (`GenCanonC`, `QueryCodeClampOKOn`, `QueryCodeCanonOn`, `QueryCodeCanonAt`,
`asmCompileComp_canonOn_at`, `asmCompileComp_canonSum_on`, `stageQBufOK_of_fsPad`) and §3
(`sessAllPrimCap_le_fsPrimAnsCap`, `stagePhaseQBound_mono_fuel`) for `BankedSessionSpecsS2Adv1Phase`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E.RAM (FsPubG SaltPrfG SlotG WireG)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep packBits ramInstrPreCost ramLoad ramRunPhase ramRunWithin ramStep ramStepWithin unpackWords)
open _root_.ReductionDsl (AtomicSymOp B BV256 Comp Env Expr Iface Ops PK PlainT Sig Ty U32 U64 atomicFsOps atomicSig derivedMsgKeysT fsaeadPubTargetIface iterM slotOtccaTargetIface wireOtccaTargetIface wireSaltCtT wireSignalHdrT)
open SessionPrim (SessOp instBitCodecSessCod sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padPrimBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl)
open Computational.Proofs.WordRAM.Compile.CanonLoops (ClosedInstr concreteLoopCanonOK runCanonWhere_of_closed)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC LoopCanonOK PrimCanonC QueryCodeCanonOn RunCanonWhere WireQDom exists_mem_support_of_jSpec_map exprGenOKF_of_genOK genCanon_bind genCanon_caseOpt genCanon_caseSum genCanon_ite genCanon_queryAt genCanon_ret genCanon_sample runCanonWhere_branch runCanonWhere_det_seq runCanonWhere_jump runCanonWhere_out runCanonWhere_sub_spec wireQDom_bind_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (mem_supportWhere_query_inr_bind)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_pure)
open Computational.Proofs.WordRAM.RamLib.Run (InR)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPost)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompIter (codeIter fits_iter iterDec iterDec_length iterInit iterInit_length wireEval_iter)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head Mid pre_of_mid straight_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast codeLet compileExpr exprExtra exprLen exprReq gen_leaf)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode SampCodeOK asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Slots gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono rC rONE rR rWR rZ)
open Computational.Proofs.WordRAM.Compile.Phase (Repr_valFitsW regC regSt regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (execs loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPre envHead framePre_head qEnc qSeg1 qSeg1_exec qSeg1_length qSeg1_safe queryCfg_regs_ne queryCfg_regs_outLen regQ runIn_none_of_block unpackWords_writeWords_take wordsAt_writeWords)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN qSeg3N queryTailN)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK CompOKGAt)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyC bind_keyK fits_bind)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (ExprOK_var copyFin copyFin_length r2 r3 varSlot)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le packBits_spec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_pure)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fsPubG_domain lawful_primAdd_domain lawful_saltPrfG_domain lawful_slotG_domain lawful_wireG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound stageQBufOK)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.DesI (NScratch)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserPrefixed nwSerCode nwSerCode_length nwSer_serFOK SerKeepN serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm saltPrfCod_adm sessCodIn sessCodLay_layEnc sessCodTy sessPrimAdd_encode_inl sessPrimAdd_encode_inr slotOtccaCod_adm wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPt sLayPtDesCode sLayPtDesCode_length sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer fsaeadPubChalSer fsaeadPubChalSer_bits_inr layNoNatTag ptEncDomSer regQ_ge13 saltPrfChalSer saltPrfChalSer_bits_inr sessDomSer_bits_add slotOtccaChalSer slotOtccaChalSer_bits_inr symOpDomSer tyFlat valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto queryCfg queryOK)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.singleton)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (primCanonC_mono_time qfree_pqLenGuardBlk queryPrimCanonClamp_cap runCanonWhere_of_qfree_abort)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (PrimClampOKC PrimClampOKC.mono_time QueryCodeClampOKOn splitQWithin_restrictAnsAt_iff_wCost3 wCost_evalRAMPhase_iff)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampNat clampNat_eq_self layEnc_clampNat_length_le natLeavesLt_clampNat sLayPtDesCodeCap_length sLayPt_desFOKN_clamp valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovAdv fsPadIface fsPadSurj)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCovPrimCode fsPrimAnsCap fsPubAnsCap fsSlotAnsCap fsWireAnsCap fsaeadPubQC saltPrfQC slotOtccaQC wireOtccaChalSerCode_length wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (CompSafeAt PrimOKCOn lWireAd66 lWireAd66_decode_encode)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompOKG_iter_sum CompXBSum IterInvSum IterInvSum.data iterSum iter_bodyPre_sum iter_init_sum iter_step_sum)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsaeadPubTargetIfaceR fsaeadPubWireSurjR saltPrfTargetIfaceR saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSimBase (flatDesConst fsCovPrimAns fsPubG_sigma_split fsPubPadA fsSaltPadA fsSlotPadA fsWirePadA fsaeadPub_ans_layEnc padDomCodec padPairCodec padWireAnsA sLayPt_desFOKN_flat saltPrfG_sigma_split saltPrf_ans_layEnc slotG_sigma_split slotOtcca_ans_layEnc wireG_sigma_split wireOtccaChalSerCode_serFOK wireOtccaChalTSer wireOtccaQC_okAt wireOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubWireBij saltPrfWireBij slotOtccaWireBij wireOtccaSurj)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap sessAllPrimCap_le_fsPrimAnsCap_of_fsCov)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj sLiftOfQ_toQ_inr sLiftOfQ_toQ_ptag)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon

/-! ## §2. Fuel- & `qBufOK`-Polymorphic `GenCanonC` & `QueryCodeClampOKOn` -/

section CanonAndClamp

private theorem keep_fp_st_ok_local (i : Fin numRegs) (hi : i = regFp ∨ i = regSt) :
    ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  rcases hi with rfl | rfl <;> decide

private theorem desFOKN_mono_tD_local {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : ℕ} {inp off inLen dstR : Fin numRegs}
    {Keep : Fin numRegs → Prop} {t : Ty S} {tD₁ tD₂ : ℕ → ℕ}
    {In : List Bool → t.denote → Prop}
    (h : DesFOKN (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD₁ In)
    (hle : ∀ bs v, In bs v → tD₁ bs.length ≤ tD₂ bs.length) :
    DesFOKN (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD₂ In := fun pre bs v hv =>
  let ⟨g, hg⟩ := h pre bs v hv; have h1 := hle bs v hv
  ⟨g, block_mono hg (fun _ _ ⟨hO, hL, hW, hC, hb0, hbhp, hF⟩ => ⟨hO, hL, hW, hC, hb0, hbhp, fits_mono hF (by omega)⟩)
    (fun _ _ _ _ _ ⟨hR, hle1, hle2, hbel, hq, hK⟩ => ⟨hR, hle1, by omega, hbel, hq, hK⟩) h1⟩

private theorem sessCod_flatDesConst_le_local {ℓ : ℕ} {Pt : Type} (sOp : SessOp) :
    flatDesConst (sessCodTy ℓ Pt sOp) ≤ 1024 := by
  rcases sOp with o | o | o | _ | _ | o | _ <;> first | (cases o <;> dsimp [sessCodTy, flatDesConst] <;> omega) | (dsimp [sessCodTy, flatDesConst]; omega)

private theorem primAdd_pair_split_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (q : (sessPrimSpec ℓ Pt + W).Domain) (a : (sessPrimSpec ℓ Pt + W).Range q) :
    BitCodec.encode (⟨q, a⟩ :
        Σ q : (sessPrimSpec ℓ Pt + W).Domain, (sessPrimSpec ℓ Pt + W).Range q) =
      BitCodec.encode q ++ primAddAnsBits q a := by
  rcases q with p | wq
  · exact sessPrimAdd_encode_inl p a
  · exact sessPrimAdd_encode_inr wq a _ (hSplitW wq a)

theorem padWire_pair_split_pub {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (g : (fsPadIface ℓ Pt C encT W I).Tag)
    (x : ((fsPadIface ℓ Pt C encT W I).dom g).denote)
    (y : ((fsPadIface ℓ Pt C encT W I).cod g).denote) :
    let B := fsPadSurj ℓ Pt C encT W I hI
    B.pairCodec.encode ⟨⟨g, x⟩, y⟩ =
      B.domCodec.encode ⟨g, x⟩ ++ primAddAnsBits (B.toQ g x) (B.ansFwd g x y) :=
  primAdd_pair_split_local hSplitW ((fsPadSurj ℓ Pt C encT W I hI).toQ g x) ((fsPadSurj ℓ Pt C encT W I hI).ansFwd g x y)

private theorem pqLenGuardBlk_pad_ok_local {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hcap : Fits w cap)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (M : RAMMacros) (p : RAMProgram numRegs) (o : ℕ) (hblk : BlockAt p o (pqLenGuardBlk cap o)) :
    @AGuardOK _ _ _ (fsPadIface ℓ Pt C encT W I) w M (padWireAnsA hI cap)
      (fsPadSurj ℓ Pt C encT W I hI).domCodec (fsPadSurj ℓ Pt C encT W I hI).pairCodec
      p o 5 regQ regC regT (fun _ => 4) := by
  let B := fsPadSurj ℓ Pt C encT W I hI; let _ := B.domCodec; let _ := B.pairCodec
  exact lenGuardOK (fun g x y => (primAddAnsBits (B.toQ g x) (B.ansFwd g x y)).length) (fun _ _ _ => Iff.rfl)
    (fun g x y => by change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length = _; rw [padWire_pair_split_pub hSplitW hI g x y, List.length_append])
    hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

private theorem fsPad_dom_decode_of_ofQ {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (gTag : (fsPadIface ℓ Pt C encT W I).Tag) (x : ((fsPadIface ℓ Pt C encT W I).dom gTag).denote)
    (hof : (fsPadSurj ℓ Pt C encT W I hI).ofQ ((fsPadSurj ℓ Pt C encT W I hI).toQ gTag x) = ⟨gTag, x⟩) :
    let _ := padDomCodec ℓ Pt C encT W I hI
    BitCodec.decode (α := (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain)
      (BitCodec.encode (⟨gTag, x⟩ : (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain)) = some (⟨gTag, x⟩, []) := by
  intro _
  show (BitCodec.decode (α := (sessPrimSpec ℓ Pt + W).Domain)
      (BitCodec.encode ((fsPadSurj ℓ Pt C encT W I hI).toQ gTag x))).map (fun p => ((fsPadSurj ℓ Pt C encT W I hI).ofQ p.1, p.2)) = _
  have hd := hDomL ((fsPadSurj ℓ Pt C encT W I hI).toQ gTag x) []
  simp only [List.append_nil] at hd; rw [hd]; simp [hof]

private theorem sessPrimAdd_sym_encode_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [OracleRangeCodec W] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (symOp : AtomicSymOp)
    (ho : (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT (.inr (.inr symOp))).isSome = true)
    (x : ((fsPadIface ℓ Pt C encT W I).dom (.inl (.inl ⟨.inr (.inr symOp), ho⟩))).denote)
    (y : ((fsPadIface ℓ Pt C encT W I).cod (.inl (.inl ⟨.inr (.inr symOp), ho⟩))).denote) :
    let _ := padDomCodec ℓ Pt C encT W I hI; let _ := padPairCodec ℓ Pt C encT W I hI
    BitCodec.encode (⟨⟨(.inl (.inl ⟨.inr (.inr symOp), ho⟩) : (fsPadIface ℓ Pt C encT W I).Tag), x⟩, y⟩ :
        (Σ q : (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain, (wireSpec (fsPadIface ℓ Pt C encT W I)).Range q)) =
    BitCodec.encode ((fsPadSurj ℓ Pt C encT W I hI).toQ (.inl (.inl ⟨.inr (.inr symOp), ho⟩)) x) ++
      (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) := by
  intro _ _; cases symOp <;> exact sessPrimAdd_encode_inl (W := W) _ _

/-- Shared flat `queryPrimCanonClamp_cap` builder for `fsCovPrimCode`, `slotOtccaQC`, & `saltPrfQC`. -/
private theorem fsPad_flat_queryCanonClamp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {A A₀ : AnsPred (fsPadIface ℓ Pt C encT W I)}
    {clampTag : (g : (fsPadIface ℓ Pt C encT W I).Tag) →
      ((fsPadIface ℓ Pt C encT W I).dom g).denote → ((fsPadIface ℓ Pt C encT W I).cod g).denote →
      ((fsPadIface ℓ Pt C encT W I).cod g).denote}
    (gTag : (fsPadIface ℓ Pt C encT W I).Tag) (cap : ℕ) (hcap : Fits w cap)
    (S0 : Computational.Proofs.WordRAM.Native.SerI.NSerI w (aEnc ℓ Pt) regQ ((fsPadIface ℓ Pt C encT W I).dom gTag) [])
    (hadm : adm ℓ Pt ((fsPadIface ℓ Pt C encT W I).cod gTag) = true)
    (hfl : tyFlat ((fsPadIface ℓ Pt C encT W I).cod gTag) = true)
    (hno : layNoNatTag (sLayPt ℓ Pt ((fsPadIface ℓ Pt C encT W I).cod gTag) (adm_noTbl _ hadm)) = true)
    (hfc : flatDesConst ((fsPadIface ℓ Pt C encT W I).cod gTag) ≤ 1024)
    (hClamp : ∀ x y, clampTag gTag x y = y)
    (hAg : ∀ x y, A₀ gTag x y ↔ padWireAnsA hI cap gTag x y)
    (hAeq : ∀ x y, A gTag x y ↔ A₀ gTag x y)
    (hbits : ∀ x, S0.bits x = BitCodec.encode ((fsPadSurj ℓ Pt C encT W I hI).toQ gTag x))
    (hdec : ∀ x, let _ := padDomCodec ℓ Pt C encT W I hI
      BitCodec.decode (α := (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain)
        (BitCodec.encode (⟨gTag, x⟩ : (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain)) = some (⟨gTag, x⟩, []))
    (hLay : ∀ x y, A₀ gTag x y →
      let _ := padDomCodec ℓ Pt C encT W I hI; let _ := padPairCodec ℓ Pt C encT W I hI
      ∃ bs, (bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsPadIface ℓ Pt C encT W I).cod gTag) (adm_noTbl _ hadm)) y ∧ bs.length ≤ cap) ∧
        bs.length ≤ cap ∧
        BitCodec.encode (⟨⟨gTag, x⟩, y⟩ : Σ q : (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain, (wireSpec (fsPadIface ℓ Pt C encT W I)).Range q) =
          BitCodec.encode (⟨gTag, x⟩ : (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain) ++ bs) :
    let _ := padDomCodec ℓ Pt C encT W I hI; let _ := padPairCodec ℓ Pt C encT W I hI
    let tCod := (fsPadIface ℓ Pt C encT W I).cod gTag
    let hnt := adm_noTbl tCod hadm
    let code := codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap) (sLayPtDesCode w hw0 tCod hnt) (5 + S0.len + 5) 5
    let len := (5 + S0.len + 5) + 5 + Computational.Proofs.WordRAM.Native.SessLayPt.sLayPtDesLen w hw0 tCod hnt + 12
    let tm := fun x => 2 * (5 + S0.time x + 5) + ((S0.bits x).length + cap) + 4 + (66 * cap + 2 ^ 16) + 12
    PrimClampOKC (O := atomicFsOps ℓ Pt C encT) A₀ clampTag w (aEnc ℓ Pt) A code len 1
      (fun _ => Comp.query (I := fsPadIface ℓ Pt C encT W I) gTag (.var .zero)) tm ∧
    ∀ (P : ∀ q : (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain, (wireSpec (fsPadIface ℓ Pt C encT W I)).Range q → Prop)
      (Q : ∀ g' : (fsPadIface ℓ Pt C encT W I).Tag, ((fsPadIface ℓ Pt C encT W I).dom g').denote → Prop)
      (qBufOK : ℕ → List Bool → Prop),
      (∀ x, Q gTag x → qBufOK (BitCodec.encode (⟨gTag, x⟩ : (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain)).length
        (BitCodec.encode (⟨gTag, x⟩ : (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain))) →
      PrimCanonC (O := atomicFsOps ℓ Pt C encT) P Q qBufOK w (aEnc ℓ Pt) A code len 1
        (fun _ => Comp.query (I := fsPadIface ℓ Pt C encT W I) gTag (.var .zero)) tm := by
  intro _ _ tCod hnt _ _ _
  exact queryPrimCanonClamp_cap (O := atomicFsOps ℓ Pt C encT) (I := fsPadIface ℓ Pt C encT W I)
    (A := A) (A₀ := A₀) (A_g := padWireAnsA hI cap) (clampTag := clampTag)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n0 ws x => ws = packBits w (S0.bits x) ∧ n0 = (S0.bits x).length)
    (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
    (tD := fun _ => 66 * cap + 2 ^ 16) (capAns := fun _ => cap) (L := fun x => (S0.bits x).length + cap)
    hw0 gTag (fun _ y => y) hClamp hAg
    (fun x y hy => ⟨(hAeq x y).mp hy, rfl⟩) (fun x y hy => (hAeq x y).mpr hy)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap) (sLayPtDesCode_length w hw0 tCod hnt)
    (qfree_pqLenGuardBlk cap) (by decide) serKeepN_regFp_regQ rfl
    (fun p o1 hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 RAMMacros.none p o1 hb regX hblk)
    (fun _ _ x hp => ⟨hp.1.trans (congrArg (packBits w) (hbits x)), hp.2.trans (congrArg List.length (hbits x))⟩)
    hdec (fun p o1 hblk => pqLenGuardBlk_pad_ok_local hcap hSplitW hI RAMMacros.none p o1 hblk)
    (fun p o1 hb hblk => sLayPt_desFOKN_flat hw0 hPt tCod hadm hfl RAMMacros.none p o1 hb (· = regFp)
      (fun i hi => keep_fp_st_ok_local i (Or.inl hi)) (fun _ => 66 * cap + 2 ^ 16)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
      (fun _ v ⟨hbs, hle⟩ => ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono hcap (hbs ▸ hle)), by dsimp only [tCod]; omega⟩) hblk)
    hLay
    (fun x y hy => by
      obtain ⟨bs, _, hle, hsp⟩ := hLay x y hy
      rw [hsp, List.length_append]
      change (BitCodec.encode ((fsPadSurj ℓ Pt C encT W I hI).toQ gTag x)).length + bs.length ≤ _
      rw [← hbits x]; exact Nat.add_le_add_left hle _)
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)

theorem fsCovPrimCode_canonClamp_adv {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hWL : LawfulBitCodec W.Domain)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcap : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    {A A₀ : AnsPred (fsPadIface ℓ Pt C encT W I)}
    {clampTag : (g : (fsPadIface ℓ Pt C encT W I).Tag) →
      ((fsPadIface ℓ Pt C encT W I).dom g).denote →
      ((fsPadIface ℓ Pt C encT W I).cod g).denote →
      ((fsPadIface ℓ Pt C encT W I).cod g).denote}
    (hA_inl : ∀ o x y, A (.inl (.inl o)) x y ↔ fsCovPrimAns ℓ Pt n o y)
    (hA₀_inl : ∀ o x y, A₀ (.inl (.inl o)) x y ↔ fsCovPrimAns ℓ Pt n o y)
    (hClamp_inl : ∀ o x y, clampTag (.inl (.inl o)) x y = y)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op //
      (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true }) :
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    PrimClampOKC (O := atomicFsOps ℓ Pt C encT) A₀ clampTag w (aEnc ℓ Pt) A
      (fsCovPrimCode ℓ Pt w hw0 n [false] o).1 (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 1
      (fun _ => Comp.query (I := fsPadIface ℓ Pt C encT W I) (.inl (.inl o)) (.var .zero))
      (fun x => 35 * (fsPadIface ℓ Pt C encT W I).qCost (.inl (.inl o)) +
        (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.2.2 x) ∧
    ∀ (P : ∀ q : (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain,
          (wireSpec (fsPadIface ℓ Pt C encT W I)).Range q → Prop)
      (Q : ∀ g' : (fsPadIface ℓ Pt C encT W I).Tag,
          ((fsPadIface ℓ Pt C encT W I).dom g').denote → Prop)
      (qBufOK : ℕ → List Bool → Prop),
      (∀ x, Q (.inl (.inl o)) x →
        qBufOK (BitCodec.encode (⟨.inl (.inl o), x⟩ :
          (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain)).length
          (BitCodec.encode (⟨.inl (.inl o), x⟩ :
            (wireSpec (fsPadIface ℓ Pt C encT W I)).Domain))) →
      PrimCanonC (O := atomicFsOps ℓ Pt C encT) P Q qBufOK w (aEnc ℓ Pt) A
        (fsCovPrimCode ℓ Pt w hw0 n [false] o).1 (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 1
        (fun _ => Comp.query (I := fsPadIface ℓ Pt C encT W I) (.inl (.inl o)) (.var .zero))
        (fun x => 35 * (fsPadIface ℓ Pt C encT W I).qCost (.inl (.inl o)) +
          (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.2.2 x) := by
  intro _ _
  have hDomL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain := lawful_primAdd_domain ℓ Pt W hPtL hWL
  rcases o with ⟨op, ho⟩; rcases op with _ | (ptOp | symOp)
  · exact nomatch ho
  · cases ptOp
    let o' : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true } := ⟨.inr (.inl .ptEncPk), ho⟩
    have hraw := fsPad_flat_queryCanonClamp hSplitW hI hw0 hw hw192 hPt (A := A) (A₀ := A₀) (clampTag := clampTag)
      (.inl (.inl o')) (fsPrimAnsCap ℓ n .ptEnc) (hcap .ptEnc) (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      rfl rfl rfl (sessCod_flatDesConst_le_local (ℓ := ℓ) (Pt := Pt) .ptEnc) (hClamp_inl o')
      (fun x y => (hA₀_inl o' x y).trans Iff.rfl) (fun x y => (hA_inl o' x y).trans (hA₀_inl o' x y).symm)
      (fun x => sessDomSer_bits_add W w regQ_ge13 .ptEnc rfl x)
      (fun x => fsPad_dom_decode_of_ofQ hI hDomL (.inl (.inl o')) x (sLiftOfQ_toQ_ptag (padPrimBij ℓ Pt W (fsCovAdv ℓ Pt C encT W) I) hI (.inl o') x))
      (fun x y hy => ⟨_, ⟨((sLayPt_layEnc_eq_sLay _ _ y).trans (sessCodLay_layEnc .ptEnc y)).symm, (hA₀_inl o' x y).mp hy⟩,
        (hA₀_inl o' x y).mp hy, sessPrimAdd_encode_inl (W := W) ⟨.ptEnc, x⟩ y⟩)
    exact ⟨PrimClampOKC.mono_time hraw.1 (fun x => by dsimp only [fsCovPrimCode, ptEncDomSer]; omega),
      fun P Q qBufOK hB => primCanonC_mono_time (hraw.2 P Q qBufOK hB) (fun x => by dsimp only [fsCovPrimCode, ptEncDomSer]; omega)⟩
  · let o' : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true } := ⟨.inr (.inr symOp), ho⟩
    have hraw := fsPad_flat_queryCanonClamp hSplitW hI hw0 hw hw192 hPt (A := A) (A₀ := A₀) (clampTag := clampTag)
      (.inl (.inl o')) (fsPrimAnsCap ℓ n (.sym symOp)) (hcap (.sym symOp)) (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] symOp)
      (by cases symOp <;> rfl) (by cases symOp <;> rfl) (by cases symOp <;> rfl) (sessCod_flatDesConst_le_local (ℓ := ℓ) (Pt := Pt) (.sym symOp))
      (hClamp_inl o') (fun x y => (hA₀_inl o' x y).trans (by cases symOp <;> exact Iff.rfl))
      (fun x y => (hA_inl o' x y).trans (hA₀_inl o' x y).symm)
      (fun x => sessDomSer_bits_add W w regQ_ge13 (.sym symOp) rfl x)
      (fun x => fsPad_dom_decode_of_ofQ hI hDomL (.inl (.inl o')) x (sLiftOfQ_toQ_ptag (padPrimBij ℓ Pt W (fsCovAdv ℓ Pt C encT W) I) hI (.inl o') x))
      (fun x y hy => ⟨_, ⟨((sLayPt_layEnc_eq_sLay _ _ y).trans (sessCodLay_layEnc (.sym symOp) y)).symm, (hA₀_inl o' x y).mp hy⟩,
        (hA₀_inl o' x y).mp hy, sessPrimAdd_sym_encode_local W hI symOp ho x y⟩)
    exact ⟨PrimClampOKC.mono_time hraw.1 (fun x => by dsimp only [fsCovPrimCode, symOpDomSer]; omega),
      fun P Q qBufOK hB => primCanonC_mono_time (hraw.2 P Q qBufOK hB) (fun x => by dsimp only [fsCovPrimCode, symOpDomSer]; omega)⟩

@[expose] def fsPubPadRawA (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n q : ℕ) :
    AnsPred (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0))
  | .inl (.inl o), _, y => fsCovPrimAns ℓ Pt n o y
  | .inl (.inr (.inl s)), _, _ => nomatch s.2
  | .inl (.inr (.inr g₀)), x, y => padWireAnsA (fsaeadPubWireSurjR ℓ Pt w hw0) (fsPubAnsCap ℓ q g₀) (.inl (.inr (.inr g₀))) x y
  | .inr _, _, _ => False

@[expose] def fsPubPadClamp (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :
    (g : (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).Tag) →
      ((fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).dom g).denote →
      ((fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).cod g).denote →
      ((fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).cod g).denote
  | .inl (.inl _), _, y => y
  | .inl (.inr (.inl s)), _, _ => nomatch s.2
  | .inl (.inr (.inr g₀)), _, y => clampNat (2 ^ 58 - 1) ((fsaeadPubTargetIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀)) y
  | .inr _, _, y => y

theorem fsaeadPubQC_clamp_and_canonOn {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀)) :
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) (fsaeadPubWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) (fsaeadPubWireSurjR ℓ Pt w hw0)
    QueryCodeClampOKOn (O := atomicFsOps ℓ Pt C encT)
      (fsPubPadRawA ℓ Pt C encT w hw0 n q) (fsPubPadClamp ℓ Pt C encT w hw0)
      w (aEnc ℓ Pt) (fsPubPadA ℓ Pt C encT w hw0 n q) 35
      (fun g => g.isLeft = true) (fsaeadPubQC ℓ Pt C encT w hw0 n q) ∧
    ∀ (P : ∀ q' : (wireSpec I_pad).Domain, (wireSpec I_pad).Range q' → Prop)
      (Q : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ g x, g.isLeft = true → Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain))) →
      QueryCodeCanonOn (O := atomicFsOps ℓ Pt C encT) P Q qBufOK w (aEnc ℓ Pt)
        (fsPubPadA ℓ Pt C encT w hw0 n q) 35 (fun g => g.isLeft = true)
        (fsaeadPubQC ℓ Pt C encT w hw0 n q) := by
  intro I_pad _ _
  let hI := fsaeadPubWireSurjR ℓ Pt w hw0; let B := fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
  have hDomL := lawful_primAdd_domain ℓ Pt (FsPubG Pt ℓ) hPtL (lawful_fsPubG_domain Pt ℓ hPtL)
  have hPerTag : ∀ g : I_pad.Tag, g.isLeft = true →
      PrimClampOKC (O := atomicFsOps ℓ Pt C encT) (fsPubPadRawA ℓ Pt C encT w hw0 n q) (fsPubPadClamp ℓ Pt C encT w hw0)
        w (aEnc ℓ Pt) (fsPubPadA ℓ Pt C encT w hw0 n q) ((fsaeadPubQC ℓ Pt C encT w hw0 n q).gQ g) ((fsaeadPubQC ℓ Pt C encT w hw0 n q).lQ g)
        ((fsaeadPubQC ℓ Pt C encT w hw0 n q).rQ g) (fun _ => Comp.query g (.var .zero)) (fun x => 35 * I_pad.qCost g + (fsaeadPubQC ℓ Pt C encT w hw0 n q).XQ g x) ∧
      ∀ (P : ∀ q' : (wireSpec I_pad).Domain, (wireSpec I_pad).Range q' → Prop)
        (Q : ∀ g' : I_pad.Tag, (I_pad.dom g').denote → Prop) (qBufOK : ℕ → List Bool → Prop),
        (∀ x, Q g x → qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain)).length (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain))) →
        PrimCanonC (O := atomicFsOps ℓ Pt C encT) P Q qBufOK w (aEnc ℓ Pt) (fsPubPadA ℓ Pt C encT w hw0 n q)
          ((fsaeadPubQC ℓ Pt C encT w hw0 n q).gQ g) ((fsaeadPubQC ℓ Pt C encT w hw0 n q).lQ g) ((fsaeadPubQC ℓ Pt C encT w hw0 n q).rQ g)
          (fun _ => Comp.query g (.var .zero)) (fun x => 35 * I_pad.qCost g + (fsaeadPubQC ℓ Pt C encT w hw0 n q).XQ g x) := by
    rintro ((o | ⟨_, hs⟩ | g₀) | _) hU
    · exact fsCovPrimCode_canonClamp_adv fsPubG_sigma_split hI hw0 hw hw192 hPtL (lawful_fsPubG_domain Pt ℓ hPtL) hPt hcapP (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ _ => rfl) o
    · exact nomatch hs
    · let gTag : I_pad.Tag := .inl (.inr (.inr g₀)); let S0 := fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
      let cap := fsPubAnsCap ℓ q g₀; let tCod := (fsaeadPubTargetIface ℓ Pt).cod g₀; let hadm := fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀; let hnt := adm_noTbl tCod hadm
      have hcap58 : Fits w (2 ^ 58 - 1) := lt_of_lt_of_le (by decide : 2 ^ 58 - 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
      have hA₀_iff : ∀ x y, padWireAnsA hI cap gTag x y ↔ (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ cap := fun x y => by
        change ((OracleRangeCodec.codec (G := FsPubG Pt ℓ) ((fsaeadPubWireBij ℓ Pt).toQ g₀ x)).encode ((fsaeadPubWireBij ℓ Pt).ansFwd g₀ x y)).length ≤ cap ↔ _; rw [← fsaeadPub_ans_layEnc g₀ x y]
      have hraw := queryPrimCanonClamp_cap (O := atomicFsOps ℓ Pt C encT) (I := I_pad)
        (A := fsPubPadA ℓ Pt C encT w hw0 n q) (A₀ := fsPubPadRawA ℓ Pt C encT w hw0 n q) (A_g := padWireAnsA hI cap) (clampTag := fsPubPadClamp ℓ Pt C encT w hw0)
        (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
        (OutS := fun n0 ws x => ws = packBits w (S0.bits x) ∧ n0 = (S0.bits x).length)
        (In := fun bs v => bs.length ≤ cap ∧ ∃ y, bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y ∧ Fits w bs.length ∧ v = clampNat (2 ^ 58 - 1) tCod hnt y)
        (tD := fun _ => ndesTD (sLayPt ℓ Pt tCod hnt) w cap) (capAns := fun _ => cap) (L := fun x => (S0.bits x).length + cap)
        hw0 gTag (fun _ y => clampNat (2 ^ 58 - 1) tCod hnt y) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
        (fun x y ⟨hle, hnat, _⟩ => ⟨(hA₀_iff x y).mpr hle, clampNat_eq_self (capNat := 2 ^ 58 - 1) tCod hnt y (by simpa using hnat)⟩)
        (fun x y hy₀ => have hle := (hA₀_iff x y).mp hy₀; ⟨le_trans (layEnc_clampNat_length_le (ℓ := ℓ) (Pt := Pt) (capNat := 2 ^ 58 - 1) tCod hnt y) hle,
          by rw [show (2 ^ 58 : ℕ) = (2 ^ 58 - 1) + 1 by decide]; exact natLeavesLt_clampNat (2 ^ 58 - 1) tCod hnt y,
          valFitsW_clampNat hcap58 tCod hnt y (fits_mono (hcapPub g₀) hle)⟩)
        (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap) (sLayPtDesCodeCap_length w hw0 (2 ^ 58 - 1) tCod hnt)
        (qfree_pqLenGuardBlk cap) (by decide) serKeepN_regFp_regQ rfl
        (fun p o1 hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 RAMMacros.none p o1 hb regX hblk)
        (fun _ _ x ⟨hws, hn0⟩ => by have hb := fsaeadPubChalSer_bits_inr w regQ_ge13 g₀ x; rw [hb] at hws hn0; exact ⟨hws, hn0⟩)
        (fun x => fsPad_dom_decode_of_ofQ hI hDomL gTag x (sLiftOfQ_toQ_inr (padPrimBij ℓ Pt (FsPubG Pt ℓ) (fsCovAdv ℓ Pt C encT (FsPubG Pt ℓ)) (fsaeadPubTargetIfaceR ℓ Pt w hw0)) hI g₀ x ((fsaeadPubWireBij ℓ Pt).ofQ_toQ g₀ x)))
        (fun p o1 hblk => pqLenGuardBlk_pad_ok_local (hcapPub g₀) fsPubG_sigma_split hI RAMMacros.none p o1 hblk)
        (fun p o1 hb hblk => desFOKN_mono_tD_local (fun pre bs v ⟨_, hy⟩ => sLayPt_desFOKN_clamp hw0 hcap58 hPt tCod hadm RAMMacros.none p o1 hb hblk pre bs v hy)
          (fun _ _ ⟨hle, _⟩ => ndesTD_mono (sLayPt ℓ Pt tCod hnt) w hle))
        (fun x y hy₀ => ⟨layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y, ⟨(hA₀_iff x y).mp hy₀, y, rfl, fits_mono (hcapPub g₀) ((hA₀_iff x y).mp hy₀), rfl⟩, (hA₀_iff x y).mp hy₀,
          by change B.pairCodec.encode ⟨⟨gTag, x⟩, y⟩ = _; rw [padWire_pair_split_pub fsPubG_sigma_split hI gTag x y]; exact congrArg (B.domCodec.encode ⟨gTag, x⟩ ++ ·) (fsaeadPub_ans_layEnc g₀ x y).symm⟩)
        (fun x y hy₀ => by
          have hb := fsaeadPubChalSer_bits_inr w regQ_ge13 g₀ x
          change (B.pairCodec.encode ⟨⟨gTag, x⟩, y⟩).length ≤ _
          rw [padWire_pair_split_pub fsPubG_sigma_split hI gTag x y, List.length_append]
          change (BitCodec.encode (Sum.inr ((fsaeadPubWireBij ℓ Pt).toQ g₀ x) : (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Domain)).length + _ ≤ _
          rw [← hb]; exact Nat.add_le_add_left hy₀ _)
        (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      exact ⟨PrimClampOKC.mono_time hraw.1 (fun x => by dsimp only [fsaeadPubQC, S0, cap, tCod, hadm, hnt]; omega),
        fun P Q qBufOK hB => primCanonC_mono_time (hraw.2 P Q qBufOK hB) (fun x => by dsimp only [fsaeadPubQC, S0, cap, tCod, hadm, hnt]; omega)⟩
    · exact Bool.noConfusion hU
  exact ⟨fun g hU => (hPerTag g hU).1, fun P Q qBufOK hBuf g hU => (hPerTag g hU).2 P Q qBufOK (fun x => hBuf g x hU)⟩

theorem slotOtccaQC_canonOn {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) :
    let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_pad).Domain, (wireSpec I_pad).Range q' → Prop)
      (Q : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ g x, g.isLeft = true → Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain))) →
      QueryCodeCanonOn (O := atomicFsOps ℓ Pt C encT) P Q qBufOK w (aEnc ℓ Pt)
        (fsSlotPadA ℓ Pt C encT w hw0 n) 35 (fun g => g.isLeft = true)
        (slotOtccaQC ℓ Pt C encT w hw0 n) := by
  intro I_pad _ _ P Q qBufOK hBuf
  let hI := slotOtccaWireSurjR ℓ Pt w hw0; let Bij := fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
  have hDomL := lawful_primAdd_domain ℓ Pt (SlotG Pt ℓ) hPtL (lawful_slotG_domain Pt ℓ hPtL)
  rintro ((o | ⟨_, hs⟩ | g₀) | _) hU
  · exact (fsCovPrimCode_canonClamp_adv slotG_sigma_split hI hw0 hw hw192 hPtL (lawful_slotG_domain Pt ℓ hPtL) hPt hcapP
      (A := fsSlotPadA ℓ Pt C encT w hw0 n) (A₀ := fsSlotPadA ℓ Pt C encT w hw0 n) (clampTag := fun _ _ y => y)
      (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ _ => rfl) o).2 P Q qBufOK (fun x => hBuf _ x rfl)
  · exact nomatch hs
  · let gTag : I_pad.Tag := .inl (.inr (.inr g₀))
    have hraw := fsPad_flat_queryCanonClamp slotG_sigma_split hI hw0 hw hw192 hPt
      (A := fsSlotPadA ℓ Pt C encT w hw0 n) (A₀ := fsSlotPadA ℓ Pt C encT w hw0 n) (clampTag := fun _ _ y => y)
      gTag (fsSlotAnsCap ℓ g₀) (hcapS g₀) (slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀) (by cases g₀ <;> rfl) (by cases g₀ <;> rfl)
      (by cases g₀ with | enc => change flatDesConst ((slotOtccaTargetIface ℓ Pt).cod .enc) ≤ 1024; dsimp only [slotOtccaTargetIface, flatDesConst, PlainT, B, U64, wireSaltCtT]; omega | dec => change flatDesConst ((slotOtccaTargetIface ℓ Pt).cod .dec) ≤ 1024; dsimp only [slotOtccaTargetIface, flatDesConst, PlainT, B, U64, wireSaltCtT]; omega)
      (fun _ _ => rfl)
      (fun x y => by change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt _ _) y).length ≤ _ ↔ ((OracleRangeCodec.codec (G := SlotG Pt ℓ) ((slotOtccaWireBij ℓ Pt).toQ g₀ x)).encode ((slotOtccaWireBij ℓ Pt).ansFwd g₀ x y)).length ≤ _; rw [← slotOtcca_ans_layEnc g₀ x y]; exact Iff.rfl)
      (fun _ _ => Iff.rfl) (fun x => slotOtccaChalSer_bits_inr w regQ_ge13 g₀ x)
      (fun x => fsPad_dom_decode_of_ofQ hI hDomL gTag x (sLiftOfQ_toQ_inr (padPrimBij ℓ Pt (SlotG Pt ℓ) (fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)) (slotOtccaTargetIfaceR ℓ Pt w hw0)) hI g₀ x ((slotOtccaWireBij ℓ Pt).ofQ_toQ g₀ x)))
      (fun x y hy => ⟨_, ⟨rfl, hy⟩, hy, by change Bij.pairCodec.encode ⟨⟨gTag, x⟩, y⟩ = _; rw [padWire_pair_split_pub slotG_sigma_split hI gTag x y]; exact congrArg (Bij.domCodec.encode ⟨gTag, x⟩ ++ ·) (slotOtcca_ans_layEnc g₀ x y).symm⟩)
    exact primCanonC_mono_time (hraw.2 P Q qBufOK (fun x => hBuf gTag x rfl)) (fun x => by dsimp only [slotOtccaQC]; omega)
  · exact Bool.noConfusion hU

theorem saltPrfQC_canonOn {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) :
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) (saltPrfWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) (saltPrfWireSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_pad).Domain, (wireSpec I_pad).Range q' → Prop)
      (Q : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ g x, g.isLeft = true → Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain))) →
      QueryCodeCanonOn (O := atomicFsOps ℓ Pt C encT) P Q qBufOK w (aEnc ℓ Pt)
        (fsSaltPadA ℓ Pt C encT w hw0 n) 35 (fun g => g.isLeft = true)
        (saltPrfQC ℓ Pt C encT w hw0 n) := by
  intro I_pad _ _ P Q qBufOK hBuf
  let hI := saltPrfWireSurjR ℓ Pt w hw0; let B := fsPadSurj ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) hI
  have hDomL := lawful_primAdd_domain ℓ Pt SaltPrfG hPtL lawful_saltPrfG_domain
  have h2048 : Fits w 2048 := lt_of_lt_of_le (by decide : 2048 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
  rintro ((o | ⟨_, hs⟩ | g₀) | _) hU
  · exact (fsCovPrimCode_canonClamp_adv saltPrfG_sigma_split hI hw0 hw hw192 hPtL lawful_saltPrfG_domain hPt hcapP
      (A := fsSaltPadA ℓ Pt C encT w hw0 n) (A₀ := fsSaltPadA ℓ Pt C encT w hw0 n) (clampTag := fun _ _ y => y)
      (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ _ => rfl) o).2 P Q qBufOK (fun x => hBuf _ x rfl)
  · exact nomatch hs
  · let gTag : I_pad.Tag := .inl (.inr (.inr g₀))
    have hraw := fsPad_flat_queryCanonClamp saltPrfG_sigma_split hI hw0 hw hw192 hPt
      (A := fsSaltPadA ℓ Pt C encT w hw0 n) (A₀ := fsSaltPadA ℓ Pt C encT w hw0 n) (clampTag := fun _ _ y => y)
      gTag 2048 h2048 (saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
      (saltPrfCod_adm (ℓ := ℓ) (Pt := Pt)) rfl rfl
      (by change flatDesConst (derivedMsgKeysT (ℓ := ℓ) (Pt := Pt)) ≤ 1024; dsimp only [derivedMsgKeysT, flatDesConst, B, BV256]; omega)
      (fun _ _ => rfl)
      (fun x y => by change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt _ _) y).length ≤ 2048 ↔ ((OracleRangeCodec.codec (G := SaltPrfG) ((saltPrfWireBij ℓ Pt).toQ g₀ x)).encode ((saltPrfWireBij ℓ Pt).ansFwd g₀ x y)).length ≤ 2048; rw [← saltPrf_ans_layEnc g₀ x y]; exact Iff.rfl)
      (fun _ _ => Iff.rfl) (fun x => by cases g₀; exact saltPrfChalSer_bits_inr w regQ_ge13 x)
      (fun x => fsPad_dom_decode_of_ofQ hI hDomL gTag x (sLiftOfQ_toQ_inr (padPrimBij ℓ Pt SaltPrfG (fsCovAdv ℓ Pt C encT SaltPrfG) (saltPrfTargetIfaceR ℓ Pt w hw0)) hI g₀ x ((saltPrfWireBij ℓ Pt).ofQ_toQ g₀ x)))
      (fun x y hy => ⟨_, ⟨rfl, hy⟩, hy, by change B.pairCodec.encode ⟨⟨gTag, x⟩, y⟩ = _; rw [padWire_pair_split_pub saltPrfG_sigma_split hI gTag x y]; exact congrArg (B.domCodec.encode ⟨gTag, x⟩ ++ ·) (saltPrf_ans_layEnc g₀ x y).symm⟩)
    exact primCanonC_mono_time (hraw.2 P Q qBufOK (fun x => hBuf gTag x rfl)) (fun x => by dsimp only [saltPrfQC]; omega)
  · exact Bool.noConfusion hU

/-! ### Site-relativized `PrimCanonCOn`, `QueryCodeCanonAt`, `wireOtccaQC_canonAt`, & `asmCompileComp_canonOn_at` -/

@[expose] def PrimCanonCOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (g : Gen) (len req : ℕ) {d u : Ty S} (Qx : d.denote → Prop)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (Y : d.denote → ℕ) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → ℕ, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : ℕ), req ≤ room →
      BlockAt p o (g offs dst o) →
      ∀ (x : d.denote) (ρ : Env Δ), Qx x →
        (∀ hb, ∃ F, CompOKGAt w RAMMacros.none enc A p o len (cmP Δ) offs dst room time (.cons x ρ) hb F) ∧
        (∀ (hb maxTime : ℕ) (c : RAMCfg numRegs),
          c.pc = o → FramePre w enc (.cons x ρ) offs hb dst room (time (.cons x ρ)) c →
          compFitsW w enc A (cmP Δ) (.cons x ρ) → WireQDom I A Q (wireEval (cmP Δ) (.cons x ρ)) →
          RunCanonWhere (wireSpec I) P w qBufOK p o (o + len) maxTime c)

@[expose] def QueryCodeCanonAt {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (B : ℕ)
    (U : (g : I.Tag) → (I.dom g).denote → Prop) (qc : QueryCode I) : Prop :=
  ∀ g, PrimCanonCOn (O := O) P Q qBufOK w enc A (qc.gQ g) (qc.lQ g) (qc.rQ g) (U g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

theorem PrimCanonC.toOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {g : Gen} {len req : ℕ} {d u : Ty S} (Qx : d.denote → Prop)
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y : d.denote → ℕ}
    (h : PrimCanonC (O := O) P Q qBufOK w enc A g len req cmP Y) :
    PrimCanonCOn (O := O) P Q qBufOK w enc A g len req Qx cmP Y :=
  ⟨h.1, fun Δ => let ⟨time, ht, hok⟩ := h.2 Δ
    ⟨time, ht, fun p offs dst room o hr hb x ρ _ =>
      let hp := hok p offs dst room o hr hb
      ⟨fun hb' => hp.1 (.cons x ρ) hb', fun hb' m c hpc hpre hf hQ => hp.2 (.cons x ρ) hb' m c hpc hpre hf hQ⟩⟩⟩

private theorem compOKGAt_mono_time {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {o len : ℕ} {Γ : List (Ty S)} {t : Ty S}
    {cm : Comp O I Γ t} {offs : Slots} {dst room : ℕ} {t₁ t₂ : Env Γ → ℕ} {ρ : Env Γ} {hb : ℕ}
    {F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))}
    (h : CompOKGAt w RAMMacros.none enc A p o len cm offs dst room t₁ ρ hb F) (hle : t₁ ρ ≤ t₂ ρ) :
    CompOKGAt w RAMMacros.none enc A p o len cm offs dst room t₂ ρ hb F :=
  ⟨h.1, h.2.mono (fun _ ⟨hp, hf⟩ => ⟨FramePre.mono_head hp hle, hf⟩)
    (fun _ _ _ _ ⟨⟨hfp, hhp1, hhp2, hR, hbel⟩, hgs⟩ => ⟨⟨hfp, hhp1, by omega, hR, hbel⟩, hgs⟩) hle⟩

private theorem supportWhere_ramStepWithin_query_local {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : ∀ q : spec.Domain, spec.Range q → Prop}
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) {c c' : RAMCfg r}
    {ptr len o ol : Fin r} (hp : p[c.pc]? = some (.query ptr len o ol))
    {q : spec.Domain} {rest : List Bool}
    (hdec : BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rest))
    (hst : RAMStep.next c' ∈ supportWhere P (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    ∃ a : spec.Range q, P q a ∧ queryOK (spec := spec) w c o q a ∧ c' = queryCfg (spec := spec) w c ptr len o ol q a := by
  unfold ramStepWithin at hst; rw [hp] at hst; dsimp only at hst
  split_ifs at hst with hpre
  · unfold ramStep at hst; rw [hp] at hst; dsimp only at hst
    split_ifs at hst with hfit
    · simp only [hdec, bind_assoc] at hst
      obtain ⟨a, hP, ha⟩ := (mem_supportWhere_query_inr_bind q).1 hst
      split_ifs at ha with hok
      · simp only [pure_bind] at ha; split_ifs at ha with htm
        · simp only [supportWhere_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at ha; exact ⟨a, hP, hok, ha⟩
        · simp only [supportWhere_pure, Set.mem_singleton_iff, reduceCtorEq] at ha
      · simp only [pure_bind, supportWhere_pure, Set.mem_singleton_iff, reduceCtorEq] at ha
    · simp only [pure_bind, supportWhere_pure, Set.mem_singleton_iff, reduceCtorEq] at hst
  · simp only [supportWhere_pure, Set.mem_singleton_iff, reduceCtorEq] at hst

open Classical in
private theorem primCanonCOn_of_primOKCOn_codeQueryN {S : Sig} {O : Ops S}
    {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g' : I.Tag, (I.dom g').denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A A_g : AnsPred I}
    (hw : 0 < w) (g : I.Tag) (Qx : (I.dom g).denote → Prop) (hAg : ∀ x a, A g x a ↔ A_g g x a)
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    (hqfG : ∀ o, QFree (guardC o)) (hlGpos : 0 < lG)
    {tS L capAns Y : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hOK : PrimOKCOn (O := O) w RAMMacros.none enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1 Qx (fun _ => Comp.query g (.var .zero)) Y)
    (hY : ∀ x, 2 * tS x + L x + tG (L x) + tD (capAns x) + 12 ≤ Y x)
    (hBuf : ∀ x, Qx x → Q g x → qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)))
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) → Computational.Proofs.WordRAM.Compile.Codec.SerFOK (spec := wireSpec I) w RAMMacros.none enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, Qx x → OutS n ws x → ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧ n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, Qx x → BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote) (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) → AGuardOK w RAMMacros.none A_g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) → DesFOKN (spec := wireSpec I) w RAMMacros.none enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x a, A g x a → ∃ bs, In bs a ∧ bs.length ≤ capAns x ∧ BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q) = BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain) ++ bs)
    (hL : ∀ x a, A g x a → (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q)).length ≤ L x)
    (hmD : Monotone tD) :
    PrimCanonCOn (O := O) P Q qBufOK w enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1 Qx (fun _ => Comp.query g (.var .zero)) Y := by
  refine ⟨hOK.1, fun Δ => ?_⟩
  obtain ⟨t₁, ht₁, hok₁⟩ := hOK.2 Δ
  let t₂ : Env ((I.dom g) :: Δ) → ℕ := fun ρ => 2 * tS (envHead ρ) + L (envHead ρ) + tG (L (envHead ρ)) + tD (capAns (envHead ρ)) + 12
  refine ⟨fun ρ => max (t₁ ρ) (t₂ ρ), fun x ρ => max_le (ht₁ x ρ) (hY x), fun p offs dst room o hroom hblk x ρ' hQx =>
    ⟨fun hb => by obtain ⟨F, hF⟩ := hok₁ p offs dst room o hroom hblk x ρ' hQx hb; exact ⟨F, compOKGAt_mono_time hF (le_max_left _ _)⟩, ?_⟩⟩
  intro hb maxTime c hpc hpre0 _ hQ
  have hQx_dom : Q g x := by simp only [wireEval, Expr.eval, WireQDom] at hQ; exact hQ.1
  let Y₂ := 2 * tS x + L x + tG (L x) + tD (capAns x) + 12
  have hpreY : FramePre w enc (.cons x ρ') offs hb dst room Y₂ c := FramePre.mono_head hpre0 (le_max_right _ _)
  simp only [codeQueryN] at hblk; rw [show o + 4 + lS + 1 = o + (4 + lS) + 1 by omega] at hblk
  have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBS := blockAt_cast (o + 4) hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
  have hBQ := blockAt_cast (o + (4 + lS)) hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hBG := blockAt_cast (o + (4 + lS) + 1) hblk.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hB3 := blockAt_cast (o + (4 + lS) + 1 + lG) hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
  have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + (lG + 4))) := by
    have := blockAt_cast (o + (4 + lS) + 1 + (lG + 4)) hblk.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)
    rwa [show o + (4 + lS) + 1 + lG + 4 = o + (4 + lS) + 1 + (lG + 4) by omega] at this
  have hB4 := blockAt_cast (o + (4 + lS) + 1 + (lG + 4 + lD)) hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by simpa using hBQ 0 (by simp)
  have hH1 := straight_spec (spec := wireSpec I) w RAMMacros.none p (qSeg1 (offs.headD 0)) o hB1; rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hS p (o + 4) hb hBS x
  have hH := block_mono (det_seq (block_mono hH1 (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y₂)
      (Post' := fun d d' => d' = execs (qSeg1 (offs.headD 0)) d ∧ FramePre w enc (.cons x ρ') offs hb dst room Y₂ d)
      (fun d _ hd => by obtain ⟨-, hoffs, _, _, _, hfit, -⟩ := hd; exact qSeg1_safe _ d (fits_mono hfit (by cases offs with | nil => simp; omega | cons k _ => have := hoffs k (by simp); simp; omega)))
      (fun _ _ _ hd _ h => ⟨h, hd⟩) le_rfl) hSB
    (fun d _ hd _ _ => by obtain ⟨hR, _⟩ := framePre_head hd; obtain ⟨_, _, _, _, _, hfit, -⟩ := hd; obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) d
                          exact ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp], by rw [hC]; exact fits_mono hfit (by omega)⟩))
    (fun _ _ hc => hc) (Post' := fun d d' => d' = gS (execs (qSeg1 (offs.headD 0)) d) ∧ FramePre w enc (.cons x ρ') offs hb dst room Y₂ d ∧ SerFPost regC regQ KeepS (tS x) OutS x (execs (qSeg1 (offs.headD 0)) d) d')
    (fun _ _ _ hd _ h => ⟨h.2.1, hd, h.2.2⟩) le_rfl
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by omega⟩ maxTime hH c hpc hpreY fun hpc1 hpost1 => ?_
  set c₁ := gS (execs (qSeg1 (offs.headD 0)) c)
  obtain ⟨-, hFP, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩ := hpost1
  obtain ⟨-, -, h0, _, hbhp, hfit0, -⟩ := hFP; obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
  obtain ⟨hws_eq, hQ_eq⟩ := hOut _ _ x hQx hO
  have hhp_eq : c₁.data.regs regHp = c.data.regs regHp := by rw [hhp, hHp1]
  have hfp_eq : c₁.data.regs regFp = c.data.regs regFp := by rw [hKp _ hKS2, hFp1]
  have hbuf_eq : unpackWords w c₁.data.mem (c₁.data.regs regHp) (c₁.data.regs regQ) = BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain) := by
    obtain ⟨_, -, he⟩ := packBits_spec hw (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))
    rw [hm, hC1, hM1, hhp_eq, unpackWords_writeWords_take _ _ _ (by rw [hQ_eq, hws_eq, ← packBits_length hw]), hws_eq, hQ_eq, he]; exact List.take_left
  have hC_eq : c₁.data.regs regC = c₁.data.regs regHp + (packBits w (qEnc I g x)).length := by rw [hcur, hC1, hhp_eq, hws_eq]
  have hplen_le : (packBits w (qEnc I g x)).length ≤ tS x := by unfold qEnc; rw [← hws_eq]; exact hwsl
  have hne : ∀ (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT → (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a).data.regs i = c₁.data.regs i := fun _ _ hi => queryCfg_regs_ne hi
  intro fuel; cases fuel with
  | zero => trivial
  | succ f =>
    intro _; refine ⟨by rw [hpc1, hIQ]; intro _; rw [hbuf_eq, hQ_eq]; exact hBuf x hQx hQx_dom, fun st hst => ?_⟩
    cases st with
    | halt _ _ | fault => trivial
    | next c₂ =>
      obtain ⟨a, _, hok_a, rfl⟩ := supportWhere_ramStepWithin_query_local w maxTime p (by rw [hpc1]; exact hIQ) (by rw [hbuf_eq]; exact hdec x hQx) hst
      by_cases ha : A g x a
      · obtain ⟨bs, hIn, hbsL, hsp⟩ := hsplitN x a ha
        obtain ⟨_, hKB⟩ := queryTailN hw g x a ((hAg x a).mp ha) (hG₀ p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
        have hLa := hL x a ha; have hpk := packBits_length_le hw (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q)); have hdm := hmD hbsL
        have hTpre : TailPre w (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q)) (qEnc I g x) hb dst (tD bs.length) (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a) :=
          ⟨⟨queryCfg_regs_outLen, by rw [hne a regC (by decide)]; exact wordsAt_writeWords _ _ _, by rw [hne a regC (by decide), hC_eq, hhp_eq]; exact fits_mono hfit0 (by dsimp only [Y₂]; omega)⟩,
           by rw [hne a regQ (by decide)]; exact hQ_eq, by rw [hne a regC (by decide), hne a regHp (by decide)]; exact hC_eq,
           h0, by rw [hne a regHp (by decide), hhp_eq]; exact hbhp, by rw [hne a regFp (by decide), hfp_eq]; omega,
           by rw [hne a regC (by decide), hC_eq, hhp_eq]; exact fits_mono hfit0 (by dsimp only [Y₂]; omega)⟩
        exact (runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hKB _ (by simp [queryCfg, hpc1]) hTpre fun _ _ =>
          runCanonWhere_out (wireSpec I) P w qBufOK p o (o + (lS + lG + lD + 12)) maxTime _ fun hInR => by have := hInR.2; omega) f
      · have hbad : Computational.Proofs.WordRAM.RamLib.Run.runIn (spec := wireSpec I) w RAMMacros.none p (o + (4 + lS) + 1) (o + (4 + lS) + 1 + lG) maxTime (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
          obtain ⟨_, hGB⟩ := hG₀ p _ hBG g x a (spec := wireSpec I)
          have hag : ¬ A_g g x a := fun hg => ha ((hAg x a).mpr hg)
          exact runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [hag])) le_rfl _ (by simp [queryCfg, hpc1])
            ⟨⟨queryCfg_regs_outLen, by rw [hne a regC (by decide)]; exact wordsAt_writeWords _ _ _, by rw [hne a regC (by decide)]; exact hok_a.2⟩, by rw [hne a regQ (by decide)]; exact hQ_eq⟩ maxTime
        exact (runCanonWhere_of_qfree_abort (wireSpec I) P w qBufOK p (guardC (o + (4 + lS) + 1)) hBG (hqfG _) le_rfl _
          ⟨by simp [queryCfg, hpc1], by simp [queryCfg, hpc1, hlG, hlGpos]⟩ (fun _ hy => by rw [hlG, hbad] at hy; simp at hy)) f

theorem wireOtccaQC_canonAt {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapW : ∀ g₀, Fits w (fsWireAnsCap ℓ n g₀)) :
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0) (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0) (wireOtccaSurjR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_pad).Domain, (wireSpec I_pad).Range q' → Prop)
      (Q : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ g x, g.isLeft = true → lWireAd66 (C := C) (encT := encT) g x → Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain))) →
      QueryCodeCanonAt (O := atomicFsOps ℓ Pt C encT) P Q qBufOK w (aEnc ℓ Pt)
        (fsWirePadA ℓ Pt C encT w hw0 n) 35
        (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x)
        (wireOtccaQC ℓ Pt C encT w hw0 n) := by
  intro I_pad _ _ P Q qBufOK hBuf
  let hI := wireOtccaSurjR ℓ Pt w hw0; let Spad := fsPadSurj ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0) hI
  have hDomL := lawful_primAdd_domain ℓ Pt (WireG ℓ) hPtL (lawful_wireG_domain ℓ)
  have hOK := wireOtccaQC_okAt C encT hw0 hw hw192 hPtL hPt hcapP hcapW
  rintro ((o | ⟨_, hs⟩ | g₀) | r)
  · exact PrimCanonC.toOn _ ((fsCovPrimCode_canonClamp_adv wireG_sigma_split hI hw0 hw hw192 hPtL (lawful_wireG_domain ℓ) hPt hcapP
      (A := fsWirePadA ℓ Pt C encT w hw0 n) (A₀ := fsWirePadA ℓ Pt C encT w hw0 n) (clampTag := fun _ _ y => y)
      (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ _ => rfl) o).2 P Q qBufOK (fun x => hBuf _ x rfl trivial))
  · exact nomatch hs
  · let gTag : I_pad.Tag := .inl (.inr (.inr g₀)); let cap := fsWireAnsCap ℓ n g₀
    let tCod := (wireOtccaTargetIface ℓ Pt).cod g₀; let hadm := wireOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀; let hnt := adm_noTbl tCod hadm
    have hfl : tyFlat tCod = true := by cases g₀ <;> rfl
    have hno : layNoNatTag (sLayPt ℓ Pt tCod hnt) = true := by cases g₀ <;> rfl
    have hfc : flatDesConst tCod ≤ 1024 := by cases g₀ <;> (dsimp only [tCod, wireOtccaTargetIface, wireSignalHdrT, flatDesConst, PlainT, B, U64, PK, U32]; omega)
    have hAg : ∀ x y, fsWirePadA ℓ Pt C encT w hw0 n gTag x y ↔ padWireAnsA hI cap gTag x y := fun x y => by
      change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ cap ↔ ((OracleRangeCodec.codec (G := WireG ℓ) ((wireOtccaSurj ℓ Pt).toQ g₀ x)).encode ((wireOtccaSurj ℓ Pt).ansFwd g₀ x y)).length ≤ cap
      rw [wireOtcca_ans_layEnc g₀ x y]
    have hEncLen : ∀ x : ((wireOtccaTargetIface ℓ Pt).dom g₀).denote,
        (BitCodec.encode (Spad.toQ gTag x)).length = 2 + 528 + match g₀, x with
          | .enc, (_, hm) => ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.prod wireSignalHdrT PlainT) (by rfl) [true]).bits hm).length
          | .dec, (_, wc) => ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.prod (B 32) U64) (by rfl) [true]).bits wc).length := fun x => by
      change (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) : (sessPrimSpec ℓ Pt + WireG ℓ).Domain)).length = _
      rw [← Computational.Proofs.WordRAM.Session.FsSimBase.wireOtccaChalNSer_bits ℓ Pt hw0 g₀ x]
      cases g₀ <;> rcases x with ⟨_, _⟩ <;> (dsimp only [Computational.Proofs.WordRAM.Session.FsSimBase.wireOtccaChalNSer, nserPrefixed, Computational.Proofs.WordRAM.Session.FsSimBase.nserProd66]; simp only [List.length_append, List.length_cons, List.length_nil, vector_bv8_length]; omega)
    exact primCanonCOn_of_primOKCOn_codeQueryN (O := atomicFsOps ℓ Pt C encT) (I := I_pad)
      (A := fsWirePadA ℓ Pt C encT w hw0 n) (A_g := padWireAnsA hI cap) (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n0 ws x => ws = packBits w (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) : (sessPrimSpec ℓ Pt + WireG ℓ).Domain)) ∧ n0 = (BitCodec.encode (.inr ((wireOtccaSurj ℓ Pt).toQ g₀ x) : (sessPrimSpec ℓ Pt + WireG ℓ).Domain)).length)
      (In := fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
      (tS := wireOtccaChalTSer ℓ w Pt g₀) (tG := fun _ => 4) (tD := fun _ => 66 * cap + 2 ^ 16) (capAns := fun _ => cap)
      (L := fun x => (BitCodec.encode (Spad.toQ gTag x)).length + cap)
      hw0 gTag (fun x => gTag.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) gTag x) hAg
      (wireOtccaChalSerCode_length ℓ Pt w g₀) (pqLenGuardBlk_length cap) (sLayPtDesCode_length w hw0 tCod hnt)
      (qfree_pqLenGuardBlk cap) (by decide) serKeepN_regFp_regQ rfl (hOK gTag)
      (fun x => by rw [hEncLen x]; cases g₀ <;> rcases x with ⟨_, _⟩ <;> dsimp only [wireOtccaChalTSer, wireOtccaQC, gTag, cap] <;> omega)
      (fun x ⟨hL0, hAd⟩ hQ => hBuf gTag x hL0 hAd hQ)
      (fun p o1 hb hblk => wireOtccaChalSerCode_serFOK (spec := wireSpec I_pad) hw0 RAMMacros.none p g₀ o1 hb hblk)
      (fun _ _ _ _ hO => hO) (fun x ⟨_, hgx⟩ => lWireAd66_decode_encode (C := C) (encT := encT) hDomL gTag x hgx)
      (fun p o1 hblk => pqLenGuardBlk_pad_ok_local (hcapW g₀) wireG_sigma_split hI RAMMacros.none p o1 hblk)
      (fun p o1 hb hblk => sLayPt_desFOKN_flat hw0 hPt tCod hadm hfl RAMMacros.none p o1 hb (· = regFp)
        (fun i hi => keep_fp_st_ok_local i (Or.inl hi)) (fun _ => 66 * cap + 2 ^ 16)
        (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) v ∧ bs.length ≤ cap)
        (fun _ v ⟨hbs, hle⟩ => ⟨hbs, valFitsW_of_layNoNatTag _ hno v (fits_mono (hcapW g₀) (hbs ▸ hle)), by omega⟩) hblk)
      (fun x y hy => ⟨_, ⟨rfl, hy⟩, hy, by change Spad.pairCodec.encode ⟨⟨gTag, x⟩, y⟩ = _; rw [padWire_pair_split_pub wireG_sigma_split hI gTag x y]; exact congrArg (Spad.domCodec.encode ⟨gTag, x⟩ ++ ·) (wireOtcca_ans_layEnc g₀ x y).symm⟩)
      (fun x y hy => by change (Spad.pairCodec.encode ⟨⟨gTag, x⟩, y⟩).length ≤ _; rw [padWire_pair_split_pub wireG_sigma_split hI gTag x y, List.length_append]; exact Nat.add_le_add_left ((hAg x y).mp hy) _)
      (fun _ _ _ => le_rfl)
  · exact ⟨fun _ _ _ => rfl, fun _ => ⟨fun _ => 0, fun _ _ => Nat.zero_le _, fun _ _ _ _ _ _ _ _ _ ⟨h1, _⟩ => Bool.noConfusion h1⟩⟩

theorem genCanon_queryOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {Qx : (I.dom g).denote → Prop} (he_Q : ∀ ρ : Env Γ, Qx (e.eval ρ))
    {ge : Gen} {le re : ℕ} {Xe : Env Γ → ℕ} {gQ : Gen} {lQ rQ : ℕ} {XQ : (I.dom g).denote → ℕ}
    (hP : PrimCanonCOn (O := O) P Q qBufOK w enc A gQ lQ rQ Qx (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + XQ x))
    (hE : GenOK w RAMMacros.none enc B ge le re Xe e) :
    GenCanonC P Q qBufOK w enc A B (codePrim ge le gQ) (le + lQ + 6)
      (max 3 (max (re + 1) (rQ + 2))) (fun ρ => Xe ρ + (XQ (e.eval ρ) + 6)) (Comp.query g e) := by
  have hPOk : PrimOKCOn (O := O) w RAMMacros.none enc A gQ lQ rQ Qx (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + XQ x) :=
    ⟨hP.1, fun Δ => let ⟨tm, ht, hok⟩ := hP.2 Δ; ⟨tm, ht, fun p offs dst room o hr hb x ρ hQx hb' => (hok p offs dst room o hr hb x ρ hQx).1 hb'⟩⟩
  obtain ⟨hlOK, tOK, hbOK, okOK⟩ := Computational.Proofs.WordRAM.Session.FsExtCode.genC_queryOn g e he_Q hPOk hE
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlP, hPΓ⟩ := hP; obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  let t2 : Env Γ → ℕ := fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6
  refine ⟨hlOK, fun ρ => max (tOK ρ) (t2 ρ), fun ρ => max_le (hbOK ρ) (by have := hbE ρ; have := hbP (e.eval ρ) ρ; dsimp only [t2] at *; simp only [Comp.cost, Nat.mul_add]; omega),
    fun p offs dst room o hr hblk => ⟨fun ρ hb => let ⟨F, hF⟩ := okOK p offs dst room o hr hblk ρ hb; ⟨F, compOKGAt_mono_time (t₂ := fun ρ' => max (tOK ρ') (t2 ρ')) hF (le_max_left _ _)⟩, ?_⟩⟩
  intro ρ hb maxTime c₀ hpc hpre0 hfits hQ
  have hpre : FramePre w enc ρ offs hb dst room (t2 ρ) c₀ := FramePre.mono_head hpre0 (le_max_right _ _)
  simp only [codePrim] at hblk
  have hP' := blockAt_cast (o + le) hblk.left.right (by rw [hlE])
  have hfin := blockAt_cast (o + le + lQ) hblk.right (by simp only [List.length_append, hlE, hlP]; omega)
  have hpreE : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c₀ :=
    FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hpre (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by dsimp only [t2]; omega)
  obtain ⟨gE, hgE⟩ := okE p offs (dst + 1) (room - 1) o (by omega) hblk.left.left ρ hb (spec := wireSpec I)
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by omega⟩ maxTime hgE c₀ hpc ⟨hpreE, hfits.1⟩ fun hpc₁' hpostE => ?_
  have hdC := hpostE.2.2
  have hfitQ : compFitsW w enc A (Comp.query (O := O) g (.var .zero)) (.cons (e.eval ρ) ρ) := ⟨trivial, hfits.2⟩
  have hpreK : FramePre w enc (.cons (e.eval ρ) ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) (tP (.cons (e.eval ρ) ρ)) (gE c₀) :=
    bind_keyK (by omega) (by dsimp only [t2]; omega) hpre hdC (Repr_valFitsW _ _ _ _ _ _ _ _ hdC.2.2.2.1)
  have hpK := okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + le) (by omega) hP' (e.eval ρ) ρ (he_Q ρ)
  obtain ⟨Fk, -, hJk⟩ := hpK.1 hb
  refine runCanonWhere_sub_spec (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hJk.toBlockSpec (gE c₀) hpc₁' ⟨hpreK, hfitQ⟩ (hpK.2 hb maxTime (gE c₀) hpc₁' hpreK hfitQ hQ) fun c₂ _ hm₂ _ => ?_
  obtain ⟨v, hv⟩ := exists_mem_support_of_jSpec_map hm₂
  obtain ⟨hpc₂', -, hdK, -⟩ := hJk.post (gE c₀) hpc₁' ⟨hpreK, hfitQ⟩ v c₂ hv
  have hS := straight_det (spec := wireSpec I) (w := w) (M := RAMMacros.none) (copyFin (dst + 2) dst) hfin; rw [copyFin_length] at hS
  exact runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hS c₂ hpc₂' (bind_keyC (by omega) hpreK hdK).1 fun _ _ =>
    runCanonWhere_out (wireSpec I) P w qBufOK p o (o + (le + lQ + 6)) maxTime _ fun hInR => by have := hInR.2; omega

theorem genCanon_bind_queryOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (E : ExtCode O) {Γ : List (Ty S)} (g : I.Tag) (c : Comp O I Γ (I.dom g))
    {Qx : (I.dom g).denote → Prop} (hc_Q : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → Qx x)
    {gc gQ : Gen} {lc rc lQ rQ : ℕ} {Xc X : Env Γ → ℕ}
    {Xk : Env (I.dom g :: Γ) → ℕ} {XQ : (I.dom g).denote → ℕ}
    (hC : GenCanonC P Q qBufOK w enc A B gc lc rc Xc c)
    (hP : PrimCanonCOn (O := O) P Q qBufOK w enc A gQ lQ rQ Qx (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + XQ x))
    (hB6 : 6 ≤ B) (hXk : ∀ ρ : Env (I.dom g :: Γ), XQ (ρ.get .zero) + 6 ≤ Xk ρ)
    (hX : ∀ ρ, Xc ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), Xc ρ + Xk (.cons x ρ) ≤ X ρ) :
    GenCanonC P Q qBufOK w enc A B
      (codeLet gc (codePrim (compileExpr w E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)))
          (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g))) gQ)
        lc (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + lQ + 6))
      (lc + (exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + lQ + 6) + 6)
      (max 3 (max (rc + 1) (max 3 (max (exprReq E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)) + 1) (rQ + 2)) + 2)))
      X (Comp.bind c (Comp.query g (.var .zero))) := by
  have hPOk : PrimOKCOn (O := O) w RAMMacros.none enc A gQ lQ rQ Qx (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + XQ x) :=
    ⟨hP.1, fun Δ => let ⟨tm, ht, hok⟩ := hP.2 Δ; ⟨tm, ht, fun p offs dst room o hr hb x ρ hQx hb' => (hok p offs dst room o hr hb x ρ hQx).1 hb'⟩⟩
  obtain ⟨hlOK, tOK, hbOK, okOK⟩ := Computational.Proofs.WordRAM.Session.FsExtCode.genC_bind_queryOn E g c hc_Q hC.toGenOKCF hPOk hB6 hXk hX
  obtain ⟨hlE0, tE0, hbE0, okE0⟩ := gen_leaf (O := O) (w := w) (M := RAMMacros.none) (enc := enc) (B := B) (.var .zero : Expr O (I.dom g :: Γ) (I.dom g))
    (fun offs dst => copyFin (varSlot offs .zero) dst) 6 6 (by simp only [Expr.cost]; omega) (fun _ _ => rfl) (fun _ offs dst room o hr hb => ExprOK_var (O := O) .zero offs dst room o hr hb)
  obtain ⟨hlC, tC, hbC, okC⟩ := hC
  let lE0 := exprLen E (.var .zero : Expr O (I.dom g :: Γ) (I.dom g)); let lk := lE0 + lQ + 6
  let tK_bound : Env Γ → ℕ := fun ρ => B * (Comp.query g (.var .zero : Expr O (I.dom g :: Γ) _)).cost + (X ρ - Xc ρ)
  let t2 : Env Γ → ℕ := fun ρ => tC ρ + tK_bound ρ + 6
  refine ⟨hlOK, fun ρ => max (tOK ρ) (t2 ρ),
    fun ρ => max_le (hbOK ρ) (by have := hbC ρ; have := (hX ρ).1; dsimp only [t2, tK_bound] at *; simp only [Comp.cost, Expr.cost, Nat.mul_add, Nat.mul_one]; omega),
    fun p offs dst room o hr hblk => ⟨fun ρ hb => let ⟨F, hF⟩ := okOK p offs dst room o hr hblk ρ hb; ⟨F, compOKGAt_mono_time (t₂ := fun ρ' => max (tOK ρ') (t2 ρ')) hF (le_max_left _ _)⟩, ?_⟩⟩
  intro ρ hb maxTime c₀ hpc hpre0 hfits hQ
  have hpre : FramePre w enc ρ offs hb dst room (t2 ρ) c₀ := FramePre.mono_head hpre0 (le_max_right _ _)
  simp only [codeLet] at hblk
  have hK' := blockAt_cast (o + lc) hblk.left.right (by rw [hlC])
  have hfin := blockAt_cast (o + lc + lk) hblk.right (by dsimp only [lk, lE0, codePrim, compileExpr, exprLen]; simp only [List.length_append, hlC, hP.1, copyFin_length]; omega)
  have hQ' := (wireQDom_bind_iff I (wireEval c ρ) (fun x => wireEval (Comp.query g (.var .zero)) (.cons x ρ))).1 hQ
  have hpreC : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tC ρ) c₀ :=
    FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hpre (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by dsimp only [t2]; omega)
  have hCp := okC p offs (dst + 1) (room - 1) o (by omega) hblk.left.left
  obtain ⟨Fc', -, hJc⟩ := hCp.1 ρ hb
  refine runCanonWhere_sub_spec (wireSpec I) P w qBufOK p ⟨le_rfl, by omega⟩ maxTime hJc.toBlockSpec c₀ hpc ⟨hpreC, (fits_bind.1 hfits).1⟩ (hCp.2 ρ hb maxTime c₀ hpc hpreC (fits_bind.1 hfits).1 hQ'.1) fun c₁ _ hm _ => ?_
  obtain ⟨x, hx⟩ := exists_mem_support_of_jSpec_map hm; obtain ⟨hpc₁', -, hdC, hxg⟩ := hJc.post c₀ hpc ⟨hpreC, (fits_bind.1 hfits).1⟩ x c₁ hx
  simp only [codePrim] at hK'
  have hKP := blockAt_cast (o + lc + lE0) hK'.left.right (by dsimp only [lE0, compileExpr, exprLen]; rw [copyFin_length])
  have hKfin := blockAt_cast (o + lc + lE0 + lQ) hK'.right (by dsimp only [lE0, compileExpr, exprLen]; simp only [List.length_append, hP.1, copyFin_length]; omega)
  obtain ⟨tP, hbP, okP⟩ := hP.2 (I.dom g :: Γ)
  have hkx := (fits_bind.1 hfits).2 x hxg
  have htk_le : tE0 (.cons x ρ) + tP (.cons x (.cons x ρ)) + 6 ≤ tK_bound ρ := by
    have h3 := hXk (.cons x ρ); change XQ x + 6 ≤ Xk (.cons x ρ) at h3
    have h4 := (hX ρ).2 x hxg; have := hbP x (.cons x ρ); have := hbE0 (.cons x ρ)
    dsimp only [tK_bound] at *; simp only [Comp.cost, Expr.cost, Nat.mul_add, Nat.mul_one] at *; omega
  have hpreK0 : FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) (tE0 (.cons x ρ) + tP (.cons x (.cons x ρ)) + 6) c₁ :=
    bind_keyK (by omega) (by dsimp only [t2]; omega) hpre hdC hkx.1
  have hpreKE : FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2 + 1) (room - 2 - 1) (tE0 (.cons x ρ)) c₁ :=
    FramePre.mono_head (pre_of_mid (dst' := dst + 2 + 1) (room' := room - 2 - 1) hpreK0 (Mid.refl (dst + 2) (room - 2) c₁) (Nat.zero_le _) (by omega) (by omega)) (by omega)
  obtain ⟨gE0, hgE0⟩ := okE0 p ((dst + 1) :: offs) (dst + 2 + 1) (room - 2 - 1) (o + lc) (by omega) hK'.left.left (.cons x ρ) hb (spec := wireSpec I)
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hgE0 c₁ hpc₁' ⟨hpreKE, trivial⟩ fun hpc₂' hpostKE => ?_
  have hdE := hpostKE.2.2
  have hpreKP : FramePre w enc (.cons x (.cons x ρ)) ((dst + 2 + 1) :: (dst + 1) :: offs) hb (dst + 2 + 2) (room - 2 - 2) (tP (.cons x (.cons x ρ))) (gE0 c₁) :=
    bind_keyK (by omega) (by omega) hpreK0 hdE hkx.1
  have hpK := okP p ((dst + 2 + 1) :: (dst + 1) :: offs) (dst + 2 + 2) (room - 2 - 2) (o + lc + lE0) (by omega) hKP x (.cons x ρ) (hc_Q ρ x hxg)
  obtain ⟨Fp, -, hJp⟩ := hpK.1 hb; have hfitQ : compFitsW w enc A (Comp.query (O := O) g (.var .zero)) (.cons x (.cons x ρ)) := ⟨trivial, hkx.2.2⟩
  refine runCanonWhere_sub_spec (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hJp.toBlockSpec (gE0 c₁) hpc₂' ⟨hpreKP, hfitQ⟩ (hpK.2 hb maxTime (gE0 c₁) hpc₂' hpreKP hfitQ (hQ'.2 x hxg)) fun c₃ _ hm₃ _ => ?_
  obtain ⟨v, hv⟩ := exists_mem_support_of_jSpec_map hm₃; obtain ⟨hpc₃', -, hdP, -⟩ := hJp.post (gE0 c₁) hpc₂' ⟨hpreKP, hfitQ⟩ v c₃ hv
  have hSK := straight_det (spec := wireSpec I) (w := w) (M := RAMMacros.none) (copyFin (dst + 2 + 2) (dst + 2)) hKfin; rw [copyFin_length] at hSK
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hSK c₃ hpc₃' (bind_keyC (by omega) hpreKP hdP).1 fun hpc₄ _ => ?_
  have hdKtot := Computational.Proofs.WordRAM.Compile.Compose.FinPost.discipline
    (((Mid.ofDisc hdE).widen (dst := dst + 2) (room := room - 2) (by omega) (by omega)).trans ((Mid.ofDisc hdP).widen (dst := dst + 2) (room := room - 2) (by omega) (by omega)))
    (by omega) (bind_keyC (by omega) hpreKP hdP).2 (by rw [copyFin_length])
  have hS := straight_det (spec := wireSpec I) (w := w) (M := RAMMacros.none) (copyFin (dst + 2) dst) hfin; rw [copyFin_length] at hS
  exact runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hS _ (by dsimp only [lk]; omega) (bind_keyC (by omega) hpreK0 hdKtot).1 fun _ _ =>
    runCanonWhere_out (wireSpec I) P w qBufOK p o (o + (lc + lk + 6)) maxTime _ fun hInR => by have := hInR.2; omega

private def compXBQueryInv_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (E : ExtCode O) (EC : ExtCodeC O I) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → (Env Γ → Nat) → Prop
  | _, _, .query g e, X => ∀ ρ, exprExtra E e ρ + EC.queryX g (e.eval ρ) ≤ X ρ
  | _, _, _, _ => True

private theorem compXB_query_inv_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (h : CompXB A E EC cm X) : compXBQueryInv_local E EC cm X := by cases h with | query _ _ _ hq => exact hq | _ => trivial

theorem asmCompileComp_canonOn_at {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {B w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Uo : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'),
      ExprOps Uo e → GenOK w RAMMacros.none enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqc : QueryCodeCanonAt (O := O) P Q qBufOK w enc A B U qc)
    (hLoop : LoopCanonOK (O := O) P Q qBufOK w enc A B (asmExtCodeC sc qc mc))
    (hB : 28 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} (hSafe : CompSafeAt A U cm)
    {X : Env Γ → ℕ} (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompOps Uo cm) :
    GenCanonC P Q qBufOK w enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  revert hSafe hO
  induction hX with
  | ret e _ h => intro _ hO'; exact (genCanon_ret e (exprGenOKF_of_genOK (hExpr e hO'))).mono fun ρ => by have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc Xk X _ hkX h ihc ihk =>
      intro hS hO'; rcases hS with ⟨hSc, hSk | hBQ⟩
      · exact (genCanon_bind c k (fun ρ => B * k.cost + (X ρ - Xc ρ)) (ihc hSc hO'.1) (ihk hSk hO'.2) fun ρ x hx => by have := (h ρ).2 x hx; omega).mono fun ρ => by have := (h ρ).1; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
      · cases hBQ with
        | mk g c hc_Q =>
          exact genCanon_bind_queryOn E g c hc_Q (ihc hSc hO'.1) (hqc g) (by omega)
            (fun ρ => by simpa [compXBQueryInv_local, Expr.eval, exprExtra, asmExtCodeC, mkExtCodeC] using compXB_query_inv_local hkX ρ) h
  | ite b c d _ _ _ _ _ h ihc ihd =>
      intro hS hO'; refine (genCanon_ite b c d (exprGenOKF_of_genOK (hExpr b hO'.1)) (ihc hS.1 hO'.2.1) (ihd hS.2 hO'.2.2) (B := B) (by omega)).mono fun ρ => ?_
      have := Nat.mul_le_mul_left B (le_max_left c.cost d.cost); have := Nat.mul_le_mul_left B (le_max_right c.cost d.cost); have h3 := h ρ
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; cases hbv : b.eval ρ <;> simp only [hbv, Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> omega
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
      intro hS hO'; refine (genCanon_caseOpt e n s (exprGenOKF_of_genOK (hExpr e hO'.1)) (ihn hS.1 hO'.2.1) (ihs hS.2 hO'.2.2) (B := B) (by omega)).mono fun ρ => ?_
      have := Nat.mul_le_mul_left B (le_max_left n.cost s.cost); have := Nat.mul_le_mul_left B (le_max_right n.cost s.cost); have h3 := h ρ
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; cases he : e.eval ρ <;> simp only [he, Option.elim] at h3 ⊢ <;> omega
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
      intro hS hO'; refine (genCanon_caseSum e l r (exprGenOKF_of_genOK (hExpr e hO'.1)) (ihl hS.1 hO'.2.1) (ihr hS.2 hO'.2.2) (B := B) (by omega)).mono fun ρ => ?_
      have := Nat.mul_le_mul_left B (le_max_left l.cost r.cost); have := Nat.mul_le_mul_left B (le_max_right l.cost r.cost); have h3 := h ρ
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; cases he : e.eval ρ <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h3 ⊢ <;> omega
  | sample s e _ h => intro _ hO'; exact (genCanon_sample s e hsc (hExpr e hO')).mono_X h
  | query g e _ h => intro hS hO'; exact (genCanon_queryOn g e hS (hqc g) (hExpr e hO')).mono_X h
  | iter n e body _ Y _ _ hY h ihb => intro hS hO'; exact (hLoop.iter_ok n e body _ _ _ _ _ _ _ _ Y (hExpr e hO'.1) (ihb hS hO'.2) hY).mono_X h
  | findM K l p _ _ _ h ihp => intro hS hO'; exact (hLoop.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihp hS hO'.2)).mono_X h
  | anyM K l p _ _ _ h ihp => intro hS hO'; exact (hLoop.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihp hS hO'.2)).mono_X h
  | mapM K l f _ _ _ h ihf => intro hS hO'; exact (hLoop.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihf hS hO'.2)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp => intro hS hO'; exact (hLoop.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihp hS hO'.2.1) (hExpr mk hO'.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf => intro hS hO'; exact (hLoop.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO'.1) (hExpr z hO'.2.1) (ihf hS hO'.2.2) hY).mono_X h

/-! ### `genCanon_iter_sum` & `asmCompileComp_canonSum_on` (`CompXBSum → GenCanonC`) -/

private def noCtrl_local {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ | .jump _ | .branch _ _ => false
  | _ => true

private theorem closedInstr_of_noCtrl_local {r : ℕ} {lo hi a b pc : ℕ} {i : RAMInstr r}
    (h : noCtrl_local i = true) (hnext : InR a b (pc + 1) ∨ ¬ InR lo hi (pc + 1)) : ClosedInstr lo hi a b pc i := by
  cases i with | query _ _ _ _ | jump _ | branch _ _ => simp [noCtrl_local] at h | halt _ _ => trivial | _ => exact hnext

private theorem runCanonWhere_tail_noCtrl {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r)
    {lo hi a : ℕ} (is : List (RAMInstr r)) (hb : BlockAt p a is) (hhi : hi ≤ a + is.length)
    (hnc : ∀ x ∈ is, noCtrl_local x = true) (maxTime : ℕ) (c : RAMCfg r) (hpc : c.pc = a) (_hne : 0 < is.length) :
    RunCanonWhere spec P w qBufOK p lo hi maxTime c :=
  runCanonWhere_of_closed spec P w qBufOK p is hb maxTime
    (fun k hk => closedInstr_of_noCtrl_local (hnc _ (List.getElem_mem hk)) (by by_cases hlt : k + 1 < is.length <;> [left; right] <;> (simp only [InR]; omega)))
    c (by simp only [InR]; omega)

private theorem noCtrl_copyFin (src dst : ℕ) : ∀ x ∈ copyFin src dst, noCtrl_local x = true := fun x hx => by
  unfold copyFin at hx; rcases List.mem_append.mp hx with h | h <;> (simp [loadSlot, storeSlot] at h; rcases h with rfl | rfl | rfl <;> rfl)

private theorem iterSum_body_overhead_local (c B : Nat) (y : Nat → Nat) (hB : 17 ≤ B) :
    ∀ n, iterSum (fun j => (B * c + y j) + 17) n ≤ n * (B * c + B) + iterSum y n
  | 0 => by simp [iterSum]
  | n + 1 => by have := iterSum_body_overhead_local c B y hB n; dsimp only [iterSum]; rw [Nat.add_one_mul]; omega

theorem genCanon_iter_sum {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
    {ge gb : Gen} {le re lb rb : ℕ} {Xe : Env Γ → ℕ} {Xb : Env (t :: Γ) → ℕ}
    (Y : ℕ → Env Γ → ℕ)
    (hE : GenOK w RAMMacros.none enc B ge le re Xe e)
    (hB : GenCanonC (I := I) P Q qBufOK w enc A B gb lb rb Xb body)
    (hY : ∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), Xb (.cons a ρ) ≤ Y k ρ)
    (hB17 : 17 ≤ B) :
    GenCanonC P Q qBufOK w enc A B (codeIter n ge le gb lb) (le + lb + 28)
      (max 3 (max (re + 1) (rb + 3))) (fun ρ => Xe ρ + iterSum (fun k => Y k ρ) n) (Comp.iter n e body) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlB, tb, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeIter, hlE, hlB, copyFin_length]; try omega,
    fun ρ => tE ρ + iterSum (fun k => (B * body.cost + Y k ρ) + 17) n + 12,
    fun ρ => by have := hbE ρ; have := iterSum_body_overhead_local body.cost B (fun k => Y k ρ) hB17 n
                have : B * (Comp.iter n e body).cost = B * e.cost + n * (B * body.cost + B) + B := by simp only [Comp.cost]; ring
                beta_reduce; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeIter] at hblk; have hlI := iterInit_length n dst
  have hI := blockAt_cast (o + le) hblk.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 5)) hblk.left.left.left.left.right (by simp only [List.length_append, hlE, hlI]))
  have hBd := blockAt_cast (o + (le + 5) + 1) hblk.left.left.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI]; try omega)
  have hS := blockAt_cast (o + (le + 5) + 1 + lb) hblk.left.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB]; try omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 5) + (lb + 15) + 1) hblk.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB, copyFin_length, iterDec_length]; try omega))
  have hF := blockAt_cast (o + (le + 5) + (lb + 15 + 2)) hblk.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB, copyFin_length, iterDec_length]; try omega)
  let tK : ℕ → Env Γ → ℕ := fun k ρ => B * body.cost + Y k ρ
  have htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)), tb (.cons a ρ) ≤ tK j ρ :=
    fun ρ j hj a ha => by have := hbB (.cons a ρ); have := hY ρ j hj a ha; dsimp only [tK] at *; omega
  have hEok := okE p offs (dst + 1) (room - 1) o (by omega) hblk.left.left.left.left.left.left
  have hBp := okB p ((dst + 1) :: offs) (dst + 3) (room - 3) (o + (le + 5) + 1) (by omega) hBd
  refine ⟨CompOKG_iter_sum n e body offs dst room o le lb tE tb tK (by omega) htk hEok hI hbr hBp.1 hS hj hF, ?_⟩
  intro ρ hb maxTime c₀ hpc hpre hfits hQ; dsimp only at hpre; obtain ⟨hn, hfe, hfb⟩ := fits_iter.1 hfits
  obtain ⟨gE, hgE⟩ := hEok ρ hb (spec := wireSpec I)
  let f := fun a => wireEval body (.cons a ρ); let Xstep : ℕ → ℕ := fun k => tK k ρ + 17; let hi := o + (le + lb + 28)
  have hpreE : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c₀ :=
    FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hpre (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by omega⟩ maxTime hgE c₀ hpc ⟨hpreE, hfe⟩ fun hpc1 hpostE => ?_
  have hinitSpec := straight_det (spec := wireSpec I) (w := w) (M := RAMMacros.none) (iterInit n dst) hI; rw [iterInit_length] at hinitSpec
  have hII := iter_init_sum (A := A) f (X := Xstep) (by omega) (by dsimp only [Xstep, tK]; omega) hn hpre hpostE.2.2
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hinitSpec (gE c₀) hpc1 hII.1 fun hpc2 _ => ?_
  have hLoop : ∀ k s c, c.pc = o + (le + 5) → IterInvSum w enc A f (e.eval ρ) n hb dst room (tE ρ) Xstep c₀ k s c → WireQDom I A Q (iterM f k s) → RunCanonWhere (wireSpec I) P w qBufOK p o hi maxTime c := by
    intro k; induction k with
    | zero =>
        intro s c hpcL hI0 _; refine runCanonWhere_branch (wireSpec I) P w qBufOK p hbr c hpcL ?_
        obtain ⟨-, -, hr2, hr3, -⟩ := hI0; simp only [show condHolds c (.eq r2 r3) = true by simp [condHolds, hr2, hr3], ↓reduceIte]
        exact runCanonWhere_tail_noCtrl (wireSpec I) P w qBufOK p (copyFin (dst + 1) dst) hF (by simp [hi, copyFin_length]; omega) (noCtrl_copyFin _ _) maxTime _ (by simp [goto]; omega) (by simp [copyFin_length])
    | succ k' ih =>
        intro s c hpcL hI1 hQk; refine runCanonWhere_branch (wireSpec I) P w qBufOK p hbr c hpcL ?_
        simp only [show condHolds c (.eq r2 r3) = false by simp [condHolds, hI1.2.2.1, hI1.2.2.2.1], Bool.false_eq_true, ↓reduceIte]
        have hk := hI1.1; have hQsplit := (wireQDom_bind_iff I (f s) (iterM f k')).1 hQk
        have hfit_s := hfb (n - (k' + 1)) (by omega) s hI1.2.1; have htb_s := htk ρ (n - (k' + 1)) (by omega) s hI1.2.1
        let c1 := goto c (o + (le + 5) + 1); have hI1' := IterInvSum.data (c' := c1) rfl hI1
        have hpreB := iter_bodyPre_sum (X := Xstep) (tb := tb (.cons s ρ)) (by omega) (by dsimp only [Xstep, tK]; omega) (by dsimp only [Xstep]; omega) hpre hI1' hfit_s.1
        obtain ⟨Fb, -, hJb⟩ := hBp.1 (.cons s ρ) hb
        refine runCanonWhere_sub_spec (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hJb.toBlockSpec c1 rfl ⟨hpreB, hfit_s.2⟩ (hBp.2 (.cons s ρ) hb maxTime c1 rfl hpreB hfit_s.2 hQsplit.1) fun c2 _ hm _ => ?_
        obtain ⟨s', hs'⟩ := exists_mem_support_of_jSpec_map hm; obtain ⟨hpc2', -, hdB, hgs'⟩ := hJb.post c1 rfl ⟨hpreB, hfit_s.2⟩ s' c2 hs'
        have hStpSpec := straight_det (spec := wireSpec I) (w := w) (M := RAMMacros.none) (copyFin (dst + 3) (dst + 1) ++ iterDec dst) hS
        rw [show (copyFin (dst + 3) (dst + 1) ++ iterDec dst).length = 15 by simp [copyFin_length, iterDec_length]] at hStpSpec
        have hstp := iter_step_sum (A := A) f (X := Xstep) (by omega) (by dsimp only [Xstep, tK]; omega) (by dsimp only [Xstep]; omega) hn hpre hI1' hpreB hdB hgs'
        exact runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hStpSpec c2 hpc2' hstp.1 fun _ _ =>
          runCanonWhere_jump (wireSpec I) P w qBufOK p hj _ (by omega) (ih s' (goto _ (o + (le + 5))) rfl (IterInvSum.data rfl hstp.2) (hQsplit.2 s' hgs'))
  exact hLoop n (e.eval ρ) _ (by omega) hII.2 (by simpa [f, wireEval_iter] using hQ)

theorem asmCompileComp_canonSum_on {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {B w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'),
      ExprOps Uo e → GenOK w RAMMacros.none enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqc : QueryCodeCanonOn (O := O) P Q qBufOK w enc A B Uq qc)
    (hB : 35 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXBSum A E (asmExtCodeC sc qc concreteCompMapCfmCode) cm X)
    (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenCanonC P Q qBufOK w enc A B
      (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm)
      (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm)
      (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm) X cm := by
  have hLoop := concreteLoopCanonOK (O := O) (P := P) (Q := Q) (qBufOK := qBufOK) (w := w) (enc := enc) (A := A) sc qc hB
  revert hO hU
  induction hX with
  | ret e _ h => intro hO _; exact (genCanon_ret e (exprGenOKF_of_genOK (hExpr e hO))).mono fun ρ => by have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc _ X _ _ h ihc ihk =>
      intro hO hU
      exact (genCanon_bind c k (fun ρ => B * k.cost + (X ρ - Xc ρ)) (ihc hO.1 hU.1) (ihk hO.2 hU.2) fun ρ x hx => by have := (h ρ).2 x hx; omega).mono fun ρ => by have := (h ρ).1; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | ite b c d _ _ _ _ _ h ihc ihd =>
      intro hO hU; refine (genCanon_ite b c d (exprGenOKF_of_genOK (hExpr b hO.1)) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
      have := Nat.mul_le_mul_left B (le_max_left c.cost d.cost); have := Nat.mul_le_mul_left B (le_max_right c.cost d.cost); have h3 := h ρ
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; cases hbv : b.eval ρ <;> simp only [hbv, Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> omega
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
      intro hO hU; refine (genCanon_caseOpt e n s (exprGenOKF_of_genOK (hExpr e hO.1)) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
      have := Nat.mul_le_mul_left B (le_max_left n.cost s.cost); have := Nat.mul_le_mul_left B (le_max_right n.cost s.cost); have h3 := h ρ
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; cases he : e.eval ρ <;> simp only [he, Option.elim] at h3 ⊢ <;> omega
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
      intro hO hU; refine (genCanon_caseSum e l r (exprGenOKF_of_genOK (hExpr e hO.1)) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
      have := Nat.mul_le_mul_left B (le_max_left l.cost r.cost); have := Nat.mul_le_mul_left B (le_max_right l.cost r.cost); have h3 := h ρ
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; cases he : e.eval ρ <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h3 ⊢ <;> omega
  | sample s e _ h => intro hO _; exact (genCanon_sample s e hsc (hExpr e hO)).mono_X h
  | query g e _ h => intro hO hU; exact (genCanon_queryAt g e (hqc g hU) (hExpr e hO)).mono_X h
  | iterSum n e body _ Y _ _ hY h ihb => intro hO hU; exact (genCanon_iter_sum n e body Y (hExpr e hO.1) (ihb hO.2 hU) hY (by omega)).mono_X h
  | findM K l p _ _ _ h ihp => intro hO hU; exact (hLoop.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hU)).mono_X h
  | anyM K l p _ _ _ h ihp => intro hO hU; exact (hLoop.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hU)).mono_X h
  | mapM K l f _ _ _ h ihf => intro hO hU; exact (hLoop.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hU)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp => intro hO hU; exact (hLoop.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2.1 hU) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf => intro hO hU; exact (hLoop.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2 hU) hY).mono_X h

theorem stageQBufOK_of_fsPad {ℓ n_out : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I) :
    let I_pad := fsPadIface ℓ Pt C encT W I
    let B := fsPadSurj ℓ Pt C encT W I hI
    let _ := B.domCodec
    ∀ (g : I_pad.Tag) (x : (I_pad.dom g).denote),
      g.isLeft = true →
      (match g, x with
        | .inl (.inr (.inr g₀)), x₀ => (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out
        | _, _ => True) →
      stageQBufOK (sessPrimSpec ℓ Pt) W n_out
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain)) := by
  intro _ _ _ g x hL hQ
  rcases g with ((_ | ⟨_, hs⟩ | g₀) | _)
  · exact ⟨_, rfl⟩
  · exact nomatch hs
  · exact ⟨Nat.succ_le_succ hQ, hI.toQ g₀ x, rfl⟩
  · exact Bool.noConfusion hL

@[expose] def stageQBufOKWhereLocal {ιP ιG : Type} (Prim : OracleSpec ιP) (G_out : OracleSpec ιG)
    [BitCodec Prim.Domain] [BitCodec G_out.Domain] (n_out : ℕ)
    (qPredOut : G_out.Domain → Prop) (rawLen : ℕ) (bs : List Bool) : Prop :=
  match bs with
  | false :: _ => ∃ pq' : Prim.Domain, bs = false :: BitCodec.encode pq'
  | _ => rawLen ≤ n_out + 1 ∧ ∃ gq' : G_out.Domain, qPredOut gq' ∧ bs = true :: BitCodec.encode gq'

theorem stageQBufOKWhere_of_fsPad {ℓ n_out : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    (qPredOut : W.Domain → Prop) :
    let I_pad := fsPadIface ℓ Pt C encT W I
    let B := fsPadSurj ℓ Pt C encT W I hI
    let _ := B.domCodec
    ∀ (g : I_pad.Tag) (x : (I_pad.dom g).denote),
      g.isLeft = true →
      (match g, x with
        | .inl (.inr (.inr g₀)), x₀ => qPredOut (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out
        | _, _ => True) →
      stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W n_out qPredOut
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I_pad).Domain)) := by
  intro _ _ _ g x hL hQ
  rcases g with ((_ | ⟨_, hs⟩ | g₀) | _)
  · exact ⟨_, rfl⟩
  · exact nomatch hs
  · exact ⟨Nat.succ_le_succ hQ.2, hI.toQ g₀ x, hQ.1, rfl⟩
  · exact Bool.noConfusion hL

theorem fsPubPadClamp_mem_fsPubPadA {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw : 64 ≤ w)
    (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀)) :
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    ∀ (g : I_pad.Tag) (x : (I_pad.dom g).denote) (y : (I_pad.cod g).denote),
      g.isLeft = true →
      fsPubPadRawA ℓ Pt C encT w hw0 n q g x y →
      fsPubPadA ℓ Pt C encT w hw0 n q g x (fsPubPadClamp ℓ Pt C encT w hw0 g x y) := by
  intro _ g x y hL hy₀
  rcases g with ((_ | ⟨_, hs⟩ | g₀) | _)
  · exact hy₀
  · exact nomatch hs
  · let tCod := (fsaeadPubTargetIface ℓ Pt).cod g₀; let hnt := adm_noTbl tCod (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
    have hcap58 : Fits w (2 ^ 58 - 1) := lt_of_lt_of_le (by decide : 2 ^ 58 - 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)
    have hle : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤ fsPubAnsCap ℓ q g₀ := by
      have h0 : ((OracleRangeCodec.codec (G := FsPubG Pt ℓ) ((fsaeadPubWireBij ℓ Pt).toQ g₀ x)).encode ((fsaeadPubWireBij ℓ Pt).ansFwd g₀ x y)).length ≤ fsPubAnsCap ℓ q g₀ := hy₀
      rwa [← fsaeadPub_ans_layEnc g₀ x y] at h0
    exact ⟨le_trans (layEnc_clampNat_length_le (ℓ := ℓ) (Pt := Pt) (capNat := 2 ^ 58 - 1) tCod hnt y) hle,
      by rw [show (2 ^ 58 : ℕ) = (2 ^ 58 - 1) + 1 by decide]; exact natLeavesLt_clampNat (2 ^ 58 - 1) tCod hnt y,
      valFitsW_clampNat hcap58 tCod hnt y (fits_mono (hcapPub g₀) hle)⟩
  · exact Bool.noConfusion hL

theorem shortAnsAt_fsPad_prim {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansG_out : W.Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let I_pad := fsPadIface ℓ Pt C encT W I
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT W I hI)
    ∀ (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true })
      (x : (I_pad.dom (.inl (.inl o))).denote) (y : (I_pad.cod (.inl (.inl o))).denote),
      _root_.MainSecurity.ShortAnsAt (wireSpec I_pad) (_root_.MainSecurity.ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨.inl (.inl o), x⟩ y →
      fsCovPrimAns ℓ Pt n o y := by
  intro _ _ _ _ o x y hSA
  let B := fsPadSurj ℓ Pt C encT W I hI
  have hlen : (B.pairCodec.encode ⟨⟨.inl (.inl o), x⟩, y⟩).length ≤ (B.domCodec.encode ⟨.inl (.inl o), x⟩).length + _root_.MainSecurity.ansBudgetSum bPrim ansG_out (B.toQ (.inl (.inl o)) x) := hSA
  rw [padWire_pair_split_pub hSplitW hI (.inl (.inl o)) x y, List.length_append] at hlen
  have h1 : (primAddAnsBits (B.toQ (.inl (.inl o)) x) (B.ansFwd (.inl (.inl o)) x y)).length ≤ _root_.MainSecurity.ansBudgetSum bPrim ansG_out (B.toQ (.inl (.inl o)) x) := by dsimp only [B] at hlen ⊢; omega
  rcases o with ⟨_ | (⟨⟩ | symOp), ho⟩
  · exact nomatch ho
  · exact le_trans h1 ((hbPrim ⟨.ptEnc, x⟩).trans (sessAllPrimCap_le_fsPrimAnsCap_of_fsCov ℓ n .ptEnc rfl))
  · have hb := (hbPrim ⟨.sym symOp, Computational.Proofs.ReductionDsl.OpQuerySess.symIn ℓ Pt symOp x⟩).trans (sessAllPrimCap_le_fsPrimAnsCap_of_fsCov ℓ n (.sym symOp) rfl)
    have heq : (primAddAnsBits (B.toQ (.inl (.inl ⟨.inr (.inr symOp), ho⟩)) x) (B.ansFwd (.inl (.inl ⟨.inr (.inr symOp), ho⟩)) x y)).length = ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y)).length := by cases symOp <;> rfl
    dsimp only [fsCovPrimAns]; rw [← heq]; exact le_trans h1 hb

theorem shortAnsAt_fsPad_game_pad {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansG_out : W.Domain → ℕ} :
    let _ := padDomCodec ℓ Pt C encT W I hI
    let _ := padPairCodec ℓ Pt C encT W I hI
    let I_pad := fsPadIface ℓ Pt C encT W I
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT W I hI)
    ∀ (g₀ : I.Tag) (cap : ℕ) (x : (I.dom g₀).denote) (y : (I.cod g₀).denote),
      ansG_out (hI.toQ g₀ x) ≤ cap →
      _root_.MainSecurity.ShortAnsAt (wireSpec I_pad) (_root_.MainSecurity.ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨.inl (.inr (.inr g₀)), x⟩ y →
      padWireAnsA (C := C) (encT := encT) hI cap (.inl (.inr (.inr g₀))) x y := by
  intro _ _ _ _ g₀ cap x y hcap hSA
  let B := fsPadSurj ℓ Pt C encT W I hI
  have hlen : (B.pairCodec.encode ⟨⟨.inl (.inr (.inr g₀)), x⟩, y⟩).length ≤ (B.domCodec.encode ⟨.inl (.inr (.inr g₀)), x⟩).length + ansG_out (hI.toQ g₀ x) := hSA
  rw [padWire_pair_split_pub (C := C) (encT := encT) hSplitW hI (.inl (.inr (.inr g₀))) x y, List.length_append] at hlen
  exact le_trans (by change (primAddAnsBits ((fsPadSurj ℓ Pt C encT W I hI).toQ (.inl (.inr (.inr g₀))) x) ((fsPadSurj ℓ Pt C encT W I hI).ansFwd (.inl (.inr (.inr g₀))) x y)).length ≤ _; omega) hcap

theorem shortAnsAt_to_fsPubPadRawA {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansG_out : (FsPubG Pt ℓ).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1)
    (hansOut : ∀ g₀ x₀, ansG_out ((fsaeadPubWireSurjR ℓ Pt w hw0).toQ g₀ x₀) ≤ fsPubAnsCap ℓ q g₀) :
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI)
    ∀ (g : I_pad.Tag) (x : (I_pad.dom g).denote) (y : (I_pad.cod g).denote),
      g.isLeft = true →
      _root_.MainSecurity.ShortAnsAt (wireSpec I_pad) (_root_.MainSecurity.ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨g, x⟩ y →
      fsPubPadRawA ℓ Pt C encT w hw0 n q g x y := by
  intro hI _ _ _ _ g x y hL hSA
  rcases g with ((o | ⟨_, hs⟩ | g₀) | _)
  · exact shortAnsAt_fsPad_prim fsPubG_sigma_split hI hbPrim o x y hSA
  · exact nomatch hs
  · exact shortAnsAt_fsPad_game_pad fsPubG_sigma_split hI g₀ (fsPubAnsCap ℓ q g₀) x y (hansOut g₀ x) hSA
  · exact Bool.noConfusion hL

theorem shortAnsAt_to_fsSlotPadA {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansG_out : (SlotG Pt ℓ).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1)
    (hansOut : ∀ g₀ x₀, ansG_out ((slotOtccaWireSurjR ℓ Pt w hw0).toQ g₀ x₀) ≤ fsSlotAnsCap ℓ g₀) :
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
    ∀ (g : I_pad.Tag) (x : (I_pad.dom g).denote) (y : (I_pad.cod g).denote),
      g.isLeft = true →
      _root_.MainSecurity.ShortAnsAt (wireSpec I_pad) (_root_.MainSecurity.ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨g, x⟩ y →
      fsSlotPadA ℓ Pt C encT w hw0 n g x y := by
  intro hI _ _ _ _ g x y hL hSA
  rcases g with ((o | ⟨_, hs⟩ | g₀) | _)
  · exact shortAnsAt_fsPad_prim slotG_sigma_split hI hbPrim o x y hSA
  · exact nomatch hs
  · have hpad := shortAnsAt_fsPad_game_pad slotG_sigma_split hI g₀ (fsSlotAnsCap ℓ g₀) x y (hansOut g₀ x) hSA
    change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod g₀) _) y).length ≤ fsSlotAnsCap ℓ g₀
    rwa [slotOtcca_ans_layEnc g₀ x y]
  · exact Bool.noConfusion hL

theorem shortAnsAt_to_fsWirePadA {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansG_out : (WireG ℓ).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let hI := wireOtccaSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0) hI
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0) hI)
    ∀ (Q_dom : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop),
      (∀ g₀ x₀, Q_dom (.inl (.inr (.inr g₀))) x₀ → ansG_out (hI.toQ g₀ x₀) ≤ fsWireAnsCap ℓ n g₀) →
      ∀ (g : I_pad.Tag) (x : (I_pad.dom g).denote) (y : (I_pad.cod g).denote),
        g.isLeft = true → Q_dom g x →
        _root_.MainSecurity.ShortAnsAt (wireSpec I_pad) (_root_.MainSecurity.ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨g, x⟩ y →
        fsWirePadA ℓ Pt C encT w hw0 n g x y := by
  intro hI _ _ _ _ Q_dom hansOut g x y hL hQ hSA
  rcases g with ((o | ⟨_, hs⟩ | g₀) | _)
  · exact shortAnsAt_fsPad_prim wireG_sigma_split hI hbPrim o x y hSA
  · exact nomatch hs
  · have hpad := shortAnsAt_fsPad_game_pad wireG_sigma_split hI g₀ (fsWireAnsCap ℓ n g₀) x y (hansOut g₀ x hQ) hSA
    change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((wireOtccaTargetIface ℓ Pt).cod g₀) _) y).length ≤ fsWireAnsCap ℓ n g₀
    rwa [wireOtcca_ans_layEnc g₀ x y]
  · exact Bool.noConfusion hL

end CanonAndClamp

/-! ## §3. `sessAllPrimCap` Dominance & Fuel-Anti-Monotone `StagePhaseQBound` -/

section PrimCapAndFuelMono

theorem sessAllPrimCap_le_fsPrimAnsCap {ℓ n : ℕ} {sOp : SessOp} (h : fsCov sOp = true) :
    sessAllPrimCap ℓ sOp ≤ fsPrimAnsCap ℓ n sOp :=
  sessAllPrimCap_le_fsPrimAnsCap_of_fsCov ℓ n sOp h

private theorem wCost_bind_mono {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ}
    {α β : Type} (oa : OracleComp (unifSpec + spec) α)
    {k₁ k₂ : α → OracleComp (unifSpec + spec) β}
    (hk : ∀ a rem', WCost Ok wt (k₂ a) rem' → WCost Ok wt (k₁ a) rem') :
    ∀ rem, WCost Ok wt (oa >>= k₂) rem → WCost Ok wt (oa >>= k₁) rem := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro rem h; simpa using hk a rem (by simpa using h)
  | query_bind t _ ih =>
      intro rem h; rw [bind_assoc] at h ⊢; simp only [WCost, construct_query_bind] at h ⊢
      rcases t with _ | q
      · exact fun v => ih v rem (h v)
      · exact ⟨h.1, fun a ha => ih a (rem - wt q) (h.2 a ha)⟩

private theorem wCost_ramRunWithin_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ}
    {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    {maxTime₁ maxTime₂ : ℕ} (hmt : maxTime₁ ≤ maxTime₂) :
    ∀ {fuel₁ fuel₂ : ℕ}, fuel₁ ≤ fuel₂ →
      ∀ (c : RAMCfg r) (rem : ℕ),
        WCost Ok wt (ramRunWithin (spec := spec) w M p maxTime₂ fuel₂ c) rem →
        WCost Ok wt (ramRunWithin (spec := spec) w M p maxTime₁ fuel₁ c) rem
  | 0, _, _, _, _, _ => wCost_pure none _
  | _ + 1, 0, hfl, _, _, _ => by omega
  | fuel₁ + 1, fuel₂ + 1, hfl, c, rem, h => by
      dsimp only [ramRunWithin, ramStepWithin] at h ⊢
      rcases hp : p[c.pc]? with _ | instr
      · exact wCost_pure none _
      · simp only [hp] at h ⊢
        by_cases hpre₁ : c.time + ramInstrPreCost w M instr c.data.regs ≤ maxTime₁
        · simp only [hpre₁, le_trans hpre₁ hmt, ↓reduceIte, bind_assoc] at h ⊢
          refine wCost_bind_mono (ramStep w M p c) (fun st rem' hst => ?_) rem h
          cases st with
          | fault => exact wCost_pure none _
          | halt _ c' => dsimp only; by_cases hc₁ : c'.time ≤ maxTime₁ <;> simp only [hc₁, ↓reduceIte, pure_bind] <;> exact wCost_pure _ _
          | next c' =>
              by_cases hc₁ : c'.time ≤ maxTime₁
              · simp only [hc₁, le_trans hc₁ hmt, ↓reduceIte, pure_bind] at hst ⊢; exact wCost_ramRunWithin_mono w M p hmt (by omega) c' rem' hst
              · simp only [hc₁, ↓reduceIte, pure_bind]; exact wCost_pure none _
        · simp only [hpre₁, ↓reduceIte, pure_bind]; exact wCost_pure none _

theorem wCost_ramRunPhase_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ}
    {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (snap : RAMSnapshot r) (bs : List Bool) (rem : ℕ)
    (h : WCost Ok wt (ramRunPhase (spec := spec) w M p T₂ snap bs) rem) :
    WCost Ok wt (ramRunPhase (spec := spec) w M p T₁ snap bs) rem := by
  dsimp only [ramRunPhase] at h ⊢
  rcases hload : ramLoad w snap bs with _ | c
  · exact wCost_pure none _
  · simp only [hload] at h ⊢; exact wCost_ramRunWithin_mono w M p hT hT c rem h

theorem stagePhaseQBound_mono_fuel {ιP ιG : Type} (Prim : OracleSpec ιP) (G_out : OracleSpec ιG)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {r₀ : ℕ} (w : ℕ) (bPrim : Prim.Domain → ℕ) (ansG_out : G_out.Domain → ℕ)
    (p₀ : RAMProgram r₀) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (qs : PhaseQSpec)
    (snap : RAMSnapshot r₀) (bs : List Bool)
    (h : StagePhaseQBound Prim G_out w bPrim ansG_out p₀ T₂ qs snap bs) :
    StagePhaseQBound Prim G_out w bPrim ansG_out p₀ T₁ qs snap bs := by
  unfold StagePhaseQBound at h ⊢; rw [splitQWithin_restrictAnsAt_iff_wCost3] at h ⊢; simp only [wCost_evalRAMPhase_iff] at h ⊢
  exact ⟨wCost_ramRunPhase_mono w RAMMacros.none p₀ hT snap bs _ h.1,
    wCost_ramRunPhase_mono w RAMMacros.none p₀ hT snap bs _ h.2.1,
    wCost_ramRunPhase_mono w RAMMacros.none p₀ hT snap bs _ h.2.2⟩

end PrimCapAndFuelMono

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon
