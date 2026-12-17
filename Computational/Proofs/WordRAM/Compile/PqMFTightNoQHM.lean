/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqAuthMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodec  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompMapM
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.Templates.Lists
import Computational.Proofs.WordRAM.Compile.Templates.Tables
import Computational.Proofs.WordRAM.Compile.Templates.ListAppend
import Computational.Proofs.WordRAM.Compile.Templates.ListSearch
import Computational.Proofs.WordRAM.Compile.Templates.ListMap
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.FinVal

/-!
# Exact `.query` / `.halt` / `.macro` Instruction Counts for Macro-Free PQXDH Programs (`PqMFTightNoQHM`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM

open OracleSpec
open AutoCodec.Micro (iteCode)
open CompCompile (compileComp)
open CompConsumeFirst (codeConsumeFirstM)
open CompFoldM (codeFoldM)
open CompIter (codeIter)
open CompLoops (codeLoopM)
open CompMapM (codeMapM)
open CompileRed (PhaseCode compilePhase)
open DslBitCodecProofs (tyFlat)
open ExprCompile (Gen codeCaseOpt codeCaseSum codeIte codeLet compileExpr)
open ExprCompile.ExtCode (op)
open ExtAssembleC (QueryCode SampCode asmExtCodeC concreteCompMapCfmCode)
open Form1.Pqxdh.CanonComp (querySerReSamp)
open Form1.Pqxdh.Desc (compQueries)
open Form1.Pqxdh.KernelSimCompile (pqECNatReSamp)
open Form1.Pqxdh.PqQuerySerG (nativeQueryCodeG pqECNatReSampG)
open InlineBeConvOps (atomicBeConvTbl codeBeConv u32BeBytesOp)
open InlineBlobEq (blobEqOp blobEqTbl inlineE)
open InlineBv512Lit (atomicBv512LitTbl)
open InlineBvXor (atomicBvXorTbl bvXorFin)
open InlineBytesAppend (atomicBytesAppendTbl)
open InlineBytesLt (atomicBytesLtTbl)
open InlineBytesOps (atomicBytesTbl)
open InlineCheckShortCt (atomicCheckShortCtTbl)
open InlineConvOps (atomicConvTbl codeConv convOp)
open InlineDeconvOps (atomicDeconvTbl)
open InlineFinVal (atomicFinValTbl finValOp)
open InlineFixedLitOps (atomicFixedLitTbl)
open InlineKeyDeserOps (atomicKeyDeserTbl)
open InlineKeySerOps (atomicKeySerTbl)
open InlineLitOps (atomicLitTbl litFin litOp storeWords)
open InlineOps (InlineOp InlineTbl withInlineE)
open InlineParsePreKey (atomicParsePreKeyTbl parsePreKeyFin parsePreKeyOut parsePreKeySome)
open InlinePlainOps (atomicPlainTbl btpFin)
open InlineScalarOps (atomicScalarWordTbl swOp)
open InlineSplitWhisperOps (atomicSplitWhisperTbl)
open InlineSpqrAssemble (atomicSpqrAssembleTbl)
open InlineSpqrPreamble (atomicSpqrPreambleTbl spqrInnerIte spqrParseNonEmpty spqrPreambleFin
  spqrValidTail)
open InlineVarintOps (atomicVarintTbl)
open InlineWireInner (atomicWireInnerTbl wireInnerFin)
open InlineWordConvExtra (atomicWordConvExtraTbl)
open InlineWordOps (atomicWordTbl copyOp headOp)
open InlineWordOps2 (atomicScalarTbl wordBlobOp)
open InlineWrapPreKey (atomicWrapPreKeyTbl)
open InlineWrapWhisper (atomicWrapWhisperTbl)
open Interface (Slots numRegs)
open MacroWord.Nav (navCode navSteps)
open MacroWord.Ser (iteC sEnc)
open Native.Code (cpFrame loopC wrConst)
open Native.Des (LayW TagW ndes ntag)
open Native.DesComb (ndesOptCode ndesProd ndesSumCode)
open Native.DesFOKN (nwCode)
open Native.DesI (NDesI)
open Native.DesList (ndesListCode)
open Native.DesSlope (ndesPhaseCode)
open Native.DesTag (ndesTagCode ntagConsCode)
open Native.Layout (Frame Lay TagLay)
open Native.PqAnsBridge (PqIfaceAnsBridge)
open Native.PqPhaseCodec (natCdPC natFin2PC natFinishPC natHandlePC natInitPC natPrePC natResPC
  natSerSuf)
open Native.PqPhaseLaySer (authRSer boolSer idxFlatArm keyIndRSer nserBranch pbPairSer pbSer
  pbTripleSer regLen_ge13 unitSer)
open Native.PqQuerySer (PqIfaceQuerySer cpOutK effSalt32Ser effSaltBody effSaltCode effSaltInit
  flatSer pqAuthPrimQuerySer pqAuthSigDdhQuerySer pqPrfHmacQuerySer pqPrfMkQuerySer regQ_ge_13
  wrZeroK)
open Native.SerI (NSerI nserBase nserBool nserNat nserOpt nserPrefixed nserProd nserSum nserUnit
  nwSerCode wrConstSeq)
open PqAuthMFTable (pqAuthEMF pqAuthMFTbl)
open PqMFTable (pqEMF pqLitAllTbl pqMFTbl pqMFTbl0)
open PqMFTightReloc (NoQHM countHalt countHalt_append countMacro countMacro_append countQuery
  countQuery_append isQHM noQHM_append noQHM_cons noQHM_nil noQHM_of_all)
open PqSampR (pqSampR)
open QueryGN (codeQueryN qSeg3N)
open ReSamp (SampFn reSampI)
open Templates.BlobEqW (codeBlobEq)
open Templates.FinVal (codeFinVal)
open Templates.ListMap (codeFoldrB codeMapB)
open Templates.ListSearch (codeAnyB codeFindB)
open Templates.PreKeyParse (pkBody pkBodyCore pkInBounds pkLoop pkParse)
open Templates.UnaryWord (copyCode headCode wordBlobCode)
open Templates.WrapPreKey (nonEmptyPreKey segEk segIk segKemCt wrapPreKeyFin)
open UnifSampRand (randBaseBlk unifSampCodeR wordsBlk)
open UnifSampRandAtomic (atomicSampCodeR)
open _root_.MainSecurity (BitCodec RAMCond RAMInstr RAMProgram)
open _root_.ReductionDsl (Comp Expr Iface Ops PB Sig SigCodec Ty pqAtomicOps pqAtomicSig)
open _root_.ReductionDsl.UniformSamplerTag (base bool index)

/-! ## §1. Boolean `NoQHM` Decision Helper & Basic Combinators -/

theorem noQHM_of_all {r : ℕ} :
    ∀ {p : RAMProgram r}, p.all (fun i => !isQHM i) = true → NoQHM p :=
  PqMFTightReloc.noQHM_of_all

@[expose] def GenNoQHM (g : Gen) : Prop := ∀ offs dst o, NoQHM (g offs dst o)

@[expose] def InlineOpNoQHM {S : Sig} {O : Ops S} {o : O.Op} (io : InlineOp O o) : Prop :=
  ∀ ga la, GenNoQHM ga → GenNoQHM (io.code ga la)

@[expose] def InlineTblNoQHM {S : Sig} {O : Ops S} (t : InlineTbl O) : Prop :=
  ∀ o io, t o = some io → InlineOpNoQHM io

theorem InlineTblNoQHM.orElse {S : Sig} {O : Ops S} {t₁ t₂ : InlineTbl O}
    (h₁ : InlineTblNoQHM t₁) (h₂ : InlineTblNoQHM t₂) : InlineTblNoQHM (t₁.orElse t₂) := by
  intro o io h; unfold InlineTbl.orElse at h
  cases h1 : t₁ o with
  | some _ => rw [h1] at h; cases h; exact h₁ o io h1
  | none => rw [h1] at h; exact h₂ o io h

private theorem noQHM_iteCode (cnd : RAMCond numRegs) {e t : List (RAMInstr numRegs)} (o : Nat)
    (he : NoQHM e) (ht : NoQHM t) : NoQHM (iteCode cnd e t o) :=
  noQHM_cons rfl (noQHM_append he (noQHM_cons rfl ht))

private theorem noQHM_codeUn {ga : Gen} {la : Nat}
    {fin : Slots → Nat → Nat → List (RAMInstr numRegs)}
    (ha : GenNoQHM ga) (hf : ∀ offs dst o, NoQHM (fin offs dst o)) :
    GenNoQHM (ExprCompile.codeUn ga la fin) := fun offs dst o =>
  noQHM_append (ha offs (dst + 1) o) (hf offs dst (o + la))

local macro "noqhm_go" : tactic => `(tactic| (
  repeat' (first | apply noQHM_append | apply noQHM_cons rfl | apply noQHM_iteCode | exact noQHM_nil)
  all_goals first | exact noQHM_of_all rfl | skip))

local macro "noqhm_tbl" t:ident : tactic => `(tactic| (
  intro o io h; unfold $t at h
  cases o <;> simp only [reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals intro ga la ha
  all_goals try dsimp only [swOp, finValOp, codeFinVal, convOp, codeConv, u32BeBytesOp, codeBeConv,
    copyOp, headOp, wordBlobOp, copyCode, headCode, wordBlobCode]
  all_goals first
    | (intro _ _ _; exact noQHM_append (ha _ _ _) (noQHM_of_all rfl))
    | exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)))

/-! ## §2. `InlineTblNoQHM` for `pqMFTbl` & `pqAuthMFTbl` → `compileExpr` `NoQHM` -/

private theorem noQHM_storeWords : ∀ (ws : List Nat) (i : Nat), NoQHM (storeWords ws i)
  | [], _ => noQHM_nil
  | _ :: xs, i => noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_storeWords xs (i + 1))

private theorem noQHM_litOp {S : Sig} {O : Ops S} (w : Nat) (bs : List Bool) (o : O.Op) :
    InlineOpNoQHM (litOp (O := O) w bs o) := fun _ la ha => by
  dsimp only [litOp]
  exact noQHM_codeUn (la := la) ha (fun _ _ _ => by unfold litFin; noqhm_go; exact noQHM_storeWords _ 1)

local macro "noqhm_lit_tbl" t:ident : tactic => `(tactic| (
  intro o io h; cases o <;> simp only [$t:term, reduceCtorEq] at h
  all_goals split_ifs at h; cases h; exact noQHM_litOp _ _ _))

local macro "noqhm_fin_tbl" t:ident body:tacticSeq : tactic => `(tactic| (
  intro o io h; cases o <;> simp only [$t:term, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals intro ga la ha; try dsimp only [swOp]
  all_goals exact noQHM_codeUn (la := la) ha (fun _ _ _ => by $body)))

private theorem noQHM_blobEqTbl {S : Sig} {O : Ops S} (w : Nat)
    {enc : (b : S.Base) → S.den b → List Bool}
    (spec? : (o : O.Op) → Option (Templates.BlobEqW.BlobEqSpec enc o)) :
    InlineTblNoQHM (blobEqTbl w spec?) := fun o io h => by
  unfold blobEqTbl at h; cases hs : spec? o with
  | none => rw [hs] at h; cases h
  | some _ =>
      rw [hs] at h; cases h; intro ga la ha; dsimp only [blobEqOp, codeBlobEq]
      exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

private theorem noQHM_pqMFTbl (w : Nat) : InlineTblNoQHM (pqMFTbl w) := by
  let o {t₁ t₂} := @InlineTblNoQHM.orElse pqAtomicSig pqAtomicOps t₁ t₂
  have hLit : InlineTblNoQHM (pqLitAllTbl w) :=
    o (by noqhm_lit_tbl atomicLitTbl) (o (by noqhm_lit_tbl atomicFixedLitTbl) (by noqhm_lit_tbl atomicBv512LitTbl))
  have hT0 : InlineTblNoQHM (pqMFTbl0 w) :=
    o (o (noQHM_blobEqTbl w _) (o (by noqhm_tbl atomicWordTbl) (o (by noqhm_tbl atomicScalarTbl) (noQHM_blobEqTbl w _))))
      (o (by noqhm_tbl atomicScalarWordTbl) (o (by noqhm_tbl atomicCheckShortCtTbl)
        (by noqhm_fin_tbl atomicBvXorTbl (unfold bvXorFin; split_ifs <;> exact noQHM_of_all rfl))))
  have hWCE : InlineTblNoQHM (atomicWordConvExtraTbl 0 Empty w) := by
    intro op io h; cases op <;> simp only [atomicWordConvExtraTbl, reduceCtorEq] at h
    · cases h; exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
    · cases h; exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
    · split_ifs at h; cases h; exact noQHM_litOp w _ _
  refine o (o hT0 hLit) <|
    o (o (by noqhm_tbl atomicFinValTbl) (o (by noqhm_tbl atomicConvTbl)
      (o (by noqhm_tbl atomicBeConvTbl) (o (by noqhm_tbl atomicKeySerTbl)
        (o (by noqhm_tbl atomicKeyDeserTbl) (o (by noqhm_tbl atomicSplitWhisperTbl)
          (o (by noqhm_fin_tbl atomicPlainTbl ((try (unfold btpFin; split_ifs)); all_goals exact noQHM_of_all rfl))
            (by noqhm_tbl atomicWrapWhisperTbl))))))))
      (o (by noqhm_tbl atomicBytesTbl) (o (by noqhm_tbl atomicBytesLtTbl)
        (o (by noqhm_tbl atomicDeconvTbl) (o (by noqhm_tbl atomicVarintTbl)
          (o hWCE (by noqhm_tbl atomicBytesAppendTbl))))))

private theorem noQHM_pkParse (w o : Nat) : NoQHM (pkParse w o) := by
  unfold pkParse pkLoop pkBody pkBodyCore pkInBounds; noqhm_go

private theorem noQHM_wrapPreKeyFin (w C dst o : Nat) : NoQHM (wrapPreKeyFin w C dst o) := by
  unfold wrapPreKeyFin nonEmptyPreKey
  refine noQHM_append (noQHM_of_all rfl) (noQHM_iteCode _ _ ?_ (noQHM_of_all rfl))
  refine noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append
    (noQHM_append (noQHM_append (noQHM_append (noQHM_append
      (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl))
      (by unfold segEk; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)))
      (by unfold segIk; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)))
      (noQHM_of_all rfl)) (noQHM_of_all rfl)) (noQHM_of_all rfl)) (noQHM_of_all rfl))
      (by unfold segKemCt; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)))
      (noQHM_of_all rfl)

private theorem noQHM_pqAuthMFTbl (w : Nat) : InlineTblNoQHM (pqAuthMFTbl w) := by
  let o {t₁ t₂} := @InlineTblNoQHM.orElse pqAtomicSig pqAtomicOps t₁ t₂
  exact o (noQHM_pqMFTbl w) <| o (by noqhm_tbl atomicSpqrAssembleTbl) <|
    o (by noqhm_fin_tbl atomicSpqrPreambleTbl
      (unfold spqrPreambleFin spqrParseNonEmpty spqrInnerIte spqrValidTail; noqhm_go)) <|
    o (by noqhm_fin_tbl atomicWrapPreKeyTbl (exact noQHM_wrapPreKeyFin w _ _ _)) <|
    o (by noqhm_fin_tbl atomicWireInnerTbl (unfold wireInnerFin; noqhm_go)) <|
    (by noqhm_fin_tbl atomicParsePreKeyTbl (unfold parsePreKeyFin parsePreKeyOut parsePreKeySome; noqhm_go))

private theorem compileExpr_inlineE_noQHM {S : Sig} {O : Ops S} (w : Nat) (t : InlineTbl O)
    (ht : InlineTblNoQHM t) :
    ∀ {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u), GenNoQHM (compileExpr w (inlineE t) e) := by
  intro Γ u e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact fun _ _ _ => noQHM_of_all rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      exact fun _ _ _ => noQHM_append (ih _ _ _) (noQHM_of_all rfl)
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      exact fun _ _ _ => noQHM_append (noQHM_append (iha _ _ _) (ihb _ _ _)) (noQHM_of_all rfl)
  | tset _ _ _ iha ihb ihc =>
      exact fun _ _ _ => noQHM_append (noQHM_append (noQHM_append (iha _ _ _) (ihb _ _ _)) (ihc _ _ _)) (noQHM_of_all rfl)
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
      intro _ _ _; dsimp only [compileExpr, codeIte, codeCaseOpt, codeCaseSum, codeFoldrB]; noqhm_go
      all_goals first | exact ih1 _ _ _ | exact ih2 _ _ _ | exact ih3 _ _ _
  | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      intro _ _ _; dsimp only [compileExpr, codeLet, codeFindB, codeAnyB, codeMapB]; noqhm_go
      all_goals first | exact ih1 _ _ _ | exact ih2 _ _ _
  | op o a iha =>
      change GenNoQHM ((inlineE t).op o (compileExpr w (inlineE t) a) _)
      unfold inlineE withInlineE; dsimp only
      cases hto : t o with | some io => exact ht o io hto _ _ iha | none => exact iha

/-! ## §3. `NoQHM` for Native Deserializers, Serializers, Query Codecs, & `PqPhaseCodec` -/

private theorem noQHM_navCode (π : List Bool) : NoQHM (navCode π) := by
  have hS : ∀ π', NoQHM (navSteps π') := fun π' => by
    induction π' with
    | nil => exact noQHM_nil
    | cons b _ ih => exact noQHM_append (by cases b <;> exact noQHM_of_all rfl) ih
  exact noQHM_cons rfl (hS π)

private theorem noQHM_iteC (cnd : RAMCond numRegs) (o : Nat)
    {E T : Nat → List (RAMInstr numRegs)} (hE : ∀ o', NoQHM (E o')) (hT : ∀ o', NoQHM (T o')) :
    NoQHM (iteC cnd o E T) := noQHM_cons rfl (noQHM_append (hE _) (noQHM_cons rfl (hT _)))

private theorem noQHM_loopC (cnd : RAMCond numRegs) (o : Nat)
    {B : Nat → List (RAMInstr numRegs)} (hB : ∀ o', NoQHM (B o')) :
    NoQHM (loopC cnd o B) := noQHM_cons rfl (noQHM_append (hB _) (noQHM_of_all rfl))

private theorem noQHM_cpFrame : ∀ (fr : Frame) (o : Nat), NoQHM (cpFrame fr o)
  | .fixed _, _ => noQHM_cons rfl (noQHM_of_all rfl)
  | .listFixed _, _ => noQHM_append (noQHM_of_all rfl) (noQHM_loopC _ _ (fun _ => by noqhm_go))
  | .seq f g, o => noQHM_append (noQHM_cpFrame f o) (noQHM_cpFrame g _)

mutual

theorem noQHM_ndes {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (L : Lay t) (hL : LayW w L) (o : Nat), NoQHM ((ndes w enc hw L hL).code o)
  | _, .unit, _, _ | _, .bool, _, _ | _, .nat, _, _ | _, .natFix _, _, _ => noQHM_of_all rfl
  | _, .base _ fr, _, _ => by dsimp only [ndes]; noqhm_go; exact noQHM_cpFrame fr _
  | _, .opt L, h, _ => by
      change NoQHM (ndesOptCode (ndes w enc hw L h) _); unfold ndesOptCode
      exact noQHM_append (noQHM_of_all rfl)
        (noQHM_iteC _ _ (fun _ => by noqhm_go; exact noQHM_ndes w enc hw L h _) (fun _ => noQHM_of_all rfl))
  | _, .sum L M, h, _ => by
      change NoQHM (ndesSumCode (ndes w enc hw L h.1) (ndes w enc hw M h.2) _); unfold ndesSumCode
      exact noQHM_append (noQHM_of_all rfl)
        (noQHM_iteC _ _ (fun _ => by noqhm_go; exact noQHM_ndes w enc hw M h.2 _)
          (fun _ => by noqhm_go; exact noQHM_ndes w enc hw L h.1 _))
  | _, .prod L M, h, _ => by
      change NoQHM ((ndesProd (ndes w enc hw L h.1) (ndes w enc hw M h.2)).code _)
      dsimp only [ndesProd]; noqhm_go; exact noQHM_ndes w enc hw L h.1 _; exact noQHM_ndes w enc hw M h.2 _
  | _, .list L, h, _ => by
      change NoQHM (ndesListCode (ndes w enc hw L h) _); unfold ndesListCode
      noqhm_go; exact noQHM_ndes w enc hw L h _
  | _, .tag T, h, _ => by
      change NoQHM (ndesTagCode (ntag w enc hw T h.2) _); unfold ndesTagCode
      noqhm_go; exact noQHM_ntag w enc hw T h.2 _

theorem noQHM_ntag {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : Nat), NoQHM ((ntag w enc hw T hT).code o)
  | _, .one L, h, o => noQHM_ndes w enc hw L h o
  | _, .cons L T, h, _ => by
      change NoQHM (ntagConsCode (ndes w enc hw L h.1) (ntag w enc hw T h.2) _); unfold ntagConsCode
      exact noQHM_iteC _ _ (fun _ => by noqhm_go; exact noQHM_ntag w enc hw T h.2 _)
        (fun _ => by noqhm_go; exact noQHM_ndes w enc hw L h.1 _)

end

theorem noQHM_nwCode {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {L : Lay t} (D : NDesI w enc L) (hD : ∀ o, NoQHM (D.code o))
    (inp off dstR : Fin numRegs) (o : Nat) : NoQHM (nwCode D inp off dstR o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (hD _) (noQHM_of_all rfl))

theorem noQHM_ndesPhaseCode {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) {t : Ty S} (L : Lay t) (hL : LayW w L) (o : Nat) :
    NoQHM (ndesPhaseCode w enc hw L hL o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_nwCode _ (noQHM_ndes w enc hw L hL) _ _ _ _)

private theorem noQHM_wrConst (lenR : Fin numRegs) (b : Bool) (o : Nat) :
    NoQHM (wrConst lenR b o) := by unfold wrConst; cases b <;> exact noQHM_of_all rfl

private theorem noQHM_wrConstSeq (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), NoQHM (wrConstSeq lenR bs o)
  | [], _ => noQHM_nil
  | b :: bs, o => noQHM_append (noQHM_wrConst lenR b o) (noQHM_wrConstSeq lenR bs (o + 12))

section SerNoQHM

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

@[expose] def NSerNoQHM {t : Ty S} {π : List Bool} (S0 : NSerI w enc lenR t π) : Prop :=
  ∀ o, NoQHM (S0.code o)

theorem noQHM_nserUnit (π : List Bool) :
    NSerNoQHM (nserUnit (S := S) (w := w) (enc := enc) (lenR := lenR) π) := fun _ => noQHM_nil

theorem noQHM_nserBool (h13 : 13 ≤ lenR.val) (π : List Bool) :
    NSerNoQHM (nserBool (S := S) (w := w) (enc := enc) h13 π) :=
  fun _ => noQHM_append (noQHM_navCode π) (noQHM_cons rfl (noQHM_of_all rfl))

theorem noQHM_nserNat (h13 : 13 ≤ lenR.val) (π : List Bool) :
    NSerNoQHM (nserNat (S := S) (w := w) (enc := enc) h13 π) :=
  fun _ => noQHM_append (noQHM_navCode π) (noQHM_cons rfl (noQHM_of_all rfl))

theorem noQHM_nserBase (h13 : 13 ≤ lenR.val) (b : S.Base) (π : List Bool) :
    NSerNoQHM (nserBase (S := S) (w := w) (enc := enc) h13 b π) :=
  fun _ => noQHM_append (noQHM_navCode π) (noQHM_cons rfl (noQHM_of_all rfl))

theorem noQHM_nserProd {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerNoQHM A) (hB : NSerNoQHM B) : NSerNoQHM (nserProd h13 A B) :=
  fun o => noQHM_append (hA o) (hB _)

theorem noQHM_nserOpt {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} (hA : NSerNoQHM A) : NSerNoQHM (nserOpt h13 A) :=
  fun _ => noQHM_append (noQHM_navCode π)
    (noQHM_iteC _ _ (fun _ => noQHM_append (noQHM_wrConst lenR true _) (hA _))
      (fun _ => noQHM_wrConst lenR false _))

theorem noQHM_nserSum {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [true])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerNoQHM A) (hB : NSerNoQHM B) : NSerNoQHM (nserSum h13 A B) :=
  fun _ => noQHM_append (noQHM_navCode π) (noQHM_cons rfl (noQHM_iteC _ _
    (fun _ => noQHM_append (noQHM_wrConst lenR true _) (hB _))
    (fun _ => noQHM_append (noQHM_wrConst lenR false _) (hA _))))

theorem noQHM_nserPrefixed {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    {A : NSerI w enc lenR t π} (hA : NSerNoQHM A) : NSerNoQHM (nserPrefixed h13 pre A) :=
  fun o => noQHM_append (noQHM_wrConstSeq lenR pre o) (hA _)

private theorem noQHM_nserBranch {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [true])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerNoQHM A) (hB : NSerNoQHM B) : NSerNoQHM (nserBranch h13 A B) :=
  fun _ => noQHM_append (noQHM_navCode π) (noQHM_cons rfl (noQHM_iteC _ _ hB hA))

theorem noQHM_nwSerCode {t : Ty S} {S0 : NSerI w enc lenR t []} (hS : NSerNoQHM S0)
    (src : Fin numRegs) (o : Nat) : NoQHM (nwSerCode S0 src o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (hS _) (noQHM_of_all rfl))

end SerNoQHM

theorem noQHM_flatSer {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t) (π : List Bool), NSerNoQHM (flatSer (w := w) h13 t ht π)
  | .base b, _, π => noQHM_nserBase h13 b π
  | .unit, _, π => noQHM_nserUnit π
  | .bool, _, π => noQHM_nserBool h13 π
  | .nat, _, π => noQHM_nserNat h13 π
  | .opt t, h, _ => noQHM_nserOpt h13 (noQHM_flatSer h13 t h _)
  | .prod t u, h, _ => noQHM_nserProd h13 (noQHM_flatSer h13 t h.1 _) (noQHM_flatSer h13 u h.2 _)
  | .sum t u, h, _ => noQHM_nserSum h13 (noQHM_flatSer h13 t h.1 _) (noQHM_flatSer h13 u h.2 _)
  | .list _, h, _ | .tbl _, h, _ => h.elim

theorem noQHM_idxFlatArm (w idx : Nat) (t : Ty pqAtomicSig) (ht : tyFlat t) (π : List Bool) :
    NSerNoQHM (idxFlatArm w idx t ht (π := π)) :=
  noQHM_nserPrefixed regLen_ge13 _ (noQHM_flatSer regLen_ge13 t ht π)

theorem noQHM_unitSer (w : Nat) (π : List Bool := []) : NSerNoQHM (unitSer w π) :=
  noQHM_flatSer regLen_ge13 .unit trivial π

theorem noQHM_boolSer (w : Nat) (π : List Bool := []) : NSerNoQHM (boolSer w π) :=
  noQHM_flatSer regLen_ge13 .bool trivial π

theorem noQHM_pbSer (w : Nat) (k : ℕ+) (π : List Bool := []) : NSerNoQHM (pbSer w k π) :=
  noQHM_flatSer regLen_ge13 (PB k) trivial π

theorem noQHM_pbPairSer (w : Nat) (a b : ℕ+) (π : List Bool := []) : NSerNoQHM (pbPairSer w a b π) :=
  noQHM_flatSer regLen_ge13 (.prod (PB a) (PB b)) ⟨trivial, trivial⟩ π

theorem noQHM_pbTripleSer (w : Nat) (a b c : ℕ+) (π : List Bool := []) :
    NSerNoQHM (pbTripleSer w a b c π) :=
  noQHM_flatSer regLen_ge13 (.prod (PB a) (.prod (PB b) (PB c))) ⟨trivial, trivial, trivial⟩ π

local macro "noqhm_rser" d:ident : tactic => `(tactic| (
  unfold $d
  repeat (first | refine noQHM_nserBranch regLen_ge13 ?_ ?_ | exact noQHM_idxFlatArm _ _ _ _ _ |
    exact fun o => noQHM_wrConstSeq _ _ o)))

theorem noQHM_keyIndRSer (w : Nat) (π : List Bool := []) : NSerNoQHM (keyIndRSer w π) := by noqhm_rser keyIndRSer
theorem noQHM_authRSer (w : Nat) (π : List Bool := []) : NSerNoQHM (authRSer w π) := by noqhm_rser authRSer

private theorem noQHM_effSalt32Ser {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (hw6 : 6 ≤ w) (s : ℕ+) : NSerNoQHM (effSalt32Ser h13 hw6 s) := by
  have hCp : ∀ m o, NoQHM (cpOutK lenR m o) := fun m => by
    induction m with | zero => exact fun _ => noQHM_nil | succ _ ih => exact fun _ => noQHM_append (noQHM_of_all rfl) (ih _)
  have hWr : ∀ m o, NoQHM (wrZeroK lenR m o) := fun m => by
    induction m with | zero => exact fun _ => noQHM_nil | succ _ ih => exact fun o => noQHM_append (noQHM_wrConst lenR false o) (ih _)
  intro o; change NoQHM (effSaltCode lenR o); unfold effSaltCode effSaltInit effSaltBody
  refine noQHM_append
    (noQHM_cons rfl (noQHM_append (noQHM_iteC _ _ (fun _ => by noqhm_go) (fun _ => noQHM_of_all rfl)) (noQHM_of_all rfl)))
    (noQHM_loopC _ _ (fun _ => noQHM_append (noQHM_iteC _ _ (fun _ => noQHM_append (hCp 8 _) (noQHM_append (noQHM_of_all rfl) (noQHM_iteC _ _ (fun _ => noQHM_nil) (fun _ => noQHM_of_all rfl)))) (fun _ => hWr 8 _)) (noQHM_of_all rfl)))

@[expose] def QuerySerNoQHM {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w) : Prop :=
  ∀ g, NSerNoQHM (Sr.ser g)

theorem noQHM_pqAuthPrimQuerySer {w : Nat} (hw : 0 < w) : QuerySerNoQHM (pqAuthPrimQuerySer hw) :=
  fun g => by cases g <;> exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_flatSer regQ_ge_13 _ _ _)

theorem noQHM_pqAuthSigDdhQuerySer {w : Nat} (hw : 0 < w) : QuerySerNoQHM (pqAuthSigDdhQuerySer hw) := by
  rintro (t | (m | _))
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_pqAuthPrimQuerySer hw t)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_nserBase regQ_ge_13 _ _)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_flatSer regQ_ge_13 _ _ _)

theorem noQHM_pqPrfMkQuerySer {w : Nat} (hw6 : 6 ≤ w) : QuerySerNoQHM (pqPrfMkQuerySer hw6) := by
  rintro (t | s)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_pqAuthPrimQuerySer (by omega) t)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_effSalt32Ser regQ_ge_13 hw6 s)

theorem noQHM_pqPrfHmacQuerySer {w : Nat} (hw : 0 < w) : QuerySerNoQHM (pqPrfHmacQuerySer hw) := by
  rintro (t | _)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_pqAuthPrimQuerySer hw t)
  · exact noQHM_nserPrefixed regQ_ge_13 _ (noQHM_nserBase regQ_ge_13 _ _)

@[expose] def PhaseCodeNoQHM (pc : PhaseCode) : Prop := NoQHM pc.pre ∧ NoQHM pc.suf

section PhasePCNoQHM

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

private theorem noQHM_natPC_std {hw : 0 < w} {t u : Ty S} {L : Lay t} (hL : LayW w L)
    {S0 : NSerI w enc _ u []} (hS : NSerNoQHM S0) {p1 p2 : RAMProgram numRegs}
    (hp1 : NoQHM p1) (hp2 : NoQHM p2) {o : Nat} :
    NoQHM (ndesPhaseCode w enc hw L hL 0 ++ p1) ∧ NoQHM (p2 ++ natSerSuf S0 o) :=
  ⟨noQHM_append (noQHM_ndesPhaseCode w enc hw L hL 0) hp1,
   noQHM_append hp2 (noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode hS _ _))⟩

theorem noQHM_natInitPC (hw : 0 < w) (FB HB room xMax lB tD tS : Nat) {Xt At : Ty S}
    (LX : Lay Xt) (hLX : LayW w LX) {SA : NSerI w enc _ At []} (hSA : NSerNoQHM SA) (dst : Nat := 3) :
    PhaseCodeNoQHM (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) :=
  ⟨noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_ndesPhaseCode w enc hw LX hLX 1) (noQHM_of_all rfl)),
   noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode hSA _ _))⟩

variable (hw : 0 < w) (FB room xMax lB tD tS : Nat)

theorem noQHM_natHandlePC {Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ)
    {SR : NSerI w enc _ Rt []} (hSR : NSerNoQHM SR) (dst : Nat := 3) :
    PhaseCodeNoQHM (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) :=
  noQHM_natPC_std hLQ hSR (noQHM_of_all rfl) (noQHM_of_all rfl)

theorem noQHM_natFinishPC {Bt Ot : Ty S} (LB : Lay Bt) (hLB : LayW w LB)
    {SO : NSerI w enc _ Ot []} (hSO : NSerNoQHM SO) (dst : Nat := 3) :
    PhaseCodeNoQHM (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) :=
  noQHM_natPC_std hLB hSO (noQHM_of_all rfl) (noQHM_of_all rfl)

theorem noQHM_natCdPC {Bt Ct : Ty S} (LB : Lay Bt) (hLB : LayW w LB)
    {SC : NSerI w enc _ Ct []} (hSC : NSerNoQHM SC) (dst : Nat := 3) :
    PhaseCodeNoQHM (natCdPC hw FB room xMax lB tD tS LB hLB SC dst) :=
  noQHM_natPC_std hLB hSC (noQHM_of_all rfl) (noQHM_of_all rfl)

theorem noQHM_natResPC {Yt Rt : Ty S} (LY : Lay Yt) (hLY : LayW w LY)
    {SR : NSerI w enc _ Rt []} (hSR : NSerNoQHM SR) (dst : Nat := 3) :
    PhaseCodeNoQHM (natResPC hw FB room xMax lB tD tS LY hLY SR dst) :=
  noQHM_natPC_std hLY hSR (noQHM_of_all rfl) (noQHM_of_all rfl)

theorem noQHM_natFin2PC {Bt Yt Ot : Ty S} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY)
    {SO : NSerI w enc _ Ot []} (hSO : NSerNoQHM SO) (dst : Nat := 3) :
    PhaseCodeNoQHM (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) :=
  noQHM_natPC_std hLBY hSO (noQHM_of_all rfl) (noQHM_of_all rfl)

theorem noQHM_natPrePC {Qt Rt Ct : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ)
    {rSer : NSerI w enc _ Rt [true]} {chSer : NSerI w enc _ Ct [true]}
    (hr : NSerNoQHM rSer) (hc : NSerNoQHM chSer) (dst : Nat := 3) :
    PhaseCodeNoQHM (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) :=
  noQHM_natPC_std hLQ (noQHM_nserSum _ hr hc) (noQHM_of_all rfl) (noQHM_of_all rfl)

end PhasePCNoQHM

/-! ## §4. Exact `countQuery` / `countHalt` / `countMacro` for `compileComp` and `compilePhase` -/

private abbrev HasCounts {r : ℕ} (p : RAMProgram r) (q h : ℕ) : Prop :=
  countQuery p = q ∧ countHalt p = h ∧ countMacro p = 0

private theorem noQHM_unifSampCodeR {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Bs : Type} {f : Bs → S.Base} [∀ b : Bs, SampleableType (S.den (f b))]
    {w : Nat} {cost : Bs → Nat}
    (R : UnifSampRand.UnifBaseRand f w) (hI : I.smp = UnifSampRand.unifSamplersR cost R) :
    ∀ s, GenNoQHM ((unifSampCodeR R hI).gS s) := by
  have hWB : ∀ cs, NoQHM (wordsBlk cs) := fun cs => by
    induction cs with | nil => exact noQHM_nil | cons _ _ ih => exact noQHM_append (noQHM_of_all rfl) ih
  cases I; dsimp only at hI; subst hI; intro s _ _ _
  cases s with
  | bool => exact noQHM_of_all rfl
  | index k => cases k <;> exact noQHM_of_all rfl
  | base _ => dsimp only [unifSampCodeR, UnifSampRand.unifSampCodeROf, randBaseBlk]; noqhm_go; exact hWB _

private theorem counts_append {r : ℕ} {p₁ p₂ : RAMProgram r} {q₁ h₁ q₂ h₂ : ℕ}
    (hp₁ : HasCounts p₁ q₁ h₁) (hp₂ : HasCounts p₂ q₂ h₂) :
    HasCounts (p₁ ++ p₂) (q₁ + q₂) (h₁ + h₂) := by
  simp only [HasCounts, countQuery_append, countHalt_append, countMacro_append,
    hp₁.1, hp₁.2.1, hp₁.2.2, hp₂.1, hp₂.2.1, hp₂.2.2]; exact ⟨trivial, trivial, trivial⟩

private theorem counts_appR {r : ℕ} {p₁ p₂ : RAMProgram r} {q h : ℕ}
    (hp₁ : HasCounts p₁ q h) (hp₂ : NoQHM p₂) : HasCounts (p₁ ++ p₂) q h :=
  let hc := counts_append hp₁ hp₂; ⟨by omega, by omega, hc.2.2⟩

private theorem counts_appL {r : ℕ} {p₁ p₂ : RAMProgram r} {q h : ℕ}
    (hp₁ : NoQHM p₁) (hp₂ : HasCounts p₂ q h) : HasCounts (p₁ ++ p₂) q h :=
  let hc := counts_append hp₁ hp₂; ⟨by omega, by omega, hc.2.2⟩

local macro "counts_go" : tactic => `(tactic|
  repeat' (first | exact noQHM_of_all rfl | (apply counts_appR; swap; exact noQHM_of_all rfl) |
    (apply counts_appL; exact noQHM_of_all rfl) | apply counts_append))

private theorem compileComp_counts_asm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : Nat) (t : InlineTbl O) (ht : InlineTblNoQHM t)
    (sc : SampCode I) (hsc : ∀ s, GenNoQHM (sc.gS s)) (qc : QueryCode I)
    (hqc : ∀ g offs dst o, HasCounts (qc.gQ g offs dst o) 1 1) :
    ∀ {Γ : List (Ty S)} {u : Ty S} (cm : Comp O I Γ u) (offs : Slots) (dst o : Nat),
      HasCounts (compileComp w (inlineE t) (asmExtCodeC sc qc concreteCompMapCfmCode) cm offs dst o)
        (compQueries cm) (compQueries cm) := by
  intro Γ u cm; have hE := fun {Γ' u'} (e : Expr O Γ' u') => compileExpr_inlineE_noQHM w t ht e
  induction cm with
  | ret e => exact hE e
  | bind _ _ ihc ihk => exact fun _ _ _ => counts_appR (counts_append (ihc _ _ _) (ihk _ _ _)) (noQHM_of_all rfl)
  | ite b _ _ ihc ihd =>
      intro _ _ _; dsimp only [compileComp, compQueries, codeIte]
      rw [Nat.add_comm (compQueries _) (compQueries _)]
      exact counts_append (counts_appR (counts_appL (by noqhm_go; exact hE b _ _ _) (ihd _ _ _)) (noQHM_of_all rfl)) (ihc _ _ _)
  | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
      intro _ _ _; dsimp only [compileComp, compQueries, codeCaseOpt, codeCaseSum]; counts_go
      · exact counts_appL (by noqhm_go; exact hE e _ _ _) (ih1 _ _ _)
      · exact ih2 _ _ _
  | sample s e => exact fun _ _ _ => counts_appR (counts_appL (hE e _ _ _) (hsc s _ _ _)) (noQHM_of_all rfl)
  | query g e => exact fun _ _ _ => counts_appR (counts_appL (hE e _ _ _) (hqc g _ _ _)) (noQHM_of_all rfl)
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      intro _ _ _; dsimp only [compileComp, compQueries, codeIter, codeLoopM, asmExtCodeC,
        concreteCompMapCfmCode, codeMapM]
      counts_go; exact counts_appL (by noqhm_go; exact hE e _ _ _) (ih _ _ _)
  | consumeFirstM _ l _ mk ih =>
      intro _ _ _; dsimp only [compileComp, compQueries, asmExtCodeC, concreteCompMapCfmCode, codeConsumeFirstM]
      refine counts_appR (counts_appR ?_ (hE mk _ _ _)) (noQHM_of_all rfl)
      counts_go; exact counts_appL (by noqhm_go; exact hE l _ _ _) (ih _ _ _)
  | foldM _ l z _ ih =>
      intro _ _ _; dsimp only [compileComp, compQueries, codeFoldM]
      counts_go; exact counts_appL (by noqhm_go; exact hE l _ _ _; exact hE z _ _ _) (ih _ _ _)

private theorem compilePhase_counts_core {ιT : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {w : Nat} (hw : 0 < w) (t : InlineTbl pqAtomicOps)
    (ht : InlineTblNoQHM t) (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw)
    (qc : QueryCode (reSampI I f)) (hqc : ∀ g offs dst o, HasCounts (qc.gQ g offs dst o) 1 1)
    (pc : PhaseCode) (hpc : PhaseCodeNoQHM pc)
    {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ u) :
    HasCounts (compilePhase w (inlineE t)
      (asmExtCodeC (atomicSampCodeR w hw hI) qc concreteCompMapCfmCode) pc cm)
      (compQueries cm) (compQueries cm + 1) := by
  have hb := compileComp_counts_asm w t ht (atomicSampCodeR w hw hI) (noQHM_unifSampCodeR _ hI)
    qc hqc cm pc.offs pc.dst pc.pre.length
  have hh : HasCounts [RAMInstr.halt pc.ptr pc.len] 0 1 := ⟨rfl, rfl, rfl⟩
  have hr := counts_append (counts_appL hpc.1 hb) (counts_appL hpc.2 hh)
  exact ⟨hr.1.trans (Nat.add_zero _), hr.2.1, hr.2.2⟩

private theorem nativeQueryCode_counts {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (hw : 0 < w)
    (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr) (cap : Nat) :
    ∀ g offs dst o, HasCounts ((Sr.nativeQueryCode hw cap).gQ g offs dst o) 1 1 := fun g offs dst o => by
  dsimp only [PqIfaceQuerySer.nativeQueryCode, codeQueryN]
  have h2 : NoQHM (Sr.serCode g (o + 4)) := noQHM_nwSerCode (hSr g) Phase.regX (o + 4)
  have h5 : NoQHM (B.desCode w hw g (o + 4 + Sr.serLen g + 1 + 5 + 4)) := noQHM_nwCode _ (noQHM_ndes w sEnc hw _ _) _ _ _ _
  have h1 : NoQHM (QueryG.qSeg1 (offs.headD 0)) := noQHM_of_all rfl
  have h4 : NoQHM qSeg3N := noQHM_of_all rfl
  have h6 : NoQHM (Prims.storeSlot Phase.regX QueryG.regD dst) := noQHM_of_all rfl
  have h3 : HasCounts (PqQueryCodes.pqLenGuardBlk cap (o + 4 + Sr.serLen g + 1)) 0 1 := ⟨rfl, rfl, rfl⟩
  simp only [HasCounts, countQuery_append, countHalt_append, countMacro_append,
    h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2,
    h4.1, h4.2.1, h4.2.2, h5.1, h5.2.1, h5.2.2, h6.1, h6.2.1, h6.2.2]
  exact ⟨rfl, rfl, rfl⟩

section PhaseCounts

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}

theorem compilePhase_counts_pqEMF {w cap : Nat} (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (pc : PhaseCode) (hpc : PhaseCodeNoQHM pc)
    {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ u) :
    let p := compilePhase w (pqEMF w) (pqECNatReSamp w hw f hI Sr cap) pc cm
    countQuery p = compQueries cm ∧ countHalt p = compQueries cm + 1 ∧ countMacro p = 0 :=
  compilePhase_counts_core hw (pqMFTbl w) (noQHM_pqMFTbl w) f hI
    ((querySerReSamp Sr f).nativeQueryCode hw cap)
    (nativeQueryCode_counts hw (querySerReSamp Sr f) hSr cap) pc hpc cm

theorem compilePhase_counts_pqEMF_G {w : Nat} (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (capG : (reSampI I f).Tag → Nat) (pc : PhaseCode) (hpc : PhaseCodeNoQHM pc)
    {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ u) :
    let p := compilePhase w (pqEMF w) (pqECNatReSampG w hw f hI Sr capG) pc cm
    countQuery p = compQueries cm ∧ countHalt p = compQueries cm + 1 ∧ countMacro p = 0 :=
  compilePhase_counts_core hw (pqMFTbl w) (noQHM_pqMFTbl w) f hI
    (nativeQueryCodeG (querySerReSamp Sr f) hw capG)
    (fun g => nativeQueryCode_counts hw (querySerReSamp Sr f) hSr (capG g) g) pc hpc cm

theorem compilePhase_counts_pqAuthEMF_G {w : Nat} (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (capG : (reSampI I f).Tag → Nat) (pc : PhaseCode) (hpc : PhaseCodeNoQHM pc)
    {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ u) :
    let p := compilePhase w (pqAuthEMF w) (pqECNatReSampG w hw f hI Sr capG) pc cm
    countQuery p = compQueries cm ∧ countHalt p = compQueries cm + 1 ∧ countMacro p = 0 :=
  compilePhase_counts_core hw (pqAuthMFTbl w) (noQHM_pqAuthMFTbl w) f hI
    (nativeQueryCodeG (querySerReSamp Sr f) hw capG)
    (fun g => nativeQueryCode_counts hw (querySerReSamp Sr f) hSr (capG g) g) pc hpc cm

end PhaseCounts

end Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
