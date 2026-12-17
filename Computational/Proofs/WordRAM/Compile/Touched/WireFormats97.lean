/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.ExprComp -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.EncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrStateSplitOKT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.NativePhase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps97 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps -- proof-setup: allow-public-import

/-! # `97 / 97` Macro-Free Pure-Op & Session SPQR `ExtOKOnT` Closers (`WireFormats97`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.WireFormats97

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface AtomicPureOp atomicSig atomicPureOps
  atomicSessionOps)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open Interface (AnsPred wireSpec)
open CodeSizeDepth (ExprOps CompOps)
open ExprCompile (ExtCode compileExpr exprLen exprReq exprExtra)
open CompCompile (ExtCodeC CompXB compileComp compLen compReq)
open CompCompileOn (QueriesIn)
open InlineOps (InlineTbl)
open InlineBlobEq (inlineE)
open CompMFTable (compMFTbl compEMF compMFOpB compMFOpB_covers)
open InlineSpqrStateSplit (atomicSpqrStateSplitTbl atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open MacroWord.Ser (sEnc)
open Native.PqLay (aEnc)
open Native.SessQuerySer (sEnc_eq_aEnc)
open Form1.Composition.PureifyOps (IsInlOp exprUnInl_eval exprUnInl_cost exprOps_exprUnInl)
open Form1.Composition.PureifyOps97 (compExtraPureTbl97)
open Session.FsExtCode (ExtCode.sumInl compileExpr_sumInl_eq exprLen_sumInl_eq exprReq_sumInl_eq
  exprExtra_sumInl_eq exprFitsW_exprUnInl exprOps_isInlOp_of_sumElim)
open Session.SpkExtCode (sessLiftExtCode sessPureExtCode sessLiftOpPred)
open Session.OuterDFSimRedOps (pureOkOpB sessSpqrExtCode)
open Touched.Basic (GenOKT InlineTbl.OKT InlineTbl.orElse_OKT ExtOKOnT)
open Touched.RunOrHalt (CompOKGHT_ret GenOKCHT ExtOKCHaltOn)
open Touched.CompLoops (genCHT_bind)
open Inline.MFTables (extOKOnT_mono_pred compMFTbl_OKT)
open Inline.EncodeSessionRecord (atomicEncodeSessionRecordTbl_OKT)
open Inline.SpqrStateSplitOKT (atomicSpqrStateSplitTbl_OKT)
open ExprComp (inlineE_extOKOnT compileExpr_okOnT compEMF_extOKOnT_opB_closed)

theorem compExtraPureTbl97_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (compExtraPureTbl97 ℓ Pt w) :=
  InlineTbl.orElse_OKT (atomicSpqrStateSplitTbl_OKT ℓ Pt w B hw)
    (atomicEncodeSessionRecordTbl_OKT ℓ Pt w B hw)

theorem compileExpr_sumInl_genOKT {S : Sig} {O₁ O₂ : Ops S} {P₁ : O₁.Op → Prop}
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    (E₁ : ExtCode O₁)
    (hExpr₁ : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e₁ : Expr O₁ Γ' t'), ExprOps P₁ e₁ →
      GenOKT w M enc B (compileExpr w E₁ e₁) (exprLen E₁ e₁) (exprReq E₁ e₁) (exprExtra E₁ e₁) e₁)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr (Ops.sum O₁ O₂) Γ t)
    (he : ExprOps (Sum.elim P₁ (fun _ => False)) e) :
    GenOKT w M enc B (compileExpr w (ExtCode.sumInl O₂ E₁) e)
      (exprLen (ExtCode.sumInl O₂ E₁) e) (exprReq (ExtCode.sumInl O₂ E₁) e)
      (exprExtra (ExtCode.sumInl O₂ E₁) e) e := by
  have hinl : ExprOps IsInlOp e := exprOps_isInlOp_of_sumElim e he
  obtain ⟨hl, time, hb, hok⟩ := hExpr₁ _ (exprOps_exprUnInl e hinl he)
  rw [compileExpr_sumInl_eq w E₁ e hinl, exprLen_sumInl_eq E₁ e hinl, exprReq_sumInl_eq E₁ e hinl]
  refine ⟨hl, time, fun ρ => by rw [exprExtra_sumInl_eq E₁ e hinl ρ, ← exprUnInl_cost e hinl]; exact hb ρ,
    fun p offs dst room o hr hblk => ?_⟩
  obtain ⟨hok₁, htch₁⟩ := hok p offs dst room o hr hblk
  exact ⟨fun ρ hb' ι spec _ _ =>
      let ⟨g, hg⟩ := hok₁ ρ hb' (spec := spec)
      ⟨g, hg.mono (fun c ⟨hpc, hfp, hfw⟩ => ⟨hpc, hfp, (exprFitsW_exprUnInl e hinl ρ).2 hfw⟩)
        (fun _ _ _ hp => by rwa [exprUnInl_eval e hinl ρ] at hp) le_rfl⟩,
    fun ρ hb' ι spec _ _ => (htch₁ ρ hb' (spec := spec)).mono
      (fun _ _ ⟨hfp, hfw⟩ => ⟨hfp, (exprFitsW_exprUnInl e hinl ρ).2 hfw⟩) (fun _ _ _ => le_rfl)⟩

section SessVars
variable {ℓ : Nat} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ATy" => Ty (atomicSig ℓ Pt)
local notation "SessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SessLift" => sessLiftExtCode ℓ Pt C K Dh encPt encT decT lam
local notation "SessPure" => sessPureExtCode ℓ Pt C K Dh encPt encT decT lam
local notation "SessSpqr" => sessSpqrExtCode C K Dh encPt encT decT lam

private theorem compileExpr_sessLiftExtCode_genOKT {P₀ : AtomicPureOp → Prop} {w B : Nat}
    {M : RAMMacros} {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    (E₀ : ExtCode (atomicPureOps ℓ Pt))
    (hExpr₀ : ∀ {Γ' : List ATy} {t' : ATy} (e₀ : Expr (atomicPureOps ℓ Pt) Γ' t'), ExprOps P₀ e₀ →
      GenOKT w M enc B (compileExpr w E₀ e₀) (exprLen E₀ e₀) (exprReq E₀ e₀) (exprExtra E₀ e₀) e₀)
    {Γ : List ATy} {t : ATy} (e : Expr SessOps Γ t) (he : ExprOps (sessLiftOpPred P₀) e) :
    GenOKT w M enc B (compileExpr w (SessLift E₀) e) (exprLen (SessLift E₀) e)
      (exprReq (SessLift E₀) e) (exprExtra (SessLift E₀) e) e :=
  compileExpr_sumInl_genOKT _ (fun _ h3 => compileExpr_sumInl_genOKT _
    (fun _ h2 => compileExpr_sumInl_genOKT _
      (fun _ h1 => compileExpr_sumInl_genOKT E₀ hExpr₀ _ h1) _ h2) _ h3) e he

section SessBCVars
variable [BitCodec Pt]

theorem compileExpr_sessPureExtCode_okT {w B : Nat} {M : RAMMacros} (hw64 : 64 ≤ w) (hB : 28 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B) {Γ : List ATy} {t : ATy} (e : Expr SessOps Γ t)
    (he : ExprOps (sessLiftOpPred (fun o => compMFOpB o = true)) e) :
    GenOKT w M (aEnc ℓ Pt) B (compileExpr w (SessPure w) e) (exprLen (SessPure w) e)
      (exprReq (SessPure w) e) (exprExtra (SessPure w) e) e := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compileExpr_sessLiftExtCode_genOKT (compEMF ℓ Pt w)
    (fun e₀ he₀ => compileExpr_okOnT _ (compEMF_extOKOnT_opB_closed ℓ Pt w B hw64 hB M) hB hw e₀ he₀) e he

theorem compileExpr_sessSpqrExtCode_okT {w B : Nat} {M : RAMMacros} (hw64 : 64 ≤ w) (hB : 28 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B) (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOKT : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : extraTbl.Covers .spqrStateSplit) {Γ : List ATy} {t : ATy} (e : Expr SessOps Γ t)
    (he : ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e) :
    GenOKT w M (aEnc ℓ Pt) B (compileExpr w (SessSpqr w extraTbl) e) (exprLen (SessSpqr w extraTbl) e)
      (exprReq (SessSpqr w extraTbl) e) (exprExtra (SessSpqr w extraTbl) e) e := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  have hEMF : ExtOKOnT (fun o => pureOkOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B
      (inlineE ((compMFTbl ℓ Pt w).orElse extraTbl)) :=
    extOKOnT_mono_pred
      (inlineE_extOKOnT _ (InlineTbl.orElse_OKT (compMFTbl_OKT ℓ Pt w B hw64) hOKT) hB)
      fun o hp => by
        by_cases hs : o = .spqrStateSplit
        · subst hs; exact InlineTbl.orElse_covers (Or.inr hCov)
        · exact InlineTbl.orElse_covers (Or.inl (compMFOpB_covers ℓ Pt w hw64 o
            (by cases o <;> first | exact absurd rfl hs | exact hp)))
  exact compileExpr_sessLiftExtCode_genOKT _
    (fun e₀ he₀ => compileExpr_okOnT _ hEMF hB hw e₀ he₀) e he

theorem sessSpqrExtCode_extOKOnT {w B : Nat} {M : RAMMacros} (hw64 : 64 ≤ w) (hB : 28 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B) {Γ : List ATy} {t : ATy} (e : Expr SessOps Γ t)
    (he : ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e) :
    GenOKT w M (aEnc ℓ Pt) B
      (compileExpr w (SessSpqr w (atomicSpqrStateSplitTbl ℓ Pt w)) e)
      (exprLen (SessSpqr w (atomicSpqrStateSplitTbl ℓ Pt w)) e)
      (exprReq (SessSpqr w (atomicSpqrStateSplitTbl ℓ Pt w)) e)
      (exprExtra (SessSpqr w (atomicSpqrStateSplitTbl ℓ Pt w)) e) e :=
  compileExpr_sessSpqrExtCode_okT hw64 hB hw _ (atomicSpqrStateSplitTbl_OKT ℓ Pt w B hw64)
    (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w) e he

end SessBCVars
end SessVars

theorem compileComp_of_exprGenHT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} {Uq : I.Tag → Prop} (E : ExtCode O) (EC : ExtCodeC O I)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps Uo e →
      GenOKT w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hEC : ExtOKCHaltOn P Uq w M enc A B E EC) (hB : 28 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E EC cm X) (hO : CompOps Uo cm) (hQ : QueriesIn Uq cm) :
    GenOKCHT P w M enc A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm := by
  revert hO hQ
  induction hX with
  | ret e X h =>
    intro hO _; obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    exact ⟨hl, time, fun ρ => by
      have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega,
      fun p offs dst room o hr hblk => CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
  | bind c k _ _ _ _ _ h ihc ihk =>
    exact fun hO hQ => genCHT_bind P c k (ihc hO.1 hQ.1) (ihk hO.2 hQ.2) h (by omega)
  | ite b c d _ _ _ _ _ h ihc ihd =>
    exact fun hO hQ =>
      (hEC.ite_ok b c d _ _ _ _ _ _ _ _ _ _ _ _ (hExpr b hO.1) (ihc hO.2.1 hQ.1) (ihd hO.2.2 hQ.2)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    exact fun hO hQ =>
      (hEC.caseOpt_ok e n s _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1) (ihn hO.2.1 hQ.1) (ihs hO.2.2 hQ.2)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    exact fun hO hQ =>
      (hEC.caseSum_ok e l r _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1) (ihl hO.2.1 hQ.1) (ihr hO.2.2 hQ.2)).mono_X h
  | sample s e _ h => exact fun hO _ => (hEC.sample_ok s e _ _ _ _ (hExpr e hO)).mono_X h
  | query g e _ h => exact fun hO hQ => (hEC.query_ok g e _ _ _ _ hQ (hExpr e hO)).mono_X h
  | iter n e body _ Y _ _ hY h ihb =>
    exact fun hO hQ => (hEC.iter_ok n e body _ _ _ _ _ _ _ _ Y (hExpr e hO.1) (ihb hO.2 hQ) hY).mono_X h
  | findM K l p _ _ _ h ihp =>
    exact fun hO hQ => (hEC.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hQ)).mono_X h
  | anyM K l p _ _ _ h ihp =>
    exact fun hO hQ => (hEC.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hQ)).mono_X h
  | mapM K l f _ _ _ h ihf =>
    exact fun hO hQ => (hEC.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hQ)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
    exact fun hO hQ =>
      (hEC.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2.1 hQ) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
    exact fun hO hQ =>
      (hEC.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2 hQ) hY).mono_X h

section SessCompVars
variable {ℓ : Nat} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

local notation "ATy" => Ty (atomicSig ℓ Pt)
local notation "SessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SessPure" => sessPureExtCode ℓ Pt C K Dh encPt encT decT lam
local notation "SessSpqr" => sessSpqrExtCode C K Dh encPt encT decT lam

theorem compileComp_sessPureExtCode_okHT (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {A : AnsPred I} {Uq : I.Tag → Prop} (EC : ExtCodeC SessOps I)
    (hEC : ExtOKCHaltOn P Uq w M (aEnc ℓ Pt) A B (SessPure w) EC)
    (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List ATy} {t : ATy} {cm : Comp SessOps I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A (SessPure w) EC cm X)
    (hO : CompOps (sessLiftOpPred (fun o => compMFOpB o = true)) cm) (hQ : QueriesIn Uq cm) :
    GenOKCHT P w M (aEnc ℓ Pt) A B (compileComp w (SessPure w) EC cm)
      (compLen (SessPure w) EC cm) (compReq (SessPure w) EC cm) X cm :=
  compileComp_of_exprGenHT P _ EC (fun e he => compileExpr_sessPureExtCode_okT hw64 hB hw e he)
    hEC hB hX hO hQ

theorem compileComp_sessSpqrExtCode_okHT (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {A : AnsPred I} {Uq : I.Tag → Prop}
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hOKT : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : extraTbl.Covers .spqrStateSplit) (EC : ExtCodeC SessOps I)
    (hEC : ExtOKCHaltOn P Uq w M (aEnc ℓ Pt) A B (SessSpqr w extraTbl) EC)
    (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List ATy} {t : ATy} {cm : Comp SessOps I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A (SessSpqr w extraTbl) EC cm X)
    (hO : CompOps (sessLiftOpPred (fun o => pureOkOpB o = true)) cm) (hQ : QueriesIn Uq cm) :
    GenOKCHT P w M (aEnc ℓ Pt) A B (compileComp w (SessSpqr w extraTbl) EC cm)
      (compLen (SessSpqr w extraTbl) EC cm) (compReq (SessSpqr w extraTbl) EC cm) X cm :=
  compileComp_of_exprGenHT P _ EC
    (fun e he => compileExpr_sessSpqrExtCode_okT hw64 hB hw extraTbl hOKT hCov e he) hEC hB hX hO hQ

end SessCompVars

end Computational.Proofs.WordRAM.Compile.Touched.WireFormats97
