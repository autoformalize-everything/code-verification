/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.NatInvAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.ExprComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Samplers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec  -- proof-setup: allow-public-import
import ProofLib.Solvers
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe

/-!
# Canonical PQXDH `NatInvAt` Headroom & `< canonSpace` Touched Closers (`PqCanonTouchedAt`, TCH)

Untrusted proof module (`Computational/Proofs/WordRAM/Form1/Pqxdh/`):
1. Query-conditioned `supportWhere` transfer & decoupled `PhaseOKG` from `GenOKCF` (§1);
2. Argument-relativized halt-aware `Comp` compiler & closed `RedGenOK{1,2}HT` bundles (§2);
3. Universal ceiling `pqCanonHm`, `NatWidthAt`, `4×` overhead slack, & per-kind headroom (§3);
4. One-shot `PhaseOKG ∧ (∀ a ∈ c.touched, a < B)` closers for `natRC` / `natRC2` phases (§4);
5. Concrete `Setup` / `QueryBudget` witnesses (`pqCanonWitnessSetup`, `pqCanonWitnessBudgetB`) (§5).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec RAMCfg RAMMacros RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt WireCodec ramRunPhase ramTime supportAnsAt
  wordsFor)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32 authMaxWireLen)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqPrfHmacIface pqPrfMkIface)
open _root_.SignalPqxdh.Security (authKindCounts stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty pqAtomicOps pqAtomicSig)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline ValFitsW
  exprFitsW gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Prims (loadSlot)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head Mid pre_of_mid)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyK fits_bind)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK fits_mono regLen)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG GuardedQueriesWithin PhaseOKG
  WireQueriesWithin desSerOKG_of_desSerOK run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.QueryG (aEnc envHead envHead_cons qEnc qSeg1)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN qSeg3N)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (RedOps2 redOps2B redOps2_of_redOps2B)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay ndesSlopeTD ndesSlopeTD_mono)
open Computational.Proofs.WordRAM.Native.SerI (NSerI serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthPrimAnsBridge
  pqPrfHmacAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer
  pqPrfHmacQuerySer pqPrfMkQuerySer)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natCdPC natFin2PC natFinishPC natHandlePC
  natInitPC natPrePC natResPC)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt natDesSerOKG_cd_at
  natDesSerOKG_fin2_at natDesSerOKG_fin_at natDesSerOKG_post_at natDesSerOKG_pre_at
  natDesSerOKG_res_at natDesSerOKG_step_at natDesSerOK_init_at)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_pure)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (GenOKCF costAtS costAtS_le_cost
  eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primPrfHmac_domain
  lawful_primPrfMsgKeys_domain lawful_prim_domain)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag CanonPrfHmacTag
  CanonPrfMkArg CanonWidths PrimOKCOn QueriesArgIn RedQueriesArgIn RedQueriesArgIn2
  ansBridgeReSamp canonAuthPrimC canonAuthPrimR canonAuthPrimR2 canonAuthPrimR2_queriesIn
  canonAuthPrimR_queriesIn canonPrfHmacR canonPrfHmacR_queriesIn canonPrfMkR
  canonPrfMkR_queriesArgIn decode_encode_of_retract pqAuthPrimW_ofQ_toQ pqAuthPrimWireSecW
  pqPrfHmacW_ofQ_toQ pqPrfHmacWireSecW pqPrfMkW_ofQ_toQ pqPrfMkWireSecW queriesArgIn_reSampC
  querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrAH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2
  redOps2B_canonAuthPrimR2 redOps2B_pqPrimToAuthR2 redOps2B_reSampR2 redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2
  redOps2B_canonAuthPrimR2_pqAuthMFOpB redOpsB_canonAuthPrimR_pqAuthMFOpB
  redOpsB_canonPrfHmacR_pqAuthMFOpB redOpsB_canonPrfMkR_pqAuthMFOpB shcrAH_pqAuthMFOpB
  shcrKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_le
  auPrfHmacCapG auPrfHmacCapG_le auPrfMkCapG auPrfMkCapG_le nativeAnsAG nativeQueryCodeG
  pqECNatAuthPrimG pqECNatPrfHmacG pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide UnboundedSide
  authNIO keyIndNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums authNIO_ge_n
  canonAuPrimC_cost_le canonAuthNatFuels stepCostBudgetRAM_decomp_full stepCostBudgetRAM_floor
  stepCostBudgetSplitRAM_decomp stepCostBudgetSplitRAM_decomp_offOn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthSplitNums canonAuthSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (ExtOKOnT GenOKT)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  CompOKGHT_ret ExtOKCAtHT GenOKCFHT GenOKCHT blockExitsHaltTouchedWhere_seq
  blockHaltTouchedWhere_seq simple_blockExitsHaltTouchedWhere)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (CompMapCfmOKHT SampCodeOKHT
  asmExtOKCAtHT concreteCompMapCfmCode_okHT copyFin_instrsTouchedBelow copyFin_isSimpleAll
  genCFHT_bind genCHT_bind genCHT_caseOpt genCHT_caseSum genCHT_foldM genCHT_ite genCHT_iter
  genCHT_sample)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Computational.Proofs.WordRAM.Compile.Touched.Queries (AGuardTagHT PqIfaceQuerySerT
  PrimOKCOnHT QueryCodeOKArgOnHT codeQueryN_haltTouched_at_suf pqAuthPrimQuerySer_t
  pqBridge_desFOKNT_of_fits pqBridge_lenGuard_aGuardTagHT pqPrfHmacQuerySer_t pqPrfMkQuerySer_t
  pqQuerySer_serFOKT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (compileExpr_okOnT genCHT_anyM
  genCHT_findM pqAuthEMF_extOKOnT_opB_closed pqEMF_extOKOnT_opB_closed)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT)
open Computational.Proofs.WordRAM.Compile.Touched.NatInvAt (natCdPC_touched_where_at
  natFin2PC_touched_where_at natFinishPC_touched_where_at natHandlePC_touched_where_at
  natInitPC_touched_where_at natPrePC_touched_where_at natResPC_touched_where_at)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAuth1KeyKindProgH)

/-! ## 1. Query-Conditioned `supportWhere` Transfer & Decoupled `PhaseOKG` -/

section SupportAnsBridge

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Canonical answer predicate on `wireSpec I` induced by `Ans : AnsPred I`. -/
@[expose] def wireAnsPred (Ans : AnsPred I) :
    ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop :=
  fun q y => Ans q.1 q.2 y

/-- Core guarded-query support transfer from `P` to `wireAnsPred Ans`. -/
theorem supportWhere_sub_ans_of_guardedQueriesWithin (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → ℕ)
    {α : Type} {oa : OracleComp (unifSpec + wireSpec I) α} {rem : ℕ}
    (hW : GuardedQueriesWithin I Ans Q_dom wt rem oa)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y) :
    supportWhere P oa ⊆ supportWhere (wireAnsPred Ans) oa := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp [supportWhere_pure]
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩
    · unfold GuardedQueriesWithin at hW
      rw [run_simulateQ_ansGuard_inl] at hW
      simp only [WireQueriesWithin, construct_query_bind] at hW
      exact Set.iUnion_mono fun v => ih v (hW v)
    · unfold GuardedQueriesWithin at hW
      rw [run_simulateQ_ansGuard_inr] at hW
      simp only [WireQueriesWithin, construct_query_bind] at hW
      obtain ⟨-, hqx, hcont⟩ := hW
      change (⋃ (y : (wireSpec I).Range ⟨g, x⟩) (_ : P ⟨g, x⟩ y), supportWhere P (mx y)) ⊆
        ⋃ (y : (wireSpec I).Range ⟨g, x⟩) (_ : wireAnsPred Ans ⟨g, x⟩ y),
          supportWhere (wireAnsPred Ans) (mx y)
      intro z hz
      simp only [Set.mem_iUnion, exists_prop] at hz ⊢
      obtain ⟨y, hyP, hzy⟩ := hz
      have hAy : Ans g x y := hPA g x y hqx hyP
      have hWy : GuardedQueriesWithin I Ans Q_dom wt (rem - wt g) (mx y) := by
        have hc := hcont y; simp only [hAy, ↓reduceIte] at hc; exact hc
      exact ⟨y, hAy, ih y hWy hzy⟩

section PhaseBridge

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- `WireIso` `supportAnsAt` pullback to `supportWhere (wireAnsPred Ans)`. -/
theorem supportAnsAt_wireIso_sub_ans_of_phaseOKG {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (_h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hSA : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), ShortAnsAt W ansW (e.toQ ⟨g, x⟩) a' →
      Ans g x (e.ansBack ⟨g, x⟩ a')) :
    supportAnsAt (spec := W) ansW (ramRunPhase (spec := W) w M p fuel snap bs) ⊆
      supportWhere (wireAnsPred Ans) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) := by
  intro o ho
  rw [supportAnsAt_eq_supportWhere, ramRunPhase_transport e w M p fuel snap bs] at ho
  exact supportWhere_wireIso_subset e (wireAnsPred Ans) (ShortAnsAt W ansW)
    (fun ⟨g, x⟩ a' ha' => hSA g x a' ha') _ ho

/-- Decoupled `PhaseOKG` from `GenOKCF` and `DesSerOKG` at arbitrary `(tB, fuel)`. -/
theorem phaseOKG_of_genOKCF {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {g : Gen}
    {lB req tB fuel : ℕ} {F : Env Γ → ℕ} (hg : GenOKCF w M enc A g lB req F cm) (pc : PhaseCode)
    (hreq : req ≤ pc.room) (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (htB : F ρ ≤ tB) (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hds : DesSerOKG I w M enc A pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs
      cm ρ m Rel)
    (hfits : compFitsW w enc A cm ρ) :
    PhaseOKG w M enc A (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs cm ρ m Rel := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  have hblk : BlockAt (phaseProg pc (g pc.offs pc.dst pc.pre.length)) pc.pre.length
      (g pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  have hok := ok _ pc.offs pc.dst pc.room pc.pre.length hreq hblk
  have ht : time ρ ≤ tB := (htb ρ).trans htB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  refine ⟨c0, pc.pre.length, lB, pc.suf.length, tP, tS, hw, gP, gS, pc.offs, pc.dst, pc.room, time,
    hb, PreS, pc.ptr, pc.len, hload, hP, FramePre.mono_head hpre ht, hfits, hok, hS, ?_,
    by bound_solve, fun v c' hpc hD hv => hsuf (time ρ) ht v c' hpc hD hv⟩
  simp only [phaseProg, List.append_assoc]
  rw [List.getElem?_append_right (by bound_solve), List.getElem?_append_right (by bound_solve),
    List.getElem?_append_right (by bound_solve)]
  simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0
    by omega]

end PhaseBridge

end SupportAnsBridge

/-! ## 2. Argument-Relativized Halt-Aware Compiler & Closed PQXDH `RedGenOK{1,2}HT` -/

section ArgOnCompilerHT

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

private theorem primOKCOnHT_toPrimOKCOn
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {d u : Ty S} {Qx : d.denote → Prop} {w : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {g : Gen} {len req : ℕ}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y : d.denote → ℕ}
    (h : PrimOKCOnHT P Qx w M enc A g len req cmP Y) :
    PrimOKCOn Qx w M enc A g len req cmP Y :=
  ⟨h.1, fun Δ =>
    let ⟨time, hb, ok⟩ := h.2 Δ
    ⟨time, hb, fun p offs dst room o hr hblk x hx ρ hb0 =>
      (ok p offs dst room o hr hblk x hx ρ hb0).1⟩⟩

private theorem genCHT_primOn
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {d u : Ty S} {Qx : d.denote → Prop} (e : Expr O Γ d)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (cm : Comp O I Γ u) {gE gP : Gen}
    {lE rE lP rP : ℕ} {XE X : Env Γ → ℕ} {Y : d.denote → ℕ}
    (hE : GenOKT w M enc B gE lE rE XE e) (hP : PrimOKCOnHT P Qx w M enc A gP lP rP cmP Y)
    (hQ : ∀ ρ, Qx (e.eval ρ))
    (hW : ∀ ρ, wireEval (Comp.bind (Comp.ret e) (cmP Γ)) ρ = wireEval cm ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm ρ →
      compFitsW w enc A (Comp.bind (Comp.ret e) (cmP Γ)) ρ)
    (hX : ∀ ρ, B * e.cost + XE ρ + Y (e.eval ρ) + 6 ≤ B * cm.cost + X ρ) :
    GenOKCHT P w M enc A B (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2))) X cm := by
  refine GenOKCHT.of_genOKC
    (CanonComp.genC_primOn e cmP cm hE.toGenOK (primOKCOnHT_toPrimOKCOn hP) hQ hW hfit hX) ?_
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlP, hPΓ⟩ := hP
  obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  refine ⟨fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6, fun ρ => ?_, ?_⟩
  · have := hbE ρ; have := hbP (e.eval ρ) ρ; have := hX ρ
    show tE ρ + tP (.cons (e.eval ρ) ρ) + 6 ≤ B * cm.cost + X ρ; bound_solve
  intro p offs dst room o hr hblk ρ hb
  simp only [codePrim] at hblk
  have hE' := hblk.left.left
  have hP' := blockAt_cast (o + lE) hblk.left.right (by rw [hlE])
  have hfin := blockAt_cast (o + lE + lP) hblk.right
    (by simp only [List.length_append, hlE, hlP]; omega)
  have hRetHT := CompOKGHT_ret (I := I) (A := A) P e
    (okE p offs (dst + 1) (room - 1) o (by omega) hE')
  obtain ⟨Fc, -, hJc⟩ := hRetHT.1 ρ hb
  obtain ⟨⟨Fk0, -, hJk⟩, hTchP⟩ := okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lE)
    (by omega) hP' (e.eval ρ) (hQ ρ) ρ hb
  have hFinEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p ((o + lE) + lP) 6
      (fun c₂ => c₂.data.regs regFp + (dst + 2) < c₂.data.regs regHp + 6)
      (fun c₂ => c₂.data.regs regHp + 6) := by
    have hblkF : BlockAt p ((o + lE) + lP) (copyFin (dst + 2) dst) := by
      simpa [Nat.add_assoc] using hfin
    simpa [copyFin_length] using
      simple_blockExitsHaltTouchedWhere (P := P) (copyFin (dst + 2) dst) hblkF
        (copyFin_isSimpleAll _ _)
        (fun c₂ _ hlt => copyFin_instrsTouchedBelow (dst + 2) dst hlt (by omega))
  have hPF : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + lE) (lP + 6)
      (fun c₁ => FramePre w enc (.cons (e.eval ρ) ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2)
        (tP (.cons (e.eval ρ) ρ)) c₁ ∧ compFitsW w enc A (cmP Γ) (.cons (e.eval ρ) ρ))
      (fun c₁ => c₁.data.regs regHp + (tP (.cons (e.eval ρ) ρ) + 6)) :=
    blockExitsHaltTouchedWhere_seq hJk.toBlockSpec hTchP hFinEx (fun _ _ h => h)
      (fun _ _ _ => by omega)
      (fun c₁ c₂ _ ⟨hPk, _⟩ _ _ ⟨_, _, hdk, _⟩ => by
        have := hdk.1; have := hdk.2.1; have := hdk.2.2.1
        have := hPk.2.2.2.1; have := hPk.2.2.2.2.1
        exact ⟨by omega, by omega⟩)
  have hLift : ∀ c₀, FramePre w enc ρ offs hb dst room (tE ρ + tP (.cons (e.eval ρ) ρ) + 6) c₀ ∧
      compFitsW w enc A cm ρ →
      FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c₀ ∧
        compFitsW w enc A (Comp.ret e) ρ := fun c₀ h =>
    ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
      (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (fits_bind.1 (hfit ρ h.1.2.2.2.2.2.2 h.2)).1⟩
  have hAll := blockHaltTouchedWhere_seq
    (PreA := fun c₀ => FramePre w enc ρ offs hb dst room (tE ρ + tP (.cons (e.eval ρ) ρ) + 6) c₀ ∧
      compFitsW w enc A cm ρ)
    (B := fun c₀ => c₀.data.regs regHp + (tE ρ + tP (.cons (e.eval ρ) ρ) + 6))
    hJc.toBlockSpec
    ((hRetHT.2 ρ hb).mono (fun c₀ _ h => hLift c₀ h) (fun _ _ _ => le_rfl))
    hPF (fun c₀ _ h => hLift c₀ h) (fun _ _ _ => by omega)
    (fun c₀ c₁ _ ⟨hP₀, hfit₀⟩ _ _ ⟨a, _, hdc, hga⟩ => by
      have hfb := hfit ρ hP₀.2.2.2.2.2.2 hfit₀
      obtain rfl := eq_of_mem_gsupp_ret hga
      have hv := (fits_bind.1 hfb).2 (e.eval ρ) hga
      have hP₁ := bind_keyK (tB := tP (.cons (e.eval ρ) ρ)) (by omega) (by omega) hP₀ hdc hv.1
      have := hdc.2.2.1
      exact ⟨⟨hP₁, hv.2⟩, by omega⟩)
  simpa [Nat.add_assoc] using hAll

private theorem genCHT_queryAtOn
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} (g : I.Tag) {Qx : (I.dom g).denote → Prop}
    (e : Expr O Γ (I.dom g)) {ge : Gen} {le re : ℕ} {Xe : Env Γ → ℕ} {gQ : Gen} {lQ rQ : ℕ}
    {XQ : (I.dom g).denote → ℕ}
    (hP : PrimOKCOnHT (O := O) P Qx w M enc A gQ lQ rQ (fun _ => Comp.query g (.var .zero))
      (fun x => B * I.qCost g + XQ x))
    (hQ : ∀ ρ, Qx (e.eval ρ)) (hE : GenOKT w M enc B ge le re Xe e) :
    GenOKCHT P w M enc A B (codePrim ge le gQ) (le + lQ + 6) (max 3 (max (re + 1) (rQ + 2)))
      (fun ρ => Xe ρ + (XQ (e.eval ρ) + 6)) (Comp.query g e) := by
  refine genCHT_primOn P e (fun _ => Comp.query g (.var .zero)) (Comp.query g e) hE hP hQ
    (fun _ => rfl) ?_ (fun _ => by simp only [Comp.cost, Nat.mul_add]; omega)
  intro ρ he ⟨hx, hs⟩
  refine ⟨hx, fun x hxs => ?_⟩
  obtain rfl := eq_of_mem_gsupp_ret hxs
  exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩

private theorem asmCompileComp_ok_ops_argOnHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (hE : ExtOKOnT Uo w M enc B E)
    (hsc : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKArgOnHT (O := O) P w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) P w M enc A B mc)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hU : QueriesArgIn U cm) (hO : CompOps Uo cm) :
    GenOKCHT P w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okOnT (M := M) (enc := enc) E hE hB hw e he
  revert hU hO
  induction hX with
  | ret e X h =>
    intro _ hO
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k _ _ _ _ _ h ihc ihk =>
    intro hU hO; exact genCHT_bind P c k (ihc hU.1 hO.1) (ihk hU.2 hO.2) h (by omega)
  | ite b c d _ _ _ _ _ h ihc ihd =>
    intro hU hO
    exact (genCHT_ite P b c d (hExpr b hO.1) (ihc hU.1 hO.2.1) (ihd hU.2 hO.2.2) (by omega)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    intro hU hO
    exact (genCHT_caseOpt P e n s (hExpr e hO.1) (ihn hU.1 hO.2.1) (ihs hU.2 hO.2.2)
      (by omega)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    intro hU hO
    exact (genCHT_caseSum P e l r (hExpr e hO.1) (ihl hU.1 hO.2.1) (ihr hU.2 hO.2.2)
      (by omega)).mono_X h
  | sample s e _ h => intro _ hO; exact (genCHT_sample P s e hsc (hExpr e hO)).mono_X h
  | query g e _ h => intro hU hO; exact (genCHT_queryAtOn P g e (hqc g) hU (hExpr e hO)).mono_X h
  | iter n e body _ Y _ _ hY h ihb =>
    intro hU hO; exact (genCHT_iter P n e body Y (hExpr e hO.1) (ihb hU hO.2) hY (by omega)).mono_X h
  | findM K l p _ _ _ h ihp =>
    intro hU hO; exact (genCHT_findM P K l p (hExpr l hO.1) (ihp hU hO.2) (by omega)).mono_X h
  | anyM K l p _ _ _ h ihp =>
    intro hU hO; exact (genCHT_anyM P K l p (hExpr l hO.1) (ihp hU hO.2) (by omega)).mono_X h
  | mapM K l f _ _ _ h ihf =>
    intro hU hO; exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hU hO.2)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
    intro hU hO
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1)
      (ihp hU hO.2.1) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
    intro hU hO
    exact (genCHT_foldM P K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hU hO.2.2) hY
      (by omega)).mono_X h

private theorem asmCompileComp_okAt_ops_argOnHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (hE : ExtOKOnT Uo w M enc B E)
    (hsc : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKArgOnHT (O := O) P w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) P w M enc A B mc)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hU : QueriesArgIn U cm) (hO : CompOps Uo cm) :
    GenOKCFHT P w M enc A (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm)
      (fun ρ => B * costAtS cm ρ + X ρ) cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okOnT (M := M) (enc := enc) E hE hB hw e he
  have hECAt : ExtOKCAtHT P w M enc A B (asmExtCodeC (O := O) sc qc mc) :=
    asmExtOKCAtHT P (B := B) sc qc mc (by omega)
  have hSt := fun {Γ' : List (Ty S)} {t' : Ty S} {cm' : Comp O I Γ' t'} {X' : Env Γ' → ℕ}
      (hx : CompXB A E (asmExtCodeC sc qc mc) cm' X') (hu : QueriesArgIn U cm')
      (ho : CompOps Uo cm') =>
    asmCompileComp_ok_ops_argOnHT P E sc qc mc U hE hsc hqc hmc hB hw hx hu ho
  revert hU hO
  induction hX with
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hU hO
    refine (genCFHT_bind P c k (fun ρ => B * (match c.pureEval? ρ with
        | Option.some x => costAtS k (.cons x ρ) | Option.none => k.cost) + (X ρ - Xc ρ))
      (ihc hU.1 hO.1) (ihk hU.2 hO.2) ?_).mono ?_
    · intro ρ x hx
      have h2 := (h ρ).2 x hx
      rcases hp : c.pureEval? ρ with _ | x0
      · have := Nat.mul_le_mul_left B (costAtS_le_cost k (.cons x ρ)); dsimp only; omega
      · have hxx := eq_of_mem_gsupp_of_pureEval? A hp hx; subst hxx; dsimp only; omega
    · intro ρ; have h1 := (h ρ).1
      rcases hp : c.pureEval? ρ with _ | x0 <;>
        simp only [costAtS, hp, Nat.mul_add, Nat.mul_one] <;> omega
  | ite b c d _ _ _ _ _ h ihc ihd =>
    intro hU hO
    refine (hECAt.ite_okF b c d _ _ _ _ _ _ _ _ _ _ _ _ (hExpr b hO.1)
      (ihc hU.1 hO.2.1) (ihd hU.2 hO.2.2)).mono fun ρ => ?_
    have h1 := h ρ; dsimp only [costAtS]
    split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    intro hU hO
    refine (hECAt.caseOpt_okF e n s _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1)
      (ihn hU.1 hO.2.1) (ihs hU.2 hO.2.2)).mono fun ρ => ?_
    have h1 := h ρ; dsimp only [costAtS]
    rcases he : e.eval ρ with _ | x <;> simp only [he, Option.elim] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    intro hU hO
    refine (hECAt.caseSum_okF e l r _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1)
      (ihl hU.1 hO.2.1) (ihr hU.2 hO.2.2)).mono fun ρ => ?_
    have h1 := h ρ; dsimp only [costAtS]
    rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | ret e X h => intro hU hO; exact hSt (.ret e X h) hU hO
  | sample s e X h => intro hU hO; exact hSt (.sample s e X h) hU hO
  | query g e X h => intro hU hO; exact hSt (.query g e X h) hU hO
  | iter n e body Xb Y X hb hY h _ => intro hU hO; exact hSt (.iter n e body Xb Y X hb hY h) hU hO
  | findM K l p Xp X hp h _ => intro hU hO; exact hSt (.findM K l p Xp X hp h) hU hO
  | anyM K l p Xp X hp h _ => intro hU hO; exact hSt (.anyM K l p Xp X hp h) hU hO
  | mapM K l f Xf X hf h _ => intro hU hO; exact hSt (.mapM K l f Xf X hf h) hU hO
  | consumeFirstM K l p mk Xp X hp h _ =>
    intro hU hO; exact hSt (.consumeFirstM K l p mk Xp X hp h) hU hO
  | foldM K l z f Xf Y X hf hY h _ => intro hU hO; exact hSt (.foldM K l z f Xf Y X hf hY h) hU hO

/-- Bundled static + input-specialized (`costAtS`) halt-aware certificate for 1-stage reductions. -/
structure RedGenOK1HT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (B w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop where
  init : ∀ {X}, CompXB A E EC R.init X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.init)
      (compLen E EC R.init) (compReq E EC R.init) X R.init
  handle : ∀ {X}, CompXB A E EC R.handle X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.handle)
      (compLen E EC R.handle) (compReq E EC R.handle) X R.handle
  handleAt : ∀ {X}, CompXB A E EC R.handle X →
    GenOKCFHT (wireAnsPred A) w M enc A (compileComp w E EC R.handle)
      (compLen E EC R.handle) (compReq E EC R.handle)
      (fun ρ => B * costAtS R.handle ρ + X ρ) R.handle
  finish : ∀ {X}, CompXB A E EC R.finish X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.finish)
      (compLen E EC R.finish) (compReq E EC R.finish) X R.finish

/-- Bundled static + input-specialized (`costAtS`) halt-aware certificate for 2-stage reductions. -/
structure RedGenOK2HT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (B w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : ∀ {X}, CompXB A E EC R.init X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.init)
      (compLen E EC R.init) (compReq E EC R.init) X R.init
  handlePre : ∀ {X}, CompXB A E EC R.handlePre X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.handlePre)
      (compLen E EC R.handlePre) (compReq E EC R.handlePre) X R.handlePre
  handlePreAt : ∀ {X}, CompXB A E EC R.handlePre X →
    GenOKCFHT (wireAnsPred A) w M enc A (compileComp w E EC R.handlePre)
      (compLen E EC R.handlePre) (compReq E EC R.handlePre)
      (fun ρ => B * costAtS R.handlePre ρ + X ρ) R.handlePre
  chDone : ∀ {X}, CompXB A E EC R.chDone X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.chDone)
      (compLen E EC R.chDone) (compReq E EC R.chDone) X R.chDone
  resume : ∀ {X}, CompXB A E EC R.resume X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.resume)
      (compLen E EC R.resume) (compReq E EC R.resume) X R.resume
  handlePost : ∀ {X}, CompXB A E EC R.handlePost X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.handlePost)
      (compLen E EC R.handlePost) (compReq E EC R.handlePost) X R.handlePost
  handlePostAt : ∀ {X}, CompXB A E EC R.handlePost X →
    GenOKCFHT (wireAnsPred A) w M enc A (compileComp w E EC R.handlePost)
      (compLen E EC R.handlePost) (compReq E EC R.handlePost)
      (fun ρ => B * costAtS R.handlePost ρ + X ρ) R.handlePost
  finish : ∀ {X}, CompXB A E EC R.finish X →
    GenOKCHT (wireAnsPred A) w M enc A B (compileComp w E EC R.finish)
      (compLen E EC R.finish) (compReq E EC R.finish) X R.finish

theorem gen_of_asmOps_argOnHT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {Uo : O.Op → Prop} {w B : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hE : ExtOKOnT Uo w M enc B E)
    (hsc : SampCodeOKHT (O := O) (wireAnsPred A) (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKArgOnHT (O := O) (wireAnsPred A) w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) (wireAnsPred A) w M enc A B mc)
    (hU : RedQueriesArgIn U R) (hO : RedOps Uo R) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK1HT B w M enc A E (asmExtCodeC sc qc mc) R where
  init hX := asmCompileComp_ok_ops_argOnHT _ E sc qc mc U hE hsc hqc hmc hB hw hX hU.init hO.1
  handle hX := asmCompileComp_ok_ops_argOnHT _ E sc qc mc U hE hsc hqc hmc hB hw hX hU.handle hO.2.1
  handleAt hX :=
    asmCompileComp_okAt_ops_argOnHT _ E sc qc mc U hE hsc hqc hmc hB hw hX hU.handle hO.2.1
  finish hX := asmCompileComp_ok_ops_argOnHT _ E sc qc mc U hE hsc hqc hmc hB hw hX hU.finish hO.2.2

private theorem gen2_of_asmOps_argOnHT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {Uo : O.Op → Prop} {w B : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hE : ExtOKOnT Uo w M enc B E)
    (hsc : SampCodeOKHT (O := O) (wireAnsPred A) (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKArgOnHT (O := O) (wireAnsPred A) w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) (wireAnsPred A) w M enc A B mc)
    (hU : RedQueriesArgIn2 U R) (hO : RedOps2 Uo R) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK2HT B w M enc A E (asmExtCodeC sc qc mc) R where
  init hX := asmCompileComp_ok_ops_argOnHT _ E sc qc mc U hE hsc hqc hmc hB hw hX hU.init hO.init
  handlePre hX :=
    asmCompileComp_ok_ops_argOnHT _ E sc qc mc U hE hsc hqc hmc hB hw hX hU.handlePre hO.handlePre
  handlePreAt hX :=
    asmCompileComp_okAt_ops_argOnHT _ E sc qc mc U hE hsc hqc hmc hB hw hX hU.handlePre hO.handlePre
  chDone hX :=
    asmCompileComp_ok_ops_argOnHT _ E sc qc mc U hE hsc hqc hmc hB hw hX hU.chDone hO.chDone
  resume hX :=
    asmCompileComp_ok_ops_argOnHT _ E sc qc mc U hE hsc hqc hmc hB hw hX hU.resume hO.resume
  handlePost hX :=
    asmCompileComp_ok_ops_argOnHT _ E sc qc mc U hE hsc hqc hmc hB hw hX hU.handlePost hO.handlePost
  handlePostAt hX :=
    asmCompileComp_okAt_ops_argOnHT _ E sc qc mc U hE hsc hqc hmc hB hw hX hU.handlePost hO.handlePost
  finish hX :=
    asmCompileComp_ok_ops_argOnHT _ E sc qc mc U hE hsc hqc hmc hB hw hX hU.finish hO.finish

end ArgOnCompilerHT

/-! ### 2b. Per-Tag & Uniform Native `QueryCodeOKArgOnHT` + Closed `RedGenOK{1,2}HT` -/

section NativeQueryArgOnHT

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

theorem querySerReSamp_t {B : PqIfaceAnsBridge I W} {w : ℕ} (Sr : PqIfaceQuerySer B w)
    (f : SampFn I) (hSr : PqIfaceQuerySerT Sr) : PqIfaceQuerySerT (querySerReSamp Sr f) :=
  fun g => hSr g

/-- Per-tag argument-relativized `PrimOKCOnHT` for `nativeQueryCodeG Sr hw capG`. -/
theorem pqQuerySer_primOKCOnG_HT {B : PqIfaceAnsBridge I W} {w : ℕ} (Sr : PqIfaceQuerySer B w)
    (hSr : PqIfaceQuerySerT Sr) {O : Ops pqAtomicSig} {capG : I.Tag → ℕ} {M : RAMMacros}
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (g : I.Tag) (hcap : Fits w (capG g)) (Qx : (I.dom g).denote → Prop)
    (hencQ : ∀ x, qEnc I g x = BitCodec.encode (B.toQ g x))
    (hsplit : ∀ g' x y, aEnc I g' x y = qEnc I g' x ++ layEnc sEnc (B.codLay g') y)
    (hdec : ∀ x, Qx x → BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (qEnc I g x) = some (⟨g, x⟩, []))
    (hPA : ∀ x y, P ⟨g, x⟩ y → nativeAnsAG B capG g x y) :
    PrimOKCOnHT (O := O) P Qx w M sEnc (nativeAnsAG B capG)
      ((nativeQueryCodeG Sr hw capG).gQ g) ((nativeQueryCodeG Sr hw capG).lQ g)
      ((nativeQueryCodeG Sr hw capG).rQ g) (fun _ => Comp.query g (.var .zero))
      ((nativeQueryCodeG Sr hw capG).XQ g) := by
  have hOn := PqQuerySerG.pqQuerySer_primOKCOnG (O := O) (M := M) Sr hw g hcap Qx hencQ hsplit hdec
  refine ⟨hOn.1, fun Δ => ?_⟩
  obtain ⟨time, htb, okOn⟩ := hOn.2 Δ
  refine ⟨fun ρ => (nativeQueryCodeG Sr hw capG).XQ g (envHead ρ), fun _ _ => le_rfl, ?_⟩
  intro p offs dst room o hroom hblk x hxQ ρ' hb
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hEq, hJ⟩ := okOn p offs dst room o hroom hblk x hxQ ρ' hb
    have hle := htb x ρ'
    exact ⟨F, hEq, hJ.mono (fun _ hc => ⟨FramePre.mono_head hc.1 hle, hc.2⟩)
      (fun _ _ _ _ hp => ⟨Compile.CompileCodec.frameDiscipline_mono hp.1 hle, hp.2⟩) hle⟩
  · simp only [envHead_cons]
    dsimp only [nativeQueryCodeG, PqIfaceQuerySer.nativeQueryCode] at hroom hblk ⊢
    have hBS : BlockAt p (o + 4) (Sr.serCode g (o + 4)) := blockAt_cast _
      hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
    have hoG : o + 4 + Sr.serLen g + 1 = o + (4 + Sr.serLen g) + 1 := by omega
    have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
    have hBG : BlockAt p (o + (4 + Sr.serLen g) + 1)
        (pqLenGuardBlk (capG g) (o + (4 + Sr.serLen g) + 1)) :=
      blockAt_cast _ hb'.left.left.left.right (by simp [qSeg1, loadSlot, Sr.serCode_length]; omega)
    have hBD : BlockAt p (o + (4 + Sr.serLen g) + 1 + (5 + 4))
        (B.desCode w hw g (o + (4 + Sr.serLen g) + 1 + (5 + 4))) := by
      have h1 := blockAt_cast (o + (4 + Sr.serLen g) + 1 + (5 + 4)) hb'.left.right
        (by simp [qSeg1, qSeg3N, loadSlot, Sr.serCode_length, pqLenGuardBlk_length]; omega)
      rwa [show o + (4 + Sr.serLen g) + 1 + 5 + 4 = o + (4 + Sr.serLen g) + 1 + (5 + 4) by omega]
        at h1
    have hG_tag : AGuardTagHT P w M (nativeAnsAG B capG) g p (o + (4 + Sr.serLen g) + 1) 5
        Compile.QueryG.regQ Compile.Phase.regC Compile.Phase.regT (fun _ => 4) :=
      AGuardTagHT.iff_tag (fun _ _ => Iff.rfl)
        (pqBridge_lenGuard_aGuardTagHT B P hsplit hcap hBG hPA)
    exact codeQueryN_haltTouched_at_suf (KeepD := (· = regFp)) P hw g (Sr.serCode_length g)
      (pqLenGuardBlk_length (capG g)) (B.desCode_length w hw g) serKeepN_regFp_regQ rfl hroom hblk
      x ρ' _ (pqQuerySer_serFOKT Sr hSr hw g M p (o + 4) hb hBS)
      (fun n ws ⟨hws, hn⟩ => by
        rw [← hencQ x] at hws hn
        obtain ⟨k, -, he⟩ := DslWordCodecProofs.packBits_spec hw (qEnc I g x)
        refine ⟨congrArg List.length hws, hn, [], ?_⟩
        rw [hws, hn, he]; simpa using hdec x hxQ)
      hG_tag (pqBridge_desFOKNT_of_fits B hw g M p _ hb hBD) (Lsuf := fun _ => capG g)
      (fun y hy => ⟨layEnc sEnc (B.codLay g) y, ⟨rfl, fits_mono hy hcap⟩, hy, hsplit g x y⟩)
      (L := fun z => (BitCodec.encode (B.toQ g z)).length + capG g) (tG := fun _ => 4)
      (fun y hy => by rw [hsplit g x y, List.length_append, hencQ x]; exact Nat.add_le_add_left hy _)
      (ndesSlopeTD_mono (B.codLay g) w) le_rfl

/-- Closed `QueryCodeOKArgOnHT` for `nativeQueryCodeG Sr hw capG`. -/
theorem pqQuerySer_queryCodeOKArgOnG_HT (hLW : LawfulBitCodec W.Domain)
    {B : PqIfaceAnsBridge I W} {w : ℕ} (Sr : PqIfaceQuerySer B w) (hSr : PqIfaceQuerySerT Sr)
    (ws : WireSec W T I)
    (htoQ : ∀ g x, ws.toQ g x = B.toQ g x)
    (hpair : ∀ g x y,
      BitCodec.encode (⟨ws.toQ g x, ws.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q))
    {O : Ops pqAtomicSig} {capG : I.Tag → ℕ} {Bm : ℕ} {M : RAMMacros}
    (hw : 0 < w) (hcap : ∀ g, Fits w (capG g))
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (hRet : ∀ g x, U g x → ws.ofQ (ws.toQ g x) = ⟨g, x⟩) :
    letI := ws.domCodec
    letI := ws.pairCodec
    QueryCodeOKArgOnHT (O := O) (wireAnsPred (nativeAnsAG B capG)) w M sEnc (nativeAnsAG B capG)
      Bm U (nativeQueryCodeG Sr hw capG) :=
  letI := ws.domCodec; letI := ws.pairCodec
  fun g =>
    (pqQuerySer_primOKCOnG_HT Sr hSr (wireAnsPred (nativeAnsAG B capG)) hw g (hcap g) (U g)
      (fun x => by show BitCodec.encode (ws.toQ g x) = _; rw [htoQ g x])
      (fun g' x y => by
        show BitCodec.encode (⟨ws.toQ g' x, ws.ansFwd g' x y⟩ : Σ q : W.Domain, W.Range q) =
          BitCodec.encode (ws.toQ g' x) ++ layEnc sEnc (B.codLay g') y
        rw [hpair g' x y, htoQ g' x]; exact B.pair_encode_split g' x y)
      (fun x hx => decode_encode_of_retract hLW ws (hRet g x hx))
      (fun _ _ hy => hy)).mono_time (fun _ => Nat.le_add_left _ (Bm * I.qCost g))

/-- Closed `QueryCodeOKArgOnHT` for uniform `Sr.nativeQueryCode hw cap`. -/
theorem pqQuerySer_queryCodeOKArgOnHT (hLW : LawfulBitCodec W.Domain)
    {B : PqIfaceAnsBridge I W} {w : ℕ} (Sr : PqIfaceQuerySer B w) (hSr : PqIfaceQuerySerT Sr)
    (ws : WireSec W T I)
    (htoQ : ∀ g x, ws.toQ g x = B.toQ g x)
    (hpair : ∀ g x y,
      BitCodec.encode (⟨ws.toQ g x, ws.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode (⟨B.toQ g x, B.ansFwd g x y⟩ : Σ q : W.Domain, W.Range q))
    {O : Ops pqAtomicSig} {cap Bm : ℕ} {M : RAMMacros}
    (hw : 0 < w) (hcap : Fits w cap)
    (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (hRet : ∀ g x, U g x → ws.ofQ (ws.toQ g x) = ⟨g, x⟩) :
    letI := ws.domCodec
    letI := ws.pairCodec
    QueryCodeOKArgOnHT (O := O) (wireAnsPred (B.nativeAnsA cap)) w M sEnc (B.nativeAnsA cap) Bm U
      (Sr.nativeQueryCode hw cap) :=
  pqQuerySer_queryCodeOKArgOnG_HT hLW Sr hSr ws htoQ hpair hw (fun _ => hcap) U hRet

end NativeQueryArgOnHT

section ClosedPqRedGenOKHT

private theorem redQueriesArgIn_reSamp1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (f : SampFn I) {V : I.Tag → Prop}
    {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out}
    (h : Compile.CompileSimOn.RedQueriesIn V R) :
    RedQueriesArgIn (I := reSampI I f) (fun g _ => V g) (reSampR f R) :=
  ⟨(queriesArgIn_reSampC f R.init).mpr (QueriesArgIn.of_queriesIn _ h.init),
   (queriesArgIn_reSampC f R.handle).mpr (QueriesArgIn.of_queriesIn _ h.handle),
   (queriesArgIn_reSampC f R.finish).mpr (QueriesArgIn.of_queriesIn _ h.finish)⟩

private theorem redQueriesArgIn_reSamp2 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (f : SampFn I) {V : I.Tag → Prop}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    (h : Compile.CompileSim2On.RedQueriesIn2 V R) :
    RedQueriesArgIn2 (I := reSampI I f) (fun g _ => V g) (reSampR2 f R) :=
  ⟨(queriesArgIn_reSampC f R.init).mpr (QueriesArgIn.of_queriesIn _ h.init),
   (queriesArgIn_reSampC f R.handlePre).mpr (QueriesArgIn.of_queriesIn _ h.handlePre),
   (queriesArgIn_reSampC f R.chDone).mpr (QueriesArgIn.of_queriesIn _ h.chDone),
   (queriesArgIn_reSampC f R.resume).mpr (QueriesArgIn.of_queriesIn _ h.resume),
   (queriesArgIn_reSampC f R.handlePost).mpr (QueriesArgIn.of_queriesIn _ h.handlePost),
   (queriesArgIn_reSampC f R.finish).mpr (QueriesArgIn.of_queriesIn _ h.finish)⟩

private theorem fits_keyIndAnsCap {w : ℕ} (hw64 : 64 ≤ w) : Fits w keyIndAnsCap :=
  (PqCanonSimHoles.fits_of_le_two_pow_24 hw64 (by unfold keyIndAnsCap; decide)).1

private theorem fits_authAnsCap {w : ℕ} (hw64 : 64 ≤ w) : Fits w authAnsCap :=
  (PqCanonSimHoles.fits_of_le_two_pow_24 hw64 (by unfold authAnsCap; decide)).1

/-- Closed `RedGenOK2HT` for `canonKiShcrHR2` (`pqEMF`, `pqECNatAuthPrim`). -/
theorem canonKiShcrH_redGenOK2HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK2HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (pqEMF w)
      (pqECNatAuthPrim w (by omega) keyIndAnsCap) (canonKiShcrHR2 S b w (by omega)) := by
  let f := pqBaseSampFn w (by omega)
  let hI : (reSampI pqAuthPrimIface f).smp = pqSampR w (by omega) := rfl
  let _ := ((pqAuthPrimWireSecW tightWidths).reSamp f).domCodec
  let _ := ((pqAuthPrimWireSecW tightWidths).reSamp f).pairCodec
  have hO' : redOps2B pqMFOpB (canonKiShcrHR2 S b w (by omega)) = true := by
    dsimp only [canonKiShcrHR2]
    rw [redOps2B_reSampR2, redOps2B_canonAuthPrimR2, redOps2B_pqPrimToAuthR2,
      PqCanonClampIn.redOps2B_pqMFOpB_clampIn2]
    exact shcrKH_pqMFOpB S b
  have hqc := pqQuerySer_queryCodeOKArgOnHT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_prim_domain (querySerReSamp (pqAuthPrimQuerySer (w := w) (by omega)) f)
    (querySerReSamp_t _ f (pqAuthPrimQuerySer_t (by omega)))
    ((pqAuthPrimWireSecW tightWidths).reSamp f) (fun _ _ => rfl) (fun _ _ _ => rfl) (by omega)
    (fits_keyIndAnsCap hw64) (fun g _ => CanonAuthPTag tightWidths g)
    (fun g x hg => pqAuthPrimW_ofQ_toQ tightWidths g hg x)
  exact gen2_of_asmOps_argOnHT (pqEMF w) (atomicSampCodeR w (by omega) hI) _
    concreteCompMapCfmCode (fun g _ => CanonAuthPTag tightWidths g) (canonKiShcrHR2 S b w (by omega))
    (pqEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc (concreteCompMapCfmCode_okHT _ le_rfl)
    (redQueriesArgIn_reSamp2 f (canonAuthPrimR2_queriesIn tightWidths _))
    (redOps2_of_redOps2B (O := pqAtomicOps) pqMFOpB _ hO') (by decide) (by omega)

/-- Generic `pqAuthEMF` 1-stage `RedGenOK1HT` on `canonAuthPrimR` with per-tag `pqECNatAuthPrimG`. -/
theorem canonAuthPrim_pqAuthEMFG_redGenOK1HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h18 : 2 ^ 18 ≤ cap) (hcap : Fits w cap)
    (R : CostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut out)
    (hO : redOpsB pqAuthMFOpB R = true) :
    letI := ((pqAuthPrimWireSecW W).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW W).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG cap)) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) cap)
      (reSampR (pqBaseSampFn w (by omega)) (canonAuthPrimR W R)) := by
  let f := pqBaseSampFn w (by omega)
  let hI : (reSampI pqAuthPrimIface f).smp = pqSampR w (by omega) := rfl
  let _ := ((pqAuthPrimWireSecW W).reSamp f).domCodec
  let _ := ((pqAuthPrimWireSecW W).reSamp f).pairCodec
  have hO' : redOpsB pqAuthMFOpB (reSampR f (canonAuthPrimR W R)) = true := by
    rw [redOpsB_reSampR, redOpsB_canonAuthPrimR_pqAuthMFOpB]; exact hO
  have hqc := pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_prim_domain (querySerReSamp (pqAuthPrimQuerySer (w := w) (by omega)) f)
    (querySerReSamp_t _ f (pqAuthPrimQuerySer_t (by omega))) ((pqAuthPrimWireSecW W).reSamp f)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (by omega) (fun g => fits_mono (auPTagCapG_le h18 g) hcap)
    (fun g _ => CanonAuthPTag W g) (fun g x hg => pqAuthPrimW_ofQ_toQ W g hg x)
  exact gen_of_asmOps_argOnHT (pqAuthEMF w) (atomicSampCodeR w (by omega) hI) _
    concreteCompMapCfmCode (fun g _ => CanonAuthPTag W g) (reSampR f (canonAuthPrimR W R))
    (pqAuthEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc (concreteCompMapCfmCode_okHT _ le_rfl)
    (redQueriesArgIn_reSamp1 f (canonAuthPrimR_queriesIn W R))
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ hO') (by decide) (by omega)

/-- Generic `pqAuthEMF` 2-stage `RedGenOK2HT` on `canonAuthPrimR2` with per-tag `pqECNatAuthPrimG`. -/
theorem canonAuthPrim_pqAuthEMFG_redGenOK2HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (W : CanonWidths) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h18 : 2 ^ 18 ≤ cap) (hcap : Fits w cap)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hO : redOps2B pqAuthMFOpB R = true) :
    letI := ((pqAuthPrimWireSecW W).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW W).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK2HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG cap)) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) cap)
      (reSampR2 (pqBaseSampFn w (by omega)) (canonAuthPrimR2 W R)) := by
  let f := pqBaseSampFn w (by omega)
  let hI : (reSampI pqAuthPrimIface f).smp = pqSampR w (by omega) := rfl
  let _ := ((pqAuthPrimWireSecW W).reSamp f).domCodec
  let _ := ((pqAuthPrimWireSecW W).reSamp f).pairCodec
  have hO' : redOps2B pqAuthMFOpB (reSampR2 f (canonAuthPrimR2 W R)) = true := by
    rw [redOps2B_reSampR2, redOps2B_canonAuthPrimR2_pqAuthMFOpB]; exact hO
  have hqc := pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_prim_domain (querySerReSamp (pqAuthPrimQuerySer (w := w) (by omega)) f)
    (querySerReSamp_t _ f (pqAuthPrimQuerySer_t (by omega))) ((pqAuthPrimWireSecW W).reSamp f)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (by omega) (fun g => fits_mono (auPTagCapG_le h18 g) hcap)
    (fun g _ => CanonAuthPTag W g) (fun g x hg => pqAuthPrimW_ofQ_toQ W g hg x)
  exact gen2_of_asmOps_argOnHT (pqAuthEMF w) (atomicSampCodeR w (by omega) hI) _
    concreteCompMapCfmCode (fun g _ => CanonAuthPTag W g) (reSampR2 f (canonAuthPrimR2 W R))
    (pqAuthEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc (concreteCompMapCfmCode_okHT _ le_rfl)
    (redQueriesArgIn_reSamp2 f (canonAuthPrimR2_queriesIn W R))
    (redOps2_of_redOps2B (O := pqAtomicOps) pqAuthMFOpB _ hO') (by decide) (by omega)

/-- Generic `pqAuthEMF` 1-stage `RedGenOK1HT` on `canonPrfMkR` with per-tag `pqECNatPrfMkG`. -/
theorem canonPrfMk_pqAuthEMFG_redGenOK1HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (hW : 32 ≤ (W.prfMk : ℕ)) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h18 : 2 ^ 18 ≤ cap) (hcap : Fits w cap)
    (R : CostedReduction pqAtomicOps pqPrfMkIface G Cd rIn aIn aOut out)
    (hO : redOpsB pqAuthMFOpB R = true) :
    letI := ((pqPrfMkWireSecW W).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqPrfMkWireSecW W).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w (by omega)))
        (auPrfMkCapG cap)) (pqAuthEMF w) (pqECNatPrfMkG w (by omega) cap)
      (reSampR (pqBaseSampFn w (by omega)) (canonPrfMkR W R)) := by
  let f : SampFn pqPrfMkIface := pqBaseSampFn w (by omega)
  let hI : (reSampI pqPrfMkIface f).smp = pqSampR w (by omega) := rfl
  let _ := ((pqPrfMkWireSecW W).reSamp f).domCodec
  let _ := ((pqPrfMkWireSecW W).reSamp f).pairCodec
  have hO' : redOpsB pqAuthMFOpB (reSampR f (canonPrfMkR W R)) = true := by
    rw [redOpsB_reSampR, redOpsB_canonPrfMkR_pqAuthMFOpB]; exact hO
  have hQ0 := canonPrfMkR_queriesArgIn W hW R
  have hQ : RedQueriesArgIn (I := reSampI pqPrfMkIface f) (CanonPrfMkArg W)
      (reSampR f (canonPrfMkR W R)) :=
    ⟨(queriesArgIn_reSampC (O := pqAtomicOps) f (canonPrfMkR W R).init).mpr hQ0.init,
     (queriesArgIn_reSampC (O := pqAtomicOps) f (canonPrfMkR W R).handle).mpr hQ0.handle,
     (queriesArgIn_reSampC (O := pqAtomicOps) f (canonPrfMkR W R).finish).mpr hQ0.finish⟩
  have hqc := pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_primPrfMsgKeys_domain (querySerReSamp (pqPrfMkQuerySer (w := w) (by omega)) f)
    (querySerReSamp_t _ f (pqPrfMkQuerySer_t (by omega))) ((pqPrfMkWireSecW W).reSamp f)
    (fun g _ => by rcases g with _ | _ <;> rfl) (fun g _ _ => by rcases g with _ | _ <;> rfl)
    (by omega) (fun g => fits_mono (auPrfMkCapG_le h18 g) hcap) (CanonPrfMkArg W)
    (pqPrfMkW_ofQ_toQ W)
  exact gen_of_asmOps_argOnHT (pqAuthEMF w) (atomicSampCodeR w (by omega) hI) _
    concreteCompMapCfmCode (CanonPrfMkArg W) (reSampR f (canonPrfMkR W R))
    (pqAuthEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc (concreteCompMapCfmCode_okHT _ le_rfl) hQ
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ hO') (by decide) (by omega)

/-- Generic `pqAuthEMF` 1-stage `RedGenOK1HT` on `canonPrfHmacR` with per-tag `pqECNatPrfHmacG`. -/
theorem canonPrfHmac_pqAuthEMFG_redGenOK1HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h18 : 2 ^ 18 ≤ cap) (hcap : Fits w cap)
    (R : CostedReduction pqAtomicOps pqPrfHmacIface G Cd rIn aIn aOut out)
    (hO : redOpsB pqAuthMFOpB R = true) :
    letI := ((pqPrfHmacWireSecW W).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqPrfHmacWireSecW W).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqPrfHmacIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfHmacAnsBridge (pqBaseSampFn w (by omega)))
        (auPrfHmacCapG cap)) (pqAuthEMF w) (pqECNatPrfHmacG w (by omega) cap)
      (reSampR (pqBaseSampFn w (by omega)) (canonPrfHmacR W R)) := by
  let f := pqBaseSampFn w (by omega)
  let hI : (reSampI pqPrfHmacIface f).smp = pqSampR w (by omega) := rfl
  let _ := ((pqPrfHmacWireSecW W).reSamp f).domCodec
  let _ := ((pqPrfHmacWireSecW W).reSamp f).pairCodec
  have hO' : redOpsB pqAuthMFOpB (reSampR f (canonPrfHmacR W R)) = true := by
    rw [redOpsB_reSampR, redOpsB_canonPrfHmacR_pqAuthMFOpB]; exact hO
  have hqc := pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_primPrfHmac_domain (querySerReSamp (pqPrfHmacQuerySer (w := w) (by omega)) f)
    (querySerReSamp_t _ f (pqPrfHmacQuerySer_t (by omega))) ((pqPrfHmacWireSecW W).reSamp f)
    (fun g _ => by rcases g with _ | _ <;> rfl) (fun g _ _ => by rcases g with _ | _ <;> rfl)
    (by omega) (fun g => fits_mono (auPrfHmacCapG_le h18 g) hcap)
    (fun g _ => CanonPrfHmacTag W g) (fun g x hg => pqPrfHmacW_ofQ_toQ W g hg x)
  exact gen_of_asmOps_argOnHT (pqAuthEMF w) (atomicSampCodeR w (by omega) hI) _
    concreteCompMapCfmCode (fun g _ => CanonPrfHmacTag W g) (reSampR f (canonPrfHmacR W R))
    (pqAuthEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc (concreteCompMapCfmCode_okHT _ le_rfl)
    (redQueriesArgIn_reSamp1 f (canonPrfHmacR_queriesIn W R))
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ hO') (by decide) (by omega)

/-- Closed `RedGenOK2HT` for `authPqMFRedsOf.shcr` (`pqECNatAuthPrimG w hw authAnsCap`). -/
theorem canonAuShcrG_redGenOK2HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK2HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap)) (pqAuthEMF w)
      (pqECNatAuthPrimG w (by omega) authAnsCap) (canonAuShcrR2 S b w (by omega)) :=
  canonAuthPrim_pqAuthEMFG_redGenOK2HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) (fits_authAnsCap hw64)
    (PqCanonClampIn.clampIn2 (shcrAuth1KeyKindProgH S b))
    (by rw [PqCanonClampIn.redOps2B_pqAuthMFOpB_clampIn2]; exact shcrAH_pqAuthMFOpB S b)

end ClosedPqRedGenOKHT

/-! ## 3. Universal Ceiling `pqCanonHm`, `NatWidthAt`, `4×` Slack, & Per-Kind Headroom -/

section PqCanonCeiling

/-- Canonical frame base `FB = wordsFor w nIO + 2`. -/
@[expose] def pqCanonFB (w nIO : ℕ) : ℕ := wordsFor w nIO + 2

/-- Canonical heap base `HB = pqCanonFB w nIO + 3 + 2000000`. -/
@[expose] def pqCanonHB (w nIO : ℕ) : ℕ := pqCanonFB w nIO + 3 + 2000000

/-- Maximum per-phase serializer `tS` across all 10 canonical PQXDH arms. -/
@[expose] def pqCanonTSMax (nIO : ℕ) : ℕ := 100 * (nIO + 1) + 3400000000

/-- Universal heap ceiling `Hm := canonSpace S b q_off nIO - pqCanonTSMax nIO`. -/
@[expose] def pqCanonHm (S : Setup) (b : QueryBudget) (q_off nIO _n : ℕ) : ℕ :=
  canonSpace S b q_off nIO - pqCanonTSMax nIO

theorem pqCanonLayoutOK {w nIO room : ℕ} (hroom : room ≤ 2000000) :
    LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 room := by
  dsimp only [LayoutOK, pqCanonFB, pqCanonHB]; exact ⟨by decide, by bound_solve, by bound_solve⟩

private theorem wordsFor_le_nIO_add_one {w nIO : ℕ} (hw : 0 < w) :
    wordsFor w nIO ≤ nIO + 1 := by
  have hw0 : w ≠ 0 := by omega
  simp only [wordsFor, hw0, ↓reduceIte]
  have h1 : (nIO + w - 1) / w ≤ nIO / w + 1 := by
    have : nIO + w - 1 < (nIO / w + 2) * w := by
      have hd := Nat.div_add_mod nIO w; have hm := Nat.mod_lt nIO hw
      have e : (nIO / w + 2) * w = w * (nIO / w) + w + w := by nat_ring
      omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
  have := Nat.div_le_self nIO w; bound_solve

private theorem min_unif_split_ge_base (S : Setup) (b : QueryBudget) (q_off nIO : ℕ) :
    32000 * 587776 + 500 * ((b.q_total + 1) * (nIO + 1)) ≤
      min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) := by
  refine le_min ?_ ?_
  · unfold pqCanonTUnif
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 32000 (stepCostBudgetRAM_floor S b)) _
  · unfold pqCanonTSplit
    have hfl : 587776 ≤ stepCostBudgetSplitRAM S b q_off :=
      (Nat.le_add_left 587776 _).trans ((Nat.le_add_right _ _).trans (stepCostBudgetSplitRAM_decomp S b q_off))
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 32000 hfl) _

/-- Unconditional `4×` overhead slack for `pqCanonHB w nIO + pqCanonTSMax nIO`. -/
theorem pqCanon_overhead_slack_4x (S : Setup) (b : QueryBudget) {w q_off nIO : ℕ} (hw : 0 < w) :
    4 * (pqCanonHB w nIO + pqCanonTSMax nIO) ≤
      min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) := by
  refine le_trans ?_ (min_unif_split_ge_base S b q_off nIO)
  have hwf := wordsFor_le_nIO_add_one (nIO := nIO) hw
  have hq1 : nIO + 1 ≤ (b.q_total + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  dsimp only [pqCanonHB, pqCanonFB, pqCanonTSMax]; bound_solve

theorem pqCanonHm_add_ts_le (S : Setup) (b : QueryBudget) {q_off nIO n tS : ℕ}
    (htS : tS ≤ pqCanonTSMax nIO) :
    pqCanonHm S b q_off nIO n + tS ≤ canonSpace S b q_off nIO := by
  have hle : pqCanonTSMax nIO ≤ canonSpace S b q_off nIO := by
    have h := pqCanon_overhead_slack_4x S b (w := 64) (q_off := q_off) (nIO := nIO) (by decide)
    unfold canonSpace; bound_solve
  have heq : pqCanonHm S b q_off nIO n + pqCanonTSMax nIO = canonSpace S b q_off nIO :=
    Nat.sub_add_cancel hle
  bound_solve

private theorem canonSpace_le_two_pqxdhRAMTimeMin_add (S : Setup) (b : QueryBudget)
    (q_off nIO : ℕ) :
    canonSpace S b q_off nIO ≤ 2 * pqxdhRAMTimeMin S b q_off nIO + nIO + 1 := by
  have hrt : ∀ c : ℕ, 32000 * c + 500 * ((b.q_total + 1) * (nIO + 1)) + 1 ≤
      ramTime c b.q_total nIO := fun c => by
    simp only [ramTime, MainSecurity.RAMBound.ramTimeK, MainSecurity.RAMBound.ramQueryIOK,
      MainSecurity.RAMBound.ramTime0]
    bound_solve
  have hU : pqCanonTUnif S b nIO + 1 ≤ pqxdhRAMTime S b nIO := hrt (stepCostBudgetRAM S b)
  have hSp : pqCanonTSplit S b q_off nIO + 1 ≤ pqxdhRAMTimeSplit S b q_off nIO :=
    hrt (stepCostBudgetSplitRAM S b q_off)
  unfold canonSpace pqxdhRAMTimeMin; omega

/-- `canonSpace S b q_off nIO < 2 ^ w` directly from `RAMWidthOK`. -/
theorem canonSpace_lt_two_pow_w_of_ramWidthOK {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    canonSpace S b q_off nIO < 2 ^ w := by
  unfold RAMWidthOK at hw
  set M := (2 * pqxdhRAMTimeMin S b q_off nIO + nIO + 1) * (w + 1)
  have h1 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have h2 : 2 ^ (Nat.log 2 M + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have h3 : 2 * pqxdhRAMTimeMin S b q_off nIO + nIO + 1 ≤ M := Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have h4 := canonSpace_le_two_pqxdhRAMTimeMin_add S b q_off nIO
  omega

theorem canonSpace_auth_lt_two_pow_w {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) < 2 ^ w :=
  canonSpace_lt_two_pow_w_of_ramWidthOK hs.2.2.2.2

/-- `NatWidthAt` for `pqCanonHm` at any `tS ≤ pqCanonTSMax nIO` from `RAMWidthOK`. -/
theorem pqCanonHm_natWidthAt_of_ramWidthOK {S : Setup} {b : QueryBudget} {w q_off nIO n tS : ℕ}
    (hw0 : 0 < w) (htS : tS ≤ pqCanonTSMax nIO)
    (hw : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    NatWidthAt w (pqCanonHm S b q_off nIO n) tS :=
  ⟨hw0, (pqCanonHm_add_ts_le S b htS).trans_lt (canonSpace_lt_two_pow_w_of_ramWidthOK hw)⟩

theorem pqCanonHm_keyInd_natWidthAt {S : Setup} {b : QueryBudget} {w n tS : ℕ}
    (hs : UnboundedSide S b w n) (htS : tS ≤ pqCanonTSMax (keyIndNIO n)) :
    NatWidthAt w (pqCanonHm S b b.q_ro (keyIndNIO n) n) tS :=
  pqCanonHm_natWidthAt_of_ramWidthOK (by have := hs.1.1; omega) htS hs.2.2.2.2

theorem pqCanonHm_auth_natWidthAt {S : Setup} {b : QueryBudget} {w n tS : ℕ}
    (hs : UnboundedAuthSide S b w n) (htS : tS ≤ pqCanonTSMax (authNIO n)) :
    NatWidthAt w (pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n) tS :=
  pqCanonHm_natWidthAt_of_ramWidthOK (by have := hs.1.1; omega) htS hs.2.2.2.2

theorem q_total_le_two_pow_192_of_ramWidthOK {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hW : RAMWordWindow w) (hw : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    b.q_total ≤ 2 ^ 192 := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hw
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide : 0 < 2) hW.2
  have hq : b.q_total ≤ canonSpace S b q_off nIO := by
    have hb0 := min_unif_split_ge_base S b q_off nIO
    have : b.q_total + 1 ≤ (b.q_total + 1) * (nIO + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    unfold canonSpace
    generalize min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) = M at hb0 ⊢
    bound_solve
  omega

/-! ### 3b. Split-vs-Uniform Dominance & Per-Kind Headroom -/

private theorem stepCostBudgetSplitRAM_le_two_RAM (S : Setup) (b : QueryBudget) (q_off : ℕ)
    (hq : b.q_total ≤ 2 ^ 192) :
    stepCostBudgetSplitRAM S b q_off ≤
      if b.q_total = 0 then stepCostBudgetRAM S b else 2 * stepCostBudgetRAM S b := by
  by_cases hq0 : b.q_total = 0
  · simp [stepCostBudgetSplitRAM, stepCostBudgetRAM, hq0]
  · simp only [hq0, ↓reduceIte]
    unfold stepCostBudgetSplitRAM stepCostBudgetRAM; dsimp only
    set Q := b.q_total; set M_on := min b.q_on Q; set M_off := min q_off Q
    have hOn : M_on ≤ Q := Nat.min_le_right _ _
    have hOff : M_off ≤ Q := Nat.min_le_right _ _
    have hDh : min M_on S.N_dh ≤ min Q S.N_dh :=
      le_min ((Nat.min_le_left _ _).trans hOn) (Nat.min_le_right _ _)
    have hSess : min M_on S.N_sess_tot ≤ min Q S.N_sess_tot :=
      le_min ((Nat.min_le_left _ _).trans hOn) (Nat.min_le_right _ _)
    set CL := 2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)
    have hCL : CL = 587776 := by decide
    have s1 := Nat.mul_le_mul (Nat.mul_le_mul_left CL (Nat.add_le_add_right hOn 1)) (Nat.add_le_add_right hOn 1)
    have s2 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 15) (Nat.add_le_add_right hOn 1)) (Nat.add_le_add hDh hSess)
    have s3 : 2 ^ 10 * (M_on + M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) ≤
        2 * (2 ^ 10 * (Q + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot)) := by
      rw [show 2 * (2 ^ 10 * (Q + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot)) =
        (2 * (2 ^ 10 * (Q + 1))) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) by nat_ring]
      exact Nat.mul_le_mul_right _ (by bound_solve)
    have s6 : 2 ^ 11 * (min M_on S.N_dh) ^ 2 ≤ 2 ^ 11 * (min Q S.N_dh) ^ 2 := by
      rw [sq, sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hDh hDh)
    have s7 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 8) hDh) hSess
    have s45 : 2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) +
        2 ^ 13 * M_off * M_on ≤ CL * (Q + 1) * (Q + 1) := by
      rw [hCL]
      by_cases hQ4 : Q < 4
      · have hlog := Nat.log_lt_of_lt_pow (b := 2) (by omega) (by omega : M_off + 2 * M_on + 1 < 2 ^ 4)
        have ht1 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) (by omega : M_off + M_on ≤ 6))
          (by omega : (Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4 ≤ 8)
        have ht2 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) (by omega : M_off ≤ 3)) (by omega : M_on ≤ 3)
        have : 587776 ≤ 587776 * (Q + 1) * (Q + 1) :=
          (Nat.le_mul_of_pos_right 587776 (Nat.succ_pos Q)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos Q))
        bound_solve
      · have harg : M_off + 2 * M_on + 1 < 2 ^ 194 := by
          have hp : 3 * (2 : ℕ) ^ 192 + 1 < 2 ^ 194 := by norm_num
          omega
        have hlog := Nat.log_lt_of_lt_pow (b := 2) (by omega) harg
        have ht1 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) (by omega : M_off + M_on ≤ 2 * Q))
          (by omega : (Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4 ≤ 198)
        have ht2 : 2 ^ 13 * M_off * M_on ≤ 8192 * (Q * Q) := by
          rw [show 2 ^ 13 * M_off * M_on = 8192 * (M_off * M_on) by nat_ring]
          exact Nat.mul_le_mul_left 8192 (Nat.mul_le_mul hOff hOn)
        have hmul := Nat.mul_le_mul_left Q (by omega : 2068480 ≤ 579584 * Q)
        have id1 : 2 ^ 13 * (2 * Q) * 198 + 8192 * (Q * Q) =
            8192 * (Q * Q) + 2068480 * Q + 1175552 * Q := by nat_ring
        have id2 : 587776 * (Q + 1) * (Q + 1) =
            8192 * (Q * Q) + Q * (579584 * Q) + 1175552 * Q + 587776 := by nat_ring
        have eQ : 2068480 * Q = Q * 2068480 := by nat_ring
        omega
    omega

/-- Per-kind (`0` = online, `1` = offline RO) step heap/time increment matching `pqCanonKindList`. -/
@[expose] def pqCanonDelta (mult mOn n kSl0 kSl1 constOn : ℕ) (s : ArmSplitNums) : Fin 2 → ℕ
  | 0 => (mult * s.cOn + 4000000000 * (mOn + 1) + kSl0 * (n + 1) + constOn) + 18 * (n + 1)
  | 1 => (mult * s.cOff + 400000000 + kSl1 * (n + 1) + 400000) + 18 * (n + 1)

/-- 1-stage cumulative `NatInvAt` heap upper bound. -/
@[expose] def pqCanon1Hp (w nIO cInit cFin xFin mult mOn n kSl0 kSl1 constOn : ℕ) (s : ArmSplitNums)
    (c0 c1 : ℕ) : ℕ :=
  pqCanonHB w nIO + ((70 * (nIO + 1) + 30000) + (35 * cInit + 1000000000)) +
    c0 * pqCanonDelta mult mOn n kSl0 kSl1 constOn s 0 +
    c1 * pqCanonDelta mult mOn n kSl0 kSl1 constOn s 1 +
    ((70 * (nIO + 1) + 30000) + (35 * cFin + xFin))

/-- Scoped per-kind step heap/time increment matching `pqCanonKindListOffOn`. -/
@[expose] def pqCanonDeltaOffOn (mult mOn n kSl0 kSl1 constOn : ℕ) (s : ArmSplitNums) : Fin 2 → ℕ
  | 0 => (mult * s.cOn + 4000000000 * (mOn + 1) + kSl0 * (n + 1) + constOn) + 18 * (n + 1)
  | 1 => (mult * s.cOff + 160000000 * mOn + 400000000 + kSl1 * (n + 1) + 400000) + 18 * (n + 1)

/-- 1-stage cumulative `NatInvAt` heap upper bound matching `pqCanonKindListOffOn`. -/
@[expose] def pqCanon1HpOffOn (w nIO cInit cFin xFin mult mOn n kSl0 kSl1 constOn : ℕ)
    (s : ArmSplitNums) (c0 c1 : ℕ) : ℕ :=
  pqCanonHB w nIO + ((70 * (nIO + 1) + 30000) + (35 * cInit + 1000000000)) +
    c0 * pqCanonDeltaOffOn mult mOn n kSl0 kSl1 constOn s 0 +
    c1 * pqCanonDeltaOffOn mult mOn n kSl0 kSl1 constOn s 1 +
    ((70 * (nIO + 1) + 30000) + (35 * cFin + xFin))

/-- Generalized 2-stage cumulative `NatInvAt` heap upper bound (`xRes`-parameterized). -/
@[expose] def pqCanon2HpRes (w nIO cInit cCD cRes cFin xRes xFin mult mOn n kSl0 kSl1 constOn : ℕ)
    (s : ArmSplitNums) (c0 c1 : ℕ) : ℕ :=
  pqCanonHB w nIO + ((70 * (nIO + 1) + 30000) + (35 * cInit + 1000000000)) +
    (30000 + (35 * cCD + 1000000000)) + ((70 * (nIO + 1) + 30000) + (35 * cRes + xRes)) +
    c0 * pqCanonDelta mult mOn n kSl0 kSl1 constOn s 0 +
    c1 * pqCanonDelta mult mOn n kSl0 kSl1 constOn s 1 +
    ((70 * (nIO + 1) + 30000) + (35 * cFin + xFin))

/-- 2-stage cumulative `NatInvAt` heap upper bound at `xRes = 55 * (nIO + 1) + 1700000000`. -/
@[expose] def pqCanon2Hp (w nIO cInit cCD cRes cFin xFin mult mOn n kSl0 kSl1 constOn : ℕ)
    (s : ArmSplitNums) (c0 c1 : ℕ) : ℕ :=
  pqCanon2HpRes w nIO cInit cCD cRes cFin (55 * (nIO + 1) + 1700000000) xFin mult mOn n kSl0 kSl1
    constOn s c0 c1

private theorem q_stepCostBudgetSplitRAM_le_RAM (S : Setup) (b : QueryBudget) (q_off k : ℕ)
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hq : b.q_total = k) :
    (k + 1) * stepCostBudgetSplitRAM S b q_off ≤ (2 * k + 1) * stepCostBudgetRAM S b := by
  unfold stepCostBudgetSplitRAM stepCostBudgetRAM; rw [hq]; dsimp only
  set M_on := min b.q_on k; set M_off := min q_off k
  have hOn : M_on ≤ k := Nat.min_le_right _ _
  have hOff : M_off ≤ k := Nat.min_le_right _ _
  have hDh : min M_on S.N_dh ≤ min k S.N_dh :=
    le_min ((Nat.min_le_left _ _).trans hOn) (Nat.min_le_right _ _)
  have hSess : min M_on S.N_sess_tot ≤ min k S.N_sess_tot :=
    le_min ((Nat.min_le_left _ _).trans hOn) (Nat.min_le_right _ _)
  set CL := 2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)
  have hCL : CL = 587776 := by decide
  have hlog := Nat.log_lt_of_lt_pow (b := 2) (by omega) (by omega : M_off + 2 * M_on + 1 < 2 ^ 4)
  have s1 := Nat.mul_le_mul (Nat.mul_le_mul_left CL (Nat.add_le_add_right hOn 1)) (Nat.add_le_add_right hOn 1)
  have s2 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 15) (Nat.add_le_add_right hOn 1)) (Nat.add_le_add hDh hSess)
  have s3 : (k + 1) * (2 ^ 10 * (M_on + M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot)) ≤
      (2 * k + 1) * (2 ^ 10 * (k + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot)) := by
    have hm : (k + 1) * (2 ^ 10 * (M_on + M_off + 1)) ≤ (2 * k + 1) * (2 ^ 10 * (k + 1)) := by
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by bound_solve : M_on + M_off + 1 ≤ 2 * k + 1))).trans ?_
      exact Nat.le_of_eq (by nat_ring)
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) hm
  have s4 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) (by bound_solve : M_off + M_on ≤ 2 * k))
    (by omega : (Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4 ≤ 8)
  have s5 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) hOff) hOn
  have s6 : 2 ^ 11 * (min M_on S.N_dh) ^ 2 ≤ 2 ^ 11 * (min k S.N_dh) ^ 2 := by
    rw [sq, sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hDh hDh)
  have s7 := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 8) hDh) hSess
  rw [hCL] at s1 ⊢
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> omega

private theorem canon_hp_io_bound {q n nIO m0 m1 kSl0 kSl1 : ℕ}
    (hn : n ≤ nIO) (hm0 : m0 ≤ q) (hm1 : m1 ≤ q) (hkSl : kSl0 + kSl1 + 96 ≤ 500) :
    426 * (nIO + 1) + m0 * ((kSl0 + 78) * (n + 1)) + m1 * ((kSl1 + 18) * (n + 1)) ≤
      500 * ((q + 1) * (nIO + 1)) := by
  have ha := Nat.mul_le_mul hm0 (Nat.mul_le_mul_left (kSl0 + 78) (Nat.add_le_add_right hn 1))
  have hb := Nat.mul_le_mul hm1 (Nat.mul_le_mul_left (kSl1 + 18) (Nat.add_le_add_right hn 1))
  have hab : q * ((kSl0 + 78) * (nIO + 1)) + q * ((kSl1 + 18) * (nIO + 1)) ≤ q * (500 * (nIO + 1)) := by
    rw [show q * ((kSl0 + 78) * (nIO + 1)) + q * ((kSl1 + 18) * (nIO + 1)) =
      q * ((kSl0 + kSl1 + 96) * (nIO + 1)) by nat_ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hkSl)
  have e2 : 500 * (nIO + 1) + q * (500 * (nIO + 1)) = 500 * ((q + 1) * (nIO + 1)) := by nat_ring
  bound_solve

private theorem pqCanon2Hp_base_bound {S : Setup} {b : QueryBudget}
    {w n nIO q_off cInit cCD cRes cFin xFin mult m0 m1 kSl0 kSl1 constOn c0 c1 : ℕ}
    (hw0 : 0 < w) (hn : n ≤ nIO) (hc0 : c0 ≤ m0) (hc1 : c1 ≤ m1)
    (hmult : mult ≤ 11000) (hOn : constOn ≤ 6800050000)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (m0 * (m0 + 1)) +
      50000000 * m1 + 60 * ((m0 + 1) * (n + 1)))
    (s : ArmSplitNums)
    (hFix : 35 * (cInit + cCD + cRes + cFin) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + m0 * s.cOn + m1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    pqCanon2Hp w nIO cInit cCD cRes cFin xFin mult m0 n kSl0 kSl1 constOn s c0 c1 +
        pqCanonTSMax nIO ≤
      ((11000 * stepCostBudgetSplitRAM S b q_off) +
        (4500000000 * (m0 * (m0 + 1)) + 6800050000 * m0 + 8302120005 + 450400000 * m1)) +
      (426 * (nIO + 1) + m0 * ((kSl0 + 78) * (n + 1)) + m1 * ((kSl1 + 18) * (n + 1))) := by
  have hwf := wordsFor_le_nIO_add_one (nIO := nIO) hw0
  have hmon0 := Nat.mul_le_mul_right (pqCanonDelta mult m0 n kSl0 kSl1 constOn s 0) hc0
  have hmon1 := Nat.mul_le_mul_right (pqCanonDelta mult m0 n kSl0 kSl1 constOn s 1) hc1
  have hCostSp : 35 * (cInit + cCD + cRes + cFin) + m0 * (mult * s.cOn) + m1 * (mult * s.cOff) ≤
      11000 * stepCostBudgetSplitRAM S b q_off + 200000000 := by
    have e : mult * (s.cFix + m0 * s.cOn + m1 * s.cOff) =
        mult * s.cFix + (m0 * (mult * s.cOn) + m1 * (mult * s.cOff)) := by nat_ring
    have := Nat.mul_le_mul hmult hSplit; omega
  have hcOn_le : m0 * constOn ≤ 6800050000 * m0 := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hOn
  have hn60 : 60 * (n + 1) ≤ 60 * (nIO + 1) := Nat.mul_le_mul_left 60 (Nat.add_le_add_right hn 1)
  dsimp only [pqCanon2Hp, pqCanon2HpRes, pqCanonHB, pqCanonFB, pqCanonDelta, pqCanonTSMax]
    at hmon0 hmon1 ⊢
  have id_m0 : m0 * ((mult * s.cOn + 4000000000 * (m0 + 1) + kSl0 * (n + 1) + constOn) +
      18 * (n + 1)) + (500000000 * (m0 * (m0 + 1)) + 60 * ((m0 + 1) * (n + 1))) =
      m0 * (mult * s.cOn) + 4500000000 * (m0 * (m0 + 1)) + m0 * constOn +
        60 * (n + 1) + m0 * ((kSl0 + 78) * (n + 1)) := by nat_ring
  have id_m1 : m1 * ((mult * s.cOff + 400000000 + kSl1 * (n + 1) + 400000) + 18 * (n + 1)) +
      50000000 * m1 = m1 * (mult * s.cOff) + 450400000 * m1 + m1 * ((kSl1 + 18) * (n + 1)) := by
    nat_ring
  linarith only [hwf, hmon0, hmon1, hCostSp, hcOn_le, hn60, hxFin, id_m0, id_m1]

private theorem canon_hp_budget_close (S : Setup) (b : QueryBudget) {q_off m0 m1 : ℕ}
    (hq192 : b.q_total ≤ 2 ^ 192) (hm0 : m0 = min b.q_on b.q_total)
    (hm1 : m1 = min q_off b.q_total) :
    11000 * stepCostBudgetSplitRAM S b q_off +
      (4500000000 * (m0 * (m0 + 1)) + 8800000000 * min m0 1 + 160000000 * (m1 * m0) +
        6850050000 * m0 + 8302120005 + 470400000 * m1) ≤
      min (32000 * stepCostBudgetRAM S b) (32000 * stepCostBudgetSplitRAM S b q_off) := by
  have hm0_q : m0 ≤ b.q_total := hm0 ▸ Nat.min_le_right _ _
  have hm1_q : m1 ≤ b.q_total := hm1 ▸ Nat.min_le_right _ _
  have hm_min1 : min m0 1 ≤ 1 := Nat.min_le_right _ _
  refine le_min ?_ ?_
  · have hSmall : ∀ k mul cEx : ℕ, b.q_total = k → 1 ≤ k → k ≤ 3 →
        11000 ≤ mul * (k + 1) → mul * (2 * k + 1) + cEx ≤ 32000 →
        4500000000 * (k * (k + 1)) + 8800000000 + 160000000 * (k * k) +
          6850050000 * k + 8302120005 + 470400000 * k ≤
          cEx * (587776 * (k * (k + 1)) + 587776 * k + 587776) →
        11000 * stepCostBudgetSplitRAM S b q_off +
          (4500000000 * (m0 * (m0 + 1)) + 8800000000 * min m0 1 + 160000000 * (m1 * m0) +
            6850050000 * m0 + 8302120005 + 470400000 * m1) ≤
          32000 * stepCostBudgetRAM S b := by
      intro k mul cEx hk hk1 hk3 hL hR hN
      have hSp := q_stepCostBudgetSplitRAM_le_RAM S b q_off k hk1 hk3 hk
      have hCostU : 11000 * stepCostBudgetSplitRAM S b q_off ≤
          (mul * (2 * k + 1)) * stepCostBudgetRAM S b := by
        have h1 := Nat.mul_le_mul_right (stepCostBudgetSplitRAM S b q_off) hL
        have h2 := Nat.mul_le_mul_left mul hSp
        have e1 : (mul * (k + 1)) * stepCostBudgetSplitRAM S b q_off =
            mul * ((k + 1) * stepCostBudgetSplitRAM S b q_off) := by nat_ring
        have e2 : mul * ((2 * k + 1) * stepCostBudgetRAM S b) =
            (mul * (2 * k + 1)) * stepCostBudgetRAM S b := by nat_ring
        rw [e1] at h1; rw [e2] at h2; exact h1.trans h2
      have hDecU := stepCostBudgetRAM_decomp_full S b
      rw [hk] at hm0_q hm1_q hDecU
      have hq0 := Nat.mul_le_mul hm0_q (Nat.add_le_add_right hm0_q 1)
      have h10 := Nat.mul_le_mul hm1_q hm0_q
      have hDecC := Nat.mul_le_mul_left cEx hDecU
      have hTotR := Nat.mul_le_mul_right (stepCostBudgetRAM S b) hR; rw [Nat.add_mul] at hTotR
      linarith only [hCostU, hq0, h10, hm0_q, hm1_q, hm_min1, hN, hDecC, hTotR]
    by_cases hq0 : b.q_total = 0
    · have hSp := stepCostBudgetSplitRAM_le_two_RAM S b q_off hq192
      simp only [hq0, ↓reduceIte] at hSp
      have hc0_z : m0 = 0 := Nat.eq_zero_of_le_zero (hq0 ▸ hm0_q)
      have hc1_z : m1 = 0 := Nat.eq_zero_of_le_zero (hq0 ▸ hm1_q)
      have hFl := stepCostBudgetRAM_floor S b
      rw [hc0_z, hc1_z]; simp only [Nat.zero_mul, Nat.zero_min, Nat.mul_zero]; linarith only [hSp, hFl]
    · by_cases hq1 : b.q_total = 1
      · exact hSmall 1 5500 15500 hq1 (by decide) (by decide) (by decide) (by decide) (by decide)
      · by_cases hq2 : b.q_total = 2
        · exact hSmall 2 3667 13665 hq2 (by decide) (by decide) (by decide) (by decide) (by decide)
        · by_cases hq3 : b.q_total = 3
          · exact hSmall 3 2750 12750 hq3 (by decide) (by decide) (by decide) (by decide) (by decide)
          · have hq4 : 4 ≤ b.q_total := by omega
            have hSp2 := stepCostBudgetSplitRAM_le_two_RAM S b q_off hq192
            simp only [hq0, ↓reduceIte] at hSp2
            have hDecU := Nat.mul_le_mul_left 10000 (stepCostBudgetRAM_decomp_full S b)
            have h0q := Nat.mul_le_mul hm0_q (Nat.add_le_add_right hm0_q 1)
            have h10q := Nat.mul_le_mul hm1_q (hm0_q.trans (Nat.le_succ _))
            have hq5q : 5 * b.q_total ≤ b.q_total * (b.q_total + 1) := by
              rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hq4)
            linarith only [hSp2, hDecU, h0q, h10q, hm0_q, hm1_q, hm_min1, hq5q, hq4,
              Nat.zero_le (b.q_total * (b.q_total + 1))]
  · have hDecS := stepCostBudgetSplitRAM_decomp_offOn S b q_off
    rw [← hm0, ← hm1] at hDecS
    have hDec21 := Nat.mul_le_mul_left 21000 hDecS
    have hm1_le : min m0 1 ≤ m0 := Nat.min_le_left _ _
    have h2m : 2 * m0 ≤ m0 * (m0 + 1) := by
      cases m0 with
      | zero => decide
      | succ k => rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left (k + 1) (Nat.succ_le_succ (Nat.succ_pos k))
    linarith only [hDec21, hm1_le, h2m, Nat.zero_le (m0 * (m0 + 1)), Nat.zero_le (m1 * m0)]

private theorem canon_hp_sub_close {S : Setup} {b : QueryBudget} {q_off nIO n hp : ℕ}
    (hU : hp + pqCanonTSMax nIO ≤ pqCanonTUnif S b nIO)
    (hS : hp + pqCanonTSMax nIO ≤ pqCanonTSplit S b q_off nIO) :
    hp ≤ pqCanonHm S b q_off nIO n :=
  Nat.le_sub_of_add_le
    ((le_min hU hS).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

private theorem canon2_hp_le_hm_res (S : Setup) (b : QueryBudget)
    {w n nIO q_off cInit cCD cRes cFin xRes xFin mult kSl0 kSl1 constOn c0 c1 : ℕ}
    (hw0 : 0 < w) (hn : n ≤ nIO) (hq192 : b.q_total ≤ 2 ^ 192)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total) (hc0 : c0 ≤ counts 0) (hc1 : c1 ≤ counts 1)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 96 ≤ 500) (hOn : constOn ≤ 6800050000)
    (hxRes : xRes ≤ 55 * (nIO + 1) + 1700000000 +
      8800000000 * min (counts 0) 1 + 50000000 * counts 0 + 20000000 * counts 1)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) +
      50000000 * counts 1 + 60 * ((counts 0 + 1) * (n + 1)))
    (s : ArmSplitNums)
    (hFix : 35 * (cInit + cCD + cRes + cFin) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    pqCanon2HpRes w nIO cInit cCD cRes cFin xRes xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanonHm S b q_off nIO n := by
  have hBase := pqCanon2Hp_base_bound (kSl0 := kSl0) (kSl1 := kSl1)
    hw0 hn hc0 hc1 hmult hOn hxFin s hFix hSplit
  have hstep0 : pqCanon2HpRes w nIO cInit cCD cRes cFin xRes xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanon2Hp w nIO cInit cCD cRes cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 +
        (8800000000 * min (counts 0) 1 + 50000000 * counts 0 + 20000000 * counts 1) := by
    dsimp only [pqCanon2HpRes, pqCanon2Hp]; linarith only [hxRes]
  have hIO := canon_hp_io_bound hn (hc0_eq ▸ Nat.min_le_right _ _) (hc1_eq ▸ Nat.min_le_right _ _) hkSl
  have hBud := canon_hp_budget_close S b hq192 hc0_eq hc1_eq
  refine canon_hp_sub_close ?_ ?_
  · unfold pqCanonTUnif; have := hBud.trans (Nat.min_le_left _ _)
    linarith only [hstep0, hBase, hIO, this, Nat.zero_le (counts 1 * counts 0)]
  · unfold pqCanonTSplit; have := hBud.trans (Nat.min_le_right _ _)
    linarith only [hstep0, hBase, hIO, this, Nat.zero_le (counts 1 * counts 0)]

/-- Master 2-stage `hp ≤ pqCanonHm` headroom theorem. -/
theorem canon2_hp_le_hm (S : Setup) (b : QueryBudget)
    {w n nIO q_off cInit cCD cRes cFin xFin mult kSl0 kSl1 constOn c0 c1 : ℕ}
    (hw0 : 0 < w) (hn : n ≤ nIO) (hq192 : b.q_total ≤ 2 ^ 192)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total) (hc0 : c0 ≤ counts 0) (hc1 : c1 ≤ counts 1)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 96 ≤ 500) (hOn : constOn ≤ 6800050000)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) +
      50000000 * counts 1 + 60 * ((counts 0 + 1) * (n + 1)))
    (s : ArmSplitNums)
    (hFix : 35 * (cInit + cCD + cRes + cFin) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    pqCanon2Hp w nIO cInit cCD cRes cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanonHm S b q_off nIO n :=
  canon2_hp_le_hm_res S b hw0 hn hq192 counts hc0_eq hc1_eq hc0 hc1 hmult hkSl hOn
    (by bound_solve) hxFin s hFix hSplit

private theorem pqCanon1Hp_le_pqCanon2Hp (w nIO cInit cFin xFin mult mOn n kSl0 kSl1 constOn : ℕ)
    (s : ArmSplitNums) (c0 c1 : ℕ) :
    pqCanon1Hp w nIO cInit cFin xFin mult mOn n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanon2Hp w nIO cInit 0 0 cFin xFin mult mOn n kSl0 kSl1 constOn s c0 c1 := by
  dsimp only [pqCanon1Hp, pqCanon2Hp, pqCanon2HpRes]; bound_solve

/-- Master 1-stage `hp ≤ pqCanonHm` headroom theorem. -/
theorem canon1_hp_le_hm (S : Setup) (b : QueryBudget)
    {w n nIO q_off cInit cFin xFin mult kSl0 kSl1 constOn c0 c1 : ℕ}
    (hw0 : 0 < w) (hn : n ≤ nIO) (hq192 : b.q_total ≤ 2 ^ 192)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total) (hc0 : c0 ≤ counts 0) (hc1 : c1 ≤ counts 1)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 96 ≤ 500) (hOn : constOn ≤ 6800050000)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) +
      50000000 * counts 1 + 60 * ((counts 0 + 1) * (n + 1)))
    (s : ArmSplitNums)
    (hFix : 35 * (cInit + cFin) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    pqCanon1Hp w nIO cInit cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanonHm S b q_off nIO n :=
  (pqCanon1Hp_le_pqCanon2Hp _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
    (canon2_hp_le_hm S b hw0 hn hq192 counts hc0_eq hc1_eq hc0 hc1 hmult hkSl hOn hxFin s
      (by simpa using hFix) hSplit)

/-- Scoped 1-stage `pqCanon1HpOffOn ≤ pqCanonHm` headroom theorem (`Auth.sig` / `Auth.gdh`). -/
theorem canon1_hp_le_hm_offOn (S : Setup) (b : QueryBudget)
    {w n nIO q_off cInit cFin xFin mult kSl0 kSl1 constOn c0 c1 : ℕ}
    (hw0 : 0 < w) (hn : n ≤ nIO) (hq192 : b.q_total ≤ 2 ^ 192)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total) (hc0 : c0 ≤ counts 0) (hc1 : c1 ≤ counts 1)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 96 ≤ 500) (hOn : constOn ≤ 6800050000)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) +
      50000000 * counts 1 + 60 * ((counts 0 + 1) * (n + 1)))
    (s : ArmSplitNums)
    (hFix : 35 * (cInit + cFin) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    pqCanon1HpOffOn w nIO cInit cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 ≤
      pqCanonHm S b q_off nIO n := by
  have hBase := pqCanon2Hp_base_bound (cCD := 0) (cRes := 0) (kSl0 := kSl0) (kSl1 := kSl1)
    hw0 hn hc0 hc1 hmult hOn hxFin s (by simpa using hFix) hSplit
  have h12 := pqCanon1Hp_le_pqCanon2Hp w nIO cInit cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1
  have hEqOff : pqCanon1HpOffOn w nIO cInit cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 =
      pqCanon1Hp w nIO cInit cFin xFin mult (counts 0) n kSl0 kSl1 constOn s c0 c1 +
        c1 * (160000000 * counts 0) := by
    dsimp only [pqCanon1HpOffOn, pqCanon1Hp, pqCanonDeltaOffOn, pqCanonDelta]; nat_ring
  have hCrossMon : c1 * (160000000 * counts 0) ≤ 160000000 * (counts 1 * counts 0) := by
    have hm := Nat.mul_le_mul_right (160000000 * counts 0) hc1
    rwa [show counts 1 * (160000000 * counts 0) = 160000000 * (counts 1 * counts 0) by nat_ring]
      at hm
  have hIO := canon_hp_io_bound hn (hc0_eq ▸ Nat.min_le_right _ _) (hc1_eq ▸ Nat.min_le_right _ _) hkSl
  have hBud := canon_hp_budget_close S b hq192 hc0_eq hc1_eq
  refine canon_hp_sub_close ?_ ?_
  · unfold pqCanonTUnif; have := hBud.trans (Nat.min_le_left _ _)
    linarith only [hEqOff, h12, hCrossMon, hBase, hIO, this,
      Nat.zero_le (min (counts 0) 1), Nat.zero_le (counts 0), Nat.zero_le (counts 1)]
  · unfold pqCanonTSplit; have := hBud.trans (Nat.min_le_right _ _)
    linarith only [hEqOff, h12, hCrossMon, hBase, hIO, this,
      Nat.zero_le (min (counts 0) 1), Nat.zero_le (counts 0), Nat.zero_le (counts 1)]

/-- Closed `pqCanon2HpRes ≤ pqCanonHm` for `canonAuShcrR2` at `(shcrXR, shcrXF)`. -/
theorem canonAuShcr_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon2HpRes w (authNIO n) (canonAuShcrR2 S b w hw0).init.cost
      (canonAuShcrR2 S b w hw0).chDone.cost (canonAuShcrR2 S b w hw0).resume.cost
      (canonAuShcrR2 S b w hw0).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).shcrXR
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).shcrXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).shcr c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := shcrAH_inRange S b; have hSp := (canonAuthSplitOK S b).shcr
  have hTc := PqCanonClampIn.redQueriesIn2_clampIn2 _ _ hT
  have := PqCanonClampIn.cost_clampPhase1_le (shcrAuth1KeyKindProgH S b).init
  have := PqCanonClampIn.cost_clampPhase3_le (shcrAuth1KeyKindProgH S b).resume
  have := PqCanonClampIn.cost_clampPhase3_le (shcrAuth1KeyKindProgH S b).finish
  have : PqCanonClampIn.clampTypeCost
      (.prod (_root_.ReductionDsl.PB 1568) (_root_.ReductionDsl.PB 3168)) ≤ 9500 := by decide
  have : PqCanonClampIn.clampTypeCost
      (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 1568)) ≤ 3300 := by decide
  refine canon2_hp_le_hm_res S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide)
    (by dsimp only [canonAuthNatFuels]; exact le_rfl) (by dsimp only [canonAuthNatFuels]; omega)
    (canonAuthSplitNums S b).shcr ?_ hSp.split_le
  dsimp only [canonAuShcrR2, reSampR2]; rw [cost_reSampC, cost_reSampC, cost_reSampC, cost_reSampC]
  have h1 := canonAuPrimC_cost_le _ hTc.init; have h2 := canonAuPrimC_cost_le _ hT.chDone
  have h3 := canonAuPrimC_cost_le _ hTc.resume; have h4 := canonAuPrimC_cost_le _ hTc.finish
  have := hSp.fix_le
  dsimp only [canonAuthPrimR2, CanonComp.mapQueryRed2, canonAuthPrimC,
    PqCanonClampIn.clampIn2] at h1 h2 h3 h4 ⊢; omega

end PqCanonCeiling

/-! ## 4. Ready-to-Call 1-Stage (`natRC`) & 2-Stage (`natRC2`) `PhaseOKG ∧ (touched < B)` Closers -/

section PhaseTouchedClosers

variable {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- `natInitPC` one-shot `PhaseOKG` + `touched < B` closer. -/
theorem natInit_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_init Hm xMax tB tD tS fuel : ℕ) (hB : Hm + tS ≤ B)
    {σ Xt At : Ty S_sig} (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SA : NSerI w enc regLen At []) (hSA : NSerIT SA)
    (cm : Comp O I [Xt] (.prod At σ)) {F : Env [Xt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room) (dec : List Bool → At.denote)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : HB + (tD + tB) ≤ hp_init) (hHm : hp_init ≤ Hm)
    (bs : List Bool) {x : Xt.denote} (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x)
    (htD : ndesSlopeTD LX w bs.length ≤ tD) (htS : ∀ a, 5 + SA.time a + 5 ≤ tS)
    (hOut : ∀ a, dec (SA.bits a) = a) (htB : F (.cons x .nil) ≤ tB)
    (hfuel : (natInitPC hw FB HB room xMax (compLen E EC cm) tD tS LX hLX SA dst).tPre + tB +
      (natInitPC hw FB HB room xMax (compLen E EC cm) tD tS LX hLX SA dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons x .nil)) :
    let pc := natInitPC hw FB HB room xMax (compLen E EC cm) tD tS LX hLX SA dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel (RAMSnapshot.empty numRegs) bs cm
      (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : At.denote × σ.denote) =>
        dec p.1 = z.1 ∧ NatInvAt w enc HB hp_init Hm σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel
          (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natInitPC hw FB HB room xMax (compLen E EC cm) tD tS LX hLX SA dst
  have hlB := hg.toGenOKCF.1 pc.offs pc.dst pc.pre.length
  have hds := desSerOKG_of_desSerOK (Ans := Ans) (cm := cm)
    (natDesSerOK_init_at (I := I) (σ := σ) hw M enc FB HB dst room hp_init Hm xMax
      (compLen E EC cm) tB tD tS LX hLX hnX SA _ hlB dec hW hL hΔ hHm bs hin hxEnc hxOK hxFit htD
      htS hOut)
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq _ bs (.cons x .nil) htB hfuel id _ hds hfits, ?_⟩
  intro out c_end; obtain ⟨-, time, htb, okHT⟩ := hg
  exact natInitPC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_init Hm xMax
    (compLen E EC cm) tB tD tS hB LX hLX hnX SA hSA _ hlB cm (fun _ => True) (fun _ _ => trivial)
    hW hL hΔ hHm (fun a _ => htS a) bs hin hxEnc hxOK hxFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)) fuel

/-- `natHandlePC` (1-stage `step`) one-shot `PhaseOKG` + `touched < B` closer. -/
theorem natStep_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_cur hp_next Hm xMax tB tD tS fuel : ℕ) (hB : Hm + tS ≤ B)
    {σ Qt Rt : Ty S_sig} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (hSR : NSerIT SR)
    (cm : Comp O I [σ, Qt] (.prod Rt σ)) {F : Env [σ, Qt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room) {β : Type} (rd : Rt.denote → β) (dec : List Bool → β)
    (Pser : Rt.denote → Prop) {s : σ.denote} {q : Qt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS) (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s) (bs : List Bool) (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) (htB : F (.cons s (.cons q .nil)) ≤ tB)
    (hfuel : (natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst).tPre + tB +
      (natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil))) :
    let pc := natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm (.cons s (.cons q .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        dec p.1 = rd v.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 v.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst
  have hlB := hg.toGenOKCF.1 pc.offs pc.dst pc.pre.length
  have hds := natDesSerOKG_step_at (I := I) hw M enc Ans FB HB dst room hp_cur hp_next Hm xMax
    (compLen E EC cm) tB tD tS LQ hLQ hnQ SR _ hlB cm rd dec Pser hPG hW hL hΔ hHm htS hOut hinv
    hin hqEnc hqOK hqFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons q .nil)) htB hfuel id _
    hds hfits, ?_⟩
  intro out c_end; obtain ⟨-, time, htb, okHT⟩ := hg
  exact natHandlePC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur hp_next
    Hm xMax (compLen E EC cm) tB tD tS hB LQ hLQ hnQ SR hSR _ hlB cm Pser hPG hW hL hΔ hHm htS
    snap hsnap_tch hinv bs hin hqEnc hqOK hqFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)) fuel

/-- `natHandlePC` (2-stage `post`) one-shot `PhaseOKG` + `touched < B` closer. -/
theorem natPost_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_cur hp_next Hm xMax tB tD tS fuel : ℕ) (hB : Hm + tS ≤ B)
    {σ Qt Rt : Ty S_sig} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (hSR : NSerIT SR)
    (cm : Comp O I [σ, Qt] (.prod Rt σ)) {F : Env [σ, Qt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room) {β : Type} (rd : Rt.denote → β) (dec : List Bool → β)
    (Pser : Rt.denote → Prop) {s : σ.denote} {q : Qt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS) (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s) (bs : List Bool) (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) (htB : F (.cons s (.cons q .nil)) ≤ tB)
    (hfuel : (natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst).tPre + tB +
      (natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil))) :
    let pc := natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm (.cons s (.cons q .nil))
      (fun p => (rd p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : β × σ.denote) =>
        dec p.1 = z.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst
  have hlB := hg.toGenOKCF.1 pc.offs pc.dst pc.pre.length
  have hds := natDesSerOKG_post_at (I := I) hw M enc Ans FB HB dst room hp_cur hp_next Hm xMax
    (compLen E EC cm) tB tD tS LQ hLQ hnQ SR _ hlB cm rd dec Pser hPG hW hL hΔ hHm htS hOut hinv
    hin hqEnc hqOK hqFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons q .nil)) htB hfuel
    (fun p => (rd p.1, p.2)) _ hds hfits, ?_⟩
  intro out c_end; obtain ⟨-, time, htb, okHT⟩ := hg
  exact natHandlePC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur hp_next
    Hm xMax (compLen E EC cm) tB tD tS hB LQ hLQ hnQ SR hSR _ hlB cm Pser hPG hW hL hΔ hHm htS
    snap hsnap_tch hinv bs hin hqEnc hqOK hqFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)) fuel

/-- `natFinishPC` (1-stage `fin`) one-shot `PhaseOKG` + `touched < B` closer. -/
theorem natFin_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_cur Hm xMax tB tD tS fuel : ℕ) (hB : Hm + tS ≤ B)
    {σ Bt Ot : Ty S_sig} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w enc regLen Ot []) (hSO : NSerIT SO)
    (cm : Comp O I [σ, Bt] Ot) {F : Env [σ, Bt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room) (dec : List Bool → Ot.denote) (Pser : Ot.denote → Prop)
    {s : σ.denote} {b : Bt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS) (hOut : ∀ o, Pser o → dec (SO.bits o) = o)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s) (bs : List Bool) (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) (htB : F (.cons s (.cons b .nil)) ≤ tB)
    (hfuel : (natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst).tPre + tB +
      (natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil))) :
    let pc := natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm (.cons s (.cons b .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst
  have hlB := hg.toGenOKCF.1 pc.offs pc.dst pc.pre.length
  have hds := natDesSerOKG_fin_at (I := I) hw M enc Ans FB HB dst room hp_cur Hm xMax
    (compLen E EC cm) tB tD tS LB hLB hnB SO _ hlB cm dec Pser hPG hW hL hΔ htS hOut hinv hin
    hbEnc hbOK hbFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons b .nil)) htB hfuel id _
    hds hfits, ?_⟩
  intro out c_end; obtain ⟨-, time, htb, okHT⟩ := hg
  exact natFinishPC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur Hm xMax
    (compLen E EC cm) tB tD tS hB LB hLB hnB SO hSO _ hlB cm Pser hPG hW hL hΔ htS snap hsnap_tch
    hinv bs hin hbEnc hbOK hbFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)) fuel

/-- `natCdPC` (2-stage `chDone`) one-shot `PhaseOKG` + `touched < B` closer. -/
theorem natCD_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_cur hp_next Hm xMax tB tD tS fuel : ℕ) (hB : Hm + tS ≤ B)
    {σ Bt Ct : Ty S_sig} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SC : NSerI w enc regLen Ct []) (hSC : NSerIT SC)
    (cm : Comp O I [σ, Bt] Ct) {F : Env [σ, Bt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room) (dec : List Bool → Ct.denote) (Pser : Ct.denote → Prop)
    {s : σ.denote} {b : Bt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ c, Pser c → 5 + SC.time c + 5 ≤ tS) (hOut : ∀ c, Pser c → dec (SC.bits c) = c)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s) (bs : List Bool) (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) (htB : F (.cons s (.cons b .nil)) ≤ tB)
    (hfuel : (natCdPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SC dst).tPre + tB +
      (natCdPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SC dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil))) :
    let pc := natCdPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SC dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm (.cons s (.cons b .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : Ct.denote) =>
        dec p.1 = c ∧ NatInvAt w enc HB hp_next Hm σ p.2 s) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natCdPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SC dst
  have hlB := hg.toGenOKCF.1 pc.offs pc.dst pc.pre.length
  have hds := natDesSerOKG_cd_at (I := I) hw M enc Ans FB HB dst room hp_cur hp_next Hm xMax
    (compLen E EC cm) tB tD tS LB hLB hnB SC _ hlB cm dec Pser hPG hW hL hΔ hHm htS hOut hinv hin
    hbEnc hbOK hbFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons b .nil)) htB hfuel id _
    hds hfits, ?_⟩
  intro out c_end; obtain ⟨-, time, htb, okHT⟩ := hg
  exact natCdPC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur hp_next Hm
    xMax (compLen E EC cm) tB tD tS hB LB hLB hnB SC hSC _ hlB cm Pser hPG hW hL hΔ hHm htS snap
    hsnap_tch hinv bs hin hbEnc hbOK hbFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)) fuel

/-- `natResPC` (2-stage `resume`) one-shot `PhaseOKG` + `touched < B` closer. -/
theorem natRes_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_cur hp_next Hm xMax tB tD tS fuel : ℕ) (hB : Hm + tS ≤ B)
    {σ π Yt Rt : Ty S_sig} (LY : Lay Yt) (hLY : LayW w LY) (hnY : NoListLay LY = true)
    (SR : NSerI w enc regLen Rt []) (hSR : NSerIT SR)
    (cm : Comp O I [σ, π, Yt] (.prod Rt σ)) {F : Env [σ, π, Yt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room) {β : Type} (rd : Rt.denote → β) (dec : List Bool → β)
    (Pser : Rt.denote → Prop) {pv : π.denote} {s : σ.denote} {y : Yt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons pv (.cons y .nil)))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS) (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm (.prod π σ) snap (pv, s))
    (bs : List Bool) (hin : InOK w HB bs)
    (hyEnc : bs = layEnc enc LY y) (hyOK : LayOK enc LY y) (hyFit : ValFitsW w enc Yt y)
    (htD : ndesSlopeTD LY w bs.length ≤ tD) (htB : F (.cons s (.cons pv (.cons y .nil))) ≤ tB)
    (hfuel : (natResPC hw FB room xMax (compLen E EC cm) tD tS LY hLY SR dst).tPre + tB +
      (natResPC hw FB room xMax (compLen E EC cm) tD tS LY hLY SR dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons pv (.cons y .nil)))) :
    let pc := natResPC hw FB room xMax (compLen E EC cm) tD tS LY hLY SR dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm
      (.cons s (.cons pv (.cons y .nil))) (fun p => (rd p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : β × σ.denote) =>
        dec p.1 = z.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natResPC hw FB room xMax (compLen E EC cm) tD tS LY hLY SR dst
  have hlB := hg.toGenOKCF.1 pc.offs pc.dst pc.pre.length
  have hds := natDesSerOKG_res_at (I := I) hw M enc Ans FB HB dst room hp_cur hp_next Hm xMax
    (compLen E EC cm) tB tD tS LY hLY hnY SR _ hlB cm rd dec Pser hPG hW hL hdst hΔ hHm htS hOut
    hinv hin hyEnc hyOK hyFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons pv (.cons y .nil))) htB
    hfuel (fun p => (rd p.1, p.2)) _ hds hfits, ?_⟩
  intro out c_end; obtain ⟨-, time, htb, okHT⟩ := hg
  exact natResPC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur hp_next Hm
    xMax (compLen E EC cm) tB tD tS hB LY hLY hnY SR hSR _ hlB cm Pser hPG hW hL hdst hΔ hHm htS
    snap hsnap_tch hinv bs hin hyEnc hyOK hyFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)) fuel

/-- `natFin2PC` (2-stage `fin`) one-shot `PhaseOKG` + `touched < B` closer. -/
theorem natFin2_phaseOKG_and_touched_at
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_cur Hm xMax tB tD tS fuel : ℕ) (hB : Hm + tS ≤ B)
    {σ Bt Yt Ot : Ty S_sig} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY)
    (hnBY : NoListLay LBY = true) (SO : NSerI w enc regLen Ot []) (hSO : NSerIT SO)
    (cm : Comp O I [σ, Bt, Yt] Ot) {F : Env [σ, Bt, Yt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room) (dec : List Bool → Ot.denote) (Pser : Ot.denote → Prop)
    {s : σ.denote} {b : Bt.denote} {y : Yt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b (.cons y .nil)))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS) (hOut : ∀ o, Pser o → dec (SO.bits o) = o)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s) (bs : List Bool) (hin : InOK w HB bs)
    (hbyEnc : bs = layEnc enc LBY (b, y)) (hbyOK : LayOK enc LBY (b, y))
    (hbyFit : ValFitsW w enc (.prod Bt Yt) (b, y))
    (htD : ndesSlopeTD LBY w bs.length ≤ tD) (htB : F (.cons s (.cons b (.cons y .nil))) ≤ tB)
    (hfuel : (natFin2PC hw FB room xMax (compLen E EC cm) tD tS LBY hLBY SO dst).tPre + tB +
      (natFin2PC hw FB room xMax (compLen E EC cm) tD tS LBY hLBY SO dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b (.cons y .nil)))) :
    let pc := natFin2PC hw FB room xMax (compLen E EC cm) tD tS LBY hLBY SO dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm
      (.cons s (.cons b (.cons y .nil))) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natFin2PC hw FB room xMax (compLen E EC cm) tD tS LBY hLBY SO dst
  have hlB := hg.toGenOKCF.1 pc.offs pc.dst pc.pre.length
  have hds := natDesSerOKG_fin2_at (I := I) hw M enc Ans FB HB dst room hp_cur Hm xMax
    (compLen E EC cm) tB tD tS LBY hLBY hnBY SO _ hlB cm dec Pser hPG hW hL hdst hΔ htS hOut hinv
    hin hbyEnc hbyOK hbyFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons b (.cons y .nil))) htB
    hfuel id _ hds hfits, ?_⟩
  intro out c_end; obtain ⟨-, time, htb, okHT⟩ := hg
  exact natFin2PC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur Hm xMax
    (compLen E EC cm) tB tD tS hB LBY hLBY hnBY SO hSO _ hlB cm Pser hPG hW hL hdst hΔ htS snap
    hsnap_tch hinv bs hin hbyEnc hbyOK hbyFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)) fuel

/-- `natPrePC` (2-stage `handlePre`) one-shot `PhaseOKG` + `touched < B` closer. -/
theorem natPre_phaseOKG_and_touched_at
    {κ : Type} {G_sp : OracleSpec κ} {Cd : GameCodec S_sig G_sp}
    {rIn aIn aOut ch rIn2 out : Ty S_sig}
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G_sp Cd rIn aIn aOut ch rIn2 out)
    (game : GameWireCodec G_sp) (cCh : WireCodec ch.denote)
    (FB HB dst room hp_cur hp_next₁ hp_next₂ Hm xMax tB tD tS fuel : ℕ) (hB : Hm + tS ≤ B)
    (LQ : Lay Cd.Q) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (rSer : NSerI w enc regLen Cd.R [true]) (hrSer : NSerIT rSer)
    (chSer : NSerI w enc regLen ch [true]) (hchSer : NSerIT chSer)
    {F : Env [R.σ, Cd.Q] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC R.handlePre)
      (compLen E EC R.handlePre) (compReq E EC R.handlePre) F R.handlePre)
    (hreq : compReq E EC R.handlePre ≤ room) (Pser : (Ty.sum Cd.R ch).denote → Prop)
    {t : κ} {s : R.σ.denote}
    (hPGL : ∀ r s', .inl (r, s') ∈ gsupp I Ans
      (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → Pser (.inl r))
    (hPGR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp I Ans
      (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → Pser (.inr c))
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ₁ : hp_cur + (tD + tB + 2) ≤ hp_next₁) (hHm₁ : hp_next₁ ≤ Hm)
    (hΔ₂ : hp_cur + (tD + tB + 2) ≤ hp_next₂) (hHm₂ : hp_next₂ ≤ Hm)
    (htSL : ∀ r, Pser (.inl r) → 30 + rSer.time r ≤ tS)
    (htSR : ∀ c, Pser (.inr c) → 30 + chSer.time c ≤ tS)
    (hOutL : ∀ r, Pser (.inl r) → game.decR t (rSer.bits r) = Cd.rdec t r)
    (hOutR : ∀ c, Pser (.inr c) → cCh.decodeOut (chSer.bits c) = c)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm R.σ snap s) (hin : InOK w HB (game.encQ t))
    (hqEnc : game.encQ t = layEnc enc LQ (Cd.qenc t)) (hqOK : LayOK enc LQ (Cd.qenc t))
    (hqFit : ValFitsW w enc Cd.Q (Cd.qenc t))
    (htD : ndesSlopeTD LQ w (game.encQ t).length ≤ tD)
    (htB : F (.cons s (.cons (Cd.qenc t) .nil)) ≤ tB)
    (hfuel : (natPrePC hw FB room xMax (compLen E EC R.handlePre) tD tS LQ hLQ rSer chSer dst).tPre
      + tB +
      (natPrePC hw FB room xMax (compLen E EC R.handlePre) tD tS LQ hLQ rSer chSer dst).tSuf + 1 ≤
      fuel)
    (hfits : compFitsW w enc Ans R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) :
    let pc := natPrePC hw FB room xMax (compLen E EC R.handlePre) tD tS LQ hLQ rSer chSer dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc R.handlePre) fuel snap (game.encQ t) R.handlePre
      (.cons s (.cons (Cd.qenc t) .nil)) id
      (PreRel R t game cCh (NatInvAt w enc HB hp_next₁ Hm R.σ)
        (fun sn pv s' => NatInvAt w enc HB hp_next₂ Hm (.prod R.π R.σ) sn (pv, s'))) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc R.handlePre) fuel snap
          (game.encQ t)) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natPrePC hw FB room xMax (compLen E EC R.handlePre) tD tS LQ hLQ rSer chSer dst
  have hlB := hg.toGenOKCF.1 pc.offs pc.dst pc.pre.length
  have hds := natDesSerOKG_pre_at (I := I) hw M enc Ans R game cCh FB HB dst room hp_cur hp_next₁
    hp_next₂ Hm xMax (compLen E EC R.handlePre) tB tD tS LQ hLQ hnQ rSer chSer _ hlB Pser hPGL hPGR
    hW hL hΔ₁ hHm₁ hΔ₂ hHm₂ htSL htSR hOutL hOutR hinv hin hqEnc hqOK hqFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap (game.encQ t)
    (.cons s (.cons (Cd.qenc t) .nil)) htB hfuel id _ hds hfits, ?_⟩
  intro out c_end; obtain ⟨-, time, htb, okHT⟩ := hg
  exact natPrePC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur hp_next₁
    hp_next₂ Hm xMax (compLen E EC R.handlePre) tB tD tS hB LQ hLQ hnQ rSer hrSer chSer hchSer _
    hlB R.handlePre cCh.decodeOut Pser hPGL hPGR hOutR hW hL hΔ₁ hHm₁ hΔ₂ hHm₂ htSL htSR snap
    hsnap_tch hinv (game.encQ t) hin hqEnc hqOK hqFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)) fuel

/-- Convenience `WireIso` `supportAnsAt` `< B` phase wrapper. -/
theorem touched_lt_of_phaseOKG_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) {B w : ℕ} {M : RAMMacros}
    {enc : (b : S_sig.Base) → S_sig.den b → List Bool} {Ans : AnsPred I}
    {p : RAMProgram numRegs} {fuel : ℕ} {ansW : W.Domain → ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S_sig)} {t : Ty S_sig} {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type}
    {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hSA : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), ShortAnsAt W ansW (e.toQ ⟨g, x⟩) a' →
      Ans g x (e.ansBack ⟨g, x⟩ a'))
    (htch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportAnsAt (spec := W) ansW
        (ramRunPhase (spec := W) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  fun ho => htch (supportAnsAt_wireIso_sub_ans_of_phaseOKG e w M enc Ans p fuel ansW snap bs cm ρ m
    Rel hOK hSA ho)

end PhaseTouchedClosers

/-! ## 5. Concrete `Setup` & `QueryBudget` Witnesses -/

section RegimeWitnesses

/-- Concrete realistic `Setup` witness (`1024` identities, `SetupFits32`). -/
@[expose] def pqCanonWitnessSetup : Setup :=
  { N_id := 1024, N_recv := 16, N_opk := 64, N_no_opk := 16, N_send_opk := 64, N_send_no_opk := 16 }

/-- Concrete Regime B `QueryBudget` (`q_total = 2 ^ 30`, `q_ro = 2 ^ 30`, `q_on = 2 ^ 16`). -/
@[expose] def pqCanonWitnessBudgetB : QueryBudget :=
  { q_ro := 2 ^ 30, q_roRoot := 0, q_total := 2 ^ 30, q_on := 2 ^ 16 }

theorem pqCanonWitnessSetup_fits32 : SetupFits32 pqCanonWitnessSetup := by
  unfold SetupFits32 pqCanonWitnessSetup; decide

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
