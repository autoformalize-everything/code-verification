/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness  -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.Kyber1024Delta
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrFits
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.Session.SpkSessCodec

/-! # `#3` (`PQ-KI-RES-shcr`) & `#13` (`PQ-KI-SIM-shcr`) End-to-End Headlines (`PqCanonKiShcrHeadline`) -/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcr1KeyKindHandlePostCH
  shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (shcrKindChDoneC
  shcrKindFinishC shcrKindStTy)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (shcrYOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (guardedQueriesWithin_mono
  phaseOKG_where_halts_and_sub_guarded)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BShpOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2 pqAuthPrimWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (canonKeyIndHeadlineRedsT
  canonKeyIndHeadlineRedsT_shcr_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrFits (PostHon
  kiShcr_fitsW_and_reach_init kiShcr_phase_handle_both kiShcr_phase_res)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkDef (KiAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (evalRAMPhase_honest_wireIso)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_map_id
  phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (Arm2PhaseFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (evalRAMPhase_honest_of_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm2ChainHonest Arm2QueryCap
  canonKeyIndHeadlineFuels canonKeyIndHeadlineReds canonKeyIndHeadlineReds_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (arm2ChainHonest_of_leaves
  canonSpace shcrIn₁_fit shcrIn₂_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms (L_ki)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (kiPauseShp stShpHon)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX (KiShcrStrongPhasesQAt kiIn2
  kiQArg kiShcrGs kiShcrPh kiShcrRd kiShcrW kiUpd)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (KiPrimInlTag
  compQFit_of_queriesIn kiShcr_honestAns_to_nativeAnsA kiShcr_hw0
  kiShcr_shortAns_to_nativeAnsA queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (KiShcrWidthHyps
  keyIndRdec_honest_encode_len_le kiShcrNBase kiShcrNTop kiShcr_noDh_post kiShcr_noDh_pre
  kiShcr_noDh_res)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal (KiHonPull KiTch KiTchLt
  KiTchR kiShcr_queries_at kiShcr_strongPhasesQ_at kiShcr_touched_at)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps (ki_shcr_queryCaps_of_kernelSim2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped clampBudget
  pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (canonKiShcrHNatRC2Of
  keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (KeyIndAdvOK PrimAnsHonest
  ShcrIn₁Honest ShcrIn₂Honest UnboundedSide isGameKind isQueryBoundP_mono_pred
  keyIndBoundedAdv_advGameBounded keyIndNIO pqPrimAnsBudget supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (allGameQueries_of_fit)
open MainSecurity (RAMProgram RAMSnapshot ShortAnsAt evalRAMPhase ramRunPhase)
open MainSecurity.RAMBound (AllGameQueriesFit)
open ReductionDsl (Comp pqAtomicOps pqKeyIndCodec)
open SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KeyIndAdversary Primitives
  QueryBudget Setup keyIndSpec primSpec)
open SignalPqxdh.Security (keyIndKindCounts primQueryBudget)
open SignalPqxdh.Security.RAM (keyIndGame ramWireMin shcrWire)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMCfg RAMMacros)
open _root_.ReductionDsl (Env)
open _root_.SignalPqxdh (primQueryBudget)

private abbrev KiShortSA {w : ℕ} (hw0 : 0 < w) :=
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ)

private abbrev KiShortPred {w : ℕ} (hw0 : 0 < w) : AnsPred (kiPrJ w hw0) :=
  fun g x y => KiShortSA hw0 ⟨g, x⟩ y ∧ KiAns hw0 g x y

private abbrev KiRun {w : ℕ} (hw0 : 0 < w) (p : RAMProgram numRegs) (T : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) :=
  @ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec _ w MainSecurity.RAMMacros.none p T snap bs

attribute [local irreducible] shcr1KeyKindInitC shcr1KeyKindHandlePreCH shcrKindChDoneC
  shcr1KeyKindResumeCH shcr1KeyKindHandlePostCH shcrKindFinishC

private theorem evalRAMPhase_honest_where_ki {w : ℕ} (hw0 : 0 < w) {p T snap bs Γ t}
    {cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t} {ρ β m Rel}
    (hOK : kiShcrPh hw0 p T snap bs cm ρ (β := β) m Rel) (hQin : QueriesIn (KiPrimInlTag tightWidths) cm)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hRel : ∀ out c v, some (out, c) ∈ supportWhere (wireAnsPred (KiAns hw0)) (KiRun hw0 p T snap bs) →
      v ∈ supportWhere (KiHonPull hw0) (wireEval cm ρ) → v ∈ kiShcrGs hw0 cm ρ →
      Rel (out, ⟨c.data, c.touched⟩) (m v) → post out ⟨c.data, c.touched⟩) :
    ∀ pr ∈ supportHonest PrimAnsHonest (evalRAMPhase (spec := primSpec) w MainSecurity.RAMMacros.none p T snap bs),
      post pr.1 pr.2 := by
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  exact evalRAMPhase_honest_wireIso (kiPrWS w hw0).wireIso (KiHonPull hw0) PrimAnsHonest (fun _ a ha => ⟨a, ha, rfl⟩)
    (evalRAMPhase_honest_of_where w MainSecurity.RAMMacros.none p T snap bs _ _ (fun _ _ h => h) post fun o ho =>
      let ⟨hoAns, out, c, hsome, _, _, v, hvw, hvg, hrel⟩ :=
        phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w MainSecurity.RAMMacros.none sEnc (KiAns hw0)
          (fun g _ => KiPrimInlTag tightWidths g) p T (cm.queries (fun _ => 1) (fun _ => 0))
          snap bs cm ρ m Rel hOK (KiHonPull hw0)
          (fun g x _ hq ⟨a, ha, he⟩ => he ▸ kiShcr_honestAns_to_nativeAnsA hw0 g x a hq ha)
          (wireEval_queriesWithin _ _ (fun _ => 1) (fun _ => 0) cm ρ (compQFit_of_queriesIn _ cm hQin ρ)) o ho
      ⟨out, c, hsome, hRel out c v (hsome ▸ hoAns) hvw hvg hrel⟩)

private theorem kiShcr_chainHonest_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ_min : ramWireMin ≤ nQ) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n) :
    Arm2ChainHonest S b w nQ (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (kiShcrW S) (canonKeyIndHeadlineReds S b w n).shcr := by
  let hw0 : 0 < w := kiShcr_hw0 h.hw64
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  let F := canonKeyIndHeadlineFuels S b n
  let QK := pqCanonQKind S b b.q_ro
  let W := kiShcrW S
  let G := keyIndGame S
  let KC := keyIndKindCounts b
  let nIO := keyIndNIO n
  let Rd := kiShcrRd S b hw0
  let B := canonSpace S b b.q_ro nIO
  let R0 := clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)
  let StH := BShpOK L_ki shcrKindStTy stShpHon
  let PvH := BShpOK L_ki _ (kiPauseShp 64)
  let QDom : ∀ g : (kiPrJ w hw0).Tag, ((kiPrJ w hw0).dom g).denote → Prop := fun g _ => KiPrimInlTag tightWidths g
  let P0 : KiShcrStrongPhasesQAt S b h.hw64 hw0 n nQ := kiShcr_strongPhasesQ_at h hnQ hnQ_io
  let PF : Arm2PhaseFacts b w nQ nIO KC W (fun _ => True) 35 sEnc (KiAns hw0) (pqEMF w)
      (pqECNatAuthPrim w hw0 keyIndAnsCap) Rd (canonKiShcrHNatRC2Of S b h.hw64 n F) F.shcrKsPre F.shcrKsPost :=
    { Inv₁ := P0.Inv₁, Reach₁ := P0.Reach₁, InvD := P0.InvD, ReachD := P0.ReachD
      InvP := P0.InvP, ReachP := P0.ReachP, Inv₂ := P0.Inv₂, Reach₂ := P0.Reach₂
      init := fun x hx => phaseOKG_rel_mono (fun _ _ p => p.2) (P0.init x hx), reachInit := P0.reachInit
      cd := fun k r sn s hI hR c _ => P0.cd k r sn s hI hR c
      reachCD := fun k r s c _ hR v hv => ⟨trivial, P0.reachCD k r s c hR v hv⟩
      done := fun c sn s hI hR x₂ hx₂ => phaseOKG_rel_mono (fun _ _ _ => trivial) (P0.done c sn s hI hR x₂ hx₂)
      pre := P0.pre
      reachPre := fun k r s t kk hk hr hq hR v hv =>
        match v, P0.reachPre k r s t kk hk hr hq hR v hv with | .inl _, hp => hp | .inr _, hp => ⟨trivial, hp⟩
      res := fun r t sn pv s hI hR x₂ hx₂ => phaseOKG_rel_mono (fun _ _ p => p.2) (phaseOKG_map_id (P0.res r t sn pv s hI hR x₂ hx₂))
      reachRes := P0.reachRes
      postFin := fun x₂ k r sn s hI hR c _ => phaseOKG_rel_mono (fun _ _ _ => trivial) (P0.postFin x₂ k r sn s hI hR c)
      post := fun x₂ k r sn s t kk hk hr hq hI hR =>
        phaseOKG_rel_mono (fun _ _ p => p.2) (phaseOKG_map_id (P0.post x₂ k r sn s t kk hk hr hq hI hR))
      reachPost := P0.reachPost }
  have hNT : kiShcrNBase S b + 40000 ≤ kiShcrNTop S b := Nat.add_le_add_left (by omega) _
  let GQ := GuardedQueriesWithin (kiPrJ w hw0) (KiShortPred hw0) QDom (fun _ => 1)
  have hQ := fun {Γ u} (c : Comp pqAtomicOps _ Γ u) => queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) c
  have hQF := fun {Γ u} (c : Comp pqAtomicOps _ Γ u) ρ => compQFit_of_queriesIn (KiAns hw0) _ (hQ c) ρ
  have hGQ := fun {Γ u} {cm : Comp pqAtomicOps (kiPrJ w hw0) Γ u} {ρ Q} qi hle =>
    guardedQueriesWithin_mono (I₁ := kiPrJ w hw0) (KiShortPred hw0) QDom (fun _ => 1) (r₂ := Q)
      (hle := hle) (h := wireEval_queriesWithin _ _ (fun _ => 1) (fun _ => 0) cm ρ (compQFit_of_queriesIn _ cm qi ρ))
  obtain ⟨tI, tCD, tDone, tPre, tRes, tPF, tPost⟩ := kiShcr_touched_at h hnQ hnQ_io
  obtain ⟨qI, qCD, qFin, qRes, qPre0, qPost0, qKind1⟩ := kiShcr_queries_at S b hw0 (KiShortPred hw0) QDom
  have mkRun : ∀ {p T Q sn bs Γ t} {cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t} {ρ β m Rel Post},
      kiShcrPh hw0 p T sn bs cm ρ (β := β) m Rel → GQ Q (wireEval cm ρ) → KiTch hw0 p T sn bs Post →
      ∀ o ∈ supportWhere (KiShortSA hw0) (KiRun hw0 p T sn bs), ∀ out c, o = some (out, c) → c.queries ≤ Q ∧ Post out c :=
    fun hOK hGQ' hP o ho out c hoc => by
      obtain ⟨hoAns, _, _, hsome, -, hcq, -, -, _⟩ :=
        phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w MainSecurity.RAMMacros.none sEnc (KiAns hw0) QDom
          _ _ _ _ _ _ _ _ _ hOK _ (kiShcr_shortAns_to_nativeAnsA hw0) hGQ' o ho
      rw [hoc] at hsome hoAns
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
      exact ⟨hcq, hP hoAns⟩
  have mkK : ∀ {kk : Fin 2} {t : (keyIndSpec S).Domain} {α} {oa : OracleComp (unifSpec + wireSpec (kiPrJ w hw0)) α},
      G.kind t = kk.val → GQ (QK 0) oa → (G.kind t = 1 → GQ (QK 1) oa) → GQ (QK kk) oa :=
    fun {kk _ _ _} hk h0 h1 => (by omega : kk = 0 ∨ kk = 1).elim (fun e => e ▸ h0) (fun e => e ▸ h1 (hk.trans (congrArg Fin.val e)))
  rw [canonKeyIndHeadlineReds_of_ge64 S b h.hw64 n]
  cases Subsingleton.elim (by omega : 0 < w) hw0
  refine arm2ChainHonest_of_leaves
    (PF.toPhaseLeavesQ
      ⟨fun _ _ => hQF _ _, fun _ _ _ _ _ _ _ _ => hQF _ _,
       fun _ _ _ _ _ _ _ => hQF _ _, fun _ _ _ _ _ _ _ _ _ _ _ => hQF _ _,
       fun _ _ _ _ _ _ _ _ _ => hQF _ _, fun _ _ _ _ _ _ _ _ _ => hQF _ _,
       fun _ _ _ _ _ _ _ _ _ _ _ _ => hQF _ _⟩
      { sa := kiShcr_shortAns_to_nativeAnsA hw0
        runI := fun x hx => mkRun (P0.init x hx) (hGQ (hQ R0.init) qI) fun ha => ⟨tI x hx ha, (), _, rfl⟩
        runCD := fun k r sn s hs hr hT c _ =>
          mkRun (P0.cd k r sn s hs hr c) (hGQ (hQ R0.chDone) qCD) (tCD k r sn s hs hr hT c)
        runDone := fun c sn s hs hr hT _ y hy =>
          mkRun (P0.done c sn s hs hr y hy) (hGQ (hQ R0.finish) qFin) (tDone c sn s hs hr hT y hy)
        runPre := fun k r sn s t kk hk hr' hq hs hr hT =>
          mkRun (P0.pre k r sn s t kk hk hr' hq hs hr)
            (mkK hk (hGQ (hQ R0.handlePre) qPre0) (fun h1 => (qKind1 s t h1).1))
            (tPre k r sn s t kk hk hr' hq hs hr hT)
        runRes := fun r t sn pv s hs hr hT _ y hy =>
          mkRun (P0.res r t sn pv s hs hr y hy) (hGQ (hQ R0.resume) qRes) (tRes r t sn pv s hs hr hT y hy)
        runPostFin := fun y k r sn s hs hr hT _ c _ =>
          mkRun (P0.postFin y k r sn s hs hr c) (hGQ (hQ R0.finish) qFin) (tPF y k r sn s hs hr hT c)
        runPost := fun y k r sn s t kk hk hr' hq hs hr hT _ =>
          mkRun (P0.post y k r sn s t kk hk hr' hq hs hr)
            (mkK hk (hGQ (hQ R0.handlePost) qPost0) (fun h1 => (qKind1 s t h1).2))
            (tPost y k r sn s t kk hk hr' hq hs hr hT) }) ?_
  let H₁' := fun k r sn => KiTchLt B sn ∧ ∃ s, P0.Inv₁ k r sn s ∧ P0.Reach₁ k r s ∧ StH s
  let H₂' := fun k r sn => KiTchLt B sn ∧ ∃ y, kiIn2 S n y ∧ ∃ s, P0.Inv₂ y k r sn s ∧ P0.Reach₂ y k r s ∧ StH s
  have hH2 := fun s {t : (keyIndSpec S).Domain} (hq : (G.encQ t).length ≤ nQ) =>
    kiShcr_phase_handle_both h hw0 hnQ le_rfl hNT s hq
  have hOut2 := fun {p T sn bs Γ} {cm : Comp pqAtomicOps (kiPrJ w hw0) Γ (.prod (pqKeyIndCodec S).R shcrKindStTy)}
      {ρ t y k' r'} (hfit : kiIn2 S n y)
      (hOK : kiShcrPh hw0 p T sn bs cm ρ (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
        (fun p q => G.decR t p.1 = q.1 ∧ P0.Inv₂ y k' r' p.2 q.2))
      (qi : QueriesIn (KiPrimInlTag tightWidths) cm) (hT1 : KiTch hw0 p T sn bs (KiTchR S t B))
      (hGR : ∀ v ∈ kiShcrGs hw0 cm ρ, Native.PqPhaseLaySer.NoDhSecretsKeyInd v.1 ∧ P0.Reach₂ y k' r' v.2)
      (hHon : ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval cm ρ), PostHon S v) =>
    evalRAMPhase_honest_where_ki hw0 hOK qi
      (fun out sn' => out = MainSecurity.BitCodec.encode (G.decR t out) ∧ out.length ≤ nQ ∧ H₂' k' r' sn')
      fun _ _ v hoAns hvw hvg hrel =>
        let ⟨ht1, heq⟩ := hT1 hoAns
        let ⟨hno, hr2⟩ := hGR v hvg
        let ⟨hresp, hsH⟩ := hHon v hvw
        ⟨heq, (hrel.1 ▸ heq) ▸ keyIndRdec_honest_encode_len_le hnQ_min t hno hresp, ht1, y, hfit, v.2, hrel.2, hr2, hsH⟩
  exact
    { H₁ := H₁', H₂ := H₂'
      HP := fun r _ t sn => KiTchLt B sn ∧ ∃ pv s, P0.InvP r t sn pv s ∧ P0.ReachP r t pv s ∧ PvH pv ∧ StH s
      init := fun x hx =>
        let hfit := shcrIn₁_fit G n x hx
        evalRAMPhase_honest_where_ki hw0 (P0.init x hfit) (hQ R0.init) (fun _ => H₁' b.q_total KC)
          fun _ _ v hoAns _ hvg hrel =>
            ⟨tI x hfit hoAns, v.2, hrel.2, P0.reachInit x hfit v hvg, ((kiShcr_fitsW_and_reach_init h hw0 hfit).2 v hvg).2.1⟩
      chDone := fun _ _ _ _ _ _ _ _ => trivial
      pre := fun k r sn ⟨hT, s, hs, hr, hsH⟩ t kk hk hrem hq =>
        evalRAMPhase_honest_where_ki hw0 (P0.pre k r sn s t kk hk hrem hq hs hr) (hQ R0.handlePre)
          (fun out' sn'' => match out' with
            | true :: _ => True ∧ KiTchLt B sn'' ∧
                ∃ pv s', P0.InvP (kiUpd r kk) t sn'' pv s' ∧ P0.ReachP (kiUpd r kk) t pv s' ∧ PvH pv ∧ StH s'
            | false :: rb => rb = MainSecurity.BitCodec.encode (G.decR t rb) ∧ rb.length ≤ nQ ∧ H₁' k (kiUpd r kk) sn''
            | [] => False)
          fun _ _ v hoAns hvw hvg hrel => by
            have ht1 := tPre k r sn s t kk hk hrem hq hs hr hT hoAns
            have hreach := P0.reachPre k r s t kk hk hrem hq hr v hvg
            have hhon := (hH2 s hq).2.2 hsH v hvw
            rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
            · obtain ⟨_, rfl, hdec, hinv⟩ := hrel
              have heq : _ = MainSecurity.BitCodec.encode (G.decR t _) := ht1.2
              exact ⟨heq, (hdec ▸ heq) ▸ keyIndRdec_honest_encode_len_le hnQ_min t
                (kiShcr_noDh_pre S b hw0 s (kiQArg S t) hvg) hhon.1, ht1.1, s', hinv, hreach, hhon.2⟩
            · obtain ⟨_, rfl, -, hinv⟩ := hrel
              exact ⟨trivial, ht1.1, pv, s', hinv, hreach, hhon.1, hhon.2⟩
      res := fun r ch t sn ⟨hT, pv, s, hs, hr, hpH, hsH⟩ x₂ hx₂ =>
        let hfit := shcrIn₂_fit G n ch x₂ hx₂
        hOut2 hfit (P0.res r t sn pv s hs hr x₂ hfit) (hQ R0.resume) (tRes r t sn pv s hs hr hT x₂ hfit)
          (fun v hv => ⟨kiShcr_noDh_res S b hw0 x₂ v hv, P0.reachRes r t pv s hr x₂ hfit v hv⟩)
          ((kiShcr_phase_res h hw0 le_rfl hNT s pv x₂).2 hsH hpH)
      postStep := fun k r sn h2 t kk hk hrem hq => by
        rcases h2 with ⟨hT, x₂, hfit, s, hs, hr, hsH⟩
        exact hOut2 hfit (P0.post x₂ k r sn s t kk hk hrem hq hs hr) (hQ R0.handlePost)
          (tPost x₂ k r sn s t kk hk hrem hq hs hr hT)
          (fun v hv => ⟨kiShcr_noDh_post S b hw0 s (kiQArg S t) hv, P0.reachPost x₂ k r s t kk hk hrem hq hr v hv⟩)
          ((hH2 s hq).1.2 hsH) }

attribute [local irreducible] canonKiShcrHR2 shcrKeyInd1KeyKindAtomicProgH

private theorem kiShcr_ks2 (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    {x₁ : Bytes × Bytes} (hx₁ : ((kiShcrW S).cIn₁.encode x₁).length ≤ keyIndNIO n)
    {oa : OracleComp (unifSpec + keyIndSpec S) Bool} (hFit : AllGameQueriesFit n oa)
    (hKind : ∀ kk : Fin 2, IsQueryBoundP oa (fun q => isGameKind (keyIndGame S) kk q = true) (keyIndKindCounts b kk)) :
    KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (kiShcr_hw0 hs.1.1))
      (keyIndNativePrimAns keyIndAnsCap)
      (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
      (kiIn2 S n) (kiShcrW S) (canonKeyIndHeadlineReds S b w n).shcr w b.q_total oa x₁ :=
  (kiShcr_strongPhasesQ_at (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose.KiShcrWidthHyps.ofUnboundedSide hs hb) hs.2.2.1 (Nat.le_add_right n _)).toKernelSim2At
    (kiShcr_hw0 hs.1.1) hx₁ (allGameQueries_of_fit n oa hFit)
    (fun kk => isQueryBoundP_mono_pred oa (fun | .inl _, h => nomatch h | .inr _, h => decide_eq_true h) (hKind kk))

theorem kiShcr_shcr_kernel_closed (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (pk sk : Bytes) (hkp : ShcrIn₁Honest (pk, sk))
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) :
    KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (kiShcr_hw0 hs.1.1))
      (keyIndNativePrimAns keyIndAnsCap)
      (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
      (shcrYOK P) (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr w b.q_total
      A.1.run (pk, sk) := by
  obtain ⟨RelMid, hC, h2⟩ := kiShcr_ks2 S b w n hs hb (shcrIn₁_fit (keyIndGame S) n (pk, sk) hkp)
    hFit (keyIndBoundedAdv_advGameBounded A hFit).2.1
  exact ⟨RelMid, hC, fun mid m hm y ⟨pk', r', hEnc⟩ =>
    h2 mid m hm y (shcrIn₂_fit (keyIndGame S) n [] y (hP.toWellFormedPrimitivesδ.kemEncaps_len pk' r' y.1 y.2 hEnc))⟩

theorem kiShcrCH_closedT (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    Arm2ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (shcrWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).shcr := by
  rw [canonKeyIndHeadlineRedsT_shcr_eq S b hs.1.1 n]
  exact kiShcr_chainHonest_at (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose.KiShcrWidthHyps.ofUnboundedSide hs hb) hs.2.1 hs.2.2.1 (Nat.le_add_right n _)

theorem kiShcrQC_closed (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    Arm2QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) (primQueryBudget S b)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr (KeyIndAdvOK S (clampBudget b)) :=
  ⟨fun x₁ x₂ hx₁ hx₂ oa hAGB _ =>
    ki_shcr_queryCaps_of_kernelSim2 S b (kiShcr_hw0 hs.1.1) (canonKeyIndHeadlineReds S b w n).shcr
      (fun _ _ hx₁' _ _ hAGB' => kiShcr_ks2 S b w n hs hb hx₁' hAGB'.2.2 hAGB'.2.1) x₁ x₂ hx₁ hx₂ oa hAGB⟩

theorem kiShcrQC_closedT (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    Arm2QueryCap b w n (keyIndNIO n) (keyIndKindCounts b) (primQueryBudget S b)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).shcr (KeyIndAdvOK S (clampBudget b)) := by
  rw [canonKeyIndHeadlineRedsT_shcr_eq S b hs.1.1 n]
  exact kiShcrQC_closed S b w n hs hb

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline
