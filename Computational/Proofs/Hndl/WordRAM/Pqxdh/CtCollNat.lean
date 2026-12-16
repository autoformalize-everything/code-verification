/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase  -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.PqMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.Accounting
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Universal Native Word-RAM `ctColl` Adversary (`CtCollNat`)

Untrusted, proof-side only (`std3` axioms only). Constructs and compiles a single-phase native
macro-free word-RAM adversary `ctCollNat w hw : SignalPqxdh.Hndl.KemIndCcaAdv` (`q_dec = 0`,
`q_prim = 1`) using `w`-bit `.rand` draws (`pqBaseSampFn w hw`) that is `evalDist`-identical to
`hndlCtCollSpecAdv`:

1. **8-line DSL program `ctCollC` & re-sampled `ctCollNat w hw` (§1):**
   `ctCollNat_bounded` (`q_dec = 0`, `q_prim = 1` on all inputs) and `kemIndCca_ctCollNat_eq`
   (`KemIndCca P (ctCollNat w hw) = KemIndCca P hndlCtCollSpecAdv` via `ReSampDist.eval_reSampC`).
2. **Single-phase native word-RAM compilation (§2):**
   Compiles `reSampC (pqBaseSampFn w hw) ctCollC` with `PqPhaseCodec.natInitPC` (`kemInLay`,
   `boolSer`), `pqEMF w`, and `pqECNatKemCca w hw (2 ^ 17)` directly into a native `RAMProgram`
   running in `≤ 2 ^ 26` steps and `≤ 2 ^ 24` description bits (`ctCollNat_nativeRAMWithin`),
   closing `kemIndCca_hndlCtCollSpecAdv_le_inSec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.CtCollNat

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMInstr RAMMacros RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMWordWindow ShortAnsAt TargetRAMWithin ansBudgetSum decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase natFieldBits ramLoad ramProgramBits ramRunPhase restrictAnsAt
  routeUnifAssoc specAnsAt supportAnsAt)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort BV256 Comp Env Expr Iface PB PTag
  Ty UniformSamplerTag pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes PrimBaseSpec Primitives isPrimQuery primBaseImpl primSpec
  sampleBytes32 sampleCoins32 sampleKemKeyGen word256ToBytes)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget ramWireMin)
open _root_.SignalPqxdh.Hndl (InSecKemIndCca KemIndCca KemIndCcaAdv KemIndCcaNativeRAMWithin
  kemCcaAnsBudget kemCcaSpec kemIndCcaExp)
open Computational.Proofs.Hndl.Glue.GameEquivBase (hndlCtCollSpecAdv kemCcaAdvPqxdhToSpec
  kemCcaCompPqxdhToSpec)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (ctCollAdv embedUnifTo primChalQ)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (le_inSecKemIndCca pqKemCcaAnsBridge
  pqKemCcaCodLay pqKemCcaIface pqKemCcaQuerySer pqChalAnsBudget_eq_kemCca
  shortAnsNonemptyAt_kemCcaSpec)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer (kemInLay kemInLay_layConst
  kemInLay_layEnc kemInLay_layMaxK kemInLay_layOK kemInLay_laySlope kemInLay_noList
  kemInLay_phaseDesLen kemIn_valFitsW_of_fits layW_kemIn)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase (kemIndCcaNativeRAMWithin_mono
  pqKemCcaWireSecW pqKemCca_reSamp_queryCodeOKOn_ans targetRAMWithin_mono)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_bytes_len
  encode_nat_len_eq encode_prod_len encode_sum_inl_len natToBits_len_le)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes fmax wideBits wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB GenOKC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB compOps_of_compOpsB)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOK_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseFuel
  phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (asmCompileComp_okOn_on)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW ansGuard exprFitsW gsupp
  numRegs opFitsK regFp regHp wireBridge wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_extL pqEMF_extOKOn_opB
  pqEMF_opTableOKSize pqMFOpB pqMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (NatPhaseOK compLitW_le_two_size_nodes
  compReq_pqECNatReSamp_le_nodes compilePhase_pqECNat_bits_shift pqOpW1954 wordCap_bounds_of_w64)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampC)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (dec_enc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries compSamps
  natFieldBits_le_of_lt_two_pow natFieldBits_two_pow_20_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp pqECNatReSamp_extLC
  pqECNatReSamp_queryX_bits_le pqECNatReSamp_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq primBaseImpl_inl)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOK_where_halts_queries
  shortAnsAt_wireIso_iff supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt
  ramRunHaltsAt_of_supportAnsAt supportAnsAt_subset_support wordsFor_le_self)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (assocDom isQueryBoundP_routeUnifAssoc
  shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD ndesSlopeTD_mono)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natInitPC natInitPC_size_wide)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt natDesSerOK_initVR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolSer boolSer_bits regLen_ge13)
open Computational.Proofs.WordRAM.Native.PqQuerySer (flatSer_len_le flatSer_time_le sp_flatSer)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso evalRAMPhase_transport
  ramRunPhase_transport)

/-! ## §1. DSL `ctCollC`, Native `ctCollNat`, Query Bounds, & Exact `KemIndCca` Equality -/

/-- DSL input type `(pk, (ctStar, ssStar))` for `KemIndCca` challenge triples. -/
@[expose, reducible] def kemInT : Ty pqAtomicSig :=
  .prod (PB 1568) (.prod (PB 1568) (PB 32))

/-- Straight-line 1-query DSL adversary for `ctColl` over `pqKemCcaIface`. -/
@[expose] def ctCollC : Comp pqAtomicOps pqKemCcaIface [kemInT] (.prod .bool .unit) :=
  .bind (.sample (I := pqKemCcaIface) (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit) <|
  .bind (.query (I := pqKemCcaIface) (Sum.inl (Sum.inl PTag.kemEncaps))
    (.pair (.fst (.var (.succ .zero)))
      (.op (O := pqAtomicOps) AtomicPureOp.bv256ToPbytes32 (.var .zero)))) <|
  .caseOpt (.var .zero)
    (.bind (.sample (I := pqKemCcaIface) UniformSamplerTag.bool .unit) (.ret (.pair (.var .zero) .unit)))
    (.ite (.op (O := pqAtomicOps) (AtomicPureOp.pbytesEq 1568 1568)
        (.pair (.snd (.var .zero)) (.fst (.snd (.var (.succ (.succ (.succ .zero))))))))
      (.ret (.pair (.op (O := pqAtomicOps) (AtomicPureOp.pbytesEq 32 32)
        (.pair (.fst (.var .zero)) (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))) .unit))
      (.bind (.sample (I := pqKemCcaIface) UniformSamplerTag.bool .unit) (.ret (.pair (.var .zero) .unit))))

/-- `w`-bit re-sampled `ctColl` DSL program. -/
@[expose] def ctCollCR (w : ℕ) (hw : RAMWordWindow w) :
    Comp pqAtomicOps (reSampI pqKemCcaIface (pqBaseSampFn w (by have := hw.1; omega)))
      [kemInT] (.prod .bool .unit) :=
  reSampC (pqBaseSampFn w (by have := hw.1; omega)) ctCollC

/-- Wire-level `ctColl` computation on `unifSpec + (primSpec + kemCcaSpec)`. -/
@[expose] def ctCollNatG (w : ℕ) (hw : RAMWordWindow w) (x : Bytes × Bytes × Bytes) :
    OracleComp (unifSpec + (primSpec + kemCcaSpec)) Bool :=
  let ws := (pqKemCcaWireSecW tightWidths).reSamp (pqBaseSampFn w (by have := hw.1; omega))
  letI := ws.domCodec
  letI := ws.pairCodec
  Prod.fst <$> simulateQ ws.wireIso.impl (wireEval (ctCollCR w hw) (.cons x .nil))

/-- Universal native `w`-bit word-RAM `KemIndCcaAdv` for KEM ciphertext collision (`q_dec = 0`,
`q_prim = 1`). -/
@[expose] def ctCollNat (w : ℕ) (hw : RAMWordWindow w) : KemIndCcaAdv where
  run pk ct ss := simulateQ (routeUnifAssoc primSpec kemCcaSpec) (ctCollNatG w hw (pk, ct, ss))
  q_dec := 0
  q_prim := 1

private theorem simulateQ_comp_eq {ι₁ ι₂ ι₃ : Type}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {spec₃ : OracleSpec ι₃}
    (impl₂ : QueryImpl spec₂ (OracleComp spec₃)) (impl₁ : QueryImpl spec₁ (OracleComp spec₂))
    {α : Type} (oa : OracleComp spec₁ α) :
    simulateQ impl₂ (simulateQ impl₁ oa) = simulateQ (impl₂ ∘ₛ impl₁) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, ih]; rfl

private theorem isQueryBoundP_simulateQ_wireIso_sample {w : ℕ} (hw : 0 < w)
    {P : (unifSpec + (primSpec + kemCcaSpec)).Domain → Prop} [DecidablePred P]
    (hCoin : ∀ u, ¬ P (.inl u)) {α : Type} (mx : ProbComp α) :
    let ws := (pqKemCcaWireSecW tightWidths).reSamp (pqBaseSampFn w hw)
    letI := ws.domCodec
    letI := ws.pairCodec
    IsQueryBoundP
      (simulateQ ws.wireIso.impl (simulateQ (wireCoins (reSampI pqKemCcaIface (pqBaseSampFn w hw))) mx))
      P 0 := by
  intro ws; let _ := ws.domCodec; let _ := ws.pairCodec
  induction mx using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
  | query_bind u k ih =>
      simp only [simulateQ_query_bind, wireCoins]
      change IsQueryBoundP (simulateQ ws.wireIso.impl
        (liftM (OracleSpec.query (spec := unifSpec + wireSpec (reSampI pqKemCcaIface (pqBaseSampFn w hw)))
          (.inl u))) >>= _) P 0
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, WireIso.impl_inl]
      refine (isQueryBoundP_bind (m := 0) (n := 0) ?_ fun v _ => ih v).mono (by omega)
      change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + (primSpec + kemCcaSpec)) (.inl u))) P 0
      rw [isQueryBoundP_query_iff]; exact fun h => absurd h (hCoin u)

private theorem isQueryBoundP_ctCollNatG {w : ℕ} (hw : RAMWordWindow w)
    {P : (unifSpec + (primSpec + kemCcaSpec)).Domain → Prop} [DecidablePred P]
    (hCoin : ∀ u, ¬ P (.inl u)) {nQ : ℕ}
    (hQ : ∀ pk c, P (.inr (.inl (.kemEncaps pk c))) → 0 < nQ)
    (x : Bytes × Bytes × Bytes) :
    IsQueryBoundP (ctCollNatG w hw x) P nQ := by
  have hw0 : 0 < w := by have := hw.1; omega
  let f := pqBaseSampFn w hw0; let ws := (pqKemCcaWireSecW tightWidths).reSamp f
  let _ := ws.domCodec; let _ := ws.pairCodec
  have hB : ∀ {Γ t u} (c : Comp pqAtomicOps (reSampI pqKemCcaIface f) Γ t)
      (k : Comp pqAtomicOps (reSampI pqKemCcaIface f) (t :: Γ) u) (ρ : Env Γ) {m₁ m₂},
      IsQueryBoundP (simulateQ ws.wireIso.impl (wireEval c ρ)) P m₁ →
      (∀ v, IsQueryBoundP (simulateQ ws.wireIso.impl (wireEval k (.cons v ρ))) P m₂) →
      IsQueryBoundP (simulateQ ws.wireIso.impl (wireEval (.bind c k) ρ)) P (m₁ + m₂) := by
    intro _ _ _ _ _ _ _ _ h1 h2
    change IsQueryBoundP (simulateQ ws.wireIso.impl (_ >>= _)) P _
    rw [simulateQ_bind]; exact isQueryBoundP_bind h1 fun v _ => h2 v
  have hBool : ∀ {Γ} (ρ : Env Γ), IsQueryBoundP (simulateQ ws.wireIso.impl
      (wireEval (.bind (.sample (I := reSampI pqKemCcaIface f) UniformSamplerTag.bool .unit)
        (.ret (.pair (.var .zero) .unit))) ρ)) P 0 := fun ρ => by
    apply hB (m₁ := 0) (m₂ := 0)
    · exact isQueryBoundP_simulateQ_wireIso_sample hw0 hCoin _
    · intro _; change IsQueryBoundP (simulateQ ws.wireIso.impl (pure _)) P 0
      rw [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
  dsimp only [ctCollNatG, ctCollCR, ctCollC, reSampC]; rw [isQueryBoundP_map_iff]
  refine (hB (m₁ := 0) (m₂ := nQ) _ _ _ ?_ fun bv => ?_).mono (by omega)
  · exact isQueryBoundP_simulateQ_wireIso_sample hw0 hCoin _
  · refine (hB (m₁ := nQ) (m₂ := 0) _ _ _ ?_ fun o => ?_).mono (by omega)
    · change IsQueryBoundP (simulateQ ws.wireIso.impl (liftM (OracleSpec.query
        (spec := unifSpec + wireSpec (reSampI pqKemCcaIface f))
        (.inr ⟨.inl (.inl PTag.kemEncaps), (x.1, word256ToBytes bv)⟩)))) P nQ
      rw [simulateQ_query]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, WireIso.impl_inr, isQueryBoundP_map_iff]
      change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + (primSpec + kemCcaSpec))
        (.inr (.inl (.kemEncaps x.1 (word256ToBytes bv)))))) P nQ
      rw [isQueryBoundP_query_iff]; exact hQ x.1 (word256ToBytes bv)
    · cases o with
      | none => exact hBool _
      | some p =>
          change IsQueryBoundP (simulateQ ws.wireIso.impl (if (p.2 == x.2.1) = true then pure _ else _)) P 0
          split_ifs
          · rw [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
          · exact hBool _

theorem ctCollNat_bounded (w : ℕ) (hw : RAMWordWindow w) :
    (ctCollNat w hw).Bounded :=
  ⟨fun pk ct ss => by
      dsimp only [ctCollNat]; rw [isQueryBoundP_routeUnifAssoc]
      exact isQueryBoundP_ctCollNatG hw (fun _ => by simp [assocDom])
        (fun _ _ h => by simp [assocDom] at h) (pk, ct, ss),
   fun pk ct ss => by
      dsimp only [ctCollNat]; rw [isQueryBoundP_routeUnifAssoc]
      exact isQueryBoundP_ctCollNatG hw (fun _ => by simp [assocDom, isPrimQuery])
        (fun _ _ _ => Nat.one_pos) (pk, ct, ss)⟩

private theorem simulateQ_wireIso_reSamp_eq_eval {w : ℕ} (hw : 0 < w)
    (P : Primitives) (decImpl : QueryImpl kemCcaSpec ProbComp)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqKemCcaIface (pqBaseSampFn w hw)) Γ t) (ρ : Env Γ) :
    let ws := (pqKemCcaWireSecW tightWidths).reSamp (pqBaseSampFn w hw)
    letI := ws.domCodec
    letI := ws.pairCodec
    simulateQ (primBaseImpl P + decImpl)
      (simulateQ (routeUnifAssoc primSpec kemCcaSpec)
        (simulateQ ws.wireIso.impl (wireEval cm ρ))) =
    simulateQ (primBaseImpl P + decImpl) (cm.eval ρ) := by
  intro ws; let _ := ws.domCodec; let _ := ws.pairCodec
  rw [simulateQ_comp_eq, simulateQ_comp_eq]
  have hImpl : ((primBaseImpl P + decImpl) ∘ₛ routeUnifAssoc primSpec kemCcaSpec) ∘ₛ ws.wireIso.impl =
      (primBaseImpl P + decImpl) ∘ₛ wireBridge (reSampI pqKemCcaIface (pqBaseSampFn w hw)) := by
    funext q; rcases q with u | ⟨t | ⟨⟩, x⟩
    · change simulateQ _ (ws.wireIso.impl (.inl u)) = _; rw [WireIso.impl_inl]; rfl
    · change simulateQ _ (ws.wireIso.impl (.inr ⟨.inl t, x⟩)) = _
      rw [WireIso.impl_inr, simulateQ_map]
      dsimp only [ws, pqKemCcaWireSecW, WireSec.reSamp, WireSec.wireIso, wireBridge, pqKemCcaIface,
        SignalPqxdh.Costed.pqAuthChalIface, reSampI, pqKemCcaAnsBridge]
      change t.dec x <$> simulateQ _ (liftM (OracleSpec.query (spec := unifSpec + (primSpec + kemCcaSpec)) (.inr (.inl (t.enc x))))) =
        simulateQ _ (t.dec x <$> liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (.inl (.inr (t.enc x)))))
      simp [simulateQ_query, routeUnifAssoc]
    · change simulateQ _ (ws.wireIso.impl (.inr ⟨.inr (), x⟩)) = _
      rw [WireIso.impl_inr, simulateQ_map]
      dsimp only [ws, pqKemCcaWireSecW, WireSec.reSamp, WireSec.wireIso, wireBridge, pqKemCcaIface,
        SignalPqxdh.Costed.pqAuthChalIface, reSampI, pqKemCcaAnsBridge]
      change id <$> simulateQ _ (liftM (OracleSpec.query (spec := unifSpec + (primSpec + kemCcaSpec)) (.inr (.inr (.decaps x))))) =
        simulateQ _ (id <$> liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (.inr (.decaps x))))
      simp [simulateQ_query, routeUnifAssoc]
  rw [hImpl, ← simulateQ_comp_eq, wireBridge_sound]

private theorem ctCollC_eval_eq (P : Primitives) (decImpl : QueryImpl kemCcaSpec ProbComp)
    (pk ctStar ssStar : Bytes) :
    simulateQ (primBaseImpl P + decImpl) (Prod.fst <$> ctCollC.eval (.cons (pk, ctStar, ssStar) .nil)) =
    simulateQ (primBaseImpl P + decImpl) (hndlCtCollSpecAdv.run pk ctStar ssStar) := by
  have hEmbed : ∀ {α : Type} (mx : ProbComp α),
      simulateQ (primBaseImpl P + decImpl) (embedUnifTo (C := kemCcaSpec) mx) = mx := fun mx => by
    induction mx using OracleComp.inductionOn with
    | pure a => simp [embedUnifTo]
    | query_bind u k ih =>
        simp only [embedUnifTo]
        exact bind_congr ih
  have hSpec : hndlCtCollSpecAdv.run pk ctStar ssStar =
      (do
        let coins₂ ← embedUnifTo (C := kemCcaSpec) sampleCoins32
        match ← primChalQ (C := kemCcaSpec) (.kemEncaps pk coins₂) with
        | none => embedUnifTo (C := kemCcaSpec) ($ᵗ Bool)
        | some (ss₂, ct₂) =>
            if ct₂ == ctStar then pure (ss₂ == ssStar) else embedUnifTo (C := kemCcaSpec) ($ᵗ Bool)) := by
    have hE : ∀ {α : Type} (mx : ProbComp α),
        kemCcaCompPqxdhToSpec (embedUnifTo (C := Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec) mx) =
        embedUnifTo (C := kemCcaSpec) mx := fun mx => by
      induction mx using OracleComp.inductionOn with
      | pure a => simp [kemCcaCompPqxdhToSpec, embedUnifTo]
      | query_bind u k ih =>
          simp only [kemCcaCompPqxdhToSpec, embedUnifTo]
          exact bind_congr ih
    unfold hndlCtCollSpecAdv kemCcaAdvPqxdhToSpec ctCollAdv; dsimp only
    rw [kemCcaCompPqxdhToSpec, simulateQ_bind, show simulateQ _ (embedUnifTo sampleCoins32) = _ from hE _]
    refine bind_congr fun coins₂ => ?_
    rw [simulateQ_bind]
    have hQ0 : kemCcaCompPqxdhToSpec (primChalQ (.kemEncaps pk coins₂)) =
        primChalQ (C := kemCcaSpec) (.kemEncaps pk coins₂) := by
      simp [kemCcaCompPqxdhToSpec, primChalQ]
    rw [show simulateQ _ (primChalQ (.kemEncaps pk coins₂)) = _ from hQ0]
    refine bind_congr fun res => ?_
    cases res with
    | none => exact hE ($ᵗ Bool)
    | some p => dsimp only; split_ifs <;> [simp; exact hE ($ᵗ Bool)]
  have hBool : (simulateQ (primBaseImpl P + decImpl)
      (embedUnifTo (C := kemCcaSpec) ($ᵗ Bool) >>= fun b => pure (b, ())) >>= pure ∘ Prod.fst) =
      simulateQ (primBaseImpl P + decImpl) (embedUnifTo (C := kemCcaSpec) ($ᵗ Bool)) := by
    rw [simulateQ_bind, bind_assoc, hEmbed]; refine bind_congr fun _ => by simp
  rw [hSpec]
  dsimp only [ctCollC, Comp.eval, Expr.eval, Env.get, Iface.liftP]
  rw [simulateQ_map, map_eq_bind_pure_comp, simulateQ_bind, bind_assoc, simulateQ_bind, hEmbed]
  change (simulateQ (primBaseImpl P + decImpl) (embedUnifTo (C := kemCcaSpec) ($ᵗ BitVec 256)) >>= _) = _
  rw [hEmbed]; unfold sampleCoins32 sampleBytes32
  rw [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun bv => ?_
  dsimp only [Function.comp]
  rw [pure_bind, simulateQ_bind, bind_assoc, simulateQ_bind]
  have hQ : simulateQ (primBaseImpl P + decImpl)
      (primChalQ (C := kemCcaSpec) (.kemEncaps pk (word256ToBytes bv))) =
      pure (P.kemEncaps pk (word256ToBytes bv)) := by
    unfold primChalQ; simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]; rfl
  change ((simulateQ (primBaseImpl P + decImpl)
      (id <$> primChalQ (C := kemCcaSpec) (.kemEncaps pk (word256ToBytes bv)))) >>= _) = _
  rw [simulateQ_map, id_map, hQ, pure_bind, pure_bind]
  cases P.kemEncaps pk (word256ToBytes bv) with
  | none => exact hBool
  | some p =>
      rcases p with ⟨ss₂, ct₂⟩; dsimp only
      change (simulateQ (primBaseImpl P + decImpl)
        (if (ct₂ == ctStar) then pure (ss₂ == ssStar, ()) else
          embedUnifTo (C := kemCcaSpec) ($ᵗ Bool) >>= fun b => pure (b, ())) >>= pure ∘ Prod.fst) = _
      by_cases hCt : (ct₂ == ctStar) = true
      · simp [hCt]
      · simp only [Bool.eq_false_iff.mpr hCt, Bool.false_eq_true, ↓reduceIte]; exact hBool

/-- Exact `KemIndCca` advantage equality between `ctCollNat w hw` and `hndlCtCollSpecAdv`. -/
theorem kemIndCca_ctCollNat_eq (P : Primitives) (w : ℕ) (hw : RAMWordWindow w) :
    KemIndCca P (ctCollNat w hw) = KemIndCca P hndlCtCollSpecAdv := by
  have hw0 : 0 < w := by have := hw.1; omega
  suffices hDist : 𝒟[kemIndCcaExp P (ctCollNat w hw)] = 𝒟[kemIndCcaExp P hndlCtCollSpecAdv] by
    unfold KemIndCca; rw [hDist]
  unfold kemIndCcaExp
  refine evalDist_bind_congr ($ᵗ Bool) _ _ fun b =>
    evalDist_bind_congr (sampleKemKeyGen P) _ _ fun kp =>
    evalDist_bind_congr sampleCoins32 _ _ fun r => ?_
  cases hEnc : P.kemEncaps kp.1 r with
  | none => rfl
  | some p =>
      rcases p with ⟨ss0, ctStar⟩; dsimp only
      refine evalDist_bind_congr sampleBytes32 _ _ fun ss1 => ?_
      set ssStar := if b then ss0 else ss1
      set decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
        if ct == ctStar || ct.length != SignalPqxdh.kyberCtLen then pure none else pure (P.kemDecaps kp.2 ct)
      have hRunEq : simulateQ (primBaseImpl P + decImpl) ((ctCollNat w hw).run kp.1 ctStar ssStar) =ᵈ
          simulateQ (primBaseImpl P + decImpl) (hndlCtCollSpecAdv.run kp.1 ctStar ssStar) := by
        dsimp only [ctCollNat, ctCollNatG]
        rw [simulateQ_map, simulateQ_map, simulateQ_wireIso_reSamp_eq_eval hw0 P decImpl, ← simulateQ_map]
        have hDeq : DEqS (fun n => pqKemCcaIface.fwdU n)
            ((reSampC (pqBaseSampFn w hw0) ctCollC).eval (.cons (kp.1, ctStar, ssStar) .nil))
            (ctCollC.eval (.cons (kp.1, ctStar, ssStar) .nil)) :=
          eval_reSampC (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0) ctCollC (.cons (kp.1, ctStar, ssStar) .nil)
        have hLiftState : ∀ {α : Type} (oa : OracleComp (PrimBaseSpec + kemCcaSpec) α),
            Prod.fst <$> (simulateQ (fun q => StateT.lift (σ := PUnit) ((primBaseImpl P + decImpl) q)) oa).run () =
            simulateQ (primBaseImpl P + decImpl) oa := by
          intro α oa
          induction oa using OracleComp.inductionOn with
          | pure a => simp
          | query_bind q k ih =>
              simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
                OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_lift, map_bind]
              rw [bind_assoc]; exact bind_congr fun v => by rw [pure_bind]; exact ih v
        have hStEq := hDeq PUnit (fun q => StateT.lift ((primBaseImpl P + decImpl) q)) (fun n s => by
          dsimp only [pqKemCcaIface, SignalPqxdh.Costed.pqAuthChalIface]
          change (simulateQ (fun q => StateT.lift ((primBaseImpl P + decImpl) q))
            (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (.inl (.inl n))))).run s =ᵈ _
          rw [simulateQ_query]
          change (StateT.lift (primBaseImpl P (.inl n))).run s =ᵈ _
          rw [StateT.run_lift, primBaseImpl_inl P n]; exact EvalDistEq.refl _) ()
        have hMap := EvalDistEq.map_congr Prod.fst hStEq
        rw [hLiftState, hLiftState] at hMap
        have hFst := EvalDistEq.map_congr Prod.fst hMap
        rw [← simulateQ_map, ← simulateQ_map, ctCollC_eval_eq P decImpl kp.1 ctStar ssStar] at hFst
        exact hFst
      exact evalDistEq_iff_evalDist_eq.mp (EvalDistEq.bind_congr hRunEq fun _ => EvalDistEq.refl _)

/-! ## §2. Single-Phase Native Word-RAM Compilation & `KemIndCcaNativeRAMWithin` -/

private abbrev ctEC (w : ℕ) (hw0 : 0 < w) :=
  pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (2 ^ 17)

private def ctCollFB : ℕ := 2 ^ 16 + 8
private def ctCollHB : ℕ := 2 ^ 16 + 2048
private def ctCollRoom : ℕ := 2000
private def ctCollTD : ℕ := 2 ^ 23
private def ctCollTS : ℕ := 16384
private def ctCollXMax : ℕ := 2 ^ 25

private def ctCollPC (w : ℕ) (hw : RAMWordWindow w) : PhaseCode :=
  natInitPC (w := w) (enc := sEnc (S := pqAtomicSig)) (by have := hw.1; omega)
    ctCollFB ctCollHB ctCollRoom ctCollXMax
    (compLen (pqEMF w) (ctEC w (by have := hw.1; omega)) (ctCollCR w hw))
    ctCollTD ctCollTS kemInLay (layW_kemIn (by have := hw.1; omega)) (boolSer w)

private def ctCollProg (w : ℕ) (hw : RAMWordWindow w) : RAMProgram numRegs :=
  compilePhase w (pqEMF w) (ctEC w (by have := hw.1; omega)) (ctCollPC w hw) (ctCollCR w hw)

private def ctCollFuel (w : ℕ) (hw : RAMWordWindow w) : ℕ :=
  phaseFuel 35 (ctCollPC w hw) (ctCollCR w hw)

private theorem ctCollCR_cost_le (w : ℕ) (hw : RAMWordWindow w) : (ctCollCR w hw).cost ≤ 10000 := by
  simp only [ctCollCR, ctCollC, reSampC, _root_.ReductionDsl.Comp.cost, pqKemCcaIface,
    SignalPqxdh.Costed.pqAuthChalIface, reSampI]; decide

private theorem ctCollFuel_le (w : ℕ) (hw : RAMWordWindow w) : ctCollFuel w hw ≤ 2 ^ 26 := by
  have hCost := ctCollCR_cost_le w hw
  unfold ctCollFuel phaseFuel ctCollPC natInitPC ctCollTD ctCollTS ctCollXMax; dsimp only; omega

private theorem ctCollCR_compNodes_le (w : ℕ) (hw : RAMWordWindow w) :
    compNodes (ctCollCR w hw) ≤ 60 := by
  simp only [ctCollCR, ctCollC, reSampC, reSampI, compNodes]; decide

private theorem ctCollCR_compLen_le (w : ℕ) (hw : RAMWordWindow w) :
    compLen (pqEMF w) (ctEC w (by have := hw.1; omega)) (ctCollCR w hw) ≤ 69000 := by
  have hw0 : 0 < w := by have := hw.1; omega
  have hLe := compLen_le_nodes (pqEMF w) (ctEC w hw0) (by omega)
    (pqEMF_extL w hw.1 (C := 1145) (by omega))
    (pqECNatReSamp_extLC (C := 1145) (w := w) (cap := 2 ^ 17) hw.1 le_rfl (pqBaseSampFn w hw0) rfl
      (pqKemCcaQuerySer hw0)) (ctCollCR w hw)
  have := ctCollCR_compNodes_le w hw; omega

private theorem ctCollPC_phaseOK (w : ℕ) (hw : RAMWordWindow w) :
    NatPhaseOK (2 ^ 20) 500 0 3 (ctCollPC w hw) := by
  have hw0 : 0 < w := by have := hw.1; omega
  have hw64 : 64 ≤ w := hw.1; have hw192 : w ≤ 192 := hw.2
  have hLenLe := ctCollCR_compLen_le w hw
  have hBoolLen : (boolSer w).len ≤ 80 :=
    (flatSer_len_le (S := pqAtomicSig) (w := w) regLen_ge13 .bool trivial []).trans (by decide)
  have hPC := natInitPC_size_wide (S := pqAtomicSig) (w := w) (N₀ := 2 ^ 20)
    (enc := sEnc (S := pqAtomicSig)) hw0 (by decide) (by omega) ctCollFB ctCollHB ctCollRoom
    ctCollXMax (compLen (pqEMF w) (ctEC w hw0) (ctCollCR w hw))
    ctCollTD ctCollTS kemInLay (layW_kemIn (by omega)) kemInLay_noList
    (by rw [kemInLay_layMaxK]; decide) (boolSer w) (dst := 3) (by decide)
    (fun o ho => sp_flatSer _ .bool trivial [] o ho) (by rw [kemInLay_phaseDesLen]; omega)
  have hWideZero : wideSum (2 ^ 20) (ctCollPC w hw).pre + wideSum (2 ^ 20) (ctCollPC w hw).suf = 0 := by
    unfold ctCollPC; rw [hPC.2.1]
    have h1 : wideBits (2 ^ 20) (RAMInstr.const regHp ctCollHB) = 0 :=
      ite_eq_left (by unfold fmax ctCollHB; decide)
    have h2 : wideBits (2 ^ 20) (RAMInstr.const regFp ctCollFB) = 0 :=
      ite_eq_left (by unfold fmax ctCollFB; decide)
    omega
  refine ⟨?_, by omega, fun k hk => le_trans (hPC.2.2 k hk) (by omega), le_rfl⟩
  unfold ctCollPC; have := hPC.1; rw [kemInLay_phaseDesLen] at this; omega

private theorem ctCollProg_bits_le (w : ℕ) (hw : RAMWordWindow w) :
    ramProgramBits (ctCollProg w hw) + (BitCodec.encode false).length ≤ 2 ^ 24 := by
  have hw0 : 0 < w := by have := hw.1; omega
  have hCapFit : Fits w (2 ^ 17) := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hw.1)
  have hSz : (ctCollCR w hw).size ≤ 45 := by
    simp only [ctCollCR, ctCollC, reSampC, reSampI, _root_.ReductionDsl.Comp.size]; decide
  have hNodes := ctCollCR_compNodes_le w hw
  have hReqLe : compReq (pqEMF w) (ctEC w hw0) (ctCollCR w hw) ≤ 7 * 60 :=
    (compReq_pqECNatReSamp_le_nodes (I := pqKemCcaIface) (cap := 2 ^ 17) hw.1
      (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (ctCollCR w hw)).trans (Nat.mul_le_mul_left 7 hNodes)
  have hLenLe := ctCollCR_compLen_le w hw
  dsimp only [ctEC] at hReqLe hLenLe
  have hLit : compLitW (ctCollCR w hw) ≤ 2 * 45 + 2 * 60 :=
    (compLitW_le_two_size_nodes (ctCollCR w hw)).trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hSz) (Nat.mul_le_mul_left 2 hNodes))
  obtain ⟨hN0512, hwN0, hNN, hcapN, hnfbN⟩ := wordCap_bounds_of_w64 hw.1 hw.2 hCapFit
  have hBits := compilePhase_pqECNat_bits_shift (I := pqKemCcaIface) (N₀ := 2 ^ 20) (N := wordCap w)
    (cap := 2 ^ 17) (cP := 500) (Wpc := 0) (dstMax := 3)
    hw.1 hw.2 hN0512 hwN0 hNN le_rfl hcapN (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0)
    (ctCollPC_phaseOK w hw) (ctCollCR w hw) (by omega) (by omega)
  have hnfb0 : natFieldBits (2 ^ 20) ≤ 44 := le_trans natFieldBits_two_pow_20_le (by omega)
  have hnfb1 : natFieldBits (2 ^ 20 + 500 + 1) ≤ 44 := natFieldBits_le_of_lt_two_pow (k := 21) (by omega)
  have hMul1 := Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_left hLenLe 500) 1) (Nat.add_le_add_left hnfb0 44)
  have hSamps : compSamps (ctCollCR w hw) ≤ 3 := by simp only [ctCollCR, ctCollC, reSampC, compSamps]; decide
  have hQrys : compQueries (ctCollCR w hw) ≤ 1 := by simp only [ctCollCR, ctCollC, reSampC, compQueries]; decide
  have hOpW : compOpW pqOpW1954 (ctCollCR w hw) ≤ 10000 := by
    simp only [ctCollCR, ctCollC, reSampC, reSampI, compOpW]; decide
  have hMulS := Nat.mul_le_mul hSamps (Nat.mul_le_mul_left 47 hnfbN)
  have hMulQ := Nat.mul_le_mul hQrys (Nat.mul_le_mul_left 5 hnfbN)
  have hEncF : (BitCodec.encode false).length = 1 := rfl
  unfold ctCollProg; dsimp only [ctEC]; rw [hEncF]; omega

private theorem mem_gsupp_query {I : Iface pqAtomicSig (PrimBaseSpec + kemCcaSpec)}
    {A : AnsPred I} {g : I.Tag} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqAtomicOps Γ (I.dom g)} {ρ : Env Γ} {res : (I.cod g).denote}
    (h : res ∈ gsupp I A (wireEval (.query g e) ρ)) : A g (e.eval ρ) res := by
  classical
  change some res ∈ support (simulateQ (ansGuard I A)
    (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩)))).run at h
  rw [simulateQ_query] at h
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, ansGuard, OptionT.run_bind] at h
  have h1 : some res ∈ support (do
      let o ← (OptionT.lift (liftM (OracleSpec.query (spec := unifSpec + wireSpec I)
        (.inr ⟨g, e.eval ρ⟩)) : OracleComp (unifSpec + wireSpec I) (I.cod g).denote)).run
      Option.elimM (pure o) (pure none) fun y =>
        (if A g (e.eval ρ) y then pure y else failure : OptionT _ _).run) := h
  rw [mem_support_bind_iff] at h1; obtain ⟨o, ho, hy⟩ := h1
  rw [OptionT.run_lift, mem_support_bind_iff] at ho; obtain ⟨y, -, hy2⟩ := ho
  simp only [mem_support_pure_iff] at hy2; subst hy2
  change some res ∈ support ((if A g (e.eval ρ) y then pure y else failure : OptionT _ _).run) at hy
  split_ifs at hy with hA
  · simp only [OptionT.run_pure, mem_support_pure_iff, Option.some.injEq] at hy; subst hy; exact hA
  · simp [OptionT.run_failure] at hy

private theorem encode_kemIn_len (x : Bytes × Bytes × Bytes) :
    (BitCodec.encode x).length =
      9 * x.1.length + 1 + (9 * x.2.1.length + 1 + (9 * x.2.2.length + 1)) := by
  rw [encode_prod_len x, encode_prod_len x.2, encode_bytes_len, encode_bytes_len, encode_bytes_len]

private def ctCollAns (w : ℕ) (hw0 : 0 < w) :
    AnsPred (reSampI pqKemCcaIface (pqBaseSampFn w hw0))
  | .inl (.inr _), _, _ => True
  | .inl (.inl t), x, y =>
      (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)).nativeAnsA (2 ^ 17) (.inl (.inl t)) x y
  | .inr c, x, y =>
      (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)).nativeAnsA (2 ^ 17) (.inr c) x y

private theorem ctCollCR_compFitsW (w : ℕ) (hw : RAMWordWindow w) (x : Bytes × Bytes × Bytes)
    (hx : (BitCodec.encode x).length ≤ ramWireMin) :
    compFitsW w (sEnc (S := pqAtomicSig)) (ctCollAns w (by have := hw.1; omega))
      (ctCollCR w hw) (.cons x .nil) := by
  have hw0 : 0 < w := by have := hw.1; omega
  have hPow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw.1
  have hEncX := encode_kemIn_len x
  have hMin : ramWireMin = 2 ^ 16 := rfl
  have hBvFit : ∀ bv : BitVec 256, Fits w (sEnc (S := pqAtomicSig) AtomicSort.bv256 bv).length := fun bv =>
    lt_of_lt_of_le (by have := encode_bitvec_len 256 bv; change (BitCodec.encode bv).length < 2 ^ 64; omega) hPow
  have hW256Fit : ∀ bv : BitVec 256,
      Fits w (sEnc (S := pqAtomicSig) (AtomicSort.pbytes 32) (word256ToBytes bv)).length := fun bv => by
    have hL : (BitCodec.encode (word256ToBytes bv)).length = 9 * 32 + 1 := by
      rw [encode_bytes_len]; simp [word256ToBytes]
    exact lt_of_lt_of_le (by change (BitCodec.encode (word256ToBytes bv)).length < 2 ^ 64; omega) hPow
  have hAnsLen : ∀ (bv : BitVec 256) (ss₂ ct₂ : Bytes),
      (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)).nativeAnsA (2 ^ 17)
        (.inl (.inl PTag.kemEncaps)) (x.1, word256ToBytes bv) (some (ss₂, ct₂)) →
      9 * ss₂.length + 1 + (9 * ct₂.length + 1) ≤ 2 ^ 17 := fun _ ss₂ ct₂ hA => by
    change (layEnc sEnc (pqKemCcaCodLay (.inl (.inl PTag.kemEncaps))) (some (ss₂, ct₂))).length ≤ 2 ^ 17 at hA
    have hEq := pqKemCcaAnsBridge.layEnc_ansBack (.inl (.inl PTag.kemEncaps))
      (x.1, word256ToBytes (0 : BitVec 256)) (some (ss₂, ct₂))
    change layEnc sEnc (pqKemCcaCodLay (.inl (.inl PTag.kemEncaps))) (some (ss₂, ct₂)) =
      BitCodec.encode (some (ss₂, ct₂) : Option (Bytes × Bytes)) at hEq
    rw [hEq] at hA
    change (true :: (BitCodec.encode ss₂ ++ BitCodec.encode ct₂)).length ≤ 2 ^ 17 at hA
    rw [List.length_cons, List.length_append, encode_bytes_len, encode_bytes_len] at hA; omega
  have hResFit : ∀ (bv : BitVec 256) (res : Option (Bytes × Bytes)),
      (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)).nativeAnsA (2 ^ 17)
        (.inl (.inl PTag.kemEncaps)) (x.1, word256ToBytes bv) res →
      ValFitsW w (sEnc (S := pqAtomicSig)) (.opt (.prod (PB 32) (PB 1568))) res := fun bv res hA => by
    cases res with
    | none => trivial
    | some p =>
        rcases p with ⟨ss₂, ct₂⟩; have hL := hAnsLen bv ss₂ ct₂ hA
        exact ⟨lt_of_lt_of_le (by change (BitCodec.encode ss₂).length < 2 ^ 64; rw [encode_bytes_len]; omega) hPow,
          lt_of_lt_of_le (by change (BitCodec.encode ct₂).length < 2 ^ 64; rw [encode_bytes_len]; omega) hPow⟩
  have hOpFitEq : ∀ (m : ℕ+) (a b : Bytes), a.length ≤ 2 ^ 17 → b.length ≤ 2 ^ 17 →
      Fits w (opFitsK * w * (pqAtomicOps.ioW (.pbytesEq m m) (a, b) + 1)) := fun m a b ha hb => by
    have hIo : pqAtomicOps.ioW (.pbytesEq m m) (a, b) ≤ 2 ^ 16 := by
      simp only [_root_.ReductionDsl.Ops.ioW, Ty.io, AtomicSort.io]; omega
    have hK : opFitsK = 16 := rfl
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw.2) (by omega : pqAtomicOps.ioW (.pbytesEq m m) (a, b) + 1 ≤ 2 ^ 16 + 1)
    rw [hK]; exact lt_of_lt_of_le (by omega) hPow
  have hOpFitBv : ∀ bv : BitVec 256,
      Fits w (opFitsK * w * (pqAtomicOps.ioW .bv256ToPbytes32 bv + 1)) := fun bv => by
    have hIo : pqAtomicOps.ioW .bv256ToPbytes32 bv ≤ 16 := by
      simp [_root_.ReductionDsl.Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval, word256ToBytes]
    have hK : opFitsK = 16 := rfl
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw.2) (by omega : pqAtomicOps.ioW .bv256ToPbytes32 bv + 1 ≤ 17)
    rw [hK]; exact lt_of_lt_of_le (by omega) hPow
  simp only [ctCollCR, ctCollC, reSampC, compFitsW, Expr.eval, Env.get, exprFitsW, ValFitsW]
  refine ⟨⟨trivial, fun bv _ => hBvFit bv⟩, fun bv _ => ⟨hBvFit bv,
    ⟨⟨trivial, ⟨trivial, hW256Fit bv, hOpFitBv bv⟩⟩, fun res hres => hResFit bv res hres⟩,
    fun res hres => ?_⟩⟩
  have hA := mem_gsupp_query hres
  refine ⟨hResFit bv res hA, trivial, ?_⟩
  cases res with
  | none => exact ⟨⟨trivial, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩
  | some p =>
      rcases p with ⟨ss₂, ct₂⟩; have hL := hAnsLen bv ss₂ ct₂ hA
      refine ⟨⟨⟨trivial, trivial⟩, trivial, hOpFitEq 1568 ct₂ x.2.1 (by omega) (by omega)⟩, ?_⟩
      split_ifs
      · exact ⟨⟨⟨trivial, trivial⟩, trivial, hOpFitEq 32 ss₂ x.2.2 (by omega) (by omega)⟩, trivial⟩
      · exact ⟨⟨trivial, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩

private def ctCollX (w : ℕ) (ρ : Env [kemInT]) : ℕ :=
  let x : Bytes × Bytes × Bytes := ρ.get .zero
  49 * (9 * x.1.length + 310) + 68 * 2 ^ 17 + w + 14306 +
    1377 * (pqAtomicOps.cost .bv256ToPbytes32 + 64 +
      pqAtomicOps.cost (.pbytesEq 1568 1568) + (x.2.1.length / w + 1) +
      pqAtomicOps.cost (.pbytesEq 32 32) + (x.2.2.length / w + 1)) + 100

private theorem ctCollX_le_max (w : ℕ) (hw : RAMWordWindow w) (x : Bytes × Bytes × Bytes)
    (hx : (BitCodec.encode x).length ≤ ramWireMin) :
    ctCollX w (.cons x .nil) ≤ ctCollXMax := by
  have hw64 : 64 ≤ w := hw.1; have hw192 : w ≤ 192 := hw.2
  have hEncX := encode_kemIn_len x; have hMin : ramWireMin = 2 ^ 16 := rfl
  have hDiv : ∀ m, m ≤ 7282 → m / w ≤ 114 := fun _ hm =>
    le_trans (Nat.div_le_div_right hm) (le_trans (Nat.div_le_div_left hw64 (by decide)) (by decide))
  have hL2 := hDiv x.2.1.length (by omega); have hL3 := hDiv x.2.2.length (by omega)
  have hC1 : AtomicPureOp.cost 0 .bv256ToPbytes32 ≤ 64 := by decide
  have hC2 : AtomicPureOp.cost 0 (.pbytesEq 1568 1568) ≤ 3200 := by decide
  have hC3 : AtomicPureOp.cost 0 (.pbytesEq 32 32) ≤ 64 := by decide
  change 49 * (9 * x.1.length + 310) + 68 * 2 ^ 17 + w + 14306 +
      1377 * (AtomicPureOp.cost 0 .bv256ToPbytes32 + 64 +
        AtomicPureOp.cost 0 (.pbytesEq 1568 1568) + (x.2.1.length / w + 1) +
        AtomicPureOp.cost 0 (.pbytesEq 32 32) + (x.2.2.length / w + 1)) + 100 ≤ ctCollXMax
  unfold ctCollXMax; omega

private theorem ctCollCR_compXB (w : ℕ) (hw : RAMWordWindow w) :
    CompXB (ctCollAns w (by have := hw.1; omega)) (pqEMF w)
      (ctEC w (by have := hw.1; omega)) (ctCollCR w hw) (ctCollX w) := by
  have hw0 : 0 < w := by have := hw.1; omega
  let I := reSampI pqKemCcaIface (pqBaseSampFn w hw0)
  let E := pqEMF w; let EC := ctEC w hw0; let Ans := ctCollAns w hw0
  have hSamp : ∀ {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) (hs : I.smp.sDom s = .unit),
      CompXB (I := I) Ans E EC (.sample s (hs ▸ (Expr.unit (O := pqAtomicOps) (Γ := Γ)))) (fun _ => 6) := by
    intro Γ s hs
    refine CompXB.sample (A := Ans) (E := E) (EC := EC) (s := s) _ (fun _ => 6) fun ρ => ?_
    have h1 := pqECNatReSamp_sampX w hw0 (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (2 ^ 17) s
      ((hs ▸ (Expr.unit (O := pqAtomicOps) (Γ := Γ))).eval ρ)
    have h2 : Computational.Proofs.WordRAM.Compile.ExprCompile.exprExtra E
        (hs ▸ (Expr.unit (O := pqAtomicOps) (Γ := Γ))) ρ = 0 := by cases hs; rfl
    dsimp only [EC, ctEC]; rw [h2, h1]
  have hOpBv : ∀ bv : BitVec 256,
      E.opX .bv256ToPbytes32 bv ≤ 1377 * pqAtomicOps.cost .bv256ToPbytes32 + 1377 * 64 := fun bv =>
    (pqEMF_opTableOKSize w hw.1 .bv256ToPbytes32 (pqMFOpB_covers w hw.1 _ rfl) bv).trans <|
      Nat.add_le_add_left (Nat.mul_le_mul_left 1377 (by
        simp [pqSz, _root_.ReductionDsl.Ops.ioW, Ty.io, AtomicSort.io, AtomicPureOp.eval, word256ToBytes])) _
  have hOpEq : ∀ (m : ℕ+) (a b : Bytes),
      E.opX (.pbytesEq m m) (a, b) ≤
        1377 * pqAtomicOps.cost (.pbytesEq m m) + 1377 * (b.length / w + 1) := fun m a b =>
    (pqEMF_opTableOKSize w hw.1 (.pbytesEq m m) (pqMFOpB_covers w hw.1 _ rfl) (a, b)).trans <|
      Nat.add_le_add_left (Nat.mul_le_mul_left 1377
        (by simp only [pqSz]; exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.min_le_right _ _)) 1)) _
  have hQryX : ∀ (pk : Bytes) (bv : BitVec 256),
      EC.queryX (.inl (.inl PTag.kemEncaps)) (pk, word256ToBytes bv) ≤
        49 * (9 * pk.length + 310) + 68 * 2 ^ 17 + w + 14306 := fun pk bv => by
    have hQ := pqECNatReSamp_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (2 ^ 17)
      (.inl (.inl PTag.kemEncaps)) (pk, word256ToBytes bv)
    have hLenQ : (BitCodec.encode (pqKemCcaAnsBridge.toQ (.inl (.inl PTag.kemEncaps))
        (pk, word256ToBytes bv))).length ≤ 9 * pk.length + 310 := by
      change (BitCodec.encode (Sum.inl (SignalPqxdh.PrimQuery.kemEncaps pk (word256ToBytes bv)) :
        (primSpec + kemCcaSpec).Domain)).length ≤ 9 * pk.length + 310
      rw [encode_sum_inl_len]
      have hW32 : (word256ToBytes bv).length = 32 := by simp [word256ToBytes]
      change 1 + (BitCodec.encode (8 : ℕ) ++ BitCodec.encode pk ++ BitCodec.encode (word256ToBytes bv)).length ≤ _
      rw [List.length_append, List.length_append, encode_bytes_len, encode_bytes_len, hW32]
      have h8 : (BitCodec.encode (8 : ℕ)).length ≤ 16 := by
        rw [encode_nat_len_eq]
        have := natToBits_len_le 8
        have : Nat.log 2 (8 + 1) ≤ 4 := by decide
        omega
      omega
    have := Nat.mul_le_mul_left 49 hLenQ; dsimp only [EC, ctEC]; omega
  have hRandBool : ∀ {Γ : List (Ty pqAtomicSig)},
      CompXB (I := I) Ans E EC
        (.bind (.sample (I := I) UniformSamplerTag.bool .unit) (.ret (.pair (.var .zero) .unit)))
        (fun _ => 6) := fun {Γ} =>
    .bind _ _ (fun _ => 6) (fun _ => 0) (fun _ => 6) (hSamp (Γ := Γ) (UniformSamplerTag.bool : I.smp.Samp) rfl)
      (CompXB.ret (A := Ans) (E := E) (EC := EC) _ (fun _ => 0) (fun _ => by simp [exprExtra]))
      (fun _ => ⟨le_rfl, fun _ _ => by omega⟩)
  let Γ1 : List (Ty pqAtomicSig) := [BV256, kemInT]
  let Γ2 : List (Ty pqAtomicSig) := [.opt (.prod (PB 32) (PB 1568)), BV256, kemInT]
  let Γ3 : List (Ty pqAtomicSig) := [.prod (PB 32) (PB 1568), .opt (.prod (PB 32) (PB 1568)), BV256, kemInT]
  let cEq2 (x : Bytes × Bytes × Bytes) : ℕ :=
    1377 * pqAtomicOps.cost (.pbytesEq 32 32) + 1377 * (x.2.2.length / w + 1)
  let cEqAll (x : Bytes × Bytes × Bytes) : ℕ :=
    1377 * pqAtomicOps.cost (.pbytesEq 1568 1568) + 1377 * (x.2.1.length / w + 1) + (cEq2 x + 6)
  simp only [ctCollCR, ctCollC, reSampC]
  refine .bind _ _ (fun _ => 6)
    (fun (ρ : Env Γ1) => ctCollX w (.cons (t := kemInT) (ρ.get (.succ .zero)) .nil) - 6)
    (ctCollX w) (hSamp (Γ := [kemInT]) (UniformSamplerTag.base AtomicBaseUnif.bv256 : I.smp.Samp) rfl) ?_
    (fun ρ => ⟨by simp only [ctCollX]; omega, fun _ _ => by simp only [ctCollX, Env.get]; omega⟩)
  refine .bind _ _
    (fun (ρ : Env Γ1) => 1377 * pqAtomicOps.cost .bv256ToPbytes32 + 1377 * 64 +
      (49 * (9 * (ρ.get (.succ .zero)).1.length + 310) + 68 * 2 ^ 17 + w + 14306))
    (fun (ρ : Env Γ2) => cEqAll (ρ.get (.succ (.succ .zero))))
    (fun (ρ : Env Γ1) => ctCollX w (.cons (t := kemInT) (ρ.get (.succ .zero)) .nil) - 6)
    (CompXB.query (A := Ans) (E := E) (EC := EC) (.inl (.inl PTag.kemEncaps)) _ _ fun (ρ : Env Γ1) => by
      have := hOpBv (ρ.get .zero); have := hQryX (ρ.get (.succ .zero)).1 (ρ.get .zero)
      change 0 + (0 + E.opX .bv256ToPbytes32 (ρ.get .zero)) +
        EC.queryX (.inl (.inl PTag.kemEncaps)) ((ρ.get (.succ .zero)).1, word256ToBytes (ρ.get .zero)) ≤ _
      omega)
    (CompXB.caseOpt (A := Ans) (E := E) (EC := EC) (.var .zero) _ _ (fun _ => 6)
      (fun (ρ : Env Γ3) => cEqAll (ρ.get (.succ (.succ (.succ .zero))))) _ hRandBool
      (CompXB.ite (A := Ans) (E := E) (EC := EC) _ _ _
        (fun (ρ : Env Γ3) => cEq2 (ρ.get (.succ (.succ (.succ .zero))))) (fun _ => 6) _
        (CompXB.ret (A := Ans) (E := E) (EC := EC) _ _ fun (ρ : Env Γ3) => by
          have := hOpEq 32 (ρ.get .zero).1 (ρ.get (.succ (.succ (.succ .zero)))).2.2
          change (0 + 0 + E.opX (.pbytesEq 32 32) ((ρ.get .zero).1, (ρ.get (.succ (.succ (.succ .zero)))).2.2)) + 0 ≤ _
          simpa only [cEq2, Nat.zero_add, Nat.add_zero] using this)
        hRandBool
        (fun (ρ : Env Γ3) => Nat.add_le_add
          (by dsimp only [exprExtra, Expr.eval]; rw [Nat.zero_add]
              exact hOpEq 1568 (ρ.get .zero).2 (ρ.get (.succ (.succ (.succ .zero)))).2.1)
          (by split_ifs
              · exact Nat.le_add_right _ 6
              · exact Nat.le_add_left 6 _)))
      (fun (ρ : Env Γ2) => by
        dsimp only [exprExtra, Expr.eval, cEqAll]; cases ρ.get .zero <;> (simp only [Option.elim, Env.get]; omega)))
    (fun (ρ : Env Γ1) =>
      ⟨by simp only [ctCollX, Env.get]; generalize (ρ.get (.succ .zero)).2.1.length / w = e1
          generalize (ρ.get (.succ .zero)).2.2.length / w = e2; omega,
       fun _ _ => by simp only [ctCollX, cEqAll, cEq2, Env.get]; generalize (ρ.get (.succ .zero)).2.1.length / w = e1
                     generalize (ρ.get (.succ .zero)).2.2.length / w = e2; omega⟩)

/-- **Universal native Word-RAM membership for `ctCollNat w hw`** across all `T ≥ 2 ^ 26` and
`D ≥ 2 ^ 24` (`RAMWordWindow w`: `64 ≤ w ≤ 192`). -/
theorem ctCollNat_nativeRAMWithin (w : ℕ) (hw : RAMWordWindow w)
    {T D : ℕ} (hT : 2 ^ 26 ≤ T) (hD : 2 ^ 24 ≤ D) :
    KemIndCcaNativeRAMWithin w T D (ctCollNat w hw) := by
  refine kemIndCcaNativeRAMWithin_mono ?_ hT hD
  have hw0 : 0 < w := by have := hw.1; omega
  have hw64 : 64 ≤ w := hw.1; have hw192 : w ≤ 192 := hw.2
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  refine ⟨ctCollNatG w hw, ?_, fun pk ct ss _ => rfl⟩
  let f := pqBaseSampFn w hw0; let I := reSampI pqKemCcaIface f
  let ws := (pqKemCcaWireSecW tightWidths).reSamp f; let e := ws.wireIso
  let Ans : AnsPred I := ctCollAns w hw0
  let ansW := ansBudgetSum (W₁ := primSpec) (W₂ := kemCcaSpec) primAnsBudget kemCcaAnsBudget
  let p := ctCollProg w hw; let T_ct := ctCollFuel w hw
  have hNE : ShortAnsNonemptyAt (primSpec + kemCcaSpec) ansW :=
    shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_kemCcaSpec
  let _ := ws.domCodec; let _ := ws.pairCodec
  have hQOn : QueryCodeOKOn (O := pqAtomicOps) w RAMMacros.none sEnc Ans 35
      (fun g => g = .inl (.inl PTag.kemEncaps))
      ((querySerReSamp (pqKemCcaQuerySer hw0) f).nativeQueryCode hw0 (2 ^ 17)) :=
    pqKemCca_reSamp_queryCodeOKOn_ans tightWidths f (A := Ans) (U := fun g => g = .inl (.inl PTag.kemEncaps))
      (fun _ hg => by subst hg; trivial) (fun _ hg _ _ => by subst hg; exact Iff.rfl)
      hw0 (lt_of_lt_of_le (by norm_num) hPow64)
  have hGen : GenOKC w RAMMacros.none sEnc Ans 35
      (compileComp w (pqEMF w) (ctEC w hw0) (ctCollCR w hw))
      (compLen (pqEMF w) (ctEC w hw0) (ctCollCR w hw))
      (compReq (pqEMF w) (ctEC w hw0) (ctCollCR w hw)) (ctCollX w) (ctCollCR w hw) :=
    asmCompileComp_okOn_on (pqEMF w) (atomicSampCodeR w hw0 rfl)
      ((querySerReSamp (pqKemCcaQuerySer hw0) f).nativeQueryCode hw0 (2 ^ 17))
      concreteCompMapCfmCode (fun g => g = .inl (.inl PTag.kemEncaps))
      (pqEMF_extOKOn_opB w 35 hw64 (by omega) RAMMacros.none)
      (atomicSampCodeR_ok35' (I := I) (w := w) (A := Ans) hw64 rfl)
      hQOn (concreteCompMapCfmCode_ok le_rfl) (by omega) (by omega)
      (ctCollCR_compXB w hw)
      (compOps_of_compOpsB pqMFOpB (ctCollCR w hw)
        (by simp only [ctCollCR, ctCollC, reSampC, reSampI, compOpsB]; decide))
      ⟨trivial, rfl, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩
  have hPaOf : ∀ (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote),
      (ansW ∘ e.toQ) ⟨g, x⟩ = 2 ^ 17 →
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y →
      (layEnc sEnc ((ansBridgeReSamp pqKemCcaAnsBridge f).codLay g) y).length ≤ 2 ^ 17 :=
    fun g x y hAnsEq hSh => by
      unfold ShortAnsAt at hSh; rw [hAnsEq] at hSh
      have hPair : (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q)).length =
          (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length +
            (layEnc sEnc ((ansBridgeReSamp pqKemCcaAnsBridge f).codLay g) y).length := by
        change (BitCodec.encode (⟨pqKemCcaAnsBridge.toQ g x, pqKemCcaAnsBridge.ansFwd g x y⟩ :
          Σ q : (primSpec + kemCcaSpec).Domain, (primSpec + kemCcaSpec).Range q)).length = _
        rw [pqKemCcaAnsBridge.sigma_split, List.length_append]; congr 1
        have hL := pqKemCcaAnsBridge.layEnc_ansBack g x (pqKemCcaAnsBridge.ansFwd g x y)
        rw [pqKemCcaAnsBridge.back_fwd g x y] at hL; exact congrArg List.length hL.symm
      omega
  have hPA : ∀ g x y, ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y := by
    rintro ((g₁ | g₂) | g₃) x y hSh
    · exact hPaOf _ x y (by dsimp only [Function.comp, ansW]; rw [← pqChalAnsBudget_eq_kemCca]; cases g₁ <;> rfl) hSh
    · trivial
    · exact hPaOf _ x y (by dsimp only [Function.comp, ansW]; rw [← pqChalAnsBudget_eq_kemCca]; cases g₃; rfl) hSh
  have hTgtBase : TargetRAMWithin (primSpec + kemCcaSpec) w ramWireMin ansW T_ct 1 (2 ^ 24) (ctCollNatG w hw) := by
    refine ⟨ramWireMin + 1 + T_ct, numRegs, p, false, ctCollProg_bits_le w hw, fun x hx => ?_⟩
    have hFitX : Fits w (BitCodec.encode x).length :=
      lt_of_le_of_lt hx (lt_of_lt_of_le (by unfold ramWireMin; norm_num) hPow64)
    have hReqLe : compReq (pqEMF w) (ctEC w hw0) (ctCollCR w hw) ≤ ctCollRoom :=
      (compReq_pqECNatReSamp_le_nodes (I := pqKemCcaIface) (cap := 2 ^ 17) hw64
        (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (ctCollCR w hw)).trans
        ((Nat.mul_le_mul_left 7 (ctCollCR_compNodes_le w hw)).trans (by unfold ctCollRoom; omega))
    have hBoolTime : ∀ b : Bool, 5 + (boolSer w).time b + 5 ≤ ctCollTS := fun b => by
      unfold boolSer ctCollTS
      have h := flatSer_time_le (S := pqAtomicSig) hw0 regLen_ge13 .bool trivial trivial [] b
      have hWE : (Ty.bool.wordEnc (S := pqAtomicSig) w b).length = 1 := by cases b <;> rfl
      have hN : tyNodes (S := pqAtomicSig) .bool = 1 := rfl
      rw [hWE, hN] at h; simp only [List.length_nil] at h; omega
    let tB := 35 * (ctCollCR w hw).cost + ctCollXMax; let hp_init := ctCollHB + (ctCollTD + tB)
    have hDs := desSerOK_of_V (natDesSerOK_initVR_at (I := I) (w := w) (σ := .unit) hw0 RAMMacros.none sEnc
      ctCollFB ctCollHB 3 ctCollRoom hp_init hp_init ctCollXMax
      (compLen (pqEMF w) (ctEC w hw0) (ctCollCR w hw))
      tB ctCollTD ctCollTS kemInLay (layW_kemIn (by omega)) kemInLay_noList (boolSer w)
      (compileComp w (pqEMF w) (ctEC w hw0) (ctCollCR w hw) (ctCollPC w hw).offs (ctCollPC w hw).dst (ctCollPC w hw).pre.length)
      (hGen.1 _ _ _) (fun bs b => bs = BitCodec.encode b) (fun _ => True) (fun _ => True)
      (fun _ _ => trivial)
      ⟨hw0, lt_of_lt_of_le (by have := ctCollCR_cost_le w hw; dsimp [hp_init, tB, ctCollHB, ctCollTD, ctCollXMax, ctCollTS]; omega) hPow64⟩
      ⟨by omega, by unfold ctCollHB; omega, by unfold ctCollFB ctCollRoom ctCollHB; omega⟩
      le_rfl le_rfl (x := x)
      (fun bs hEq => by
        rw [hEq, kemInLay_layEnc]
        refine (ndesSlopeTD_mono (L := kemInLay) (w := w) hx).trans ?_
        unfold ndesSlopeTD ctCollTD ramWireMin; rw [kemInLay_laySlope, kemInLay_layConst]; omega)
      (fun b _ => hBoolTime b) (fun v _ => boolSer_bits w [] v.1) (BitCodec.encode x)
      ⟨hFitX, by have := packBits_length hw0 (BitCodec.encode x); have := wordsFor_le_self w (BitCodec.encode x).length
                 unfold ramWireMin at hx; unfold ctCollHB; omega⟩
      (kemInLay_layEnc x).symm (kemInLay_layOK x) (kemIn_valFitsW_of_fits x hFitX))
    have hOK : PhaseOK w RAMMacros.none sEnc Ans p T_ct (RAMSnapshot.empty numRegs)
        (BitCodec.encode x) (ctCollCR w hw) (.cons x .nil) id
        (fun pr z => pr.1 = BitCodec.encode z.1 ∧ NatInvAt w sEnc ctCollHB hp_init hp_init .unit pr.2 z.2) :=
      phaseOK_of_genOKC hGen (ctCollPC w hw) hReqLe (RAMSnapshot.empty numRegs)
        (BitCodec.encode x) (.cons x .nil) (ctCollX_le_max w hw x hx) id _ hDs (ctCollCR_compFitsW w hw x hx)
    obtain ⟨c₀, hLoad⟩ : ∃ c₀, ramLoad w (RAMSnapshot.empty numRegs) (BitCodec.encode x) = some c₀ := by
      obtain ⟨c₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := hOK; exact ⟨c₀, hL⟩
    have hHaltsStep : RAMPhaseHaltsStepAt (primSpec + kemCcaSpec) w p T_ct 1 (ramWireMin + 1 + T_ct)
        ansW (fun _ => True) (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) := by
      refine ⟨c₀, hLoad, Computational.Proofs.WordRAM.Link.TransducerLink1.np_ramRunHaltsAt_iff.2
        (ramRunHaltsAt_of_supportAnsAt (primSpec + kemCcaSpec) hNE (fun _ _ => trivial) fun o ho => ?_)⟩
      have hoPhase : o ∈ supportAnsAt (spec := primSpec + kemCcaSpec) ansW
          (ramRunPhase (spec := primSpec + kemCcaSpec) w RAMMacros.none p T_ct
            (RAMSnapshot.empty numRegs) (BitCodec.encode x)) := by unfold ramRunPhase; rw [hLoad]; exact ho
      have hoSup := supportAnsAt_subset_support _ _ hoPhase
      rw [supportAnsAt_eq_supportWhere, ramRunPhase_transport e] at hoPhase
      have hoI := supportWhere_wireIso_subset e (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
        (ShortAnsAt (primSpec + kemCcaSpec) ansW) (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).mp ha) _ hoPhase
      obtain ⟨out, c_end, rfl, ht, hq, v, -, hRel⟩ :=
        phaseOK_where_halts_queries w RAMMacros.none sEnc Ans p T_ct (RAMSnapshot.empty numRegs)
          (BitCodec.encode x) (ctCollCR w hw) (.cons x .nil) id _ hOK
          (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA o hoI
      obtain ⟨_, -, X, hSub, hXCard⟩ :=
        Computational.Proofs.WordRAM.Form1.Accounting.ramRunPhase_acc w RAMMacros.none p T_ct
          (RAMSnapshot.empty numRegs) (BitCodec.encode x) out c_end hoSup
      have hCard : c_end.touched.card ≤ ramWireMin + 1 + T_ct := by
        have h1 := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
        simp only [RAMSnapshot.empty, Finset.empty_union, Finset.card_range] at h1
        have h2 := Computational.Proofs.WordRAM.Form1.Accounting.length_packBits_le w (BitCodec.encode x)
        omega
      exact ⟨out, c_end, rfl, ht, le_trans hq (by
        have hQ1 : (ctCollCR w hw).queries (fun _ => 1) (fun _ => 0) = 1 := rfl
        rw [hQ1]), hCard,
        ⟨v.1, [], by dsimp only at hRel; rw [hRel.1]; simpa using dec_enc lawfulBitCodec_bool v.1 []⟩, trivial⟩
    have hEqAns : eqOnAnsAt ansW (evalOracleRAM (spec := primSpec + kemCcaSpec) w RAMMacros.none p false T_ct x)
        (ctCollNatG w hw x) := by
      let implW := restrictAnsAt (spec := primSpec + kemCcaSpec) ansW
      let implI : QueryImpl (unifSpec + wireSpec I)
          (OracleComp (unifSpec + specAnsAt (primSpec + kemCcaSpec) ansW)) := implW ∘ₛ e.impl
      have hAnsIn : AnswersIn implI Ans := fun g a y hy => by
        change y ∈ support (simulateQ implW (e.impl (.inr ⟨g, a⟩))) at hy
        dsimp only [e] at hy; rw [WireIso.impl_inr, simulateQ_map] at hy
        change y ∈ support (e.ansBack ⟨g, a⟩ <$> simulateQ implW
          (liftM (OracleSpec.query (spec := unifSpec + (primSpec + kemCcaSpec)) (.inr (e.toQ ⟨g, a⟩))))) at hy
        rw [simulateQ_query] at hy
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, support_map, Set.mem_image,
          implW, restrictAnsAt] at hy
        obtain ⟨_, ⟨⟨a'', ha''⟩, -, rfl⟩, rfl⟩ := hy
        exact hPA g a (e.ansBack ⟨g, a⟩ a'') ((shortAnsAt_wireIso_iff e ansW ⟨g, a⟩ a'').mp ha'')
      obtain ⟨J, hJ1, hJ2, hJR⟩ := phaseOK_coup w RAMMacros.none sEnc Ans p T_ct
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) (ctCollCR w hw) (.cons x .nil) id _ hOK implI hAnsIn
      have hSimEq : simulateQ implI ((decodeOrDefault false ∘ Prod.fst) <$>
            evalRAMPhase (spec := wireSpec I) w RAMMacros.none p T_ct (RAMSnapshot.empty numRegs) (BitCodec.encode x)) =
          simulateQ implI (Prod.fst <$> wireEval (ctCollCR w hw) (.cons x .nil)) := by
        have hMarg : ∀ {α : Type} (f' : α → Bool) (m : OracleComp (unifSpec + wireSpec I) α),
            f' <$> OptionT.lift (simulateQ implI m) = OptionT.lift (simulateQ implI (f' <$> m)) := fun _ _ =>
          OptionT.ext (by rw [OptionT.run_map, OptionT.run_lift, OptionT.run_lift, simulateQ_map]
                          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, Option.map_some])
        have hCoupMap : Coup (· = ·)
            (OptionT.lift (simulateQ implI ((decodeOrDefault false ∘ Prod.fst) <$>
              evalRAMPhase (spec := wireSpec I) w RAMMacros.none p T_ct (RAMSnapshot.empty numRegs) (BitCodec.encode x))))
            (OptionT.lift (simulateQ implI (Prod.fst <$> wireEval (ctCollCR w hw) (.cons x .nil)))) :=
          ⟨(fun pq => (decodeOrDefault false pq.1.1, pq.2.1)) <$> J,
           by rw [show Prod.fst <$> ((fun pq => (decodeOrDefault false pq.1.1, pq.2.1)) <$> J) =
                (decodeOrDefault false ∘ Prod.fst) <$> (Prod.fst <$> J) by simp [Functor.map_map],
                hJ1, simulateQ_liftImpl]; exact hMarg _ _,
           by rw [show Prod.snd <$> ((fun pq => (decodeOrDefault false pq.1.1, pq.2.1)) <$> J) =
                Prod.fst <$> (Prod.snd <$> J) by simp [Functor.map_map],
                hJ2, simulateQ_liftImpl, id_map]; exact hMarg _ _,
           fun pq hpq => by
             simp only [OptionT.run_map, support_map, Set.mem_image] at hpq
             obtain ⟨_ | ⟨pr, z⟩, hMem, hEq⟩ := hpq
             · simp at hEq
             · simp only [Option.map_some, Option.some.injEq] at hEq; subst hEq
               have hOut := (hJR (pr, z) hMem).1; dsimp only at hOut ⊢; rw [hOut]; unfold decodeOrDefault
               have hD := dec_enc lawfulBitCodec_bool z.1 []; simp only [List.append_nil] at hD; rw [hD]⟩
        have hLift := congrArg (fun m => (fun o : Option Bool => o.getD false) <$> m) (congrArg OptionT.run (Coup.eq hCoupMap))
        simp only [OptionT.run_lift, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, Option.getD_some, bind_pure] at hLift
        simpa only [map_eq_bind_pure_comp] using hLift
      have hEvalEq : evalOracleRAM (spec := primSpec + kemCcaSpec) w RAMMacros.none p false T_ct x =
          (decodeOrDefault false ∘ Prod.fst) <$>
            evalRAMPhase (spec := primSpec + kemCcaSpec) w RAMMacros.none p T_ct
              (RAMSnapshot.empty numRegs) (BitCodec.encode x) := by
        unfold evalOracleRAM evalRAMPhase; rw [map_eq_bind_pure_comp, bind_assoc]
        exact bind_congr fun o => by cases o with
          | none => rfl
          | some pr => dsimp [Function.comp, decodeOrDefault]; cases hDec : BitCodec.decode (α := Bool) pr.1 <;> simp [hDec, decodeOrDefault]
      unfold eqOnAnsAt; rw [hEvalEq, evalRAMPhase_transport e, ← simulateQ_map, simulateQ_comp_eq]
      change simulateQ implI _ = simulateQ implW (Prod.fst <$> simulateQ e.impl (wireEval (ctCollCR w hw) (.cons x .nil)))
      conv_rhs => rw [simulateQ_map, simulateQ_comp_eq, ← simulateQ_map]
      exact hSimEq
    exact ⟨hHaltsStep, hEqAns⟩
  exact targetRAMWithin_mono hTgtBase (ctCollFuel_le w hw) le_rfl le_rfl

/-- **Unconditional native Word-RAM upper bound on `hndlCtCollSpecAdv`:**
for every `RAMWordWindow w`, `T ≥ 2 ^ 26`, `D ≥ 2 ^ 24`, `q_prim ≥ 1`,
`KemIndCca P hndlCtCollSpecAdv ≤ InSecKemIndCca P w T D q_dec q_prim`. -/
theorem kemIndCca_hndlCtCollSpecAdv_le_inSec (P : Primitives)
    {w T D q_dec q_prim : ℕ} (hw : RAMWordWindow w)
    (hT : 2 ^ 26 ≤ T) (hD : 2 ^ 24 ≤ D) (hQ : 1 ≤ q_prim) :
    KemIndCca P hndlCtCollSpecAdv ≤ InSecKemIndCca P w T D q_dec q_prim := by
  rw [← kemIndCca_ctCollNat_eq P w hw]
  exact le_inSecKemIndCca ⟨ctCollNat_bounded w hw, Nat.zero_le q_dec, hQ⟩
    (ctCollNat_nativeRAMWithin w hw hT hD)

end Computational.Proofs.Hndl.WordRAM.Pqxdh.CtCollNat
