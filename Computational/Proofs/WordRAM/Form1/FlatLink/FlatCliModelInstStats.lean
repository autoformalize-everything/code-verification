/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd -- proof-setup: allow-public-import keyIndPqMFRedsTOf, KeyIndNatFuels, UnboundedSide appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Tight27 -- proof-setup: allow-public-import cliHop1Transducer, cliHop1PhaseResidual_of_ramWidthOK, cliHop1QueryCodecSpecTotal appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc -- proof-setup: allow-public-import haltedKindWideTransducer, HaltedKindRedCodeResidualWide, kindNatRC appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight, relocTransducer2BitsTight appear in public signatures
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqMFTightReloc
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
import Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessQuerySer
import ProofLib.Solvers

/-!
# Concrete Relocation-Bit Statistics (`FlatCliModelInstStats`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only).
Provides site-count bridges and tight `relocTransducer{1,2}BitsTight` + `advDispFuel` bounds on
all 5 concrete transducers (`KeyInd.{sig,gdh,shcr}`, `haltedKindWideTransducer`,
`cliHop1Transducer`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats

open scoped BigOperators
open OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec OracleRAMTransducer RAMCond RAMInstr RAMProgram
  RAMWidthOK RAMWordWindow TwoStageRAMTransducer ramTime)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E.Abstract (ModelPrimBundle cliAdapterStepCostMin sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG BhG ModelPrimArgs modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Expr Iface Ops Sig SigCodec Ty Var
  atomicAdapterOps atomicPureOps atomicSig liftRen)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (IfaceHom OpsHom adapterCodecHom adapterIfaceHom
  adapterOpsHom castComp castCompCtx mapComp mapCostedReduction)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (cliAdapterChArm cliAdapterDlArm
  cliAdapterIjArm cliAdapterTrArm cliToModelAdapterProg)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (CliToModelAdapterProgHonest cliQuery
  e2eBhAdapterIface)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl RestQ SampQTbl TEmbed guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Comp (inlR)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterIface adapterRest)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (atomicEncodeSessionRecordTbl)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (Slots numRegs)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Compile.Phase (regX)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd (keyInd_gdh_rawStats
  keyInd_gdh_raw_descBits_le keyInd_shcr_rawStats keyInd_shcr_raw_descBits_le keyInd_sig_rawStats
  keyInd_sig_raw_descBits_le)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (countHalt countQuery)
open Computational.Proofs.WordRAM.Compile.Prims (storeSlot)
open Computational.Proofs.WordRAM.Compile.QueryG (regD)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (cliHop1PhaseResidual_of_ramWidthOK
  cliHop1PhaseResidual_of_ramWidthOK_rc_caps27)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (NoSamples adapterCompileIfaceR adapterSampCodeR
  cliAdapterHop1PureSat cliAdapterHop1PureSat_queriesIn_active cliHop1Transducer
  e2eBhAdapterCodecSat e2eBhAdapterIfaceR hop1ActiveTag hop1EMF hop1ExtraTbl hop1KFuel0 hop1KFuel1
  pureAdapterRedOf qStart_and_width_bounds withAdapterCodecSat)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodeTotal
  cliHop1QueryCodecSpecTotal ctlClampDesCode rrAcceptedArm0 rrCheckBody0 rrChkNat0
  rrClampDesCode rrInnerIte0 rrSomeArm0)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Tight27
  (cliHop1Transducer_raw_len_and_descBits_le)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc (cliAdapterHop1Prog_tight_bounds
  cliAdapterHop1PureSat_tight_eq compLen_hop1_le hop1OpLen hop1TagLen tightCompLen)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched (cliSessIdxSer)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliAdapterHop1Handle
  cliAdapterHop1Prog cliAdapterKiOrCtlArmHop1 cliAdapterSmDispatch)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (PlainExt PlainGen QueryCountsOK
  compileComp_concreteExtCodeC_counts compilePhase_counts_le kindMTag kindQTag
  plainExt_compFullEMFInst plainExt_loopBase plainGen_atomicSampCodeR plainProg_compFinishPC
  plainProg_compHandlePC plainProg_compInitPC queryCountsOK_compKindQueryCode17)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS codeQueryNS keyIndChalSer
  keyIndRespDesCode nsersProd nwSerCodeS optBaseTailDesCode qSeg1S sLayKDesCode sidChalSer
  zeroLenGuardBlk)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PlainProg isHaltInstr
  isPlainInstr isQueryInstr plainProg_append plainProg_cons plainProg_counts_zero progHaltCount
  progHaltCount_append progMacroCount progMacroCount_append progQueryCount progQueryCount_append)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (compQW
  kindTransducer_raw_stats_of_uCompG)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits (redsHalted_kindRed_cresLe)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (HaltedKindRedCodeResidualWide
  compExtraTblInst compExtraTblInst_eq_orElse compFullEMFInst compTwoOpsInst
  haltedKindWideBaseTransducer haltedKindWideTransducer)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC kindXF kindXI
  kindXS)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNatTDF compNatTDI compNatTDS compNatTSF compNatTSI compNatTSS)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindSampCode hwPos zeroStepAtZero)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compBaseMFTbl compFullEMF
  compFullTbl compUnInl)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (keyIndPqMFRedsTOf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedSide)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispFuel_le_of_lt_pow
  advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Native.Code (cpFrame rdBase)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesComb (ndesOpt ndesOptCode ndesProd ndesSum ndesSumCode)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwCode)
open Computational.Proofs.WordRAM.Native.DesI (NDesI ndesBase)
open Computational.Proofs.WordRAM.Native.DesList (ndesList ndesListCode)
open Computational.Proofs.WordRAM.Native.DesTag (ndesTag ndesTagCode ntagCons ntagConsCode)
open Computational.Proofs.WordRAM.Native.Layout (Frame Lay TagLay)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserBranch)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nserNat nserPrefixed wrConstSeq)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer regQ_ge13 tyFlat)

/-! ## §1. Site-Count & `advDispFuel` Bridges -/

section SiteBridges

theorem advQuerySitesAux_length_eq_countQuery {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advQuerySitesAux pc p).length = countQuery p
  | _, [] => rfl
  | pc, i :: tl => by cases i <;> simp [advQuerySitesAux, countQuery, advQuerySitesAux_length_eq_countQuery (pc + 1) tl]

theorem advHaltSitesAux_length_eq_countHalt {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advHaltSitesAux pc p).length = countHalt p
  | _, [] => rfl
  | pc, i :: tl => by cases i <;> simp [advHaltSitesAux, countHalt, advHaltSitesAux_length_eq_countHalt (pc + 1) tl]

theorem advQuerySitesAux_length_eq_progQueryCount {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advQuerySitesAux pc p).length = progQueryCount p
  | _, [] => rfl
  | pc, i :: tl => by cases i <;> simp [advQuerySitesAux, progQueryCount, isQueryInstr, List.countP_cons, advQuerySitesAux_length_eq_progQueryCount (pc + 1) tl]

theorem advHaltSitesAux_length_eq_progHaltCount {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advHaltSitesAux pc p).length = progHaltCount p
  | _, [] => rfl
  | pc, i :: tl => by cases i <;> simp [advHaltSitesAux, progHaltCount, isHaltInstr, List.countP_cons, advHaltSitesAux_length_eq_progHaltCount (pc + 1) tl]

theorem advQH_sum_le_length {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r),
      (advQuerySitesAux pc p).length + (advHaltSitesAux pc p).length ≤ p.length
  | _, [] => le_rfl
  | pc, i :: tl => by
      have ih := advQH_sum_le_length (pc + 1) tl
      cases i <;> simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons] <;> omega

theorem relocTransducer1BitsTight_eq (R : OracleRAMTransducer) :
    relocTransducer1BitsTight R =
      R.descBits + 443 * (R.initP.length + R.handleP.length + R.finishP.length) +
        4929 * ((advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handleP).length +
          (advQuerySitesAux 0 R.finishP).length) +
        1409 * ((advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handleP).length +
          (advHaltSitesAux 0 R.finishP).length) +
        1518 := by
  unfold relocTransducer1BitsTight relocPhaseBitsTight OracleRAMTransducer.descBits
  nat_ring

theorem relocTransducer2BitsTight_eq (R : TwoStageRAMTransducer) :
    relocTransducer2BitsTight R =
      R.descBits +
        443 * (R.initP.length + R.handlePreP.length + R.chDoneP.length +
          R.resumeP.length + R.handlePostP.length + R.finishP.length) +
        4929 * ((advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handlePreP).length +
          (advQuerySitesAux 0 R.chDoneP).length + (advQuerySitesAux 0 R.resumeP).length +
          (advQuerySitesAux 0 R.handlePostP).length + (advQuerySitesAux 0 R.finishP).length) +
        1409 * ((advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handlePreP).length +
          (advHaltSitesAux 0 R.chDoneP).length + (advHaltSitesAux 0 R.resumeP).length +
          (advHaltSitesAux 0 R.handlePostP).length + (advHaltSitesAux 0 R.finishP).length) +
        3036 := by
  unfold relocTransducer2BitsTight relocPhaseBitsTight TwoStageRAMTransducer.descBits
  nat_ring

end SiteBridges

/-! ## §2. Exact `relocTransducer{1,2}BitsTight` & `advDispFuel` on All 5 Concrete Transducers -/

section ConcreteRelocStats

private abbrev Reloc1Spec (R : OracleRAMTransducer) (B L Q H d : ℕ) : Prop :=
  relocTransducer1BitsTight R ≤ B + 443 * L + 4929 * Q + 1409 * H + 1518 ∧
  R.initP.length + R.handleP.length + R.finishP.length ≤ L ∧
  (advQuerySitesAux 0 R.initP).length ≤ Q ∧ (advQuerySitesAux 0 R.handleP).length ≤ Q ∧
  (advQuerySitesAux 0 R.finishP).length ≤ Q ∧
  advDispFuel (advQuerySitesAux 0 R.initP).length ≤ d ∧
  advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ d ∧
  advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ d

private theorem reloc1_of_siteCounts (R : OracleRAMTransducer) {B L Q H d : ℕ}
    (hDesc : R.descBits ≤ B) (hLen : R.initP.length + R.handleP.length + R.finishP.length ≤ L)
    (hQ : (advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handleP).length +
      (advQuerySitesAux 0 R.finishP).length ≤ Q)
    (hH : (advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handleP).length +
      (advHaltSitesAux 0 R.finishP).length ≤ H)
    (hd : 1 ≤ d) (hQlt : Q < 2 ^ d) : Reloc1Spec R B L Q H d := by
  have hRel := relocTransducer1BitsTight_eq R
  exact ⟨by omega, hLen, by omega, by omega, by omega,
    advDispFuel_le_of_lt_pow hd (by omega), advDispFuel_le_of_lt_pow hd (by omega),
    advDispFuel_le_of_lt_pow hd (by omega)⟩

private theorem reloc1_of_counts (R : OracleRAMTransducer) {B L Q H d : ℕ}
    (hDesc : R.descBits ≤ B) (hLen : R.initP.length + R.handleP.length + R.finishP.length ≤ L)
    (hQ : countQuery R.initP + countQuery R.handleP + countQuery R.finishP ≤ Q)
    (hH : countHalt R.initP + countHalt R.handleP + countHalt R.finishP ≤ H)
    (hd : 1 ≤ d) (hQlt : Q < 2 ^ d) : Reloc1Spec R B L Q H d := by
  simp only [← advQuerySitesAux_length_eq_countQuery 0] at hQ
  simp only [← advHaltSitesAux_length_eq_countHalt 0] at hH
  exact reloc1_of_siteCounts R hDesc hLen hQ hH hd hQlt

/-- Exact `relocTransducer1BitsTight`, raw phase lengths, query-site counts, and `advDispFuel ≤ 9`
for `KeyInd.sig` (`≤ 431,046,558` bits). -/
theorem keyInd_sig_relocBitsTight_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    let R := (keyIndPqMFRedsTOf S b hs.1.1 n F).sig
    relocTransducer1BitsTight R ≤ 431046558 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 756303 ∧
    (advQuerySitesAux 0 R.initP).length ≤ 268 ∧
    (advQuerySitesAux 0 R.handleP).length ≤ 268 ∧
    (advQuerySitesAux 0 R.finishP).length ≤ 268 ∧
    advDispFuel (advQuerySitesAux 0 R.initP).length ≤ 9 ∧
    advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ 9 ∧
    advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ 9 := by
  have st := keyInd_sig_rawStats hs F
  exact reloc1_of_counts (L := 756303) (d := 9) _ (keyInd_sig_raw_descBits_le hs F)
    (by have := st.len1_le; have := st.len2_le; have := st.len3_le; omega)
    st.qrys_le st.hlts_le (by decide) (by decide)

/-- Exact `relocTransducer1BitsTight`, raw phase lengths, query-site counts, and `advDispFuel ≤ 9`
for `KeyInd.gdh` (`≤ 446,729,094` bits). -/
theorem keyInd_gdh_relocBitsTight_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    let R := (keyIndPqMFRedsTOf S b hs.1.1 n F).gdh
    relocTransducer1BitsTight R ≤ 446729094 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 785663 ∧
    (advQuerySitesAux 0 R.initP).length ≤ 280 ∧
    (advQuerySitesAux 0 R.handleP).length ≤ 280 ∧
    (advQuerySitesAux 0 R.finishP).length ≤ 280 ∧
    advDispFuel (advQuerySitesAux 0 R.initP).length ≤ 9 ∧
    advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ 9 ∧
    advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ 9 := by
  have st := keyInd_gdh_rawStats hs F
  exact reloc1_of_counts (L := 785663) (d := 9) _ (keyInd_gdh_raw_descBits_le hs F)
    (by have := st.len1_le; have := st.len2_le; have := st.len3_le; omega)
    st.qrys_le st.hlts_le (by decide) (by decide)

/-- Exact `relocTransducer2BitsTight`, raw phase lengths, query-site counts, and `advDispFuel ≤ 8`
for 2-stage `KeyInd.shcr` (`≤ 541,887,868` bits). -/
theorem keyInd_shcr_relocBitsTight_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    let R := (keyIndPqMFRedsTOf S b hs.1.1 n F).shcr
    relocTransducer2BitsTight R ≤ 541887868 ∧
    R.initP.length + R.handlePreP.length + R.chDoneP.length ≤ 483603 ∧
    R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ 488003 ∧
    ((advQuerySitesAux 0 R.initP).length ≤ 172 ∧
     (advQuerySitesAux 0 R.handlePreP).length ≤ 172 ∧
     (advQuerySitesAux 0 R.chDoneP).length ≤ 172 ∧
     (advQuerySitesAux 0 R.resumeP).length ≤ 168 ∧
     (advQuerySitesAux 0 R.handlePostP).length ≤ 168 ∧
     (advQuerySitesAux 0 R.finishP).length ≤ 168) ∧
    (advDispFuel (advQuerySitesAux 0 R.initP).length ≤ 8 ∧
     advDispFuel (advQuerySitesAux 0 R.handlePreP).length ≤ 8 ∧
     advDispFuel (advQuerySitesAux 0 R.chDoneP).length ≤ 8 ∧
     advDispFuel (advQuerySitesAux 0 R.resumeP).length ≤ 8 ∧
     advDispFuel (advQuerySitesAux 0 R.handlePostP).length ≤ 8 ∧
     advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ 8) := by
  dsimp only
  have st := keyInd_shcr_rawStats hs F
  have hDesc := keyInd_shcr_raw_descBits_le hs F
  have hQ1 := st.qrys1_le; have hQ2 := st.qrys2_le
  have hH1 := st.hlts1_le; have hH2 := st.hlts2_le
  simp only [← advQuerySitesAux_length_eq_countQuery 0] at hQ1 hQ2
  simp only [← advHaltSitesAux_length_eq_countHalt 0] at hH1 hH2
  have hRel := relocTransducer2BitsTight_eq (keyIndPqMFRedsTOf S b hs.1.1 n F).shcr
  have := st.len1_le; have := st.len2_le; have := st.len3_le
  have := st.len4_le; have := st.len5_le; have := st.len6_le
  have mkDf : ∀ {k : ℕ}, k ≤ 172 → advDispFuel k ≤ 8 :=
    fun hk => advDispFuel_le_of_lt_pow (by decide) (by bound_solve : _ < 2 ^ 8)
  exact ⟨by omega, by omega, by omega,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨mkDf (by omega), mkDf (by omega), mkDf (by omega),
     mkDf (by omega), mkDf (by omega), mkDf (by omega)⟩⟩

private theorem zeroStepAtZero_apply_eq_local (qTot : ℕ) (R : OracleRAMTransducer)
    (f : OracleRAMTransducer → ℕ) (h : f { R with tStep := 0 } = f R) :
    f (zeroStepAtZero qTot R) = f R := by
  unfold zeroStepAtZero; split_ifs <;> [exact h; rfl]

/-- Exact `relocTransducer1BitsTight`, raw phase lengths, query-site counts (`≤ 83`), and
`advDispFuel ≤ 7` for Composition `#66 kindRed` (`haltedKindWideTransducer`, `≤ 330,452,040` bits). -/
theorem haltedKindWideTransducer_relocBitsTight_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW))
    (hrc : res.rc = kindNatRC S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let R_kind := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) res
    relocTransducer1BitsTight R_kind ≤ 330452040 ∧
    R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 600203 ∧
    (advQuerySitesAux 0 R_kind.initP).length ≤ 83 ∧
    (advQuerySitesAux 0 R_kind.handleP).length ≤ 83 ∧
    (advQuerySitesAux 0 R_kind.finishP).length ≤ 83 ∧
    advDispFuel (advQuerySitesAux 0 R_kind.initP).length ≤ 7 ∧
    advDispFuel (advQuerySitesAux 0 R_kind.handleP).length ≤ 7 ∧
    advDispFuel (advQuerySitesAux 0 R_kind.finishP).length ≤ 7 := by
  dsimp only [haltedKindWideTransducer, haltedKindWideBaseTransducer]
  rw [hrc]
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let sc := compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qcs.qc
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let R_kind := zeroStepAtZero qTot (withKindFuels (compileRedB 35 w E EC Rk rc) [res.f0, res.f1])
  obtain ⟨hLen, _, hDesc, hQW⟩ := kindTransducer_raw_stats_of_uCompG S ℓ MP qep w n hWin hLaw
    hPtW b qStart qs hW qTot res.f0 res.f1
    (redsHalted_kindRed_cresLe (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst)
  have hQ := queryCountsOK_compKindQueryCode17 S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (hwFour hWin)
  let nIO := sessionIOBound ℓ qep n
  let rH := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ MP.P
    MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed
  have hP1 := plainProg_compInitPC ℓ w Pt (hwPos hWin) (compNatFB nIO) (compNatHB nIO)
    (compReq E EC Rk.init) kindXI (compLen E EC Rk.init) (compNatTDI w) compNatTSI 3
  have hP2 := plainProg_compHandlePC S ℓ w Pt (hwFour hWin) (compNatFB nIO)
    (compReq E EC Rk.handle) (kindXS rH.handle.cost nIO) (compLen E EC Rk.handle)
    (compNatTDS w nIO) (compNatTSS ℓ) 3
  have hP3 := plainProg_compFinishPC ℓ w Pt (hwPos hWin) (compNatFB nIO)
    (compReq E EC Rk.finish) (kindXF rH.finish.cost) (compLen E EC Rk.finish)
    (compNatTDF w) compNatTSF 3
  have hS : ∀ s, PlainGen (sc.gS s) := fun s => plainGen_atomicSampCodeR (hwPos hWin) rfl s
  obtain ⟨hQ1, hH1, _⟩ := compilePhase_counts_le w E (plainExt_compFullEMFInst ℓ Pt w hWin) _ hS qcs.qc _ _ _ hQ rc.init hP1.1 hP1.2 Rk.init
  obtain ⟨hQ2, hH2, _⟩ := compilePhase_counts_le w E (plainExt_compFullEMFInst ℓ Pt w hWin) _ hS qcs.qc _ _ _ hQ rc.step hP2.1 hP2.2 Rk.handle
  obtain ⟨hQ3, hH3, _⟩ := compilePhase_counts_le w E (plainExt_compFullEMFInst ℓ Pt w hWin) _ hS qcs.qc _ _ _ hQ rc.fin hP3.1 hP3.2 Rk.finish
  have hQSum : compQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.init +
      compQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.handle +
      compQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.finish ≤ 80 * 1 + 3 * 1 :=
    hQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) 1 1 (fun _ _ => le_rfl) (fun _ => le_rfl)
  have hZ : ∀ (f : OracleRAMTransducer → ℕ),
      (f { withKindFuels (compileRedB 35 w E EC Rk rc) [res.f0, res.f1] with tStep := 0 } =
        f (withKindFuels (compileRedB 35 w E EC Rk rc) [res.f0, res.f1])) →
      f R_kind = f (withKindFuels (compileRedB 35 w E EC Rk rc) [res.f0, res.f1]) :=
    fun f h => zeroStepAtZero_apply_eq_local qTot _ f h
  refine reloc1_of_siteCounts (B := 64030312) (L := 600203) (Q := 83) (H := 86) (d := 7) R_kind
    hDesc hLen ?_ ?_ (by decide) (by decide)
  · simp only [advQuerySitesAux_length_eq_progQueryCount,
      hZ (fun X => progQueryCount X.initP) rfl, hZ (fun X => progQueryCount X.handleP) rfl,
      hZ (fun X => progQueryCount X.finishP) rfl]
    dsimp only [withKindFuels, compileRedB, Compile.Transducer.mkTransducer, EC]; omega
  · simp only [advHaltSitesAux_length_eq_progHaltCount,
      hZ (fun X => progHaltCount X.initP) rfl, hZ (fun X => progHaltCount X.handleP) rfl,
      hZ (fun X => progHaltCount X.finishP) rfl]
    dsimp only [withKindFuels, compileRedB, Compile.Transducer.mkTransducer, EC]; omega

/-! ### Hop-1 CLI Adapter (`cliHop1Transducer`) `PlainExt`, `QueryCountsOK`, and `relocTransducer1BitsTight` -/

private theorem plainExt_hop1EMF (ℓ w : ℕ) (hWin : RAMWordWindow w) :
    PlainExt (hop1EMF ℓ w) := by
  have hFull := plainExt_compFullEMFInst ℓ X25519Pt w hWin
  refine ⟨hFull.findB, hFull.anyB, hFull.mapB, hFull.foldrB, fun o ga la hga => ?_⟩
  have hF := hFull.op o ga la hga
  cases o with
  | spqrStateSplit =>
      dsimp only [hop1EMF, compFullEMFInst, compFullEMF, inlineE, withInlineE, compFullTbl,
        InlineTbl.orElse, hop1ExtraTbl] at hF ⊢
      cases hB : compBaseMFTbl ℓ X25519Pt w .spqrStateSplit with
      | none => simpa [hB] using (plainExt_loopBase (atomicPureOps ℓ X25519Pt)).op .spqrStateSplit ga la hga
      | some _ => rw [hB] at hF; exact hF
  | _ =>
      dsimp only [hop1EMF, compFullEMFInst, compFullEMF, inlineE, withInlineE, compFullTbl] at hF ⊢
      rw [compExtraTblInst_eq_orElse] at hF
      simpa [hop1ExtraTbl, InlineTbl.orElse, atomicSpqrStateSplitTbl, atomicEncodeSessionRecordTbl] using hF

section PlainProgHelpers

private theorem plainProg_app {r : ℕ} {p q : RAMProgram r} (hp : PlainProg p) (hq : PlainProg q) :
    PlainProg (p ++ q) := plainProg_append.mpr ⟨hp, hq⟩

private theorem plainProg_iteC {cnd : RAMCond numRegs} {o : ℕ}
    {el th : ℕ → List (RAMInstr numRegs)}
    (hel : ∀ o', PlainProg (el o')) (hth : ∀ o', PlainProg (th o')) :
    PlainProg (iteC cnd o el th) :=
  plainProg_cons.mpr ⟨rfl, plainProg_app (hel _) (plainProg_cons.mpr ⟨rfl, hth _⟩)⟩

local macro "pp_step" : tactic =>
  `(tactic| repeat' (first
    | exact rfl
    | exact plainProg_cons.mpr ⟨rfl, ?_⟩
    | apply plainProg_app
    | (apply plainProg_iteC <;> intro _)))

private theorem plainProg_navCode (π : List Bool) : PlainProg (navCode π) := by
  refine plainProg_cons.mpr ⟨rfl, ?_⟩
  induction π with
  | nil => rfl
  | cons b tl ih => exact plainProg_app (by cases b <;> rfl) ih

private theorem plainProg_wrConstSeq (lenR : Fin numRegs) (bs : List Bool) (o : ℕ) :
    PlainProg (wrConstSeq lenR bs o) := by
  induction bs generalizing o with
  | nil => rfl
  | cons b tl ih => exact plainProg_app (by cases b <;> rfl) (ih _)

section SerPlain
variable {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

private theorem plainProg_nserPrefixed {t : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (A : NSerI w enc lenR t π)
    (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) :
    PlainProg ((nserPrefixed h13 pre A).code o) :=
  plainProg_app (plainProg_wrConstSeq lenR pre o) (hA _)

private theorem plainProg_nserBranch {t u : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) (A : NSerI w enc lenR t (π ++ [true]))
    (B : NSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, PlainProg (A.code o)) (hB : ∀ o, PlainProg (B.code o)) (o : ℕ) :
    PlainProg ((nserBranch h13 A B).code o) :=
  plainProg_app (plainProg_navCode π) (plainProg_cons.mpr ⟨rfl, plainProg_iteC hB hA⟩)

private theorem plainProg_sessFlatSer [SigCodec S] (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool) (o : ℕ),
      PlainProg ((flatSer (w := w) h13 t ht π).code o)
  | .base _, _, π, _ | .bool, _, π, _ | .nat, _, π, _ =>
      plainProg_app (plainProg_navCode π) (plainProg_cons.mpr ⟨rfl, rfl⟩)
  | .unit, _, _, _ => rfl
  | .opt t, ht, π, _ =>
      plainProg_app (plainProg_navCode π) (plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 t ht (π ++ [false]) _)) (fun _ => rfl))
  | .prod t u, ht, π, o =>
      plainProg_app (plainProg_sessFlatSer h13 t (Bool.and_eq_true_iff.1 ht).1 (π ++ [false]) o)
        (plainProg_sessFlatSer h13 u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _)
  | .sum t u, ht, π, _ =>
      plainProg_app (plainProg_navCode π) (plainProg_cons.mpr ⟨rfl, plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _))
        (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 t (Bool.and_eq_true_iff.1 ht).1 (π ++ [true]) _))⟩)
  | .list _, ht, _, _ | .tbl _, ht, _, _ => Bool.noConfusion ht

private theorem plainProg_nwSerCodeS {stk : ℕ} {t : Ty S}
    (S0 : NSerS w enc lenR stk t []) (src : Fin numRegs) (o : ℕ)
    (hS : ∀ o', PlainProg (S0.code o')) : PlainProg (nwSerCodeS S0 src o) := by
  unfold nwSerCodeS; pp_step; exact hS _

private theorem plainProg_cpFrame (fr : Frame) (o : ℕ) : PlainProg (cpFrame fr o) := by
  induction fr generalizing o with
  | fixed _ | listFixed _ => rfl
  | seq _ _ ihf ihg => exact plainProg_app (ihf o) (ihg _)

mutual
private theorem plainProg_ndes (hw : 0 < w) : ∀ {t : Ty S} (L : Lay t) (hL : LayW w L) (o : ℕ),
    PlainProg ((ndes w enc hw L hL).code o)
  | _, .unit, _, _ | _, .bool, _, _ | _, .nat, _, _ | _, .natFix _, _, _ => rfl
  | _, .base _ fr, _, _ => by dsimp only [ndes, ndesBase, rdBase]; pp_step; exact plainProg_cpFrame fr _
  | _, .opt L, hL, _ => by dsimp only [ndes, ndesOpt, ndesOptCode]; pp_step; exact plainProg_ndes hw L hL _
  | _, .sum L M, hLM, _ => by
      dsimp only [ndes, ndesSum, ndesSumCode]; pp_step
      · exact plainProg_ndes hw M hLM.2 _
      · exact plainProg_ndes hw L hLM.1 _
  | _, .prod L M, hLM, _ => by
      dsimp only [ndes, ndesProd]; pp_step
      · exact plainProg_ndes hw L hLM.1 _
      · exact plainProg_ndes hw M hLM.2 _
  | _, .list L, hL, _ => by dsimp only [ndes, ndesList, ndesListCode]; pp_step; exact plainProg_ndes hw L hL _
  | _, .tag T, hT, _ => by dsimp only [ndes, ndesTag, ndesTagCode]; pp_step; exact plainProg_ntag hw T hT.2 _

private theorem plainProg_ntag (hw : 0 < w) : ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : ℕ),
    PlainProg ((ntag w enc hw T hT).code o)
  | _, .one L, hL, o => plainProg_ndes hw L hL o
  | _, .cons L T, hLT, _ => by
      dsimp only [ntag, ntagCons, ntagConsCode]; pp_step
      · exact plainProg_ntag hw T hLT.2 _
      · exact plainProg_ndes hw L hLT.1 _
end

private theorem plainProg_nwCode {t : Ty S} {L : Lay t} (D : NDesI w enc L) (inp off dstR : Fin numRegs) (o : ℕ)
    (hD : ∀ o', PlainProg (D.code o')) : PlainProg (nwCode D inp off dstR o) := by
  unfold nwCode; pp_step; exact hD _

end SerPlain

private theorem plainProg_sidChalSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre π : List Bool) (o : ℕ) :
    PlainProg ((sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).code o) := by
  unfold sidChalSer
  repeat refine plainProg_nserBranch h13 _ _ (plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _)) (fun _ => ?_) _
  exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) _

private theorem plainProg_keyIndChalSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : ℕ) :
    PlainProg ((keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).code o) := by
  unfold keyIndChalSer
  repeat (
    refine plainProg_nserBranch h13 _ _ (fun _ => ?_) (fun _ => ?_) _
    · first
      | exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) _
      | exact plainProg_sidChalSer S w h13 _ _ _)
  exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) _

private theorem plainProg_cliSessIdxSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (gS : _root_.ReductionDsl.E2ESessionTag) (o : ℕ) :
    PlainProg ((cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).code o) := by
  unfold cliSessIdxSer nsersProd
  exact plainProg_app
    (plainProg_nserPrefixed regQ_ge13 _ _ (fun _ => by
      unfold Computational.Proofs.WordRAM.Native.SerI.nserNat
      exact plainProg_app (plainProg_navCode _) (plainProg_cons.mpr ⟨rfl, rfl⟩)) _)
    (plainProg_nserPrefixed regQ_ge13 _ _ (plainProg_sessFlatSer regQ_ge13 _ _ _) _)

private theorem plainProg_rrCheckBody0 (w o : ℕ) : PlainProg (rrCheckBody0 w o) := by
  unfold rrCheckBody0 rrSomeArm0 rrAcceptedArm0 rrInnerIte0 rrChkNat0; pp_step

private theorem counts_codeQueryNS_zero_le {stk lS lG : ℕ}
    {serC desC : ℕ → List (RAMInstr numRegs)} {cap : ℕ}
    (hS : ∀ o, PlainProg (serC o)) (hD : ∀ o, PlainProg (desC o)) {offs : Slots} {dst o : ℕ} :
    progQueryCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 ∧
    progHaltCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 ∧
    progMacroCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 := by
  have ⟨s1, s2, s3⟩ := plainProg_counts_zero (hS (o + 6))
  have ⟨d1, d2, d3⟩ := plainProg_counts_zero (hD (o + 6 + lS + 1 + lG + 4))
  have ⟨p1, p2, p3⟩ := plainProg_counts_zero (p := qSeg1S stk (offs.headD 0)) rfl
  have ⟨q1, q2, q3⟩ := plainProg_counts_zero (p := qSeg3N) rfl
  have ⟨r1, r2, r3⟩ := plainProg_counts_zero (p := storeSlot regX regD dst) rfl
  have hQ : ∀ a b c d : Fin numRegs, progQueryCount [RAMInstr.query (r := numRegs) a b c d] = 1 ∧
      progHaltCount [RAMInstr.query (r := numRegs) a b c d] = 0 ∧
      progMacroCount [RAMInstr.query (r := numRegs) a b c d] = 0 := fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  have hG : progQueryCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 0 ∧
      progHaltCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 1 ∧
      progMacroCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 0 := ⟨rfl, rfl, rfl⟩
  simp only [codeQueryNS, progQueryCount_append, progHaltCount_append, progMacroCount_append, hQ]
  omega

end PlainProgHelpers

private def hop1TagQ {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} :
    (adapterCompileIfaceR S ℓ w hw0).Tag → ℕ
  | .inl (.inr (.inr _)) => 1
  | _ => 0

private theorem queryCountsOK_cliHop1QueryCodeTotal_tight (S : Setup) (ℓ w : ℕ)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (capS : ℕ) :
    QueryCountsOK (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS)
      (@hop1TagQ S ℓ w hw0) (@hop1TagQ S ℓ w hw0) (@hop1TagQ S ℓ w hw0) := by
  have hSL : ∀ (kPt : ℕ) (t : Ty (atomicSig ℓ X25519Pt)) (h : t.NoTbl) o,
      PlainProg (sLayKDesCode ℓ kPt w X25519Pt hw0 t h o) :=
    fun _ _ _ o => plainProg_nwCode _ _ _ _ o (plainProg_ndes hw0 _ _)
  have hAll : ∀ g offs dst o,
      progQueryCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ g ∧
      progHaltCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ g ∧
      progMacroCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ g := by
    intro g offs dst o
    rcases g with (⟨_, _⟩ | (s | g0)) | _
    · have ⟨h1, h2, h3⟩ := plainProg_counts_zero (p := storeSlot regX regD dst) rfl
      dsimp only [cliHop1QueryCodeTotal, hop1TagQ]; omega
    · exact nomatch s
    · dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
      cases g0 with
      | ki =>
          exact counts_codeQueryNS_zero_le
            (fun o' => plainProg_nwSerCodeS (NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false])) _ o'
              (plainProg_keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false]))
            (fun o' => by unfold keyIndRespDesCode; exact plainProg_nwCode _ _ _ _ o' (plainProg_ndes (by omega) _ _))
      | ctl =>
          exact counts_codeQueryNS_zero_le
            (fun o' => plainProg_nwSerCodeS (NSerS.ofNSerI (sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [])) _ o'
              (plainProg_sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] []))
            (fun _ => by unfold ctlClampDesCode; exact plainProg_app rfl (plainProg_iteC (hSL _ _ _) (fun _ => rfl)))
      | tr | ch =>
          exact counts_codeQueryNS_zero_le
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_cliSessIdxSer (Pt := X25519Pt) w _)) (hSL _ _ _)
      | dl | ij =>
          exact counts_codeQueryNS_zero_le
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_cliSessIdxSer (Pt := X25519Pt) w _))
            (fun o' => by unfold rrClampDesCode; exact plainProg_app (plainProg_rrCheckBody0 w o') (plainProg_iteC (hSL _ _ _) (fun _ => rfl)))
      | cr =>
          exact counts_codeQueryNS_zero_le
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_cliSessIdxSer (Pt := X25519Pt) w _))
            (fun _ => by unfold optBaseTailDesCode; exact plainProg_app rfl (plainProg_iteC (fun _ => rfl) (fun _ => rfl)))
    · have ⟨h1, h2, h3⟩ := plainProg_counts_zero (p := storeSlot regX regD dst) rfl
      dsimp only [cliHop1QueryCodeTotal, hop1TagQ]; omega
  exact ⟨fun g o d p => (hAll g o d p).1, fun g o d p => (hAll g o d p).2.1,
    fun g o d p => (hAll g o d p).2.2⟩

section CompQW
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem compQW_reSampC (f : SampFn I) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compQW (I := reSampI I f) qW (reSampC f cm) = compQW qW cm
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      simp [reSampC, compQW, compQW_reSampC f qW c, compQW_reSampC f qW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp [reSampC, compQW, compQW_reSampC f qW b]

private theorem compQW_compUnInl {O₁ O₂ : Ops S} (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp cm),
      compQW qW (compUnInl cm h) = compQW qW cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, h => by simp [compUnInl, compQW, compQW_compUnInl qW c h.1, compQW_compUnInl qW k h.2]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      simp [compUnInl, compQW, compQW_compUnInl qW c h.2.1, compQW_compUnInl qW d h.2.2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h => by
      simp [compUnInl, compQW, compQW_compUnInl qW b h.2]
  | _, _, .consumeFirstM _ _ b _, h => by simp [compUnInl, compQW, compQW_compUnInl qW b h.2.1]
  | _, _, .foldM _ _ _ b, h => by simp [compUnInl, compQW, compQW_compUnInl qW b h.2.2]

private theorem compQW_renameM (qW : I.Tag → ℕ) :
    ∀ {Γ Γ' : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (cm : Comp O I Γ t),
      compQW qW (cm.renameM ρ) = compQW qW cm
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ρ, .bind c k | _, _, _, ρ, .caseOpt _ c k => by
      simp [Comp.renameM, compQW, compQW_renameM qW ρ c, compQW_renameM qW (liftRen ρ) k]
  | _, _, _, ρ, .ite _ c d => by
      simp [Comp.renameM, compQW, compQW_renameM qW ρ c, compQW_renameM qW ρ d]
  | _, _, _, ρ, .caseSum _ c d => by
      simp [Comp.renameM, compQW, compQW_renameM qW (liftRen ρ) c, compQW_renameM qW (liftRen ρ) d]
  | _, _, _, ρ, .iter _ _ b | _, _, _, ρ, .findM _ _ b | _, _, _, ρ, .anyM _ _ b
  | _, _, _, ρ, .mapM _ _ b | _, _, _, ρ, .consumeFirstM _ _ b _ => by
      simp [Comp.renameM, compQW, compQW_renameM qW (liftRen ρ) b]
  | _, _, _, ρ, .foldM _ _ _ b => by
      simp [Comp.renameM, compQW, compQW_renameM qW (liftRen (liftRen ρ)) b]

private theorem compQW_liftE_zero {ι₂ : Type} {T₂ : OracleSpec ι₂}
    (E : TEmbed T T₂) (tbl : OpQTbl O T₂) (stbl : SampQTbl I T₂)
    (qW : (withOpQ I E tbl stbl).Tag → ℕ) (hZero : ∀ op, qW (.inl op) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compQW qW (liftE I E tbl stbl e) = 0
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      dsimp only [liftE, guardQ]; split_ifs <;>
        simp [compQW, compQW_liftE_zero E tbl stbl qW hZero a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b
  | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [liftE, guardQ]; split_ifs <;>
        simp [compQW, Comp.wk1, compQW_renameM, compQW_liftE_zero E tbl stbl qW hZero a,
          compQW_liftE_zero E tbl stbl qW hZero b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [liftE, guardQ]; split_ifs <;>
        simp [compQW, Comp.wk1, Comp.wk2, compQW_renameM, compQW_liftE_zero E tbl stbl qW hZero a,
          compQW_liftE_zero E tbl stbl qW hZero b, compQW_liftE_zero E tbl stbl qW hZero c]
  | _, _, .op o a => by
      dsimp only [liftE, guardQ]; split_ifs <;>
        simp [compQW, compQW_liftE_zero E tbl stbl qW hZero a, hZero]

private theorem compQW_liftC {ι₂ : Type} {T₂ : OracleSpec ι₂}
    (E : TEmbed T T₂) (tbl : OpQTbl O T₂) (stbl : SampQTbl I T₂)
    (qW : (withOpQ I E tbl stbl).Tag → ℕ)
    (hZeroOp : ∀ op, qW (.inl op) = 0) (hZeroS : ∀ s, qW (.inr (.inl s)) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compQW qW (liftC I E tbl stbl cm) = compQW (fun g => qW (.inr (.inr g))) cm
  | _, _, .ret e => by simpa [liftC, compQW] using compQW_liftE_zero E tbl stbl qW hZeroOp e
  | _, _, .bind c k => by
      simp [liftC, compQW, compQW_liftC E tbl stbl qW hZeroOp hZeroS c,
        compQW_liftC E tbl stbl qW hZeroOp hZeroS k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftC]; split_ifs <;>
        simp [compQW, Comp.wk1, compQW_renameM, compQW_liftE_zero E tbl stbl qW hZeroOp b,
          compQW_liftC E tbl stbl qW hZeroOp hZeroS c, compQW_liftC E tbl stbl qW hZeroOp hZeroS d]
  | _, _, .sample s e => by
      dsimp only [liftC]; by_cases hs : (stbl s).isSome = true <;> by_cases hq : qFree tbl e = true <;>
        simp [hs, hq, compQW, compQW_liftE_zero E tbl stbl qW hZeroOp e, hZeroS]
  | _, _, .query g e => by
      dsimp only [liftC]; by_cases hq : qFree tbl e = true <;>
        simp [hq, compQW, compQW_liftE_zero E tbl stbl qW hZeroOp e]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftC]; split_ifs <;>
        simp [compQW, compQW_renameM, compQW_liftE_zero E tbl stbl qW hZeroOp e,
          compQW_liftC E tbl stbl qW hZeroOp hZeroS b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftC]; split_ifs <;>
        simp [compQW, compQW_renameM, compQW_liftE_zero E tbl stbl qW hZeroOp l,
          compQW_liftE_zero E tbl stbl qW hZeroOp mk, compQW_liftC E tbl stbl qW hZeroOp hZeroS p]
  | _, _, .foldM _ l z fn => by
      dsimp only [liftC]; split_ifs <;>
        simp [compQW, compQW_renameM, compQW_liftE_zero E tbl stbl qW hZeroOp l,
          compQW_liftE_zero E tbl stbl qW hZeroOp z, compQW_liftC E tbl stbl qW hZeroOp hZeroS fn]

private theorem compQW_inlR (Rt : RestQ S T) (qW : (addRest I Rt).Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compQW qW (inlR I Rt cm) = compQW (fun g => qW (.inl g)) cm
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      simp [inlR, compQW, compQW_inlR Rt qW c, compQW_inlR Rt qW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp [inlR, compQW, compQW_inlR Rt qW b]

private theorem compQW_mapComp {S₂ : Sig} {O₂ : Ops S₂} {I₂ : Iface S₂ T}
    (hO : OpsHom S S₂ O O₂) (hI : IfaceHom S S₂ I I₂ hO.fSort hO.toDen) (qW : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compQW qW (mapComp hO hI cm) = compQW (fun g => qW (hI.fTag g)) cm
  | _, _, .ret _ => rfl
  | _, _, .sample _ _ | _, _, .query _ _ => by
      have hC : ∀ {Γ t₁ t₂} (ht : t₁ = t₂) (c : Comp O₂ I₂ Γ t₁), compQW qW (castComp ht c) = compQW qW c := by
        rintro _ _ _ rfl _; rfl
      simp [mapComp, hC, compQW]
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      simp [mapComp, compQW, compQW_mapComp hO hI qW c, compQW_mapComp hO hI qW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp [mapComp, compQW, compQW_mapComp hO hI qW b]

end CompQW

private theorem compQW_hop1_of_prog (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (R_prog : CliToModelAdapterProgHonest S ℓ x25519DecT x25519EncT) :
    let R_at := mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) (adapterCodecHom S ℓ X25519Pt) R_prog
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0 R_at)
    compQW (@hop1TagQ S ℓ w hw0) P_sat.init = compQW (fun _ => 1) R_prog.init ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.handle = compQW (fun _ => 1) R_prog.handle ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.finish = compQW (fun _ => 1) R_prog.finish := by
  intro R_at P_sat
  let MP₀ := adapterBaseMP ℓ; let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let I_a := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt
  let Emb := modelE ℓ X25519Pt (BhG S ℓ); let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
  let Rest := adapterRest ℓ X25519Pt (BhG S ℓ); let qW := @hop1TagQ S ℓ w hw0
  have hStep : ∀ {Γ t} (cm : Comp (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT) I_a Γ t)
      (hOp : CompOps IsInlOp (inlR (withOpQ I_r Emb Tbl (noStbl I_r)) Rest
        (liftC I_r Emb Tbl (noStbl I_r) (reSampC (I := I_a) (atomicSampFn ℓ X25519Pt w hw0) cm)))),
      compQW qW (compUnInl _ hOp) = compQW (I := I_a) (fun _ => 1) cm := fun cm hOp =>
    (compQW_compUnInl qW _ hOp).trans ((compQW_inlR Rest qW _).trans
      ((compQW_liftC Emb Tbl (noStbl I_r) (fun g => qW (.inl g)) (fun _ => rfl) (fun _ => rfl) _).trans
        (compQW_reSampC (I := I_a) (atomicSampFn ℓ X25519Pt w hw0) _ cm)))
  have hCast : ∀ {Γ₁ Γ₂ t₁ t₂} (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂)
      (cm : Comp (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT) I_a Γ₁ t₁),
      compQW (I := I_a) (fun _ => 1) (castCompCtx hΓ ht cm) =
      compQW (I := I_a) (fun _ => 1) cm := by
    rintro _ _ _ _ rfl rfl _; rfl
  refine ⟨(hStep R_at.init _).trans (compQW_mapComp _ _ _ R_prog.init),
    (hStep R_at.handle _).trans ?_, (hStep R_at.finish _).trans ?_⟩
  · dsimp only [R_at, mapCostedReduction]; exact (hCast _ _ _).trans (compQW_mapComp _ _ _ R_prog.handle)
  · dsimp only [R_at, mapCostedReduction]; exact compQW_mapComp _ _ _ R_prog.finish

private theorem compQW_hop1_tight_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hw0 : 0 < w) :
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    compQW (@hop1TagQ S ℓ w hw0) P_sat.init = 0 ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.handle ≤ 50 ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.finish = 0 := by
  dsimp only
  obtain ⟨hI, hH, hF⟩ := compQW_hop1_of_prog S ℓ w hw0
    (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT)
  refine ⟨hI.trans rfl, hH.trans_le ?_, hF.trans rfl⟩
  simp only [cliAdapterHop1Prog, cliToModelAdapterProg, cliAdapterHop1Handle,
    cliAdapterKiOrCtlArmHop1, cliAdapterSmDispatch, cliAdapterTrArm, cliAdapterChArm,
    cliAdapterDlArm, cliAdapterIjArm, adapterCrArm, cliQuery, e2eBhAdapterIface,
    CryptoVerification.E2E.Costed.e2eAdapterIface, compQW]
  omega

private theorem abstract_hop1_relocBitsTight_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (rc : RedCode)
    (hRaw :
      let R := withKindFuels (compileRedB 35 w (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt)
          (adapterSampCodeR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat rc)
        [hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n), hop1KFuel1 (sessionIOBound ℓ qep n)]
      R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 ∧ R.descBits ≤ 9388312)
    (hILenP : rc.init.pre.length + rc.init.suf.length ≤ 39)
    (hSLenP : rc.step.pre.length + rc.step.suf.length ≤ 15266)
    (hFLenP : rc.fin.pre.length + rc.fin.suf.length ≤ 63)
    (hQWI : compQW (@hop1TagQ S ℓ w (hwPos hwWin)) P_sat.init = 0)
    (hQWH : compQW (@hop1TagQ S ℓ w (hwPos hwWin)) P_sat.handle ≤ 50)
    (hQWF : compQW (@hop1TagQ S ℓ w (hwPos hwWin)) P_sat.finish = 0) :
    relocTransducer1BitsTight (withKindFuels (compileRedB 35 w (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt)
        (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat rc)
      [hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n), hop1KFuel1 (sessionIOBound ℓ qep n)]) ≤ 126500000 := by
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let E := hop1EMF ℓ w
  let sc := adapterSampCodeR S ℓ w hw0
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qcSpec.qc
  set R := withKindFuels (compileRedB 35 w E EC P_sat rc)
    [hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n), hop1KFuel1 (sessionIOBound ℓ qep n)]
  obtain ⟨hLTot, hDesc⟩ := hRaw
  have hE := plainExt_hop1EMF ℓ w hwWin
  have hS_gen : ∀ s, PlainGen (sc.gS s) := fun s => plainGen_atomicSampCodeR hw0 rfl s
  have hQ_ok := queryCountsOK_cliHop1QueryCodeTotal_tight S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26)
  have hPhaseB : ∀ {Γ t} (pc : PhaseCode)
      (cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) Γ t),
      4929 * progQueryCount (compilePhase w E EC pc cm) +
        1409 * progHaltCount (compilePhase w E EC pc cm) ≤
      4929 * (pc.pre.length + pc.suf.length) + 6338 * compQW (@hop1TagQ S ℓ w hw0) cm + 1409 := by
    intro Γ t pc cm
    obtain ⟨cQ, cH, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
      _ _ _ hQ_ok cm pc.offs pc.dst pc.pre.length
    have hPre := advQH_sum_le_length 0 pc.pre; have hSuf := advQH_sum_le_length 0 pc.suf
    rw [advQuerySitesAux_length_eq_progQueryCount, advHaltSitesAux_length_eq_progHaltCount] at hPre hSuf
    unfold compilePhase phaseProg; simp only [progQueryCount_append, progHaltCount_append]
    have hhq : progQueryCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 0 := rfl
    have hhh : progHaltCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 1 := rfl
    change progQueryCount (compileComp w E EC cm pc.offs pc.dst pc.pre.length) ≤ _ at cQ
    change progHaltCount (compileComp w E EC cm pc.offs pc.dst pc.pre.length) ≤ _ at cH
    omega
  have hPI := hPhaseB rc.init P_sat.init
  have hPH := hPhaseB rc.step P_sat.handle
  have hPF := hPhaseB rc.fin P_sat.finish
  have hRel := relocTransducer1BitsTight_eq R
  simp only [advQuerySitesAux_length_eq_progQueryCount, advHaltSitesAux_length_eq_progHaltCount] at hRel
  change 4929 * progQueryCount R.initP + 1409 * progHaltCount R.initP ≤ _ at hPI
  change 4929 * progQueryCount R.handleP + 1409 * progHaltCount R.handleP ≤ _ at hPH
  change 4929 * progQueryCount R.finishP + 1409 * progHaltCount R.finishP ≤ _ at hPF
  omega

private theorem cliHop1_compLen_triple_le_24 {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (hAct : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat)
    (nsI : NoSamples P_sat.init) (nsH : NoSamples P_sat.handle) (nsF : NoSamples P_sat.finish)
    (hI : tightCompLen hop1OpLen hop1TagLen P_sat.init ≤ 300)
    (hH : tightCompLen hop1OpLen hop1TagLen P_sat.handle ≤ 76000)
    (hF : tightCompLen hop1OpLen hop1TagLen P_sat.finish ≤ 50) :
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt)
      (adapterSampCodeR S ℓ w (hwPos hwWin)) (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc
    compLen (hop1EMF ℓ w) EC P_sat.init ≤ 2 ^ 24 ∧
    compLen (hop1EMF ℓ w) EC P_sat.handle ≤ 2 ^ 24 ∧
    compLen (hop1EMF ℓ w) EC P_sat.finish ≤ 2 ^ 24 := by
  have hL := fun {Γ t} (cm : Comp _ _ Γ t) hNs hQ =>
    compLen_hop1_le hwWin hℓ (adapterSampCodeR S ℓ w (hwPos hwWin)) cm hNs hQ
  exact ⟨((hL _ nsI hAct.init).trans hI).trans (by bound_solve),
    ((hL _ nsH hAct.handle).trans hH).trans (by bound_solve),
    ((hL _ nsF hAct.finish).trans hF).trans (by bound_solve)⟩

/-- Tight `relocTransducer1BitsTight` bound (`≤ 126,500,000` bits) for `cliHop1Transducer`. -/
theorem cliHop1Transducer_relocBitsTight_le_tight (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    relocTransducer1BitsTight R ≤ 126500000 ∧
    R.initP.length ≤ 340 ∧
    R.handleP.length ≤ 91267 ∧
    R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 := by
  intro H R
  let hw0 := hwPos hwWin
  obtain ⟨_, hLI, hLH, hLF, hLTot, hDesc, _⟩ :=
    cliHop1Transducer_raw_len_and_descBits_le S ℓ qep b qStart qs w n hwWin hS hℓ hW
  obtain ⟨_, hq192, _, _⟩ := qStart_and_width_bounds hwWin hℓ hW
  obtain ⟨⟨nsI, nsH, nsF⟩, ⟨tlI, tlH, tlF⟩, _, _, _⟩ :=
    cliAdapterHop1PureSat_tight_eq S ℓ b qStart w hw0
  obtain ⟨pLenI, pLenH, pLenF, _, _⟩ := cliAdapterHop1Prog_tight_bounds hS ℓ b hq192
  obtain ⟨hlI, hlH, hlF⟩ := cliHop1_compLen_triple_le_24 hwWin hℓ
    (cliAdapterHop1PureSat S ℓ b qStart w hw0)
    (cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0)
    nsI nsH nsF (le_of_eq_of_le tlI pLenI) (le_of_eq_of_le tlH pLenH) (le_of_eq_of_le tlF pLenF)
  obtain ⟨⟨hILenP, _, _, _⟩, ⟨hSLenP, _, _, _⟩, ⟨hFLenP, _, _, _⟩⟩ :=
    cliHop1PhaseResidual_of_ramWidthOK_rc_caps27 S ℓ qep b qStart qs w n hwWin hS hℓ hW hlI hlH hlF
  obtain ⟨hQWI, hQWH, hQWF⟩ := compQW_hop1_tight_le S ℓ b qStart w hw0
  exact ⟨abstract_hop1_relocBitsTight_le S ℓ qep b qStart w n hwWin hℓ
    (cliAdapterHop1PureSat S ℓ b qStart w hw0) H.w0.rc ⟨hLTot, hDesc⟩
    hILenP hSLenP hFLenP hQWI hQWH hQWF, hLI, hLH, hLF, hLTot⟩

/-- Exact `relocTransducer1BitsTight`, raw phase lengths, query-site counts, and `advDispFuel ≤ 17`
for the Hop-1 CLI adapter `cliHop1Transducer`. -/
theorem cliHop1Transducer_relocBitsTight_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    relocTransducer1BitsTight R ≤ 354000000 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 ∧
    (advQuerySitesAux 0 R.initP).length ≤ 340 ∧
    (advQuerySitesAux 0 R.handleP).length ≤ 91267 ∧
    (advQuerySitesAux 0 R.finishP).length ≤ 114 ∧
    advDispFuel (advQuerySitesAux 0 R.initP).length ≤ 9 ∧
    advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ 17 ∧
    advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ 7 := by
  dsimp only
  obtain ⟨h1, hI, hH, hF, hTot⟩ :=
    cliHop1Transducer_relocBitsTight_le_tight S ℓ qep b qStart qs w n hwWin hS hℓ hW
  have hQLe : ∀ {r} (p : RAMProgram r), (advQuerySitesAux 0 p).length ≤ p.length :=
    fun p => le_trans (Nat.le_add_right _ _) (advQH_sum_le_length 0 p)
  exact ⟨le_trans h1 (by decide), hTot, (hQLe _).trans hI, (hQLe _).trans hH, (hQLe _).trans hF,
    advDispFuel_le_of_lt_pow (by decide) (by have := (hQLe _).trans hI; bound_solve : _ < 2 ^ 9),
    advDispFuel_le_of_lt_pow (by decide) (by have := (hQLe _).trans hH; bound_solve : _ < 2 ^ 17),
    advDispFuel_le_of_lt_pow (by decide) (by have := (hQLe _).trans hF; bound_solve : _ < 2 ^ 7)⟩

end ConcreteRelocStats

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
