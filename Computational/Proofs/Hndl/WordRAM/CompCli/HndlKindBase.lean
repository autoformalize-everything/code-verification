/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import KeyInd1KeyHndlAdvantage, bhHndlKindRedWithSessionTracked, pqxdhKeyIndImpl1KeyHndl appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlKeyIndAnsBudget, hndlBhAnsBudget appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhAnsWordWFSat, RAMComputesWithinCanonWordsWhere, RAMPhaseMPrimWordsAt, deqOnAnsAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import RAMPhaseMPrimCountAt, ramMPrimCountAt appear in public signatures
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted, kemFailSessionTracker appear in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSampDist -- proof-setup: allow-public-import DEqS, reSampR, SampFn appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets -- proof-setup: allow-public-import CfgLiftRel, shiftLiftInstr8, emb8, proj8 appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec -- proof-setup: allow-public-import PureExec appears in public signatures
import Computational.Proofs.E2E.Dsl.CompositionHaltedSimSpecInst
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitnessInst
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedEval
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.ReSampModelLink

/-!
# HNDL `kindRed` Foundation: Answer Budgets, Native Chain/Obs Specs, RAM Transfers, & Semantic Bridge (`HndlKindBase`)

Supplies the foundation for lifting `bhHndlKindRedWithSessionTracked` into native Word-RAM
membership:
1. HNDL `KeyInd` answer budgets, Word-RAM classes, and `KeyInd1KeyHndlAdvantage` congruence (§1).
2. HNDL `KindChain`/`KindObs` predicates, no-bad-query RAM transfers, and `MPrim` accounting (§2).
3. HNDL wrapped-`kindRed` semantic bridge to `bhHndlKindRedWithSessionTracked`, `QueryBounded`,
   and `AllQueriesFit` (§3).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase

open scoped ENNReal BigOperators
open OracleComp OracleSpec

open _root_.MainSecurity (AllQueriesFit BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg
  RAMComputesWithinCanonWhere RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMStep ShortAnsAt ansBudgetSum evalRAMPhase natToBits packBits
  ramCanonQueriesWhere ramInstrPreCost ramLoad ramQueryPreOK ramRunHaltsAt ramRunPhase
  ramRunWithin ramStep ramStepWithin restrictAnsAt stepFuel supportAnsAt unpackWords wordsFor
  writeWords)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ DRKey HandshakeHdr KeyIndAdversary
  KeyIndInitiatorEntry KeyIndQuery KeyIndRespEntry KeyIndResponse KeyIndState PreKeyBundleInput
  Primitives QueryBounded QueryBudget SessionId Setup WellFormedPrimitivesδ evalHkdfOrRo
  findHonestPrincipal isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery isKeyIndRoQuery
  isKeyIndSendQuery isKeyIndSessionTestable keyIndPartnerRandKey? keyIndSpec koskBundleOk
  pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal recordKeyIndResp registerAdvKey runKeyIndInitiate
  sampleBytes32 sampleDRKey96 sampleKemKeyGen)
open _root_.SignalPqxdh.Model (acceptKeys)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 keyIndAnsBudget ramWireMin)
open _root_.CryptoVerification.E2E (BHE2EDrvState BHE2ESmResp BHTargetQuery BHTargetResp
  BhShallowRed Bytes SampledSessionKey bhBaseMirror bhDrvKiQueryOk bhE2EDrvWon bhE2EFinishStartSpk
  bhE2EGuard bhE2EMirror bhFwdU bhKiRefusedByInstMeta bhLiftP bhShallowImplOfHandle
  bhTargetGameSpec bhTargetQenc bhTargetRdec e2eTargetGameCodec keyIndReductionBudget)
open _root_.CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget
  simMPrimAdv)
open _root_.CryptoVerification.E2E.RAM (bhGame)
open _root_.ReductionDsl (BV256 Comp CostedReduction E2EKeyIndTag Env Expr FinT Iface Ops Sig Ty
  UniformSamplerTag AtomicBaseUnif atomicE2EOps atomicSig e2eKeyIndTargetIface keyIndQT
  keyIndQenc keyIndRT keyIndRenc sidT sidV smQT smQenc)
open Computational.Proofs.Hndl.CompCli.Defs (KeyInd1KeyHndlAdvantage allTestedSessionsFreshHndl
  bhHndlDrvKiQueryOk bhHndlKindHandleWithSessionTracked bhHndlKindRedWithSessionTracked
  pqxdhKeyInd1KeyHndlExp pqxdhKeyInd1KeyHndlExpForHandshake pqxdhKeyIndImpl1KeyHndl)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlBhAnsBudget hndlKeyIndAnsBudget)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh (encode_dhSecretsResp_len_le)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (CfgLiftRel emb8 emb8_injective
  liftCond8 proj8Data shiftLiftInstr8)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (SessionHaltTracker
  bhClassifyTarget bhClassifyTargetOnly bhE2EStepLocalSmSessionTracked
  bhE2EStepLocalSmSessionTracked_eq_filter bhFilterSmQuery)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps kemFailSessionTracker
  redsHalted)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (HaltedTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitnessInst (HaltedKindSimInvInst
  isQueryBoundP_min isSendKiQuery nextSendDone nextSessDone)
open Computational.Proofs.E2E.Dsl.CompositionHaltedSimSpecInst (isSendQ isSendQ_inl_inl
  isSessQ isStartQ)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmCost
  haltedStepLocalSmCost_le haltedStepLocalSmGenC haltedStepLocalSmGenC_cost
  haltedStepLocalSmGenC_eval haltedStepLocalSmGenC_queries haltedStepLocalSmGenC_size
  haltedStepLocalSmSize haltedStepLocalSmSize_le)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (bhE2EMirrorClamped
  bhE2EMirrorClamped_eq_of_lt drvBitE drvMirrorBounded_bhE2EMirrorClamped
  finishKindClampedE_eval finishStartSpkHaltedClampedC_eval initKindC_eval
  kiQueryOkClampedE_eval mirrorClampedE_eval prepStartSpkClampedE_eval)
open Computational.Proofs.E2E.Dsl.KindRedHalted (bhE2EFinishStartSpkTracked drvKindHaltedEnc
  drvKindHaltedTy eval_krIsDrKeyRespAtomicE keyIndQdec_keyIndQenc keyIndRdec_keyIndRenc
  kindHandleHalted_eval_ctl kindHandleHalted_eval_ki kindHandleHalted_eval_sm kindRedHalted
  kindStartStepHaltedC krIsDrKeyRespAtomicE mkAtomicRevealSpkSkE mkAtomicTestSessionE)
open Computational.Proofs.E2E.Dsl.KindRedHaltedEval (atomicKeyIndTargetIface_liftP_eq_bhLiftP
  atomicKindRespEnc e2eTargetGameCodec_rdec_atomicKindRespEnc mem_support_of_bhLiftP
  packAtomicSmRespEnc)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (HaltedLocalSmKindStepInst
  mkKindSubprogramsHaltedClamped)
open Computational.Proofs.E2E.Dsl.M3Interfaces (DrvMirrorBounded)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (KeyIndSetupBounded
  pqxdhKeyIndImpl1KeyReal_preserves_setupBounded)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst (KemBridgeTrackInvLocal
  kemBridgeTrackInvLocal_validSimTrackInv)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (KeyIndStateShort encode_nat_len_eq
  hkdfDerive96_byte_lens keyIndResponse_shortAns_of_nominal keyIndStateShort_empty
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff sigSign_byte_len)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit
  BhAnsWordWFSat RAMComputesWithinCanonWordsWhere RAMPhaseMPrimWordsAt deqOnAnsAt
  ramMPrimWordsAt simulateQ_stateT_deq_of_deqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (RAMPhaseMPrimCountAt
  ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (CoinSwap coinSwap_eval_reSampC inlCoins)

private theorem mem_supportAnsAt_pure {ι α : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {a b : α} :
    a ∈ supportAnsAt (spec := W) ansW (pure b) ↔ a = b := by
  simp [supportAnsAt]

private theorem mem_supportAnsAt_query_inl_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (u : ℕ)
    (k : unifSpec.Range u → OracleComp (unifSpec + W) α) (x : α) :
    x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inl u) >>= k) ↔
      ∃ v : unifSpec.Range u, x ∈ supportAnsAt (spec := W) ansW (k v) := by
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
  have hQ : simulateQ (restrictAnsAt (spec := W) ansW)
      (query (spec := unifSpec + W) (.inl u)) = restrictAnsAt (spec := W) ansW (.inl u) := by
    simp [OracleSpec.query]
  rw [hQ]; simp [restrictAnsAt]

private theorem mem_supportAnsAt_query_inr_bind {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (q0 : W.Domain)
    (k : W.Range q0 → OracleComp (unifSpec + W) α) (x : α) :
    x ∈ supportAnsAt (spec := W) ansW (query (spec := unifSpec + W) (.inr q0) >>= k) ↔
      ∃ ans : W.Range q0, ShortAnsAt W ansW q0 ans ∧
        x ∈ supportAnsAt (spec := W) ansW (k ans) := by
  simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff]
  have hQ : simulateQ (restrictAnsAt (spec := W) ansW)
      (query (spec := unifSpec + W) (.inr q0)) = restrictAnsAt (spec := W) ansW (.inr q0) := by
    simp [OracleSpec.query]
  rw [hQ]
  constructor
  · rintro ⟨ans, hMem, hk⟩
    simp only [restrictAnsAt, support_map, Set.mem_image] at hMem
    rcases hMem with ⟨⟨a, ha⟩, _, rfl⟩
    exact ⟨a, ha, hk⟩
  · rintro ⟨ans, hSh, hk⟩
    refine ⟨ans, ?_, hk⟩
    simp only [restrictAnsAt, support_map, Set.mem_image]
    exact ⟨⟨ans, hSh⟩, by simp, rfl⟩

/-! ## §1. HNDL KeyInd Budgets, Word-RAM Classes, & Advantage Congruence -/

section KeyIndHndlRamClass

/-- Per-query HNDL challenger answer-bit budget on `keyIndSpec S` used by `HndlKindChainWithin`:
equals `2 ^ 20` on every `kq ≠ .revealDhSecrets` (matching classical `ansChal` verbatim) and
`hndlKeyIndAnsBudget S bK .revealDhSecrets` on `.revealDhSecrets`. -/
@[expose] def hndlKeyIndAnsChal (S : Setup) (bK : QueryBudget) : KeyIndQuery S → ℕ
  | .revealDhSecrets => hndlKeyIndAnsBudget S bK .revealDhSecrets
  | _ => 2 ^ 20

/-- Per-query HNDL clamped words answer-bit budget on `keyIndSpec S`:
equals `min (max n_ki (2 ^ 17)) (2 ^ 20)` on every `kq ≠ .revealDhSecrets` (matching classical
`KeyIndMPrimRAMWithinWords` verbatim) and `hndlKeyIndAnsBudget S bK .revealDhSecrets` on
`.revealDhSecrets`. -/
@[expose] def hndlKeyIndAnsBudgetWords (S : Setup) (bK : QueryBudget) (n_ki : ℕ) :
    KeyIndQuery S → ℕ
  | .revealDhSecrets => hndlKeyIndAnsBudget S bK .revealDhSecrets
  | _ => min (max n_ki (2 ^ 17)) (2 ^ 20)

theorem keyIndAnsBudget_le_hndlKeyIndAnsBudget (S : Setup) (bK : QueryBudget)
    (kq : KeyIndQuery S) :
    keyIndAnsBudget S kq ≤ hndlKeyIndAnsBudget S bK kq := by
  cases kq <;> dsimp only [keyIndAnsBudget, hndlKeyIndAnsBudget] <;> omega

theorem hndlKeyIndAnsBudget_le_hndlKeyIndAnsBudgetWords (S : Setup) (bK : QueryBudget)
    (n_ki : ℕ) (kq : KeyIndQuery S) :
    hndlKeyIndAnsBudget S bK kq ≤ hndlKeyIndAnsBudgetWords S bK n_ki kq := by
  cases kq <;> dsimp only [hndlKeyIndAnsBudget, hndlKeyIndAnsBudgetWords] <;> omega

theorem hndlKeyIndAnsBudgetWords_le_hndlKeyIndAnsChal (S : Setup) (bK : QueryBudget)
    (n_ki : ℕ) (kq : KeyIndQuery S) :
    hndlKeyIndAnsBudgetWords S bK n_ki kq ≤ hndlKeyIndAnsChal S bK kq := by
  cases kq <;> dsimp only [hndlKeyIndAnsBudgetWords, hndlKeyIndAnsChal] <;> omega

theorem hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal (S : Setup) (bK : QueryBudget)
    (kq : KeyIndQuery S) :
    hndlKeyIndAnsBudget S bK kq ≤ hndlKeyIndAnsChal S bK kq :=
  (hndlKeyIndAnsBudget_le_hndlKeyIndAnsBudgetWords S bK 0 kq).trans
    (hndlKeyIndAnsBudgetWords_le_hndlKeyIndAnsChal S bK 0 kq)

theorem hndlKeyIndAnsChal_eq_classic_of_ne (S : Setup) (bK : QueryBudget)
    {kq : KeyIndQuery S} (hne : kq ≠ .revealDhSecrets) :
    hndlKeyIndAnsChal S bK kq = 2 ^ 20 := by
  cases kq with | revealDhSecrets => exact absurd rfl hne | _ => rfl

theorem hndlKeyIndAnsBudget_eq_classic_of_ne (S : Setup) (bK : QueryBudget)
    {kq : KeyIndQuery S} (hne : kq ≠ .revealDhSecrets) :
    hndlKeyIndAnsBudget S bK kq = keyIndAnsBudget S kq := by
  cases kq with | revealDhSecrets => exact absurd rfl hne | _ => rfl

/-- Canonical query-buffer predicate for HNDL `KeyInd` RAM adversaries. -/
abbrev hndlKiQBufOK (S : Setup) (n_ki : ℕ) (rawLen : ℕ) (bs : List Bool) : Prop :=
  match bs with
  | false :: _ => True
  | _ => rawLen ≤ n_ki + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq

/-- Native Word-RAM HNDL `KeyInd` adversary class with cumulative `MPrimGA` word count `W_mp`
(HNDL counterpart of `AbstractBridge.KeyIndMPrimRAMWithinWords`). -/
@[expose] def KeyIndHndlMPrimRAMWithinWords {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) (S : Setup)
    (MP : ModelPrimBundle ℓ Pt) (w n_ki T D : ℕ) (bK : QueryBudget) (q_mprim W_mp : ℕ)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) : Prop :=
  (∃ g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool,
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) bK.q_total ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_mprim ∧
    (∃ Sp, RAMComputesWithinCanonWordsWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4)) (hndlKiQBufOK S n_ki)
      g 0 (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudgetWords S bK n_ki))
      T (bK.q_total + q_mprim) W_mp Sp D) ∧
    oa = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g ())) ∧
  AllQueriesFit n_ki oa

/-- Native Word-RAM HNDL `KeyInd` adversary class with `MPrimGA ℓ Pt` oracle access up to
`q_mprim` calls (HNDL counterpart of `HeadlineAbstract.KeyIndMPrimRAMWithin`). -/
@[expose] def KeyIndHndlMPrimRAMWithin (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w n_ki T D : ℕ) (bK : QueryBudget) (q_mprim : ℕ)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) : Prop :=
  (∃ g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool,
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inr _)) bK.q_total ∧
    IsQueryBoundP (g ()) (fun q => q matches .inr (.inl _)) q_mprim ∧
    (∃ Sp, RAMComputesWithinCanonWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4)) (hndlKiQBufOK S n_ki)
      g 0 (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S bK))
      T (bK.q_total + q_mprim) Sp D) ∧
    oa = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g ())) ∧
  AllQueriesFit n_ki oa

/-- Protocol-level 1-key HNDL real-HKDF handshake insecurity over `KeyIndHndlMPrimRAMWithin`
(HNDL counterpart of `HeadlineAbstract.InSecKeyInd1KeyRealMPrim`). -/
@[expose] noncomputable def InSecKeyInd1KeyHndlMPrim (ℓ : ℕ) (Pt : Type) [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup)
    (MP : ModelPrimBundle ℓ Pt) (w n_ki T D : ℕ) (bK : QueryBudget) (q_mprim : ℕ) : ℝ≥0∞ :=
  ⨆ (B : BoundedAdv (KeyIndAdversary S) bK)
    (_ : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T D bK q_mprim B.1.run),
    KeyInd1KeyHndlAdvantage S MP.P B.1

theorem le_inSecKeyInd1KeyHndlMPrim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {w n_ki T D : ℕ} {bK : QueryBudget} {q_mprim : ℕ}
    (B : BoundedAdv (KeyIndAdversary S) bK)
    (hRAM : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T D bK q_mprim B.1.run) :
    KeyInd1KeyHndlAdvantage S MP.P B.1 ≤
      InSecKeyInd1KeyHndlMPrim ℓ Pt S MP w n_ki T D bK q_mprim :=
  le_iSup_of_le B (le_iSup_of_le hRAM le_rfl)

/-! ### `keyInd1KeyHndl_advantage_eq_of_deqOnAnsAt` via Counter-Capped HNDL Oracle -/

private def pqxdhKeyIndImpl1KeyHndlCapped (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S × ℕ × ℕ) ProbComp) := fun q =>
  StateT.mk fun s =>
    let st := s.1
    let rOn := s.2.1
    let rTot := s.2.2
    if rTot = 0 then pure (.noneResp, (st, rOn, 0))
    else match q with
    | .roQuery secrets => do
        let (r, st') ← (pqxdhKeyIndImpl1KeyHndl S P (.roQuery secrets)).run st
        pure (r, (st', rOn, rTot - 1))
    | q =>
        if rOn = 0 then pure (.noneResp, (st, 0, rTot - 1))
        else do
          let (r, st') ← (pqxdhKeyIndImpl1KeyHndl S P q).run st
          pure (r, (st', rOn - 1, rTot - 1))

private abbrev KiStateT (S : Setup) := StateT (KeyIndState S) ProbComp

private abbrev KiHndlImpl (S : Setup) (P : Primitives) :
    QueryImpl (unifSpec + keyIndSpec S) (KiStateT S) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KiStateT S) + pqxdhKeyIndImpl1KeyHndl S P

private theorem simulateQ_hndlCapped_fst_eq {S : Setup} {P : Primitives} {α : Type}
    (oa : OracleComp (unifSpec + keyIndSpec S) α) :
    ∀ (st : KeyIndState S) (rOn rTot : ℕ),
      IsQueryBoundP oa isKeyIndOnlineQuery rOn →
      IsQueryBoundP oa (fun q => isGameQuery q = true) rTot →
      Prod.map id Prod.fst <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (KeyIndState S × ℕ × ℕ) ProbComp) +
            pqxdhKeyIndImpl1KeyHndlCapped S P) oa).run (st, rOn, rTot) =
        (simulateQ (KiHndlImpl S P) oa).run st := by
  let implCap : QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S × ℕ × ℕ) ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S × ℕ × ℕ) ProbComp) +
      pqxdhKeyIndImpl1KeyHndlCapped S P
  let implFull := KiHndlImpl S P
  change ∀ (st : KeyIndState S) (rOn rTot : ℕ),
    IsQueryBoundP oa isKeyIndOnlineQuery rOn →
    IsQueryBoundP oa (fun q => isGameQuery q = true) rTot →
    Prod.map id Prod.fst <$> (simulateQ implCap oa).run (st, rOn, rTot) =
      (simulateQ implFull oa).run st
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; simp [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
      intro st rOn rTot hOn hTot
      rw [isQueryBoundP_query_bind_iff] at hOn hTot
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, map_bind]
      rcases q with u | kq
      · have hL : (implCap (.inl u)).run (st, rOn, rTot) =
            (fun a => (a, (st, rOn, rTot))) <$> ($ᵗ Fin (u + 1) : ProbComp _) := by
          rw [map_eq_bind_pure_comp]; rfl
        have hR : (implFull (.inl u)).run st =
            (fun a => (a, st)) <$> ($ᵗ Fin (u + 1) : ProbComp _) := by
          rw [map_eq_bind_pure_comp]; rfl
        rw [hL, hR, bind_map_left, bind_map_left]
        exact bind_congr fun a =>
          ih a st rOn rTot (by simpa [isKeyIndOnlineQuery] using hOn.2 a) (hTot.2 a)
      · have hTotNe : rTot ≠ 0 := Nat.ne_of_gt (hTot.1.resolve_left (by simp [isGameQuery]))
        by_cases hro : ∃ secrets, kq = .roQuery secrets
        · rcases hro with ⟨secrets, rfl⟩
          have hStep : (implCap (.inr (.roQuery secrets))).run (st, rOn, rTot) =
              ((pqxdhKeyIndImpl1KeyHndl S P (.roQuery secrets)).run st >>=
                fun p => pure (p.1, (p.2, rOn, rTot - 1))) := by
            change (if rTot = 0 then _ else _) = _; simp [hTotNe]
          rw [hStep, bind_assoc]; simp only [pure_bind]
          exact bind_congr fun p =>
            ih p.1 p.2 rOn (rTot - 1) (by simpa [isKeyIndOnlineQuery] using hOn.2 p.1) (hTot.2 p.1)
        · have hOnK : isKeyIndOnlineQuery (S := S) (.inr kq) := by
            cases kq with | roQuery secrets => exact absurd ⟨secrets, rfl⟩ hro | _ => trivial
          have hOnNe : rOn ≠ 0 := Nat.ne_of_gt (hOn.1.resolve_left (fun h => h hOnK))
          have hStep : (implCap (.inr kq)).run (st, rOn, rTot) =
              ((pqxdhKeyIndImpl1KeyHndl S P kq).run st >>=
                fun p => pure (p.1, (p.2, rOn - 1, rTot - 1))) := by
            cases kq with
            | roQuery secrets => exact absurd ⟨secrets, rfl⟩ hro
            | _ => change (if rTot = 0 then _ else if rOn = 0 then _ else _) = _; simp [hTotNe, hOnNe]
          rw [hStep, bind_assoc]; simp only [pure_bind]
          exact bind_congr fun p =>
            ih p.1 p.2 (rOn - 1) (rTot - 1) (by simpa [hOnK] using hOn.2 p.1) (hTot.2 p.1)

private structure KeyIndStateHndlShort (S : Setup) (bK : QueryBudget)
    (s : KeyIndState S × ℕ × ℕ) : Prop where
  short : KeyIndStateShort s.1
  ekSk : ∀ e ∈ s.1.sessions, e.ekASk.length ≤ 32
  setup : KeyIndSetupBounded S s.1
  cntOn : s.1.principals.length + s.1.spkBundles.length + s.1.opkEntries.length +
      s.1.sessions.length + s.2.1 ≤ bK.q_on
  cntTot : s.1.principals.length + s.1.spkBundles.length + s.1.opkEntries.length +
      s.1.sessions.length + s.2.2 ≤ bK.q_total

private theorem keyIndStateHndlShort_empty (S : Setup) (bK : QueryBudget) (secb : Bool) :
    KeyIndStateHndlShort S bK (KeyIndState.empty S secb, bK.q_on, bK.q_total) :=
  ⟨keyIndStateShort_empty S secb, by simp [KeyIndState.empty], KeyIndSetupBounded.empty S secb,
   by simp [KeyIndState.empty], by simp [KeyIndState.empty]⟩

private theorem stateT_bind_mem_loc {σ α β : Type} {m : StateT σ ProbComp α}
    {k : α → StateT σ ProbComp β} {st : σ} {out : β × σ}
    (h : out ∈ support ((m >>= k).run st)) :
    ∃ mid ∈ support (m.run st), out ∈ support ((k mid.1).run mid.2) := by
  simpa [StateT.run_bind, support_bind, Set.mem_iUnion] using h

private theorem stateT_monadLift_mem_loc {σ α : Type} {c : ProbComp α} {st : σ} {a : α} {s' : σ}
    (h : (a, s') ∈ support ((liftM c : StateT σ ProbComp α).run st)) :
    a ∈ support c ∧ s' = st := by
  change (a, s') ∈ support (c >>= fun x => pure (x, st)) at h
  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
  obtain ⟨_, ha', rfl, rfl⟩ := h
  exact ⟨ha', rfl⟩

private theorem stateT_pure_mem_loc {σ α : Type} {a : α} {st : σ} {out : α × σ}
    (h : out ∈ support ((pure a : StateT σ ProbComp α).run st)) : out = (a, st) := by
  simpa [StateT.run_pure, support_pure] using h

private theorem stateT_lift_bind_mem_loc {σ α β : Type} {c : ProbComp α}
    {k : α → StateT σ ProbComp β} {st : σ} {out : β × σ}
    (h : out ∈ support (((liftM c : StateT σ ProbComp α) >>= k).run st)) :
    ∃ a ∈ support c, out ∈ support ((k a).run st) := by
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := stateT_bind_mem_loc h
  obtain ⟨ha, rfl⟩ := stateT_monadLift_mem_loc h1
  exact ⟨a, ha, h2⟩

private theorem stateT_set_bind_mem_loc {σ α : Type} {s1 : σ} {k : Unit → StateT σ ProbComp α}
    {st : σ} {out : α × σ} (h : out ∈ support (((set s1 : StateT σ ProbComp Unit) >>= k).run st)) :
    out ∈ support ((k ()).run s1) := by
  obtain ⟨⟨_, s2⟩, hset, hk⟩ := stateT_bind_mem_loc h
  simp only [StateT.run_set, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hset
  rcases hset with ⟨_, rfl⟩
  exact hk

private theorem stateT_set_pure_mem_loc {σ α : Type} {s1 : σ} {a : α} {st : σ} {out : α × σ}
    (h : out ∈ support (((set s1 : StateT σ ProbComp Unit) >>= fun _ => pure a).run st)) :
    out = (a, s1) :=
  stateT_pure_mem_loc (stateT_set_bind_mem_loc h)

private abbrev DRKeyShort (dk : DRKey) : Prop :=
  dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32

private theorem sampleBytes32_len_loc {bs : SignalPqxdh.Bytes} (h : bs ∈ support sampleBytes32) :
    bs.length = 32 := by
  simp only [sampleBytes32, support_map, Set.mem_image] at h
  obtain ⟨_, -, rfl⟩ := h
  simp [SignalPqxdh.word256ToBytes]

private theorem sampleDRKey96_len_loc {dk : DRKey} (h : dk ∈ support sampleDRKey96) :
    DRKeyShort dk := by
  simp only [sampleDRKey96, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨_, hrk, _, hck, _, hpk, rfl⟩ := h
  exact ⟨(sampleBytes32_len_loc hrk).le, (sampleBytes32_len_loc hck).le, (sampleBytes32_len_loc hpk).le⟩

private theorem sampleKemKeyGen_pk_len_loc {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {kp : SignalPqxdh.Bytes × SignalPqxdh.Bytes} (hkp : kp ∈ support (sampleKemKeyGen P)) :
    kp.1.length ≤ 1568 := by
  simp only [sampleKemKeyGen, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hkp
  obtain ⟨seed, -, rfl⟩ := hkp
  have hk := (hP.kemKeyGen_valid seed).1
  dsimp only [SignalPqxdh.kyberPkLen] at hk; omega

private theorem evalHkdfOrRo_false_short_loc {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (roCache : List (SignalPqxdh.Bytes × DRKey))
    (hRo : ∀ c ∈ roCache, DRKeyShort c.2) (secrets : SignalPqxdh.Bytes)
    {out : DRKey × List (SignalPqxdh.Bytes × DRKey)}
    (hout : out ∈ support (evalHkdfOrRo false P roCache secrets)) :
    DRKeyShort out.1 ∧ ∀ c ∈ out.2, DRKeyShort c.2 := by
  unfold evalHkdfOrRo at hout
  simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hout
  subst hout
  have hd := hkdfDerive96_byte_lens hP secrets
  exact ⟨⟨hd.1.le, hd.2.1.le, hd.2.2.le⟩, hRo⟩

private theorem shortAnsAt_hndl_of_nominal {S : Setup} {bK : QueryBudget} (q : KeyIndQuery S)
    (r : KeyIndResponse)
    (hr : match r with
      | .noneResp | .acceptFreshResp => True
      | .initPrinResp a b | .corrResp a b => a.length ≤ 32 ∧ b.length ≤ 32
      | .pkResp pk | .spkSkResp pk => pk.length ≤ 32
      | .drKeyResp dk =>
          dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32
      | .hdrResp h => h.ikAPk.length ≤ 32 ∧ h.ekAPk.length ≤ 32 ∧ h.kemCt.length ≤ 1568
      | .initUnfreshResp dk h =>
          dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 ∧
          h.ikAPk.length ≤ 32 ∧ h.ekAPk.length ≤ 32 ∧ h.kemCt.length ≤ 1568
      | .bundleResp b =>
          b.ikB.length ≤ 32 ∧ b.spkB.length ≤ 32 ∧ b.spkSig.length ≤ 64 ∧
          (∀ p, b.opkB? = some p → p.2.length ≤ 32) ∧ b.pqspkB.length ≤ 1568 ∧
          b.pqspkSig.length ≤ 64
      | .dhSecretsResp _ _ _ _ => False) :
    ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q r :=
  Nat.le_trans (keyIndResponse_shortAns_of_nominal S le_rfl q r hr).2
    (Nat.add_le_add_left (keyIndAnsBudget_le_hndlKeyIndAnsBudget S bK q) _)

private def dhSumLen {S : Setup} (st : KeyIndState S) : ℕ :=
  st.principals.length + st.spkBundles.length + st.opkEntries.length + st.sessions.length

private theorem recordKeyIndResp_hndl_loc {S : Setup} {P : Primitives} {st : KeyIndState S}
    (hst : KeyIndStateShort st) (hek : ∀ e ∈ st.sessions, e.ekASk.length ≤ 32)
    (r : KeyIndRespEntry S) (hdr : DRKeyShort r.drKeyReal)
    {out : Unit × KeyIndState S} (hout : out ∈ support ((recordKeyIndResp S P r).run st)) :
    KeyIndStateShort out.2 ∧ (∀ e ∈ out.2.sessions, e.ekASk.length ≤ 32) ∧
      dhSumLen out.2 = dhSumLen st := by
  have hPush : ∀ (dkRand : DRKey), DRKeyShort dkRand →
      out = ((), { st with respSessions := { r with drKeyRand := dkRand } :: st.respSessions }) →
      KeyIndStateShort out.2 ∧ (∀ e ∈ out.2.sessions, e.ekASk.length ≤ 32) ∧
        dhSumLen out.2 = dhSumLen st := by
    intro dkRand hdkL hEq; subst hEq
    refine ⟨⟨hst.prins, hst.spks, hst.opks, hst.sess, fun x hx => ?_, hst.ro⟩, hek, rfl⟩
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨hdr.1, hdr.2.1, hdr.2.2, hdkL.1, hdkL.2.1, hdkL.2.2⟩
    · exact hst.resps x hrest
  unfold recordKeyIndResp at hout
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
  rcases hfind : st.sessions.find? _ with _ | s0
  · rw [hfind] at hout
    obtain ⟨dkRand, hdkMem, hout⟩ := stateT_lift_bind_mem_loc hout
    simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at hout
    exact hPush dkRand (sampleDRKey96_len_loc hdkMem) hout
  · rw [hfind] at hout
    simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at hout
    have hs0 := hst.sess s0 (List.mem_of_find?_eq_some hfind)
    exact hPush s0.drKeyRand ⟨hs0.2.2.2.1, hs0.2.2.2.2.1, hs0.2.2.2.2.2⟩ hout

private theorem runKeyIndInitiate_hndl_loc {S : Setup} {P : Primitives} {bK : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (q : KeyIndQuery S)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    {st : KeyIndState S} (hst : KeyIndStateShort st)
    (hek : ∀ e ∈ st.sessions, e.ekASk.length ≤ 32)
    {out : KeyIndResponse × KeyIndState S}
    (hout : out ∈ support ((runKeyIndInitiate false S P sid u bundle).run st)) :
    ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q out.1 ∧
      KeyIndStateShort out.2 ∧ (∀ e ∈ out.2.sessions, e.ekASk.length ≤ 32) ∧
      dhSumLen out.2 ≤ dhSumLen st + 1 := by
  have hNone : ∀ {out'}, out' ∈ support ((pure KeyIndResponse.noneResp :
      StateT (KeyIndState S) ProbComp _).run st) →
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q out'.1 ∧
        KeyIndStateShort out'.2 ∧ (∀ e ∈ out'.2.sessions, e.ekASk.length ≤ 32) ∧
        dhSumLen out'.2 ≤ dhSumLen st + 1 := fun h' => by
    obtain rfl := stateT_pure_mem_loc h'
    exact ⟨shortAnsAt_hndl_of_nominal q .noneResp trivial, hst, hek, Nat.le_succ _⟩
  unfold runKeyIndInitiate at hout
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
  by_cases hdup : (st.sessions.any fun e => e.sid == sid) = true
  · simp only [hdup, ↓reduceIte] at hout; exact hNone hout
  simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hout
  rcases hfind : st.principals.find? _ with _ | ⟨uid, uEntry⟩
  · rw [hfind] at hout; exact hNone hout
  rw [hfind] at hout; dsimp only at hout
  have hu := hst.prins (uid, uEntry) (List.mem_of_find?_eq_some hfind)
  by_cases hkosk : (!koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle) = true
  · simp only [hkosk, ↓reduceIte] at hout; exact hNone hout
  simp only [hkosk, Bool.false_eq_true, ↓reduceIte] at hout
  obtain ⟨ekASk, hekMem, hout⟩ := stateT_lift_bind_mem_loc hout
  obtain ⟨kemCoins, _, hout⟩ := stateT_lift_bind_mem_loc hout
  split_ifs at hout; · exact hNone hout
  rcases henc : P.kemEncaps bundle.pqspkB kemCoins with _ | ⟨ss, kemCt⟩
  · rw [henc] at hout; exact hNone hout
  rw [henc] at hout; dsimp only at hout
  have hekLen : ekASk.length ≤ 32 := (sampleBytes32_len_loc hekMem).le
  have hctLen : kemCt.length ≤ 1568 := by
    have := (hP.kemEncaps_len bundle.pqspkB kemCoins ss kemCt henc).2; omega
  have hekPkLen : (P.x25519Base ekASk).length ≤ 32 := (hP.x25519Base_len ekASk).le
  obtain ⟨⟨drKeyReal, roCache'⟩, hkdfMem, hout⟩ := stateT_lift_bind_mem_loc hout
  obtain ⟨hdrReal, hro'⟩ := evalHkdfOrRo_false_short_loc hP st.roCache hst.ro _ hkdfMem
  have hFinish : ∀ {e : KeyIndInitiatorEntry S} {hdr : HandshakeHdr},
      out ∈ support ((match findHonestPrincipal P st.principals bundle.ikB with
        | some _ => pure (KeyIndResponse.hdrResp hdr)
        | none => pure (KeyIndResponse.initUnfreshResp drKeyReal hdr)
        : StateT (KeyIndState S) ProbComp _).run { st with sessions := e :: st.sessions, roCache := roCache' }) →
      (e.drKeyReal.rootKey.length ≤ 32 ∧ e.drKeyReal.chainKey.length ≤ 32 ∧
        e.drKeyReal.pqrKey.length ≤ 32 ∧ e.drKeyRand.rootKey.length ≤ 32 ∧
        e.drKeyRand.chainKey.length ≤ 32 ∧ e.drKeyRand.pqrKey.length ≤ 32 ∧
        e.ekASk.length ≤ 32) →
      (hdr.ikAPk.length ≤ 32 ∧ hdr.ekAPk.length ≤ 32 ∧ hdr.kemCt.length ≤ 1568) →
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q out.1 ∧
        KeyIndStateShort out.2 ∧ (∀ e ∈ out.2.sessions, e.ekASk.length ≤ 32) ∧
        dhSumLen out.2 ≤ dhSumLen st + 1 := by
    intro e hdr hout4 he hHdr
    have hShort4 : KeyIndStateShort { st with sessions := e :: st.sessions, roCache := roCache' } :=
      ⟨hst.prins, hst.spks, hst.opks, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hr
        · exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1⟩
        · exact hst.sess x hr, hst.resps, hro'⟩
    have hek4 : ∀ x ∈ ({ st with sessions := e :: st.sessions, roCache := roCache' } : KeyIndState S).sessions,
        x.ekASk.length ≤ 32 := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hr; exact he.2.2.2.2.2.2; exact hek x hr
    have hsum4 : dhSumLen { st with sessions := e :: st.sessions, roCache := roCache' } ≤ dhSumLen st + 1 := by
      dsimp [dhSumLen]; omega
    cases hfhp : findHonestPrincipal P st.principals bundle.ikB <;>
      (rw [hfhp] at hout4; obtain rfl := stateT_pure_mem_loc hout4)
    · exact ⟨shortAnsAt_hndl_of_nominal q _
        ⟨hdrReal.1, hdrReal.2.1, hdrReal.2.2, hHdr.1, hHdr.2.1, hHdr.2.2⟩, hShort4, hek4, hsum4⟩
    · exact ⟨shortAnsAt_hndl_of_nominal q _ hHdr, hShort4, hek4, hsum4⟩
  dsimp only [keyIndPartnerRandKey?] at hout
  rcases hpart : st.respSessions.find? _ with _ | r0 <;> rw [hpart] at hout
  · obtain ⟨drKeyRand, hdkRMem, hout⟩ := stateT_lift_bind_mem_loc hout
    have hdrRand := sampleDRKey96_len_loc hdkRMem
    exact hFinish (stateT_set_bind_mem_loc hout)
      ⟨hdrReal.1, hdrReal.2.1, hdrReal.2.2, hdrRand.1, hdrRand.2.1, hdrRand.2.2, hekLen⟩
      ⟨hu.2.1, hekPkLen, hctLen⟩
  · have hr0 := hst.resps r0 (List.mem_of_find?_eq_some hpart)
    exact hFinish (stateT_set_bind_mem_loc hout)
      ⟨hdrReal.1, hdrReal.2.1, hdrReal.2.2, hr0.2.2.2.1, hr0.2.2.2.2.1, hr0.2.2.2.2.2, hekLen⟩
      ⟨hu.2.1, hekPkLen, hctLen⟩

private abbrev HndlStepPost {S : Setup} (bK : QueryBudget) (q : KeyIndQuery S)
    (st : KeyIndState S) (out : KeyIndResponse × KeyIndState S) : Prop :=
  ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q out.1 ∧
    KeyIndStateShort out.2 ∧ (∀ e ∈ out.2.sessions, e.ekASk.length ≤ 32) ∧
    KeyIndSetupBounded S out.2 ∧
    dhSumLen out.2 ≤ dhSumLen st + (match q with | .roQuery _ => 0 | _ => 1)

private theorem hndlStep_accept_tail {S : Setup} {P : Primitives} {bK : QueryBudget}
    (q : KeyIndQuery S) {st st1 : KeyIndState S} {ikAPk : SignalPqxdh.Bytes}
    {drKeyReal : DRKey} {entry : KeyIndRespEntry S}
    {out : KeyIndResponse × KeyIndState S}
    (hout : out ∈ support ((do
      recordKeyIndResp S P entry
      match findHonestPrincipal P st.principals ikAPk with
      | some _ => pure KeyIndResponse.acceptFreshResp
      | none => pure (KeyIndResponse.drKeyResp drKeyReal)).run st1))
    (hst1 : KeyIndStateShort st1) (hek1 : ∀ e ∈ st1.sessions, e.ekASk.length ≤ 32)
    (hsum1 : dhSumLen st1 = dhSumLen st) (hdrReal : DRKeyShort drKeyReal)
    (hEntry : entry.drKeyReal = drKeyReal) (hSetupOut : KeyIndSetupBounded S out.2) :
    HndlStepPost bK q st out := by
  obtain ⟨⟨_, st2⟩, hrec, hout2⟩ := stateT_bind_mem_loc hout
  obtain ⟨hst2, hek2, hsum2⟩ := recordKeyIndResp_hndl_loc hst1 hek1 entry (hEntry ▸ hdrReal) hrec
  cases hfhp : findHonestPrincipal P st.principals ikAPk <;>
    (rw [hfhp] at hout2; obtain rfl := stateT_pure_mem_loc hout2)
  · exact ⟨shortAnsAt_hndl_of_nominal _ _ hdrReal, hst2, hek2, hSetupOut,
      by rw [hsum2, hsum1]; exact Nat.le_add_right _ _⟩
  · exact ⟨shortAnsAt_hndl_of_nominal _ .acceptFreshResp trivial, hst2, hek2, hSetupOut,
      by rw [hsum2, hsum1]; exact Nat.le_add_right _ _⟩

private theorem list_map_ite_forall {α : Type} {l : List α} {P : α → Prop}
    {cond : α → Bool} {upd : α → α} (h0 : ∀ x ∈ l, P x)
    (hUpd : ∀ x ∈ l, P x → P (upd x)) :
    ∀ x ∈ l.map (fun y => if cond y then upd y else y), P x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  split_ifs
  · exact hUpd y hy (h0 y hy)
  · exact h0 y hy

private theorem pqxdhKeyIndImpl1KeyReal_hndlStep {S : Setup} {P : Primitives} {bK : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (q : KeyIndQuery S) (hne : q ≠ .revealDhSecrets)
    {st : KeyIndState S} (hst : KeyIndStateShort st)
    (hek : ∀ e ∈ st.sessions, e.ekASk.length ≤ 32)
    (hsetup : KeyIndSetupBounded S st)
    {out : KeyIndResponse × KeyIndState S}
    (hout : out ∈ support ((pqxdhKeyIndImpl1KeyReal S P q).run st)) :
    HndlStepPost bK q st out := by
  have hSetup' : KeyIndSetupBounded S out.2 :=
    (pqxdhKeyIndImpl1KeyReal_preserves_setupBounded q hsetup hout).1
  have hNone : ∀ {out'}, out' ∈ support ((pure KeyIndResponse.noneResp : KiStateT S _).run st) →
      HndlStepPost bK q st out' := fun h' => by
    obtain rfl := stateT_pure_mem_loc h'
    exact ⟨shortAnsAt_hndl_of_nominal q .noneResp trivial, hst, hek, hsetup, Nat.le_add_right _ _⟩
  cases q
  case revealDhSecrets => exact absurd rfl hne
  all_goals
    dsimp only [pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl] at hout
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hout
  case initPrin =>
    split_ifs at hout; · exact hNone hout
    obtain ⟨secIKA0, hs0Mem, hout⟩ := stateT_lift_bind_mem_loc hout
    obtain rfl := stateT_set_pure_mem_loc hout
    have h0 : secIKA0.length ≤ 32 := (sampleBytes32_len_loc hs0Mem).le
    have hpk0 : (P.x25519Base secIKA0).length ≤ 32 := (hP.x25519Base_len secIKA0).le
    refine ⟨shortAnsAt_hndl_of_nominal _ _ ⟨hpk0, hpk0⟩,
      ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact ⟨h0, hpk0, h0, hpk0⟩; exact hst.prins p hr,
        hst.spks, hst.opks, hst.sess, hst.resps, hst.ro⟩, hek, hSetup', by dsimp [dhSumLen]; omega⟩
  case roQuery =>
    obtain ⟨⟨dk, roCache'⟩, hkdfMem, hout⟩ := stateT_lift_bind_mem_loc hout
    obtain ⟨hdk, hro'⟩ := evalHkdfOrRo_false_short_loc hP st.roCache hst.ro _ hkdfMem
    obtain rfl := stateT_set_pure_mem_loc hout
    exact ⟨shortAnsAt_hndl_of_nominal _ _ hdk,
      ⟨hst.prins, hst.spks, hst.opks, hst.sess, hst.resps, hro'⟩, hek, hSetup', le_rfl⟩
  case corruptIK =>
    rcases hf : st.principals.find? _ with _ | ⟨idx, uEntry⟩ <;> rw [hf] at hout; · exact hNone hout
    obtain rfl := stateT_set_pure_mem_loc hout
    have hu := hst.prins (idx, uEntry) (List.mem_of_find?_eq_some hf)
    exact ⟨shortAnsAt_hndl_of_nominal _ _ ⟨hu.1, hu.2.2.1⟩,
      ⟨list_map_ite_forall hst.prins (fun _ _ h => h), hst.spks, hst.opks, hst.sess,
        hst.resps, hst.ro⟩, hek, hSetup', by dsimp [dhSumLen]; simp⟩
  case genSPK =>
    split_ifs at hout; · exact hNone hout
    rcases hf : st.principals.find? _ with _ | ⟨idx, uEntry⟩ <;> rw [hf] at hout; · exact hNone hout
    dsimp only at hout
    have hu := hst.prins (idx, uEntry) (List.mem_of_find?_eq_some hf)
    obtain ⟨spkSk, hs0Mem, hout⟩ := stateT_lift_bind_mem_loc hout
    obtain ⟨sigR1, _, hout⟩ := stateT_lift_bind_mem_loc hout
    obtain ⟨⟨pqPk, pqSk⟩, hs2Mem, hout⟩ := stateT_lift_bind_mem_loc hout
    obtain ⟨sigR2, _, hout⟩ := stateT_lift_bind_mem_loc hout
    obtain rfl := stateT_set_pure_mem_loc hout
    have hSpkSk : spkSk.length ≤ 32 := (sampleBytes32_len_loc hs0Mem).le
    have hSpkPk : (P.x25519Base spkSk).length ≤ 32 := (hP.x25519Base_len spkSk).le
    have hSig1 := (sigSign_byte_len hP uEntry.secIKAsign (SignalPqxdh.encodeEC (P.x25519Base spkSk)) sigR1).le
    have hPqPk : pqPk.length ≤ 1568 := sampleKemKeyGen_pk_len_loc hP hs2Mem
    have hSig2 := (sigSign_byte_len hP uEntry.secIKAsign (SignalPqxdh.encodeKEM pqPk) sigR2).le
    refine ⟨shortAnsAt_hndl_of_nominal _ _ ⟨hu.2.1, hSpkPk, hSig1, (fun _ h => by cases h), hPqPk, hSig2⟩,
      ⟨hst.prins, fun x hx => ?_, hst.opks, hst.sess, hst.resps, hst.ro⟩, hek, hSetup',
      by dsimp [dhSumLen]; omega⟩
    rcases List.mem_cons.mp hx with rfl | hr
    · exact ⟨hSpkSk, hSpkPk, hSig1, hPqPk, hSig2⟩
    · exact hst.spks x hr
  case genOPK =>
    split_ifs at hout; · exact hNone hout
    obtain ⟨opkSk, hs0Mem, hout⟩ := stateT_lift_bind_mem_loc hout
    obtain rfl := stateT_set_pure_mem_loc hout
    have hSk : opkSk.length ≤ 32 := (sampleBytes32_len_loc hs0Mem).le
    have hPk : (P.x25519Base opkSk).length ≤ 32 := (hP.x25519Base_len opkSk).le
    refine ⟨shortAnsAt_hndl_of_nominal _ _ hPk,
      ⟨hst.prins, hst.spks, fun x hx => ?_, hst.sess, hst.resps, hst.ro⟩, hek, hSetup',
      by dsimp [dhSumLen]; omega⟩
    rcases List.mem_cons.mp hx with rfl | hr; exact ⟨hSk, hPk⟩; exact hst.opks x hr
  case initiateOPK | initiateNoOPK =>
    split_ifs at hout; · exact hNone hout
    obtain ⟨hA, hS, hE, hL⟩ := runKeyIndInitiate_hndl_loc hP _ _ _ _ hst hek hout
    exact ⟨hA, hS, hE, hSetup', hL⟩
  case acceptOPK =>
    split_ifs at hout; · exact hNone hout
    · exact hNone hout
    · exact hNone hout
    rcases hfp : st.principals.find? _ with _ | ⟨_, _⟩ <;> rw [hfp] at hout; · exact hNone hout
    dsimp only at hout
    rcases hfb : st.spkBundles.find? _ with _ | ⟨_, _⟩ <;> rw [hfb] at hout; · exact hNone hout
    dsimp only at hout
    rcases hfo : st.opkEntries.find? _ with _ | ⟨_, _⟩ <;> rw [hfo] at hout; · exact hNone hout
    dsimp only at hout; split_ifs at hout; · exact hNone hout
    rcases hacc : acceptKeys P _ with _ | _ <;> rw [hacc] at hout; · exact hNone hout
    dsimp only at hout
    rcases hdec : P.kemDecaps _ _ with _ | ss <;> rw [hdec] at hout; · exact hNone hout
    dsimp only at hout
    obtain ⟨⟨drKeyReal, roCache'⟩, hkdfMem, hout⟩ := stateT_lift_bind_mem_loc hout
    obtain ⟨hdrReal, hro'⟩ := evalHkdfOrRo_false_short_loc hP st.roCache hst.ro _ hkdfMem
    have hout1 := stateT_set_bind_mem_loc hout; dsimp only at hout1
    refine hndlStep_accept_tail _ hout1 ?_ hek (by dsimp only [dhSumLen]; simp) hdrReal rfl hSetup'
    exact ⟨hst.prins, hst.spks, fun x hx => by
      obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp hx; split_ifs <;> exact hst.opks (a, b) hm,
      hst.sess, hst.resps, hro'⟩
  case acceptNoOPK =>
    split_ifs at hout; · exact hNone hout
    · exact hNone hout
    · exact hNone hout
    rcases hfp : st.principals.find? _ with _ | ⟨_, _⟩ <;> rw [hfp] at hout; · exact hNone hout
    dsimp only at hout
    rcases hfb : st.spkBundles.find? _ with _ | ⟨_, _⟩ <;> rw [hfb] at hout; · exact hNone hout
    dsimp only at hout
    rcases hacc : acceptKeys P _ with _ | _ <;> rw [hacc] at hout; · exact hNone hout
    dsimp only at hout
    rcases hdec : P.kemDecaps _ _ with _ | ss <;> rw [hdec] at hout; · exact hNone hout
    dsimp only at hout
    obtain ⟨⟨drKeyReal, roCache'⟩, hkdfMem, hout⟩ := stateT_lift_bind_mem_loc hout
    obtain ⟨hdrReal, hro'⟩ := evalHkdfOrRo_false_short_loc hP st.roCache hst.ro _ hkdfMem
    have hout1 := stateT_set_bind_mem_loc hout; dsimp only at hout1
    exact hndlStep_accept_tail _ hout1 ⟨hst.prins, hst.spks, hst.opks, hst.sess, hst.resps, hro'⟩
      hek rfl hdrReal rfl hSetup'
  case testSession =>
    split at hout; · exact hNone hout
    rcases hfs : st.sessions.find? _ with _ | e <;> rw [hfs] at hout
    · rcases hfr : st.respSessions.find? _ with _ | r <;> rw [hfr] at hout; · exact hNone hout
      obtain rfl := stateT_set_pure_mem_loc hout
      have hr := hst.resps r (List.mem_of_find?_eq_some hfr)
      exact ⟨shortAnsAt_hndl_of_nominal _ _ (by cases st.secb <;> simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]),
        ⟨hst.prins, hst.spks, hst.opks, hst.sess, list_map_ite_forall hst.resps (fun _ _ h => h),
          hst.ro⟩, hek, hSetup', by dsimp [dhSumLen]; omega⟩
    · obtain rfl := stateT_set_pure_mem_loc hout
      have he := hst.sess e (List.mem_of_find?_eq_some hfs)
      exact ⟨shortAnsAt_hndl_of_nominal _ _ (by cases st.secb <;> simp [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2]),
        ⟨hst.prins, hst.spks, hst.opks, list_map_ite_forall hst.sess (fun _ _ h => h), hst.resps,
          hst.ro⟩, list_map_ite_forall hek (fun _ _ h => h), hSetup', by dsimp [dhSumLen]; simp⟩
  case revealSessionKey =>
    rcases hfs : st.sessions.find? _ with _ | e <;> rw [hfs] at hout
    · rcases hfr : st.respSessions.find? _ with _ | r <;> rw [hfr] at hout; · exact hNone hout
      dsimp only at hout; split_ifs at hout; · exact hNone hout
      obtain rfl := stateT_set_pure_mem_loc hout
      have hr := hst.resps r (List.mem_of_find?_eq_some hfr)
      exact ⟨shortAnsAt_hndl_of_nominal _ _ ⟨hr.1, hr.2.1, hr.2.2.1⟩,
        ⟨hst.prins, hst.spks, hst.opks, hst.sess, list_map_ite_forall hst.resps (fun _ _ h => h),
          hst.ro⟩, hek, hSetup', by dsimp [dhSumLen]; omega⟩
    · dsimp only at hout; split_ifs at hout; · exact hNone hout
      obtain rfl := stateT_set_pure_mem_loc hout
      have he := hst.sess e (List.mem_of_find?_eq_some hfs)
      exact ⟨shortAnsAt_hndl_of_nominal _ _ ⟨he.1, he.2.1, he.2.2.1⟩,
        ⟨hst.prins, hst.spks, hst.opks, list_map_ite_forall hst.sess (fun _ _ h => h), hst.resps,
          hst.ro⟩, list_map_ite_forall hek (fun _ _ h => h), hSetup', by dsimp [dhSumLen]; simp⟩
  case revealSpkSk =>
    rcases hfb : st.spkBundles.find? _ with _ | ⟨idx, bEntry⟩ <;> rw [hfb] at hout; · exact hNone hout
    obtain rfl := stateT_set_pure_mem_loc hout
    have hb := hst.spks (idx, bEntry) (List.mem_of_find?_eq_some hfb)
    exact ⟨shortAnsAt_hndl_of_nominal _ _ hb.1,
      ⟨hst.prins, list_map_ite_forall hst.spks (fun _ _ h => h), hst.opks, hst.sess, hst.resps,
        hst.ro⟩, hek, hSetup', by dsimp [dhSumLen]; simp⟩
  case registerKey =>
    dsimp only [registerAdvKey] at hout; split_ifs at hout; · exact hNone hout
    obtain rfl := stateT_set_pure_mem_loc hout
    exact ⟨shortAnsAt_hndl_of_nominal _ _ (hP.x25519Base_len _).le,
      ⟨hst.prins, hst.spks, hst.opks, hst.sess, hst.resps, hst.ro⟩, hek, hSetup',
      by dsimp [dhSumLen]; omega⟩

private theorem pqxdhKeyIndImpl1KeyHndlCapped_shortAnsAt {S : Setup} {P : Primitives}
    {bK : QueryBudget} (hP : CryptoWellFormedPrimitivesδ P) (q : KeyIndQuery S)
    (s : KeyIndState S × ℕ × ℕ) (hs : KeyIndStateHndlShort S bK s) :
    ∀ x ∈ support (((pqxdhKeyIndImpl1KeyHndlCapped S P) q).run s),
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q x.1 ∧
        KeyIndStateHndlShort S bK x.2 := by
  rcases s with ⟨st, rOn, rTot⟩
  intro x hx
  have hOn := hs.cntOn; have hTot := hs.cntTot; dsimp only at hOn hTot
  change x ∈ support (if rTot = 0 then pure (.noneResp, (st, rOn, 0)) else _) at hx
  by_cases hTot0 : rTot = 0
  · simp only [hTot0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx
    exact ⟨shortAnsAt_hndl_of_nominal q .noneResp trivial,
      ⟨hs.short, hs.ekSk, hs.setup, hs.cntOn, by simpa [hTot0] using hs.cntTot⟩⟩
  simp only [hTot0, ↓reduceIte] at hx
  have hReal : ∀ {rOn' : ℕ} (hne : q ≠ .revealDhSecrets) {r : KeyIndResponse} {st' : KeyIndState S},
      (r, st') ∈ support ((pqxdhKeyIndImpl1KeyReal S P q).run st) →
      (match q with | .roQuery _ => 0 | _ => 1) + rOn' ≤ rOn →
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q r ∧
        KeyIndStateHndlShort S bK (st', rOn', rTot - 1) := by
    intro rOn' hne r st' hmem hle
    have hStep := pqxdhKeyIndImpl1KeyReal_hndlStep (bK := bK) hP q hne hs.short hs.ekSk hs.setup hmem
    have hL := hStep.2.2.2.2; dsimp only [dhSumLen] at hL
    have hTotPos : 1 ≤ rTot := Nat.pos_of_ne_zero hTot0
    exact ⟨hStep.1, ⟨hStep.2.1, hStep.2.2.1, hStep.2.2.2.1,
      by dsimp; cases q <;> (dsimp only at hL hle; omega),
      by dsimp; cases q <;> (dsimp only at hL; omega)⟩⟩
  have hOnZero : rOn = 0 →
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) q .noneResp ∧
        KeyIndStateHndlShort S bK (st, 0, rTot - 1) := fun hOn0 =>
    ⟨shortAnsAt_hndl_of_nominal _ .noneResp trivial,
      ⟨hs.short, hs.ekSk, hs.setup, by dsimp; omega, by dsimp; omega⟩⟩
  cases q with
  | roQuery secrets =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨⟨r, st'⟩, hmem, rfl⟩
      exact hReal (by intro h; cases h) hmem (by dsimp; omega)
  | revealDhSecrets =>
      by_cases hOn0 : rOn = 0
      · simp only [hOn0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx
        exact hOnZero hOn0
      simp only [hOn0, ↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨⟨r, st'⟩, hmem, rfl⟩
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl at hmem
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, Bool.false_eq_true,
        ↓reduceIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, hstEq⟩; rw [hstEq]
      let iks := st.principals.map fun (_, e) => e.secIKA0
      let spks := st.spkBundles.map fun (_, b) => b.spkSk
      let opks := st.opkEntries.map fun (_, o) => o.opkSk
      let eks := st.sessions.map fun e => e.ekASk
      have hEnc := encode_dhSecretsResp_len_le iks spks opks eks
        (fun y hy => by rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩; exact (hs.short.prins p hp).1)
        (fun y hy => by rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩; exact (hs.short.spks b hb).1)
        (fun y hy => by rcases List.mem_map.mp hy with ⟨o, ho, rfl⟩; exact (hs.short.opks o ho).1)
        (fun y hy => by rcases List.mem_map.mp hy with ⟨e, he, rfl⟩; exact hs.ekSk e he)
      simp only [iks, spks, opks, eks, List.length_map] at hEnc
      have hSumSetup : dhSumLen st ≤ S.N_dh :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          hs.setup.principals_le hs.setup.spkBundles_le) hs.setup.opkEntries_le) hs.setup.sessions_le
      dsimp only [dhSumLen] at hSumSetup
      have hShort : ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S bK) .revealDhSecrets
          (.dhSecretsResp iks spks opks eks) := by
        change (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S) ++
            BitCodec.encode (KeyIndResponse.dhSecretsResp iks spks opks eks)).length ≤
          (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S)).length +
            hndlKeyIndAnsBudget S bK .revealDhSecrets
        rw [List.length_append]; dsimp only [iks, spks, opks, eks, hndlKeyIndAnsBudget]; omega
      exact ⟨hShort, ⟨hs.short, hs.ekSk, hs.setup, by dsimp; omega, by dsimp; omega⟩⟩
  | _ =>
      by_cases hOn0 : rOn = 0
      · simp only [hOn0, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx
        exact hOnZero hOn0
      simp only [hOn0, ↓reduceIte, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨⟨r, st'⟩, hmem, rfl⟩
      exact hReal (by intro h; cases h) hmem (by dsimp; omega)

/-- **Unconditional `KeyInd1KeyHndlAdvantage` equality under `deqOnAnsAt (hndlKeyIndAnsBudget S bK)`**
for any `QueryBounded` `KeyInd` adversaries `B₁, B₂` (including `.revealDhSecrets`). -/
theorem keyInd1KeyHndl_advantage_eq_of_deqOnAnsAt {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {bK : QueryBudget} {B₁ B₂ : KeyIndAdversary S}
    (hB₁ : QueryBounded B₁ bK) (hB₂ : QueryBounded B₂ bK)
    (hDeq : deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK) B₁.run B₂.run) :
    KeyInd1KeyHndlAdvantage S P B₁ = KeyInd1KeyHndlAdvantage S P B₂ := by
  unfold KeyInd1KeyHndlAdvantage pqxdhKeyInd1KeyHndlExp pqxdhKeyInd1KeyHndlExpForHandshake
  congr 1; apply EvalDistEq.evalDist_eq
  refine EvalDistEq.bind (EvalDistEq.refl _) fun secb => ?_
  have hCap1 := simulateQ_hndlCapped_fst_eq (S := S) (P := P) B₁.run
    (KeyIndState.empty S secb) bK.q_on bK.q_total hB₁.2.2.2.2 hB₁.2.2.2.1
  have hCap2 := simulateQ_hndlCapped_fst_eq (S := S) (P := P) B₂.run
    (KeyIndState.empty S secb) bK.q_on bK.q_total hB₂.2.2.2.2 hB₂.2.2.2.1
  have hDeqUn := (simulateQ_stateT_deq_of_deqOnAnsAt (spec := keyIndSpec S)
    (hndlKeyIndAnsBudget S bK) (KeyIndStateHndlShort S bK)
    (pqxdhKeyIndImpl1KeyHndlCapped S P) (pqxdhKeyIndImpl1KeyHndlCapped_shortAnsAt hP) hDeq
    (KeyIndState.empty S secb, bK.q_on, bK.q_total)
    (keyIndStateHndlShort_empty S bK secb)).map (Prod.map id Prod.fst)
  rw [hCap1, hCap2] at hDeqUn
  exact EvalDistEq.bind hDeqUn fun _ => EvalDistEq.refl _

end KeyIndHndlRamClass

/-! ## §2. HNDL `KindChain`/`KindObs` Predicates & Generic No-Bad-Query RAM Transfers -/

section HndlKindChainAndTransfer

/-- Canonical query-buffer predicate for `MPrimGA + keyIndSpec` phases. -/
abbrev hndlCanonQBuf (S : Setup) (_ : ℕ) (qbs : List Bool) : Prop :=
  match qbs with
  | false :: _ => True
  | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq

/-- 4-way RAM phase certificate (halting, canonical queries, `MPrim` count, `MPrim` words)
shared by `initP`, `handleP`, and `finishP` in `HndlKindChainWithin` / `HndlKindLoopWithin`. -/
abbrev hndlKindPhaseCert {Pt : Type} [BitCodec Pt] {r : ℕ}
    (S : Setup) (ℓ : ℕ) (bK : QueryBudget) (w S_R : ℕ) (p : RAMProgram r)
    (tLim T_rem c_rem W_rem : ℕ) (post : ℕ → ℕ → ℕ → List Bool → RAMSnapshot r → Prop)
    (snap : RAMSnapshot r) (inp : List Bool) : Prop :=
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S bK)
  ∃ t c wM : ℕ,
    t ≤ tLim ∧ t ≤ T_rem ∧ c ≤ c_rem ∧ wM ≤ W_rem ∧
    RAMPhaseHaltsStepAt W_chal w p t t S_R ansChal (fun touched => ∀ a ∈ touched, a < S_R)
      (post t c wM) snap inp ∧
    RAMPhaseCanonQueriesWhere W_chal w (hndlCanonQBuf S) p t ansChal snap inp ∧
    RAMPhaseMPrimCountAt W_chal w p t c ansChal snap inp ∧
    RAMPhaseMPrimWordsAt W_chal w p t wM ansChal snap inp

/-- Finish-phase halting, canonical-query, and `MPrim` certificate for `HndlKindLoopWithin`. -/
abbrev hndlKindFinishCert {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (bK : QueryBudget) (w S_R : ℕ) (R : OracleRAMTransducer)
    (T_rem c_rem W_rem : ℕ) (snap : RAMSnapshot R.r) : Prop :=
  ∀ b_out : Bool,
    hndlKindPhaseCert (Pt := Pt) S ℓ bK w S_R R.finishP R.tFin T_rem c_rem W_rem
      (fun _ _ _ _ _ => True) snap (BitCodec.encode b_out)

/-- Dual-tracked (`qFuel` and per-kind `(c0, c1)`) 1-stage native loop halting, canonical-query,
`MPrim` count/word, and canonical `BhGA` response certificate for `R_kind` under HNDL budgets
(`hndlKeyIndAnsChal` on `keyIndSpec S` and `hndlBhAnsBudget` on `BhGA S ℓ`). -/
@[expose] def HndlKindLoopWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (b bK : QueryBudget) (qStart w nIO S_R : ℕ) (R : OracleRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, T_rem, c_rem, W_rem, snap =>
      hndlKindFinishCert (Pt := Pt) S ℓ bK w S_R R T_rem c_rem W_rem snap
  | fuel + 1, c0, c1, T_rem, c_rem, W_rem, snap =>
      hndlKindFinishCert (Pt := Pt) S ℓ bK w S_R R T_rem c_rem W_rem snap ∧
      (∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if CryptoVerification.E2E.bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if CryptoVerification.E2E.bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if CryptoVerification.E2E.bhQueryKind gq = 1 then c1 - 1 else c1
        hndlKindPhaseCert (Pt := Pt) S ℓ bK w S_R R.handleP
          (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) T_rem c_rem W_rem
          (fun tH cH wH outBits snap' =>
            outBits ≠ [] →
              (∃ ans : (BhGA S ℓ).Range gq,
                BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
                  BitCodec.encode gq ++ outBits) ∧
              outBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
              BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧
              HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart w nIO S_R R fuel c0' c1'
                (T_rem - tH) (c_rem - cH) (W_rem - wH) snap')
          snap (BitCodec.encode gq))

/-- End-to-end 1-stage HNDL native chain certificate (`initP` → `HndlKindLoopWithin`). -/
@[expose] def HndlKindChainWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (b bK : QueryBudget) (qStart w nIO qFuel cnt0 cnt1 S_R T_R c_R W_R : ℕ)
    (R : OracleRAMTransducer) : Prop :=
  hndlKindPhaseCert (Pt := Pt) S ℓ bK w S_R R.initP R.tInit T_R c_R W_R
    (fun tI cI wI _ snap₀ =>
      HndlKindLoopWithin (Pt := Pt) S ℓ b bK qStart w nIO S_R R qFuel cnt0 cnt1
        (T_R - tI) (c_R - cI) (W_R - wI) snap₀)
    (RAMSnapshot.empty R.r) (BitCodec.encode ())

/-- Honest-challenger (`restrictAnsAt (hndlKeyIndAnsBudget S bK) ∘ simMPrimAdv`) 1-stage loop
response certificate for HNDL `R_kind`. -/
@[expose] def HndlKindObsLoop {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (b bK : QueryBudget) (qStart w nIO : ℕ)
    (R : OracleRAMTransducer) : ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, _ => True
  | fuel + 1, c0, c1, snap =>
      let W_chal := MPrimGA ℓ Pt + keyIndSpec S
      ∀ gq : (BhGA S ℓ).Domain,
        (BitCodec.encode gq).length ≤ nIO →
        (if CryptoVerification.E2E.bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if CryptoVerification.E2E.bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if CryptoVerification.E2E.bhQueryKind gq = 1 then c1 - 1 else c1
        ∀ p ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handleP
                (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq)))),
          p.1 ≠ [] ∧
          (∃ ans : (BhGA S ℓ).Range gq,
            BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
              BitCodec.encode gq ++ p.1 ∧
            (bhGame S ℓ).decR gq p.1 = ans) ∧
          p.1.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
          BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq p.1) ∧
          HndlKindObsLoop S ℓ MP b bK qStart w nIO R fuel c0' c1' p.2

/-- End-to-end honest-challenger 1-stage HNDL observation chain (`initP` → `HndlKindObsLoop`). -/
@[expose] def HndlKindObsChain {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (b bK : QueryBudget) (qStart w nIO qFuel
      cnt0 cnt1 : ℕ) (R : OracleRAMTransducer) : Prop :=
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  ∀ p ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S bK))
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r)
          (BitCodec.encode ())))),
    HndlKindObsLoop S ℓ MP b bK qStart w nIO R qFuel cnt0 cnt1 p.2

/-! ### Generic No-Bad-Query Answer-Budget Transfer (`ramRun_transfer_of_noBadQuery`) -/

private theorem supportAnsAt_ramStepWithin_eq_of_not_query {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ} {c : RAMCfg r}
    (hNQ : ∀ ptr len out outLen, p[c.pc]? ≠ some (.query ptr len out outLen)) :
    supportAnsAt (spec := W) ans₂ (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) =
      supportAnsAt (spec := W) ans₁ (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) := by
  unfold ramStepWithin
  cases hp : p[c.pc]? with
  | none => rfl
  | some ins =>
      dsimp only; split_ifs
      · cases ins with
        | query ptr len out outLen => exact absurd hp (hNQ ptr len out outLen)
        | rand dst hi =>
            ext st
            simp only [ramStep, hp, bind_assoc, pure_bind, mem_supportAnsAt_query_inl_bind]
            constructor <;> (rintro ⟨v, hv⟩; refine ⟨v, ?_⟩; split_ifs at hv ⊢ <;>
              (try simp only [mem_supportAnsAt_pure] at hv ⊢) <;>
              (try split_ifs at hv ⊢ <;> simp only [mem_supportAnsAt_pure] at hv ⊢) <;> exact hv)
        | «macro» _ _ _ _ _ => ext st; simp [ramStep, hp, RAMMacros.none, mem_supportAnsAt_pure]
        | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
        | halt _ _ =>
            ext st; simp only [ramStep, hp]
            (try split_ifs) <;> simp only [pure_bind, mem_supportAnsAt_pure] <;>
              (try split_ifs <;> simp only [mem_supportAnsAt_pure])
      · rfl

private theorem supportAnsAt_ramStepWithin_eq_of_query_ansEq {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ} {c : RAMCfg r}
    {ptr len out outLen : Fin r}
    (hp : p[c.pc]? = some (.query ptr len out outLen)) {q : W.Domain}
    (hDec : BitCodec.decode (α := W.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, []))
    (hAnsEq : ans₁ q = ans₂ q) :
    supportAnsAt (spec := W) ans₂ (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) =
      supportAnsAt (spec := W) ans₁ (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) := by
  unfold ramStepWithin; rw [hp]; dsimp only
  split_ifs
  · unfold ramStep; rw [hp]; dsimp only
    split_ifs
    · rw [hDec]; dsimp only; ext st
      simp only [bind_assoc, mem_supportAnsAt_query_inr_bind, ShortAnsAt, hAnsEq]
      constructor <;>
        (rintro ⟨ans, hSh, hRest⟩; refine ⟨ans, hSh, ?_⟩;
         split_ifs at hRest ⊢ <;>
           (try simp only [pure_bind] at hRest ⊢; try split_ifs at hRest ⊢) <;>
           simpa [mem_supportAnsAt_pure] using hRest)
    · ext st; simp [mem_supportAnsAt_pure]
  · ext st; simp [mem_supportAnsAt_pure]

/-- **Generic No-Bad-Query Transfer:** whenever `p` satisfies `ramCanonQueriesWhere ... qBufOK`
under `ans₁`, and every `qBufOK`-admitted query decodes to a `q` with `ans₁ q = ans₂ q`, then
`ramRunHaltsAt`, `ramCanonQueriesWhere`, `ramMPrimCountAt`, and `ramMPrimWordsAt` ALL transfer
simultaneously from `ans₁` to `ans₂` (for ANY fuel and ANY number of queries!). -/
theorem ramRun_transfer_of_noBadQuery {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hLaw : LawfulBitCodec W.Domain)
    {r w T Q S : ℕ} {p : RAMProgram r} {ans₁ ans₂ : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBufOK : ℕ → List Bool → Prop}
    (hBufAnsEq : ∀ rawLen bs, qBufOK rawLen bs →
      ∃ q : W.Domain, bs = BitCodec.encode q ∧ ans₁ q = ans₂ q) :
    ∀ {fuel c_rem W_rem : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere W w qBufOK p T ans₁ fuel c →
      ramCanonQueriesWhere W w qBufOK p T ans₂ fuel c ∧
      (ramRunHaltsAt W w p T Q S ans₁ memOK post fuel c →
        ramRunHaltsAt W w p T Q S ans₂ memOK post fuel c) ∧
      (ramMPrimCountAt W w p T ans₁ fuel c_rem c →
        ramMPrimCountAt W w p T ans₂ fuel c_rem c) ∧
      (ramMPrimWordsAt W w p T ans₁ fuel W_rem c →
        ramMPrimWordsAt W w p T ans₂ fuel W_rem c)
  | 0, _, _, _, _ => ⟨trivial, id, fun _ => trivial, fun _ => trivial⟩
  | fuel + 1, c_rem, W_rem, c, ⟨hCan, hCanN⟩ => by
      let step := ramStepWithin (spec := W) w RAMMacros.none T p c
      have hStepEq : supportAnsAt (spec := W) ans₂ step = supportAnsAt (spec := W) ans₁ step := by
        cases hp : p[c.pc]? with
        | none => exact supportAnsAt_ramStepWithin_eq_of_not_query (fun _ _ _ _ h => by rw [hp] at h; cases h)
        | some ins =>
            cases ins with
            | query ptr len out outLen =>
                rw [hp] at hCan
                by_cases hPreT : c.time + 1 + wordsFor w (c.data.regs len) ≤ T
                · obtain ⟨q, hEnc, hEq⟩ := hBufAnsEq _ _ (hCan hPreT)
                  have hDec : BitCodec.decode (α := W.Domain)
                      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, []) := by
                    rw [hEnc]; simpa [List.append_nil] using hLaw q []
                  exact supportAnsAt_ramStepWithin_eq_of_query_ansEq hp hDec hEq
                · have hPreT' : ¬ c.time + (1 + wordsFor w (c.data.regs len)) ≤ T := by omega
                  ext st; simp [step, ramStepWithin, hp, ramInstrPreCost, hPreT', mem_supportAnsAt_pure]
            | _ => exact supportAnsAt_ramStepWithin_eq_of_not_query (fun _ _ _ _ h => by rw [hp] at h; cases h)
      have hMPrim : ∀ {P1 P2 : ℕ → RAMCfg r → Prop} (cost : ℕ → ℕ → ℕ)
          (hRec : ∀ c' rem', RAMStep.next c' ∈ supportAnsAt (spec := W) ans₁ step → P1 rem' c' → P2 rem' c')
          {rem : ℕ},
          (∀ st ∈ supportAnsAt (spec := W) ans₁ step,
            match st with
            | .next c' =>
                match p[c.pc]? with
                | some (.query ptr len _ _) =>
                    if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false then
                      cost c'.time c.time ≤ rem ∧ P1 (rem - cost c'.time c.time) c'
                    else P1 rem c'
                | _ => P1 rem c'
            | _ => True) →
          ∀ st ∈ supportAnsAt (spec := W) ans₂ step,
            match st with
            | .next c' =>
                match p[c.pc]? with
                | some (.query ptr len _ _) =>
                    if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false then
                      cost c'.time c.time ≤ rem ∧ P2 (rem - cost c'.time c.time) c'
                    else P2 rem c'
                | _ => P2 rem c'
            | _ => True := by
        intro P1 P2 cost hRec rem hIn st hst
        rw [hStepEq] at hst; have hM := hIn st hst
        cases st with
        | fault | halt _ _ => trivial
        | next c' =>
            cases hp : p[c.pc]? with
            | none => rw [hp] at hM; exact hRec c' rem hst hM
            | some ins =>
                rw [hp] at hM
                cases ins with
                | query ptr len out outLen =>
                    dsimp only at hM ⊢; split_ifs at hM ⊢
                    · exact ⟨hM.1, hRec c' _ hst hM.2⟩
                    · exact hRec c' rem hst hM
                | _ => exact hRec c' rem hst hM
      refine ⟨⟨hCan, fun st hst => ?_⟩, fun ⟨ht, hq, hs, hm, hPre, hNext⟩ => ?_,
        hMPrim (fun _ _ => 1) fun c' c_rem' hst1 => (ramRun_transfer_of_noBadQuery (Q := Q) (S := S)
          (memOK := memOK) (post := post) hLaw hBufAnsEq (c_rem := c_rem') (W_rem := 0)
          (hCanN (.next c') hst1)).2.2.1,
        hMPrim (fun t' t => t' - t - 1) fun c' W_rem' hst1 => (ramRun_transfer_of_noBadQuery (Q := Q) (S := S)
          (memOK := memOK) (post := post) hLaw hBufAnsEq (c_rem := 0) (W_rem := W_rem')
          (hCanN (.next c') hst1)).2.2.2⟩
      · rw [hStepEq] at hst
        cases st with
        | next c' =>
            exact (ramRun_transfer_of_noBadQuery (Q := Q) (S := S) (memOK := memOK) (post := post)
              hLaw hBufAnsEq (c_rem := 0) (W_rem := 0) (hCanN (.next c') hst)).1
        | fault | halt _ _ => trivial
      · refine ⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩
        rw [hStepEq] at hst; have hN := hNext st hst
        cases st with
        | fault | halt _ _ => exact hN
        | next c' =>
            exact (ramRun_transfer_of_noBadQuery hLaw hBufAnsEq (c_rem := 0) (W_rem := 0)
              (hCanN (.next c') hst)).2.1 hN

/-- Lift a predicate `Bad : α → Prop` to `ℕ ⊕ α` (false on `.inl`). -/
@[expose] def badSumPred {α : Type} (Bad : α → Prop) : ℕ ⊕ α → Prop
  | .inl _ => False
  | .inr q => Bad q

instance instDecidablePredBadSumPred {α : Type} (Bad : α → Prop) [DecidablePred Bad] :
    DecidablePred (badSumPred Bad) := fun q => by
  cases q with
  | inl _ => exact isFalse id
  | inr _ => dsimp only [badSumPred]; infer_instance

private theorem simulateQ_oracleSpec_query {ι : Type} {spec : OracleSpec ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : ι) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  simp [OracleSpec.query]

private theorem mem_support_oracleSpec_query {ι : Type} {spec : OracleSpec ι}
    (q : ι) (a : spec.Range q) :
    a ∈ support (query (spec := spec) q : OracleComp spec (spec.Range q)) ↔ True := by
  simp [OracleSpec.query]

private theorem isQueryBoundP_query_bind_iff' {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ι → Prop} [DecidablePred P] {q : ι} {mx : spec.Range q → OracleComp spec α} {n : ℕ} :
    ((query (spec := spec) q : OracleComp spec (spec.Range q)) >>= mx).IsQueryBoundP P n ↔
      (¬ P q ∨ 0 < n) ∧ ∀ u, (mx u).IsQueryBoundP P (if P q then n - 1 else n) := by
  simpa [OracleSpec.query] using
    (isQueryBoundP_query_bind_iff (spec := spec) (p := P) (t := q) (mx := mx) (n := n))

/-- `KeyIndResponse.noneResp` is always `ShortAnsAt` under `keyIndAnsBudget S`. -/
theorem shortAnsAt_keyInd_noneResp (S : Setup) (kq : KeyIndQuery S) :
    ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) kq .noneResp := by
  have h := shortAnsAt_hndl_of_nominal (S := S) (bK := ⟨0, 0, 0, 0⟩) kq .noneResp trivial
  cases kq with
  | revealDhSecrets =>
      have hRo := shortAnsAt_hndl_of_nominal (S := S) (bK := ⟨0, 0, 0, 0⟩)
        (.roQuery []) .noneResp trivial
      unfold ShortAnsAt hndlKeyIndAnsBudget at hRo
      change (BitCodec.encode (KeyIndQuery.roQuery [] : KeyIndQuery S) ++
        BitCodec.encode KeyIndResponse.noneResp).length ≤
        (BitCodec.encode (KeyIndQuery.roQuery [] : KeyIndQuery S)).length + 2 ^ 17 at hRo
      unfold ShortAnsAt keyIndAnsBudget
      change (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S) ++
        BitCodec.encode KeyIndResponse.noneResp).length ≤
        (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S)).length + 2 ^ 17
      simp only [List.length_append] at hRo ⊢; omega
  | _ => simpa [hndlKeyIndAnsBudget, keyIndAnsBudget] using h

private theorem liftProbComp_query_bind_keyInd {S : Setup} {α : Type}
    (u : unifSpec.Domain) (mx : unifSpec.Range u → ProbComp α) :
    (liftM (liftM (OracleSpec.query (spec := unifSpec) u) >>= mx) :
        OracleComp (unifSpec + keyIndSpec S) α) =
      (query (spec := unifSpec + keyIndSpec S) (.inl u) >>= fun v =>
        (liftM (mx v) : OracleComp (unifSpec + keyIndSpec S) α)) := by
  change simulateQ (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S)))
    (liftM (OracleSpec.query (spec := unifSpec) u) >>= mx) = _
  rw [simulateQ_bind, simulateQ_spec_query]; rfl

private theorem isQueryBoundP_zero_restrictAnsAt_liftProbComp {S : Setup}
    {ansK : KeyIndQuery S → ℕ} {Bad : KeyIndQuery S → Prop} [DecidablePred Bad]
    {α : Type} (pc : ProbComp α) :
    (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      (liftM pc : OracleComp (unifSpec + keyIndSpec S) α)).IsQueryBoundP (badSumPred Bad) 0 := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      rw [liftProbComp_query_bind_keyInd]
      simp only [simulateQ_bind, simulateQ_oracleSpec_query, restrictAnsAt]
      rw [isQueryBoundP_query_bind_iff']
      exact ⟨Or.inl id, fun v => by simpa [badSumPred] using ih v⟩

private theorem support_restrictAnsAt_liftProbComp {S : Setup}
    {ansK : KeyIndQuery S → ℕ} {α : Type} (pc : ProbComp α) :
    support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      (liftM pc : OracleComp (unifSpec + keyIndSpec S) α)) = support pc := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      rw [liftProbComp_query_bind_keyInd]; ext y
      simp [simulateQ_bind, restrictAnsAt, ih]

private theorem support_liftProbComp_keyInd {S : Setup} {α : Type} (pc : ProbComp α) :
    support (liftM pc : OracleComp (unifSpec + keyIndSpec S) α) = support pc := by
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      rw [liftProbComp_query_bind_keyInd]; ext y; simp [ih]

/-- If `p` satisfies `RAMPhaseCanonQueriesWhere` forbidding `Bad` `KeyIndQuery`s under `ansKChal`
and `ansK₁ ≤ ansKChal`, then simulating `evalRAMPhase` through `simMPrimAdv` and
`restrictAnsAt ansK₁` makes zero `Bad` queries. -/
theorem evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} {S : Setup}
    (hLaw : LawfulBitCodec (MPrimGA ℓ Pt + keyIndSpec S).Domain)
    (MP : ModelPrimBundle ℓ Pt)
    {r w T : ℕ} {p : RAMProgram r} {ansK₁ ansKChal : KeyIndQuery S → ℕ}
    (hLeChal : ∀ kq, ansK₁ kq ≤ ansKChal kq)
    (hShortMPrim : ∀ (mq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mq),
      a ∈ support (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq))) →
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mq a)
    {Bad : KeyIndQuery S → Prop} [DecidablePred Bad]
    {qBufOK : ℕ → List Bool → Prop}
    (hBuf : ∀ rawLen bs, qBufOK rawLen bs →
      ∃ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
        bs = BitCodec.encode q ∧ ∀ kq, q = .inr kq → ¬ Bad kq)
    {snap : RAMSnapshot r} {bs : List Bool}
    (hCan : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w qBufOK p T
      (ansBudgetSum (mprimAnsBudget ℓ) ansKChal) snap bs) :
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK₁)
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := W_chal) w RAMMacros.none p T snap bs))).IsQueryBoundP
      (badSumPred Bad) 0 := by
  intro W_chal
  let ansChal : W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ) ansKChal
  let sim := fun {α : Type} (c : OracleComp (unifSpec + W_chal) α) =>
    simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK₁)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) c)
  have hPureMem : ∀ {α : Type} {a b : α},
      a ∈ support (sim (pure b)) → a ∈ supportAnsAt (spec := W_chal) ansChal (pure b) := fun h => by
    simp [sim, mem_supportAnsAt_pure] at h ⊢; exact h
  have hAux : ∀ (fuel : ℕ) {c : RAMCfg r},
      ramCanonQueriesWhere W_chal w qBufOK p T ansChal fuel c →
      (sim (ramRunWithin (spec := W_chal) w RAMMacros.none p T fuel c)).IsQueryBoundP
        (badSumPred Bad) 0 := by
    intro fuel
    induction fuel with
    | zero => intro _ _; simp [sim]
    | succ fuel ih =>
        intro c ⟨hCur, hNext⟩
        rw [ramRunWithin.eq_def]; dsimp only
        have hStep :
            (sim (ramStepWithin (spec := W_chal) w RAMMacros.none T p c)).IsQueryBoundP
              (badSumPred Bad) 0 ∧
            ∀ st ∈ support (sim (ramStepWithin (spec := W_chal) w RAMMacros.none T p c)),
              st ∈ supportAnsAt (spec := W_chal) ansChal
                (ramStepWithin (spec := W_chal) w RAMMacros.none T p c) := by
          unfold ramStepWithin
          cases hp : p[c.pc]? with
          | none => exact ⟨by simp [sim], fun _ h => hPureMem h⟩
          | some ins =>
              dsimp only
              split_ifs with hPreT
              · cases ins with
                | query ptr len out outLen =>
                    rw [hp] at hCur
                    have hPreQ : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by
                      dsimp only [ramInstrPreCost] at hPreT; omega
                    obtain ⟨q, hEnc, hNB⟩ := hBuf _ _ (hCur hPreQ)
                    have hDec : BitCodec.decode (α := W_chal.Domain)
                        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) =
                        some (q, []) := by
                      rw [hEnc]; simpa [List.append_nil] using hLaw q []
                    unfold ramStep; rw [hp]; dsimp only
                    split_ifs
                    · rw [hDec]; dsimp only
                      have hQPost : ∀ {P : Prop} [Decidable P] {c' : RAMCfg r}
                          {k : RAMStep r → OracleComp (unifSpec + W_chal) (RAMStep r)} {x st : RAMStep r},
                          (∀ s, st ∈ support (sim (k s)) → st ∈ supportAnsAt (spec := W_chal) ansChal (k s)) →
                          x ∈ support (sim (if P then pure (.next c') else pure .fault)) →
                          st ∈ support (sim (k x)) →
                          st ∈ supportAnsAt (spec := W_chal) ansChal
                            ((if P then pure (.next c') else pure .fault) >>= k) := by
                        intro P _ c' k x st hk hx hst
                        split_ifs at hx ⊢ <;>
                          (simp only [sim, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx;
                           subst hx; simpa [pure_bind] using hk _ hst)
                      have hKMem : ∀ (st : RAMStep r) (s : RAMStep r),
                          st ∈ support (sim (match s with
                            | .next c' => if c'.time ≤ T then pure (.next c') else pure .fault
                            | .halt out c' => if c'.time ≤ T then pure (.halt out c') else pure .fault
                            | .fault => pure .fault)) →
                          st ∈ supportAnsAt (spec := W_chal) ansChal
                            (match s with
                            | .next c' => if c'.time ≤ T then pure (.next c') else pure .fault
                            | .halt out c' => if c'.time ≤ T then pure (.halt out c') else pure .fault
                            | .fault => pure .fault) := by
                        intro st s h; cases s <;> (dsimp only at h ⊢; try split_ifs at h ⊢) <;> exact hPureMem h
                      rcases q with mq | kq
                      · simp only [sim, bind_assoc, simulateQ_bind, simulateQ_oracleSpec_query]
                        have ⟨pc, hpc⟩ : ∃ pc : ProbComp ((MPrimGA ℓ Pt).Range mq),
                            simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq)) = liftM pc := by
                          rcases mq with _ | _ <;> exact ⟨_, rfl⟩
                        rw [hpc]
                        refine ⟨isQueryBoundP_bind (n := 0) (m := 0)
                            (isQueryBoundP_zero_restrictAnsAt_liftProbComp pc) fun a _ => ?_,
                          fun st hst => ?_⟩
                        · split_ifs <;> simp only [pure_bind, simulateQ_pure] <;> (try split_ifs) <;> simp
                        · simp only [mem_support_bind_iff] at hst
                          rcases hst with ⟨a, ha, x, hx, hst⟩
                          rw [mem_supportAnsAt_query_inr_bind]
                          have ha' : a ∈ support (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq))) := by
                            rw [hpc, support_liftProbComp_keyInd]
                            rwa [support_restrictAnsAt_liftProbComp] at ha
                          exact ⟨a, (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) (keyIndSpec S)
                            (mprimAnsBudget ℓ) ansKChal mq a).mpr (hShortMPrim mq a ha'),
                            hQPost (hKMem st) hx hst⟩
                      · have hNotBad : ¬ Bad kq := hNB kq rfl
                        have hSimKi : simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inr kq)) =
                            query (spec := unifSpec + keyIndSpec S) (.inr kq) := rfl
                        simp only [sim, bind_assoc, simulateQ_bind, simulateQ_oracleSpec_query,
                          hSimKi, restrictAnsAt, bind_map_left]
                        constructor
                        · rw [isQueryBoundP_query_bind_iff']
                          refine ⟨Or.inl hNotBad, fun a => ?_⟩
                          simp only [badSumPred, hNotBad, ↓reduceIte]
                          split_ifs <;> simp only [pure_bind, simulateQ_pure] <;> (try split_ifs) <;> simp
                        · intro st hst
                          simp only [mem_support_bind_iff, mem_support_oracleSpec_query, true_and] at hst
                          rcases hst with ⟨⟨a, haShort⟩, x, hx, hst⟩
                          rw [mem_supportAnsAt_query_inr_bind]
                          exact ⟨a, (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) (keyIndSpec S)
                            (mprimAnsBudget ℓ) ansKChal kq a).mpr
                              (haShort.trans (Nat.add_le_add_left (hLeChal kq) _)),
                            hQPost (hKMem st) hx hst⟩
                    · exact ⟨by simp [sim], fun _ h => hPureMem h⟩
                | rand dst hi =>
                    have hSimU : simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inl (c.data.regs hi)) =
                        query (spec := unifSpec + keyIndSpec S) (.inl (c.data.regs hi)) := rfl
                    simp only [sim, ramStep, hp, bind_assoc, pure_bind, simulateQ_bind,
                      simulateQ_oracleSpec_query, hSimU, restrictAnsAt]
                    constructor
                    · rw [isQueryBoundP_query_bind_iff']
                      refine ⟨Or.inl id, fun v => ?_⟩
                      simp only [badSumPred, ↓reduceIte]
                      split_ifs <;> simp only [simulateQ_pure] <;> (try split_ifs) <;> simp
                    · intro st hst
                      simp only [mem_support_bind_iff, mem_support_oracleSpec_query, true_and] at hst
                      rcases hst with ⟨v, hv⟩; rw [mem_supportAnsAt_query_inl_bind]
                      refine ⟨v, ?_⟩
                      split_ifs at hv ⊢ <;> simp only [simulateQ_pure] at hv ⊢ <;>
                        (try split_ifs at hv ⊢) <;>
                        (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv;
                         rwa [mem_supportAnsAt_pure])
                | «macro» _ _ _ _ _ | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _
                | jump _ | branch _ _ | halt _ _ =>
                    constructor
                    · simp only [sim, ramStep, hp, RAMMacros.none]
                      (try split_ifs) <;> simp only [pure_bind, simulateQ_pure] <;> (try split_ifs) <;> simp
                    · intro st hst
                      simp only [sim, ramStep, hp, RAMMacros.none] at hst ⊢
                      (try split_ifs at hst ⊢) <;> simp only [pure_bind, simulateQ_pure] at hst ⊢ <;>
                        (try split_ifs at hst ⊢) <;>
                        (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst;
                         rwa [mem_supportAnsAt_pure])
              · exact ⟨by simp [sim], fun _ h => hPureMem h⟩
        simp only [sim, simulateQ_bind]
        refine isQueryBoundP_bind (n := 0) (m := 0) hStep.1 fun st hst => ?_
        have hMem := hStep.2 st hst
        cases st with
        | fault | halt _ _ => simp
        | next c' => exact ih (hNext (.next c') hMem)
  unfold evalRAMPhase ramRunPhase
  cases hL : ramLoad w snap bs with
  | none => simp
  | some c₀ =>
      dsimp only; simp only [simulateQ_bind]
      exact isQueryBoundP_bind (n := 0) (m := 0) (hAux T (hCan c₀ hL)) fun x _ => by
        cases x <;> simp

/-! ### `MPrim` Count & Word Accounting across `shiftLift8`, `PureExec`, and `true :: _` Handlers -/

/-- Any program whose canonical queries NEVER start with `false` (`∀ rawLen bs, qBufOK rawLen bs →
bs.head? ≠ some false`) satisfies `ramMPrimCountAt ... 0` and `ramMPrimWordsAt ... 0`. -/
theorem ramMPrim_zero_of_noFalseHead {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {qBufOK : ℕ → List Bool → Prop}
    (hNoFalse : ∀ rawLen bs, qBufOK rawLen bs → bs.head? ≠ some false) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere W w qBufOK p T ansW fuel c →
      ramMPrimCountAt W w p T ansW fuel 0 c ∧
      ramMPrimWordsAt W w p T ansW fuel 0 c
  | 0, _, _ => ⟨trivial, trivial⟩
  | fuel + 1, c, ⟨hCur, hNext⟩ => by
      let step := ramStepWithin (spec := W) w RAMMacros.none T p c
      have hNF : ∀ {c'} (hst : RAMStep.next c' ∈ supportAnsAt (spec := W) ansW step)
          {ptr len out outLen}, p[c.pc]? = some (.query ptr len out outLen) →
          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? ≠ some false := by
        intro c' hst ptr len out outLen hp
        rw [hp] at hCur
        by_cases hPreT : c.time + 1 + wordsFor w (c.data.regs len) ≤ T
        · exact hNoFalse _ _ (hCur hPreT)
        · have hPreT' : ¬ c.time + (1 + wordsFor w (c.data.regs len)) ≤ T := by omega
          exfalso; simp [step, ramStepWithin, hp, ramInstrPreCost, hPreT', mem_supportAnsAt_pure] at hst
      have hZero : ∀ {P Q : RAMCfg r → Prop}
          (hRec : ∀ c', RAMStep.next c' ∈ supportAnsAt (spec := W) ansW step → P c'),
          ∀ st ∈ supportAnsAt (spec := W) ansW step,
            match st with
            | .next c' =>
                match p[c.pc]? with
                | some (.query ptr len _ _) =>
                    if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false then
                      Q c'
                    else P c'
                | _ => P c'
            | _ => True := by
        intro P Q hRec st hst
        cases st with
        | fault | halt _ _ => trivial
        | next c' =>
            cases hp : p[c.pc]? with
            | none => exact hRec c' hst
            | some ins =>
                cases ins with
                | query ptr len out outLen => simp only [hNF hst hp, ↓reduceIte]; exact hRec c' hst
                | _ => exact hRec c' hst
      exact ⟨hZero fun c' h => (ramMPrim_zero_of_noFalseHead hNoFalse (hNext (.next c') h)).1,
        hZero fun c' h => (ramMPrim_zero_of_noFalseHead hNoFalse (hNext (.next c') h)).2⟩

/-- Prepending a pure (`PureExec`) prologue preserves `ramMPrimCountAt` and `ramMPrimWordsAt`. -/
theorem ramMPrim_of_pureExec {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {steps : ℕ} {c₀ c₁ : RAMCfg r}
    (hPE : PureExec w T S memOK p steps c₀ c₁) :
    ∀ {fuel c_rem W_rem : ℕ},
      (ramMPrimCountAt W w p T ansW fuel c_rem c₁ →
        ramMPrimCountAt W w p T ansW (steps + fuel) c_rem c₀) ∧
      (ramMPrimWordsAt W w p T ansW fuel W_rem c₁ →
        ramMPrimWordsAt W w p T ansW (steps + fuel) W_rem c₀) := by
  induction hPE with
  | refl _ => intro _ _ _; rw [Nat.zero_add]; exact ⟨id, id⟩
  | @step n c c' c'' hNotQ _ _ _ _ hDet _ ih =>
      intro fuel c_rem W_rem
      rw [Nat.succ_add]
      have hEq : ramStepWithin (spec := W) w RAMMacros.none T p c = pure (.next c') := hDet (W := W)
      have hLift : ∀ {P : RAMCfg r → Prop} {Q : RAMCfg r → Fin r → Fin r → Prop} (hP : P c'),
          ∀ st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c),
            match st with
            | .next c₁ =>
                match p[c.pc]? with
                | some (.query ptr len _ _) => Q c₁ ptr len
                | _ => P c₁
            | _ => True := by
        intro P Q hP st hst; rw [hEq, mem_supportAnsAt_pure] at hst; subst hst; dsimp only
        cases hp' : p[c.pc]? with
        | none => exact hP
        | some ins =>
            cases ins with
            | query ptr len out outLen => exact absurd hp' (hNotQ ptr len out outLen)
            | _ => exact hP
      exact ⟨fun hMC => hLift ((ih (fuel := fuel) (c_rem := c_rem) (W_rem := W_rem)).1 hMC),
        fun hMW => hLift ((ih (fuel := fuel) (c_rem := c_rem) (W_rem := W_rem)).2 hMW)⟩

private theorem ramStepWithin_shiftLift8_next_loc {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r} (hRel : CfgLiftRel off Δt c c₀)
    (hNoFault₀ : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀))
    {c' : RAMCfg (r + 8)}
    (hst : RAMStep.next c' ∈ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T p c)) :
    ∃ c₀', RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW
      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) ∧ CfgLiftRel off Δt c' c₀' := by
  obtain ⟨hpc, hdata, htime, hq, htch⟩ := hRel
  have hpc' : p[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 off) := by rw [hpc]; exact hSlice c₀.pc
  have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
  have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by rw [← hdata]; rfl
  unfold ramStepWithin at hNoFault₀ hst ⊢
  rw [hpc'] at hst
  cases hIns : p₀[c₀.pc]? with
  | none => rw [hIns] at hNoFault₀; exact absurd (by simp [mem_supportAnsAt_pure]) hNoFault₀
  | some ins =>
      rw [hIns] at hNoFault₀ hst
      dsimp only [Option.map_some] at hNoFault₀ hst ⊢
      have hPre₀ : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀ := by
        by_contra hOver; exact hNoFault₀ (by simp [hOver, mem_supportAnsAt_pure])
      have hPreEq : ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs =
          ramInstrPreCost w RAMMacros.none ins c₀.data.regs := by
        cases ins <;> simp [shiftLiftInstr8, ramInstrPreCost, hRegEq]
      have hPre : c.time + ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs ≤ T := by
        rw [hPreEq]; omega
      simp only [hPre₀, ↓reduceIte] at hNoFault₀ ⊢
      simp only [hPre, ↓reduceIte] at hst
      have hSetData : ∀ (d : Fin r) (v : ℕ), proj8Data (c.data.set (emb8 d) v) = c₀.data.set d v :=
        fun d v => by rw [← hdata]; exact RamGadgets.proj8Data_set_emb8 _ _ _
      have hRelSet : ∀ (d : Fin r) (v : ℕ) (tch : Finset ℕ),
          CfgLiftRel off Δt
            { c with pc := c.pc + 1, data := c.data.set (emb8 d) v, time := c.time + 1, touched := tch }
            { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v, time := c₀.time + 1, touched := tch } :=
        fun d v _ => ⟨by dsimp; omega, hSetData d v, by dsimp; omega, hq, rfl⟩
      let step₀ : OracleComp (unifSpec + W) (RAMStep r) :=
        ramStep (spec := W) w RAMMacros.none p₀ c₀ >>= fun st =>
          match st with
          | .next c' => if c'.time ≤ T₀ then pure (.next c') else pure .fault
          | .halt out c' => if c'.time ≤ T₀ then pure (.halt out c') else pure .fault
          | .fault => pure .fault
      have hSetStep : ∀ (d : Fin r) (v : ℕ) (tch : Finset ℕ),
          c' = { c with pc := c.pc + 1, data := c.data.set (emb8 d) v, time := c.time + 1, touched := tch } →
          RAMStep.next { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v, time := c₀.time + 1, touched := tch } ∈
            supportAnsAt (spec := W) ansW step₀ →
          ∃ c₀', RAMStep.next c₀' ∈ supportAnsAt (spec := W) ansW step₀ ∧ CfgLiftRel off Δt c' c₀' :=
        fun d v tch hc' hmem => ⟨_, hmem, hc' ▸ hRelSet d v tch⟩
      have hHt1 : ramInstrPreCost w RAMMacros.none ins c₀.data.regs = 1 → c₀.time + 1 ≤ T₀ := by
        intro h; omega
      have hSimple : ∀ (ht₀ : c₀.time + 1 ≤ T₀), c.time + 1 ≤ T := fun _ => by omega
      cases ins with
      | const d v =>
          have hf : Fits w v := by
            by_contra hnf; exact hNoFault₀ (by simp [ramStep, hIns, hnf, mem_supportAnsAt_pure])
          have ht₀ := hHt1 rfl
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hf, hSimple ht₀,
            ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
          exact hSetStep d v c₀.touched (by rw [hst, htch])
            (by simp only [step₀, ramStep, hIns, hf, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure])
      | copy d s =>
          have ht₀ := hHt1 rfl
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq s,
            hSimple ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
          exact hSetStep d (c₀.data.regs s) c₀.touched (by rw [hst, htch])
            (by simp only [step₀, ramStep, hIns, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure])
      | bin f d i j =>
          have hf : Fits w (f.eval (c₀.data.regs i) (c₀.data.regs j)) := by
            by_contra hnf; exact hNoFault₀ (by simp [ramStep, hIns, hnf, mem_supportAnsAt_pure])
          have ht₀ := hHt1 rfl
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq i, hRegEq j,
            hf, hSimple ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
          exact hSetStep d (f.eval (c₀.data.regs i) (c₀.data.regs j)) c₀.touched (by rw [hst, htch])
            (by simp only [step₀, ramStep, hIns, hf, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure])
      | load d a =>
          have ht₀ := hHt1 rfl
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq a, hMemEq,
            hSimple ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
          exact hSetStep d (c₀.data.mem (c₀.data.regs a)) (insert (c₀.data.regs a) c₀.touched)
            (by rw [hst, htch])
            (by simp only [step₀, ramStep, hIns, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure])
      | store a s =>
          have ht₀ := hHt1 rfl
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq a, hRegEq s,
            hSimple ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
          subst hst
          refine ⟨{ c₀ with
              pc := c₀.pc + 1
              data := ⟨c₀.data.regs, Function.update c₀.data.mem (c₀.data.regs a) (c₀.data.regs s)⟩
              time := c₀.time + 1
              touched := insert (c₀.data.regs a) c₀.touched },
            by simp only [ramStep, hIns, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure],
            by dsimp; omega, ?_, by dsimp; omega, hq, by dsimp; rw [htch]⟩
          cases hd : c.data with
          | mk regs mem => rw [hd] at hdata; simp only [proj8Data] at hdata ⊢; rw [← hdata]
      | jump t =>
          have ht₀ := hHt1 rfl
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
            hSimple ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
          subst hst
          exact ⟨{ c₀ with pc := t, time := c₀.time + 1 },
            by simp only [ramStep, hIns, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure],
            rfl, hdata, by dsimp; omega, hq, htch⟩
      | branch cnd t =>
          have ht₀ := hHt1 rfl
          cases cnd with
          | eq i j | lt i j =>
              simp only [shiftLiftInstr8, liftCond8, ramStep, hpc', hIns, Option.map_some,
                hRegEq i, hRegEq j, hSimple ht₀, ↓reduceIte, pure_bind,
                mem_supportAnsAt_pure, RAMStep.next.injEq] at hst
              split_ifs at hst with hc
              · subst hst
                exact ⟨{ c₀ with pc := t, time := c₀.time + 1 },
                  by simp only [ramStep, hIns, hc, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure],
                  rfl, hdata, by dsimp; omega, hq, htch⟩
              · subst hst
                exact ⟨{ c₀ with pc := c₀.pc + 1, time := c₀.time + 1 },
                  by simp only [ramStep, hIns, hc, ht₀, Bool.false_eq_true, ↓reduceIte, pure_bind,
                    mem_supportAnsAt_pure],
                  by dsimp; omega, hdata, by dsimp; omega, hq, htch⟩
      | rand d s =>
          have ht₀ := hHt1 rfl
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
            bind_assoc, mem_supportAnsAt_query_inl_bind] at hNoFault₀ hst ⊢
          rw [hRegEq s] at hst; rcases hst with ⟨v, hv⟩
          have hf : Fits w v.val := by
            by_contra hnf; exact hNoFault₀ ⟨v, by simp [hnf, mem_supportAnsAt_pure]⟩
          simp only [hf, hSimple ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure,
            RAMStep.next.injEq] at hv
          subst hv
          exact ⟨{ c₀ with pc := c₀.pc + 1, data := c₀.data.set d v.val, time := c₀.time + 1 },
            ⟨v, by simp only [hf, ht₀, ↓reduceIte, pure_bind, mem_supportAnsAt_pure]⟩,
            by dsimp; omega, hSetData d v.val, by dsimp; omega, hq, htch⟩
      | query ptr len out outLen =>
          have hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
            by_contra hnf; exact hNoFault₀ (by simp [ramStep, hIns, hnf, mem_supportAnsAt_pure])
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
            hRegEq ptr, hRegEq len, hRegEq out, hMemEq, hfA, ↓reduceIte] at hNoFault₀ hst ⊢
          cases hDec : BitCodec.decode (α := W.Domain)
              (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with
          | none => rw [hDec] at hNoFault₀; exact absurd (by simp [mem_supportAnsAt_pure]) hNoFault₀
          | some qr =>
              rcases qr with ⟨q, rem⟩
              rw [hDec] at hNoFault₀ hst; dsimp only at hNoFault₀ hst ⊢
              simp only [bind_assoc, mem_supportAnsAt_query_inr_bind] at hNoFault₀ hst ⊢
              rcases hst with ⟨ans, hSh, hans⟩
              let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')
              let ws := packBits w bits
              have hfB : Fits w bits.length ∧ Fits w (c₀.data.regs out + ws.length) := by
                by_contra hnf
                exact hNoFault₀ ⟨ans, hSh, by simp [bits, ws, hnf, mem_supportAnsAt_pure]⟩
              have ht₀ : c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ := by
                by_contra hOver
                exact hNoFault₀ ⟨ans, hSh, by simp [bits, ws, hfB, hOver, mem_supportAnsAt_pure]⟩
              have ht₁ : c.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T := by omega
              simp only [bits, ws] at hfB ht₀ ht₁
              simp only [hfB, and_self, ht₁, ↓reduceIte, pure_bind, mem_supportAnsAt_pure,
                RAMStep.next.injEq] at hans
              subst hans
              refine ⟨{
                  pc := c₀.pc + 1
                  data := ⟨Function.update c₀.data.regs outLen bits.length,
                    writeWords c₀.data.mem (c₀.data.regs out) ws⟩
                  time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
                  queries := c₀.queries + 1
                  touched := c₀.touched ∪
                    Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                    Finset.Ico (c₀.data.regs out) (c₀.data.regs out + ws.length) },
                ⟨ans, hSh, by simp only [bits, ws, hfB, and_self, ht₀, ↓reduceIte, pure_bind,
                  mem_supportAnsAt_pure]⟩,
                by dsimp; omega, ?_, by dsimp [bits, ws]; omega, by dsimp; omega,
                by dsimp [bits, ws]; rw [htch]⟩
              dsimp only [bits, ws]
              cases hd : c.data with
              | mk regs mem =>
                  rw [hd] at hdata hMemEq hRegEq
                  simp only [proj8Data] at hdata ⊢
                  congr 1; funext j
                  simp only [Function.update, emb8_injective.eq_iff]
                  split_ifs with h; · subst h; simp
                  · exact hRegEq j
      | «macro» _ _ _ _ _ =>
          exfalso; apply hNoFault₀
          simp only [ramStep, hIns, RAMMacros.none]; split_ifs <;> simp [mem_supportAnsAt_pure]
      | halt _ _ =>
          exfalso
          simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some] at hst
          split_ifs at hst <;> (try simp only [pure_bind] at hst; try split_ifs at hst) <;>
            simp [mem_supportAnsAt_pure] at hst

/-- Transfers `ramMPrimCountAt` and `ramMPrimWordsAt` across `shiftLift8` under `CfgLiftRel`
(assuming `p₀` halts so no faults occur). -/
theorem ramMPrim_shiftLift8 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off steps T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + steps ≤ T) {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel₁ fuel₂ c_rem W_rem : ℕ} {c : RAMCfg (r + 8)} {c₁ : RAMCfg r},
      fuel₁ ≤ fuel₂ →
      CfgLiftRel off steps c c₁ →
      ramRunHaltsAt W w p₀ T₀ Q S ansW memOK post fuel₁ c₁ →
      (ramMPrimCountAt W w p₀ T₀ ansW fuel₁ c_rem c₁ →
        ramMPrimCountAt W w p T ansW fuel₂ c_rem c) ∧
      (ramMPrimWordsAt W w p₀ T₀ ansW fuel₁ W_rem c₁ →
        ramMPrimWordsAt W w p T ansW fuel₂ W_rem c) := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ fuel₁ ih =>
      intro fuel₂ c_rem W_rem c c₁ hle hRel hH
      obtain ⟨_, _, _, _, _, hNext⟩ := hH
      cases fuel₂ with
      | zero => omega
      | succ fuel₂ =>
          have hle' : fuel₁ ≤ fuel₂ := Nat.le_of_succ_le_succ hle
          have ⟨hpc0, hdata0, htime0, _, _⟩ := hRel
          have hpc : p[c.pc]? = (p₀[c₁.pc]?).map (shiftLiftInstr8 off) := by rw [hpc0]; exact hSlice c₁.pc
          have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₁.data.regs j := fun j => by rw [← hdata0]; rfl
          have hMemEq : c.data.mem = c₁.data.mem := by rw [← hdata0]; rfl
          have hStep : ∀ {P0 : ℕ → RAMCfg r → Prop} {P1 : ℕ → RAMCfg (r + 8) → Prop}
              (cost : ℕ → ℕ → ℕ)
              (hCost : ∀ (c' : RAMCfg (r + 8)) (c₁' : RAMCfg r),
                CfgLiftRel off steps c' c₁' → cost c'.time c.time = cost c₁'.time c₁.time)
              (hRec : ∀ (c' : RAMCfg (r + 8)) (c₁' : RAMCfg r) (rem' : ℕ),
                CfgLiftRel off steps c' c₁' →
                RAMStep.next c₁' ∈ supportAnsAt (spec := W) ansW
                  (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₁) → P0 rem' c₁' → P1 rem' c')
              {rem : ℕ} {c' : RAMCfg (r + 8)},
              (∀ c₁', RAMStep.next c₁' ∈ supportAnsAt (spec := W) ansW
                  (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₁) →
                match p₀[c₁.pc]? with
                | some (.query ptr len _ _) =>
                    if (unpackWords w c₁.data.mem (c₁.data.regs ptr) (c₁.data.regs len)).head? =
                        some false then
                      cost c₁'.time c₁.time ≤ rem ∧ P0 (rem - cost c₁'.time c₁.time) c₁'
                    else P0 rem c₁'
                | _ => P0 rem c₁') →
              RAMStep.next c' ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c) →
              match p[c.pc]? with
              | some (.query ptr len _ _) =>
                  if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? =
                      some false then
                    cost c'.time c.time ≤ rem ∧ P1 (rem - cost c'.time c.time) c'
                  else P1 rem c'
              | _ => P1 rem c' := by
            intro P0 P1 cost hCost hRec rem c' hIn hst
            obtain ⟨c₁', hst₁, hRel'⟩ := ramStepWithin_shiftLift8_next_loc hSlice hT hRel
              (fun hf => hNext .fault hf) hst
            have hM₁ := hIn c₁' hst₁
            rw [hpc]; cases hp₀ : p₀[c₁.pc]? with
            | none => rw [hp₀] at hM₁; exact hRec c' c₁' rem hRel' hst₁ hM₁
            | some ins =>
                rw [hp₀] at hM₁
                cases ins with
                | query ptr len out outLen =>
                    dsimp only [Option.map, shiftLiftInstr8] at hM₁ ⊢
                    rw [hMemEq, hRegEq ptr, hRegEq len, hCost c' c₁' hRel']
                    split_ifs at hM₁ ⊢
                    · exact ⟨hM₁.1, hRec c' c₁' _ hRel' hst₁ hM₁.2⟩
                    · exact hRec c' c₁' rem hRel' hst₁ hM₁
                | _ => dsimp only [Option.map, shiftLiftInstr8] at hM₁ ⊢; exact hRec c' c₁' rem hRel' hst₁ hM₁
          refine ⟨fun hMC st hst => ?_, fun hMW st hst => ?_⟩
          · cases st with | fault | halt _ _ => trivial | next c' =>
              have h := hStep (rem := c_rem) (fun _ _ => 1) (fun _ _ _ => rfl)
                (fun _ _ rem' hRel' hst₁ => (ih (c_rem := rem') (W_rem := 0) hle' hRel' (hNext _ hst₁)).1)
                (fun c₁' h => hMC (.next c₁') h) hst
              dsimp only; rw [hpc] at h ⊢
              cases hp₀ : p₀[c₁.pc]? with
              | none => rw [hp₀] at h; exact h
              | some ins => rw [hp₀] at h; cases ins <;> exact h
          · cases st with | fault | halt _ _ => trivial | next c' =>
              have h := hStep (rem := W_rem) (fun t' t => t' - t - 1)
                (fun _ _ hRel' => by have := hRel'.2.2.1; omega)
                (fun _ _ rem' hRel' hst₁ => (ih (c_rem := 0) (W_rem := rem') hle' hRel' (hNext _ hst₁)).2)
                (fun c₁' h => hMW (.next c₁') h) hst
              dsimp only; rw [hpc] at h ⊢
              cases hp₀ : p₀[c₁.pc]? with
              | none => rw [hp₀] at h; exact h
              | some ins => rw [hp₀] at h; cases ins <;> exact h

end HndlKindChainAndTransfer

/-! ## §3. HNDL Wrapped-`kindRed` Semantic Bridge (`hndlWrapKindRed`) -/

section HndlWrapKindRed

/-- HNDL wrapper on a single-stage `CostedReduction` query handler: intercepts
`.inl (.inl .revealDhSecrets)` and forwards it directly to `keyIndSpec S` with unchanged state;
all other queries delegate to `R.impl`. -/
@[expose] def hndlWrapKindImpl {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) (unifSpec + keyIndSpec S)}
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool .bool) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (StateT R.σ.denote (OracleComp (unifSpec + keyIndSpec S))) := fun q =>
  match q with
  | .inr (.inl (.inl .revealDhSecrets)) =>
      StateT.mk fun s => do
        let kr ← (liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
          OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
        pure (kr, s)
  | q => R.impl q

/-- Evaluates `R` wrapped with `hndlWrapKindImpl` on adversary `B_A`. -/
@[expose] def hndlWrapKindRed {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) (unifSpec + keyIndSpec S)}
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool .bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    OracleComp (unifSpec + keyIndSpec S) Bool := do
  let (_, s) ← R.init.eval (.cons () .nil)
  let (b, s') ← (simulateQ (hndlWrapKindImpl R) B_A).run s
  R.finish.eval (.cons s' (.cons b .nil))

/-- `CoinSwap` transfer of `hndlWrapKindRed` across `reSampR`. -/
theorem coinSwap_hndlWrapKindRed_reSampR {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) (unifSpec + keyIndSpec S)}
    (f : SampFn I) (hfwd : (fun n => I.fwdU n) = inlCoins (W := keyIndSpec S))
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool .bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    CoinSwap (hndlWrapKindRed (reSampR f R) B_A) (hndlWrapKindRed R B_A) := by
  unfold hndlWrapKindRed
  refine (coinSwap_eval_reSampC f hfwd hf R.init _).bind fun ⟨_, s⟩ => ?_
  refine (CoinSwap.simulateQ_run (fun q s₀ => ?_) B_A s).bind fun ⟨b, s'⟩ => ?_
  · rcases q with _ | ((kq | _) | _)
    · exact .refl _
    · cases kq with
      | revealDhSecrets => exact .refl _
      | _ => exact (coinSwap_eval_reSampC f hfwd hf R.handle _).bind fun _ => .refl _
    · exact (coinSwap_eval_reSampC f hfwd hf R.handle _).bind fun _ => .refl _
    · exact (coinSwap_eval_reSampC f hfwd hf R.handle _).bind fun _ => .refl _
  · exact coinSwap_eval_reSampC f hfwd hf R.finish _

/-- `DEqS` transfer of `hndlWrapKindRed` across `reSampR`. -/
theorem deqS_hndlWrapKindRed_reSampR {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) (unifSpec + keyIndSpec S)}
    (f : SampFn I) (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : CostedReduction O I (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool .bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    DEqS I.fwdU (hndlWrapKindRed (reSampR f R) B_A) (hndlWrapKindRed R B_A) := by
  unfold hndlWrapKindRed
  refine (eval_reSampC f hf R.init _).bind fun ⟨_, s⟩ => ?_
  have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      (s₀ : R.σ.denote),
      DEqS I.fwdU ((simulateQ (hndlWrapKindImpl (reSampR f R)) oa).run s₀)
        ((simulateQ (hndlWrapKindImpl R) oa).run s₀) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _; exact DEqS.refl _
    | query_bind q mx ih =>
        intro s₀
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
        have hStep : DEqS I.fwdU ((hndlWrapKindImpl (reSampR f R) q).run s₀)
            ((hndlWrapKindImpl R q).run s₀) := by
          rcases q with _ | ((kq | _) | _)
          · exact DEqS.refl _
          · cases kq with
            | revealDhSecrets => exact DEqS.refl _
            | _ => exact (eval_reSampC f hf R.handle _).bind fun _ => DEqS.refl _
          · exact (eval_reSampC f hf R.handle _).bind fun _ => DEqS.refl _
          · exact (eval_reSampC f hf R.handle _).bind fun _ => DEqS.refl _
        exact hStep.bind fun p => ih p.1 p.2
  exact (hSim B_A s).bind fun ⟨_, _⟩ => eval_reSampC f hf R.finish _

/-- `deqOnAnsAt` transfer of `hndlWrapKindRed` across `reSampR` for ANY `ansBudget`. -/
theorem deqOnAnsAt_hndlWrapKindRed_reSampR {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)}
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eKeyIndTargetIface S ℓ Pt).smp.samp s x)
    (R : CostedReduction O (e2eKeyIndTargetIface S ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (ansB : KeyIndQuery S → ℕ) :
    deqOnAnsAt (spec := keyIndSpec S) ansB
      (hndlWrapKindRed (reSampR f R) B_A) (hndlWrapKindRed R B_A) := by
  have hDeqS := deqS_hndlWrapKindRed_reSampR f hf R B_A
  intro σ impl hCoin s
  let impl' : QueryImpl (unifSpec + keyIndSpec S) (StateT σ ProbComp) := fun q => match q with
    | .inl u => impl (.inl u)
    | .inr kq => StateT.mk fun s0 =>
        (simulateQ impl (restrictAnsAt (spec := keyIndSpec S) ansB (.inr kq))).run s0
  have hAux : ∀ {α : Type} (c : OracleComp (unifSpec + keyIndSpec S) α) (st : σ),
      (simulateQ impl (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansB) c)).run st =
        (simulateQ impl' c).run st := by
    intro α c
    induction c using OracleComp.inductionOn with
    | pure _ => intro _; simp
    | query_bind q _ ih =>
        intro st
        rcases q with u | kq <;>
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
            simulateQ_oracleSpec_query, StateT.run_bind, impl'] <;>
          exact bind_congr fun p => ih p.1 p.2
  rw [hAux _ s, hAux _ s]
  refine hDeqS σ impl' (fun n st => ?_) s
  simpa [e2eKeyIndTargetIface, Computational.Proofs.WordRAM.Session.MapsCongr.advCoin,
    simulateQ_oracleSpec_query, impl'] using hCoin n st

/-- `QueryBounded` invariance for `hndlWrapKindRed` across `reSampR`. -/
theorem hndlWrapKindRed_reSampR_queryBounded_iff {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)}
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eKeyIndTargetIface S ℓ Pt).smp.samp s x)
    (R : CostedReduction O (e2eKeyIndTargetIface S ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (b : QueryBudget) :
    QueryBounded (⟨hndlWrapKindRed (reSampR f R) B_A⟩ : KeyIndAdversary S) b ↔
      QueryBounded (⟨hndlWrapKindRed R B_A⟩ : KeyIndAdversary S) b := by
  have hCS := coinSwap_hndlWrapKindRed_reSampR f rfl hf R B_A
  refine and_congr (hCS.isQueryBoundP_iff (fun _ => by simp [isKeyIndRoQuery]) b.q_ro)
    (and_congr (hCS.isQueryBoundP_iff (fun _ => by simp [isKeyIndSendQuery]) S.N_send_tot)
      (and_congr (hCS.isQueryBoundP_iff (fun _ => by simp [isKeyIndRecvQuery]) S.N_recv_tot)
        (and_congr (hCS.isQueryBoundP_iff (fun _ => by simp [isGameQuery]) b.q_total)
          (hCS.isQueryBoundP_iff (fun _ => by simp [isKeyIndOnlineQuery]) b.q_on))))

private theorem allQueriesFit_iff_isQueryBoundP_loc {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (n : ℕ) {α : Type} (oa : OracleComp (unifSpec + G) α) :
    AllQueriesFit n oa ↔
      oa.IsQueryBoundP (badSumPred (fun q : G.Domain => ¬ (BitCodec.encode q).length ≤ n)) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllQueriesFit]
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff]
      rcases q with u | g
      · have hL : AllQueriesFit n (liftM (OracleSpec.query (spec := unifSpec + G) (.inl u)) >>= mx) ↔
            ∀ v, AllQueriesFit n (mx v) := by unfold AllQueriesFit; simp [OracleComp.construct_query_bind]
        rw [hL]; simp [badSumPred, ih]
      · have hL : AllQueriesFit n (liftM (OracleSpec.query (spec := unifSpec + G) (.inr g)) >>= mx) ↔
            (BitCodec.encode g).length ≤ n ∧ ∀ v, AllQueriesFit n (mx v) := by
          unfold AllQueriesFit; simp [OracleComp.construct_query_bind]
        rw [hL]; simp only [badSumPred, not_not, Nat.lt_irrefl, or_false]
        constructor
        · rintro ⟨hle, hmx⟩
          refine ⟨hle, fun v => ?_⟩
          have hnf : ¬ ¬ (BitCodec.encode g).length ≤ n := not_not.mpr hle
          simp only [hnf, ↓reduceIte]; exact (ih v).mp (hmx v)
        · rintro ⟨hle, hmx⟩
          refine ⟨hle, fun v => ?_⟩
          have hnf : ¬ ¬ (BitCodec.encode g).length ≤ n := not_not.mpr hle
          exact (ih v).mpr (by simpa [hnf] using hmx v)

/-- `AllQueriesFit` invariance for `hndlWrapKindRed` across `reSampR`. -/
theorem hndlWrapKindRed_reSampR_allQueriesFit_iff {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)}
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eKeyIndTargetIface S ℓ Pt).smp.samp s x)
    (R : CostedReduction O (e2eKeyIndTargetIface S ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) (n : ℕ) :
    AllQueriesFit n (hndlWrapKindRed (reSampR f R) B_A) ↔
      AllQueriesFit n (hndlWrapKindRed R B_A) := by
  have hCS := coinSwap_hndlWrapKindRed_reSampR f rfl hf R B_A
  rw [allQueriesFit_iff_isQueryBoundP_loc, allQueriesFit_iff_isQueryBoundP_loc]
  exact hCS.isQueryBoundP_iff (fun _ => id) 0

/-! ### Exact Equivalence of `hndlWrapKindRed (redsHalted ...).kindRed` to `bhHndlKindRedWithSessionTracked` -/

private abbrev SmSpecL (ℓ : ℕ) :=
  CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes

private abbrev DrvTrackH (S : Setup) (ℓ : ℕ) (C : Crypto) :=
  BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)

private abbrev KiCompH (S : Setup) := OracleComp (unifSpec + keyIndSpec S)

private abbrev TargetCompH (S : Setup) (ℓ : ℕ) :=
  OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))

section HndlWrapPrivate

variable {S : Setup} {ℓ : ℕ} {Pt SessH : Type}

private def bhHndlKindHandleWithHaltedClamped
    (nSpk nOpk : ℕ) (initTrack : SampledSessionKey → SessH)
    (stepLocalSmH : BHE2EDrvState S ℓ × List SessH → ℕ → (SmSpecL ℓ).Domain →
      ProbComp (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List SessH)))
    (P : Primitives) (C : Crypto) (K : MlKem)
    (σH : BHE2EDrvState S ℓ × List SessH) (q : BHTargetQuery S ℓ (BitVec 512)) :
    KiCompH S (BHTargetResp ℓ × (BHE2EDrvState S ℓ × List SessH)) :=
  match q with
  | .inl (.inl .revealDhSecrets) => do
      let kr ← (liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
        KiCompH S KeyIndResponse)
      return (.inl (.inl kr), σH)
  | .inl (.inl kq) =>
      if bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
          !bhKiRefusedByInstMeta σH.1.instMeta kq then do
        let kr ← (liftM ((unifSpec + keyIndSpec S).query (.inr kq)) : KiCompH S KeyIndResponse)
        return (.inl (.inl kr), (bhE2EMirrorClamped nSpk nOpk σH.1 kq kr, σH.2))
      else
        pure (.inl (.inl .noneResp), σH)
  | .inl (.inr sid) =>
      match (bhE2EGuard σH.1 sid).map (fun (_, _, uj) => uj) with
      | none => pure (.inl (.inr none), σH)
      | some (u, j) => do
          let ts ← (liftM ((unifSpec + keyIndSpec S).query (.inr (.testSession sid))) :
            KiCompH S KeyIndResponse)
          match ts with
          | .drKeyResp dk =>
              let sk ← (liftM ((unifSpec + keyIndSpec S).query (.inr (.revealSpkSk u j))) :
                KiCompH S KeyIndResponse)
              let bv ← bhLiftP (G := keyIndSpec S) ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              let fin := bhE2EFinishStartSpkTracked initTrack C K (some σH.1.b) σH sid
                (.drKeyResp dk) sk bv
              return (.inl (.inr fin.1), fin.2)
          | _ => pure (.inl (.inr none), σH)
  | .inr (i, sq) => do
      let res ← bhLiftP (G := keyIndSpec S) (stepLocalSmH σH i sq)
      return (.inr res.1, res.2)

private def bhHndlKindRedWithHaltedClamped
    (nSpk nOpk : ℕ) (initTrack : SampledSessionKey → SessH)
    (stepLocalSmH : BHE2EDrvState S ℓ × List SessH → ℕ → (SmSpecL ℓ).Domain →
      ProbComp (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List SessH)))
    (P : Primitives) (C : Crypto) (K : MlKem) :
    BhShallowRed (bhTargetGameSpec S ℓ (BitVec 512)) (unifSpec + keyIndSpec S)
      Unit Bool Unit Bool (BHE2EDrvState S ℓ × List SessH) where
  init _ := do
    let drvH ← bhLiftP (G := keyIndSpec S)
      (do let b ← ($ᵗ Bool : ProbComp Bool)
          return (({ b := b } : BHE2EDrvState S ℓ), ([] : List SessH)))
    return ((), drvH)
  impl := bhShallowImplOfHandle bhTargetQenc bhTargetRdec
    (bhHndlKindHandleWithHaltedClamped nSpk nOpk initTrack stepLocalSmH P C K)
  finish drvH aOut := pure (aOut == drvH.1.b || bhE2EDrvWon drvH.1 drvH.1.b)

private theorem bhClampedImpl_revealDhSecrets
    {nSpk nOpk : ℕ} {initTrack : SampledSessionKey → SessH}
    {stepLocalSmH : BHE2EDrvState S ℓ × List SessH → ℕ → (SmSpecL ℓ).Domain →
      ProbComp (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List SessH))}
    {P : Primitives} {C : Crypto} {K : MlKem} (σH : BHE2EDrvState S ℓ × List SessH) :
    ((bhHndlKindRedWithHaltedClamped nSpk nOpk initTrack stepLocalSmH P C K).impl
        (.inr (.inl (.inl .revealDhSecrets)))).run σH =
      ((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
        KiCompH S KeyIndResponse) >>= fun kr => pure (kr, σH)) := by
  change (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) = _
  simp [bhHndlKindHandleWithHaltedClamped, bhTargetQenc, bhTargetRdec]

private theorem bhClampedImpl_ki_ne
    {nSpk nOpk : ℕ} {initTrack : SampledSessionKey → SessH}
    {stepLocalSmH : BHE2EDrvState S ℓ × List SessH → ℕ → (SmSpecL ℓ).Domain →
      ProbComp (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List SessH))}
    {P : Primitives} {C : Crypto} {K : MlKem} (σH : BHE2EDrvState S ℓ × List SessH)
    {kq : KeyIndQuery S} (hne : kq ≠ .revealDhSecrets) :
    ((bhHndlKindRedWithHaltedClamped nSpk nOpk initTrack stepLocalSmH P C K).impl
        (.inr (.inl (.inl kq)))).run σH =
      if (bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
          !bhKiRefusedByInstMeta σH.1.instMeta kq) = true then do
        let kr ← (liftM ((unifSpec + keyIndSpec S).query (.inr kq)) : KiCompH S KeyIndResponse)
        pure (kr, (bhE2EMirrorClamped nSpk nOpk σH.1 kq kr, σH.2))
      else pure (.noneResp, σH) := by
  cases kq with
  | revealDhSecrets => exact absurd rfl hne
  | _ =>
      change (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) = _
      dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
      split_ifs <;> simp [bhTargetRdec]

private structure HndlClampedKindInv
    (C : Crypto) (K : MlKem) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (qKiDone qSendDone qStartDone : ℕ) (qSessDone : ℕ → ℕ) (σH : DrvTrackH S ℓ C) : Prop where
  base : HaltedKindSimInvInst (KemBridgeTrackInvLocal C.F K) C K b qStart qs qKiDone qSendDone
    qStartDone qSessDone σH
  bundles_clamped : σH.1.bundles.length ≤ min b.q_total S.N_spk_tot
  opks_clamped : σH.1.opks.length ≤ min b.q_total S.N_opk_tot

private theorem HndlClampedKindInv.drvMirrorBounded
    {C : Crypto} {K : MlKem} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    {qKiDone qSendDone qStartDone : ℕ} {qSessDone : ℕ → ℕ} {σH : DrvTrackH S ℓ C}
    (h : HndlClampedKindInv C K b qStart qs qKiDone qSendDone qStartDone qSessDone σH) :
    DrvMirrorBounded b.q_total
      (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot)
      (min b.q_total S.N_send_tot) b.q_total (min qStart (min b.q_total S.N_send_tot)) σH.1 :=
  ⟨h.base.mirror.prins_le.trans h.base.ki_le, h.bundles_clamped, h.opks_clamped,
   h.base.sends_length_le, h.base.mirror.corrPrins_le.trans h.base.ki_le,
   h.base.insts_length_le, h.base.instMeta_length_le, h.base.mirror.revSpks_le.trans h.base.ki_le,
   h.base.mirror.consumedOpks_le.trans h.base.ki_le⟩

private def isOnlineKiQ_loc : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop
  | .inr (.inl (.inl (.roQuery _))) => False
  | .inr (.inl (.inl _)) => True
  | _ => False

private instance : DecidablePred (@isOnlineKiQ_loc S ℓ) := fun q => by
  rcases q with _ | ((kq | _) | _)
  · exact isFalse id
  · cases kq <;> simp only [isOnlineKiQ_loc] <;> infer_instance
  · exact isFalse id
  · exact isFalse id

private theorem isQueryBoundP_isOnlineKiQ_loc {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    {B_A : TargetCompH S ℓ Bool} (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    B_A.IsQueryBoundP isOnlineKiQ_loc (onlineClampedBudget b).q_total := by
  rcases hB with ⟨_, _, _, hTot, hOn, _, _, _, _⟩
  refine isQueryBoundP_min B_A isOnlineKiQ_loc (hOn.of_imp fun q hq => ?_) (hTot.of_imp fun q hq => ?_)
  · rcases q with _ | ((kq | _) | _) <;> try cases hq
    cases kq <;> simp [isOnlineKiQ_loc, bhClassifyTarget, bhClassifyTargetOnly] at hq ⊢
  · rcases q with _ | ((kq | _) | _) <;> try cases hq
    cases kq <;> simp [isOnlineKiQ_loc, bhClassifyTarget, bhClassifyTargetOnly] at hq ⊢

private theorem atomicKeyIndLiftP_map_loc {α β : Type} (f : α → β) (p : ProbComp α) :
    (e2eKeyIndTargetIface S ℓ Pt).liftP (f <$> p) = f <$> (e2eKeyIndTargetIface S ℓ Pt).liftP p := by
  simp [atomicKeyIndTargetIface_liftP_eq_bhLiftP, bhLiftP]

private theorem eval_query_keyInd_loc {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))}
    (qE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (kq : KeyIndQuery S) (hq : qE.eval ρ = keyIndQenc kq) :
    (Comp.query (O := atomicE2EOps ℓ P C K decT encT) (I := e2eKeyIndTargetIface S ℓ Pt)
      E2EKeyIndTag.keyInd qE).eval ρ =
      keyIndRenc <$> (liftM ((unifSpec + keyIndSpec S).query (.inr kq)) : KiCompH S KeyIndResponse) := by
  dsimp only [Comp.eval, e2eKeyIndTargetIface]; rw [hq, keyIndQdec_keyIndQenc]

private theorem finishStartSpkTracked_bundles_opks_eq_loc
    (initT : SampledSessionKey → SessH) (C : Crypto) (K : MlKem) (bm : Option Bool)
    (σH : BHE2EDrvState S ℓ × List SessH) (sid : SessionId S)
    (kr1 kr2 : KeyIndResponse) (ac : BitVec 256) :
    (bhE2EFinishStartSpkTracked initT C K bm σH sid kr1 kr2 ac).2.1.bundles = σH.1.bundles ∧
      (bhE2EFinishStartSpkTracked initT C K bm σH sid kr1 kr2 ac).2.1.opks = σH.1.opks := by
  dsimp only [bhE2EFinishStartSpkTracked]; unfold bhE2EFinishStartSpk
  rcases bhE2EGuard σH.1 sid with _ | ⟨_, _, _, _⟩
  · exact ⟨rfl, rfl⟩
  · cases kr1 <;> cases kr2 <;> dsimp only <;> try exact ⟨rfl, rfl⟩
    split_ifs <;> exact ⟨rfl, rfl⟩

private theorem stepLocalSmSessionTracked_bundles_opks_eq_loc {τ : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes SampledSessionKey τ)
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List τ) (i : ℕ) (sq : (SmSpecL ℓ).Domain)
    {out : BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List τ)}
    (hout : out ∈ support (bhE2EStepLocalSmSessionTracked T C K qep decT encT σH i sq)) :
    out.2.1.bundles = σH.1.bundles ∧ out.2.1.opks = σH.1.opks := by
  rw [bhE2EStepLocalSmSessionTracked_eq_filter] at hout
  split_ifs at hout
  · simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨rfl, rfl⟩
  · rcases hd : σH.1.insts[i]? with _ | d
    · simp only [hd, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨rfl, rfl⟩
    · rcases him : σH.1.instMeta[i]? with _ | im
      · simp only [hd, him, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨rfl, rfl⟩
      · simp only [hd, him] at hout; split_ifs at hout
        · simp only [support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨rfl, rfl⟩
        · rcases hgs : d.gs with _ | gs
          · simp only [hgs, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨rfl, rfl⟩
          · rcases hflt : bhFilterSmQuery d im sq with _ | q'
            · simp only [hgs, hflt, support_pure, Set.mem_singleton_iff] at hout; subst hout; exact ⟨rfl, rfl⟩
            · simp only [hgs, hflt, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
              rcases hout with ⟨⟨⟨_, _⟩, _⟩, -, rfl⟩; exact ⟨rfl, rfl⟩

end HndlWrapPrivate

private theorem unpack_qb_loc {ι : Type} {spec : OracleSpec ι} {α : Type}
    {Pred : ι → Prop} [DecidablePred Pred] {q : ι} {mx : spec.Range q → OracleComp spec α} {n : ℕ}
    (h : (liftM (OracleSpec.query (spec := spec) q) >>= mx).IsQueryBoundP Pred n) :
    (Pred q → 0 < n ∧ ∀ v, (mx v).IsQueryBoundP Pred (n - 1)) ∧
    (¬ Pred q → ∀ v, (mx v).IsQueryBoundP Pred n) := by
  rw [isQueryBoundP_query_bind_iff] at h
  exact ⟨fun hp => ⟨h.1.resolve_left (fun hnp => hnp hp), fun v => by simpa [hp] using h.2 v⟩,
    fun hnp v => by simpa [hnp] using h.2 v⟩

private theorem comp_eval_bind_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ G} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    (Comp.bind c k).eval ρ = (c.eval ρ >>= fun v => k.eval (.cons v ρ)) := rfl

private theorem comp_eval_caseOpt_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ G} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O Γ (.opt a)) (cN : Comp O I Γ b) (cS : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    (Comp.caseOpt e cN cS).eval ρ =
      match e.eval ρ with | none => cN.eval ρ | some v => cS.eval (.cons v ρ) := rfl

private def nextSessRem_loc (qStart : ℕ) (qSessRem : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  fun k => if k < qStart ∧ i = k then qSessRem k - 1 else qSessRem k

private abbrev hndlKindRefRed {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b0 : QueryBudget) :=
  let T := kemFailSessionTracker (ℓ := ℓ) C.F K
  bhHndlKindRedWithHaltedClamped (S := S) (ℓ := ℓ)
    (min b0.q_total S.N_spk_tot) (min b0.q_total S.N_opk_tot) T.init
    (bhE2EStepLocalSmSessionTracked T C K qep decT encT) P C K

section HndlWrapStepPrivate

variable {Pt : Type} {S : Setup} {ℓ : ℕ}
variable {P : Primitives} {C : Crypto} {K : MlKem} {qep : ℕ}
variable {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem hndlWrapKind_step_ki_eq
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt P C K decT encT (KemBridgeTrackInvLocal C.F K))
    (hP : WellFormedPrimitivesδ P)
    (b0 : QueryBudget) (qStart qInst : ℕ) (qs : ℕ → ℕ)
    {qKiDone qSendDone qStartDone : ℕ} {qSessDone : ℕ → ℕ} {σH : DrvTrackH S ℓ C}
    (hInv : HndlClampedKindInv C K b0 qStart qs qKiDone qSendDone qStartDone qSessDone σH)
    {kq : KeyIndQuery S} (hrev : kq ≠ .revealDhSecrets) :
    let subs := mkKindSubprogramsHaltedClamped smStep b0
    (hndlWrapKindImpl (kindRedHalted subs b0 qStart qInst qep) (.inr (.inl (.inl kq)))).run
        (drvKindHaltedEnc subs σH) =
      Prod.map id (drvKindHaltedEnc subs) <$>
        ((hndlKindRefRed S ℓ P C K qep decT encT b0).impl (.inr (.inl (.inl kq)))).run σH := by
  intro subs
  have hImplL : (hndlWrapKindImpl (kindRedHalted subs b0 qStart qInst qep) (.inr (.inl (.inl kq)))).run
        (drvKindHaltedEnc subs σH) =
      ((kindRedHalted subs b0 qStart qInst qep).handle.eval (.cons (drvKindHaltedEnc subs σH)
        (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil)) >>=
        fun rs => pure ((e2eTargetGameCodec S ℓ Pt).rdec (.inl (.inl kq)) rs.1, rs.2)) := by
    cases kq with | revealDhSecrets => exact absurd rfl hrev | _ => rfl
  rw [hImplL, bhClampedImpl_ki_ne σH hrev]
  dsimp only [kindRedHalted]
  rw [kindHandleHalted_eval_ki]
  let ρ_ki : Env [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
      Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
      drvKindHaltedTy subs, (e2eTargetGameCodec S ℓ Pt).Q] :=
    .cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
      (.cons (drvKindHaltedEnc subs σH) (.cons (.inl (.inl (keyIndQenc kq))) .nil)))
  have hokE : (subs.kiQueryOkE b0 qStart (.fst .v2) .v0).eval ρ_ki =
      (bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
        !bhKiRefusedByInstMeta σH.1.instMeta kq) :=
    kiQueryOkClampedE_eval b0 qStart hP (.fst .v2) .v0 ρ_ki rfl rfl
      (hInv.base.mirror.prins_le.trans hInv.base.ki_le) hInv.base.instMeta_length_le
  dsimp only [ρ_ki] at hokE; rw [hokE]
  cases bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
      !bhKiRefusedByInstMeta σH.1.instMeta kq
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Prod.map, id_eq, map_pure]
    have hdec : (e2eTargetGameCodec S ℓ Pt).rdec (.inl (.inl kq))
        (.inl (.inl (keyIndRenc .noneResp))) = .noneResp := by
      dsimp only [e2eTargetGameCodec, _root_.ReductionDsl.e2eGameCodec]; exact keyIndRdec_keyIndRenc .noneResp
    exact congrArg (fun r => pure (r, drvKindHaltedEnc subs σH)) hdec
  · simp only [↓reduceIte]
    have hq := eval_query_keyInd_loc (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      .v0 ρ_ki kq rfl
    dsimp only [ρ_ki] at hq; rw [hq]
    simp only [bind_map_left, map_bind, bind_assoc, pure_bind]
    refine bind_congr fun kr => ?_
    have hm : (subs.mirrorE (.fst .v3) .v1 .v0).eval (.cons (keyIndRenc kr) ρ_ki) =
        subs.drvEnc (bhE2EMirrorClamped (min b0.q_total S.N_spk_tot)
          (min b0.q_total S.N_opk_tot) σH.1 kq kr) :=
      mirrorClampedE_eval b0 (.fst .v3) .v1 .v0 (.cons (keyIndRenc kr) ρ_ki) σH.1 kq kr rfl rfl rfl
    dsimp only [ρ_ki] at hm
    simp only [hm, Prod.map, id_eq, map_pure]
    rw [keyIndRdec_keyIndRenc]; rfl

private theorem hndlWrapKind_step_startDR_eq
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt P C K decT encT (KemBridgeTrackInvLocal C.F K))
    (b0 : QueryBudget) (qStart qInst : ℕ) (qs : ℕ → ℕ)
    {qKiDone qSendDone qStartDone : ℕ} {qSessDone : ℕ → ℕ} {σH : DrvTrackH S ℓ C}
    (hInv : HndlClampedKindInv C K b0 qStart qs qKiDone qSendDone qStartDone qSessDone σH)
    (sid : SessionId S) :
    let subs := mkKindSubprogramsHaltedClamped smStep b0
    (hndlWrapKindImpl (kindRedHalted subs b0 qStart qInst qep) (.inr (.inl (.inr (.startDR sid))))).run
        (drvKindHaltedEnc subs σH) =
      Prod.map id (drvKindHaltedEnc subs) <$>
        ((hndlKindRefRed S ℓ P C K qep decT encT b0).impl (.inr (.inl (.inr (.startDR sid))))).run σH := by
  intro subs
  let drvEnc := drvKindHaltedEnc subs
  change ((kindRedHalted subs b0 qStart qInst qep).handle.eval (.cons (drvEnc σH)
      (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inr (.startDR sid)))) .nil)) >>=
      fun rs => pure ((e2eTargetGameCodec S ℓ Pt).rdec (.inl (.inr (.startDR sid))) rs.1, rs.2)) =
    Prod.map id drvEnc <$> (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= fun rs => _)
  dsimp only [kindRedHalted]; rw [kindHandleHalted_eval_ctl]
  dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc, kindStartStepHaltedC]
  let ρ_ctl : Env [sidT (ℓ := ℓ) (Pt := Pt) S,
      Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
      drvKindHaltedTy subs, (e2eTargetGameCodec S ℓ Pt).Q] :=
    .cons (sidV sid) (.cons (.inr (sidV sid)) (.cons (drvEnc σH) (.cons (.inl (.inr (sidV sid))) .nil)))
  rw [comp_eval_bind_loc]; simp only [bind_assoc]
  have hRet : (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt)
      (Expr.pair (O := atomicE2EOps ℓ P C K decT encT) .v2 .v0)).eval ρ_ctl =
      pure (drvEnc σH, sidV sid) := rfl
  dsimp only [ρ_ctl] at hRet; rw [hRet, pure_bind, comp_eval_caseOpt_loc]
  let ρ1 : Env (Ty.prod (drvKindHaltedTy subs) (sidT (ℓ := ℓ) (Pt := Pt) S) :: _) :=
    .cons (drvEnc σH, sidV sid) ρ_ctl
  have hprep : (subs.prepStartSpkE b0 qStart (.fst (.fst .v0)) (.snd .v0)).eval ρ1 =
      (bhE2EGuard σH.1 sid).map (fun (_, _, uj) => uj) :=
    prepStartSpkClampedE_eval b0 qStart (.fst (.fst .v0)) (.snd .v0) ρ1 σH.1 sid rfl rfl
      hInv.drvMirrorBounded
  dsimp only [ρ1, ρ_ctl] at hprep; rw [hprep]
  rcases bhE2EGuard σH.1 sid with _ | ⟨_, _, u, j⟩
  · simp [Option.map, Comp.eval, Expr.eval, bhTargetRdec]; rfl
  · dsimp only [Option.map]
    let ρ2 : Env (Ty.prod (FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) :: _) :=
      .cons (u, j) ρ1
    rw [comp_eval_bind_loc]
    have hq1 := eval_query_keyInd_loc (mkAtomicTestSessionE (O := atomicE2EOps ℓ P C K decT encT) (.snd .v1))
      ρ2 (.testSession sid) (by simp [ρ2, ρ1, Expr.eval, Expr.v1])
    dsimp only [ρ2, ρ1, ρ_ctl] at hq1; rw [hq1]
    simp only [bind_map_left, map_bind, bind_assoc]
    refine bind_congr fun ts => ?_
    let ρ3 : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: _) := .cons (keyIndRenc ts) ρ2
    change ((if (krIsDrKeyRespAtomicE .v0).eval ρ3 = true then
      (Comp.bind (Comp.query E2EKeyIndTag.keyInd (mkAtomicRevealSpkSkE .v1))
        (Comp.bind (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt)
            (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
          (subs.finishStartSpkHaltedC b0 qStart (.some (subs.drvBitE (.fst (.fst .v4))))
            (.fst .v4) (.snd .v4) .v2 .v1 .v0))).eval ρ3
    else (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt)
      (Expr.pair (O := atomicE2EOps ℓ P C K decT encT) .none (.fst .v2))).eval ρ3) >>= _) = _
    rw [eval_krIsDrKeyRespAtomicE]
    have hkr_dec : _root_.ReductionDsl.keyIndRdec
        ((Expr.v0 : Expr (atomicE2EOps ℓ P C K decT encT) _ _).eval ρ3) = ts := by
      simp [ρ3, Expr.eval, Expr.v0, keyIndRdec_keyIndRenc]
    rw [hkr_dec]
    cases ts with
    | drKeyResp dk =>
        simp only [↓reduceIte]; rw [comp_eval_bind_loc]
        have hq2 := eval_query_keyInd_loc (mkAtomicRevealSpkSkE (O := atomicE2EOps ℓ P C K decT encT) .v1)
          ρ3 (.revealSpkSk u j) (by simp [ρ3, ρ2, Expr.eval, Expr.v1])
        dsimp only [ρ3, ρ2, ρ1, ρ_ctl] at hq2; rw [hq2]
        simp only [bind_map_left, bind_assoc]
        refine bind_congr fun sk => ?_
        let ρ4 : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: _) := .cons (keyIndRenc sk) ρ3
        have hsmp : (Comp.bind (.sample (I := e2eKeyIndTargetIface S ℓ Pt)
            (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
            (subs.finishStartSpkHaltedC b0 qStart (.some (subs.drvBitE (.fst (.fst .v4))))
              (.fst .v4) (.snd .v4) .v2 .v1 .v0)).eval ρ4 =
            (bhLiftP (G := keyIndSpec S) ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun bv =>
              (subs.finishStartSpkHaltedC b0 qStart (.some (subs.drvBitE (.fst (.fst .v4))))
                (.fst .v4) (.snd .v4) .v2 .v1 .v0).eval (.cons bv ρ4)) := by
          rw [comp_eval_bind_loc]
          dsimp only [Comp.eval, e2eKeyIndTargetIface, _root_.ReductionDsl.atomicBaseSamplers,
            _root_.ReductionDsl.unifSamplers]
          rw [atomicKeyIndTargetIface_liftP_eq_bhLiftP]; rfl
        rw [hsmp]; simp only [bind_assoc]
        refine bind_congr fun bv => ?_
        let ρ5 : Env (BV256 (ℓ := ℓ) (Pt := Pt) :: _) := .cons bv ρ4
        have hbit : (Expr.some (subs.drvBitE (.fst (.fst .v4)))).eval ρ5 = some σH.1.b :=
          congrArg some (subs.drvBitE_eval (.fst (.fst .v4)) ρ5 σH.1 rfl)
        have hfin : (subs.finishStartSpkHaltedC b0 qStart (.some (subs.drvBitE (.fst (.fst .v4))))
            (.fst .v4) (.snd .v4) .v2 .v1 .v0).eval ρ5 =
            pure (let p := bhE2EFinishStartSpkTracked (kemFailSessionTracker (ℓ := ℓ) C.F K).init
                    C K (some σH.1.b) σH sid (.drKeyResp dk) sk bv; (p.1, drvEnc p.2)) := by
          refine (finishStartSpkHaltedClampedC_eval b0 qStart
            (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0 ρ5 σH sid
            (.drKeyResp dk) sk rfl rfl rfl rfl hInv.base.tracks_length_le
            hInv.drvMirrorBounded).trans ?_
          dsimp only [subs, mkKindSubprogramsHaltedClamped, kemFailSessionTracker,
            kemFailCoreTracker, drvEnc, drvKindHaltedEnc, bhE2EFinishStartSpkTracked] at hbit ⊢
          rw [hbit]; rfl
        dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1, ρ_ctl] at hfin
        rw [hfin]; simp [Prod.map, bhTargetRdec]
    | _ => simp [Comp.eval, Expr.eval, bhTargetRdec]; rfl

private theorem hndlWrapKind_step_sm_eq
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt P C K decT encT (KemBridgeTrackInvLocal C.F K))
    (b0 : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {qKiDone qSendDone qStartDone : ℕ} {qSessDone : ℕ → ℕ} {σH : DrvTrackH S ℓ C}
    (hInv : HndlClampedKindInv C K b0 qStart qs qKiDone qSendDone qStartDone qSessDone σH)
    (i : ℕ) (sq : (SmSpecL ℓ).Domain) :
    let subs := mkKindSubprogramsHaltedClamped smStep b0
    (hndlWrapKindImpl (kindRedHalted subs b0 qStart (Finset.sup (Finset.range qStart) qs) qep)
        (.inr (.inr ⟨i, sq⟩))).run (drvKindHaltedEnc subs σH) =
      Prod.map id (drvKindHaltedEnc subs) <$>
        ((hndlKindRefRed S ℓ P C K qep decT encT b0).impl (.inr (.inr ⟨i, sq⟩))).run σH := by
  intro subs
  let qInst := Finset.sup (Finset.range qStart) qs
  let drvEnc := drvKindHaltedEnc subs
  change ((kindRedHalted subs b0 qStart qInst qep).handle.eval (.cons (drvEnc σH)
      (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr ⟨i, sq⟩)) .nil)) >>=
      fun rs => pure ((e2eTargetGameCodec S ℓ Pt).rdec (.inr ⟨i, sq⟩) rs.1, rs.2)) =
    Prod.map id drvEnc <$> (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= fun rs => _)
  dsimp only [kindRedHalted]; rw [kindHandleHalted_eval_sm]
  dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
  let ρ_sm : Env [Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvKindHaltedTy subs,
      (e2eTargetGameCodec S ℓ Pt).Q] :=
    .cons (i, smQenc sq) (.cons (drvEnc σH) (.cons (.inr (i, smQenc sq)) .nil))
  have hHalted := hInv.base.toHaltedSimInv (kemBridgeTrackInvLocal_validSimTrackInv C.F K)
  have hsm := smStep.stepC_eval b0 qStart qInst qep hInv.base.insts_length_le hInv.base.metaAligned
    (hInv.base.mirror.corrPrins_le.trans hInv.base.ki_le)
    (hInv.base.mirror.revSpks_le.trans hInv.base.ki_le)
    (hInv.base.mirror.prins_le.trans hInv.base.ki_le)
    hHalted.sessions hInv.base.epoch_bounded hInv.base.tracks_length_le hHalted.tracks_inv
    .v1 (.fst .v0) (.snd .v0) ρ_sm i sq rfl rfl rfl
  change (((subs.haltedStepLocalSmC b0 qStart qInst qep .v1 (.fst .v0) (.snd .v0)).eval ρ_sm >>=
    fun v => pure ((.inr v.1 : (e2eTargetGameCodec S ℓ Pt).R.denote), v.2)) >>= _) = _
  dsimp only [subs, mkKindSubprogramsHaltedClamped]
  rw [hsm, atomicKeyIndLiftP_map_loc, bind_map_left]
  simp only [atomicKeyIndTargetIface_liftP_eq_bhLiftP, bind_assoc, pure_bind, map_bind, map_pure]
  refine bind_congr fun res => ?_
  have hdec : (e2eTargetGameCodec S ℓ Pt).rdec (.inr ⟨i, sq⟩)
      (.inr (packAtomicSmRespEnc res.1)) = bhTargetRdec (.inr ⟨i, sq⟩) (.inr res.1) := by
    simpa [atomicKindRespEnc] using e2eTargetGameCodec_rdec_atomicKindRespEnc
      (S := S) (ℓ := ℓ) (Pt := Pt) (.inr ⟨i, sq⟩) (.inr res.1)
  dsimp only [Prod.map, id_eq, drvEnc, drvKindHaltedEnc, subs, mkKindSubprogramsHaltedClamped]
  dsimp only [e2eTargetGameCodec, _root_.ReductionDsl.e2eGameCodec] at hdec
  rw [hdec]

end HndlWrapStepPrivate

local macro "bh_cl" : tactic =>
  `(tactic| simp [isOnlineKiQ_loc, isSendQ, isStartQ, isSessQ, bhClassifyTarget, bhClassifyTargetOnly])

/-- Step-1 exact `OracleComp` equivalence parameterized by abstract `smStep` (preventing `whnf`
expansion of the concrete `haltedStepLocalSmGenC` AST). -/
private theorem hndlWrapKindRed_kindRedHalted_eq_clamped {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt P C K decT encT (KemBridgeTrackInvLocal C.F K))
    (hP : WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : TargetCompH S ℓ Bool) (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    let qInst := Finset.sup (Finset.range qStart) qs
    let b0 := onlineClampedBudget b
    let R_orig := kindRedHalted (mkKindSubprogramsHaltedClamped smStep b0) b0 qStart qInst qep
    hndlWrapKindRed R_orig B_A = (hndlKindRefRed S ℓ P C K qep decT encT b0).eval (fun _ => B_A) () := by
  intro qInst b0 R_orig
  set nSpk := min b0.q_total S.N_spk_tot
  set nOpk := min b0.q_total S.N_opk_tot
  let T := kemFailSessionTracker (ℓ := ℓ) C.F K
  let subs := mkKindSubprogramsHaltedClamped smStep b0
  let drvEnc := drvKindHaltedEnc subs
  let R_ref := hndlKindRefRed S ℓ P C K qep decT encT b0
  let Inv := HndlClampedKindInv (S := S) (ℓ := ℓ) C K b0 qStart qs
  have hSim : ∀ {α : Type} (oa : TargetCompH S ℓ α)
      (qKiDone qKiRem qSendDone qSendRem qStartDone qStartRem : ℕ)
      (qSessDone qSessRem : ℕ → ℕ) (σH : DrvTrackH S ℓ C),
      oa.IsQueryBoundP isOnlineKiQ_loc qKiRem → oa.IsQueryBoundP isSendQ qSendRem →
      oa.IsQueryBoundP isStartQ qStartRem →
      (∀ k < qStart, oa.IsQueryBoundP (isSessQ k) (qSessRem k)) →
      qKiDone + qKiRem ≤ b0.q_total → qSendDone + qSendRem ≤ S.N_send_tot →
      qStartDone + qStartRem ≤ min qStart S.N_send_tot →
      (∀ k < qStart, qSessDone k + qSessRem k ≤ qs k) →
      Inv qKiDone qSendDone qStartDone qSessDone σH →
      ((simulateQ (hndlWrapKindImpl R_orig) oa).run (drvEnc σH) =
        Prod.map id drvEnc <$> (simulateQ R_ref.impl oa).run σH) ∧
      ∀ p ∈ support ((simulateQ R_ref.impl oa).run σH),
        ∃ qKi' qSend' qSt' qSess', Inv qKi' qSend' qSt' qSess' p.2 := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
        intro qKiDone _ qSendDone _ qStartDone _ qSessDone _ _ _ _ _ _ _ _ _ _ hInv
        refine ⟨by simp, fun p hp => ?_⟩
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
        subst hp; exact ⟨qKiDone, qSendDone, qStartDone, qSessDone, hInv⟩
    | query_bind q mx ih =>
        intro qKiDone qKiRem qSendDone qSendRem qStartDone qStartRem qSessDone qSessRem σH
          hOnB hSendB hStartB hSessB hqKi hqSend hqSt hqSess hInv
        have hOn := unpack_qb_loc hOnB; have hSend := unpack_qb_loc hSendB
        have hStart := unpack_qb_loc hStartB; have hSess' := fun k hk => unpack_qb_loc (hSessB k hk)
        have hBindStep : ∀ {β : Type} {m : KiCompH S β}
            {f1 : β → KiCompH S (α × (drvKindHaltedTy subs).denote)}
            {f2 : β → KiCompH S (α × DrvTrackH S ℓ C)},
            (∀ x ∈ support m, (f1 x = Prod.map id drvEnc <$> f2 x) ∧
              ∀ p ∈ support (f2 x), ∃ qKi' qSend' qSt' qSess', Inv qKi' qSend' qSt' qSess' p.2) →
            ((m >>= f1) = (m >>= fun x => Prod.map id drvEnc <$> f2 x)) ∧
              ∀ p ∈ support (m >>= f2), ∃ qKi' qSend' qSt' qSess', Inv qKi' qSend' qSt' qSess' p.2 := fun h =>
          ⟨bind_congr_of_forall_mem_support _ fun x hx => (h x hx).1, fun p hp => by
            simp only [mem_support_bind_iff] at hp; rcases hp with ⟨x, hx, hpx⟩; exact (h x hx).2 p hpx⟩
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
        rcases q with u | ((kq | ctl) | ⟨i, sq⟩)
        · have hL : (hndlWrapKindImpl R_orig (.inl u)).run (drvEnc σH) =
              (bhFwdU u >>= fun v => pure (v, drvEnc σH)) := rfl
          have hR : (R_ref.impl (.inl u)).run σH = (bhFwdU u >>= fun v => pure (v, σH)) := rfl
          rw [hL, hR]; simp only [bind_assoc, pure_bind, map_bind]
          exact hBindStep fun v _ => ih v qKiDone qKiRem qSendDone qSendRem qStartDone qStartRem
            qSessDone qSessRem σH (hOn.2 (by bh_cl) v) (hSend.2 (by bh_cl) v)
            (hStart.2 (by bh_cl) v) (fun k hk => (hSess' k hk).2 (by bh_cl) v)
            hqKi hqSend hqSt hqSess hInv
        · have hSt0 := fun v => hStart.2 (by bh_cl) v
          have hSs0 := fun v k hk => (hSess' k hk).2 (by bh_cl) v
          by_cases hrev : kq = .revealDhSecrets
          · subst hrev
            have hOn1 := hOn.1 (by bh_cl)
            have hL : (hndlWrapKindImpl R_orig (.inr (.inl (.inl .revealDhSecrets)))).run (drvEnc σH) =
                ((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                  KiCompH S KeyIndResponse) >>= fun kr => pure (kr, drvEnc σH)) := rfl
            rw [hL, bhClampedImpl_revealDhSecrets σH]; simp only [bind_assoc, pure_bind, map_bind]
            have hBase := HaltedKindSimInvInst.kiSkip_preserves hInv.base .revealDhSecrets
              (by have := hOn1.1; omega) hInv.base.send_le
            have hInvNext : Inv (qKiDone + 1) qSendDone qStartDone qSessDone σH :=
              ⟨by simpa [nextSendDone, isSendKiQuery] using hBase,
                hInv.bundles_clamped, hInv.opks_clamped⟩
            exact hBindStep fun kr _ => ih kr (qKiDone + 1) (qKiRem - 1) qSendDone qSendRem
              qStartDone qStartRem qSessDone qSessRem σH (hOn1.2 kr) (hSend.2 (by bh_cl) kr)
              (hSt0 kr) (hSs0 kr) (by have := hOn1.1; omega) hqSend hqSt hqSess hInvNext
          · rw [hndlWrapKind_step_ki_eq smStep hP b0 qStart qInst qs hInv hrev, bind_map_left, map_bind]
            by_cases hro : ∃ sec, kq = .roQuery sec
            · rcases hro with ⟨sec, rfl⟩
              refine hBindStep fun rs hrs => ih rs.1 qKiDone qKiRem qSendDone qSendRem
                qStartDone qStartRem qSessDone qSessRem rs.2
                (hOn.2 (by bh_cl) rs.1) (hSend.2 (by bh_cl) rs.1)
                (hSt0 rs.1) (hSs0 rs.1) hqKi hqSend hqSt hqSess ?_
              rw [bhClampedImpl_ki_ne σH hrev] at hrs
              split_ifs at hrs
              · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrs
                rcases hrs with ⟨kr, -, rfl⟩
                have hMirRo : bhE2EMirrorClamped nSpk nOpk σH.1 (.roQuery sec) kr = σH.1 :=
                  (bhE2EMirrorClamped_eq_of_lt σH.1 (.roQuery sec) kr
                    (fun h _ => nomatch h) (fun h _ => nomatch h)).trans (by cases kr <;> rfl)
                dsimp only; rw [hMirRo]; exact hInv
              · simp only [support_pure, Set.mem_singleton_iff] at hrs; subst hrs; exact hInv
            · have hNotRo : isOnlineKiQ_loc (S := S) (ℓ := ℓ) (.inr (.inl (.inl kq))) := by
                cases kq with | roQuery sec => exact absurd ⟨sec, rfl⟩ hro | _ => trivial
              have hOn1 := hOn.1 hNotRo
              have hSendNextLe : nextSendDone qSendDone kq ≤ S.N_send_tot := by
                dsimp only [nextSendDone]; split_ifs with hsk
                · have := (hSend.1 ((isSendQ_inl_inl kq).mpr hsk)).1; omega
                · exact hInv.base.send_le
              have hC : ∀ rs ∈ support ((R_ref.impl (.inr (.inl (.inl kq)))).run σH),
                  Inv (qKiDone + 1) (nextSendDone qSendDone kq) qStartDone qSessDone rs.2 := by
                intro rs hrs; rw [bhClampedImpl_ki_ne σH hrev] at hrs
                split_ifs at hrs
                · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrs
                  rcases hrs with ⟨kr, -, rfl⟩
                  have hUnclamped := (HaltedKindSimInvInst.kiMirror_preserves
                    (σ := σH.1) (tracks := σH.2) hInv.base kq kr σH.1.st
                    (by have := hOn1.1; omega) hSendNextLe (hInv.base.kiReach.mono (Nat.le_succ _))).1
                  have hMirClamp2 := drvMirrorBounded_bhE2EMirrorClamped
                    (nP' := b0.q_total + 1) (nSend' := min b0.q_total S.N_send_tot + 1)
                    (nC' := b0.q_total + 1) hInv.drvMirrorBounded kq kr
                    (fun _ => le_rfl) (fun _ => le_rfl) (Nat.le_succ _) (Nat.le_succ _) le_rfl
                  refine ⟨{ hUnclamped with
                    subsetSends := hUnclamped.subsetSends.of_sids_sends_eq rfl rfl
                    mirror := ⟨hUnclamped.mirror.prins_le, ?_, ?_, hUnclamped.mirror.sends_le,
                      hUnclamped.mirror.corrPrins_le, hUnclamped.mirror.insts_le,
                      hUnclamped.mirror.instMeta_le, hUnclamped.mirror.revSpks_le,
                      hUnclamped.mirror.consumedOpks_le⟩ }, hMirClamp2.bundles_le, hMirClamp2.opks_le⟩
                  · dsimp only [bhE2EMirrorClamped]; split_ifs
                    · exact hUnclamped.mirror.bundles_le
                    · exact hInv.base.mirror.bundles_le.trans (Nat.le_succ _)
                  · dsimp only [bhE2EMirrorClamped]; split_ifs
                    · exact hUnclamped.mirror.opks_le
                    · exact hInv.base.mirror.opks_le.trans (Nat.le_succ _)
                · simp only [support_pure, Set.mem_singleton_iff] at hrs; subst hrs
                  exact ⟨HaltedKindSimInvInst.kiSkip_preserves hInv.base kq
                    (by have := hOn1.1; omega) hSendNextLe, hInv.bundles_clamped, hInv.opks_clamped⟩
              refine hBindStep fun rs hrs => ?_
              by_cases hsk : isSendKiQuery kq = true
              · have hSend1 := hSend.1 ((isSendQ_inl_inl kq).mpr hsk)
                have hInv' := hC rs hrs; simp only [nextSendDone, hsk, ↓reduceIte] at hInv'
                exact ih rs.1 (qKiDone + 1) (qKiRem - 1) (qSendDone + 1) (qSendRem - 1)
                  qStartDone qStartRem qSessDone qSessRem rs.2
                  (hOn1.2 rs.1) (hSend1.2 rs.1) (hSt0 rs.1) (hSs0 rs.1)
                  (by have := hOn1.1; omega) (by have := hSend1.1; omega) hqSt hqSess hInv'
              · have hSend0 := hSend.2 (mt (isSendQ_inl_inl kq).mp hsk) rs.1
                have hInv' := hC rs hrs; simp only [nextSendDone, hsk] at hInv'
                exact ih rs.1 (qKiDone + 1) (qKiRem - 1) qSendDone qSendRem
                  qStartDone qStartRem qSessDone qSessRem rs.2
                  (hOn1.2 rs.1) hSend0 (hSt0 rs.1) (hSs0 rs.1)
                  (by have := hOn1.1; omega) hqSend hqSt hqSess hInv'
        · cases ctl with
          | startDR sid =>
              have hSt1 := hStart.1 (by bh_cl)
              rw [hndlWrapKind_step_startDR_eq smStep b0 qStart qInst qs hInv sid, bind_map_left, map_bind]
              have hSkipSt : Inv qKiDone qSendDone (qStartDone + 1) qSessDone σH :=
                ⟨{ hInv.base with
                  start_le := by have := hSt1.1; omega
                  insts_le_start := hInv.base.insts_le_start.trans (Nat.le_succ _)
                  mirror := hInv.base.mirror.mono le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.le_succ _) },
                  hInv.bundles_clamped, hInv.opks_clamped⟩
              refine hBindStep fun rs hrs => ih rs.1 qKiDone qKiRem qSendDone qSendRem
                (qStartDone + 1) (qStartRem - 1) qSessDone qSessRem rs.2
                (hOn.2 (by bh_cl) rs.1) (hSend.2 (by bh_cl) rs.1) (hSt1.2 rs.1)
                (fun k hk => (hSess' k hk).2 (by bh_cl) rs.1)
                hqKi hqSend (by have := hSt1.1; omega) hqSess ?_
              change rs ∈ support (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) at hrs
              dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc] at hrs
              rcases hguard : (bhE2EGuard σH.1 sid).map (fun (_, _, uj) => uj) with _ | ⟨u, j⟩
              · rw [hguard] at hrs; simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hrs
                subst hrs; exact hSkipSt
              · rw [hguard] at hrs; simp only [bind_assoc, mem_support_bind_iff] at hrs
                rcases hrs with ⟨ts, -, x, hx, hrsEq⟩
                simp only [support_pure, Set.mem_singleton_iff] at hrsEq; subst hrsEq
                cases ts with
                | drKeyResp dk =>
                    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
                    rcases hx with ⟨sk, -, bv, -, rfl⟩
                    have hFinBase := (HaltedKindSimInvInst.finishStartSpkTracked_preserves
                      (kemBridgeTrackInvLocal_validSimTrackInv C.F K) C K (some σH.1.b)
                      (σ₀ := σH.1) (tracks := σH.2) hInv.base (by have := hSt1.1; omega)
                      sid (.drKeyResp dk) sk bv).1
                    obtain ⟨hbEq, hoEq⟩ := finishStartSpkTracked_bundles_opks_eq_loc T.init C K
                      (some σH.1.b) σH sid (.drKeyResp dk) sk bv
                    exact ⟨hFinBase, hbEq ▸ hInv.bundles_clamped, hoEq ▸ hInv.opks_clamped⟩
                | _ => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hSkipSt
        · rw [hndlWrapKind_step_sm_eq smStep b0 qStart qs hInv i sq, bind_map_left, map_bind]
          have hNextLe : ∀ (hi : i < qStart), qSessDone i + 1 ≤ qs i := fun hi => by
            have hpos := ((hSess' i hi).1 (by bh_cl)).1; have := hqSess i hi; omega
          refine hBindStep fun rs hrs => ?_
          have hC : Inv qKiDone qSendDone qStartDone (nextSessDone qStart qSessDone i) rs.2 := by
            change rs ∈ support (bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) at hrs
            dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc] at hrs
            simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrs
            rcases hrs with ⟨⟨sr, σH'⟩, h1, rfl⟩
            have hsm := mem_support_of_bhLiftP _ h1
            have hSmBase := (HaltedKindSimInvInst.stepLocalSmSessionTracked_preserves
              (kemBridgeTrackInvLocal_validSimTrackInv C.F K) C K qep decT encT hInv.base
              i hNextLe sq hsm).1
            obtain ⟨hbEq, hoEq⟩ := stepLocalSmSessionTracked_bundles_opks_eq_loc T C K qep decT encT σH i sq hsm
            exact ⟨hSmBase, hbEq ▸ hInv.bundles_clamped, hoEq ▸ hInv.opks_clamped⟩
          have hcSess : ∀ k < qStart,
              (mx rs.1).IsQueryBoundP (isSessQ k) (nextSessRem_loc qStart qSessRem i k) := by
            intro k hk; dsimp only [nextSessRem_loc]; split_ifs with hki
            · rcases hki with ⟨_, rfl⟩; exact ((hSess' i hk).1 (by bh_cl)).2 rs.1
            · have hne : i ≠ k := fun h => hki ⟨hk, h⟩
              exact (hSess' k hk).2 (by simp [isSessQ, bhClassifyTarget, bhClassifyTargetOnly, hne]) rs.1
          have hqSess' : ∀ k < qStart,
              nextSessDone qStart qSessDone i k + nextSessRem_loc qStart qSessRem i k ≤ qs k := by
            intro k hk; by_cases hki : k = i
            · subst hki; simp only [nextSessDone, nextSessRem_loc, hk, and_self, ↓reduceIte]
              have := ((hSess' k hk).1 (by bh_cl)).1; have := hqSess k hk; omega
            · have hki' : i ≠ k := Ne.symm hki
              simp only [nextSessDone, nextSessRem_loc, hki, hki', and_false, ↓reduceIte]
              exact hqSess k hk
          exact ih rs.1 qKiDone qKiRem qSendDone qSendRem qStartDone qStartRem
            (nextSessDone qStart qSessDone i) (nextSessRem_loc qStart qSessRem i) rs.2
            (hOn.2 (by bh_cl) rs.1) (hSend.2 (by bh_cl) rs.1) (hStart.2 (by bh_cl) rs.1)
            hcSess hqKi hqSend hqSt hqSess' hC
  have hInitEq : R_orig.init.eval (.cons () .nil) = Prod.map id drvEnc <$> R_ref.init () := by
    dsimp only [R_orig, kindRedHalted, R_ref, hndlKindRefRed, bhHndlKindRedWithHaltedClamped,
      Comp.eval, subs, mkKindSubprogramsHaltedClamped]
    rw [initKindC_eval, atomicKeyIndLiftP_map_loc, bind_map_left]
    dsimp only [atomicKeyIndTargetIface_liftP_eq_bhLiftP, bhLiftP]
    simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; rfl
  unfold hndlWrapKindRed BhShallowRed.eval
  rw [hInitEq, bind_map_left]
  have hOn0 := isQueryBoundP_isOnlineKiQ_loc hB
  rcases hB with ⟨_, hSend0, _, _, _, hStSend0, hStQ0, _, hSess0⟩
  have hStMin0 := isQueryBoundP_min B_A isStartQ hStQ0 hStSend0
  refine bind_congr_of_forall_mem_support _ fun ⟨_, σ0⟩ hσ0 => ?_
  dsimp only [Prod.map, id_eq]
  have hInv0 : Inv 0 0 0 (fun _ => 0) σ0 := by
    dsimp only [R_ref, hndlKindRefRed, bhHndlKindRedWithHaltedClamped] at hσ0
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, true_and] at hσ0
    rcases hσ0 with ⟨drvH, hdrvH, rfl⟩
    have hdrvP := mem_support_of_bhLiftP _ hdrvH
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hdrvP
    rcases hdrvP with ⟨secb, -, rfl⟩
    exact ⟨HaltedKindSimInvInst.empty _ C K b0 qStart qs secb, Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨hSimEq, hSimInv⟩ := hSim B_A 0 b0.q_total 0 S.N_send_tot 0 (min qStart S.N_send_tot)
    (fun _ => 0) qs σ0 hOn0 hSend0 hStMin0 hSess0 (by omega) (by omega) (by omega)
    (fun _ _ => by omega) hInv0
  rw [hSimEq, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun ⟨b_out, σ_out⟩ hout => ?_
  rcases hSimInv (b_out, σ_out) hout with ⟨_, _, _, _, hInvOut⟩
  dsimp only [Prod.map, id_eq, R_ref, hndlKindRefRed, bhHndlKindRedWithHaltedClamped, R_orig,
    kindRedHalted, Comp.eval, subs, mkKindSubprogramsHaltedClamped]
  let ρ_f : Env [drvKindHaltedTy subs, .bool] := .cons (drvEnc σ_out) (.cons b_out .nil)
  exact congrArg pure (finishKindClampedE_eval b0 qStart (.fst .v0) .v1 ρ_f rfl
    hInvOut.base.insts_length_le)

/-- Step-1 exact `OracleComp` equivalence between `hndlWrapKindRed (redsHalted ...).kindRed B_A`
and `(bhHndlKindRedWithHaltedClamped ...).eval (fun _ => B_A) ()`. -/
private theorem hndlWrapKindRed_redsHalted_eq_clamped {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : TargetCompH S ℓ Bool) (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    hndlWrapKindRed R_orig B_A =
      (hndlKindRefRed S ℓ P C K qep decT encT (onlineClampedBudget b)).eval (fun _ => B_A) () := by
  let ops := haltedDrStepOps (Pt := Pt) ℓ P C K decT encT
  let I := e2eKeyIndTargetIface S ℓ Pt
  exact hndlWrapKindRed_kindRedHalted_eq_clamped S ℓ P C K qep decT encT
    { stepC := fun b' qSt qI qep' {_} σHE idxE sqE =>
        haltedStepLocalSmGenC ops I rfl b' qSt qI qep' σHE idxE sqE
      stepCost := haltedStepLocalSmCost ℓ
      stepSize := haltedStepLocalSmSize
      stepC_cost := fun b' qSt qI qep' {_} σHE idxE sqE =>
        haltedStepLocalSmGenC_cost ops I rfl b' qSt qI qep' σHE idxE sqE
      stepC_size := fun b' qSt qI qep' {_} σHE idxE sqE =>
        haltedStepLocalSmGenC_size ops I rfl b' qSt qI qep' σHE idxE sqE
      stepC_queries := fun b' qSt qI qep' {_} σHE idxE sqE w =>
        haltedStepLocalSmGenC_queries ops I rfl b' qSt qI qep' σHE idxE sqE w
      stepCost_bound := haltedStepLocalSmCost_le ℓ
      stepSize_bound := haltedStepLocalSmSize_le S ℓ
      stepC_eval := fun b' qSt qI qep' {_} hInstLen hMeta hCorr hRev hPrin hSess hEp
          hTrLen hTrInv {_} σHE idxE sqE ρ i sq hσH hidx hsq =>
        haltedStepLocalSmGenC_eval ops I rfl b' qSt qI qep' σHE idxE sqE ρ _ i sq
          hσH hidx hsq hInstLen hMeta hCorr hRev hPrin hSess hEp hTrLen
          (fun st hst => ⟨(hTrInv st hst).1, (hTrInv st hst).2, (hTrInv st hst).3, (hTrInv st hst).4⟩) }
    hP b qStart qs B_A hB

private def StMonoH {S : Setup} (st₀ st : KeyIndState S) : Prop :=
  st₀.spkBundles.length ≤ st.spkBundles.length ∧ st₀.opkEntries.length ≤ st.opkEntries.length

private theorem stMono_pure {S : Setup} {α : Type} (a : α) {st₀ st : KeyIndState S} (h : StMonoH st₀ st) :
    ∀ out ∈ support ((pure a : KiStateT S α).run st), StMonoH st₀ out.2 :=
  fun _ ho => by obtain rfl := stateT_pure_mem_loc ho; exact h

private theorem stMono_bind {S : Setup} {α β : Type}
    (m : KiStateT S α) (f : α → KiStateT S β)
    {st₀ st : KeyIndState S} (hm : ∀ p ∈ support (m.run st), StMonoH st₀ p.2)
    (hf : ∀ a st1, StMonoH st₀ st1 → ∀ out ∈ support ((f a).run st1), StMonoH st₀ out.2) :
    ∀ out ∈ support ((m >>= f).run st), StMonoH st₀ out.2 := fun out hout => by
  obtain ⟨p, hp, hout⟩ := stateT_bind_mem_loc hout; exact hf p.1 p.2 (hm p hp) out hout

private theorem stMono_lift {S : Setup} {α : Type} (x : ProbComp α) {st₀ st : KeyIndState S} (h : StMonoH st₀ st) :
    ∀ out ∈ support ((liftM x : KiStateT S α).run st), StMonoH st₀ out.2 := fun _ ho => by
  obtain ⟨_, rfl⟩ := stateT_monadLift_mem_loc ho; exact h

private theorem stMono_getOf {S : Setup} {α : Type}
    (f : KeyIndState S → KiStateT S α) {st₀ st : KeyIndState S}
    (hf : ∀ out ∈ support ((f st).run st), StMonoH st₀ out.2) :
    ∀ out ∈ support ((MonadStateOf.get >>= f).run st), StMonoH st₀ out.2 := by
  simpa [StateT.run_bind, StateT.run_get, pure_bind] using hf

private theorem stMono_set {S : Setup} {st₀ st st' : KeyIndState S} (h : StMonoH st₀ st') :
    ∀ out ∈ support ((MonadStateOf.set st' : KiStateT S PUnit).run st),
      StMonoH st₀ out.2 := fun _ ho => by
  change _ ∈ support (pure (PUnit.unit, st')) at ho
  simp only [support_pure, Set.mem_singleton_iff] at ho; subst ho; exact h

private theorem pqxdh1KeyHndl_stMono {S : Setup} (P : Primitives) (kq : KeyIndQuery S)
    (st : KeyIndState S) :
    ∀ out ∈ support ((pqxdhKeyIndImpl1KeyHndl S P kq).run st), StMonoH st out.2 := by
  have h0 : StMonoH st st := ⟨le_rfl, le_rfl⟩
  have hSetPure : ∀ {st1 st' : KeyIndState S} {a : KeyIndResponse}, StMonoH st st' →
      ∀ out ∈ support (((MonadStateOf.set st' : StateT (KeyIndState S) ProbComp PUnit) >>=
        fun _ => pure a).run st1), StMonoH st out.2 :=
    fun h => stMono_bind _ _ (stMono_set h) fun _ _ h' => stMono_pure _ h'
  have hRec : ∀ {st1 : KeyIndState S} (r : KeyIndRespEntry S), StMonoH st st1 →
      ∀ out ∈ support ((recordKeyIndResp S P r).run st1), StMonoH st out.2 := by
    intro st1 r h1 out ho
    unfold recordKeyIndResp at ho; simp only [StateT.run_bind, StateT.run_get, pure_bind] at ho
    rcases hpart : st1.sessions.find? _ with _ | _ <;> rw [hpart] at ho
    · obtain ⟨_, _, ho⟩ := stateT_lift_bind_mem_loc ho
      simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at ho; subst ho; exact h1
    · simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at ho; subst ho; exact h1
  have hInit : ∀ {sid : SessionId S} {u : Fin S.N_id} {bundle : PreKeyBundleInput},
      ∀ out ∈ support ((runKeyIndInitiate false S P sid u bundle).run st), StMonoH st out.2 := by
    intro sid u bundle
    dsimp only [runKeyIndInitiate]; refine stMono_getOf _ ?_
    by_cases hc1 : (st.sessions.any fun e => e.sid == sid) = true
    · simp only [hc1, ↓reduceIte]; exact stMono_pure _ h0
    simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    split; swap; · exact stMono_pure _ h0
    by_cases hc2 : (!koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle) = true
    · simp only [hc2, ↓reduceIte]; exact stMono_pure _ h0
    simp only [hc2, Bool.false_eq_true, ↓reduceIte]
    refine stMono_bind _ _ (stMono_lift _ h0) fun _ _ h1 => stMono_bind _ _ (stMono_lift _ h1) fun _ _ h2 => ?_
    split; · exact stMono_pure _ h2
    split; swap; · exact stMono_pure _ h2
    refine stMono_bind _ _ (stMono_lift _ h2) fun _ _ h3 => ?_
    split <;>
      exact stMono_bind _ _ (by first | exact stMono_pure _ h3 | exact stMono_lift _ h3) fun _ _ _ =>
        stMono_bind _ _ (stMono_set h0) fun _ _ h4 => by split <;> exact stMono_pure _ h4
  cases kq
  all_goals
    dsimp only [pqxdhKeyIndImpl1KeyHndl, pqxdhKeyIndImpl1KeyReal, pqxdhKeyIndImpl]
    refine stMono_getOf _ ?_
  case revealDhSecrets => simp only [Bool.false_eq_true, ↓reduceIte]; exact stMono_pure _ h0
  case initPrin =>
    split_ifs; · exact stMono_pure _ h0
    exact stMono_bind _ _ (stMono_lift _ h0) fun _ _ _ => hSetPure h0
  case roQuery => exact stMono_bind _ _ (stMono_lift _ h0) fun _ _ _ => hSetPure h0
  case corruptIK =>
    split
    · exact stMono_pure _ h0
    · exact hSetPure h0
  case genSPK =>
    split_ifs; · exact stMono_pure _ h0
    split; swap; · exact stMono_pure _ h0
    exact stMono_bind _ _ (stMono_lift _ h0) fun _ _ h => stMono_bind _ _ (stMono_lift _ h) fun _ _ h =>
      stMono_bind _ _ (stMono_lift _ h) fun _ _ h => stMono_bind _ _ (stMono_lift _ h) fun _ _ _ =>
        hSetPure ⟨Nat.le_succ _, le_rfl⟩
  case genOPK =>
    split_ifs; · exact stMono_pure _ h0
    exact stMono_bind _ _ (stMono_lift _ h0) fun _ _ _ => hSetPure ⟨le_rfl, Nat.le_succ _⟩
  case initiateOPK | initiateNoOPK =>
    split_ifs; · exact stMono_pure _ h0
    exact hInit
  case acceptOPK =>
    split_ifs; · exact stMono_pure _ h0
    · exact stMono_pure _ h0
    · exact stMono_pure _ h0
    split; swap; · exact stMono_pure _ h0
    split; swap; · exact stMono_pure _ h0
    split; swap; · exact stMono_pure _ h0
    split_ifs; · exact stMono_pure _ h0
    split; swap; · exact stMono_pure _ h0
    split; swap; · exact stMono_pure _ h0
    exact stMono_bind _ _ (stMono_lift _ h0) fun _ _ _ =>
      stMono_bind _ _ (stMono_set ⟨le_rfl, by simp⟩) fun _ _ h2 =>
        stMono_bind _ _ (hRec _ h2) fun _ _ h3 => by split <;> exact stMono_pure _ h3
  case acceptNoOPK =>
    split_ifs; · exact stMono_pure _ h0
    · exact stMono_pure _ h0
    · exact stMono_pure _ h0
    split; swap; · exact stMono_pure _ h0
    split; swap; · exact stMono_pure _ h0
    split; swap; · exact stMono_pure _ h0
    split; swap; · exact stMono_pure _ h0
    exact stMono_bind _ _ (stMono_lift _ h0) fun _ _ _ =>
      stMono_bind _ _ (stMono_set h0) fun _ _ h2 =>
        stMono_bind _ _ (hRec _ h2) fun _ _ h3 => by split <;> exact stMono_pure _ h3
  case testSession sid =>
    by_cases hc : (!isKeyIndSessionTestable st sid) = true
    · simp only [hc, ↓reduceIte]; exact stMono_pure _ h0
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    split; · exact hSetPure h0
    split; · exact stMono_pure _ h0
    exact hSetPure h0
  case revealSessionKey =>
    split
    · split_ifs
      · exact stMono_pure _ h0
      · exact hSetPure h0
    · split
      · exact stMono_pure _ h0
      · split_ifs
        · exact stMono_pure _ h0
        · exact hSetPure h0
  case revealSpkSk =>
    split; · exact stMono_pure _ h0
    exact hSetPure ⟨by simp, le_rfl⟩
  case registerKey =>
    split; · exact stMono_pure _ h0
    exact hSetPure h0

private theorem pqxdh1KeyHndl_preserves_setupBounded {S : Setup} {P : Primitives}
    (kq : KeyIndQuery S) {st : KeyIndState S} (h : KeyIndSetupBounded S st)
    {out : KeyIndResponse × KeyIndState S}
    (hout : out ∈ support ((pqxdhKeyIndImpl1KeyHndl S P kq).run st)) :
    KeyIndSetupBounded S out.2 := by
  cases kq with
  | revealDhSecrets =>
      unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl at hout
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, Bool.false_eq_true,
        ↓reduceIte, support_pure, Set.mem_singleton_iff] at hout
      subst hout; exact h
  | _ => exact (pqxdhKeyIndImpl1KeyReal_preserves_setupBounded (P := P) _ h hout).1

private theorem pqxdh1KeyHndl_genSPK_succ {S : Setup} (P : Primitives)
    (u : Fin S.N_id) (j : Fin S.N_recv) (st : KeyIndState S)
    {out : KeyIndResponse × KeyIndState S}
    (hmem : out ∈ support ((pqxdhKeyIndImpl1KeyHndl S P (.genSPK u j)).run st))
    (hresp : out.1 matches .bundleResp ..) :
    out.2.spkBundles.length = st.spkBundles.length + 1 := by
  unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hmem; dsimp only at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  split_ifs at hmem; · obtain rfl := stateT_pure_mem_loc hmem; nomatch hresp
  rcases hp : st.principals.find? _ with _ | ⟨_, _⟩
  · rw [hp] at hmem; obtain rfl := stateT_pure_mem_loc hmem; nomatch hresp
  rw [hp] at hmem; dsimp only at hmem
  obtain ⟨_, _, hmem⟩ := stateT_lift_bind_mem_loc hmem
  obtain ⟨_, _, hmem⟩ := stateT_lift_bind_mem_loc hmem
  obtain ⟨_, _, hmem⟩ := stateT_lift_bind_mem_loc hmem
  obtain ⟨_, _, hmem⟩ := stateT_lift_bind_mem_loc hmem
  obtain rfl := stateT_set_pure_mem_loc hmem; simp

private theorem pqxdh1KeyHndl_genOPK_succ {S : Setup} (P : Primitives)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (st : KeyIndState S)
    {out : KeyIndResponse × KeyIndState S}
    (hmem : out ∈ support ((pqxdhKeyIndImpl1KeyHndl S P (.genOPK u j o)).run st))
    (hresp : out.1 matches .pkResp ..) :
    out.2.opkEntries.length = st.opkEntries.length + 1 := by
  unfold pqxdhKeyIndImpl1KeyHndl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl at hmem; dsimp only at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  split_ifs at hmem; · obtain rfl := stateT_pure_mem_loc hmem; nomatch hresp
  obtain ⟨_, _, hmem⟩ := stateT_lift_bind_mem_loc hmem
  obtain rfl := stateT_set_pure_mem_loc hmem; simp

private theorem simulateQ_kiHndl_bhFwdU {S : Setup} {P : Primitives}
    (n : unifSpec.Domain) (kiSt : KeyIndState S) :
    (simulateQ (KiHndlImpl S P) (bhFwdU (G := keyIndSpec S) n)).run kiSt =
      (fun u => (u, kiSt)) <$> ($ᵗ Fin (n + 1) : ProbComp (Fin (n + 1))) := by
  dsimp only [bhFwdU]; rw [map_eq_bind_pure_comp]; rfl

private theorem simulateQ_kiHndl_bhLiftP {S : Setup} {P : Primitives} {α : Type}
    (p : ProbComp α) (kiSt : KeyIndState S) :
    (simulateQ (KiHndlImpl S P) (bhLiftP (G := keyIndSpec S) p)).run kiSt =
      (fun a => (a, kiSt)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp [bhLiftP, simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
      have h1 : bhLiftP (G := keyIndSpec S) (liftM (OracleSpec.query q) >>= mx) =
          (bhFwdU q >>= fun u => bhLiftP (mx u)) := by simp [bhLiftP, simulateQ_bind]
      rw [h1]; simp only [simulateQ_bind, StateT.run_bind]
      rw [simulateQ_kiHndl_bhFwdU q kiSt, bind_map_left, map_bind]
      exact bind_congr ih

private theorem hndlMirrorClamped_step_ok {S : Setup} {ℓ : ℕ} {P : Primitives} {b0 : QueryBudget}
    {qKiDone qKiRem : ℕ} (hqKi : qKiDone + qKiRem ≤ b0.q_total) (hpos : 0 < qKiRem)
    {drv : BHE2EDrvState S ℓ} {kiSt kiSt' : KeyIndState S} {kq : KeyIndQuery S} {kr : KeyIndResponse}
    (hmem : (kr, kiSt') ∈ support ((pqxdhKeyIndImpl1KeyHndl S P kq).run kiSt))
    (hSetup' : KeyIndSetupBounded S kiSt')
    (hSpkLe : kiSt.spkBundles.length ≤ kiSt'.spkBundles.length)
    (hOpkLe : kiSt.opkEntries.length ≤ kiSt'.opkEntries.length)
    (hBundQ : drv.bundles.length ≤ qKiDone) (hBundSt : drv.bundles.length ≤ kiSt.spkBundles.length)
    (hOpkQ : drv.opks.length ≤ qKiDone) (hOpkSt : drv.opks.length ≤ kiSt.opkEntries.length) :
    bhE2EMirrorClamped (min b0.q_total S.N_spk_tot) (min b0.q_total S.N_opk_tot) drv kq kr =
        bhE2EMirror drv kq kr ∧
      (bhE2EMirror drv kq kr).bundles.length ≤ qKiDone + 1 ∧
      (bhE2EMirror drv kq kr).bundles.length ≤ kiSt'.spkBundles.length ∧
      (bhE2EMirror drv kq kr).opks.length ≤ qKiDone + 1 ∧
      (bhE2EMirror drv kq kr).opks.length ≤ kiSt'.opkEntries.length := by
  have hDefault : (bhE2EMirror drv kq kr).bundles = drv.bundles →
      (bhE2EMirror drv kq kr).opks = drv.opks →
      (bhE2EMirror drv kq kr).bundles.length ≤ qKiDone + 1 ∧
      (bhE2EMirror drv kq kr).bundles.length ≤ kiSt'.spkBundles.length ∧
      (bhE2EMirror drv kq kr).opks.length ≤ qKiDone + 1 ∧
      (bhE2EMirror drv kq kr).opks.length ≤ kiSt'.opkEntries.length := fun hb ho => by
    rw [hb, ho]; exact ⟨hBundQ.trans (Nat.le_succ _), hBundSt.trans hSpkLe,
      hOpkQ.trans (Nat.le_succ _), hOpkSt.trans hOpkLe⟩
  cases kq with
  | genSPK u j =>
      cases kr with
      | bundleResp _ =>
          have h1 := pqxdh1KeyHndl_genSPK_succ P u j kiSt hmem rfl; dsimp only at h1
          have h2 := hSetup'.spkBundles_le
          refine ⟨bhE2EMirrorClamped_eq_of_lt drv _ _ (fun _ _ => by omega) (fun h _ => nomatch h), ?_⟩
          simp only [bhE2EMirror, bhBaseMirror, List.length_cons]
          exact ⟨by omega, by omega, hOpkQ.trans (Nat.le_succ _), hOpkSt.trans hOpkLe⟩
      | _ =>
          exact ⟨bhE2EMirrorClamped_eq_of_lt drv _ _ (fun _ h => nomatch h) (fun h _ => nomatch h),
            hDefault rfl rfl⟩
  | genOPK u j o =>
      cases kr with
      | pkResp _ =>
          have h1 := pqxdh1KeyHndl_genOPK_succ P u j o kiSt hmem rfl; dsimp only at h1
          have h2 := hSetup'.opkEntries_le
          refine ⟨bhE2EMirrorClamped_eq_of_lt drv _ _ (fun h _ => nomatch h) (fun _ _ => by omega), ?_⟩
          simp only [bhE2EMirror, bhBaseMirror, List.length_cons]
          exact ⟨hBundQ.trans (Nat.le_succ _), hBundSt.trans hSpkLe, by omega, by omega⟩
      | _ =>
          exact ⟨bhE2EMirrorClamped_eq_of_lt drv _ _ (fun h _ => nomatch h) (fun _ h => nomatch h),
            hDefault rfl rfl⟩
  | _ =>
      exact ⟨bhE2EMirrorClamped_eq_of_lt drv _ _ (fun h _ => nomatch h) (fun h _ => nomatch h),
        hDefault (by cases kr <;> rfl) (by cases kr <;> rfl)⟩

/-- Step-2 exact `ProbComp` equivalence under `pqxdhKeyIndImpl1KeyHndl` between
`bhHndlKindRedWithHaltedClamped` and `bhHndlKindRedWithSessionTracked`. -/
private theorem simulateQ_kiHndl_clamped_eq_tracked {Pt : Type} {S : Setup} {ℓ : ℕ}
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b0 : QueryBudget) :
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
    let stepSm := bhE2EStepLocalSmSessionTracked T C K qep decT encT
    let nSpk := min b0.q_total S.N_spk_tot
    let nOpk := min b0.q_total S.N_opk_tot
    let implC := (bhHndlKindRedWithHaltedClamped (S := S) (ℓ := ℓ) nSpk nOpk T.init stepSm P C K).impl
    let implU := bhShallowImplOfHandle bhTargetQenc bhTargetRdec
      (bhHndlKindHandleWithSessionTracked T P C K qep decT encT)
    ∀ {α : Type} (oa : TargetCompH S ℓ α)
      (qKiDone qKiRem : ℕ) (σH : DrvTrackH S ℓ C) (kiSt : KeyIndState S),
      oa.IsQueryBoundP isOnlineKiQ_loc qKiRem → qKiDone + qKiRem ≤ b0.q_total →
      KeyIndSetupBounded S kiSt →
      σH.1.bundles.length ≤ qKiDone → σH.1.bundles.length ≤ kiSt.spkBundles.length →
      σH.1.opks.length ≤ qKiDone → σH.1.opks.length ≤ kiSt.opkEntries.length →
      (simulateQ (KiHndlImpl S P) ((simulateQ implC oa).run σH)).run kiSt =
        (simulateQ (KiHndlImpl S P) ((simulateQ implU oa).run σH)).run kiSt := by
  intro T stepSm nSpk nOpk implC implU α oa
  have hKiBind : ∀ {β : Type} (kq : KeyIndQuery S) (kiSt : KeyIndState S)
      (hSetup : KeyIndSetupBounded S kiSt)
      (k₁ k₂ : KeyIndResponse × KeyIndState S → ProbComp β),
      (∀ kr kiSt', (kr, kiSt') ∈ support ((pqxdhKeyIndImpl1KeyHndl S P kq).run kiSt) →
        KeyIndSetupBounded S kiSt' →
        kiSt.spkBundles.length ≤ kiSt'.spkBundles.length →
        kiSt.opkEntries.length ≤ kiSt'.opkEntries.length →
        k₁ (kr, kiSt') = k₂ (kr, kiSt')) →
      ((pqxdhKeyIndImpl1KeyHndl S P kq).run kiSt >>= k₁) =
        ((pqxdhKeyIndImpl1KeyHndl S P kq).run kiSt >>= k₂) := by
    intro β kq kiSt hSetup k₁ k₂ hK
    refine bind_congr_of_forall_mem_support _ fun ⟨kr, kiSt'⟩ hmem => ?_
    obtain ⟨hSpk, hOpk⟩ := pqxdh1KeyHndl_stMono P kq kiSt (kr, kiSt') hmem
    exact hK kr kiSt' hmem (pqxdh1KeyHndl_preserves_setupBounded kq hSetup hmem) hSpk hOpk
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _ _ _ _ _ _; simp [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
      intro qKiDone qKiRem σH kiSt hQb hqKi hSetup hBundQ hBundSt hOpkQ hOpkSt
      rw [isQueryBoundP_query_bind_iff] at hQb
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rcases q with u | ((kq | ctl) | ⟨i, sq⟩)
      · have hC : (implC (.inl u)).run σH = (bhFwdU u >>= fun v => pure (v, σH)) := rfl
        have hU : (implU (.inl u)).run σH = (bhFwdU u >>= fun v => pure (v, σH)) := rfl
        rw [hC, hU]; simp only [bind_assoc, simulateQ_bind, StateT.run_bind]
        rw [simulateQ_kiHndl_bhFwdU u kiSt, bind_map_left, bind_map_left]
        exact bind_congr fun v => ih v qKiDone qKiRem σH kiSt
          (by simpa [isOnlineKiQ_loc] using hQb.2 v) hqKi hSetup hBundQ hBundSt hOpkQ hOpkSt
      · by_cases hrev : kq = .revealDhSecrets
        · subst hrev
          have hpos : 0 < qKiRem := hQb.1.resolve_left (by simp [isOnlineKiQ_loc])
          have hNextQb : ∀ v, (mx v).IsQueryBoundP isOnlineKiQ_loc (qKiRem - 1) := fun v => by
            simpa [isOnlineKiQ_loc] using hQb.2 v
          have hU : (implU (.inr (.inl (.inl .revealDhSecrets)))).run σH =
              ((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>= fun kr => pure (kr, σH)) := by
            change (((liftM ((unifSpec + keyIndSpec S).query (.inr .revealDhSecrets)) :
                OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>=
                fun kr => pure ((.inl (.inl kr) : BHTargetResp ℓ),
                  (bhE2EMirror σH.1 .revealDhSecrets kr, σH.2))) >>=
              fun rs => pure (bhTargetRdec (.inl (.inl .revealDhSecrets)) rs.1, rs.2)) = _
            have hMir : ∀ kr, bhE2EMirror σH.1 .revealDhSecrets kr = σH.1 := fun kr => by cases kr <;> rfl
            simp [bhTargetRdec, hMir]
          rw [bhClampedImpl_revealDhSecrets σH, hU]
          simp only [bind_assoc, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
          change ((pqxdhKeyIndImpl1KeyHndl S P .revealDhSecrets).run kiSt >>= _) = _
          exact hKiBind .revealDhSecrets kiSt hSetup _ _ fun kr kiSt' _ hSetup' hSpkLe hOpkLe =>
            ih kr (qKiDone + 1) (qKiRem - 1) σH kiSt' (hNextQb kr) (by omega) hSetup'
              (hBundQ.trans (Nat.le_succ _)) (hBundSt.trans hSpkLe)
              (hOpkQ.trans (Nat.le_succ _)) (hOpkSt.trans hOpkLe)
        · have hOkEq : bhHndlDrvKiQueryOk P σH.1.toModelDriverBase kq =
              bhDrvKiQueryOk P σH.1.toModelDriverBase kq := by
            cases kq with | revealDhSecrets => exact absurd rfl hrev | _ => rfl
          have hU : (implU (.inr (.inl (.inl kq)))).run σH =
              if (bhDrvKiQueryOk P σH.1.toModelDriverBase kq &&
                  !bhKiRefusedByInstMeta σH.1.instMeta kq) = true then do
                let kr ← (liftM ((unifSpec + keyIndSpec S).query (.inr kq)) :
                  OracleComp (unifSpec + keyIndSpec S) KeyIndResponse)
                pure (kr, (bhE2EMirror σH.1 kq kr, σH.2))
              else pure (.noneResp, σH) := by
            change (bhHndlKindHandleWithSessionTracked _ _ _ _ _ _ _ _ _ >>= _) = _
            dsimp only [bhHndlKindHandleWithSessionTracked, bhTargetQenc]; rw [hOkEq]
            cases bhDrvKiQueryOk P σH.1.toModelDriverBase kq <;>
              cases bhKiRefusedByInstMeta σH.1.instMeta kq <;>
              simp [bhTargetRdec]
          rw [bhClampedImpl_ki_ne σH hrev, hU]
          by_cases hro : ∃ sec, kq = .roQuery sec
          · rcases hro with ⟨sec, rfl⟩
            have hNextQb : ∀ v, (mx v).IsQueryBoundP isOnlineKiQ_loc qKiRem := fun v => by
              simpa [isOnlineKiQ_loc] using hQb.2 v
            split_ifs
            · simp only [bind_assoc, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
              change ((pqxdhKeyIndImpl1KeyHndl S P (.roQuery sec)).run kiSt >>= _) = _
              refine hKiBind (.roQuery sec) kiSt hSetup _ _ fun kr kiSt' _ hSetup' hSpkLe hOpkLe => ?_
              have hMirC : bhE2EMirrorClamped nSpk nOpk σH.1 (.roQuery sec) kr = σH.1 :=
                (bhE2EMirrorClamped_eq_of_lt σH.1 (.roQuery sec) kr
                  (fun h _ => nomatch h) (fun h _ => nomatch h)).trans (by cases kr <;> rfl)
              have hMirU : bhE2EMirror σH.1 (.roQuery sec) kr = σH.1 := by cases kr <;> rfl
              rw [hMirC, hMirU]
              exact ih kr qKiDone qKiRem σH kiSt' (hNextQb kr) hqKi hSetup'
                hBundQ (hBundSt.trans hSpkLe) hOpkQ (hOpkSt.trans hOpkLe)
            · exact ih .noneResp qKiDone qKiRem σH kiSt (hNextQb .noneResp) hqKi hSetup
                hBundQ hBundSt hOpkQ hOpkSt
          · have hp : isOnlineKiQ_loc (S := S) (ℓ := ℓ) (.inr (.inl (.inl kq))) := by
              cases kq with | roQuery sec => exact absurd ⟨sec, rfl⟩ hro | _ => trivial
            have hpos : 0 < qKiRem := hQb.1.resolve_left (fun h => h hp)
            have hNextQb : ∀ v, (mx v).IsQueryBoundP isOnlineKiQ_loc (qKiRem - 1) := fun v => by
              simpa [hp] using hQb.2 v
            split_ifs
            · simp only [bind_assoc, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
              change ((pqxdhKeyIndImpl1KeyHndl S P kq).run kiSt >>= _) = _
              refine hKiBind kq kiSt hSetup _ _ fun kr kiSt' hmem hSetup' hSpkLe hOpkLe => ?_
              obtain ⟨hMirEq, hB1, hB2, hO1, hO2⟩ := hndlMirrorClamped_step_ok hqKi hpos hmem
                hSetup' hSpkLe hOpkLe hBundQ hBundSt hOpkQ hOpkSt
              rw [hMirEq]
              exact ih kr (qKiDone + 1) (qKiRem - 1) (bhE2EMirror σH.1 kq kr, σH.2) kiSt'
                (hNextQb kr) (by omega) hSetup' hB1 hB2 hO1 hO2
            · exact ih .noneResp (qKiDone + 1) (qKiRem - 1) σH kiSt (hNextQb .noneResp)
                (by omega) hSetup (hBundQ.trans (Nat.le_succ _)) hBundSt
                (hOpkQ.trans (Nat.le_succ _)) hOpkSt
      · cases ctl with
        | startDR sid =>
            have hNextQb : ∀ v, (mx v).IsQueryBoundP isOnlineKiQ_loc qKiRem := fun v => by
              simpa [isOnlineKiQ_loc] using hQb.2 v
            dsimp only [implC, implU, bhHndlKindRedWithHaltedClamped, bhShallowImplOfHandle,
              StateT.run_mk, bhHndlKindHandleWithHaltedClamped, bhHndlKindHandleWithSessionTracked,
              bhTargetQenc]
            rcases hguard : bhE2EGuard σH.1 sid with _ | ⟨_, _, u, j⟩
            · simp only [Option.map, pure_bind, bhTargetRdec]
              exact ih none qKiDone qKiRem σH kiSt (hNextQb none) hqKi hSetup
                hBundQ hBundSt hOpkQ hOpkSt
            · simp only [Option.map, bind_assoc, simulateQ_bind, simulateQ_spec_query,
                StateT.run_bind, bhTargetRdec]
              change ((pqxdhKeyIndImpl1KeyHndl S P (.testSession sid)).run kiSt >>= _) = _
              refine hKiBind (.testSession sid) kiSt hSetup _ _ fun ts kiSt1 _ hSetup1 hSpk1 hOpk1 => ?_
              cases ts with
              | drKeyResp dk =>
                  simp only [bind_assoc, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
                  change ((pqxdhKeyIndImpl1KeyHndl S P (.revealSpkSk u j)).run kiSt1 >>= _) = _
                  refine hKiBind (.revealSpkSk u j) kiSt1 hSetup1 _ _ fun sk kiSt2 _ hSetup2 hSpk2 hOpk2 => ?_
                  rw [simulateQ_kiHndl_bhLiftP ($ᵗ BitVec 256 : ProbComp (BitVec 256)) kiSt2,
                    bind_map_left, bind_map_left]
                  refine bind_congr fun bv => ?_
                  obtain ⟨hbEq, hoEq⟩ := finishStartSpkTracked_bundles_opks_eq_loc T.init C K
                    (some σH.1.b) σH sid (.drKeyResp dk) sk bv
                  let pFin := bhE2EFinishStartSpkTracked T.init C K (some σH.1.b) σH sid (.drKeyResp dk) sk bv
                  simp only [simulateQ_pure, StateT.run_pure, pure_bind]
                  have hFin := ih pFin.1 qKiDone qKiRem pFin.2 kiSt2 (hNextQb pFin.1) hqKi hSetup2
                    (hbEq ▸ hBundQ) (hbEq ▸ (hBundSt.trans (hSpk1.trans hSpk2)))
                    (hoEq ▸ hOpkQ) (hoEq ▸ (hOpkSt.trans (hOpk1.trans hOpk2)))
                  dsimp only [pFin, bhE2EFinishStartSpkTracked] at hFin ⊢
                  cases hres : (bhE2EFinishStartSpk C K (some σH.1.b) σH.1 sid (.drKeyResp dk) sk bv).1 <;>
                    simp only [hres] at hFin ⊢ <;> exact hFin
              | _ =>
                  simp only [simulateQ_pure, StateT.run_pure, pure_bind]
                  exact ih none qKiDone qKiRem σH kiSt1 (hNextQb none) hqKi hSetup1
                    hBundQ (hBundSt.trans hSpk1) hOpkQ (hOpkSt.trans hOpk1)
      · have hNextQb : ∀ v, (mx v).IsQueryBoundP isOnlineKiQ_loc qKiRem := fun v => by
          simpa [isOnlineKiQ_loc] using hQb.2 v
        dsimp only [implC, implU, bhHndlKindRedWithHaltedClamped, bhShallowImplOfHandle,
          StateT.run_mk, bhHndlKindHandleWithHaltedClamped, bhHndlKindHandleWithSessionTracked,
          bhTargetQenc]
        simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind]
        rw [simulateQ_kiHndl_bhLiftP (stepSm σH i sq) kiSt, bind_map_left, bind_map_left]
        refine bind_congr_of_forall_mem_support _ fun res hres => ?_
        obtain ⟨hbEq, hoEq⟩ := stepLocalSmSessionTracked_bundles_opks_eq_loc T C K qep decT encT σH i sq hres
        exact ih _ qKiDone qKiRem res.2 kiSt (hNextQb _) hqKi hSetup
          (hbEq ▸ hBundQ) (hbEq ▸ hBundSt) (hoEq ▸ hOpkQ) (hoEq ▸ hOpkSt)

/-- **Exact `pqxdhKeyInd1KeyHndlExp` and `KeyInd1KeyHndlAdvantage` equality between
`hndlWrapKindRed (redsHalted ...).kindRed B_A` and `bhHndlKindRedWithSessionTracked`!** -/
theorem hndlWrapKindRed_redsHalted_exp_eq_tracked {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    pqxdhKeyInd1KeyHndlExp S P ⟨hndlWrapKindRed R_orig B_A⟩ =
      pqxdhKeyInd1KeyHndlExp S P
        ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B_A) ()⟩ := by
  intro qDR qInst T R_orig
  set b0 := onlineClampedBudget b
  have hStep1 := hndlWrapKindRed_redsHalted_eq_clamped (Pt := Pt) S ℓ P C K qep decT encT hP
    b qStart qs B_A hB
  dsimp only [hndlKindRefRed] at hStep1; rw [hStep1]
  unfold pqxdhKeyInd1KeyHndlExp pqxdhKeyInd1KeyHndlExpForHandshake
  refine bind_congr fun secb => ?_
  have hRunEq :
      (simulateQ (KiHndlImpl S P)
        ((bhHndlKindRedWithHaltedClamped (min b0.q_total S.N_spk_tot) (min b0.q_total S.N_opk_tot)
            T.init (bhE2EStepLocalSmSessionTracked T C K qep decT encT) P C K).eval
          (fun _ => B_A) ())).run (KeyIndState.empty S secb) =
      (simulateQ (KiHndlImpl S P)
        ((bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval
          (fun _ => B_A) ())).run (KeyIndState.empty S secb) := by
    unfold BhShallowRed.eval
    dsimp only [bhHndlKindRedWithHaltedClamped, bhHndlKindRedWithSessionTracked]
    simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind]
    rw [simulateQ_kiHndl_bhLiftP
      (do let b1 ← ($ᵗ Bool : ProbComp Bool)
          return (({ b := b1 } : BHE2EDrvState S ℓ), ([] : List (KemFailSessionTrack C.F Bytes))))
      (KeyIndState.empty S secb), bind_map_left, bind_map_left]
    refine bind_congr_of_forall_mem_support _ fun drv0 hx => ?_
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨b1, -, rfl⟩
    have hSim2 := simulateQ_kiHndl_clamped_eq_tracked (Pt := Pt) P C K qep decT encT b0
      B_A 0 b0.q_total ({ b := b1 }, []) (KeyIndState.empty S secb)
      (isQueryBoundP_isOnlineKiQ_loc hB) (by omega) (KeyIndSetupBounded.empty S secb)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    dsimp only [T] at hSim2 ⊢
    exact congrArg (fun m => m >>= fun x =>
      (simulateQ (KiHndlImpl S P)
        (pure (x.1.1 == x.1.2.1.b || bhE2EDrvWon x.1.2.1 x.1.2.1.b))).run x.2) hSim2
  have hTeq : kemFailSessionTracker (ℓ := ℓ) C.F K = T := by
    show SessionHaltTracker.mk _ _ _ = SessionHaltTracker.mk _ _ _
    congr 1; funext _ Q w res st
    have hEqFn : (fun wp : Bytes × CryptoGames.Party => (wp.1 == w) && (wp.2 == Q.other)) =
        (fun wp : Bytes × CryptoGames.Party =>
          (@BEq.beq Bytes instBEqOfDecidableEq wp.1 w) && (wp.2 == Q.other)) := by
      funext wp; congr 1; by_cases h : wp.1 = w <;> simp [h]
    rw [hEqFn]
    cases res with
    | none => rfl
    | some r =>
      cases r with
      | rejected => rfl
      | accepted _ _ _ =>
        cases st.2.reverse.findIdx? (fun wp =>
            (@BEq.beq Bytes instBEqOfDecidableEq wp.1 w) && (wp.2 == Q.other)) <;> rfl
  rw [hTeq]
  exact congrArg (fun m => m >>= fun __x =>
    if (!allTestedSessionsFreshHndl P __x.2) = true then $ᵗ Bool else pure (__x.1 == secb)) hRunEq

theorem hndlWrapKindRed_redsHalted_adv_eq_tracked {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) C.F K
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    KeyInd1KeyHndlAdvantage S P ⟨hndlWrapKindRed R_orig B_A⟩ =
      KeyInd1KeyHndlAdvantage S P
        ⟨(bhHndlKindRedWithSessionTracked T P C K qep decT encT).eval (fun _ => B_A) ()⟩ := by
  intro qDR qInst T R_orig
  unfold KeyInd1KeyHndlAdvantage
  rw [hndlWrapKindRed_redsHalted_exp_eq_tracked S ℓ P C K qep decT encT hP b qStart qs B_A hB]

private def kiWrapPred {S : Setup} {ℓ : ℕ} (P_ki : KeyIndQuery S → Prop) :
    (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop
  | .inr (.inl (.inl kq)) => P_ki kq
  | _ => False

private instance instDecidablePredKiWrapPred {S : Setup} {ℓ : ℕ}
    (P_ki : KeyIndQuery S → Prop) [DecidablePred P_ki] :
    DecidablePred (kiWrapPred (S := S) (ℓ := ℓ) P_ki) := fun q => by
  rcases q with _ | ((kq | _) | _)
  · exact isFalse id
  · dsimp only [kiWrapPred]; infer_instance
  · exact isFalse id
  · exact isFalse id

private theorem isQueryBoundP_bhLiftP_zero {S : Setup} {α : Type}
    {Pred : (unifSpec + keyIndSpec S).Domain → Prop} [DecidablePred Pred]
    (hInl : ∀ u, ¬ Pred (.inl u)) (p : ProbComp α) :
    (bhLiftP (G := keyIndSpec S) p).IsQueryBoundP Pred 0 := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp [bhLiftP]
  | query_bind u mx ih =>
      have h1 : bhLiftP (G := keyIndSpec S) (liftM (OracleSpec.query u) >>= mx) =
          (bhFwdU u >>= fun v => bhLiftP (mx v)) := by simp [bhLiftP, simulateQ_bind]
      rw [h1]
      change ((liftM ((unifSpec + keyIndSpec S).query (.inl u)) :
          OracleComp (unifSpec + keyIndSpec S) _) >>= fun v => bhLiftP (mx v)).IsQueryBoundP Pred 0
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (hInl u), fun v => by simpa [hInl u] using ih v⟩

/-- Shared `IsQueryBoundP` transfer for `bhHndlKindRedWithHaltedClamped.eval`, instantiating both
`hndlWrapKindRed_redsHalted_queryBounded` (`cStart ∈ {0, 2}`) and
`hndlWrapKindRed_redsHalted_allQueriesFit` (`cStart = 0, nKi = 0`). -/
private theorem bhHndlKindClamped_eval_isQueryBoundP {S : Setup} {ℓ : ℕ} {SessH : Type}
    (nSpk nOpk : ℕ) (initTrack : SampledSessionKey → SessH)
    (stepLocalSmH : BHE2EDrvState S ℓ × List SessH → ℕ →
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain →
      ProbComp (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List SessH)))
    (P : Primitives) (C : Crypto) (K : MlKem)
    {Pred : (unifSpec + keyIndSpec S).Domain → Prop} [DecidablePred Pred]
    (hInl : ∀ u, ¬ Pred (.inl u))
    (P_ki : KeyIndQuery S → Prop) [DecidablePred P_ki]
    (hKi : ∀ kq, Pred (.inr kq) → P_ki kq)
    (cStart : ℕ) (hStart : ∀ sid u j,
      (if Pred (.inr (.testSession sid)) then 1 else 0) +
      (if Pred (.inr (.revealSpkSk u j)) then 1 else 0) ≤ cStart)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (nKi nSt : ℕ) (hQKi : B_A.IsQueryBoundP (kiWrapPred P_ki) nKi)
    (hQSt : B_A.IsQueryBoundP isStartQ nSt) :
    ((bhHndlKindRedWithHaltedClamped (S := S) (ℓ := ℓ) nSpk nOpk initTrack stepLocalSmH P C K).eval
      (fun _ => B_A) ()).IsQueryBoundP Pred (nKi + cStart * nSt) := by
  let impl := (bhHndlKindRedWithHaltedClamped (S := S) (ℓ := ℓ) nSpk nOpk initTrack stepLocalSmH
    P C K).impl
  have hQBind : ∀ {α : Type} (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      (nKi nSt : ℕ) (σH : BHE2EDrvState S ℓ × List SessH),
      oa.IsQueryBoundP (kiWrapPred P_ki) nKi → oa.IsQueryBoundP isStartQ nSt →
      ((simulateQ impl oa).run σH).IsQueryBoundP Pred (nKi + cStart * nSt) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _ _ _; simp [simulateQ_pure, StateT.run_pure]
    | query_bind q mx ih =>
        intro nKi nSt σH hQKi hQSt
        rw [isQueryBoundP_query_bind_iff] at hQKi hQSt
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
        rcases q with u | ((kq | ctl) | ⟨i, sq⟩)
        · change ((liftM ((unifSpec + keyIndSpec S).query (.inl u)) :
              OracleComp (unifSpec + keyIndSpec S) _) >>=
            fun v => (simulateQ impl (mx v)).run σH).IsQueryBoundP Pred _
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (hInl u), fun v => by
            simpa [hInl u] using ih v nKi nSt σH (by simpa [kiWrapPred] using hQKi.2 v)
              (by simpa [isStartQ, bhClassifyTarget] using hQSt.2 v)⟩
        · have hNextSt : ∀ v, (mx v).IsQueryBoundP isStartQ nSt := fun v => by
            simpa [isStartQ, bhClassifyTarget, bhClassifyTargetOnly] using hQSt.2 v
          have hRun : ∀ (hSub : ∀ σ' : KeyIndResponse → _,
              ((liftM ((unifSpec + keyIndSpec S).query (.inr kq)) :
                OracleComp (unifSpec + keyIndSpec S) KeyIndResponse) >>=
                fun kr => (simulateQ impl (mx kr)).run (σ' kr)).IsQueryBoundP Pred (nKi + cStart * nSt))
              (hSkip : ((simulateQ impl (mx .noneResp)).run σH).IsQueryBoundP Pred (nKi + cStart * nSt)),
              ((impl (.inr (.inl (.inl kq)))).run σH >>=
                fun x => (simulateQ impl (mx x.1)).run x.2).IsQueryBoundP Pred (nKi + cStart * nSt) := by
            intro hSub hSkip
            by_cases hrev : kq = .revealDhSecrets
            · subst hrev; rw [bhClampedImpl_revealDhSecrets σH]
              simpa [bind_assoc, pure_bind] using hSub (fun _ => σH)
            · rw [bhClampedImpl_ki_ne σH hrev]; split_ifs
              · simpa [bind_assoc, pure_bind] using hSub _
              · exact hSkip
          by_cases hp : P_ki kq
          · have hPos : 0 < nKi := hQKi.1.resolve_left (by simp [kiWrapPred, hp])
            have hNextKi : ∀ v, (mx v).IsQueryBoundP (kiWrapPred P_ki) (nKi - 1) := fun v => by
              simpa [kiWrapPred, hp] using hQKi.2 v
            refine hRun (fun σ' => ?_)
              ((ih .noneResp (nKi - 1) nSt σH (hNextKi .noneResp) (hNextSt .noneResp)).mono (by omega))
            rw [isQueryBoundP_query_bind_iff]
            refine ⟨Or.inr (by omega), fun kr => ?_⟩
            split_ifs <;> exact (ih kr (nKi - 1) nSt (σ' kr) (hNextKi kr) (hNextSt kr)).mono (by omega)
          · have hNotP : ¬ Pred (.inr kq) := fun h => hp (hKi kq h)
            have hNextKi : ∀ v, (mx v).IsQueryBoundP (kiWrapPred P_ki) nKi := fun v => by
              simpa [kiWrapPred, hp] using hQKi.2 v
            refine hRun (fun σ' => ?_) (ih .noneResp nKi nSt σH (hNextKi .noneResp) (hNextSt .noneResp))
            rw [isQueryBoundP_query_bind_iff]
            exact ⟨Or.inl hNotP, fun kr => by
              simpa [hNotP] using ih kr nKi nSt (σ' kr) (hNextKi kr) (hNextSt kr)⟩
        · cases ctl with
          | startDR sid =>
              have hPos : 0 < nSt := hQSt.1.resolve_left (by simp [isStartQ, bhClassifyTarget, bhClassifyTargetOnly])
              have hNextKi : ∀ v, (mx v).IsQueryBoundP (kiWrapPred P_ki) nKi := fun v => by
                simpa [kiWrapPred] using hQKi.2 v
              have hNextSt : ∀ v, (mx v).IsQueryBoundP isStartQ (nSt - 1) := fun v => by
                simpa [isStartQ, bhClassifyTarget, bhClassifyTargetOnly] using hQSt.2 v
              have hMul : cStart * (nSt - 1) + cStart = cStart * nSt := by
                rw [← Nat.mul_add_one, Nat.sub_add_cancel hPos]
              change ((bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) >>= _).IsQueryBoundP Pred _
              dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
              rcases hguard : (bhE2EGuard σH.1 sid).map (fun (_, _, uj) => uj) with _ | ⟨u, j⟩
              · rw [hguard]; simp only [pure_bind, bhTargetRdec]
                exact (ih none nKi (nSt - 1) σH (hNextKi none) (hNextSt none)).mono (by omega)
              · rw [hguard]; simp only [bind_assoc, pure_bind, bhTargetRdec]
                have hCS := hStart sid u j
                rw [isQueryBoundP_query_bind_iff]
                refine ⟨by by_cases h1 : Pred (.inr (.testSession sid))
                           · right; simp only [h1, ↓reduceIte] at hCS; omega
                           · exact Or.inl h1, fun ts => ?_⟩
                cases ts with
                | drKeyResp dk =>
                    simp only [bind_assoc, pure_bind]; rw [isQueryBoundP_query_bind_iff]
                    refine ⟨by by_cases h2 : Pred (.inr (.revealSpkSk u j))
                               · right; simp only [h2, ↓reduceIte] at hCS; split_ifs at hCS ⊢ <;> omega
                               · exact Or.inl h2, fun sk => ?_⟩
                    refine (isQueryBoundP_bind (n := 0) (m := nKi + cStart * (nSt - 1))
                      (isQueryBoundP_bhLiftP_zero hInl _) fun bv _ =>
                        ih _ nKi (nSt - 1) _ (hNextKi _) (hNextSt _)).mono ?_
                    split_ifs at hCS ⊢ <;> omega
                | _ =>
                    simp only [pure_bind]
                    exact (ih none nKi (nSt - 1) σH (hNextKi none) (hNextSt none)).mono
                      (by split_ifs at hCS ⊢ <;> omega)
        · have hNextKi : ∀ v, (mx v).IsQueryBoundP (kiWrapPred P_ki) nKi := fun v => by
            simpa [kiWrapPred] using hQKi.2 v
          have hNextSt : ∀ v, (mx v).IsQueryBoundP isStartQ nSt := fun v => by
            simpa [isStartQ, bhClassifyTarget, bhClassifyTargetOnly] using hQSt.2 v
          change ((bhHndlKindHandleWithHaltedClamped _ _ _ _ _ _ _ _ _ >>= _) >>= _).IsQueryBoundP Pred _
          dsimp only [bhHndlKindHandleWithHaltedClamped, bhTargetQenc]
          simp only [bind_assoc, pure_bind]
          exact (isQueryBoundP_bind (n := 0) (m := nKi + cStart * nSt)
            (isQueryBoundP_bhLiftP_zero hInl _) fun res _ =>
              ih _ nKi nSt res.2 (hNextKi _) (hNextSt _)).mono (by omega)
  unfold BhShallowRed.eval; dsimp only [bhHndlKindRedWithHaltedClamped]
  simp only [bind_assoc, pure_bind]
  exact (isQueryBoundP_bind (n := 0) (m := nKi + cStart * nSt)
    (isQueryBoundP_bhLiftP_zero hInl _) fun drvH _ =>
      (isQueryBoundP_bind (m := 0) (hQBind B_A nKi nSt drvH hQKi hQSt) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by omega)).mono (by omega)

/-- `QueryBounded` on `hndlWrapKindRed (redsHalted ...).kindRed B_A` at
`keyIndReductionBudget S qStart b` (directly via `hndlWrapKindRed_redsHalted_eq_clamped`). -/
theorem hndlWrapKindRed_redsHalted_queryBounded {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    QueryBounded (⟨hndlWrapKindRed R_orig B_A⟩ : KeyIndAdversary S)
      (keyIndReductionBudget S qStart b) := by
  intro qDR qInst R_orig
  set b0 := onlineClampedBudget b
  set T := kemFailSessionTracker (ℓ := ℓ) C.F K
  have hEq := hndlWrapKindRed_redsHalted_eq_clamped (Pt := Pt) S ℓ P C K qep decT encT hP
    b qStart qs B_A hB
  dsimp only [qDR, qInst, R_orig, hndlKindRefRed] at hEq; rw [hEq]
  rcases hB with ⟨hRo, hSend, hRecv, hTot, hOn, hStSend, hStQ, _, _⟩
  have hStMin := isQueryBoundP_min B_A isStartQ hStQ hStSend
  have hEval := fun {Pred : (unifSpec + keyIndSpec S).Domain → Prop} [DecidablePred Pred]
      hInl cStart hStart nKi {P_b : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop}
      [DecidablePred P_b] (hQB : B_A.IsQueryBoundP P_b nKi)
      (hImp : ∀ kq, Pred (.inr kq) → P_b (.inr (.inl (.inl kq)))) =>
    bhHndlKindClamped_eval_isQueryBoundP (min b0.q_total S.N_spk_tot) (min b0.q_total S.N_opk_tot)
      T.init (bhE2EStepLocalSmSessionTracked T C K qep decT encT) P C K (Pred := Pred)
      hInl (fun kq => Pred (.inr kq)) (fun _ h => h) cStart hStart B_A nKi (min qStart S.N_send_tot)
      (hQB.of_imp fun q hq => by
        rcases q with _ | ((kq | _) | _) <;> try exact False.elim hq
        exact hImp kq hq) hStMin
  have hQ0 := fun {Pred : (unifSpec + keyIndSpec S).Domain → Prop} [DecidablePred Pred]
      (hInl : ∀ u, ¬ Pred (.inl u)) (hSt : ∀ sid u j, ¬ Pred (.inr (.testSession sid)) ∧ ¬ Pred (.inr (.revealSpkSk u j)))
      nKi {P_b : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop} [DecidablePred P_b]
      (hQB : B_A.IsQueryBoundP P_b nKi) (hImp : ∀ kq, Pred (.inr kq) → P_b (.inr (.inl (.inl kq)))) =>
    (hEval (Pred := Pred) hInl 0 (fun sid u j => by simp [(hSt sid u j).1, (hSt sid u j).2]) nKi hQB hImp).mono
      (m := nKi) (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hQ0 (Pred := isKeyIndRoQuery) (fun _ => by simp [isKeyIndRoQuery])
      (fun _ _ _ => by simp [isKeyIndRoQuery]) b.q_ro hRo
      (fun kq h => by cases kq <;> simp [isKeyIndRoQuery, bhClassifyTarget, bhClassifyTargetOnly] at h ⊢)
  · exact hQ0 (Pred := isKeyIndSendQuery) (fun _ => by simp [isKeyIndSendQuery])
      (fun _ _ _ => by simp [isKeyIndSendQuery]) S.N_send_tot hSend
      (fun kq h => by cases kq <;> simp [isKeyIndSendQuery, bhClassifyTarget, bhClassifyTargetOnly] at h ⊢)
  · exact hQ0 (Pred := isKeyIndRecvQuery) (fun _ => by simp [isKeyIndRecvQuery])
      (fun _ _ _ => by simp [isKeyIndRecvQuery]) S.N_recv_tot hRecv
      (fun kq h => by cases kq <;> simp [isKeyIndRecvQuery, bhClassifyTarget, bhClassifyTargetOnly] at h ⊢)
  · exact (hEval (Pred := fun q => isGameQuery q = true) (fun _ => by simp [isGameQuery])
      2 (fun _ _ _ => by simp [isGameQuery]) b.q_total hTot
      (fun _ _ => by simp [bhClassifyTarget, bhClassifyTargetOnly])).mono
      (by dsimp [keyIndReductionBudget]; omega)
  · exact (hEval (Pred := isKeyIndOnlineQuery) (fun _ => by simp [isKeyIndOnlineQuery])
      2 (fun _ _ _ => by simp [isKeyIndOnlineQuery]) b.q_on hOn
      (fun kq h => by cases kq <;> simp [isKeyIndOnlineQuery, bhClassifyTarget, bhClassifyTargetOnly] at h ⊢)).mono
      (by dsimp [keyIndReductionBudget]; omega)

private theorem natToBits_len_le_loc : ∀ (k v : ℕ), v < 2 ^ k →
    (natToBits v).length ≤ k
  | 0, 0, _ => by simp [natToBits]
  | 0, _ + 1, h => by simp at h
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, n + 1, h => by
      rw [natToBits, List.length_cons]
      have ih := natToBits_len_le_loc k ((n + 1) / 2) (by rw [Nat.pow_succ] at h; omega)
      omega

private theorem encode_nat_lt16_le_10_loc {v : ℕ} (hv : v < 16) : (BitCodec.encode v).length ≤ 10 := by
  rw [encode_nat_len_eq]; have := natToBits_len_le_loc 4 v (by omega); omega

private theorem encode_fin_le_66_loc {M : ℕ} (hM : M ≤ 2 ^ 32) (i : Fin M) :
    (BitCodec.encode i).length ≤ 66 := by
  have := natToBits_len_le_loc 32 i.val (lt_of_lt_of_le i.isLt hM)
  change (BitCodec.encode i.val).length ≤ 66; rw [encode_nat_len_eq]; omega

private theorem encode_sessionId_le_loc {S : Setup} (hS : SetupFits32 S)
    (sid : SessionId S) : (BitCodec.encode sid).length ≤ 208 := by
  rcases hS with ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩
  have h2 : ∀ {M₁ M₂ : ℕ} (t : ℕ), t < 16 → M₁ ≤ 2 ^ 32 → M₂ ≤ 2 ^ 32 →
      ∀ (a : Fin M₁) (b : Fin M₂), (BitCodec.encode t ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ 208 := by
    intro _ _ t ht h1 h2 a b
    have := encode_nat_lt16_le_10_loc ht; have := encode_fin_le_66_loc h1 a; have := encode_fin_le_66_loc h2 b
    simp only [List.length_append]; omega
  have h3 : ∀ {M₁ M₂ M₃ : ℕ} (t : ℕ), t < 16 → M₁ ≤ 2 ^ 32 → M₂ ≤ 2 ^ 32 → M₃ ≤ 2 ^ 32 →
      ∀ (a : Fin M₁) (b : Fin M₂) (c : Fin M₃),
        (BitCodec.encode t ++ BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c).length ≤ 208 := by
    intro _ _ _ t ht h1 h2 h3 a b c
    have := encode_nat_lt16_le_10_loc ht; have := encode_fin_le_66_loc h1 a
    have := encode_fin_le_66_loc h2 b; have := encode_fin_le_66_loc h3 c
    simp only [List.length_append]; omega
  cases sid with
  | sendOPK u i => exact h2 0 (by omega) hId hSendOpk u i
  | sendNoOPK u i => exact h2 1 (by omega) hId hSendNoOpk u i
  | recvOPK k j o => exact h3 2 (by omega) hId hRecv hOpk k j o
  | recvNoOPK k j l => exact h3 3 (by omega) hId hRecv hNoOpk k j l

private theorem allBhKiQueriesFit_to_isQueryBoundP {S : Setup} {ℓ n : ℕ} {α : Type}
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
    (hFit : AllBhKiQueriesFit S ℓ n oa) :
    oa.IsQueryBoundP (kiWrapPred (fun kq : KeyIndQuery S => ¬ (BitCodec.encode kq).length ≤ n)) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      simp only [AllBhKiQueriesFit, OracleComp.construct_query_bind] at hFit
      rw [isQueryBoundP_query_bind_iff]
      rcases q with _ | ((kq | _) | _)
      · exact ⟨Or.inl id, fun v => by simpa [kiWrapPred] using ih v (hFit v)⟩
      · have hnf : ¬ ¬ (BitCodec.encode kq).length ≤ n := not_not.mpr hFit.1
        exact ⟨Or.inl hnf, fun v => by simpa [kiWrapPred, hnf] using ih v (hFit.2 v)⟩
      · exact ⟨Or.inl id, fun v => by simpa [kiWrapPred] using ih v (hFit.2 v)⟩
      · exact ⟨Or.inl id, fun v => by simpa [kiWrapPred] using ih v (hFit.2 v)⟩

/-- `AllQueriesFit n` on `hndlWrapKindRed (redsHalted ...).kindRed B_A` whenever `B_A` satisfies
`AllBhKiQueriesFit S ℓ n B_A` and `ramWireMin ≤ n`. -/
theorem hndlWrapKindRed_redsHalted_allQueriesFit {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : WellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {n : ℕ}
    (hnMin : ramWireMin ≤ n)
    (hS : SetupFits32 S)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs)
    (hFitKi : AllBhKiQueriesFit S ℓ n B_A) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    AllQueriesFit n (hndlWrapKindRed R_orig B_A) := by
  intro qDR qInst R_orig
  set b0 := onlineClampedBudget b
  set T := kemFailSessionTracker (ℓ := ℓ) C.F K
  have hEq := hndlWrapKindRed_redsHalted_eq_clamped (Pt := Pt) S ℓ P C K qep decT encT hP
    b qStart qs B_A hB
  dsimp only [qDR, qInst, R_orig, hndlKindRefRed] at hEq
  rw [hEq, allQueriesFit_iff_isQueryBoundP_loc]
  have hTestFit : ∀ sid : SessionId S, (BitCodec.encode (KeyIndQuery.testSession sid)).length ≤ n := by
    intro sid
    have := encode_sessionId_le_loc hS sid; have := encode_nat_lt16_le_10_loc (v := 8) (by omega)
    have : 218 ≤ ramWireMin := by decide
    change (BitCodec.encode (8 : ℕ) ++ BitCodec.encode sid).length ≤ n
    rw [List.length_append]; omega
  have hRevSpkFit : ∀ (u : Fin S.N_id) (j : Fin S.N_recv),
      (BitCodec.encode (KeyIndQuery.revealSpkSk u j)).length ≤ n := by
    intro u j
    have := encode_fin_le_66_loc hS.1 u; have := encode_fin_le_66_loc hS.2.1 j
    have := encode_nat_lt16_le_10_loc (v := 13) (by omega)
    have : 142 ≤ ramWireMin := by decide
    change (BitCodec.encode (13 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j).length ≤ n
    simp only [List.length_append]; omega
  exact (bhHndlKindClamped_eval_isQueryBoundP (min b0.q_total S.N_spk_tot)
    (min b0.q_total S.N_opk_tot) T.init (bhE2EStepLocalSmSessionTracked T C K qep decT encT) P C K
    (Pred := badSumPred (fun kq : KeyIndQuery S => ¬ (BitCodec.encode kq).length ≤ n))
    (fun _ => id) (fun kq => ¬ (BitCodec.encode kq).length ≤ n) (fun _ h => h) 0
    (fun sid u j => by simp [badSumPred, hTestFit sid, hRevSpkFit u j])
    B_A 0 qStart (allBhKiQueriesFit_to_isQueryBoundP B_A hFitKi) hB.2.2.2.2.2.2.1).mono (by omega)

end HndlWrapKindRed

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase
