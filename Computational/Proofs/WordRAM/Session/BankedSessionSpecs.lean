/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Specifications.Session.AbstractInSec
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers  -- proof-setup: allow-public-import Step1Spec/Step2Spec/Coin1Spec/Coin2Spec appear in public Session spec converters
public import Computational.Proofs.WordRAM.Session.PrependConstIds  -- proof-setup: allow-public-import encode_idKey_length/encode_pair_length appear in PrefixCtx encoding lemmas
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile  -- proof-setup: allow-public-import RefuseParams/SessHonestAns/refuseCorrB0Transducer appear in public specs
public import Computational.Proofs.WordRAM.Link.TransducerLink1  -- proof-setup: allow-public-import restrictHonest/specHonest appear in eqOnHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# DSL-Free Session Phase Specs & `Step*Spec` / `Coin*Spec` Bridges (`BankedSessionSpecs`)

**Not trusted; `0` `ReductionDsl` imports.** Defines `sessAllPrimCap`, per-tag Session game caps &
`qPred` predicates, tight-fuel phase specs (`SessAdv1Spec`, `SessAdv2Spec`, `SessCoin1Spec`,
`SessCoin2Spec`, `SessionRedsPhaseSpecs`), `PrefixCtx`/`StageInMode` input bridges, tight-fuel
`eqOnAnsAt` congruence + `capQ`/`capInrChal` stripping, and the unconditional `refuseCorrB0Transducer`
`Step1Spec` & `eqOnHonest` bridge.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (MakesAtMostQueries admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN
  spkHopBudgetN spkLeakRedUBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (ckaAnsBudget instBitCodecX25519PtAbstract
  instInhabitedX25519PtAbstract prngAnsBudget ptPrfAnsBudget saltPrfAnsBudget
  sessionGameAnsBound wireAnsBudget)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG FsPubG PrefixCtx
  PrngG PtPrfG SaltPrfG SessG SessPrimArgs SessionRAMReds SlotG WireG advCls advDflt
  advWire advWire2 coinCls coinDflt coinWire coinWire2 fsQ gameOf runAdv runAdv2 runCoin runCoin2)
open CryptoVerification.E2E.RefuseB0 (refuseCorrB0)
open CryptoVerification.LibsignalSession (fsSlotCount)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer OracleRangeCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot ShortAnsAt
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec WireCodec ansBudgetSum capQ
  eqOnAnsAt evalRAMPhase instBitCodecBitVec nativeGameCodecR
  ramCanonQueriesWhere ramProgramBits ramRunHaltsAt ramRunWithin
  ramStepWithin restrictAnsAt runRAMHandleLoop runRAMStage1Loop specAnsAt stepFuel
  supportAnsAt unpackWords wordBits wordsFor)
open MainSecurity.RAMBound (nativeGameCodec nativeWire unifBridge)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod sessPrimImpl sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_unit_length)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len
  encode_bool_len encode_bv8_list_len encode_option_none_len encode_prod_len encode_publicKey_len
  sessPrimImpl_tightShortAnsAt sessPrimTightAnsBudget
  shortAnsAt_sessPrimSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (SimBound cntSim run_simulateQ_cntSim_eq
  run_simulateQ_cntSim_query_bind simBound_of_isQueryBoundP simulateQ_capQ_eq_of_simBound)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain
  lawful_sessPrimDomain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InitBelow bankSz ctxSlotAddr
  immCapC rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv IsSavedMemBelow PassAInMode
  StageInFits StageInMode ambEnv_l2Adv ambEnv_l2Coin ambEnv_l3Adv ambEnv_l3Coin
  stageInBits upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  AmbEnvLiftSupp PhaseQSpec SplitQWithin StageInSmall StagePhaseQBound Step1Spec Step2Spec ambEval1
  ambEval1_id_eq_liftEval1 ambEval2 ambEval2Shared ambEval2_id_eq_liftEval2 ambHandleLoop
  ambPostCont ambStage1Loop ambStage1LoopShared ambStage2Cont shortAnsAt_of_pair_encode_append
  simulateQ_simPrimAdv_ambEval1_l3 simulateQ_simPrimAdv_ambEval2_l3 stageQBufOKWhere
  step1AdvSub step2AdvSub step2AdvSubShared support_restrictAnsAt_evalRAMPhase_of_halts)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec Coin2Spec CoinPhaseQBound
  CoinPhaseQSpec CoinQWithin CoinTopEnv ambCoinEval1 ambCoinEval1_id_eq_liftCoin1 ambCoinEval2
  ambCoinEval2Cont ambCoinEval2_id_eq_liftCoin2 ambCoinHandleLoop ambCoinStage1Loop
  capInrChal coinTopEnv_l2 coinTopEnv_l3 ctxExtendedInitP0
  eqOnAnsAt_simPrimAdv_of_short eq_simPrimCoin_of_eqOnAnsAt
  evalRAMPhase_restrictAnsAt_eq_of_halts_le ramPhaseHaltsStepAt_mono
  simulateQ_simPrimCoin_ambCoinEval1_l3 simulateQ_simPrimCoin_ambCoinEval2_l3 topSlot28)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ShortAnsNonemptyAt
  linkRegs packBits_nil wordsFor_mono wordsFor_zero)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat
  ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.TransducerCompose (liftPrimInrAdv liftPrimInrCoin
  simPrimAdv simPrimCoin simulateQ_simPrimAdv_liftEval1 simulateQ_simPrimAdv_liftEval2
  simulateQ_simPrimCoin_liftCoin1 simulateQ_simPrimCoin_liftCoin2)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (narrowHonest restrictHonest
  simulateQ_narrowHonest specHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKey_length encode_pair_length)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (LoopInv RefuseParams SessHonestAns
  encode_prim_sessG_inr evalKernel_eq_lift_refuseCorrB0 finProg finProg_canonQueries
  finProg_eval_pure finProg_haltsStep handleProg handleProg_canonQueries
  handleProg_haltsStep_and_eval handleProg_length handleProg_pass_exec handleProg_refuse_exec
  initProg_canonQueries initProg_eval_pure initProg_haltsStep
  liftSessToPrim rRefuse refuseCorrB0Transducer regEpA regEpB shouldRefuseCorr)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecs

/-! ## §1. Unified `sessAllPrimCap`, Session Game Caps, `qPred` Ladder, Tight-Fuel Phase Specs,
& Witness-First Real-Hook Bundles -/

/-- Unified per-`SessOp` primitive answer bit-length cap (`rfl`-identical to
`SessionAllPrimCap.sessAllPrimCap`, `0` `ReductionDsl` imports). -/
@[expose] def sessAllPrimCap (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcDec => 9 * ℓ + 2 ^ 12
  | .sym .aes256CbcEnc | .sym .signalMsgEncode => 18 * ℓ + 2 ^ 14
  | .spqr .spqrChainNextKey => 1024
  | .spqr .spqrNegotiateInit | .spqr .spqrBraidSend | .spqr .spqrBraidRecv => 2 ^ 20
  | .spqr .spqrChainFromVn | .spqr .spqrChainAddEpoch => 2 ^ 23
  | .spqr _ => 2 ^ 17
  | _ => 1024

theorem sessAllPrimCap_ge_1024 (ℓ : ℕ) (o : SessOp) : 1024 ≤ sessAllPrimCap ℓ o := by
  rcases o with symOp | grpOp | spqrOp | _ | _ | curveOp | _
  · cases symOp <;> dsimp only [sessAllPrimCap] <;> omega
  · cases grpOp <;> dsimp only [sessAllPrimCap] <;> omega
  · cases spqrOp <;> dsimp only [sessAllPrimCap] <;> omega
  all_goals dsimp only [sessAllPrimCap]; omega

private theorem sessPrimTightAnsBudget_le_sessAllPrimCap (ℓ : ℕ) {Pt : Type} (pq : SessPrimQuery ℓ Pt) :
    sessPrimTightAnsBudget ℓ pq ≤ sessAllPrimCap ℓ pq.1 := by
  rcases pq with ⟨o, _⟩
  rcases o with symOp | grpOp | spqrOp | _ | _ | curveOp | _
  · cases symOp <;> dsimp only [sessPrimTightAnsBudget, sessAllPrimCap] <;> omega
  · cases grpOp <;> dsimp only [sessPrimTightAnsBudget, sessAllPrimCap] <;> omega
  · cases spqrOp <;> dsimp only [sessPrimTightAnsBudget, sessAllPrimCap] <;> omega
  · dsimp only [sessPrimTightAnsBudget, sessAllPrimCap]; omega
  · dsimp only [sessPrimTightAnsBudget, sessAllPrimCap]; omega
  · cases curveOp <;> dsimp only [sessPrimTightAnsBudget, sessAllPrimCap] <;> omega
  · dsimp only [sessPrimTightAnsBudget, sessAllPrimCap]; omega

/-- **DSL-free `ShortAnsAt` bound for `sessPrimImpl` at `fun pq => sessAllPrimCap ℓ pq.1`.** -/
theorem sessPrimImpl_shortAnsAt_allCap (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ pq a, a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam pq) →
      ShortAnsAt (sessPrimSpec ℓ Pt) (fun pq => sessAllPrimCap ℓ pq.1) pq a := by
  intro pq a ha
  have hTight := sessPrimImpl_tightShortAnsAt ℓ Pt hPt C K Dh encPt encT decT lam pq a ha
  have hLe := sessPrimTightAnsBudget_le_sessAllPrimCap ℓ pq
  unfold ShortAnsAt at hTight ⊢
  dsimp only at hTight ⊢
  omega

/-- Every `default` fallback value of `instBitCodecSessCod ℓ Pt o` encodes in `≤ 1024` bits
whenever `Pt` encodes in `≤ 512` bits (`0` `ReductionDsl` imports). -/
theorem sessPrimDefault_encode_le_1024 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (o : SessOp) :
    ((instBitCodecSessCod ℓ Pt o).encode default).length ≤ 1024 := by
  have hOpt : ∀ {α : Type} [BitCodec α], (BitCodec.encode (none : Option α)).length ≤ 1024 := by
    intro α _; rw [encode_option_none_len]; decide
  have hBool : (BitCodec.encode false).length ≤ 1024 := by rw [encode_bool_len]; decide
  have hBytes : (BitCodec.encode ([] : Bytes)).length ≤ 1024 := by rw [encode_bv8_list_len]; decide
  have hPairOpt : ∀ {α : Type} [BitCodec α],
      (BitCodec.encode (false, (none : Option α))).length ≤ 1024 := by
    intro α _; rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
  cases o with
  | sym symOp =>
      cases symOp with
      | sessionKeyPairGen =>
          change (BitCodec.encode (default : PublicKey × BitVec 256)).length ≤ 1024
          rw [encode_prod_len, encode_publicKey_len, encode_bitvec_len]; decide
      | sessionRootCreateChain | chainStep | aes256CbcDec => exact hOpt
      | deriveMsgKeys =>
          change (BitCodec.encode
            (default : BitVec 256 × BitVec 256 × BitVec 128 × BitVec 32)).length ≤ 1024
          simp only [encode_prod_len, encode_bitvec_len]; decide
      | aes256CbcEnc | signalMsgEncode => exact hBytes
      | signalMsgVerifyMac => exact hBool
      | hmacSha256Op _ | aes256EncBlock | aes256DecBlock =>
          change (BitCodec.encode (default : BitVec _)).length ≤ 1024
          rw [encode_bitvec_len]; decide
  | grp grpOp =>
      cases grpOp with
      | ptBase | ptLam | ptDh => exact (hPt default).trans (by decide)
      | ptIsZero | ptEq => exact hBool
      | ptEncBytes => exact hBytes
      | extractPrfTag =>
          change (BitCodec.encode (default : BitVec 256)).length ≤ 1024
          rw [encode_bitvec_len]; decide
      | rootExpandPrg =>
          change (BitCodec.encode (default : BitVec 256 × BitVec 256)).length ≤ 1024
          rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]; decide
  | spqr spqrOp =>
      cases spqrOp with
      | spqrV1InitOp => exact hBytes
      | spqrNegotiateInit | spqrBraidSend | spqrChainAddEpoch | spqrChainNextKey => exact hPairOpt
      | spqrBraidRecv => change ([false, false, false] : List Bool).length ≤ 1024; decide
      | spqrChainFromVn | kem768Encaps1 | kem768Encaps2 | kem768Decaps => exact hOpt
      | kem768FromSeed =>
          change (BitCodec.encode (([] : Bytes), ([] : Bytes), ([] : Bytes))).length ≤ 1024
          rw [encode_prod_len, encode_prod_len]; dsimp only; rw [encode_bv8_list_len]; decide
      | kem768ValidPk => exact hBool
  | ptEnc =>
      change (BitCodec.encode (default : PublicKey)).length ≤ 1024
      rw [encode_publicKey_len]; decide
  | ptDec => exact hOpt
  | curve curveOp => cases curveOp <;> exact hBool
  | samplePt => exact (hPt default).trans (by decide)

/-- **Unconditional `ShortAnsNonemptyAt` on `sessPrimSpec ℓ Pt`** for any `bPrim ≥ 1024`. -/
theorem shortAnsNonemptyAt_sessPrim_of_ge_1024 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hb : ∀ pq, 1024 ≤ bPrim pq) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim := by
  rintro ⟨o, x⟩
  refine ⟨default, ?_⟩
  change ShortAnsAt (sessPrimSpec ℓ Pt) bPrim ⟨o, x⟩ default
  rw [shortAnsAt_sessPrimSigma_iff]
  exact (sessPrimDefault_encode_le_1024 hPt o).trans (hb ⟨o, x⟩)

/-- **Unconditional `ShortAnsNonemptyAt` on `sessPrimSpec ℓ Pt` at `sessAllPrimCap`.** -/
theorem shortAnsNonemptyAt_sessAllPrimCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) (fun pq => sessAllPrimCap ℓ pq.1) :=
  shortAnsNonemptyAt_sessPrim_of_ge_1024 hPt (fun pq => sessAllPrimCap_ge_1024 ℓ pq.1)

/-- Scalar answer bit-cap ceiling on `Fig8G Pt ℓ` and `Fig8DFG Pt ℓ` along `q` queries at `n_red`. -/
@[expose] def sessFig8AnsMax (ℓ q n_red : ℕ) : ℕ :=
  2 * n_red + 48 * ℓ + 2 ^ 28 * (q + 2) + 2 ^ 26

/-- Scalar answer bit-cap ceiling on `FsG Pt ℓ` along `q` queries at `n_red`. -/
@[expose] def sessFsAnsMax (ℓ q n_red : ℕ) : ℕ :=
  2 * n_red + 48 * ℓ + 2 ^ 26 * (q + 2) + 2 ^ 26

/-- `n`-independent scalar answer bit-cap ceiling on `FsPubG Pt ℓ` along `q` queries. -/
@[expose] def sessPubAnsMax (ℓ q : ℕ) : ℕ :=
  48 * ℓ + 2 ^ 26 * (q + 2) + 2 ^ 25

/-- `n`-independent scalar answer bit-cap ceiling on `SlotG Pt ℓ`. -/
@[expose] def sessSlotAnsMax (ℓ : ℕ) : ℕ :=
  48 * ℓ + 2 ^ 24

/-- Per-tag encoded answer bit-length cap on `Fig8G Pt ℓ` (`rfl`-matching `LinkSlices.fig8AnsCap`):
`.tr`/`.ch` are `n`-independent `48 * ℓ + 2 ^ 25 + 2 ^ 16`, `.dl`/`.ij` are
`2 * n_red + 48 * ℓ + 2 ^ 25 + 2 ^ 16`, and `.cr` is `2 ^ 28 * (q + 2)`. -/
@[expose] def sessFig8AnsCap (ℓ q n_red : ℕ) {Pt : Type} : (Fig8G Pt ℓ).Domain → ℕ
  | .inl (.inl (.inl _)) => 48 * ℓ + 2 ^ 25 + 2 ^ 16
  | .inl (.inl (.inr _)) | .inl (.inr _) => 2 * n_red + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  | .inr _ => 2 ^ 28 * (q + 2)

/-- Per-tag encoded answer bit-length cap on `Fig8DFG Pt ℓ` (`rfl`-matching `LinkSlices.fig8DFAnsCap`):
`.tr`/`.ch` are `48 * ℓ + 2 ^ 25 + 2 ^ 16`, `.dl`/`.ij`/`.df` are
`2 * n_red + 48 * ℓ + 2 ^ 25 + 2 ^ 16`, and `.cr` is `2 ^ 28 * (q + 2)`. -/
@[expose] def sessFig8DFAnsCap (ℓ q n_red : ℕ) {Pt : Type} : (Fig8DFG Pt ℓ).Domain → ℕ
  | .inl (.inl (.inl (.inl _))) => 48 * ℓ + 2 ^ 25 + 2 ^ 16
  | .inl (.inr _) => 2 ^ 28 * (q + 2)
  | _ => 2 * n_red + 48 * ℓ + 2 ^ 25 + 2 ^ 16

/-- Per-tag encoded answer bit-length cap on `FsG Pt ℓ` (`rfl`-matching `LinkSlices.fsAnsCap`):
`.tr`/`.ch` are `48 * ℓ + 2 ^ 25`, `.cs` is `2 ^ 12`, `.cr` is `2 ^ 25 * (fsQ q + 1)`, and
`.dl`/`.ij` are `2 * n_red + 48 * ℓ + 2 ^ 25`. -/
@[expose] def sessFsAnsCap (ℓ q n_red : ℕ) {Pt : Type} : (FsG Pt ℓ).Domain → ℕ
  | .inl (.inl (.inl (.inl _))) => 48 * ℓ + 2 ^ 25
  | .inl (.inl (.inl (.inr _))) => 2 ^ 12
  | .inl (.inl (.inr _)) => 2 ^ 25 * (fsQ q + 1)
  | _ => 2 * n_red + 48 * ℓ + 2 ^ 25

/-- Per-tag `n`-independent encoded answer bit-length cap on `FsPubG Pt ℓ`, matching
`FsCodeDefs.fsPubAnsCap` (`48 * ℓ + 2 ^ 24` on `.tr`/`.ch`, `2 ^ 12` on `.cs`,
`2 ^ 25 * (fsQ q + 1)` on `.cr`, and `9 * ℓ + 2 ^ 12` on `.dl`/`.ij`). -/
@[expose] def sessPubAnsCap (ℓ q : ℕ) {Pt : Type} : (FsPubG Pt ℓ).Domain → ℕ
  | .inl (.inl (.inl (.inl _))) => 48 * ℓ + 2 ^ 24
  | .inl (.inl (.inl (.inr _))) => 2 ^ 12
  | .inl (.inl (.inr _)) => 2 ^ 25 * (fsQ q + 1)
  | _ => 9 * ℓ + 2 ^ 12

/-- Per-tag `n`-independent encoded answer bit-length cap on `SlotG Pt ℓ`, matching
`FsCodeDefs.fsSlotAnsCap` (`48 * ℓ + 2 ^ 23` on `.inl`, `9 * ℓ + 2 ^ 12` on `.inr`). -/
@[expose] def sessSlotAnsCap (ℓ : ℕ) {Pt : Type} : (SlotG Pt ℓ).Domain → ℕ
  | .inl _ => 48 * ℓ + 2 ^ 23
  | .inr _ => 9 * ℓ + 2 ^ 12

theorem sessFig8AnsCap_le_max (ℓ q n_red : ℕ) {Pt : Type} (gq : (Fig8G Pt ℓ).Domain) :
    sessFig8AnsCap ℓ q n_red gq ≤ sessFig8AnsMax ℓ q n_red := by
  rcases gq with (((_ | _) | _) | _) | _ <;>
    (dsimp only [sessFig8AnsCap, sessFig8AnsMax]; omega)

theorem sessFig8DFAnsCap_le_max (ℓ q n_red : ℕ) {Pt : Type} (gq : (Fig8DFG Pt ℓ).Domain) :
    sessFig8DFAnsCap ℓ q n_red gq ≤ sessFig8AnsMax ℓ q n_red := by
  rcases gq with ((((_ | _) | _) | _) | _) | _ <;>
    (dsimp only [sessFig8DFAnsCap, sessFig8AnsMax]; omega)

theorem sessFsAnsCap_le_max (ℓ q n_red : ℕ) {Pt : Type} (gq : (FsG Pt ℓ).Domain) :
    sessFsAnsCap ℓ q n_red gq ≤ sessFsAnsMax ℓ q n_red := by
  have hFsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  rcases gq with ((((_ | _) | _) | _) | _) | _ <;>
    (dsimp only [sessFsAnsCap, sessFsAnsMax]; omega)

theorem sessPubAnsCap_le_max (ℓ q : ℕ) {Pt : Type} (gq : (FsPubG Pt ℓ).Domain) :
    sessPubAnsCap ℓ q gq ≤ sessPubAnsMax ℓ q := by
  have hFsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  rcases gq with ((((_ | _) | _) | _) | _) | _ <;>
    (dsimp only [sessPubAnsCap, sessPubAnsMax]; omega)

theorem sessSlotAnsCap_le_max (ℓ : ℕ) {Pt : Type} (gq : (SlotG Pt ℓ).Domain) :
    sessSlotAnsCap ℓ gq ≤ sessSlotAnsMax ℓ := by
  rcases gq with _ | _ <;> (dsimp only [sessSlotAnsCap, sessSlotAnsMax]; omega)

theorem sessFig8AnsCap_pos (ℓ q n_red : ℕ) {Pt : Type} (gq : (Fig8G Pt ℓ).Domain) :
    1 ≤ sessFig8AnsCap ℓ q n_red gq := by
  rcases gq with (((_ | _) | _) | _) | _ <;>
    (dsimp only [sessFig8AnsCap]; omega)

theorem sessFig8DFAnsCap_pos (ℓ q n_red : ℕ) {Pt : Type} (gq : (Fig8DFG Pt ℓ).Domain) :
    1 ≤ sessFig8DFAnsCap ℓ q n_red gq := by
  rcases gq with ((((_ | _) | _) | _) | _) | _ <;>
    (dsimp only [sessFig8DFAnsCap]; omega)

theorem sessFsAnsCap_pos (ℓ q n_red : ℕ) {Pt : Type} (gq : (FsG Pt ℓ).Domain) :
    1 ≤ sessFsAnsCap ℓ q n_red gq := by
  rcases gq with ((((_ | _) | _) | _) | _) | _ <;>
    (dsimp only [sessFsAnsCap]; omega)

theorem sessPubAnsCap_pos (ℓ q : ℕ) {Pt : Type} (gq : (FsPubG Pt ℓ).Domain) :
    1 ≤ sessPubAnsCap ℓ q gq := by
  rcases gq with ((((_ | _) | _) | _) | _) | _ <;>
    (dsimp only [sessPubAnsCap]; omega)

theorem sessSlotAnsCap_pos (ℓ : ℕ) {Pt : Type} (gq : (SlotG Pt ℓ).Domain) :
    1 ≤ sessSlotAnsCap ℓ gq := by
  rcases gq with _ | _ <;> (dsimp only [sessSlotAnsCap]; omega)

/-- `n`-independent honest `.transmit`/`.chall` ciphertext bit-cap (`128 * ℓ + 2 ^ 27`, definitionally
equal to `ChainLink.sessionRefuseCtCap ℓ`). -/
@[expose] def sessRefuseCtCap (ℓ : ℕ) : ℕ :=
  128 * ℓ + 2 ^ 27

/-- `n`-independent send-query (`.tr`/`.ch`/`.enc`) bit-caps (`rfl`-matching `LinkSlices`). -/
@[expose] def sessSendMaxF8 (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 20
@[expose] def sessSendMaxFs (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 20 + 2 ^ 16
@[expose] def sessSendMaxPub (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 20 + 2 * 2 ^ 16
@[expose] def sessSendMaxSlot (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 20 + 3 * 2 ^ 16

/-- Intermediate and leaf game query bit-caps at Session wire bound `n_red` (`n` in L2, `nIO` in L3). -/
@[expose] def sessQueryMaxF8 (ℓ n_red : ℕ) : ℕ := 2 * n_red + 36 * ℓ + 2 ^ 22
@[expose] def sessQueryMaxFs (ℓ n_red : ℕ) : ℕ := 2 * n_red + 36 * ℓ + 2 ^ 22 + 2 ^ 16
@[expose] def sessQueryMaxPub (ℓ n_red : ℕ) : ℕ := 4 * n_red + 72 * ℓ + 2 ^ 24
@[expose] def sessQueryMaxSlot (ℓ n_red : ℕ) : ℕ := 4 * n_red + 72 * ℓ + 2 ^ 24 + 2 ^ 16
@[expose] def sessQueryMaxWire (ℓ n_red : ℕ) : ℕ := 4 * n_red + 80 * ℓ + 2 ^ 25
@[expose] def sessQueryMaxPtPrf : ℕ := 512
@[expose] def sessQueryMaxCka : ℕ := 516
@[expose] def sessQueryMaxPrng : ℕ := 1024
@[expose] def sessQueryMaxSaltPrf : ℕ := 512

/-! ### DSL-Free Intermediate Game Query Predicates (`sess*QPred`) & FS Hybrid Hop Bound -/

@[expose] def fig8QueryFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (Fig8G Pt ℓ).Domain → Prop
  | q@(.inl (.inl (.inl _))) => (BitCodec.encode q).length ≤ sessSendMaxF8 ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxF8 ℓ n_red

@[expose] def fig8EqualPubChall {Pt : Type} {ℓ : ℕ} : (Fig8G Pt ℓ).Domain → Prop
  | .inl (.inl (.inl (.inr (_, m0, m1, _)))) => m0.1 = m1.1
  | _ => True

@[expose] def fig8NatFit60 {Pt : Type} {ℓ : ℕ} : (Fig8G Pt ℓ).Domain → Prop
  | .inl (.inl (.inr (_, c))) => c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60
  | .inl (.inr (_, c)) => c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60
  | _ => True

/-- DSL-free `Fig8G` query predicate (`fig8QueryFit` ∧ `fig8EqualPubChall` ∧ `fig8NatFit60`). -/
@[expose] def sessFig8QPred {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ)
    (q : (Fig8G Pt ℓ).Domain) : Prop :=
  fig8QueryFit ℓ n_red q ∧ fig8EqualPubChall q ∧ fig8NatFit60 q

@[expose] def fig8DFQueryFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (Fig8DFG Pt ℓ).Domain → Prop
  | q@(.inl (.inl (.inl (.inl _)))) => (BitCodec.encode q).length ≤ sessSendMaxF8 ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxF8 ℓ n_red

@[expose] def fig8DFNatFit60 {Pt : Type} {ℓ : ℕ} : (Fig8DFG Pt ℓ).Domain → Prop
  | .inl (.inl (.inl (.inr (_, c)))) => c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60
  | .inl (.inl (.inr (_, c))) => c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60
  | .inr (_, c1, c2) => (c1.1.1 < 2 ^ 60 ∧ c1.2.1 < 2 ^ 60) ∧ (c2.1.1 < 2 ^ 60 ∧ c2.2.1 < 2 ^ 60)
  | _ => True

/-- DSL-free `Fig8DFG` query predicate (`fig8DFQueryFit` ∧ `fig8DFNatFit60`). -/
@[expose] def sessFig8DFQPred {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ)
    (q : (Fig8DFG Pt ℓ).Domain) : Prop :=
  fig8DFQueryFit ℓ n_red q ∧ fig8DFNatFit60 q

@[expose] def fsQueryFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (FsG Pt ℓ).Domain → Prop
  | q@(.inl (.inl (.inl (.inl _)))) => (BitCodec.encode q).length ≤ sessSendMaxFs ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxFs ℓ n_red

@[expose] def fsNatFit60 {Pt : Type} {ℓ : ℕ} : (FsG Pt ℓ).Domain → Prop
  | .inl (.inl (.inl (.inl (.inl (h, _))))) => h.1 < 2 ^ 60
  | .inl (.inl (.inl (.inl (.inr (h, _))))) => h.1 < 2 ^ 60
  | .inl (.inr (h, c)) => h.1 < 2 ^ 60 ∧ c.1 < 2 ^ 60
  | .inr (h, c) => h.1 < 2 ^ 60 ∧ c.1 < 2 ^ 60
  | _ => True

/-- DSL-free `FsG` query predicate (`fsQueryFit` ∧ `fsNatFit60`). -/
@[expose] def sessFsQPred {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ)
    (q : (FsG Pt ℓ).Domain) : Prop :=
  fsQueryFit ℓ n_red q ∧ fsNatFit60 q

@[expose] def pubQueryFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (FsPubG Pt ℓ).Domain → Prop
  | q@(.inl (.inl (.inl (.inl _)))) => (BitCodec.encode q).length ≤ sessSendMaxPub ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxPub ℓ n_red

@[expose] def pubNatFit60 {Pt : Type} {ℓ : ℕ} : (FsPubG Pt ℓ).Domain → Prop
  | .inl (.inl (.inl (.inl (.inl (a, _))))) => a.1.1 < 2 ^ 60
  | .inl (.inl (.inl (.inl (.inr (a, _))))) => a.1.1 < 2 ^ 60
  | .inl (.inr (a, c)) => a.1.1 < 2 ^ 60 ∧ c.1 < 2 ^ 60
  | .inr (a, c) => a.1.1 < 2 ^ 60 ∧ c.1 < 2 ^ 60
  | _ => True

/-- Component-pair length bound on `FsPubG` `.dl`/`.ij` queries `(a, c)`: since `pubRed` extracts
`a.2 = lPubOf c.2` from incoming `FsG` queries of length `≤ sessQueryMaxFs ℓ n_red`, `a` and `c`
each stay `≤ 2 * n_red + ...` individually (avoiding `4 * n_red` blowup in downstream `multiRed`). -/
@[expose] def pubPairFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (FsPubG Pt ℓ).Domain → Prop
  | .inl (.inr (a, c)) =>
      (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15 ∧
      (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red
  | .inr (a, c) =>
      (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15 ∧
      (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red
  | _ => True

/-- DSL-free `FsPubG` query predicate (`pubQueryFit` ∧ `pubNatFit60` ∧ `pubPairFit`). -/
@[expose] def sessPubQPred {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ)
    (q : (FsPubG Pt ℓ).Domain) : Prop :=
  pubQueryFit ℓ n_red q ∧ pubNatFit60 q ∧ pubPairFit ℓ n_red q

@[expose] def slotQueryFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (SlotG Pt ℓ).Domain → Prop
  | q@(.inl _) => (BitCodec.encode q).length ≤ sessSendMaxSlot ℓ
  | q => (BitCodec.encode q).length ≤ sessQueryMaxSlot ℓ n_red

@[expose] def slotNatFit60 {Pt : Type} {ℓ : ℕ} : (SlotG Pt ℓ).Domain → Prop
  | .inl (a, _) => a.1 < 2 ^ 60 ∧ a.2.1.1 < 2 ^ 60
  | .inr (a, _) => a.1 < 2 ^ 60 ∧ a.2.1.1 < 2 ^ 60

/-- Component-pair length bound on `SlotG` `.dec (a, c)` queries: `a` and `c` each stay
`≤ 2 * n_red + ...` individually (propagated from `pubPairFit` by `multiRed` and preserved by
`slotSaltRed` / `slotWireRed`). -/
@[expose] def slotPairFit {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ) : (SlotG Pt ℓ).Domain → Prop
  | .inr (a, c) =>
      (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 16 ∧
      (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red
  | .inl _ => True

/-- DSL-free `SlotG` query predicate (`slotQueryFit` ∧ `slotNatFit60` ∧ `slotPairFit`). -/
@[expose] def sessSlotQPred {Pt : Type} [BitCodec Pt] (ℓ n_red : ℕ)
    (q : (SlotG Pt ℓ).Domain) : Prop :=
  slotQueryFit ℓ n_red q ∧ slotNatFit60 q ∧ slotPairFit ℓ n_red q

theorem sessFsQPred_encode_le {Pt : Type} [BitCodec Pt] {ℓ n_red : ℕ}
    {q : (FsG Pt ℓ).Domain} (h : sessFsQPred ℓ n_red q) :
    (BitCodec.encode q).length ≤ sessQueryMaxFs ℓ n_red := by
  have h1 := h.1
  rcases q with ((((_ | _) | _) | _) | _) | _ <;>
    (simp only [fsQueryFit, sessSendMaxFs, sessQueryMaxFs] at h1 ⊢; omega)

theorem sessPubQPred_encode_le {Pt : Type} [BitCodec Pt] {ℓ n_red : ℕ}
    {q : (FsPubG Pt ℓ).Domain} (h : sessPubQPred ℓ n_red q) :
    (BitCodec.encode q).length ≤ sessQueryMaxPub ℓ n_red := by
  have h1 := h.1
  rcases q with ((((_ | _) | _) | _) | _) | _ <;>
    (simp only [pubQueryFit, sessSendMaxPub, sessQueryMaxPub] at h1 ⊢; omega)

theorem sessSlotQPred_encode_le {Pt : Type} [BitCodec Pt] {ℓ n_red : ℕ}
    {q : (SlotG Pt ℓ).Domain} (h : sessSlotQPred ℓ n_red q) :
    (BitCodec.encode q).length ≤ sessQueryMaxSlot ℓ n_red := by
  have h1 := h.1
  rcases q with _ | _ <;>
    (simp only [slotQueryFit, sessSendMaxSlot, sessQueryMaxSlot] at h1 ⊢; omega)

/-- Every FS-AEAD hybrid hop index `slotToHybridHopIndex qR j` (`j < fsSlotCount qR`) satisfies
`< 2 * (qR + maxForwardJumps + 2)`. -/
theorem slotToHybridHopIndex_lt_fsHopBound {qR j : ℕ} (hj : j < fsSlotCount qR) :
    slotToHybridHopIndex qR j < 2 * (qR + maxForwardJumps + 2) := by
  have hmfj : maxForwardJumps = 25000 := rfl
  unfold fsSlotCount slotToHybridHopIndex at *
  split_ifs at * <;> omega

/-! ### Per-Layer Phase Time Budgets (`sessPhaseTime*`) -/

/-- Parametric 1-stage Session phase time budget with linear wire slope
`k_io * (qF + 1) * (n_red + 1)`. -/
@[expose] def sessPhaseTimeK (k_io ℓ q qF c_map n_red : ℕ) : ℕ :=
  65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
    k_io * (qF + 1) * (n_red + 1) + 1024

/-- Standard 1-stage Session phase time budget (`s1`, `s3`, `s4`: `1024 * (qF + 1) * (n_red + 1)`
linear wire slope, `8 * 2 ^ 40 * (q + 3) ^ 2` state-scan quadratic slack, and
`2 ^ 24 * (q + 2) * (ℓ + 1)` SPQR/message-length slack). -/
@[expose] def sessPhaseTimeStd (ℓ q qF c_map n_red : ℕ) : ℕ :=
  65536 * c_map + 8 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
    1024 * (qF + 1) * (n_red + 1) + 1024

/-- `pubRed` (`s2`) 1-stage phase time budget (`830 * (qF + 1) * (n_red + 1)` linear wire slope). -/
@[expose] def sessPhaseTimePub (ℓ q qF c_map n_red : ℕ) : ℕ :=
  65536 * c_map + 2 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
    830 * (qF + 1) * (n_red + 1) + 1024

/-- `multiRed` / `multiRedAuth` (`s2`) shared-fuel 2-stage phase time budget
(`1100 * (qF + 1) * (n_red + 1)` linear wire slope on `tInit + qF * max tPre tPost + tRes + tCD + tFin`). -/
@[expose] def sessPhaseTimeMulti (ℓ q qF c_map n_red : ℕ) : ℕ :=
  65536 * c_map + 2 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
    1100 * (qF + 1) * (n_red + 1) + 1024

/-- `slotSaltRed` / `lSaltRed` / `slotWireRed` / `lWireRed` (`s2`) 1-stage phase time budget
(`1030 * (qF + 1) * (n_red + 1)` linear wire slope, strictly above `ramQueryIOK = 1024`). -/
@[expose] def sessPhaseTimeSlot (ℓ q qF c_map n_red : ℕ) : ℕ :=
  65536 * c_map + 2 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
    1030 * (qF + 1) * (n_red + 1) + 1024

/-- `prgRedZero` / `prgRedAuth` (`s2` leaf at depth 6) 2-stage phase time budget
(`2048 * (qF + 1) * (n_red + 1)` linear wire slope). -/
@[expose] def sessPhaseTimePrg2 (ℓ q qF c_map n_red : ℕ) : ℕ :=
  65536 * c_map + 2 * 2 ^ 40 * (q + 3) ^ 2 + 2 ^ 24 * (q + 2) * (ℓ + 1) +
    2048 * (qF + 1) * (n_red + 1) + 2048

/-- Every game query emitted by `oa : OracleComp (unifSpec + G) α` satisfies `qPred` and encodes in
`≤ n` bits. -/
@[expose] def AllGameQueriesWhere {ι : Type} {G : OracleSpec.{0, 0} ι} [BitCodec G.Domain]
    (n : ℕ) (qPred : G.Domain → Prop) {α : Type} (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ rec => match q with
      | .inl _ => ∀ r, rec r
      | .inr gq => qPred gq ∧ (BitCodec.encode gq).length ≤ n ∧ ∀ a, rec a)
    oa

/-- Replace a 1-stage transducer's outer fuel fields with tight constant fuels `(tInit, tStep, tFin)`
(`tStepK = []`), keeping `(r, initP, handleP, finishP)` identical. -/
@[expose] def tighten1 (R : OracleRAMTransducer) (tInit tStep tFin : ℕ) : OracleRAMTransducer where
  r := R.r
  initP := R.initP
  handleP := R.handleP
  finishP := R.finishP
  tInit := tInit
  tStep := tStep
  tFin := tFin
  tStepK := []

/-- Replace a 2-stage transducer's outer fuel fields with tight constant fuels
`(tInit, tPre, tRes, tPost, tCD, tFin)` (`tPreK = []`, `tPostK = []`). -/
@[expose] def tighten2 (R : TwoStageRAMTransducer)
    (tInit tPre tRes tPost tCD tFin : ℕ) : TwoStageRAMTransducer where
  r := R.r
  initP := R.initP
  handlePreP := R.handlePreP
  chDoneP := R.chDoneP
  resumeP := R.resumeP
  handlePostP := R.handlePostP
  finishP := R.finishP
  tInit := tInit
  tPre := tPre
  tCD := tCD
  tRes := tRes
  tPost := tPost
  tFin := tFin
  tPreK := []
  tPostK := []

/-- Canonical answer-length & round-trip postcondition (right-associated with `rest`) for an inner
game query `gq : G_in.Domain`. -/
abbrev GameAnsOK {ιG : Type} (G_in : OracleSpec ιG)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    (ansG_in : G_in.Domain → ℕ) (gq : G_in.Domain) (outBits : List Bool) (rest : Prop) : Prop :=
  outBits.length ≤ ansG_in gq ∧
    BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ : Σ q', G_in.Range q') =
      BitCodec.encode gq ++ outBits ∧
    rest

/-- Bundled halts + canonical-query + `StagePhaseQBound` triple for a Session assumption phase. -/
abbrev AdvPhaseOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ιW : Type} (G_out : OracleSpec ιW)
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (w n_out : ℕ) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : G_out.Domain → ℕ)
    (qPredOut : G_out.Domain → Prop) {r : ℕ} (P : RAMProgram r) (t : ℕ) (Q : PhaseQSpec)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (inp : List Bool) : Prop :=
  RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w P t Q.qTotal (bankSz w)
      (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) post snap inp ∧
    RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + G_out) w
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) G_out n_out qPredOut) P t
      (ansBudgetSum bPrim ansG_out) snap inp ∧
    StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out P t Q snap inp

/-- Bundled halts + canonical-query + `CoinPhaseQBound` triple for a Session coin/PRG phase. -/
abbrev CoinPhaseOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) {r : ℕ} (P : RAMProgram r) (t : ℕ)
    (Q : CoinPhaseQSpec) (post : List Bool → RAMSnapshot r → Prop)
    (snap : RAMSnapshot r) (inp : List Bool) : Prop :=
  RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w P t Q.qPrim (bankSz w) bPrim
      (fun s => ∀ a ∈ s, a < bankSz w) post snap inp ∧
    RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
      (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
        qbs = BitCodec.encode pq ∧ rawLen = qbs.length) P t bPrim snap inp ∧
    CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim P t Q snap inp

/-- Shared 2-stage pre-handler postcondition (`true :: _` resumes into `Q_res`, `false :: _` / `[]`
continues in `InvPre`). -/
abbrev TwoStagePrePost {ιG : Type} (G_in : OracleSpec ιG)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    (ansG_in : G_in.Domain → ℕ) {r : ℕ} (gq : G_in.Domain)
    (InvPre' : RAMSnapshot r → Prop) (onRes : RAMSnapshot r → Prop) :
    List Bool → RAMSnapshot r → Prop :=
  fun outBits snap' =>
    match outBits with
    | true :: _ => onRes snap'
    | false :: respBits => GameAnsOK G_in ansG_in gq respBits (InvPre' snap')
    | [] =>
        ([] : List Bool).length ≤ ansG_in gq ∧
        BitCodec.encode (⟨gq, (gameOf G_in).decR gq []⟩ : Σ q', G_in.Range q') =
          BitCodec.encode gq ∧
        InvPre' snap'

/-- Semantic `qOut` query-bound property for a 1-stage assumption transducer `R`. -/
abbrev Adv1QOutSem (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} (G_in : OracleSpec ιG) (G_out : OracleSpec ιW)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (n_in : ℕ) (ansG_out : G_out.Domain → ℕ) (In aIn : Type) [BitCodec In] [BitCodec aIn]
    (dA : aIn) (w qF qOut : ℕ) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R : OracleRAMTransducer) (qPredIn : G_in.Domain → Prop)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) : Prop :=
  (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
  ∀ (A : aIn → OracleComp (unifSpec + G_in) Bool),
    (∀ a, IsQueryBoundP (A a) (fun q => q.isRight = true) qF) →
    (∀ a, AllGameQueriesWhere n_in qPredIn (A a)) →
    ∀ (x dIn : In), (BitCodec.encode x).length ≤ 4096 →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
          (simulateQ (simPrimAdv primImpl G_out)
            (R.evalKernel w RAMMacros.none (advWire ℓ Pt G_out (gameOf G_in) dIn dA) A x qF)))
        (fun q => q.isRight = true) qOut

/-- Semantic `qOut` query-bound property for a 2-stage assumption transducer `R`. -/
abbrev Adv2QOutSem (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} (G_in : OracleSpec ιG) (G_out : OracleSpec ιW)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (n_in : ℕ) (ansG_out : G_out.Domain → ℕ) (In : Type) [BitCodec In]
    (w qF qOut : ℕ) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R : TwoStageRAMTransducer) (qPredIn : G_in.Domain → Prop)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) : Prop :=
  (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
  ∀ (A : Unit → OracleComp (unifSpec + G_in) Bool),
    IsQueryBoundP (A ()) (fun q => q.isRight = true) qF →
    AllGameQueriesWhere n_in qPredIn (A ()) →
    ∀ (x dIn : In), (BitCodec.encode x).length ≤ 4096 →
      let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
          (simulateQ (simPrimAdv primImpl G_out)
            (R.eval1Kernel w RAMMacros.none ws A x qF >>=
              fun r => R.eval2Kernel w RAMMacros.none ws r.2 () qF)))
        (fun q => q.isRight = true) qOut

/-- Reducible shorthand for the per-query step-fuel lower bound shared across 1- and 2-stage specs. -/
abbrev StageStepFuelLe {ιG : Type} (G_in : OracleSpec ιG)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    (n_in w tStep tBase : ℕ) (tK : List ℕ) (qPredIn : G_in.Domain → Prop) : Prop :=
  ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
    tStep ≤ stepFuel w tBase tK (gameOf G_in) gq

/-- Validated Session phase specification for a 1-stage assumption transducer `R` (`runAdv`) from
source game `G_in` (`ansG_in`, query cap `n_in`, query predicate `qPredIn`) into
`sessPrimSpec ℓ Pt + G_out` (`ansG_out`, query cap `n_out`, query predicate `qPredOut`). -/
structure SessAdv1Spec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} (G_in : OracleSpec ιG) (G_out : OracleSpec ιW)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ)
    (ansG_out : G_out.Domain → ℕ) (n_out : ℕ)
    (In aIn : Type) [BitCodec In] [BitCodec aIn]
    (dA : aIn) (paMode : PassAInMode)
    (w n_red qF qOut c_map tBudget : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R : OracleRAMTransducer)
    (qPredIn : G_in.Domain → Prop := fun _ => True)
    (qPredOut : G_out.Domain → Prop := fun _ => True)
    (ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop := fun _ _ => True)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  hr_lo : 6 ≤ R.r
  hr_hi : R.r ≤ 256
  hProgBits : ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP ≤ 2 ^ 55
  hProgLen : R.initP.length + R.handleP.length + R.finishP.length ≤ 2 ^ 42
  hQOutSem : Adv1QOutSem ℓ Pt G_in G_out n_in ansG_out In aIn dA w qF qOut primImpl R qPredIn bPrim
  hPhases :
    ∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : PhaseQSpec)
      (Inv : In → ℕ → RAMSnapshot R.r → Prop),
      tInit ≤ R.tInit ∧ StageStepFuelLe G_in n_in w tStep R.tStep R.tStepK qPredIn ∧ tFin ≤ R.tFin ∧
      tInit + qF * tStep + tFin ≤ tBudget ∧
      Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map ∧
      Q_init.qGame ≤ 4 ∧ Q_step.qGame ≤ 2 ∧ Q_fin.qGame ≤ 4 ∧
      Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
      Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
        64 * c_map + 4 * (qF + 1) * (n_red + 1) ∧
      (∀ x : In, (BitCodec.encode x).length ≤ 4096 →
        AdvPhaseOK ℓ Pt G_out w n_out bPrim ansG_out qPredOut R.initP tInit Q_init
          (fun aBits snap₀ =>
            (match paMode with
              | .unitAIn => BitCodec.encode ((nativeWire dA).decodeOut aBits) = []
              | .slotAIn aLen =>
                  aBits.length = aLen ∧ aBits = BitCodec.encode ((nativeWire dA).decodeOut aBits)) ∧
            Inv x qF snap₀)
          (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv x (fuel + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            AdvPhaseOK ℓ Pt G_out w n_out bPrim ansG_out qPredOut R.handleP tStep Q_step
              (fun outBits snap' =>
                GameAnsOK G_in ansG_in gq outBits
                  (ansPredIn gq ((gameOf G_in).decR gq outBits) ∧ Inv x fuel snap'))
              snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv x fuel snap → ∀ b : Bool,
          AdvPhaseOK ℓ Pt G_out w n_out bPrim ansG_out qPredOut R.finishP tFin Q_fin
            (fun _ _ => True) snap [b]))

/-- Validated Session phase specification for a 2-stage assumption transducer `R` (`runAdv2`:
`multiRed`, `multiRedAuth`), using shared pre/post fuel `tInit + qF * max tPre tPost + tRes + tCD + tFin ≤ tBudget`. -/
structure SessAdv2Spec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} (G_in : OracleSpec ιG) (G_out : OracleSpec ιW)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ)
    (ansG_out : G_out.Domain → ℕ) (n_out : ℕ)
    (In : Type) [BitCodec In]
    (w n_red qF qOut c_map tBudget : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R : TwoStageRAMTransducer)
    (qPredIn : G_in.Domain → Prop := fun _ => True)
    (qPredOut : G_out.Domain → Prop := fun _ => True)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  hr_lo : 6 ≤ R.r
  hr_hi : R.r ≤ 256
  hProgBits :
    ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
      ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP ≤ 2 ^ 55
  hProgLen :
    R.initP.length + R.handlePreP.length + R.resumeP.length +
      R.handlePostP.length + R.chDoneP.length + R.finishP.length ≤ 2 ^ 42
  hQOutSem : Adv2QOutSem ℓ Pt G_in G_out n_in ansG_out In w qF qOut primImpl R qPredIn bPrim
  hPhases :
    ∃ (tInit tPre tRes tPost tCD tFin : ℕ)
      (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
      (InvPre InvPost : In → ℕ → RAMSnapshot R.r → Prop)
      (InvFin : In → RAMSnapshot R.r → Prop),
      tInit ≤ R.tInit ∧ StageStepFuelLe G_in n_in w tPre R.tPre R.tPreK qPredIn ∧ tRes ≤ R.tRes ∧
      StageStepFuelLe G_in n_in w tPost R.tPost R.tPostK qPredIn ∧ tCD ≤ R.tCD ∧ tFin ≤ R.tFin ∧
      tInit + qF * max tPre tPost + tRes + tCD + tFin ≤ tBudget ∧
      Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
        Q_cd.qPrim + Q_fin.qPrim ≤ c_map ∧
      Q_init.qGame ≤ 4 ∧ Q_pre.qGame ≤ 2 ∧ Q_res.qGame ≤ 2 ∧
      Q_post.qGame ≤ 2 ∧ Q_cd.qGame ≤ 4 ∧ Q_fin.qGame ≤ 4 ∧
      Q_init.bPrimWords ≤ 512 ∧ Q_pre.bPrimWords ≤ 512 ∧ Q_res.bPrimWords ≤ 512 ∧
      Q_post.bPrimWords ≤ 512 ∧ Q_cd.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
      Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
        qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
        64 * c_map + 4 * (qF + 1) * (n_red + 1) ∧
      (∀ x : In, (BitCodec.encode x).length ≤ 4096 →
        AdvPhaseOK ℓ Pt G_out w n_out bPrim ansG_out qPredOut R.initP tInit Q_init
          (fun _ snap₀ => InvPre x qF snap₀) (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
        (∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r), InvPre x (fuel₁' + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            AdvPhaseOK ℓ Pt G_out w n_out bPrim ansG_out qPredOut R.handlePreP tPre Q_pre
              (TwoStagePrePost G_in ansG_in gq (InvPre x fuel₁') (fun snap' =>
                AdvPhaseOK ℓ Pt G_out w n_out bPrim ansG_out qPredOut R.resumeP tRes Q_res
                  (fun respBits snap₁ => GameAnsOK G_in ansG_in gq respBits (InvPost x qF snap₁))
                  snap' []))
              snap (BitCodec.encode gq)) ∧
        (∀ (fuel₂' : ℕ) (snap : RAMSnapshot R.r), InvPost x (fuel₂' + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            AdvPhaseOK ℓ Pt G_out w n_out bPrim ansG_out qPredOut R.handlePostP tPost Q_post
              (fun outBits snap' => GameAnsOK G_in ansG_in gq outBits (InvPost x fuel₂' snap'))
              snap (BitCodec.encode gq)) ∧
        (∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r), InvPre x fuel₁ snap → ∀ b : Bool,
          AdvPhaseOK ℓ Pt G_out w n_out bPrim ansG_out qPredOut R.chDoneP tCD Q_cd
            (fun _ snap' => InvFin x snap') snap [b]) ∧
        (∀ (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost x fuel₂ snap → InvFin x snap) ∧
        (∀ (snap : RAMSnapshot R.r), InvFin x snap → ∀ b : Bool,
          AdvPhaseOK ℓ Pt G_out w n_out bPrim ansG_out qPredOut R.finishP tFin Q_fin
            (fun _ _ => True) snap [b]))

/-- Validated Session phase specification for a 1-stage PRG distinguisher `R` (`runCoin`:
`hop2PrgRedK`, `epoch0Red`, `uniformStartRed`). -/
structure SessCoin1Spec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} (G_in : OracleSpec ιG)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ)
    (In : Type) [BitCodec In]
    (w n_red qF c_map tBudget : ℕ) (R : OracleRAMTransducer)
    (qPredIn : G_in.Domain → Prop := fun _ => True)
    (ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop := fun _ _ => True)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  hr_lo : 6 ≤ R.r
  hr_hi : R.r ≤ 256
  hProgBits : ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP ≤ 2 ^ 55
  hProgLen : R.initP.length + R.handleP.length + R.finishP.length ≤ 2 ^ 42
  hPhases :
    ∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
      (Inv : In → ℕ → RAMSnapshot R.r → Prop),
      tInit ≤ R.tInit ∧ StageStepFuelLe G_in n_in w tStep R.tStep R.tStepK qPredIn ∧ tFin ≤ R.tFin ∧
      tInit + qF * tStep + tFin ≤ tBudget ∧
      Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map ∧
      Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
      Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
        64 * c_map + 4 * (qF + 1) * (n_red + 1) ∧
      (∀ x : In, (BitCodec.encode x).length ≤ 4096 →
        CoinPhaseOK ℓ Pt w bPrim R.initP tInit Q_init
          (fun _ snap₀ => Inv x qF snap₀) (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv x (fuel + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            CoinPhaseOK ℓ Pt w bPrim R.handleP tStep Q_step
              (fun outBits snap' =>
                GameAnsOK G_in ansG_in gq outBits
                  (ansPredIn gq ((gameOf G_in).decR gq outBits) ∧ Inv x fuel snap'))
              snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv x fuel snap → ∀ b : Bool,
          CoinPhaseOK ℓ Pt w bPrim R.finishP tFin Q_fin (fun _ _ => True) snap [b]))

/-- Validated Session phase specification for a 2-stage PRG distinguisher `R` (`runCoin2`:
`prgRedZero`, `prgRedAuth`). -/
structure SessCoin2Spec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} (G_in : OracleSpec ιG)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ)
    (In : Type) [BitCodec In]
    (w n_red qF c_map tBudget : ℕ) (R : TwoStageRAMTransducer)
    (qPredIn : G_in.Domain → Prop := fun _ => True)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  hr_lo : 6 ≤ R.r
  hr_hi : R.r ≤ 256
  hProgBits :
    ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
      ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP ≤ 2 ^ 55
  hProgLen :
    R.initP.length + R.handlePreP.length + R.resumeP.length +
      R.handlePostP.length + R.chDoneP.length + R.finishP.length ≤ 2 ^ 42
  hPhases :
    ∃ (tInit tPre tRes tPost tCD tFin : ℕ)
      (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
      (InvPre InvPost : In → ℕ → RAMSnapshot R.r → Prop)
      (InvFin : In → RAMSnapshot R.r → Prop),
      tInit ≤ R.tInit ∧ StageStepFuelLe G_in n_in w tPre R.tPre R.tPreK qPredIn ∧ tRes ≤ R.tRes ∧
      StageStepFuelLe G_in n_in w tPost R.tPost R.tPostK qPredIn ∧ tCD ≤ R.tCD ∧ tFin ≤ R.tFin ∧
      tInit + qF * tPre + tRes + qF * tPost + tCD + tFin ≤ tBudget ∧
      Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
        Q_cd.qPrim + Q_fin.qPrim ≤ c_map ∧
      Q_init.bPrimWords ≤ 512 ∧ Q_pre.bPrimWords ≤ 512 ∧ Q_res.bPrimWords ≤ 512 ∧
      Q_post.bPrimWords ≤ 512 ∧ Q_cd.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
      Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
        qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
        64 * c_map + 4 * (qF + 1) * (n_red + 1) ∧
      (∀ x : In, (BitCodec.encode x).length ≤ 4096 →
        CoinPhaseOK ℓ Pt w bPrim R.initP tInit Q_init
          (fun _ snap₀ => InvPre x qF snap₀) (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
        (∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r), InvPre x (fuel₁' + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            CoinPhaseOK ℓ Pt w bPrim R.handlePreP tPre Q_pre
              (TwoStagePrePost G_in ansG_in gq (InvPre x fuel₁') (fun snap' =>
                CoinPhaseOK ℓ Pt w bPrim R.resumeP tRes Q_res
                  (fun respBits snap₁ => GameAnsOK G_in ansG_in gq respBits (InvPost x qF snap₁))
                  snap' []))
              snap (BitCodec.encode gq)) ∧
        (∀ (fuel₂' : ℕ) (snap : RAMSnapshot R.r), InvPost x (fuel₂' + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            CoinPhaseOK ℓ Pt w bPrim R.handlePostP tPost Q_post
              (fun outBits snap' => GameAnsOK G_in ansG_in gq outBits (InvPost x fuel₂' snap'))
              snap (BitCodec.encode gq)) ∧
        (∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r), InvPre x fuel₁ snap → ∀ b : Bool,
          CoinPhaseOK ℓ Pt w bPrim R.chDoneP tCD Q_cd (fun _ snap' => InvFin x snap') snap [b]) ∧
        (∀ (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost x fuel₂ snap → InvFin x snap) ∧
        (∀ (snap : RAMSnapshot R.r), InvFin x snap → ∀ b : Bool,
          CoinPhaseOK ℓ Pt w bPrim R.finishP tFin Q_fin (fun _ _ => True) snap [b]))

/-- Reducible shorthand for unit-input (`((IdentityKey × IdentityKey) × Unit)`, `.unitAIn`)
`SessAdv1Spec` fields inside `SessionRedsPhaseSpecs`. -/
abbrev SessAdvUnitSpec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} (G_in : OracleSpec ιG) (G_out : OracleSpec ιW)
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (ansG_in : G_in.Domain → ℕ) (n_in : ℕ) (ansG_out : G_out.Domain → ℕ) (n_out : ℕ)
    (w n_red qF qOut c_map tBudget : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (R : OracleRAMTransducer)
    (qPredIn : G_in.Domain → Prop) (qPredOut : G_out.Domain → Prop)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop := fun _ _ => True) : Prop :=
  SessAdv1Spec ℓ Pt G_in G_out ansG_in n_in ansG_out n_out
    ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
    w n_red qF qOut c_map tBudget primImpl R qPredIn qPredOut ansPredIn bPrim

/-- Reducible shorthand for `Fig8G -> G_out` fields in `SessionRedsPhaseSpecs`. -/
abbrev Fig8AdvSpec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιW : Type} (G_out : OracleSpec ιW)
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (ansG_out : G_out.Domain → ℕ) (n_out w n_red qep q qOut : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (R : OracleRAMTransducer)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (tBudget : ℕ := sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
    (qPredOut : G_out.Domain → Prop := fun _ => True) : Prop :=
  SessAdvUnitSpec ℓ Pt (Fig8G Pt ℓ) G_out
    (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red) ansG_out n_out
    w n_red q qOut (ratchetCostBudgetN q (qep + 1)) tBudget
    primImpl R (sessFig8QPred ℓ n_red) qPredOut bPrim

/-- Reducible shorthand for `Fig8DFG -> G_out` fields in `SessionRedsPhaseSpecs`. -/
abbrev Fig8DFAdvSpec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιW : Type} (G_out : OracleSpec ιW)
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (ansG_out : G_out.Domain → ℕ) (n_out w n_red qep q qOut : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (R : OracleRAMTransducer)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (tBudget : ℕ := sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
    (qPredOut : G_out.Domain → Prop := fun _ => True) : Prop :=
  SessAdvUnitSpec ℓ Pt (Fig8DFG Pt ℓ) G_out
    (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red) ansG_out n_out
    w n_red q qOut (ratchetCostBudgetN q (qep + 1)) tBudget
    primImpl R (sessFig8DFQPred ℓ n_red) qPredOut bPrim

/-- Reducible shorthand for `SlotG -> G_out` fields in `SessionRedsPhaseSpecs`. -/
abbrev SlotAdvSpec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    {ιW : Type} (G_out : OracleSpec ιW)
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (ansG_out : G_out.Domain → ℕ) (n_out w n_red qep q : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (R : OracleRAMTransducer)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (qPredOut : G_out.Domain → Prop := fun _ => True) : Prop :=
  SessAdvUnitSpec ℓ Pt (SlotG Pt ℓ) G_out (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
    ansG_out n_out w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
    (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
    primImpl R (sessSlotQPred ℓ n_red) qPredOut bPrim

abbrev FsPrg2Spec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (w n_red qep q : ℕ) (R : TwoStageRAMTransducer)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) : Prop :=
  SessCoin2Spec ℓ Pt (FsPubG Pt ℓ) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
    ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) w n_red (fsQ q)
    (fsRatchetCostBudgetN (fsQ q) (qep + 1))
    (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
    R (sessPubQPred ℓ n_red) bPrim

abbrev FsMulti2Spec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (w n_red qep q : ℕ) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R : TwoStageRAMTransducer) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) : Prop :=
  SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ)
    (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
    ((IdentityKey × IdentityKey) × Unit) w n_red (fsQ q) (fsQ q)
    (fsRatchetCostBudgetN (fsQ q) (qep + 1))
    (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
    primImpl R (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red) bPrim

abbrev SessCoinStdSpec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (w n_red qep q nAns_sess : ℕ) (R : OracleRAMTransducer)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) : Prop :=
  SessCoin1Spec ℓ Pt (SessG ℓ) (fun _ => nAns_sess) n_red
    ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) w n_red q
    (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
    R (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim

/-- **Complete 34-reduction phase-spec bundle (`SessionRedsPhaseSpecs`)** on an `(idA, idB)`-independent
`D : SessionRAMReds` at `(ℓ, w, n_red, qep, q)`. -/
structure SessionRedsPhaseSpecs (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (w n_red qep q : ℕ) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (D : SessionRAMReds)
    (nAns_sess : ℕ := sessionGameAnsBound ℓ qep n_red)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  spkLeakRed :
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt) (fun _ => nAns_sess) n_red
      ptPrfAnsBudget sessQueryMaxPtPrf ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q (q + 1) (spkHopBudgetN q qep ℓ) (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl D.spk.spkLeakRed (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  spkLeakRedU :
    SessAdv1Spec ℓ Pt (PtPrfG Pt) (PtPrfG Pt) ptPrfAnsBudget sessQueryMaxPtPrf
      ptPrfAnsBudget sessQueryMaxPtPrf Unit (BitVec 256) (0 : BitVec 256) (.slotAIn 256)
      w n_red (q + 1) (q + 1) (spkLeakRedUBudgetN q)
      (sessPhaseTimeStd ℓ q (q + 1) (spkLeakRedUBudgetN q) n_red)
      primImpl D.spk.spkLeakRedU (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  hop2PrgRedK : ∀ j < spkSwapHybridCount,
    SessCoin1Spec ℓ Pt (SessG ℓ) (fun _ => nAns_sess) n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256)))
      w n_red q (spkHopBudgetN q qep ℓ) (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      (D.spk.hop2PrgRedK j) (fun _ => True) (fun _ _ => True) bPrim
  hop2PrfRedK : ∀ j < spkSwapHybridCount,
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt) (fun _ => nAns_sess) n_red
      ptPrfAnsBudget sessQueryMaxPtPrf ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q q (spkHopBudgetN q qep ℓ) (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl (D.spk.hop2PrfRedK j) (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  challSim :
    Fig8AdvSpec ℓ Pt (Fig8G Pt ℓ) (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red) w n_red qep q q
      primImpl D.fig8.challSim bPrim
      (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) (sessFig8QPred ℓ n_red)
  privRedB : ∀ i < qep + 2,
    Fig8AdvSpec ℓ Pt (Fig8G Pt ℓ) (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red) w n_red qep q q
      primImpl (D.fig8.privRedB i) bPrim
      (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) (sessFig8QPred ℓ n_red)
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2),
    Fig8AdvSpec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (min (2 * q) (q + 2))
      primImpl (D.fig8.redCKAAuth tL) bPrim
  redPRNGAuth : ∀ (tL : Option ℕ) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    Fig8AdvSpec ℓ Pt (PrngG Pt) prngAnsBudget sessQueryMaxPrng w n_red qep q
      (min (2 + 2 * q) (q + 3)) primImpl (D.fig8.redPRNGAuth tL t) bPrim
  redFSAuth : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) → j ≤ q →
    Fig8AdvSpec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red) w n_red qep q
      (fsQ q) primImpl (D.fig8.redFSAuth stage la j tL t) bPrim
      (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) (sessFsQPred ℓ n_red)
  redCKAPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Fig8AdvSpec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (min (2 * q) (q + 2))
      primImpl (D.fig8.redCKAPriv tL i) bPrim
  redCKAPrivU : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Fig8AdvSpec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (min (2 * q) (q + 2))
      primImpl (D.fig8.redCKAPrivU tL i) bPrim
  redPRNGPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Fig8AdvSpec ℓ Pt (PrngG Pt) prngAnsBudget sessQueryMaxPrng w n_red qep q
      (min (2 + 2 * q) (min (q + 3) (2 * (qep + 1) + 2))) primImpl (D.fig8.redPRNGPriv tL i) bPrim
  redFSPriv : ∀ i < qep + 2,
    Fig8AdvSpec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red) w n_red qep q
      (fsQ q) primImpl (D.fig8.redFSPriv i) bPrim
      (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) (sessFsQPred ℓ n_red)
  redFSPrivCoin : ∀ i < qep + 2,
    Fig8AdvSpec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red) w n_red qep q
      (fsQ q) primImpl (D.fig8.redFSPrivCoin i) bPrim
      (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) (sessFsQPred ℓ n_red)
  pubRed :
    SessAdvUnitSpec ℓ Pt (FsG Pt ℓ) (FsPubG Pt ℓ)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red) (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePub ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl D.fs.pubRed (sessFsQPred ℓ n_red) (sessPubQPred ℓ n_red) bPrim
  prgRedZero : ∀ m < 2 * (fsQ q + maxForwardJumps + 2), FsPrg2Spec ℓ Pt w n_red qep q (D.fs.prgRedZero m) bPrim
  multiRed : ∀ la : Bool, FsMulti2Spec ℓ Pt w n_red qep q primImpl (D.fs.multiRed la) bPrim
  slotSaltRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    SlotAdvSpec ℓ Pt (SlotG Pt ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red) w n_red qep q
      primImpl (D.fs.slotSaltRed m) bPrim (sessSlotQPred ℓ n_red)
  lSaltRed :
    SlotAdvSpec ℓ Pt SaltPrfG saltPrfAnsBudget sessQueryMaxSaltPrf w n_red qep q primImpl D.fs.lSaltRed bPrim
  slotWireRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    SlotAdvSpec ℓ Pt (SlotG Pt ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red) w n_red qep q
      primImpl (D.fs.slotWireRed m) bPrim (sessSlotQPred ℓ n_red)
  lWireRed :
    SlotAdvSpec ℓ Pt (WireG ℓ) (wireAnsBudget ℓ) (sessQueryMaxWire ℓ n_red) w n_red qep q
      primImpl D.fs.lWireRed bPrim
  prgRedAuth : ∀ m < 2 * (fsQ q + maxForwardJumps + 2), FsPrg2Spec ℓ Pt w n_red qep q (D.fs.prgRedAuth m) bPrim
  multiRedAuth : ∀ la : Bool, FsMulti2Spec ℓ Pt w n_red qep q primImpl (D.fs.multiRedAuth la) bPrim
  simFig8 :
    SessAdvUnitSpec ℓ Pt (SessG ℓ) (Fig8G Pt ℓ) (fun _ => nAns_sess) n_red
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red) w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl D.simFig8 (fun _ => True) (sessFig8QPred ℓ n_red) bPrim (SessHonestAns (sessRefuseCtCap ℓ) w)
  simDeliverForge :
    SessAdvUnitSpec ℓ Pt (SessG ℓ) (Fig8DFG Pt ℓ) (fun _ => nAns_sess) n_red
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red) w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl D.simDeliverForge (fun _ => True) (sessFig8DFQPred ℓ n_red) bPrim (SessHonestAns (sessRefuseCtCap ℓ) w)
  epoch0Red : SessCoinStdSpec ℓ Pt w n_red qep q nAns_sess D.epoch0Red bPrim
  uniformStartRed : SessCoinStdSpec ℓ Pt w n_red qep q nAns_sess D.uniformStartRed bPrim
  challSimDF :
    Fig8DFAdvSpec ℓ Pt (Fig8DFG Pt ℓ) (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red) w n_red qep q q
      primImpl D.challSimDF bPrim
      (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) (sessFig8DFQPred ℓ n_red)
  B_cka : ∀ (tL : Option ℕ) (t : ℕ),
      t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Fig8DFAdvSpec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (2 + 2 * q)
      primImpl (D.B_cka tL t) bPrim
  B_prng : ∀ (tL : Option ℕ) (t : ℕ),
      t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Fig8DFAdvSpec ℓ Pt (PrngG Pt) prngAnsBudget sessQueryMaxPrng w n_red qep q
      (min (2 + 2 * q) (q + 3)) primImpl (D.B_prng tL t) bPrim
  B_fs : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
      j < q → t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Fig8DFAdvSpec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red) w n_red qep q
      (fsQ q) primImpl (D.B_fs stage la j tL t) bPrim
      (qPredOut := sessFsQPred ℓ n_red)
  B_cka_u : ∀ (tL : Option ℕ) (par : Bool), tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    Fig8DFAdvSpec ℓ Pt (CkaG Pt) ckaAnsBudget sessQueryMaxCka w n_red qep q (2 + 2 * q)
      primImpl (D.B_cka_u tL par) bPrim
  B_prng_u : ∀ (tL : Option ℕ) (par : Bool) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    Fig8DFAdvSpec ℓ Pt (PrngG Pt) prngAnsBudget sessQueryMaxPrng w n_red qep q
      (min (2 + 2 * q) (q + 3)) primImpl (D.B_prng_u tL par t) bPrim
  B_fs_u : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) → j < q →
    Fig8DFAdvSpec ℓ Pt (FsG Pt ℓ) (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red) w n_red qep q
      (fsQ q) primImpl (D.B_fs_u stage la j tL par t) bPrim
      (qPredOut := sessFsQPred ℓ n_red)

/-! ### Structural `[false] ↦ none` Game Round-Trip Class (`FalseAnsGame`) -/

/-- Structural `[false] ↦ none` round-trip certificate across `Option`-valued game specs
(`SessG`, `Fig8G`, `Fig8DFG`, `FsG`, `FsPubG`, `SlotG`). -/
class FalseAnsGame {ι : Type} (G : OracleSpec ι) [BitCodec G.Domain]
    [BitCodec (Σ q : G.Domain, G.Range q)] [OracleRangeCodec G] : Prop where
  sigma_false : ∀ gq : G.Domain,
    BitCodec.encode (⟨gq, (gameOf G).decR gq [false]⟩ : Σ q', G.Range q') =
      BitCodec.encode gq ++ [false]

instance instFalseAnsGameSingle {Q R : Type} [BitCodec Q] [BitCodec R] :
    FalseAnsGame (Q →ₒ Option R) where
  sigma_false _ := rfl

instance instFalseAnsGameAdd {ι₁ ι₂ : Type} {G₁ : OracleSpec ι₁} {G₂ : OracleSpec ι₂}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)] [OracleRangeCodec G₁]
    [BitCodec G₂.Domain] [BitCodec (Σ q : G₂.Domain, G₂.Range q)] [OracleRangeCodec G₂]
    [FalseAnsGame G₁] [FalseAnsGame G₂] :
    FalseAnsGame (G₁ + G₂) where
  sigma_false
    | .inl q₁ => by
        change false :: BitCodec.encode (⟨q₁, (gameOf G₁).decR q₁ [false]⟩ : Σ q', G₁.Range q') =
          (false :: BitCodec.encode q₁) ++ [false]
        rw [FalseAnsGame.sigma_false (G := G₁) q₁]; rfl
    | .inr q₂ => by
        change true :: BitCodec.encode (⟨q₂, (gameOf G₂).decR q₂ [false]⟩ : Σ q', G₂.Range q') =
          (true :: BitCodec.encode q₂) ++ [false]
        rw [FalseAnsGame.sigma_false (G := G₂) q₂]; rfl


/-! ## §2. Unified `768`-Bit `PrefixCtx` (`(idA, (idB, s))`) & `StageInMode` Input Bridges -/

section PrefixCtxModes

@[simp] theorem encode_prefixCtx_length (ctx : PrefixCtx) :
    (BitCodec.encode ctx).length = 768 := by
  rcases ctx with ⟨idA, idB, s⟩
  rw [encode_pair_length, encode_pair_length, encode_idKey_length, encode_idKey_length,
    encode_bitVec_length]

theorem encode_prefixCtx_eq (ctx : PrefixCtx) :
    BitCodec.encode ctx = BitCodec.encode (ctx.1, ctx.2.1) ++ BitCodec.encode ctx.2.2 := by
  rcases ctx with ⟨idA, idB, s⟩
  change BitCodec.encode idA ++ (BitCodec.encode idB ++ BitCodec.encode s) =
    (BitCodec.encode idA ++ BitCodec.encode idB) ++ BitCodec.encode s
  exact (List.append_assoc _ _ _).symm

theorem unpackWords_take_le {w : ℕ} (hw0 : 0 < w) (mem : ℕ → ℕ) (addr k n : ℕ) (hkn : k ≤ n) :
    unpackWords w mem addr k = (unpackWords w mem addr n).take k := by
  unfold unpackWords
  rw [List.take_take, Nat.min_eq_left hkn]
  have hwf : wordsFor w k ≤ wordsFor w n := wordsFor_mono w hkn
  have hSplit : List.range (wordsFor w n) =
      List.range (wordsFor w k) ++
        (List.range (wordsFor w n - wordsFor w k)).map (wordsFor w k + ·) := by
    conv_lhs => rw [← show wordsFor w k + (wordsFor w n - wordsFor w k) = wordsFor w n by omega,
      List.range_add]
  rw [hSplit, List.flatMap_append]
  have hEach : ∀ l : List ℕ, (l.flatMap fun i => wordBits w (mem (addr + i))).length = w * l.length := by
    intro l; induction l with
    | nil => simp
    | cons _ xs ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp [wordBits]; ring
  symm; refine List.take_append_of_le_length ?_
  rw [hEach, List.length_range]
  by_cases hk0 : k = 0
  · subst hk0; exact Nat.zero_le _
  · unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    have hMod : (k - 1) % w < w := Nat.mod_lt (k - 1) hw0
    have hDA : w * ((k - 1) / w) + (k - 1) % w = k - 1 := Nat.div_add_mod (k - 1) w
    have hGe : (k - 1) / w + 1 ≤ (k + w - 1) / w :=
      (Nat.le_div_iff_mul_le hw0).2 (by rw [Nat.add_one_mul, Nat.mul_comm ((k - 1) / w) w]; omega)
    have hMul := Nat.mul_le_mul_left w hGe
    rw [Nat.mul_add_one] at hMul; omega

/-- `unpackWords w mem (ctxSlotAddr w slotWords) 512 = BitCodec.encode (ctx.1, ctx.2.1)` whenever
`ctxExtendedInitP0` stores `BitCodec.encode ctx` (`768` bits) at `ctxSlotAddr w slotWords`. -/
theorem unpackWords_ctx512_of_ctx768 {w slotWords : ℕ} (hw0 : 0 < w)
    {mem : ℕ → ℕ} {ctx : PrefixCtx}
    (h768 : unpackWords w mem (ctxSlotAddr w slotWords) (BitCodec.encode ctx).length =
      BitCodec.encode ctx) :
    unpackWords w mem (ctxSlotAddr w slotWords) 512 = BitCodec.encode (ctx.1, ctx.2.1) := by
  rw [encode_prefixCtx_length] at h768
  rw [unpackWords_take_le hw0 mem _ 512 768 (by decide), h768, encode_prefixCtx_eq]
  have h512 : (BitCodec.encode (ctx.1, ctx.2.1)).length = 512 := by
    rw [encode_pair_length, encode_idKey_length, encode_idKey_length]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/--Session input-length bounds (`≤ 1280 ≤ 4096`) across all concrete Session `In` types. -/
theorem sessionDynIn_len_unit (ids : IdentityKey × IdentityKey) :
    (BitCodec.encode (ids, ())).length ≤ 4096 := by
  rw [encode_pair_length, encode_pair_length, encode_idKey_length, encode_idKey_length,
    encode_unit_length]; decide

theorem sessionDynIn_len_bv256 (ids : IdentityKey × IdentityKey) (s : BitVec 256) :
    (BitCodec.encode (ids, s)).length ≤ 4096 := by
  rw [encode_pair_length, encode_pair_length, encode_idKey_length, encode_idKey_length,
    encode_bitVec_length]; decide

theorem sessionDynIn_len_rc (ids : IdentityKey × IdentityKey) (rc : BitVec 256 × BitVec 256) :
    (BitCodec.encode (ids, rc)).length ≤ 4096 := by
  rw [encode_pair_length, encode_pair_length, encode_pair_length, encode_idKey_length,
    encode_idKey_length, encode_bitVec_length, encode_bitVec_length]; decide

theorem sessionDynIn_len_s_rc (ids : IdentityKey × IdentityKey) (s : BitVec 256)
    (rc : BitVec 256 × BitVec 256) :
    (BitCodec.encode (ids, (s, rc))).length ≤ 4096 := by
  rw [encode_pair_length, encode_pair_length, encode_pair_length, encode_pair_length,
    encode_idKey_length, encode_idKey_length, encode_bitVec_length, encode_bitVec_length,
    encode_bitVec_length]; decide

/-- `StageInFits` + `StageInSmall` for `.constBits []`, `.ctxPlusConst 512 []`, `.ctxPlusConst 768 []`,
`.ctxPlusSlot 512 (upGQSlot w slotWords (j.val + 1)) 256`, `.ctxPlusSlot 512 (topSlot28 w slotWords) 512`,
and `.ctxPlusSlot 768 (topSlot28 w slotWords) 512`. -/
theorem sessionStageIn_fits_and_small {w slotWords : ℕ} (G_geom : BankGeom w slotWords)
    (hSlot768 : wordsFor w 768 ≤ slotWords) :
    (∀ d ≤ 8, StageInFits w slotWords d (.constBits []) ∧ StageInSmall w slotWords (.constBits [])) ∧
    (∀ d ≤ 8, StageInFits w slotWords d (.ctxPlusConst 512 []) ∧
      StageInSmall w slotWords (.ctxPlusConst 512 [])) ∧
    (∀ d ≤ 8, StageInFits w slotWords d (.ctxPlusConst 768 []) ∧
      StageInSmall w slotWords (.ctxPlusConst 768 [])) ∧
    (∀ j : Fin 8,
      StageInFits w slotWords (j.val + 1) (.ctxPlusSlot 512 (upGQSlot w slotWords (j.val + 1)) 256) ∧
      StageInSmall w slotWords (.ctxPlusSlot 512 (upGQSlot w slotWords (j.val + 1)) 256)) ∧
    (∀ d ≤ 8,
      StageInFits w slotWords d (.ctxPlusSlot 512 (topSlot28 w slotWords) 512) ∧
      StageInSmall w slotWords (.ctxPlusSlot 512 (topSlot28 w slotWords) 512)) ∧
    (∀ d ≤ 8,
      StageInFits w slotWords d (.ctxPlusSlot 768 (topSlot28 w slotWords) 512) ∧
      StageInSmall w slotWords (.ctxPlusSlot 768 (topSlot28 w slotWords) 512)) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hBGe128 : 128 ≤ bankSz w := by
    unfold bankSz; exact le_trans (by decide : 128 ≤ 2 ^ 60)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hSF := G_geom.hSlot_fit
  have hSlot512 : wordsFor w 512 ≤ slotWords := le_trans (wordsFor_mono w (by decide)) hSlot768
  have hSlot256 : wordsFor w 256 ≤ slotWords := le_trans (wordsFor_mono w (by decide)) hSlot768
  have hw1280 : wordsFor w 1280 ≤ 20 := by
    unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hw0).2 (by omega))
  have hwLe20 : ∀ k ≤ 1280, wordsFor w k ≤ 20 := fun _ hk => le_trans (wordsFor_mono w hk) hw1280
  have hFit1280 : Fits w 1280 := lt_of_lt_of_le (by decide : 1280 < 2 ^ 64) hPow64
  have mkConst : ∀ (c : ℕ) (hc : c ≤ 1280) (hS : wordsFor w c ≤ slotWords) (hSm : c < immCapC)
      (d : ℕ), d ≤ 8 →
      StageInFits w slotWords d (.ctxPlusConst c []) ∧ StageInSmall w slotWords (.ctxPlusConst c []) :=
    fun c hc hS hSm _ hd =>
      ⟨⟨lt_of_le_of_lt hc hFit1280, hS, by rw [List.length_nil, wordsFor_zero]; exact Nat.zero_le _,
        by have := hwLe20 c hc; simp; omega, hd⟩,
       ⟨hSm, by unfold immCapC; decide, by rw [packBits_nil]; simp⟩⟩
  have mkTop28 : ∀ (c : ℕ) (hc : c + 512 ≤ 1280) (hS : wordsFor w c ≤ slotWords) (hSm : c < immCapC)
      (d : ℕ), d ≤ 8 →
      StageInFits w slotWords d (.ctxPlusSlot c (topSlot28 w slotWords) 512) ∧
        StageInSmall w slotWords (.ctxPlusSlot c (topSlot28 w slotWords) 512) := by
    intro c hc hS hSm _ _
    have hT28End : topSlot28 w slotWords + wordsFor w 512 ≤ 15 * bankSz w := by
      unfold topSlot28 slotBase
      have : 29 * slotWords ≤ 32 * slotWords := Nat.mul_le_mul_right _ (by decide); omega
    exact ⟨⟨lt_of_le_of_lt hc hFit1280, hS, by unfold topSlot28 slotBase; omega, hT28End,
      by have := hwLe20 (c + 512) hc; omega⟩,
      ⟨hSm, G_geom.slot_lt_immCap (s := 28) (by decide), by unfold immCapC; decide⟩⟩
  refine ⟨fun _ _ => ⟨⟨Nat.two_pow_pos w, by rw [packBits_nil]; simp; omega⟩,
      ⟨by unfold immCapC; decide, by rw [packBits_nil]; simp; omega⟩⟩,
    mkConst 512 (by decide) hSlot512 (by unfold immCapC; decide),
    mkConst 768 (by decide) hSlot768 (by unfold immCapC; decide), ?_,
    mkTop28 512 (by decide) hSlot512 (by unfold immCapC; decide),
    mkTop28 768 (by decide) hSlot768 (by unfold immCapC; decide)⟩
  intro j
  have hj := j.isLt
  have hUpEnd : upGQSlot w slotWords (j.val + 1) + wordsFor w 256 ≤ 15 * bankSz w := by
    unfold upGQSlot slotBase
    have : (3 + 3 * (j.val + 1) + 1) * slotWords ≤ 32 * slotWords :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  exact ⟨⟨lt_of_le_of_lt (by decide : 512 + 256 ≤ 1280) hFit1280, hSlot512,
    by unfold upGQSlot slotBase; omega, hUpEnd,
    by have := hwLe20 768 (by decide); change 1 + wordsFor w 768 ≤ bankSz w; omega⟩,
    ⟨by unfold immCapC; decide,
     G_geom.slot_lt_immCap (s := 3 + 3 * (j.val + 1)) (by omega),
     by unfold immCapC; decide⟩⟩

end PrefixCtxModes


/-! ## §3. `SplitQWithin` / `CoinQWithin` Query Extraction, Tight-Fuel `eqOnAnsAt`, `capQ`-Stripping,
& `Step*Spec` / `Coin*Spec` Converters -/

section ConvertersAndCapStrip

/-- Extract `.inr (.inl _)` and `.inr (.inr _)` `IsQueryBoundP` from `SplitQWithin`. -/
theorem isQueryBoundP_of_splitQWithin {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {w bPrimWords qPrim wExtra qGame : ℕ} {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ}
    {α : Type} {t : OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) α}
    (h : SplitQWithin w bPrim ansG bPrimWords t qPrim wExtra qGame) :
    IsQueryBoundP t (fun q => q matches .inr (.inl _)) qPrim ∧
    IsQueryBoundP t (fun q => q matches .inr (.inr _)) qGame := by
  induction t using OracleComp.inductionOn generalizing qPrim wExtra qGame with
  | pure _ => exact ⟨by simp, by simp⟩
  | query_bind q mx ih =>
      simp only [SplitQWithin, OracleComp.construct_query_bind] at h
      rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      rcases q with u | (pq | gq)
      · exact ⟨⟨Or.inl (by simp), fun v => (ih v (h v)).1⟩,
          ⟨Or.inl (by simp), fun v => (ih v (h v)).2⟩⟩
      · obtain ⟨hqP, _, hRec⟩ := h
        exact ⟨⟨Or.inr (by omega), fun v => by simpa using (ih v (hRec v)).1⟩,
          ⟨Or.inl (by simp), fun v => by simpa using (ih v (hRec v)).2⟩⟩
      · obtain ⟨hqG, hRec⟩ := h
        exact ⟨⟨Or.inl (by simp), fun v => by simpa using (ih v (hRec v)).1⟩,
          ⟨Or.inr (by omega), fun v => by simpa using (ih v (hRec v)).2⟩⟩

/-- Extract `.isRight` `IsQueryBoundP` from `CoinQWithin`. -/
theorem isQueryBoundP_of_coinQWithin {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {w bPrimWords qP wEx : ℕ} {bPrim : Prim.Domain → ℕ}
    {α : Type} {t : OracleComp (unifSpec + specAnsAt Prim bPrim) α}
    (h : CoinQWithin w bPrim bPrimWords t qP wEx) :
    IsQueryBoundP t (fun q => q.isRight = true) qP := by
  induction t using OracleComp.inductionOn generalizing qP wEx with
  | pure _ => simp
  | query_bind q mx ih =>
      simp only [CoinQWithin, OracleComp.construct_query_bind] at h
      rw [isQueryBoundP_query_bind_iff]
      rcases q with u | pq
      · exact ⟨Or.inl (by simp), fun v => ih v (h v)⟩
      · obtain ⟨hqP, _, hRec⟩ := h
        exact ⟨Or.inr (by omega), fun v => by simpa using ih v (hRec v)⟩

private theorem advQuerySitesAux_length_le {r : ℕ} :
    ∀ (k : ℕ) (p : RAMProgram r), (advQuerySitesAux k p).length ≤ p.length
  | _, [] => Nat.zero_le _
  | k, ins :: rest => by
      cases ins <;> simp only [advQuerySitesAux, List.length_cons]
      all_goals
        have ih := advQuerySitesAux_length_le (k + 1) rest
        omega

theorem phaseTime_bank_and_mul {w t tBudget : ℕ} (ht : t ≤ tBudget)
    (hBank : tBudget ≤ bankSz w) (hwT : w * tBudget < 2 ^ w) :
    t ≤ bankSz w ∧ w * t < 2 ^ w :=
  ⟨le_trans ht hBank, lt_of_le_of_lt (Nat.mul_le_mul_left w ht) hwT⟩

theorem phaseStep_budgets {w tBudget qF tStep : ℕ}
    (hTB : qF * tStep ≤ tBudget) (hBank : tBudget ≤ bankSz w) (hwT : w * tBudget < 2 ^ w) :
    let t' := if qF = 0 then 0 else tStep
    t' ≤ tStep ∧ qF * t' = qF * tStep ∧ t' ≤ bankSz w ∧ w * t' < 2 ^ w := by
  dsimp only
  split_ifs with h0
  · exact ⟨Nat.zero_le _, by simp [h0], Nat.zero_le _, by rw [Nat.mul_zero]; exact Nat.two_pow_pos w⟩
  · have hLe : tStep ≤ tBudget := le_trans (le_mul_of_one_le_left (Nat.zero_le _) (by omega)) hTB
    exact ⟨le_rfl, rfl, phaseTime_bank_and_mul hLe hBank hwT⟩

theorem sites_lt_two_pow {r w : ℕ} (p : RAMProgram r) (hw : 64 ≤ w)
    (hp : p.length ≤ 2 ^ 42) : (advQuerySitesAux 0 p).length < 2 ^ w :=
  lt_of_le_of_lt (le_trans (advQuerySitesAux_length_le 0 p) hp)
    (lt_of_lt_of_le (by decide : 2 ^ 42 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw))

section CoinSpecConverters

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
  {ι₀ ιG : Type} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG}
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
  {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {Ctx In : Type} [BitCodec In]
  {r_A w slotWords n_red qF c_map tBudget : ℕ}
  {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}

/-- Convert `SessCoin1Spec` directly into a tight-fuel `Coin1Spec` (plus `ansPredIn` preservation). -/
theorem sessCoin1Spec_to_coin1Spec
    (CE : CoinTopEnv (sessPrimSpec ℓ Pt) bPrim S₀ bS₀) (hLawPt : LawfulBitCodec Pt) (dIn : In)
    (j : Fin 8) (G_geom : BankGeom w slotWords) {R : OracleRAMTransducer}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In) (inMode : StageInMode)
    (hSlotIn : wordsFor w n_in ≤ slotWords) (hFitIn : Fits w n_in)
    (hInFits : StageInFits w slotWords j.val inMode) (hInSmall : StageInSmall w slotWords inMode)
    (hInSpec : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256) (c : RAMCfg (linkRegs rChain r_A)),
      InitBelow w (initP0 o) j.val c →
      unpackWords w c.data.mem (topSlot28 w slotWords) 512 = BitCodec.encode rc →
      stageInBits w slotWords c.data.mem inMode = BitCodec.encode (toIn o rc))
    (hIn4096 : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256), (BitCodec.encode (toIn o rc)).length ≤ 4096)
    (hInitP0Pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 o m₁ r₁ → (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 o m₂ r₂)
    (hQFFit : Fits w qF) (hQFSm : qF < immCapC)
    (hTimeBank : tBudget ≤ bankSz w) (hwTime : w * tBudget < 2 ^ w)
    (hSpec : SessCoin1Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget R
      qPredIn ansPredIn bPrim) :
    ∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
      (Inv : Ctx → ℕ → RAMSnapshot (tighten1 R tInit tStep tFin).r → Prop),
      let R' := tighten1 R tInit tStep tFin
      let ws := coinWire ℓ Pt (gameOf G_in) dIn ()
      ∃ (hr' : R'.r ≤ 256),
        Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom
          R' hr' ws toIn inMode qF Q_init Q_step Q_fin Inv ∧
        (∀ (o : Ctx) (fuel : ℕ) (snap : RAMSnapshot R'.r), Inv o (fuel + 1) snap →
          ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R'.handleP R'.tStep Q_step.qPrim
              (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                GameAnsOK G_in ansG_in gq outBits
                  (ansPredIn gq (ws.game.decR gq outBits) ∧ Inv o fuel snap'))
              snap (ws.game.encQ gq)) ∧
        tInit ≤ R.tInit ∧ StageStepFuelLe G_in n_in w tStep R.tStep R.tStepK qPredIn ∧
        tFin ≤ R.tFin ∧ tInit + qF * tStep + tFin ≤ tBudget ∧
        Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map ∧
        Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
        Q_init.wPrimExtra + qF * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
          64 * c_map + 4 * (qF + 1) * (n_red + 1) := by
  have hPLen := hSpec.hProgLen
  obtain ⟨tInit, tStep, tFin, Q_init, Q_step, Q_fin, InvX,
      htI, htS, htF, hTBnd, hQP, hbI, hbS, hbF, hwEx, hPh⟩ := hSpec.hPhases
  let tStep' := if qF = 0 then 0 else tStep
  obtain ⟨htS'_le, hMulEq, hTSB, hwTS⟩ := phaseStep_budgets (qF := qF) (tStep := tStep) (by omega) hTimeBank hwTime
  let Inv : Ctx → ℕ → RAMSnapshot R.r → Prop :=
    fun _ fuel snap => fuel ≤ qF ∧ ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvX x fuel snap
  have hStepPred : ∀ (o : Ctx) (fuel : ℕ) (snap : RAMSnapshot R.r), Inv o (fuel + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        CoinPhaseOK ℓ Pt w bPrim R.handleP tStep' Q_step
          (fun outBits snap' =>
            GameAnsOK G_in ansG_in gq outBits
              (ansPredIn gq ((gameOf G_in).decR gq outBits) ∧ Inv o fuel snap'))
          snap (BitCodec.encode gq) := by
    rintro o fuel snap ⟨hFLe, x, hx4, hInvX⟩ gq hqP hgq
    have hEq : tStep' = tStep := by simp [tStep', show qF ≠ 0 by omega]
    rw [hEq]
    obtain ⟨hHS, hCS, hQS⟩ := (hPh x hx4).2.1 fuel snap hInvX gq hqP hgq
    exact ⟨ramPhaseHaltsStepAt_mono hHS le_rfl le_rfl le_rfl (fun _ h => h)
      (fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, ⟨by omega, x, hx4, h4⟩⟩), hCS, hQS⟩
  refine ⟨tInit, tStep', tFin, Q_init, Q_step, Q_fin, Inv, hSpec.hr_hi, ?_,
    fun o fuel snap hInv gq hqP hgq => (hStepPred o fuel snap hInv gq hqP hgq).1,
    htI, fun gq hqP hgq => le_trans htS'_le (htS gq hqP hgq), htF,
    by rw [hMulEq]; exact hTBnd, hQP, hbI, hbS, hbF, hwEx⟩
  let pTB := fun t (ht : t ≤ tBudget) => phaseTime_bank_and_mul (t := t) ht hTimeBank hwTime
  let sLt := fun {r} (P : RAMProgram r) hP => sites_lt_two_pow P G_geom.hw_lo hP
  exact
    { hLawPrim := lawful_sessPrimDomain ℓ Pt hLawPt
      hAOutEnc := fun _ => rfl, hAOutDef := rfl, hOutDec := fun _ => rfl, hGameEnc := fun _ => rfl
      hSlotIn := hSlotIn, hFitIn := hFitIn, hInFits := hInFits, hInSmall := hInSmall
      hInSpec := hInSpec, hInitP0Pres := hInitP0Pres
      hSitesInit := sLt R.initP (by omega), hSitesHandle := sLt R.handleP (by omega)
      hSitesFin := sLt R.finishP (by omega)
      hTInitBank := (pTB tInit (by omega)).1, hwTInit := (pTB tInit (by omega)).2
      hTStepBank := hTSB, hwTStep := hwTS
      hTFinBank := (pTB tFin (by omega)).1, hwTFin := (pTB tFin (by omega)).2
      hQFuelFit := hQFFit, hQFuelSmall := hQFSm
      hInit := fun o rc => by
        have hx4 := hIn4096 o rc; obtain ⟨⟨hHI, hCI, hQI⟩, _, _⟩ := hPh (toIn o rc) hx4
        exact ⟨ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ h => ⟨le_rfl, toIn o rc, hx4, h⟩), hCI, hQI⟩
      hStep := fun o fuel snap hInv gq hgq hqP => by
        obtain ⟨hHS, hCS, hQS⟩ := hStepPred o fuel snap hInv gq hqP hgq
        exact ⟨ramPhaseHaltsStepAt_mono hHS le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4⟩), hCS, hQS⟩
      hFin := fun o fuel snap ⟨_, x, hx4, hInvX⟩ b => (hPh x hx4).2.2 fuel snap hInvX b }

/-- Convert `SessCoin2Spec` directly into a tight-fuel `Coin2Spec` (`qFuel₁ = qFuel₂ = qF`). -/
theorem sessCoin2Spec_to_coin2Spec
    (CE : CoinTopEnv (sessPrimSpec ℓ Pt) bPrim S₀ bS₀) (hLawPt : LawfulBitCodec Pt)
    {nAns_in : ℕ} (dIn : In) (j : Fin 8) (G_geom : BankGeom w slotWords)
    {R : TwoStageRAMTransducer} (toIn : Ctx → (BitVec 256 × BitVec 256) → In) (inMode : StageInMode)
    (hSlotIn : wordsFor w n_in ≤ slotWords) (hFitIn : Fits w n_in)
    (hAnsInLe : ∀ gq : G_in.Domain, (BitCodec.encode gq).length ≤ n_in → ansG_in gq ≤ nAns_in)
    (hSlotAnsIn : wordsFor w nAns_in ≤ slotWords) (hFitAnsIn1 : Fits w (nAns_in + 1))
    (hInFits : StageInFits w slotWords j.val inMode) (hInSmall : StageInSmall w slotWords inMode)
    (hInSpec : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256) (c : RAMCfg (linkRegs rChain r_A)),
      InitBelow w (initP0 o) j.val c →
      unpackWords w c.data.mem (topSlot28 w slotWords) 512 = BitCodec.encode rc →
      stageInBits w slotWords c.data.mem inMode = BitCodec.encode (toIn o rc))
    (hIn4096 : ∀ (o : Ctx) (rc : BitVec 256 × BitVec 256), (BitCodec.encode (toIn o rc)).length ≤ 4096)
    (hInitP0Pres : ∀ (o : Ctx) {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 o m₁ r₁ → (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 o m₂ r₂)
    (hQFFit : Fits w qF) (hQFSm : qF < immCapC)
    (hTimeBank : tBudget ≤ bankSz w) (hwTime : w * tBudget < 2 ^ w)
    (hSpec : SessCoin2Spec ℓ Pt G_in ansG_in n_in In w n_red qF c_map tBudget R qPredIn bPrim) :
    ∃ (tInit tPre tRes tPost tCD tFin : ℕ)
      (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
      (InvPre InvPost : Ctx → ℕ → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop)
      (InvFin : Ctx → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop),
      let R' := tighten2 R tInit tPre tRes tPost tCD tFin
      let ws := coinWire2 ℓ Pt (gameOf G_in) dIn ()
      ∃ (hr' : R'.r ≤ 256),
        Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
          G_geom R' hr' ws toIn inMode qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin
          InvPre InvPost InvFin ∧
        tInit ≤ R.tInit ∧ StageStepFuelLe G_in n_in w tPre R.tPre R.tPreK qPredIn ∧
        tRes ≤ R.tRes ∧ StageStepFuelLe G_in n_in w tPost R.tPost R.tPostK qPredIn ∧
        tCD ≤ R.tCD ∧ tFin ≤ R.tFin ∧
        tInit + qF * tPre + tRes + qF * tPost + tCD + tFin ≤ tBudget ∧
        Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
          Q_cd.qPrim + Q_fin.qPrim ≤ c_map ∧
        Q_init.bPrimWords ≤ 512 ∧ Q_pre.bPrimWords ≤ 512 ∧ Q_res.bPrimWords ≤ 512 ∧
        Q_post.bPrimWords ≤ 512 ∧ Q_cd.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
        Q_init.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
          qF * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
          64 * c_map + 4 * (qF + 1) * (n_red + 1) := by
  have hPLen := hSpec.hProgLen
  obtain ⟨tInit, tPre, tRes, tPost, tCD, tFin, Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin,
      InvPreX, InvPostX, InvFinX, htI, htPr, htR, htPo, htC, htF, hTBnd, hQP,
      hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx, hPh⟩ := hSpec.hPhases
  let tPre' := if qF = 0 then 0 else tPre
  let tPost' := if qF = 0 then 0 else tPost
  obtain ⟨htPr'_le, hMulPr, hTPrB, hwTPr⟩ := phaseStep_budgets (qF := qF) (tStep := tPre) (by omega) hTimeBank hwTime
  obtain ⟨htPo'_le, hMulPo, hTPoB, hwTPo⟩ := phaseStep_budgets (qF := qF) (tStep := tPost) (by omega) hTimeBank hwTime
  let InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop :=
    fun _ fuel snap => fuel ≤ qF ∧ ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvPreX x fuel snap
  let InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop :=
    fun _ fuel snap => fuel ≤ qF ∧ ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvPostX x fuel snap
  let InvFin : Ctx → RAMSnapshot R.r → Prop :=
    fun _ snap => ∃ x : In, (BitCodec.encode x).length ≤ 4096 ∧ InvFinX x snap
  refine ⟨tInit, tPre', tRes, tPost', tCD, tFin, Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin,
    InvPre, InvPost, InvFin, hSpec.hr_hi, ?_,
    htI, fun gq hqP hgq => le_trans htPr'_le (htPr gq hqP hgq), htR,
    fun gq hqP hgq => le_trans htPo'_le (htPo gq hqP hgq), htC, htF,
    by rw [hMulPr, hMulPo]; exact hTBnd, hQP, hbI, hbPr, hbR, hbPo, hbC, hbF, hwEx⟩
  let pTB := fun t (ht : t ≤ tBudget) => phaseTime_bank_and_mul (t := t) ht hTimeBank hwTime
  let sLt := fun {r} (P : RAMProgram r) hP => sites_lt_two_pow P G_geom.hw_lo hP
  exact
    { hLawPrim := lawful_sessPrimDomain ℓ Pt hLawPt
      hAOutEnc := fun _ => rfl, hAOutDef := rfl, hIn2Enc := rfl
      hOutDec := fun _ => rfl, hGameEnc := fun _ => rfl
      hSlotIn := hSlotIn, hFitIn := hFitIn, hAnsInLe := hAnsInLe
      hSlotAnsIn := hSlotAnsIn, hFitAnsIn1 := hFitAnsIn1
      hInFits := hInFits, hInSmall := hInSmall, hInSpec := hInSpec, hInitP0Pres := hInitP0Pres
      hSitesInit := sLt R.initP (by omega), hSitesPre := sLt R.handlePreP (by omega)
      hSitesRes := sLt R.resumeP (by omega), hSitesPost := sLt R.handlePostP (by omega)
      hSitesCD := sLt R.chDoneP (by omega), hSitesFin := sLt R.finishP (by omega)
      hTInitBank := (pTB tInit (by omega)).1, hwTInit := (pTB tInit (by omega)).2
      hTPreBank := hTPrB, hwTPre := hwTPr
      hTResBank := (pTB tRes (by omega)).1, hwTRes := (pTB tRes (by omega)).2
      hTPostBank := hTPoB, hwTPost := hwTPo
      hTCDBank := (pTB tCD (by omega)).1, hwTCD := (pTB tCD (by omega)).2
      hTFinBank := (pTB tFin (by omega)).1, hwTFin := (pTB tFin (by omega)).2
      hQFuel1Fit := hQFFit, hQFuel1Small := hQFSm, hQFuel2Fit := hQFFit, hQFuel2Small := hQFSm
      hInit := fun o rc => by
        have hx4 := hIn4096 o rc; obtain ⟨⟨hHI, hCI, hQI⟩, _, _, _, _, _⟩ := hPh (toIn o rc) hx4
        exact ⟨ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ h => ⟨le_rfl, toIn o rc, hx4, h⟩), hCI, hQI⟩
      hPre := fun o fuel₁' snap ⟨hFLe, x, hx4, hIPre⟩ gq hgq hqP => by
        dsimp only [tighten2, stepFuel]; rw [show tPre' = tPre by simp [tPre', show qF ≠ 0 by omega]]
        obtain ⟨hHP, hCP, hQP0⟩ := (hPh x hx4).2.1 fuel₁' snap hIPre gq hqP hgq
        refine ⟨ramPhaseHaltsStepAt_mono hHP le_rfl le_rfl le_rfl (fun _ h => h) ?_, hCP, hQP0⟩
        rintro (_ | ⟨_ | _, _⟩) _ hOut <;>
          first
          | exact ⟨hOut.1, hOut.2.1, ⟨by omega, x, hx4, hOut.2.2⟩⟩
          | exact ⟨ramPhaseHaltsStepAt_mono hOut.1 le_rfl le_rfl le_rfl (fun _ h => h)
              (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨le_rfl, x, hx4, h3⟩⟩), hOut.2.1, hOut.2.2⟩
      hPost := fun o fuel₂' snap ⟨hFLe, x, hx4, hIPost⟩ gq hgq hqP => by
        dsimp only [tighten2, stepFuel]; rw [show tPost' = tPost by simp [tPost', show qF ≠ 0 by omega]]
        obtain ⟨hHP, hCP, hQP0⟩ := (hPh x hx4).2.2.1 fuel₂' snap hIPost gq hqP hgq
        exact ⟨ramPhaseHaltsStepAt_mono hHP le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨by omega, x, hx4, h3⟩⟩), hCP, hQP0⟩
      hCD := fun o fuel₁ snap ⟨_, x, hx4, hIPre⟩ b => by
        obtain ⟨hHC, hCC, hQC0⟩ := (hPh x hx4).2.2.2.1 fuel₁ snap hIPre b
        exact ⟨ramPhaseHaltsStepAt_mono hHC le_rfl le_rfl le_rfl (fun _ h => h)
          (fun _ _ h => ⟨x, hx4, h⟩), hCC, hQC0⟩
      hPostFin := fun o fuel₂ snap ⟨_, x, hx4, hIPost⟩ => ⟨x, hx4, (hPh x hx4).2.2.2.2.1 fuel₂ snap hIPost⟩
      hFin := fun o snap ⟨x, hx4, hIFin⟩ b => (hPh x hx4).2.2.2.2.2 snap hIFin b }

end CoinSpecConverters

/-! ### `restrictAnsAt` Multi-Hop `IsQueryBoundP` Composition (`step1`, `step2`, `coin1`, `coin2`) -/

theorem isQueryBoundP_bind_add {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {p : spec.Domain → Prop} [DecidablePred p] {m : OracleComp spec α}
    {k : α → OracleComp spec β} {q₁ q₂ : ℕ}
    (h₁ : IsQueryBoundP m p q₁)
    (h₂ : ∀ a ∈ support m, IsQueryBoundP (k a) p q₂) :
    IsQueryBoundP (m >>= k) p (q₁ + q₂) := by
  induction m using OracleComp.inductionOn generalizing q₁ with
  | pure a =>
      simpa using isQueryBoundP_mono_nat (h₂ a (by simp)) (by omega)
  | query_bind q mx ih =>
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      obtain ⟨hp, hRec⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h₁
      refine ⟨hp.imp id (by omega), fun r => ?_⟩
      have hSub := ih r (hRec r) fun a ha => h₂ a ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, ha⟩)
      exact isQueryBoundP_mono_nat hSub (by rcases hp with hnp | hpos <;> split_ifs <;> omega)

section QBUtils

variable {ι : Type} {S : OracleSpec.{0, 0} ι}

private theorem isQueryBoundP_map_iff {α β : Type} {P : S.Domain → Prop} [DecidablePred P]
    (f : α → β) {q : ℕ} (oa : OracleComp S α) :
    IsQueryBoundP (f <$> oa) P q ↔ IsQueryBoundP oa P q := by
  induction oa using OracleComp.inductionOn generalizing q with
  | pure _ => simp
  | query_bind q' _ ih =>
      simp only [map_eq_bind_pure_comp, bind_assoc, isQueryBoundP_query_bind_iff]
      exact ⟨fun ⟨h0, r⟩ => ⟨h0, fun a => (ih a).1 (by simpa [map_eq_bind_pure_comp] using r a)⟩,
        fun ⟨h0, r⟩ => ⟨h0, fun a => by simpa [map_eq_bind_pure_comp] using (ih a).2 (r a)⟩⟩

private theorem isQueryBoundP_attach {α : Type} {P : S.Domain → Prop} [DecidablePred P]
    {q : ℕ} {oa : OracleComp S α} (h : IsQueryBoundP oa P q) :
    IsQueryBoundP (MonadAttach.attach oa) P q :=
  (isQueryBoundP_map_iff Subtype.val _).1 (by rw [WeaklyLawfulMonadAttach.map_attach]; exact h)

private theorem isQueryBoundP_bind_pure_zero {α β : Type} {P : S.Domain → Prop} [DecidablePred P]
    {q : ℕ} {oa : OracleComp S α} (h : IsQueryBoundP oa P q)
    (f : α → OracleComp S β) (hf : ∀ a ∈ support oa, ∃ b, f a = pure b) :
    IsQueryBoundP (oa >>= f) P q := by
  simpa only [Nat.add_zero] using isQueryBoundP_bind_add (q₂ := 0) h fun a ha => by
    obtain ⟨b, hb⟩ := hf a ha; rw [hb]; simp

private theorem isQueryBoundP_bind_le {α β : Type} {P : S.Domain → Prop} [DecidablePred P]
    {q₁ q₂ q : ℕ} {oa : OracleComp S α} {ob : α → OracleComp S β}
    (h₁ : IsQueryBoundP oa P q₁) (h₂ : ∀ a ∈ support oa, IsQueryBoundP (ob a) P q₂)
    (hle : q₁ + q₂ ≤ q) : IsQueryBoundP (oa >>= ob) P q :=
  isQueryBoundP_mono_nat (isQueryBoundP_bind_add h₁ h₂) hle

private theorem isQueryBoundP_of_iff {α : Type}
    {P₁ P₂ : S.Domain → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (hiff : ∀ q, P₁ q ↔ P₂ q) {n : ℕ} {oa : OracleComp S α}
    (h : IsQueryBoundP oa P₁ n) : IsQueryBoundP oa P₂ n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure _ => simp
  | query_bind q _ ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨h.1.imp_left (mt (hiff q).2), fun r => ?_⟩
      by_cases hp : P₁ q
      · have hp2 := (hiff q).1 hp; simpa [hp, hp2] using ih r (h.2 r)
      · have hp2 := mt (hiff q).2 hp; simpa [hp, hp2] using ih r (h.2 r)

end QBUtils

private theorem isQueryBoundP_simulateQ_bind_pure {ι₁ ι₂ : Type}
    {S₁ : OracleSpec.{0, 0} ι₁} {S₂ : OracleSpec.{0, 0} ι₂}
    {α β γ : Type} {P : S₂.Domain → Prop} [DecidablePred P] {q : ℕ}
    (so : QueryImpl S₁ (OracleComp S₂)) {oa : OracleComp S₁ (α × β)}
    (h : IsQueryBoundP (simulateQ so oa) P q) (g : α → γ) :
    IsQueryBoundP (simulateQ so (oa >>= fun (a, _) => pure (g a))) P q := by
  rw [simulateQ_bind]
  exact isQueryBoundP_bind_pure_zero h _ (fun ⟨a, _⟩ _ => ⟨g a, by simp only [simulateQ_pure]⟩)

private def isSplitPrim {α β γ : Type} : α ⊕ (β ⊕ γ) → Bool
  | .inr (.inl _) => true
  | _ => false

private def isSplitGame {α β γ : Type} : α ⊕ (β ⊕ γ) → Bool
  | .inr (.inr _) => true
  | _ => false

section SplitQB

variable {ιP ιG : Type} {P : OracleSpec.{0, 0} ιP} {G : OracleSpec.{0, 0} ιG}
  [BitCodec P.Domain] [BitCodec (Σ q : P.Domain, P.Range q)]
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  {w bPrimWords qPrim wExtra qGame : ℕ} {bPrim : P.Domain → ℕ} {ansG : G.Domain → ℕ}
  {α : Type} {t : OracleComp (unifSpec + specAnsAt (P + G) (ansBudgetSum bPrim ansG)) α}

private theorem qbPrim_of_split (h : SplitQWithin w bPrim ansG bPrimWords t qPrim wExtra qGame) :
    IsQueryBoundP t (fun q => isSplitPrim q = true) qPrim :=
  isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> simp [isSplitPrim]) (isQueryBoundP_of_splitQWithin h).1

private theorem qbGame_of_split (h : SplitQWithin w bPrim ansG bPrimWords t qPrim wExtra qGame) :
    IsQueryBoundP t (fun q => isSplitGame q = true) qGame :=
  isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> simp [isSplitGame]) (isQueryBoundP_of_splitQWithin h).2

end SplitQB

/-- Query-bound preservation of `AE.liftComp` along `restrictAnsAt`. -/
@[expose] def AmbEnvLiftQB {ιP ιA ιOut : Type}
    {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP) : Prop :=
  ∀ {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {qP qG : ℕ}
    (X : OracleComp (unifSpec + (Prim + W)) α),
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim ansW)) X)
      (fun q => q matches .inr (.inl _)) qP →
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim + W) (ansBudgetSum bPrim ansW)) X)
      (fun q => q matches .inr (.inr _)) qG →
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim_amb + W) (ansBudgetSum bAmb ansW))
        (AE.liftComp W X))
      (fun q => q matches .inr (.inl _)) qP ∧
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim_amb + W) (ansBudgetSum bAmb ansW))
        (AE.liftComp W X))
      (fun q => q matches .inr (.inr _)) qG

theorem ambEnvLiftQB_l2Adv {ιP ιW : Type} (Prim : OracleSpec.{0, 0} ιP) (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) :
    AmbEnvLiftQB (ambEnv_l2Adv Prim W_leaf bPrim bChal) :=
  fun _ hP hG => ⟨hP, hG⟩

theorem ambEnvLiftQB_l2Coin {ιP : Type} (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) :
    AmbEnvLiftQB (ambEnv_l2Coin Prim bPrim) :=
  fun _ hP hG => ⟨hP, hG⟩

private theorem qb_restrictAnsAt_unif_inv {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type}
    {pQ : (unifSpec + specAnsAt W ansW).Domain → Prop} [DecidablePred pQ]
    {u : unifSpec.Domain} {mx : unifSpec.Range u → OracleComp (unifSpec + W) α} {q : ℕ}
    (hpU : ¬ pQ (.inl u))
    (hQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
      ((OracleSpec.query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) _) >>= mx))
      pQ q) :
    ∀ r, IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) (mx r)) pQ q := by
  let S := unifSpec + specAnsAt W ansW
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hQB
  change IsQueryBoundP ((OracleSpec.query (spec := S) (.inl u) : OracleComp S _) >>= _) pQ q at hQB
  obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
  exact fun r => by simpa [hpU] using rQB r

private theorem qb_restrictAnsAt_inr_inv {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type}
    {pQ : (unifSpec + specAnsAt W ansW).Domain → Prop} [DecidablePred pQ]
    {qW : W.Domain} {mx : W.Range qW → OracleComp (unifSpec + W) α} {q : ℕ}
    (hQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
      ((OracleSpec.query (spec := unifSpec + W) (.inr qW) : OracleComp (unifSpec + W) _) >>= mx))
      pQ q) :
    (pQ (.inr qW) → 0 < q) ∧
    ∀ a, ShortAnsAt W ansW qW a →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) (mx a))
        pQ (if pQ (.inr qW) then q - 1 else q) := by
  let S := unifSpec + specAnsAt W ansW
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
    map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hQB
  change IsQueryBoundP ((OracleSpec.query (spec := S) (.inr qW) : OracleComp S _) >>= _) pQ q at hQB
  obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
  exact ⟨fun hp => hPos.resolve_left (not_not.2 hp), fun a hSh => rQB ⟨a, hSh⟩⟩

private theorem qb_simulateQ_restrictAnsAt_inj {ι₁ ι₂ α : Type}
    {W₁ : OracleSpec.{0, 0} ι₁} {W₂ : OracleSpec.{0, 0} ι₂}
    [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    {b₁ : W₁.Domain → ℕ} {b₂ : W₂.Domain → ℕ}
    (sim : QueryImpl (unifSpec + W₁) (OracleComp (unifSpec + W₂)))
    (f : W₁.Domain → W₂.Domain) (g : ∀ q, W₂.Range (f q) → W₁.Range q)
    (hInl : ∀ u, sim (.inl u) = (OracleSpec.query (spec := unifSpec + W₂) (.inl u) : OracleComp (unifSpec + W₂) _))
    (hInr : ∀ q, sim (.inr q) = g q <$> (OracleSpec.query (spec := unifSpec + W₂) (.inr (f q)) : OracleComp (unifSpec + W₂) _))
    (hShort : ∀ q a, ShortAnsAt W₂ b₂ (f q) a → ShortAnsAt W₁ b₁ q (g q a))
    {p₁ : (unifSpec + specAnsAt W₁ b₁).Domain → Prop} [DecidablePred p₁]
    {p₂ : (unifSpec + specAnsAt W₂ b₂).Domain → Prop} [DecidablePred p₂]
    (hU : ∀ u, p₁ (.inl u) ↔ p₂ (.inl u)) (hQ : ∀ q, p₁ (.inr q) ↔ p₂ (.inr (f q)))
    {qB : ℕ} (X : OracleComp (unifSpec + W₁) α)
    (h : IsQueryBoundP (simulateQ (restrictAnsAt (spec := W₁) b₁) X) p₁ qB) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := W₂) b₂) (simulateQ sim X)) p₂ qB := by
  let S₁ := unifSpec + specAnsAt W₁ b₁; let S₂ := unifSpec + specAnsAt W₂ b₂
  have hStep : ∀ (q₁ : S₁.Domain) (q₂ : S₂.Domain) (k₁ : S₁.Range q₁ → OracleComp S₁ α)
      (k₂ : S₂.Range q₂ → OracleComp S₂ α) (m : S₂.Range q₂ → S₁.Range q₁) (n : ℕ),
      (p₁ q₁ ↔ p₂ q₂) → IsQueryBoundP ((OracleSpec.query (spec := S₁) q₁ : OracleComp S₁ _) >>= k₁) p₁ n →
      (∀ a, IsQueryBoundP (k₁ (m a)) p₁ (if p₁ q₁ then n - 1 else n) → IsQueryBoundP (k₂ a) p₂ (if p₁ q₁ then n - 1 else n)) →
      IsQueryBoundP ((OracleSpec.query (spec := S₂) q₂ : OracleComp S₂ _) >>= k₂) p₂ n := by
    intro q₁ q₂ k₁ k₂ m n hiff hq hrec
    obtain ⟨h0, rN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hq
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨h0.imp_left (mt hiff.2), fun a => ?_⟩
    by_cases hp : p₁ q₁
    · have hp2 := hiff.1 hp; simpa [hp, hp2] using hrec a (by simpa [hp] using rN (m a))
    · have hp2 := mt hiff.2 hp; simpa [hp, hp2] using hrec a (by simpa [hp] using rN (m a))
  induction X using OracleComp.inductionOn generalizing qB with
  | pure _ => simp
  | query_bind q _ ih =>
      rcases q with u | q'
      · simp only [simulateQ_bind, simulateQ_spec_query, hInl, restrictAnsAt] at h ⊢
        exact hStep (.inl u) (.inl u) _ _ id qB (hU u) h fun r hr => ih r hr
      · simp only [simulateQ_bind, simulateQ_spec_query, hInr, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h ⊢
        exact hStep (.inr q') (.inr (f q')) _ _ (fun a => ⟨g q' a.1, hShort q' a.1 a.2⟩)
          qB (hQ q') h fun a ha => ih (g q' a.1) ha

private theorem ambEnvLiftQB_l3_of_inr {ιB ιP ιOut : Type}
    {Base : OracleSpec.{0, 0} ιB} {Prim : OracleSpec.{0, 0} ιP} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bBase : Base.Domain → ℕ} {bPrim : Prim.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim (Base + Prim) (ansBudgetSum bBase bPrim) spec_out ansOut mode clsP)
    (hEq : ∀ {ιW : Type} (W : OracleSpec.{0, 0} ιW) {α : Type} (X : OracleComp (unifSpec + (Prim + W)) α),
      AE.liftComp W X = simulateQ (liftPrimInrAdv Base Prim W) X) :
    AmbEnvLiftQB AE := fun {_} W _ _ ansW _ _ _ X hP hG => by
  rw [hEq W X]
  let f : (Prim + W).Domain → ((Base + Prim) + W).Domain := Sum.map .inr id
  let g : ∀ q, ((Base + Prim) + W).Range (f q) → (Prim + W).Range q := fun | .inl _ => id | .inr _ => id
  have hSh : ∀ q a, ShortAnsAt ((Base + Prim) + W) (ansBudgetSum (ansBudgetSum bBase bPrim) ansW) (f q) a →
      ShortAnsAt (Prim + W) (ansBudgetSum bPrim ansW) q (g q a) := by
    rintro (pq | wq) a ha
    · exact (shortAnsAt_sum_inl_iff _ _ bPrim ansW pq a).2 ((shortAnsAt_sum_inr_iff _ _ bBase bPrim pq a).1
        ((shortAnsAt_sum_inl_iff _ _ (ansBudgetSum bBase bPrim) ansW (.inr pq) a).1 ha))
    · exact (shortAnsAt_sum_inr_iff _ _ bPrim ansW wq a).2
        ((shortAnsAt_sum_inr_iff _ _ (ansBudgetSum bBase bPrim) ansW wq a).1 ha)
  have hInr : ∀ q, liftPrimInrAdv Base Prim W (.inr q) =
      g q <$> (OracleSpec.query (spec := unifSpec + ((Base + Prim) + W)) (.inr (f q))) := by
    rintro (pq | wq) <;> simp [liftPrimInrAdv, f, g]
  exact ⟨qb_simulateQ_restrictAnsAt_inj (liftPrimInrAdv Base Prim W) f g (fun _ => rfl) hInr hSh
      (fun _ => Iff.rfl) (by rintro (_ | _) <;> simp [f]) X hP,
    qb_simulateQ_restrictAnsAt_inj (liftPrimInrAdv Base Prim W) f g (fun _ => rfl) hInr hSh
      (fun _ => Iff.rfl) (by rintro (_ | _) <;> simp [f]) X hG⟩

theorem ambEnvLiftQB_l3Adv {ιB ιP ιW : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP) (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ) :
    AmbEnvLiftQB (ambEnv_l3Adv Base Prim W_leaf bBase bPrim bChal) :=
  ambEnvLiftQB_l3_of_inr _ fun {_} _ {_} _ => rfl

theorem ambEnvLiftQB_l3Coin {ιB ιP : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) :
    AmbEnvLiftQB (ambEnv_l3Coin Base Prim bBase bPrim) :=
  ambEnvLiftQB_l3_of_inr _ fun {_} _ {_} _ => rfl

/-- Query-bound preservation of `CE.liftCoin` along `restrictAnsAt`. -/
@[expose] def CoinTopEnvLiftQB {ιP ι₀ : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) : Prop :=
  ∀ {α : Type} {qP : ℕ} (X : OracleComp (unifSpec + Prim) α),
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim) bPrim) X)
      (fun q => q.isRight = true) qP →
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀) bS₀) (CE.liftCoin X))
      (fun q => q.isRight = true) qP

theorem coinTopEnvLiftQB_l2 {ιP : Type} (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) :
    CoinTopEnvLiftQB (coinTopEnv_l2 Prim bPrim) :=
  fun _ h => h

theorem coinTopEnvLiftQB_l3 {ιB ιP : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) :
    CoinTopEnvLiftQB (coinTopEnv_l3 Base Prim bBase bPrim) := fun X h =>
  qb_simulateQ_restrictAnsAt_inj (liftPrimInrCoin Base Prim) .inr (fun _ => id)
    (fun _ => rfl) (fun _ => by simp [liftPrimInrCoin])
    (fun pq a ha => (shortAnsAt_sum_inr_iff _ _ bBase bPrim pq a).1 ha)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) X h

private theorem ambLoop_qb_core {ιA ιG ιW : Type}
    {Prim_amb : OracleSpec.{0, 0} ιA} {G_in : OracleSpec.{0, 0} ιG} {W_out : OracleSpec.{0, 0} ιW}
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec W_out.Domain] [BitCodec (Σ q : W_out.Domain, W_out.Range q)]
    {bAmb : Prim_amb.Domain → ℕ} {ansG_in : G_in.Domain → ℕ} {ansOut : W_out.Domain → ℕ}
    {n_in : ℕ} {qPredIn : G_in.Domain → Prop} {St : Type}
    (run : OracleComp (unifSpec + (Prim_amb + G_in)) Bool → St → OracleComp (unifSpec + W_out) Bool)
    (Inv : St → Prop) (extra : St → ℕ)
    (pQ : (unifSpec + specAnsAt W_out ansOut).Domain → Prop) [DecidablePred pQ] (kAmb : ℕ)
    (hpU : ∀ u, ¬ pQ (.inl u))
    (hPure : ∀ b st, Inv st →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W_out) ansOut) (run (pure b) st)) pQ (extra st))
    (hUnif : ∀ u mx st,
      simulateQ (restrictAnsAt (spec := W_out) ansOut)
        (run ((OracleSpec.query (spec := unifSpec + (Prim_amb + G_in)) (.inl u) :
          OracleComp (unifSpec + (Prim_amb + G_in)) _) >>= mx) st) =
      (OracleSpec.query (spec := unifSpec + specAnsAt W_out ansOut) (.inl u) :
        OracleComp (unifSpec + specAnsAt W_out ansOut) _) >>=
        fun r => simulateQ (restrictAnsAt (spec := W_out) ansOut) (run (mx r) st))
    (hAmb : ∀ pa mx st q_rem, Inv st → 0 < q_rem →
      (∀ a, ShortAnsAt Prim_amb bAmb pa a →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := W_out) ansOut) (run (mx a) st))
          pQ (kAmb * (q_rem - 1) + extra st)) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := W_out) ansOut)
          (run ((OracleSpec.query (spec := unifSpec + (Prim_amb + G_in)) (.inr (.inl pa)) :
            OracleComp (unifSpec + (Prim_amb + G_in)) _) >>= mx) st))
        pQ (kAmb * q_rem + extra st))
    (hGame : ∀ gq mx st q_rem, Inv st →
      qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      (∀ a, ShortAnsAt G_in ansG_in gq a →
        AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn (mx a) ∧
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) (mx a))
          (fun q => q matches .inr (.inl _)) q_rem) →
      (∀ a, ShortAnsAt G_in ansG_in gq a → ∀ st', Inv st' →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := W_out) ansOut) (run (mx a) st'))
          pQ (kAmb * q_rem + extra st')) →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := W_out) ansOut)
          (run ((OracleSpec.query (spec := unifSpec + (Prim_amb + G_in)) (.inr (.inr gq)) :
            OracleComp (unifSpec + (Prim_amb + G_in)) _) >>= mx) st))
        pQ (kAmb * q_rem + extra st))
    (oa : OracleComp (unifSpec + (Prim_amb + G_in)) Bool) (q_rem : ℕ) (st : St)
    (hSh : AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa)
    (hQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) oa)
      (fun q => q matches .inr (.inl _)) q_rem)
    (hInv : Inv st) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := W_out) ansOut) (run oa st))
      pQ (kAmb * q_rem + extra st) := by
  induction oa using OracleComp.inductionOn generalizing q_rem st with
  | pure b => exact isQueryBoundP_mono_nat (hPure b st hInv) (by omega)
  | query_bind q mx ih =>
      rcases q with u | (pa | gq)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        have rQB := qb_restrictAnsAt_unif_inv (by simp) hQB
        rw [hUnif, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (hpU u), fun r => by
          simp only [hpU u, ↓reduceIte]; exact ih r q_rem st (hSh r) (rQB r) hInv⟩
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        obtain ⟨hq0, rQB⟩ := qb_restrictAnsAt_inr_inv hQB
        exact hAmb pa mx st q_rem hInv (hq0 (by simp)) fun a hShA =>
          ih a (q_rem - 1) st (hSh a hShA)
            (by simpa using rQB a ((shortAnsAt_sum_inl_iff _ _ bAmb ansG_in pa a).2 hShA)) hInv
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        have rQB := fun a hA => by
          simpa using (qb_restrictAnsAt_inr_inv hQB).2 a ((shortAnsAt_sum_inr_iff _ _ bAmb ansG_in gq a).2 hA)
        exact hGame gq mx st q_rem hInv hSh.1 hSh.2.1
          (fun a hA => ⟨hSh.2.2 a hA, rQB a hA⟩)
          (fun a hA st' hI' => ih a q_rem st' (hSh.2.2 a hA) (rQB a hA) hI')

private theorem qb_step_amb {ιW : Type} {W_out : OracleSpec.{0, 0} ιW}
    [BitCodec W_out.Domain] [BitCodec (Σ q : W_out.Domain, W_out.Range q)]
    {ansOut : W_out.Domain → ℕ}
    {pQ : (unifSpec + specAnsAt W_out ansOut).Domain → Prop} [DecidablePred pQ]
    {kAmb q_rem extra : ℕ} {qOut : W_out.Domain}
    {f : W_out.Range qOut → OracleComp (unifSpec + specAnsAt W_out ansOut) Bool}
    (hkAmb : (if pQ (.inr qOut) then 1 else 0) ≤ kAmb) (hq0 : 0 < q_rem)
    (hRec : ∀ a, ShortAnsAt W_out ansOut qOut a → IsQueryBoundP (f a) pQ (kAmb * (q_rem - 1) + extra)) :
    IsQueryBoundP
      ((OracleSpec.query (spec := unifSpec + specAnsAt W_out ansOut) (.inr qOut) :
        OracleComp (unifSpec + specAnsAt W_out ansOut) _) >>= fun a => f a.1)
      pQ (kAmb * q_rem + extra) := by
  rw [isQueryBoundP_query_bind_iff]
  by_cases hpa : pQ (.inr qOut)
  · simp only [hpa, ↓reduceIte] at hkAmb
    have hMul : kAmb * (q_rem - 1) + 1 ≤ kAmb * q_rem := by
      have := Nat.mul_le_mul_left kAmb (show q_rem - 1 + 1 ≤ q_rem by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    refine ⟨Or.inr (by omega), fun a => ?_⟩
    simp only [hpa, ↓reduceIte]
    exact isQueryBoundP_mono_nat (hRec a.1 a.2) (by omega)
  · refine ⟨Or.inl hpa, fun a => ?_⟩
    simp only [hpa, ↓reduceIte]
    have hMul : kAmb * (q_rem - 1) ≤ kAmb * q_rem := Nat.mul_le_mul_left kAmb (by omega)
    exact isQueryBoundP_mono_nat (hRec a.1 a.2) (by omega)

section AdvQBSection

variable {ιP ιA ιG ιW ιOut ιT : Type}
  {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA}
  {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
  {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
  [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
  [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}

private theorem ambHandleLoop_qb_gen
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    {r w : ℕ} (handleP : RAMProgram r) (tStepFn : G_in.Domain → ℕ)
    (game : GameWireCodec G_in) (cAOut : WireCodec Bool)
    (cont : Bool × RAMSnapshot r → OracleComp (unifSpec + (Prim_amb + G_out)) Bool)
    (Inv : ℕ → RAMSnapshot r → Prop)
    (pQ : (unifSpec + specAnsAt (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)).Domain → Prop)
    [DecidablePred pQ] (kAmb qStep qFin : ℕ)
    (hpU : ∀ u, ¬ pQ (.inl u)) (hkAmb : ∀ pa, (if pQ (.inr (.inl pa)) then 1 else 0) ≤ kAmb)
    (hFin : ∀ f_inv snap b, Inv f_inv snap →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
        (cont (b, snap))) pQ qFin)
    (hStep : ∀ f_inv' snap, Inv (f_inv' + 1) snap →
      ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        let stC := simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
          (AE.liftComp G_out (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none
            handleP (tStepFn gq) snap (game.encQ gq)))
        IsQueryBoundP stC pQ qStep ∧
        ∀ p ∈ support stC, ShortAnsAt G_in ansG_in gq (game.decR gq p.1) ∧ Inv f_inv' p.2)
    (oa : OracleComp (unifSpec + (Prim_amb + G_in)) Bool) (q_rem fuel f_inv : ℕ)
    (snap : RAMSnapshot r) (hLe : fuel ≤ f_inv)
    (hSh : AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa)
    (hQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) oa)
      (fun q => q matches .inr (.inl _)) q_rem)
    (hInv : Inv f_inv snap) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out))
        (ambHandleLoop AE.liftComp w RAMMacros.none handleP tStepFn game cAOut oa fuel snap >>= cont))
      pQ (kAmb * q_rem + fuel * qStep + qFin) := by
  refine isQueryBoundP_mono_nat
    (ambLoop_qb_core (St := ℕ × ℕ × RAMSnapshot r)
      (fun o st => ambHandleLoop AE.liftComp w RAMMacros.none handleP tStepFn game cAOut o st.1 st.2.2 >>= cont)
      (fun st => st.1 ≤ st.2.1 ∧ Inv st.2.1 st.2.2) (fun st => st.1 * qStep + qFin) pQ kAmb hpU
      (fun b st hI => by simp only [ambHandleLoop, OracleComp.construct_pure, pure_bind]; exact isQueryBoundP_mono_nat (hFin _ _ b hI.2) (by omega))
      (fun _ _ _ => by simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind, simulateQ_spec_query, restrictAnsAt]; rfl)
      (fun pa _ _ _ _ hq0 hRec => by
        simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, Function.comp, pure_bind]
        refine qb_step_amb (hkAmb pa) hq0 fun a hA => by
          simpa only [simulateQ_bind] using hRec a ((shortAnsAt_sum_inl_iff _ _ bAmb ansG_out pa a).1 hA))
      (fun gq _ ⟨fl, fi, sn⟩ _ ⟨hL, hI⟩ hqP hgq _ hRec => by
        cases fl with
        | zero => simp only [ambHandleLoop, OracleComp.construct_query_bind, pure_bind]; exact isQueryBoundP_mono_nat (hFin fi sn cAOut.defaultVal hI) (by omega)
        | succ fl' =>
            dsimp only at hL hI
            obtain ⟨fi', rfl⟩ : ∃ fi', fi = fi' + 1 := ⟨fi - 1, by omega⟩
            obtain ⟨hSQB, hSSupp⟩ := hStep fi' sn hI gq hqP hgq
            simp only [ambHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
            apply isQueryBoundP_bind_le hSQB
            · intro p hp; obtain ⟨hShAns, hI'⟩ := hSSupp p hp
              simpa only [ambHandleLoop, simulateQ_bind] using hRec _ hShAns (fl', fi', p.2) ⟨by dsimp only; omega, hI'⟩
            · rw [Nat.add_mul, Nat.one_mul]; omega)
      oa q_rem (fuel, f_inv, snap) hSh hQB ⟨hLe, hInv⟩)
    (by dsimp only; omega)

/-- **1-Stage `step1AdvSub` `IsQueryBoundP` along `restrictAnsAt`:** propagates any child `.inr (.inl _)`
query bound `q_sub` to `q_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim)` and bounds
`.inr (.inr _)` by `Q_init.qGame + qFuel * Q_step.qGame + Q_fin.qGame`. -/
theorem step1_isQueryBoundP_restrictAnsAt
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    (hLiftQB : AmbEnvLiftQB AE)
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (Prim + G_out) T In aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : PhaseQSpec} {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws outInLen toIn
      inMode paMode qFuel Q_init Q_step Q_fin Inv)
    {q_sub : ℕ}
    (hSubQB : ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) (sub.comp a))
        (fun q => q matches .inr (.inl _)) q_sub)
    (x_out : outIn) :
    let comp_out := ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) comp_out)
      (fun q => q matches .inr (.inl _))
      (q_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim)) ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) comp_out)
      (fun q => q matches .inr (.inr _))
      (Q_init.qGame + qFuel * Q_step.qGame + Q_fin.qGame) := by
  let simOut : ∀ {α : Type}, OracleComp (unifSpec + (Prim_amb + G_out)) α →
      OracleComp (unifSpec + specAnsAt (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) α :=
    fun X => simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) X
  let finC : Bool × RAMSnapshot R.r → OracleComp (unifSpec + (Prim_amb + G_out)) Bool :=
    fun (b, snap₁) => AE.liftComp G_out (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none
      R.finishP R.tFin snap₁ (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  have mk : ∀ (pQ : (unifSpec + specAnsAt (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)).Domain → Prop)
      [DecidablePred pQ] (kAmb : ℕ) (qOf : PhaseQSpec → ℕ),
      (∀ u, ¬ pQ (.inl u)) → (∀ pa, (if pQ (.inr (.inl pa)) then 1 else 0) ≤ kAmb) →
      (∀ {α : Type} {Q : PhaseQSpec} {X : OracleComp (unifSpec + (Prim + G_out)) α},
        SplitQWithin w bPrim ansG_out Q.bPrimWords
          (simulateQ (restrictAnsAt (spec := Prim + G_out) (ansBudgetSum bPrim ansG_out)) X)
          Q.qPrim Q.wPrimExtra Q.qGame →
        IsQueryBoundP (simOut (AE.liftComp G_out X)) pQ (qOf Q)) →
      IsQueryBoundP (simOut (ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
        pQ (kAmb * q_sub + (qOf Q_init + qFuel * qOf Q_step + qOf Q_fin)) := by
    intro pQ _ kAmb qOf hpU hkA hL
    obtain ⟨hHI, _, hQI⟩ := S.hInit x_out
    dsimp only [ambEval1, simOut]; rw [simulateQ_bind]
    apply isQueryBoundP_bind_le (q₂ := kAmb * q_sub + qFuel * qOf Q_step + qOf Q_fin) (hL hQI)
    · intro p₀ hp₀; obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)
      exact ambHandleLoop_qb_gen AE R.handleP (stepFuel w R.tStep R.tStepK ws.game)
        ws.game ws.cAOut finC Inv pQ kAmb (qOf Q_step) (qOf Q_fin) hpU hkA
        (fun f sn b hI => isQueryBoundP_simulateQ_bind_pure _ (hL (S.hFin f sn hI b).2.2) ws.cOut.decodeOut)
        (fun f sn hI gq hqP hgq =>
          let ⟨hHS, _, hQS⟩ := S.hStep f sn hI gq hqP hgq
          ⟨hL hQS, fun p hp =>
            let ⟨hLen, hSig, hI'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHS p (S.hLiftSupp.1 _ hp)
            ⟨shortAnsAt_of_pair_encode_append hLen hSig, hI'⟩⟩)
        _ q_sub qFuel qFuel p₀.2 le_rfl (sub.hShort _) (hSubQB _) hInv₀
    · omega
  refine ⟨?_, ?_⟩
  · simpa using mk _ 1 PhaseQSpec.qPrim (by simp) (by simp)
      (fun h => (hLiftQB _ (isQueryBoundP_of_splitQWithin h).1 (isQueryBoundP_of_splitQWithin h).2).1)
  · simpa using mk _ 0 PhaseQSpec.qGame (by simp) (by simp)
      (fun h => (hLiftQB _ (isQueryBoundP_of_splitQWithin h).1 (isQueryBoundP_of_splitQWithin h).2).2)

/-- **Shared-Fuel 2-Stage `step2AdvSubShared` `IsQueryBoundP` along `restrictAnsAt`.** -/
theorem step2Shared_isQueryBoundP_restrictAnsAt
    {AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP}
    (hLiftQB : AmbEnvLiftQB AE) {nAns_in : ℕ}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : ℕ → RAMSnapshot R.r → Prop} {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    {q_sub : ℕ}
    (hSubQB : ∀ a : aIn,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := Prim_amb + G_in) (ansBudgetSum bAmb ansG_in)) (sub.comp a))
        (fun q => q matches .inr (.inl _)) q_sub)
    (x_out : outIn) :
    let comp_out := ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) comp_out)
      (fun q => q matches .inr (.inl _))
      (q_sub + (Q_init.qPrim + qFuel * Q_pre.qPrim + Q_res.qPrim +
        qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)) ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) comp_out)
      (fun q => q matches .inr (.inr _))
      (Q_init.qGame + qFuel * Q_pre.qGame + Q_res.qGame +
        qFuel * Q_post.qGame + Q_cd.qGame + Q_fin.qGame) := by
  let simOut : ∀ {α : Type}, OracleComp (unifSpec + (Prim_amb + G_out)) α →
      OracleComp (unifSpec + specAnsAt (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) α :=
    fun X => simulateQ (restrictAnsAt (spec := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)) X
  have mk : ∀ (pQ : (unifSpec + specAnsAt (Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)).Domain → Prop)
      [DecidablePred pQ] (kAmb : ℕ) (qOf : PhaseQSpec → ℕ),
      (∀ u, ¬ pQ (.inl u)) → (∀ pa, (if pQ (.inr (.inl pa)) then 1 else 0) ≤ kAmb) →
      (∀ {α : Type} {Q : PhaseQSpec} {X : OracleComp (unifSpec + (Prim + G_out)) α},
        SplitQWithin w bPrim ansG_out Q.bPrimWords
          (simulateQ (restrictAnsAt (spec := Prim + G_out) (ansBudgetSum bPrim ansG_out)) X)
          Q.qPrim Q.wPrimExtra Q.qGame →
        IsQueryBoundP (simOut (AE.liftComp G_out X)) pQ (qOf Q)) →
      IsQueryBoundP (simOut (ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
        pQ (kAmb * q_sub + (qOf Q_init + qFuel * qOf Q_pre + qOf Q_res +
          qFuel * qOf Q_post + qOf Q_cd + qOf Q_fin)) := by
    intro pQ _ kAmb qOf hpU hkA hL
    have hF0 : ∀ sn, InvFin sn → ∀ b,
        IsQueryBoundP (simOut (ambPostCont AE.liftComp R w RAMMacros.none ws (b, sn))) pQ (qOf Q_fin) :=
      fun sn hIF b => isQueryBoundP_simulateQ_bind_pure _ (hL (S.hFin sn hIF b).2.2) ws.cOut.decodeOut
    have hCDFin : ∀ f_cd f₁ sn b, InvPre f₁ sn →
        IsQueryBoundP (simOut ((AE.liftComp G_out (evalRAMPhase (spec := Prim + G_out) w RAMMacros.none
            R.chDoneP R.tCD sn (ws.cAOut.encode b)) >>=
          fun p => pure (f_cd, (ws.cCh.decodeOut p.1, .done b p.2))) >>=
          fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2)) pQ (qOf Q_cd + qOf Q_fin) := by
      intro f_cd f₁ sn b hIPre
      obtain ⟨hHC, _, hQC⟩ := S.hCD f₁ sn hIPre b
      dsimp only [simOut]; rw [bind_assoc, simulateQ_bind]
      refine isQueryBoundP_bind_add (hL hQC) fun p hp => ?_
      have hIF := support_restrictAnsAt_evalRAMPhase_of_halts hHC p (S.hLiftSupp.1 _ hp)
      simp only [pure_bind, ambStage2Cont]; exact hF0 p.2 hIF b
    obtain ⟨hHI, _, hQI⟩ := S.hInit x_out
    dsimp only [ambEval2Shared, simOut]; rw [simulateQ_bind]
    apply isQueryBoundP_bind_le
      (q₂ := kAmb * q_sub + (qFuel * qOf Q_pre + qOf Q_res + qFuel * qOf Q_post + qOf Q_cd + qOf Q_fin)) (hL hQI)
    · intro p₀ hp₀
      obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)
      exact ambLoop_qb_core (St := ℕ × RAMSnapshot R.r)
        (fun o st => ambStage1LoopShared AE.liftComp w RAMMacros.none R.handlePreP
          (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut o st.1 st.2 >>=
          fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2)
        (fun st => st.1 ≤ qFuel ∧ InvPre st.1 st.2)
        (fun st => st.1 * qOf Q_pre + qOf Q_res + qFuel * qOf Q_post + qOf Q_cd + qOf Q_fin) pQ kAmb hpU
        (fun b st hI => by simp only [ambStage1LoopShared, OracleComp.construct_pure]; exact isQueryBoundP_mono_nat (hCDFin st.1 st.1 st.2 b hI.2) (by omega))
        (fun _ _ _ => by simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind, simulateQ_spec_query, restrictAnsAt]; rfl)
        (fun pa _ _ _ _ hq0 hRec => by
          simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind,
            simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, Function.comp, pure_bind]
          refine qb_step_amb (hkA pa) hq0 fun a hA => by
            simpa only [simulateQ_bind] using hRec a ((shortAnsAt_sum_inl_iff _ _ bAmb ansG_out pa a).1 hA))
        (fun gq _ ⟨f₁, sn⟩ q_r ⟨hFLe, hIPre⟩ hqP hgq hNext hRec => by
          cases f₁ with
          | zero => simp only [ambStage1LoopShared, OracleComp.construct_query_bind]; exact isQueryBoundP_mono_nat (hCDFin 0 0 sn ws.cAOut.defaultVal hIPre) (by omega)
          | succ f₁' =>
              dsimp only at hFLe hIPre
              obtain ⟨hHPre, _, hQPre⟩ := S.hPre f₁' sn hIPre gq hqP hgq
              simp only [ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
              apply isQueryBoundP_bind_le
                (q₂ := kAmb * q_r + (f₁' * qOf Q_pre + qOf Q_res + qFuel * qOf Q_post + qOf Q_cd + qOf Q_fin)) (hL hQPre)
              · intro p hp
                have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p (S.hLiftSupp.1 _ hp)
                rcases p with ⟨_ | ⟨_ | _, tl⟩, sn'⟩
                · exact isQueryBoundP_mono_nat
                    (by
                      simpa only [ambStage1LoopShared, simulateQ_bind] using
                        hRec _ (shortAnsAt_of_pair_encode_append hPostP.1 (by simpa using hPostP.2.1))
                          (f₁', sn') ⟨by dsimp only; omega, hPostP.2.2⟩) (by omega)
                · exact isQueryBoundP_mono_nat
                    (by
                      simpa only [ambStage1LoopShared, simulateQ_bind] using
                        hRec _ (shortAnsAt_of_pair_encode_append hPostP.1 hPostP.2.1)
                          (f₁', sn') ⟨by dsimp only; omega, hPostP.2.2⟩) (by omega)
                · obtain ⟨hHRes, _, hQRes⟩ := hPostP
                  simp only [simulateQ_pure, pure_bind, ambStage2Cont, simulateQ_bind]
                  apply isQueryBoundP_bind_le (q₂ := kAmb * q_r + qFuel * qOf Q_post + qOf Q_fin) (hL hQRes)
                  · intro pr hpr
                    obtain ⟨hLen, hSig, hIP₁⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr (S.hLiftSupp.1 _ hpr)
                    have hShA := shortAnsAt_of_pair_encode_append hLen hSig
                    have hMulLe : f₁' * qOf Q_post ≤ qFuel * qOf Q_post := Nat.mul_le_mul_right _ (by omega)
                    simpa only [simulateQ_bind] using isQueryBoundP_mono_nat
                      (ambHandleLoop_qb_gen AE R.handlePostP (stepFuel w R.tPost R.tPostK ws.game)
                        ws.game ws.cAOut (ambPostCont AE.liftComp R w RAMMacros.none ws) InvPost
                        pQ kAmb (qOf Q_post) (qOf Q_fin) hpU hkA (fun f sn b hI => hF0 sn (S.hPostFin f sn hI) b)
                        (fun f sn hI gq' hqP' hgq' =>
                          let ⟨hHP, _, hQP0⟩ := S.hPost f sn hI gq' hqP' hgq'
                          ⟨hL hQP0, fun q hq =>
                            let ⟨hL', hS', hI'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHP q (S.hLiftSupp.1 _ hq)
                            ⟨shortAnsAt_of_pair_encode_append hL' hS', hI'⟩⟩)
                        _ q_r f₁' qFuel pr.2 (by omega) (hNext _ hShA).1 (hNext _ hShA).2 hIP₁) (by omega)
                  · omega
              · rw [Nat.add_mul, Nat.one_mul]; omega)
        _ q_sub (qFuel, p₀.2) (sub.hShort _) (hSubQB _) ⟨le_rfl, hInv₀⟩
    · omega
  refine ⟨?_, ?_⟩
  · simpa using mk _ 1 PhaseQSpec.qPrim (by simp) (by simp)
      (fun h => (hLiftQB _ (isQueryBoundP_of_splitQWithin h).1 (isQueryBoundP_of_splitQWithin h).2).1)
  · simpa using mk _ 0 PhaseQSpec.qGame (by simp) (by simp)
      (fun h => (hLiftQB _ (isQueryBoundP_of_splitQWithin h).1 (isQueryBoundP_of_splitQWithin h).2).2)

end AdvQBSection

private theorem support_simulateQ_subset {ι₁ ι₂ α : Type}
    {sp₁ : OracleSpec.{0, 0} ι₁} {sp₂ : OracleSpec.{0, 0} ι₂}
    (f : QueryImpl sp₁ (OracleComp sp₂)) (Y : OracleComp sp₁ α) :
    support (simulateQ f Y) ⊆ support Y := by
  induction Y using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      intro x hx; rw [simulateQ_bind, mem_support_bind_iff] at hx
      obtain ⟨a, _, hx'⟩ := hx; exact (mem_support_bind_iff _ _ _).2 ⟨a, by simp, ih a hx'⟩

section CoinQBSection

variable {ιP ι₀ ιG ιT : Type}
  {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
  {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
  [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}

private theorem support_restrictAnsAt_liftCoin_subset
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) {α : Type} (X : OracleComp (unifSpec + Prim) α) :
    support (simulateQ (restrictAnsAt (spec := S₀) bS₀) (CE.liftCoin X)) ⊆
      support (simulateQ (restrictAnsAt (spec := Prim) bPrim) X) := by
  rw [CE.restrict_liftCoin_eq X]; exact support_simulateQ_subset _ _

private theorem ambCoinHandleLoop_qb_gen
    (CE : CoinTopEnv Prim bPrim S₀ bS₀) {r w : ℕ}
    (handleP : RAMProgram r) (tStepFn : G_in.Domain → ℕ)
    (game : GameWireCodec G_in) (cAOut : WireCodec Bool)
    (cont : Bool × RAMSnapshot r → OracleComp (unifSpec + S₀) Bool)
    (Inv : ℕ → RAMSnapshot r → Prop) (qStep qFin : ℕ)
    (hFin : ∀ fuel snap b, Inv fuel snap →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀) bS₀) (cont (b, snap)))
        (fun q => q.isRight = true) qFin)
    (hStep : ∀ fuel' snap, Inv (fuel' + 1) snap →
      ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        let stC := simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none
            handleP (tStepFn gq) snap (game.encQ gq)))
        IsQueryBoundP stC (fun q => q.isRight = true) qStep ∧
        ∀ p ∈ support stC, ShortAnsAt G_in ansG_in gq (game.decR gq p.1) ∧ Inv fuel' p.2)
    (oa : OracleComp (unifSpec + (S₀ + G_in)) Bool) (q_rem fuel : ℕ) (snap : RAMSnapshot r)
    (hSh : AllGameQueriesShortWhere S₀ G_in bS₀ ansG_in n_in qPredIn oa)
    (hQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) oa)
      (fun q => q matches .inr (.inl _)) q_rem)
    (hInv : Inv fuel snap) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (ambCoinHandleLoop CE.liftCoin w RAMMacros.none handleP tStepFn game cAOut oa fuel snap >>= cont))
      (fun q => q.isRight = true) (q_rem + fuel * qStep + qFin) := by
  refine isQueryBoundP_mono_nat
    (ambLoop_qb_core (St := ℕ × RAMSnapshot r)
      (fun o st => ambCoinHandleLoop CE.liftCoin w RAMMacros.none handleP tStepFn game cAOut o st.1 st.2 >>= cont)
      (fun st => Inv st.1 st.2) (fun st => st.1 * qStep + qFin) (fun q => q.isRight = true) 1 (by simp)
      (fun b st hI => by simp only [ambCoinHandleLoop, OracleComp.construct_pure, pure_bind]; exact isQueryBoundP_mono_nat (hFin _ _ b hI) (by omega))
      (fun _ _ _ => by simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind, simulateQ_spec_query, restrictAnsAt]; rfl)
      (fun _ _ _ _ _ hq0 hRec => by
        simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, Function.comp, pure_bind]
        refine qb_step_amb ?_ hq0 fun a hA => by simpa only [simulateQ_bind] using hRec a hA
        simp)
      (fun gq _ ⟨fl, sn⟩ _ hI hqP hgq _ hRec => by
        cases fl with
        | zero => simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, pure_bind]; exact isQueryBoundP_mono_nat (hFin 0 sn cAOut.defaultVal hI) (by omega)
        | succ fl' =>
            obtain ⟨hSQB, hSSupp⟩ := hStep fl' sn hI gq hqP hgq
            simp only [ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
            apply isQueryBoundP_bind_le hSQB
            · intro p hp; obtain ⟨hShA, hI'⟩ := hSSupp p hp
              simpa only [ambCoinHandleLoop, simulateQ_bind] using hRec _ hShA (fl', p.2) hI'
            · rw [Nat.add_mul, Nat.one_mul]; omega)
      oa q_rem (fuel, snap) hSh hQB hInv)
    (by dsimp only; omega)

/-- **1-Stage `ambCoinEval1` `IsQueryBoundP` along `restrictAnsAt`.** -/
theorem coin1_isQueryBoundP_restrictAnsAt
    {CE : CoinTopEnv Prim bPrim S₀ bS₀} (hLiftQB : CoinTopEnvLiftQB CE)
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in Prim T In Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : CoinPhaseQSpec}
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom
      R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (o : Ctx) {q_sub : ℕ}
    (hSubQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) ((sub o).comp ()))
      (fun q => q matches .inr (.inl _)) q_sub)
    (rc : BitVec 256 × BitVec 256) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
      (fun q => q.isRight = true)
      (q_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim)) := by
  let finC : Bool × RAMSnapshot R.r → OracleComp (unifSpec + S₀) Bool :=
    fun (b, snap₁) => CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₁
      (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc
  dsimp only [ambCoinEval1]; rw [simulateQ_bind]
  apply isQueryBoundP_bind_le (hLiftQB _ (isQueryBoundP_of_coinQWithin hQI))
  · intro p₀ hp₀
    have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀
      (support_restrictAnsAt_liftCoin_subset CE _ hp₀)
    exact ambCoinHandleLoop_qb_gen CE R.handleP (stepFuel w R.tStep R.tStepK ws.game)
      ws.game ws.cAOut finC (Inv o) Q_step.qPrim Q_fin.qPrim
      (fun fuel snap b hInv => by
        dsimp only [finC]; rw [S.hAOutEnc b]
        exact isQueryBoundP_simulateQ_bind_pure _
          (hLiftQB _ (isQueryBoundP_of_coinQWithin (S.hFin o fuel snap hInv b).2.2)) ws.cOut.decodeOut)
      (fun fuel' snap hInv gq hqP hgqFit => by
        obtain ⟨hHS, _, hQS⟩ := S.hStep o fuel' snap hInv gq hgqFit hqP
        exact ⟨hLiftQB _ (isQueryBoundP_of_coinQWithin hQS), fun p hp =>
          let ⟨hLen, hSig, hInv'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHS p
            (support_restrictAnsAt_liftCoin_subset CE _ hp)
          ⟨shortAnsAt_of_pair_encode_append hLen hSig, hInv'⟩⟩)
      _ q_sub qFuel p₀.2 ((sub o).hShort ()) hSubQB hInv₀
  · omega

/-- **2-Stage `ambCoinEval2` `IsQueryBoundP` along `restrictAnsAt`.** -/
theorem coin2_isQueryBoundP_restrictAnsAt
    {CE : CoinTopEnv Prim bPrim S₀ bS₀} (hLiftQB : CoinTopEnvLiftQB CE) {nAns_in : ℕ}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel₁ qFuel₂ : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec}
    {InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop} {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (o : Ctx) {q_sub : ℕ}
    (hSubQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + G_in) (ansBudgetSum bS₀ ansG_in)) ((sub o).comp ()))
      (fun q => q matches .inr (.inl _)) q_sub)
    (rc : BitVec 256 × BitVec 256) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        (ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂))
      (fun q => q.isRight = true)
      (q_sub + (Q_init.qPrim + qFuel₁ * Q_pre.qPrim + Q_res.qPrim +
        qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)) := by
  let finC : Bool × RAMSnapshot R.r → OracleComp (unifSpec + S₀) Bool :=
    fun (b, snap₂) => CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.finishP R.tFin snap₂
      (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  have hFinQB : ∀ snap, InvFin o snap → ∀ b,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀) bS₀) (finC (b, snap)))
        (fun q => q.isRight = true) Q_fin.qPrim := fun snap hIF b => by
    dsimp only [finC]; rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]
    exact isQueryBoundP_simulateQ_bind_pure _
      (hLiftQB _ (isQueryBoundP_of_coinQWithin (S.hFin o snap hIF b).2.2)) ws.cOut.decodeOut
  have hCDFinQB : ∀ fuel₁ snap, InvPre o fuel₁ snap → ∀ b,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := S₀) bS₀)
        ((CE.liftCoin (evalRAMPhase (spec := Prim) w RAMMacros.none R.chDoneP R.tCD snap
            (ws.cAOut.encode b)) >>=
          fun p => pure (ws.cCh.decodeOut p.1, .done b p.2)) >>=
          ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂))
        (fun q => q.isRight = true) (Q_cd.qPrim + Q_fin.qPrim) := fun fuel₁ snap hIPre b => by
    rw [S.hAOutEnc b]; obtain ⟨hHC, _, hQC⟩ := S.hCD o fuel₁ snap hIPre b
    rw [bind_assoc, simulateQ_bind]
    refine isQueryBoundP_bind_add (hLiftQB _ (isQueryBoundP_of_coinQWithin hQC)) fun p hp => ?_
    have hIF := support_restrictAnsAt_evalRAMPhase_of_halts hHC p (support_restrictAnsAt_liftCoin_subset CE _ hp)
    simp only [pure_bind, ambCoinEval2Cont]; exact hFinQB p.2 hIF b
  have hPostLoop := fun oa q_rem fuel₂ snap hSh hQB hIPost =>
    ambCoinHandleLoop_qb_gen CE R.handlePostP (stepFuel w R.tPost R.tPostK ws.game)
      ws.game ws.cAOut finC (InvPost o) Q_post.qPrim Q_fin.qPrim
      (fun fuel snap b hIP => hFinQB snap (S.hPostFin o fuel snap hIP) b)
      (fun fuel' snap hIP gq hqP hgq =>
        let ⟨hHP, _, hQP0⟩ := S.hPost o fuel' snap hIP gq hgq hqP
        ⟨hLiftQB _ (isQueryBoundP_of_coinQWithin hQP0), fun p hp =>
          let ⟨hLen, hSig, hInv'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHP p
            (support_restrictAnsAt_liftCoin_subset CE _ hp)
          ⟨shortAnsAt_of_pair_encode_append hLen hSig, hInv'⟩⟩)
      oa q_rem fuel₂ snap hSh hQB hIPost
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc
  dsimp only [ambCoinEval2]; rw [simulateQ_bind]
  apply isQueryBoundP_bind_le
    (q₂ := 1 * q_sub + (qFuel₁ * Q_pre.qPrim + Q_res.qPrim + qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim))
    (hLiftQB _ (isQueryBoundP_of_coinQWithin hQI))
  · intro p₀ hp₀
    have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (support_restrictAnsAt_liftCoin_subset CE _ hp₀)
    exact ambLoop_qb_core (St := ℕ × RAMSnapshot R.r)
      (fun oa st => ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa st.1 st.2 >>=
        ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂)
      (fun st => InvPre o st.1 st.2)
      (fun st => st.1 * Q_pre.qPrim + Q_res.qPrim + qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)
      (fun q => q.isRight = true) 1 (by simp)
      (fun b st hI => by simp only [ambCoinStage1Loop, OracleComp.construct_pure]; exact isQueryBoundP_mono_nat (hCDFinQB st.1 st.2 hI b) (by omega))
      (fun _ _ _ => by simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind, simulateQ_spec_query, restrictAnsAt]; rfl)
      (fun _ _ _ _ _ hq0 hRec => by
        simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, Function.comp, pure_bind]
        refine qb_step_amb ?_ hq0 fun a hA => by simpa only [simulateQ_bind] using hRec a hA
        simp)
      (fun gq _ ⟨f₁, sn⟩ q_r hIPre hqP hgq hNext hRec => by
        cases f₁ with
        | zero => simp only [ambCoinStage1Loop, OracleComp.construct_query_bind]; exact isQueryBoundP_mono_nat (hCDFinQB 0 sn hIPre ws.cAOut.defaultVal) (by omega)
        | succ f₁' =>
            obtain ⟨hHPre, _, hQPre⟩ := S.hPre o f₁' sn hIPre gq hgq hqP
            simp only [ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
            apply isQueryBoundP_bind_le
              (q₂ := 1 * q_r + (f₁' * Q_pre.qPrim + Q_res.qPrim + qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim))
              (hLiftQB _ (isQueryBoundP_of_coinQWithin hQPre))
            · intro p hp
              have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p (support_restrictAnsAt_liftCoin_subset CE _ hp)
              rcases p with ⟨_ | ⟨_ | _, tl⟩, sn'⟩
              · exact isQueryBoundP_mono_nat
                  (by
                    simpa only [ambCoinStage1Loop, simulateQ_bind] using
                      hRec _ (shortAnsAt_of_pair_encode_append hPostP.1 (by simpa using hPostP.2.1))
                        (f₁', sn') hPostP.2.2) (by omega)
              · exact isQueryBoundP_mono_nat
                  (by
                    simpa only [ambCoinStage1Loop, simulateQ_bind] using
                      hRec _ (shortAnsAt_of_pair_encode_append hPostP.1 hPostP.2.1)
                        (f₁', sn') hPostP.2.2) (by omega)
              · obtain ⟨hHRes, _, hQRes⟩ := hPostP
                simp only [simulateQ_pure, pure_bind]; unfold ambCoinEval2Cont; rw [simulateQ_bind]
                apply isQueryBoundP_bind_le (hLiftQB _ (isQueryBoundP_of_coinQWithin hQRes))
                · intro pr hpr
                  obtain ⟨hLen, hSig, hIP₁⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr
                    (support_restrictAnsAt_liftCoin_subset CE _ hpr)
                  have hShA := shortAnsAt_of_pair_encode_append hLen hSig
                  exact hPostLoop _ q_r qFuel₂ pr.2 (hNext _ hShA).1 (hNext _ hShA).2 hIP₁
                · omega
            · rw [Nat.add_mul, Nat.one_mul]; omega)
      _ q_sub (qFuel₁, p₀.2) ((sub o).hShort ()) hSubQB hInv₀
  · omega

end CoinQBSection

/-! ### `eqOnHonest`, Ambient Semantic Commutation, Tight-Fuel Congruence, & `capQ`-Stripping (`§3c`) -/

/-- Observational equality of `oa₁, oa₂ : OracleComp (unifSpec + W) α` along all branches whose
`W`-answers satisfy both `honestW` and `ShortAnsAt W ansW`. -/
@[expose] def eqOnHonest {ι : Type} (W : OracleSpec.{0, 0} ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (honestW : (q : W.Domain) → W.Range q → Prop) {α : Type}
    (oa₁ oa₂ : OracleComp (unifSpec + W) α) : Prop :=
  simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW q a)) oa₁ =
    simulateQ (restrictHonest (fun q a => honestW q a ∧ ShortAnsAt W ansW q a)) oa₂

theorem eqOnHonest_refl {ι : Type} (W : OracleSpec.{0, 0} ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) (honestW : (q : W.Domain) → W.Range q → Prop) {α : Type}
    (oa : OracleComp (unifSpec + W) α) :
    eqOnHonest W ansW honestW oa oa := rfl

theorem eqOnHonest.symm {ι : Type} {W : OracleSpec.{0, 0} ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop} {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + W) α}
    (h : eqOnHonest W ansW honestW oa₁ oa₂) :
    eqOnHonest W ansW honestW oa₂ oa₁ :=
  Eq.symm h

theorem eqOnHonest.trans {ι : Type} {W : OracleSpec.{0, 0} ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop} {α : Type}
    {oa₁ oa₂ oa₃ : OracleComp (unifSpec + W) α}
    (h₁ : eqOnHonest W ansW honestW oa₁ oa₂)
    (h₂ : eqOnHonest W ansW honestW oa₂ oa₃) :
    eqOnHonest W ansW honestW oa₁ oa₃ :=
  Eq.trans h₁ h₂

/-- `eqOnAnsAt` implies `eqOnHonest` for any additional answer predicate `honestW`. -/
theorem eqOnHonest_of_eqOnAnsAt {ι : Type} {W : OracleSpec.{0, 0} ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} (honestW : (q : W.Domain) → W.Range q → Prop) {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + W) α}
    (h : eqOnAnsAt (spec := W) ansW oa₁ oa₂) :
    eqOnHonest W ansW honestW oa₁ oa₂ := by
  unfold eqOnHonest
  rw [← simulateQ_narrowHonest, ← simulateQ_narrowHonest, h]

section LiftAndRestrictHelpers

private theorem simulateQ_liftM_of_inl {ι₁ ι₂ α : Type}
    {W₁ : OracleSpec.{0, 0} ι₁} {W₂ : OracleSpec.{0, 0} ι₂}
    (f : QueryImpl (unifSpec + W₁) (OracleComp (unifSpec + W₂)))
    (hInl : ∀ u, f (.inl u) = (OracleSpec.query (spec := unifSpec + W₂) (.inl u) :
      OracleComp (unifSpec + W₂) _))
    (v : ProbComp α) :
    simulateQ f (liftM v : OracleComp (unifSpec + W₁) α) = (liftM v : OracleComp (unifSpec + W₂) α) := by
  rw [← liftComp_eq_liftM, ← liftComp_eq_liftM]
  induction v using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n _ ih =>
      simp only [liftComp_bind, liftComp_query, simulateQ_bind]
      change (simulateQ f (OracleSpec.query (spec := unifSpec + W₁) (.inl n)) >>= _) =
        ((OracleSpec.query (spec := unifSpec + W₂) (.inl n) : OracleComp (unifSpec + W₂) _) >>= _)
      rw [simulateQ_spec_query, hInl]; exact bind_congr ih

private theorem liftM_probComp_bind_prop {ι α β : Type} {W : OracleSpec.{0, 0} ι}
    (P : OracleComp (unifSpec + W) α → Prop)
    (hInl : ∀ u (k : unifSpec.Range u → OracleComp (unifSpec + W) α),
      (∀ r, P (k r)) → P ((OracleSpec.query (spec := unifSpec + W) (.inl u) :
        OracleComp (unifSpec + W) _) >>= k))
    (u : ProbComp β) (k : β → OracleComp (unifSpec + W) α)
    (hk : ∀ x ∈ support u, P (k x)) :
    P ((liftM u : OracleComp (unifSpec + W) β) >>= k) := by
  rw [← liftComp_eq_liftM]
  induction u using OracleComp.inductionOn with
  | pure x => simpa using hk x (by simp)
  | query_bind n _ ih =>
      simp only [liftComp_bind, liftComp_query, bind_assoc]
      exact hInl n _ fun r => ih r fun x hx => hk x ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, hx⟩)

private theorem simulateQ_restrictSub_factor {ι₁ ι₂ ιOut α : Type}
    {W : OracleSpec.{0, 0} ι₁} {W' : OracleSpec.{0, 0} ι₂} {S_out : OracleSpec.{0, 0} ιOut}
    (rQ : QueryImpl (unifSpec + W) (OracleComp (unifSpec + W')))
    (sim₁ : QueryImpl (unifSpec + W) (OracleComp S_out))
    (sim₂ : QueryImpl (unifSpec + W') (OracleComp S_out))
    (hEq : ∀ q, sim₁ q = simulateQ sim₂ (rQ q))
    (Z : OracleComp (unifSpec + W) α) :
    simulateQ sim₁ Z = simulateQ sim₂ (simulateQ rQ Z) := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, hEq q, simulateQ_bind]
      exact bind_congr ih

end LiftAndRestrictHelpers

private def mapSubImpl {ι : Type} {W : OracleSpec ι}
    {P₁ P₂ : (q : W.Domain) → W.Range q → Prop} (hImp : ∀ q a, P₁ q a → P₂ q a) :
    QueryImpl (unifSpec + specHonest W P₂) (OracleComp (unifSpec + specHonest W P₁))
  | .inl u => liftM ((unifSpec + specHonest W P₁).query (.inl u))
  | .inr q =>
      (fun s : { a : W.Range q // P₁ q a } => (⟨s.1, hImp q s.1 s.2⟩ : { a : W.Range q // P₂ q a })) <$>
      liftM ((unifSpec + specHonest W P₁).query (.inr q))

private theorem simulateQ_mapSubImpl {ι : Type} {W : OracleSpec ι}
    {P₁ P₂ : (q : W.Domain) → W.Range q → Prop} (hImp : ∀ q a, P₁ q a → P₂ q a) {α : Type}
    (X : OracleComp (unifSpec + W) α) :
    simulateQ (mapSubImpl hImp) (simulateQ (restrictHonest P₂) X) =
      simulateQ (restrictHonest P₁) X :=
  (simulateQ_restrictSub_factor (restrictHonest P₂) (restrictHonest P₁) (mapSubImpl hImp)
    (fun | .inl _ => by simp [restrictHonest, mapSubImpl]
         | .inr _ => by simp [restrictHonest, mapSubImpl]) X).symm

private def simPrimAdvSubImpl {ι₀ ιW : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {W_leaf : OracleSpec.{0, 0} ιW}
    {PW : (wq : W_leaf.Domain) → W_leaf.Range wq → Prop}
    {PS : (q : (S₀ + W_leaf).Domain) → (S₀ + W_leaf).Range q → Prop}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hL : ∀ pq a, a ∈ support (s0Impl pq) → PS (.inl pq) a)
    (hR : ∀ wq a, PW wq a → PS (.inr wq) a) :
    QueryImpl (unifSpec + specHonest (S₀ + W_leaf) PS) (OracleComp (unifSpec + specHonest W_leaf PW))
  | .inl u => liftM ((unifSpec + specHonest W_leaf PW).query (.inl u))
  | .inr (.inl pq) =>
      (fun x : { a : S₀.Range pq // a ∈ support (s0Impl pq) } =>
        (⟨x.1, hL pq x.1 x.2⟩ : { a : (S₀ + W_leaf).Range (.inl pq) // PS (.inl pq) a })) <$>
        liftM (MonadAttach.attach (s0Impl pq))
  | .inr (.inr wq) =>
      (fun a : { x : W_leaf.Range wq // PW wq x } =>
        (⟨a.1, hR wq a.1 a.2⟩ : { x : (S₀ + W_leaf).Range (.inr wq) // PS (.inr wq) x })) <$>
        liftM ((unifSpec + specHonest W_leaf PW).query (.inr wq))

/-- Honest-answer counterpart of `eqOnAnsAt_simPrimAdv_of_short`. -/
theorem eqOnHonest_simPrimAdv_of_honest {ι₀ ιW : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {ansW : W_leaf.Domain → ℕ}
    (honestW : (wq : W_leaf.Domain) → W_leaf.Range wq → Prop)
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + (S₀ + W_leaf)) α}
    (hEq : eqOnHonest (S₀ + W_leaf) (ansBudgetSum bS₀ ansW)
      (fun q a => match q with | .inl _ => True | .inr wq => honestW wq a) oa₁ oa₂) :
    eqOnHonest W_leaf ansW honestW
      (simulateQ (simPrimAdv s0Impl W_leaf) oa₁)
      (simulateQ (simPrimAdv s0Impl W_leaf) oa₂) := by
  let H_W := fun wq a => honestW wq a ∧ ShortAnsAt W_leaf ansW wq a
  let impl := simPrimAdvSubImpl (PW := H_W)
    (PS := fun q a => (match q with | .inl _ => True | .inr wq => honestW wq a) ∧
      ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) q a)
    s0Impl (fun pq a ha => ⟨trivial, (shortAnsAt_sum_inl_iff _ _ bS₀ ansW pq a).2 (hShort pq a ha)⟩)
    (fun wq a ha => ⟨ha.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansW wq a).2 ha.2⟩)
  have hFactor : ∀ X : OracleComp (unifSpec + (S₀ + W_leaf)) α,
      simulateQ (restrictHonest H_W) (simulateQ (simPrimAdv s0Impl W_leaf) X) =
        simulateQ impl (simulateQ (restrictHonest (fun q a =>
          (match q with | .inl _ => True | .inr wq => honestW wq a) ∧
          ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW) q a)) X) := fun X => by
    rw [← simulateQ_restrictSub_factor (simPrimAdv s0Impl W_leaf) _ _ (fun _ => rfl)]
    refine simulateQ_restrictSub_factor _ _ _ (fun q => ?_) X
    rcases q with u | (pq | wq)
    · simp [simPrimAdv, restrictHonest, impl, simPrimAdvSubImpl]
    · simp only [simPrimAdv, restrictHonest, impl, simPrimAdvSubImpl, simulateQ_map, simulateQ_spec_query]
      conv_lhs =>
        rw [← WeaklyLawfulMonadAttach.map_attach (x := s0Impl pq), liftM_map, simulateQ_map,
          simulateQ_liftM_of_inl _ (fun _ => rfl)]
      rw [Functor.map_map]; rfl
    · simp [simPrimAdv, restrictHonest, impl, simPrimAdvSubImpl]
  unfold eqOnHonest at hEq ⊢
  rw [hFactor oa₁, hFactor oa₂]; exact congrArg _ hEq

/-- Unified semantic commutation bundle for `AE : AmbEnv ...` covering both L2 (`ambImpl = P.impl`)
and L3 (`ambImpl = Sum.elim baseImpl P.impl`). -/
structure SessAmbAdvSem {ιP ιA ιOut : Type}
    {Prim : OracleSpec.{0, 0} ιP} {Prim_amb : OracleSpec.{0, 0} ιA}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (primImpl : QueryImpl Prim ProbComp)
    (ambImpl : QueryImpl Prim_amb ProbComp) : Prop where
  liftQB : AmbEnvLiftQB AE
  ambShort : ∀ (pa : Prim_amb.Domain) (a : Prim_amb.Range pa),
    a ∈ support (ambImpl pa) → ShortAnsAt Prim_amb bAmb pa a
  primShort : ∀ (pq : Prim.Domain) (a : Prim.Range pq),
    a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a
  sim_ambEval1 : ∀ {ιG ιW ιT In aIn aOut Out : Type}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec (Prim + G_out).Domain]
    [BitCodec (Σ q : (Prim + G_out).Domain, (Prim + G_out).Range q)]
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G_in (Prim + G_out) T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim_amb + G_in)) aOut) (x : In) (qFuel : ℕ),
    simulateQ (simPrimAdv ambImpl G_out) (ambEval1 AE.liftComp R wd M ws A x qFuel) =
      simulateQ (simPrimAdv primImpl G_out)
        (R.evalKernel wd M ws (fun a => simulateQ (simPrimAdv ambImpl G_in) (A a)) x qFuel)
  sim_ambEval2 : ∀ {ιG ιW ιT In aIn aOut Out : Type}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec (Prim + G_out).Domain]
    [BitCodec (Σ q : (Prim + G_out).Domain, (Prim + G_out).Range q)]
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G_in (Prim + G_out) (Prim + G_out) T In Unit Unit aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim_amb + G_in)) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ),
    simulateQ (simPrimAdv ambImpl G_out) (ambEval2 AE.liftComp R wd M ws A x qFuel₁ qFuel₂) =
      simulateQ (simPrimAdv primImpl G_out)
        (R.eval1Kernel wd M ws (fun a => simulateQ (simPrimAdv ambImpl G_in) (A a)) x qFuel₁ >>=
          fun r => R.eval2Kernel wd M ws r.2 () qFuel₂)

private theorem sessAmbAdvSem_l2_of_id {ιP ιOut : Type}
    {Prim : OracleSpec.{0, 0} ιP} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim Prim bPrim spec_out ansOut mode clsP)
    (hLiftQB : AmbEnvLiftQB AE)
    (hLiftId : ∀ {ιW : Type} (W : OracleSpec.{0, 0} ιW) {α : Type}
      (X : OracleComp (unifSpec + (Prim + W)) α), AE.liftComp W X = X)
    (primImpl : QueryImpl Prim ProbComp)
    (hShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessAmbAdvSem AE primImpl primImpl :=
  { liftQB := hLiftQB, ambShort := hShort, primShort := hShort
    sim_ambEval1 := fun R wd M ws A x qF => by
      have hL : (fun {ιX α} => AE.liftComp (ιW := ιX) (α := α)) = fun {_ _} _ X => X := by
        funext _ _ _ X; exact hLiftId _ X
      rw [hL, ambEval1_id_eq_liftEval1]; exact simulateQ_simPrimAdv_liftEval1 primImpl R wd M ws A x qF
    sim_ambEval2 := fun R wd M ws A x qF₁ qF₂ => by
      have hL : (fun {ιX α} => AE.liftComp (ιW := ιX) (α := α)) = fun {_ _} _ X => X := by
        funext _ _ _ X; exact hLiftId _ X
      rw [hL, ambEval2_id_eq_liftEval2]; exact simulateQ_simPrimAdv_liftEval2 primImpl R wd M ws A x qF₁ qF₂ }

theorem sessAmbAdvSem_l2Adv {ιP ιW : Type}
    (Prim : OracleSpec.{0, 0} ιP) (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ)
    (primImpl : QueryImpl Prim ProbComp)
    (hShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessAmbAdvSem (ambEnv_l2Adv Prim W_leaf bPrim bChal) primImpl primImpl :=
  sessAmbAdvSem_l2_of_id _ (ambEnvLiftQB_l2Adv Prim W_leaf bPrim bChal) (fun {_} _ {_} _ => rfl) primImpl hShort

theorem sessAmbAdvSem_l2Coin {ιP : Type} (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ) (primImpl : QueryImpl Prim ProbComp)
    (hShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessAmbAdvSem (ambEnv_l2Coin Prim bPrim) primImpl primImpl :=
  sessAmbAdvSem_l2_of_id _ (ambEnvLiftQB_l2Coin Prim bPrim) (fun {_} _ {_} _ => rfl) primImpl hShort

private theorem shortAnsAt_sum_elim {ιB ιP : Type}
    {Base : OracleSpec.{0, 0} ιB} {Prim : OracleSpec.{0, 0} ιP}
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {bBase : Base.Domain → ℕ} {bPrim : Prim.Domain → ℕ}
    {baseImpl : QueryImpl Base ProbComp} {primImpl : QueryImpl Prim ProbComp}
    (hBaseShort : ∀ bq a, a ∈ support (baseImpl bq) → ShortAnsAt Base bBase bq a)
    (hPrimShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a)
    (pa : (Base + Prim).Domain) (a : (Base + Prim).Range pa)
    (ha : a ∈ support (match pa with | .inl bq => baseImpl bq | .inr pq => primImpl pq)) :
    ShortAnsAt (Base + Prim) (ansBudgetSum bBase bPrim) pa a := by
  rcases pa with bq | pq
  · exact (shortAnsAt_sum_inl_iff _ _ bBase bPrim bq a).2 (hBaseShort bq a ha)
  · exact (shortAnsAt_sum_inr_iff _ _ bBase bPrim pq a).2 (hPrimShort pq a ha)

theorem sessAmbAdvSem_l3Adv {ιB ιP ιW : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP) (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ) (bChal : W_leaf.Domain → ℕ)
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (hBaseShort : ∀ bq a, a ∈ support (baseImpl bq) → ShortAnsAt Base bBase bq a)
    (hPrimShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessAmbAdvSem (ambEnv_l3Adv Base Prim W_leaf bBase bPrim bChal) primImpl
      (fun q => match q with | .inl bq => baseImpl bq | .inr pq => primImpl pq) :=
  ⟨ambEnvLiftQB_l3Adv Base Prim W_leaf bBase bPrim bChal, shortAnsAt_sum_elim hBaseShort hPrimShort,
   hPrimShort, simulateQ_simPrimAdv_ambEval1_l3 baseImpl primImpl,
   simulateQ_simPrimAdv_ambEval2_l3 baseImpl primImpl⟩

theorem sessAmbAdvSem_l3Coin {ιB ιP : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ)
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (hBaseShort : ∀ bq a, a ∈ support (baseImpl bq) → ShortAnsAt Base bBase bq a)
    (hPrimShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessAmbAdvSem (ambEnv_l3Coin Base Prim bBase bPrim) primImpl
      (fun q => match q with | .inl bq => baseImpl bq | .inr pq => primImpl pq) :=
  ⟨ambEnvLiftQB_l3Coin Base Prim bBase bPrim, shortAnsAt_sum_elim hBaseShort hPrimShort,
   hPrimShort, simulateQ_simPrimAdv_ambEval1_l3 baseImpl primImpl,
   simulateQ_simPrimAdv_ambEval2_l3 baseImpl primImpl⟩

/-- Unified semantic commutation bundle for `CE : CoinTopEnv ...` covering both L2 and L3. -/
structure SessCoinTopSem {ιP ι₀ : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    (primImpl : QueryImpl Prim ProbComp)
    (ambImpl : QueryImpl S₀ ProbComp) : Prop where
  liftQB : CoinTopEnvLiftQB CE
  ambSem : SessAmbAdvSem CE.AE primImpl ambImpl
  sim_ambCoinEval1 : ∀ {ιG ιT In aIn aOut Out : Type}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G_in Prim T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (S₀ + G_in)) aOut) (x : In) (qFuel : ℕ),
    simulateQ (simPrimCoin ambImpl) (ambCoinEval1 CE.liftCoin R wd M ws A x qFuel) =
      simulateQ (simPrimCoin primImpl)
        (R.evalKernel wd M ws (fun a => simulateQ (simPrimAdv ambImpl G_in) (A a)) x qFuel)
  sim_ambCoinEval2 : ∀ {ιG ιT In aIn aOut Out : Type}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G_in Prim Prim T In Unit Unit aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (S₀ + G_in)) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ),
    simulateQ (simPrimCoin ambImpl) (ambCoinEval2 CE.liftCoin R wd M ws A x qFuel₁ qFuel₂) =
      simulateQ (simPrimCoin primImpl)
        (R.eval1Kernel wd M ws (fun a => simulateQ (simPrimAdv ambImpl G_in) (A a)) x qFuel₁ >>=
          fun r => R.eval2Kernel wd M ws r.2 () qFuel₂)

theorem sessCoinTopSem_l2 {ιP : Type}
    (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bPrim : Prim.Domain → ℕ)
    (primImpl : QueryImpl Prim ProbComp)
    (hShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessCoinTopSem (coinTopEnv_l2 Prim bPrim) primImpl primImpl :=
  { liftQB := coinTopEnvLiftQB_l2 Prim bPrim
    ambSem := sessAmbAdvSem_l2Coin Prim bPrim primImpl hShort
    sim_ambCoinEval1 := fun R wd M ws A x qFuel => by
      dsimp only [coinTopEnv_l2]
      rw [ambCoinEval1_id_eq_liftCoin1]
      exact simulateQ_simPrimCoin_liftCoin1 primImpl R wd M ws A x qFuel
    sim_ambCoinEval2 := fun R wd M ws A x qFuel₁ qFuel₂ => by
      dsimp only [coinTopEnv_l2]
      rw [ambCoinEval2_id_eq_liftCoin2]
      exact simulateQ_simPrimCoin_liftCoin2 primImpl R wd M ws A x qFuel₁ qFuel₂ }

theorem sessCoinTopSem_l3 {ιB ιP : Type}
    (Base : OracleSpec.{0, 0} ιB) (Prim : OracleSpec.{0, 0} ιP)
    [BitCodec Base.Domain] [BitCodec (Σ q : Base.Domain, Base.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (bBase : Base.Domain → ℕ) (bPrim : Prim.Domain → ℕ)
    (baseImpl : QueryImpl Base ProbComp) (primImpl : QueryImpl Prim ProbComp)
    (hBaseShort : ∀ bq a, a ∈ support (baseImpl bq) → ShortAnsAt Base bBase bq a)
    (hPrimShort : ∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt Prim bPrim pq a) :
    SessCoinTopSem (coinTopEnv_l3 Base Prim bBase bPrim) primImpl
      (fun q => match q with | .inl bq => baseImpl bq | .inr pq => primImpl pq) :=
  { liftQB := coinTopEnvLiftQB_l3 Base Prim bBase bPrim
    ambSem := sessAmbAdvSem_l3Coin Base Prim bBase bPrim baseImpl primImpl hBaseShort hPrimShort
    sim_ambCoinEval1 := fun R wd M ws A x qFuel =>
      simulateQ_simPrimCoin_ambCoinEval1_l3 baseImpl primImpl R wd M ws A x qFuel
    sim_ambCoinEval2 := fun R wd M ws A x qFuel₁ qFuel₂ =>
      simulateQ_simPrimCoin_ambCoinEval2_l3 baseImpl primImpl R wd M ws A x qFuel₁ qFuel₂ }

/-- Every game query along an honest-restricted tree `Y` satisfies `qPred` and encodes in `≤ n` bits. -/
@[expose] def AllHonestQueriesWhere {ι : Type} {G : OracleSpec.{0, 0} ι} [BitCodec G.Domain]
    (H : (gq : G.Domain) → G.Range gq → Prop) (n : ℕ) (qPred : G.Domain → Prop) {α : Type}
    (Y : OracleComp (unifSpec + specHonest G H) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ rec => match q with
      | .inl _ => ∀ r, rec r
      | .inr gq => qPred gq ∧ (BitCodec.encode gq).length ≤ n ∧ ∀ s, rec s)
    Y

theorem allHonestQueriesWhere_of_allGameQueriesShortWhere {ιA ιG : Type}
    {Prim_amb : OracleSpec.{0, 0} ιA} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bAmb : Prim_amb.Domain → ℕ} {ansG_in : G_in.Domain → ℕ} {n_in : ℕ}
    {qPredIn : G_in.Domain → Prop}
    (ambImpl : QueryImpl Prim_amb ProbComp)
    (hAmbShort : ∀ pa a, a ∈ support (ambImpl pa) → ShortAnsAt Prim_amb bAmb pa a)
    (ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop)
    {α : Type} {oa : OracleComp (unifSpec + (Prim_amb + G_in)) α}
    (hSh : AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa) :
    let H_in := fun gq a => ansPredIn gq a ∧ ShortAnsAt G_in ansG_in gq a
    AllHonestQueriesWhere H_in n_in qPredIn
      (simulateQ (restrictHonest H_in) (simulateQ (simPrimAdv ambImpl G_in) oa)) := by
  intro H_in
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllHonestQueriesWhere]
  | query_bind q _ ih =>
      rcases q with u | (pa | gq)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, restrictHonest]
        exact fun r => ih r (hSh r)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv,
          simulateQ_liftM_of_inl (restrictHonest H_in) (fun _ => rfl)]
        exact liftM_probComp_bind_prop (AllHonestQueriesWhere H_in n_in qPredIn)
          (fun _ _ h => h) (ambImpl pa) _ fun x hx => ih x (hSh x (hAmbShort pa x hx))
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, restrictHonest, bind_map_left]
        exact ⟨hSh.1, hSh.2.1, fun s => ih s.1 (hSh.2.2 s.1 s.2.2)⟩

theorem allHonestQueriesWhere_of_allGameQueriesWhere {ι : Type} {G : OracleSpec.{0, 0} ι}
    [BitCodec G.Domain] (H : (gq : G.Domain) → G.Range gq → Prop)
    {n : ℕ} {qPred : G.Domain → Prop} {α : Type}
    {oa : OracleComp (unifSpec + G) α} (h : AllGameQueriesWhere n qPred oa) :
    AllHonestQueriesWhere H n qPred (simulateQ (restrictHonest H) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllHonestQueriesWhere]
  | query_bind q _ ih =>
      rcases q with u | gq
      · simp only [AllGameQueriesWhere, OracleComp.construct_query_bind] at h
        simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest]; exact fun r => ih r (h r)
      · simp only [AllGameQueriesWhere, OracleComp.construct_query_bind] at h
        simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
        exact ⟨h.1, h.2.1, fun s => ih s.1 (h.2.2 s.1)⟩

/-- Clamp an arbitrary `oa : OracleComp (unifSpec + G) Bool` to make at most `fuel` game queries
and only emit game queries satisfying `qPred gq ∧ (BitCodec.encode gq).length ≤ n_G`. Agrees
identically along `restrictHonest H` whenever `simulateQ (restrictHonest H) oa` already satisfies
those bounds. -/
@[expose] noncomputable def clampGameAdv {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] (fuel n_G : ℕ) (qPred : G.Domain → Prop)
    (oa : OracleComp (unifSpec + G) Bool) : OracleComp (unifSpec + G) Bool :=
  OracleComp.construct
    (C := fun _ => ℕ → OracleComp (unifSpec + G) Bool)
    (fun b _ => pure b)
    (fun q _ rec st =>
      match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) _) >>=
            fun r => rec r st
      | .inr gq =>
          match st with
          | 0 => pure false
          | st' + 1 =>
              @ite _ (qPred gq ∧ (BitCodec.encode gq).length ≤ n_G)
                (Classical.propDecidable _)
                ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
                    OracleComp (unifSpec + G) _) >>= fun a => rec a st')
                (pure false))
    oa fuel

theorem clampGameAdv_isQueryBoundP {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] (fuel n_G : ℕ) (qPred : G.Domain → Prop)
    (oa : OracleComp (unifSpec + G) Bool) :
    IsQueryBoundP (clampGameAdv fuel n_G qPred oa) (fun q => q.isRight = true) fuel := by
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure _ => simp [clampGameAdv]
  | query_bind q mx ih =>
      rcases q with u | gq
      · dsimp only [clampGameAdv]
        simp only [OracleComp.construct_query_bind]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r fuel⟩
      · cases fuel with
        | zero => simp [clampGameAdv]
        | succ st' =>
            dsimp only [clampGameAdv]
            simp only [OracleComp.construct_query_bind]
            split_ifs with hCond
            · rw [isQueryBoundP_query_bind_iff]
              refine ⟨Or.inr (Nat.succ_pos _), fun a => ?_⟩
              simp only [Nat.add_sub_cancel]
              exact ih a st'
            · simp

theorem clampGameAdv_allGameQueriesWhere {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] (fuel n_G : ℕ) (qPred : G.Domain → Prop)
    (oa : OracleComp (unifSpec + G) Bool) :
    AllGameQueriesWhere n_G qPred (clampGameAdv fuel n_G qPred oa) := by
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure _ => simp [clampGameAdv, AllGameQueriesWhere]
  | query_bind q mx ih =>
      rcases q with u | gq
      · dsimp only [clampGameAdv]
        simp only [OracleComp.construct_query_bind, AllGameQueriesWhere]
        exact fun r => ih r fuel
      · cases fuel with
        | zero => simp [clampGameAdv, AllGameQueriesWhere]
        | succ st' =>
            dsimp only [clampGameAdv]
            simp only [OracleComp.construct_query_bind]
            split_ifs with hCond
            · simp only [AllGameQueriesWhere, OracleComp.construct_query_bind]
              exact ⟨hCond.1, hCond.2, fun a => ih a st'⟩
            · simp [AllGameQueriesWhere]

theorem eqOnHonest_clampGameAdv {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {ansPred : (gq : G.Domain) → G.Range gq → Prop}
    {fuel n_G : ℕ} {qPred : G.Domain → Prop}
    {oa : OracleComp (unifSpec + G) Bool}
    (hQB : IsQueryBoundP
      (simulateQ (restrictHonest (fun gq a => ansPred gq a ∧ ShortAnsAt G ansG gq a)) oa)
      (fun q => q.isRight = true) fuel)
    (hFit : AllHonestQueriesWhere (fun gq a => ansPred gq a ∧ ShortAnsAt G ansG gq a) n_G qPred
      (simulateQ (restrictHonest (fun gq a => ansPred gq a ∧ ShortAnsAt G ansG gq a)) oa)) :
    eqOnHonest G ansG ansPred oa (clampGameAdv fuel n_G qPred oa) := by
  let H := fun gq a => ansPred gq a ∧ ShortAnsAt G ansG gq a
  let S_H := unifSpec + specHonest G H
  unfold eqOnHonest
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure _ => rfl
  | query_bind q _ ih =>
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest] at hQB hFit ⊢
        obtain ⟨_, rQB⟩ := (isQueryBoundP_query_bind_iff (spec := S_H) _ _ _ _).1 hQB
        dsimp only [clampGameAdv]
        simp only [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query, restrictHonest]
        exact bind_congr fun r => ih r (by simpa using rQB r) (hFit r)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left] at hQB hFit ⊢
        obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff (spec := S_H) _ _ _ _).1 hQB
        obtain ⟨st', rfl⟩ : ∃ st', fuel = st' + 1 := ⟨fuel - 1, by have := hPos.resolve_left (by simp); omega⟩
        obtain ⟨hqP, hgqLen, rFit⟩ := hFit
        dsimp only [clampGameAdv]
        simp only [OracleComp.construct_query_bind, hqP, hgqLen, and_self, ↓reduceIte,
          simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left]
        exact bind_congr fun s => ih s.1 (by simpa using rQB s) (rFit s)

theorem isQueryBoundP_restrictHonest_of_restrictAnsAt {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} (ansPred : (gq : G.Domain) → G.Range gq → Prop)
    {fuel : ℕ} {α : Type} {oa : OracleComp (unifSpec + G) α}
    (h : IsQueryBoundP (simulateQ (restrictAnsAt (spec := G) ansG) oa)
      (fun q => q.isRight = true) fuel) :
    IsQueryBoundP
      (simulateQ (restrictHonest (fun gq a => ansPred gq a ∧ ShortAnsAt G ansG gq a)) oa)
      (fun q => q.isRight = true) fuel := by
  rw [← simulateQ_narrowHonest]
  generalize simulateQ (restrictAnsAt (spec := G) ansG) oa = Z at h ⊢
  induction Z using OracleComp.inductionOn generalizing fuel with
  | pure _ => simp
  | query_bind q _ ih =>
      obtain ⟨hP, rN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, narrowHonest]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r (by simpa using rN r)⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, narrowHonest, bind_map_left]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr (hP.resolve_left (by simp)), fun s => by simpa using ih ⟨s.1, s.2.2⟩ (by simpa using rN ⟨s.1, s.2.2⟩)⟩

/-- Transfer `.inr (.inr _)` `IsQueryBoundP` on `simulateQ (restrictAnsAt (ansBudgetSum bS₀ ansW)) X`
to `(·.isRight = true)` `IsQueryBoundP` on `simulateQ (restrictAnsAt ansW) (simulateQ (simPrimAdv s0Impl W) X)`. -/
theorem isQueryBoundP_simPrimAdv_of_restrictAnsAt {ι₀ ιW : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {W : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {bS₀ : S₀.Domain → ℕ} {ansW : W.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ pq a, a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a)
    {fuel : ℕ} {α : Type} {X : OracleComp (unifSpec + (S₀ + W)) α}
    (h : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := S₀ + W) (ansBudgetSum bS₀ ansW)) X)
      (fun q => q matches .inr (.inr _)) fuel) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW) (simulateQ (simPrimAdv s0Impl W) X))
      (fun q => q.isRight = true) fuel := by
  let S_1 := unifSpec + specAnsAt (S₀ + W) (ansBudgetSum bS₀ ansW)
  let S_W := unifSpec + specAnsAt W ansW
  induction X using OracleComp.inductionOn generalizing fuel with
  | pure _ => simp
  | query_bind q _ ih =>
      rcases q with u | (pq | wq)
      · have rN := qb_restrictAnsAt_unif_inv (by simp) h
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, restrictAnsAt]
        change IsQueryBoundP ((OracleSpec.query (spec := S_W) (.inl u) : OracleComp S_W _) >>= _) _ fuel
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun r => ih r (rN r)⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, bind_map_left] at h
        change IsQueryBoundP ((OracleSpec.query (spec := S_1) (.inr (.inl pq)) : OracleComp S_1 _) >>= _) _ fuel at h
        obtain ⟨_, rN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv,
          simulateQ_liftM_of_inl (restrictAnsAt (spec := W) ansW) (fun _ => rfl)]
        exact liftM_probComp_bind_prop (fun c => IsQueryBoundP c (fun q => q.isRight = true) fuel)
          (fun _ _ hk => by rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), hk⟩)
          (s0Impl pq) _ fun a ha =>
            ih a (by simpa using rN ⟨a, (shortAnsAt_sum_inl_iff _ _ bS₀ ansW pq a).2 (hShort pq a ha)⟩)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, bind_map_left] at h
        change IsQueryBoundP ((OracleSpec.query (spec := S_1) (.inr (.inr wq)) : OracleComp S_1 _) >>= _) _ fuel at h
        obtain ⟨hP, rN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 h
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, restrictAnsAt, bind_map_left]
        change IsQueryBoundP ((OracleSpec.query (spec := S_W) (.inr wq) : OracleComp S_W _) >>= _) _ fuel
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr (hP.resolve_left (by simp)), fun s => by
          simpa using ih s.1 (by simpa using rN ⟨s.1, (shortAnsAt_sum_inr_iff _ _ bS₀ ansW wq s.1).2 s.2⟩)⟩

private theorem simulateQ_eq_self {ι : Type} {W : OracleSpec.{0, 0} ι} {α : Type}
    (f : QueryImpl W (OracleComp W))
    (hf : ∀ q, f q = (OracleSpec.query (spec := W) q : OracleComp W _))
    (X : OracleComp W α) : simulateQ f X = X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih => rw [simulateQ_bind, simulateQ_spec_query, hf]; exact bind_congr ih

private theorem simulateQ_unifBridge_eq {ι : Type} {W : OracleSpec.{0, 0} ι} {α : Type}
    (X : OracleComp (unifSpec + W) α) :
    simulateQ (unifBridge W).toQueryImpl X = X :=
  simulateQ_eq_self _ (by rintro (_ | _) <;> rfl) X

section EvalKernelHelpers

variable {ιG ιC : Type} {G_in : OracleSpec.{0, 0} ιG} {W_chal : OracleSpec.{0, 0} ιC}
  [BitCodec G_in.Domain]

private theorem allHonest_unif_inv {H : (gq : G_in.Domain) → G_in.Range gq → Prop} {n_in : ℕ}
    {qPredIn : G_in.Domain → Prop} {α : Type} {u : unifSpec.Domain}
    {mx : unifSpec.Range u → OracleComp (unifSpec + G_in) α}
    (h : AllHonestQueriesWhere H n_in qPredIn (simulateQ (restrictHonest H)
      ((OracleSpec.query (spec := unifSpec + G_in) (.inl u) : OracleComp (unifSpec + G_in) _) >>= mx))) :
    ∀ r, AllHonestQueriesWhere H n_in qPredIn (simulateQ (restrictHonest H) (mx r)) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest] at h; exact h

private theorem allHonest_game_inv {H : (gq : G_in.Domain) → G_in.Range gq → Prop} {n_in : ℕ}
    {qPredIn : G_in.Domain → Prop} {α : Type} {gq : G_in.Domain}
    {mx : G_in.Range gq → OracleComp (unifSpec + G_in) α}
    (h : AllHonestQueriesWhere H n_in qPredIn (simulateQ (restrictHonest H)
      ((OracleSpec.query (spec := unifSpec + G_in) (.inr gq) : OracleComp (unifSpec + G_in) _) >>= mx))) :
    qPredIn gq ∧ (BitCodec.encode gq).length ≤ n_in ∧
      ∀ s : { a : G_in.Range gq // H gq a },
        AllHonestQueriesWhere H n_in qPredIn (simulateQ (restrictHonest H) (mx s.1)) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left] at h; exact h

variable [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]

abbrev PhaseHaltAt {r : ℕ} (w t Q Sp : ℕ) (ansChal : W_chal.Domain → ℕ)
    (P : RAMProgram r) (post : List Bool → RAMSnapshot r → Prop)
    (snap : RAMSnapshot r) (inp : List Bool) : Prop :=
  RAMPhaseHaltsStepAt W_chal w P t Q Sp ansChal (fun s => ∀ a ∈ s, a < Sp) post snap inp

abbrev PhaseQBAt {r : ℕ} (w t : ℕ) (ansChal : W_chal.Domain → ℕ)
    (P : RAMProgram r) (snap : RAMSnapshot r) (inp : List Bool)
    (pQ : (unifSpec + specAnsAt W_chal ansChal).Domain → Prop) [DecidablePred pQ] (qP : ℕ) : Prop :=
  IsQueryBoundP (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
    (evalRAMPhase (spec := W_chal) w RAMMacros.none P t snap inp)) pQ qP

private noncomputable def loopHonestY (ansG_in : G_in.Domain → ℕ)
    (ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop)
    (ansChal : W_chal.Domain → ℕ) {r : ℕ} (w tStep : ℕ)
    (handleP : RAMProgram r) (game : GameWireCodec G_in) (cAOut : WireCodec Bool)
    (evalFin : Bool → RAMSnapshot r → OracleComp (unifSpec + specAnsAt W_chal ansChal) Bool) :
    OracleComp (unifSpec + specHonest G_in (fun gq a => ansPredIn gq a ∧ ShortAnsAt G_in ansG_in gq a)) Bool →
      ℕ → RAMSnapshot r → OracleComp (unifSpec + specAnsAt W_chal ansChal) Bool :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r → OracleComp (unifSpec + specAnsAt W_chal ansChal) Bool)
    (fun b _ snap => evalFin b snap)
    (fun q _ rec fuel snap =>
      match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + specAnsAt W_chal ansChal) (.inl u) :
            OracleComp (unifSpec + specAnsAt W_chal ansChal) _) >>= fun r => rec r fuel snap
      | .inr gq =>
          match fuel with
          | 0 => evalFin cAOut.defaultVal snap
          | fuel' + 1 =>
              let stepComp := simulateQ (restrictAnsAt (spec := W_chal) ansChal)
                (evalRAMPhase (spec := W_chal) w RAMMacros.none handleP tStep snap (game.encQ gq))
              MonadAttach.attach stepComp >>= fun p =>
                @dite _ (ansPredIn gq (game.decR gq p.1.1) ∧ ShortAnsAt G_in ansG_in gq (game.decR gq p.1.1))
                  (Classical.propDecidable _)
                  (fun hMem => rec ⟨game.decR gq p.1.1, hMem⟩ fuel' p.1.2)
                  (fun _ => pure false))

private theorem runRAMHandleLoop_eq_loopHonestY
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {ansChal : W_chal.Domain → ℕ} {r w tStep tFin Q_s Q_f Sp : ℕ}
    (handleP finishP : RAMProgram r) (game : GameWireCodec G_in)
    (cAOut cOut : WireCodec Bool) (finIn : Bool → List Bool) {Inv : ℕ → RAMSnapshot r → Prop}
    (hStep : ∀ fuel snap, Inv (fuel + 1) snap →
      ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        PhaseHaltAt w tStep Q_s Sp ansChal handleP
          (fun outBits snap' =>
            outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, game.decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧
            ansPredIn gq (game.decR gq outBits) ∧ Inv fuel snap')
          snap (game.encQ gq))
    (hFin : ∀ fuel snap, Inv fuel snap → ∀ b : Bool,
      PhaseHaltAt w tFin Q_f Sp ansChal finishP (fun _ _ => True) snap (finIn b))
    (tStep_fn : G_in.Domain → ℕ) (tFin_v : ℕ)
    (hTSLe : ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in → tStep ≤ tStep_fn gq)
    (hTFLe : tFin ≤ tFin_v)
    (oa : OracleComp (unifSpec + G_in) Bool) (fuel : ℕ) (snap : RAMSnapshot r)
    (hFitY : let H_in := fun gq a => ansPredIn gq a ∧ ShortAnsAt G_in ansG_in gq a
      AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) oa))
    (hInv : Inv fuel snap) :
    simulateQ (restrictAnsAt (spec := W_chal) ansChal)
      (runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none handleP tStep_fn game cAOut oa fuel snap >>=
        fun (b, snap₁) =>
          evalRAMPhase (spec := W_chal) w RAMMacros.none finishP tFin_v snap₁ (finIn b) >>=
            fun (outBits, _) => pure (cOut.decodeOut outBits)) =
    loopHonestY ansG_in ansPredIn ansChal w tStep handleP game cAOut
      (fun b sn => simulateQ (restrictAnsAt (spec := W_chal) ansChal)
        (evalRAMPhase (spec := W_chal) w RAMMacros.none finishP tFin sn (finIn b)) >>=
        fun (outBits, _) => pure (cOut.decodeOut outBits))
      (simulateQ (restrictHonest (fun gq a => ansPredIn gq a ∧ ShortAnsAt G_in ansG_in gq a)) oa)
      fuel snap := by
  let H_in := fun gq a => ansPredIn gq a ∧ ShortAnsAt G_in ansG_in gq a
  induction oa using OracleComp.inductionOn generalizing fuel snap with
  | pure b =>
      simp only [runRAMHandleLoop, OracleComp.construct_pure, pure_bind, simulateQ_bind,
        simulateQ_pure, loopHonestY]
      rw [← evalRAMPhase_restrictAnsAt_eq_of_halts_le (hFin fuel snap hInv b) hTFLe]
  | query_bind q _ ih =>
      rcases q with u | gq
      · simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind,
          simulateQ_spec_query, restrictHonest, loopHonestY]
        exact bind_congr fun r => by
          simp only [← simulateQ_bind]; exact ih r fuel snap (allHonest_unif_inv hFitY r) hInv
      · cases fuel with
        | zero =>
            simp only [runRAMHandleLoop, OracleComp.construct_query_bind, pure_bind, simulateQ_pure,
              simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_map_left, loopHonestY]
            rw [← evalRAMPhase_restrictAnsAt_eq_of_halts_le (hFin 0 snap hInv cAOut.defaultVal) hTFLe]
        | succ fuel' =>
            obtain ⟨hqP, hgq, hFitNext⟩ := allHonest_game_inv hFitY
            have hHS := hStep fuel' snap hInv gq hqP hgq
            simp only [runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind,
              simulateQ_spec_query, restrictHonest, bind_map_left]
            rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le hHS (hTSLe gq hqP hgq),
              ← WeaklyLawfulMonadAttach.attach_bind_val (x := simulateQ (restrictAnsAt (spec := W_chal) ansChal)
                (evalRAMPhase (spec := W_chal) w RAMMacros.none handleP tStep snap (game.encQ gq)))]
            conv_rhs => unfold loopHonestY; rw [OracleComp.construct_query_bind]
            refine bind_congr fun p => ?_
            obtain ⟨hLen, hSig, hPred, hInv'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHS p.1 p.2
            have hMem : H_in gq (game.decR gq p.1.1) := ⟨hPred, shortAnsAt_of_pair_encode_append hLen hSig⟩
            simp only [hMem.1, hMem.2, and_self, ↓reduceDIte, ← simulateQ_bind]
            exact ih _ fuel' p.1.2 (hFitNext ⟨_, hMem⟩) hInv'

private theorem loopHonestY_qb
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {ansChal : W_chal.Domain → ℕ} {r w tStep Q_s Sp : ℕ}
    (handleP : RAMProgram r) (game : GameWireCodec G_in) (cAOut : WireCodec Bool)
    (evalFin : Bool → RAMSnapshot r → OracleComp (unifSpec + specAnsAt W_chal ansChal) Bool)
    {Inv : ℕ → RAMSnapshot r → Prop}
    (pQ : (unifSpec + specAnsAt W_chal ansChal).Domain → Prop) [DecidablePred pQ]
    (qP_s qP_f : ℕ) (hp0 : ∀ u, ¬ pQ (.inl u))
    (hStep : ∀ fuel snap, Inv (fuel + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      PhaseHaltAt w tStep Q_s Sp ansChal handleP (fun _ snap' => Inv fuel snap') snap (game.encQ gq))
    (hQBS : ∀ fuel snap, Inv (fuel + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      PhaseQBAt w tStep ansChal handleP snap (game.encQ gq) pQ qP_s)
    (hQBF : ∀ fuel snap, Inv fuel snap → ∀ b : Bool, IsQueryBoundP (evalFin b snap) pQ qP_f)
    (Y : OracleComp (unifSpec + specHonest G_in (fun gq a => ansPredIn gq a ∧ ShortAnsAt G_in ansG_in gq a)) Bool)
    (fuel : ℕ) (snap : RAMSnapshot r)
    (hFitY : AllHonestQueriesWhere (fun gq a => ansPredIn gq a ∧ ShortAnsAt G_in ansG_in gq a) n_in qPredIn Y)
    (hInv : Inv fuel snap) :
    IsQueryBoundP (loopHonestY ansG_in ansPredIn ansChal w tStep handleP game cAOut evalFin Y fuel snap)
      pQ (fuel * qP_s + qP_f) := by
  induction Y using OracleComp.inductionOn generalizing fuel snap with
  | pure b => exact isQueryBoundP_mono_nat (hQBF fuel snap hInv b) (by omega)
  | query_bind q _ ih =>
      rcases q with u | gq
      · simp only [loopHonestY, OracleComp.construct_query_bind]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (hp0 u), fun r => by simp only [hp0 u, ↓reduceIte]; exact ih r fuel snap (hFitY r) hInv⟩
      · cases fuel with
        | zero => exact isQueryBoundP_mono_nat (hQBF 0 snap hInv cAOut.defaultVal) (by omega)
        | succ fuel' =>
            obtain ⟨hqP, hgq, hFitNext⟩ := hFitY
            simp only [loopHonestY, OracleComp.construct_query_bind]
            apply isQueryBoundP_bind_le (isQueryBoundP_attach (hQBS fuel' snap hInv gq hqP hgq))
            · intro p _; split_ifs with hM
              · exact ih ⟨_, hM⟩ fuel' p.1.2 (hFitNext ⟨_, hM⟩)
                  (support_restrictAnsAt_evalRAMPhase_of_halts (hStep fuel' snap hInv gq hqP hgq) p.1 p.2)
              · simp
            · rw [Nat.succ_mul]; omega

/-- Polymorphic 1-stage `evalKernel` tight-fuel congruence and `IsQueryBoundP` extractor under
`restrictAnsAt ansChal` (gated by `qPredIn`, specializing uniformly to both `Adv` and `Coin`). -/
theorem eval1Kernel_restrictAnsAt_congr {ιT : Type} {T : OracleSpec.{0, 0} ιT}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop} {ansChal : W_chal.Domain → ℕ}
    {In aIn : Type} {w tInit tStep tFin qFuel Q_i Q_s Q_f Sp : ℕ}
    (R : OracleRAMTransducer) (ws : TransducerWireSpec G_in W_chal T In aIn Bool Bool) (x : In)
    {Inv : ℕ → RAMSnapshot R.r → Prop}
    (htI : tInit ≤ R.tInit)
    (htS : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tStep ≤ stepFuel w R.tStep R.tStepK ws.game gq)
    (htF : tFin ≤ R.tFin)
    (hInit : PhaseHaltAt w tInit Q_i Sp ansChal R.initP (fun _ snap₀ => Inv qFuel snap₀)
      (RAMSnapshot.empty R.r) (ws.cIn.encode x))
    (hStep : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv (fuel + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        PhaseHaltAt w tStep Q_s Sp ansChal R.handleP
          (fun outBits snap' =>
            outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧
            ansPredIn gq (ws.game.decR gq outBits) ∧ Inv fuel snap')
          snap (ws.game.encQ gq))
    (hFin : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv fuel snap → ∀ b : Bool,
      PhaseHaltAt w tFin Q_f Sp ansChal R.finishP (fun _ _ => True) snap (ws.cAOut.encode b))
    (A₁ A₂ : aIn → OracleComp (unifSpec + G_in) Bool)
    (hFit₁ : ∀ a : aIn,
      let H_in := fun gq ans => ansPredIn gq ans ∧ ShortAnsAt G_in ansG_in gq ans
      AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) (A₁ a)))
    (hEqA : ∀ a : aIn, eqOnHonest G_in ansG_in ansPredIn (A₁ a) (A₂ a)) :
    let R' := tighten1 R tInit tStep tFin
    eqOnAnsAt (spec := W_chal) ansChal
      (R'.evalKernel w RAMMacros.none ws A₁ x qFuel) (R.evalKernel w RAMMacros.none ws A₂ x qFuel) ∧
    ∀ (pQ : (unifSpec + specAnsAt W_chal ansChal).Domain → Prop) [DecidablePred pQ]
      (qP_i qP_s qP_f : ℕ), (∀ u, ¬ pQ (.inl u)) →
      PhaseQBAt w tInit ansChal R.initP (RAMSnapshot.empty R.r) (ws.cIn.encode x) pQ qP_i →
      (∀ fuel snap, Inv (fuel + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        PhaseQBAt w tStep ansChal R.handleP snap (ws.game.encQ gq) pQ qP_s) →
      (∀ fuel snap, Inv fuel snap → ∀ b : Bool,
        PhaseQBAt w tFin ansChal R.finishP snap (ws.cAOut.encode b) pQ qP_f) →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
        (R'.evalKernel w RAMMacros.none ws A₁ x qFuel)) pQ (qP_i + qFuel * qP_s + qP_f) := by
  let R' := tighten1 R tInit tStep tFin
  let H_in := fun gq ans => ansPredIn gq ans ∧ ShortAnsAt G_in ansG_in gq ans
  let evalFin : Bool → RAMSnapshot R.r → OracleComp (unifSpec + specAnsAt W_chal ansChal) Bool :=
    fun b sn => simulateQ (restrictAnsAt (spec := W_chal) ansChal)
      (evalRAMPhase (spec := W_chal) w RAMMacros.none R.finishP tFin sn (ws.cAOut.encode b)) >>=
      fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  have hLoop₁ : ∀ p₀ ∈ support (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
      (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP tInit (RAMSnapshot.empty R.r) (ws.cIn.encode x))),
      simulateQ (restrictAnsAt (spec := W_chal) ansChal)
        (runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R.handleP (stepFuel w tStep [] ws.game)
          ws.game ws.cAOut (A₁ (ws.cAIn.decodeOut p₀.1)) qFuel p₀.2 >>= fun (b, sn₁) =>
            evalRAMPhase (spec := W_chal) w RAMMacros.none R.finishP tFin sn₁ (ws.cAOut.encode b) >>=
              fun (outBits, _) => pure (ws.cOut.decodeOut outBits)) =
      loopHonestY ansG_in ansPredIn ansChal w tStep R.handleP ws.game ws.cAOut evalFin
        (simulateQ (restrictHonest H_in) (A₁ (ws.cAIn.decodeOut p₀.1))) qFuel p₀.2 := fun p₀ hp₀ =>
    runRAMHandleLoop_eq_loopHonestY R.handleP R.finishP ws.game ws.cAOut ws.cOut ws.cAOut.encode
      hStep hFin (stepFuel w tStep [] ws.game) tFin (fun _ _ _ => by simp [stepFuel]) le_rfl
      _ qFuel p₀.2 (hFit₁ _) (support_restrictAnsAt_evalRAMPhase_of_halts hInit p₀ hp₀)
  refine ⟨?_, ?_⟩
  · unfold eqOnAnsAt OracleRAMTransducer.evalKernel; dsimp only [R', tighten1]
    rw [simulateQ_bind, simulateQ_bind]
    conv_rhs => rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le hInit htI]
    refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
    have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hInit p₀ hp₀
    have hYEq := hEqA (ws.cAIn.decodeOut p₀.1)
    have hF₂ : AllHonestQueriesWhere H_in n_in qPredIn
        (simulateQ (restrictHonest H_in) (A₂ (ws.cAIn.decodeOut p₀.1))) := by
      unfold eqOnHonest at hYEq; rw [← hYEq]; exact hFit₁ _
    rw [hLoop₁ p₀ hp₀, runRAMHandleLoop_eq_loopHonestY R.handleP R.finishP ws.game ws.cAOut ws.cOut
        ws.cAOut.encode hStep hFin (stepFuel w R.tStep R.tStepK ws.game) R.tFin htS htF _ qFuel p₀.2 hF₂ hInv₀, hYEq]
  · intro pQ _ qP_i qP_s qP_f hp0 hQBI hQBS hQBF
    unfold OracleRAMTransducer.evalKernel; dsimp only [R', tighten1]; rw [simulateQ_bind]
    apply isQueryBoundP_bind_le hQBI
    · intro p₀ hp₀; rw [hLoop₁ p₀ hp₀]
      exact loopHonestY_qb R.handleP ws.game ws.cAOut evalFin pQ qP_s qP_f hp0
        (fun f sn hI gq hqP hgq => ramPhaseHaltsStepAt_mono (hStep f sn hI gq hqP hgq) le_rfl le_rfl le_rfl
          (fun _ h => h) (fun _ _ h => h.2.2.2))
        hQBS (fun f sn hI b => isQueryBoundP_bind_pure_zero (hQBF f sn hI b) _ (fun x _ => ⟨ws.cOut.decodeOut x.1, rfl⟩))
        _ qFuel p₀.2 (hFit₁ _) (support_restrictAnsAt_evalRAMPhase_of_halts hInit p₀ hp₀)
    · omega

/-- Polymorphic 2-stage `eval1Kernel >>= eval2Kernel` tight-fuel congruence and `IsQueryBoundP`
extractor under `restrictAnsAt ansChal` (gated by `qPredIn`, specializing to both `Adv2` and `Coin2`). -/
theorem eval2Kernel_restrictAnsAt_congr {ιT : Type} {T : OracleSpec.{0, 0} ιT}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansChal : W_chal.Domain → ℕ} {In : Type}
    {w tInit tPre tRes tPost tCD tFin qFuel₁ qFuel₂ Q_i Q_pr Q_r Q_po Q_cd Q_f Sp : ℕ}
    (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G_in W_chal W_chal T In Unit Unit Unit Bool Bool) (x : In)
    {InvPre InvPost : ℕ → RAMSnapshot R.r → Prop} {InvFin : RAMSnapshot R.r → Prop}
    (htI : tInit ≤ R.tInit)
    (htPr : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPre ≤ stepFuel w R.tPre R.tPreK ws.game gq)
    (htR : tRes ≤ R.tRes)
    (htPo : ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      tPost ≤ stepFuel w R.tPost R.tPostK ws.game gq)
    (htC : tCD ≤ R.tCD) (htF : tFin ≤ R.tFin)
    (hInit : PhaseHaltAt w tInit Q_i Sp ansChal R.initP (fun _ snap₀ => InvPre qFuel₁ snap₀)
      (RAMSnapshot.empty R.r) (ws.cIn₁.encode x))
    (hPre : ∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r), InvPre (fuel₁' + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        PhaseHaltAt w tPre Q_pr Sp ansChal R.handlePreP
          (fun outBits snap' =>
            match outBits with
            | true :: _ =>
                PhaseHaltAt w tRes Q_r Sp ansChal R.resumeP
                  (fun respBits snap₁ =>
                    respBits.length ≤ ansG_in gq ∧
                    BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                      BitCodec.encode gq ++ respBits ∧ InvPost qFuel₂ snap₁)
                  snap' (ws.cIn₂.encode ())
            | false :: respBits =>
                respBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ++ respBits ∧ InvPre fuel₁' snap'
            | [] =>
                0 ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, ws.game.decR gq []⟩ : Σ q', G_in.Range q') =
                  BitCodec.encode gq ∧ InvPre fuel₁' snap')
          snap (ws.game.encQ gq))
    (hPost : ∀ (fuel₂' : ℕ) (snap : RAMSnapshot R.r), InvPost (fuel₂' + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        PhaseHaltAt w tPost Q_po Sp ansChal R.handlePostP
          (fun outBits snap' =>
            outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, ws.game.decR gq outBits⟩ : Σ q', G_in.Range q') =
              BitCodec.encode gq ++ outBits ∧ InvPost fuel₂' snap')
          snap (ws.game.encQ gq))
    (hCD : ∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r), InvPre fuel₁ snap → ∀ b : Bool,
      PhaseHaltAt w tCD Q_cd Sp ansChal R.chDoneP (fun _ snap' => InvFin snap') snap (ws.cAOut.encode b))
    (hPostFin : ∀ (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost fuel₂ snap → InvFin snap)
    (hFin : ∀ (snap : RAMSnapshot R.r), InvFin snap → ∀ b : Bool,
      PhaseHaltAt w tFin Q_f Sp ansChal R.finishP (fun _ _ => True) snap (ws.cAOut.encode b ++ ws.cIn₂.encode ()))
    (A₁ A₂ : Unit → OracleComp (unifSpec + G_in) Bool)
    (hFit₁ :
      let H_in := fun gq ans => True ∧ ShortAnsAt G_in ansG_in gq ans
      AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) (A₁ ())))
    (hEqA : eqOnAnsAt (spec := G_in) ansG_in (A₁ ()) (A₂ ())) :
    let R' := tighten2 R tInit tPre tRes tPost tCD tFin
    eqOnAnsAt (spec := W_chal) ansChal
      (R'.eval1Kernel w RAMMacros.none ws A₁ x qFuel₁ >>=
        fun r => R'.eval2Kernel w RAMMacros.none ws r.2 () qFuel₂)
      (R.eval1Kernel w RAMMacros.none ws A₂ x qFuel₁ >>=
        fun r => R.eval2Kernel w RAMMacros.none ws r.2 () qFuel₂) ∧
    ∀ (pQ : (unifSpec + specAnsAt W_chal ansChal).Domain → Prop) [DecidablePred pQ]
      (qP_i qP_pr qP_r qP_po qP_cd qP_f : ℕ), (∀ u, ¬ pQ (.inl u)) →
      PhaseQBAt w tInit ansChal R.initP (RAMSnapshot.empty R.r) (ws.cIn₁.encode x) pQ qP_i →
      (∀ fuel₁' snap, InvPre (fuel₁' + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        PhaseQBAt w tPre ansChal R.handlePreP snap (ws.game.encQ gq) pQ qP_pr) →
      (∀ fuel₁' snap, InvPre (fuel₁' + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        ∀ p ∈ support (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handlePreP tPre snap (ws.game.encQ gq))),
          (∃ chBits, p.1 = true :: chBits) →
          PhaseQBAt w tRes ansChal R.resumeP p.2 (ws.cIn₂.encode ()) pQ qP_r) →
      (∀ fuel₂' snap, InvPost (fuel₂' + 1) snap → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        PhaseQBAt w tPost ansChal R.handlePostP snap (ws.game.encQ gq) pQ qP_po) →
      (∀ fuel₁ snap, InvPre fuel₁ snap → ∀ b : Bool,
        PhaseQBAt w tCD ansChal R.chDoneP snap (ws.cAOut.encode b) pQ qP_cd) →
      (∀ snap, InvFin snap → ∀ b : Bool,
        PhaseQBAt w tFin ansChal R.finishP snap (ws.cAOut.encode b ++ ws.cIn₂.encode ()) pQ qP_f) →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W_chal) ansChal)
        (R'.eval1Kernel w RAMMacros.none ws A₁ x qFuel₁ >>=
          fun r => R'.eval2Kernel w RAMMacros.none ws r.2 () qFuel₂))
        pQ (qP_i + qFuel₁ * qP_pr + qP_r + qFuel₂ * qP_po + qP_cd + qP_f) := by
  let R' := tighten2 R tInit tPre tRes tPost tCD tFin
  let H_in := fun gq ans => True ∧ ShortAnsAt G_in ansG_in gq ans
  let S_H := unifSpec + specHonest G_in H_in
  let S_out := unifSpec + specAnsAt W_chal ansChal
  let finIn : Bool → List Bool := fun b => ws.cAOut.encode b ++ ws.cIn₂.encode ()
  let simP : ∀ (P : RAMProgram R.r), ℕ → RAMSnapshot R.r → List Bool → OracleComp S_out (List Bool × RAMSnapshot R.r) :=
    fun P t sn inp => simulateQ (restrictAnsAt (spec := W_chal) ansChal) (evalRAMPhase (spec := W_chal) w RAMMacros.none P t sn inp)
  let evalFin : Bool → RAMSnapshot R.r → OracleComp S_out Bool :=
    fun b sn => simP R.finishP tFin sn (finIn b) >>= fun p => pure (ws.cOut.decodeOut p.1)
  let evalCDFin : Bool → RAMSnapshot R.r → OracleComp S_out Bool :=
    fun b sn => simP R.chDoneP tCD sn (ws.cAOut.encode b) >>= fun p => evalFin b p.2
  let postY := loopHonestY ansG_in (fun _ _ => True) ansChal w tPost R.handlePostP ws.game ws.cAOut evalFin
  let preY : OracleComp S_H Bool → ℕ → RAMSnapshot R.r → OracleComp S_out Bool :=
    OracleComp.construct (C := fun _ => ℕ → RAMSnapshot R.r → OracleComp S_out Bool)
      (fun b _ sn => evalCDFin b sn)
      (fun q mx rec f₁ sn => match q with
        | .inl u => (OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= fun r => rec r f₁ sn
        | .inr gq => match f₁ with
          | 0 => evalCDFin ws.cAOut.defaultVal sn
          | f₁' + 1 => MonadAttach.attach (simP R.handlePreP tPre sn (ws.game.encQ gq)) >>= fun p =>
              match p.1.1 with
              | true :: _ => MonadAttach.attach (simP R.resumeP tRes p.1.2 (ws.cIn₂.encode ())) >>= fun pr =>
                  @dite _ (H_in gq (ws.game.decR gq pr.1.1)) (Classical.propDecidable _)
                    (fun hM => postY (mx ⟨_, hM⟩) qFuel₂ pr.1.2) (fun _ => pure false)
              | out => let resp := match out with | false :: tl => tl | _ => []
                  @dite _ (H_in gq (ws.game.decR gq resp)) (Classical.propDecidable _)
                    (fun hM => rec ⟨_, hM⟩ f₁' p.1.2) (fun _ => pure false))
  have hPostStep : ∀ f₂' sn, InvPost (f₂' + 1) sn → ∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      PhaseHaltAt w tPost Q_po Sp ansChal R.handlePostP
        (fun outB sn' => outB.length ≤ ansG_in gq ∧
          BitCodec.encode (⟨gq, ws.game.decR gq outB⟩ : Σ q', G_in.Range q') = BitCodec.encode gq ++ outB ∧
          True ∧ InvPost f₂' sn') sn (ws.game.encQ gq) := fun f sn hI gq hqP hgq =>
    ramPhaseHaltsStepAt_mono (hPost f sn hI gq hqP hgq) le_rfl le_rfl le_rfl (fun _ h => h)
      (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, trivial, h3⟩)
  have hCDFinEq : ∀ tCD_v tFin_v, tCD ≤ tCD_v → tFin ≤ tFin_v → ∀ f₁ sn b, InvPre f₁ sn →
      (simP R.chDoneP tCD_v sn (ws.cAOut.encode b) >>= fun p =>
        simP R.finishP tFin_v p.2 (finIn b) >>= fun x => pure (ws.cOut.decodeOut x.1)) = evalCDFin b sn :=
    fun _ _ hTC hTF f₁ sn b hI => by
      dsimp only [evalCDFin, evalFin, simP]
      rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le (hCD f₁ sn hI b) hTC]
      exact bind_congr_of_forall_mem_support _ fun p hp => by
        rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le
          (hFin p.2 (support_restrictAnsAt_evalRAMPhase_of_halts (hCD f₁ sn hI b) p hp) b) hTF]
  have hPreEq : ∀ (tI_v tPr_b tR_v tPo_b tC_v tF_v : ℕ) (tPrK tPoK : List ℕ),
      (∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in → tPre ≤ stepFuel w tPr_b tPrK ws.game gq) →
      tRes ≤ tR_v →
      (∀ gq, qPredIn gq → (BitCodec.encode gq).length ≤ n_in → tPost ≤ stepFuel w tPo_b tPoK ws.game gq) →
      tCD ≤ tC_v → tFin ≤ tF_v →
      ∀ (oa : OracleComp (unifSpec + G_in) Bool) (f₁ : ℕ) (sn : RAMSnapshot R.r),
        AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) oa) → InvPre f₁ sn →
        simulateQ (restrictAnsAt (spec := W_chal) ansChal)
          (runRAMStage1Loop (W_chal₁ := W_chal) w RAMMacros.none R.handlePreP
            (stepFuel w tPr_b tPrK ws.game) R.chDoneP tC_v ws.game ws.cCh ws.cAOut oa f₁ sn >>=
            fun r => TwoStageRAMTransducer.eval2Kernel ⟨R.r, R.initP, R.handlePreP, R.chDoneP, R.resumeP,
              R.handlePostP, R.finishP, tI_v, tPr_b, tC_v, tR_v, tPo_b, tF_v, tPrK, tPoK⟩
              w RAMMacros.none ws r.2 () qFuel₂) =
        preY (simulateQ (restrictHonest H_in) oa) f₁ sn := by
    intro tI_v tPr_b tR_v tPo_b tC_v tF_v tPrK tPoK hTPr hTR hTPo hTC hTF oa
    induction oa using OracleComp.inductionOn with
    | pure b => intro f₁ sn _ hI
                simp only [runRAMStage1Loop, OracleComp.construct_pure, bind_assoc, simulateQ_bind,
                  simulateQ_pure, pure_bind, TwoStageRAMTransducer.eval2Kernel, preY]
                exact hCDFinEq tC_v tF_v hTC hTF f₁ sn b hI
    | query_bind q mx ih =>
        intro f₁ sn hFitY hI; rcases q with u | gq
        · simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind,
            simulateQ_spec_query, restrictHonest, preY]
          exact bind_congr fun r => by simp only [← simulateQ_bind]; exact ih r f₁ sn (allHonest_unif_inv hFitY r) hI
        · cases f₁ with
          | zero =>
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind,
                simulateQ_pure, pure_bind, TwoStageRAMTransducer.eval2Kernel, simulateQ_spec_query,
                restrictHonest, bind_map_left, preY]
              exact hCDFinEq tC_v tF_v hTC hTF 0 sn ws.cAOut.defaultVal hI
          | succ f₁' =>
              obtain ⟨hqP, hgq, hFitNext⟩ := allHonest_game_inv hFitY
              have hHPre := hPre f₁' sn hI gq hqP hgq
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind,
                simulateQ_spec_query, restrictHonest, bind_map_left]
              rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le hHPre (hTPr gq hqP hgq),
                ← WeaklyLawfulMonadAttach.attach_bind_val (x := simP R.handlePreP tPre sn (ws.game.encQ gq))]
              conv_rhs => dsimp only [preY]; rw [OracleComp.construct_query_bind]
              refine bind_congr fun p => ?_
              have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p.1 p.2
              rcases p with ⟨⟨_ | ⟨_ | _, tl⟩, sn'⟩, hp⟩
              · have hM : H_in gq (ws.game.decR gq []) :=
                  ⟨trivial, shortAnsAt_of_pair_encode_append (outBits := []) hPostP.1 (by simpa using hPostP.2.1)⟩
                simp only [hM, ↓reduceDIte, ← simulateQ_bind]; exact ih _ f₁' sn' (hFitNext ⟨_, hM⟩) hPostP.2.2
              · have hM : H_in gq (ws.game.decR gq tl) := ⟨trivial, shortAnsAt_of_pair_encode_append hPostP.1 hPostP.2.1⟩
                simp only [hM, ↓reduceDIte, ← simulateQ_bind]; exact ih _ f₁' sn' (hFitNext ⟨_, hM⟩) hPostP.2.2
              · dsimp only at hPostP
                simp only [simulateQ_pure, pure_bind, TwoStageRAMTransducer.eval2Kernel, simulateQ_bind]
                rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le hPostP hTR,
                  ← WeaklyLawfulMonadAttach.attach_bind_val (x := simP R.resumeP tRes sn' (ws.cIn₂.encode ()))]
                refine bind_congr fun pr => ?_
                obtain ⟨hLen, hSig, hIP₁⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hPostP pr.1 pr.2
                have hM : H_in gq (ws.game.decR gq pr.1.1) := ⟨trivial, shortAnsAt_of_pair_encode_append hLen hSig⟩
                simp only [hM, ↓reduceDIte]
                simpa only [simulateQ_bind, simulateQ_pure, postY, evalFin, finIn, simP] using
                  runRAMHandleLoop_eq_loopHonestY R.handlePostP R.finishP ws.game ws.cAOut ws.cOut finIn
                    hPostStep (fun f s h b => hFin s (hPostFin f s h) b)
                    (stepFuel w tPo_b tPoK ws.game) tF_v hTPo hTF (mx _) qFuel₂ pr.1.2 (hFitNext ⟨_, hM⟩) hIP₁
  refine ⟨?_, ?_⟩
  · unfold eqOnAnsAt TwoStageRAMTransducer.eval1Kernel; dsimp only [R', tighten2]
    rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind]
    conv_rhs => rw [evalRAMPhase_restrictAnsAt_eq_of_halts_le hInit htI]
    refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
    have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hInit p₀ hp₀
    have hYEq := eqOnHonest_of_eqOnAnsAt (fun _ _ => True) hEqA
    have hFit₂ : AllHonestQueriesWhere H_in n_in qPredIn (simulateQ (restrictHonest H_in) (A₂ ())) := by
      unfold eqOnHonest at hYEq; rw [← hYEq]; exact hFit₁
    have hU : ws.cAIn.decodeOut p₀.1 = () := rfl; rw [hU]
    exact (hPreEq tInit tPre tRes tPost tCD tFin [] []
        (fun _ _ _ => by simp [stepFuel]) le_rfl (fun _ _ _ => by simp [stepFuel]) le_rfl le_rfl
        (A₁ ()) qFuel₁ p₀.2 hFit₁ hInv₀).trans
      ((congrArg (fun Y => preY Y qFuel₁ p₀.2) hYEq).trans
        (hPreEq R.tInit R.tPre R.tRes R.tPost R.tCD R.tFin R.tPreK R.tPostK
          htPr htR htPo htC htF (A₂ ()) qFuel₁ p₀.2 hFit₂ hInv₀).symm)
  · intro pQ _ qP_i qP_pr qP_r qP_po qP_cd qP_f hp0 hQBI hQBPr hQBR hQBPo hQBCD hQBF
    have hFinQB : ∀ sn, InvFin sn → ∀ b, IsQueryBoundP (evalFin b sn) pQ qP_f := fun sn hI b =>
      isQueryBoundP_bind_pure_zero (hQBF sn hI b) _ (fun x _ => ⟨ws.cOut.decodeOut x.1, rfl⟩)
    have hCDFinQB : ∀ f₁ sn b, InvPre f₁ sn → IsQueryBoundP (evalCDFin b sn) pQ (qP_cd + qP_f) :=
      fun f₁ sn b hI => isQueryBoundP_bind_add (hQBCD f₁ sn hI b) fun p hp =>
        hFinQB p.2 (support_restrictAnsAt_evalRAMPhase_of_halts (hCD f₁ sn hI b) p hp) b
    have hPreYQB : ∀ (Y : OracleComp S_H Bool) (f₁ : ℕ) (sn : RAMSnapshot R.r),
        AllHonestQueriesWhere H_in n_in qPredIn Y → InvPre f₁ sn →
        IsQueryBoundP (preY Y f₁ sn) pQ (f₁ * qP_pr + qP_r + qFuel₂ * qP_po + qP_cd + qP_f) := by
      intro Y; induction Y using OracleComp.inductionOn with
      | pure b => intro f₁ sn _ hI; exact isQueryBoundP_mono_nat (hCDFinQB f₁ sn b hI) (by omega)
      | query_bind q _ ih =>
          intro f₁ sn hFitY hI; rcases q with u | gq
          · simp only [preY, OracleComp.construct_query_bind]; rw [isQueryBoundP_query_bind_iff]
            exact ⟨Or.inl (hp0 u), fun r => by simp only [hp0 u, ↓reduceIte]; exact ih r f₁ sn (hFitY r) hI⟩
          · cases f₁ with
            | zero => exact isQueryBoundP_mono_nat (hCDFinQB 0 sn ws.cAOut.defaultVal hI) (by omega)
            | succ f₁' =>
                obtain ⟨hqP, hgq, hFitNext⟩ := hFitY
                simp only [preY, OracleComp.construct_query_bind]
                apply isQueryBoundP_bind_le (q₂ := f₁' * qP_pr + qP_r + qFuel₂ * qP_po + qP_cd + qP_f)
                  (isQueryBoundP_attach (hQBPr f₁' sn hI gq hqP hgq))
                · intro p _; have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts (hPre f₁' sn hI gq hqP hgq) p.1 p.2
                  rcases p with ⟨⟨_ | ⟨_ | _, tl⟩, sn'⟩, hp⟩
                  · dsimp only; split_ifs with hM
                    · exact isQueryBoundP_mono_nat (ih ⟨_, hM⟩ f₁' sn' (hFitNext ⟨_, hM⟩) hPostP.2.2) (by omega)
                    · simp
                  · dsimp only; split_ifs with hM
                    · exact isQueryBoundP_mono_nat (ih ⟨_, hM⟩ f₁' sn' (hFitNext ⟨_, hM⟩) hPostP.2.2) (by omega)
                    · simp
                  · apply isQueryBoundP_bind_le (isQueryBoundP_attach (hQBR f₁' sn hI gq hqP hgq _ hp ⟨tl, rfl⟩))
                    · intro pr _; split_ifs with hM
                      · exact loopHonestY_qb R.handlePostP ws.game ws.cAOut evalFin pQ qP_po qP_f hp0
                          (fun f s h gq' hqP' hgq' => ramPhaseHaltsStepAt_mono (hPost f s h gq' hqP' hgq')
                            le_rfl le_rfl le_rfl (fun _ hs => hs) (fun _ _ hO => hO.2.2))
                          hQBPo (fun f s h b => hFinQB s (hPostFin f s h) b)
                          _ qFuel₂ pr.1.2 (hFitNext ⟨_, hM⟩)
                          (support_restrictAnsAt_evalRAMPhase_of_halts hPostP pr.1 pr.2).2.2
                      · simp
                    · omega
                · rw [Nat.succ_mul]; omega
    unfold TwoStageRAMTransducer.eval1Kernel; dsimp only [R', tighten2]
    rw [bind_assoc, simulateQ_bind]
    apply isQueryBoundP_bind_le hQBI
    · intro p₀ hp₀
      have hU : ws.cAIn.decodeOut p₀.1 = () := rfl; rw [hU]
      have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hInit p₀ hp₀
      rw [hPreEq tInit tPre tRes tPost tCD tFin [] [] (fun _ _ _ => by simp [stepFuel]) le_rfl
        (fun _ _ _ => by simp [stepFuel]) le_rfl le_rfl (A₁ ()) qFuel₁ p₀.2 hFit₁ hInv₀]
      exact hPreYQB _ qFuel₁ p₀.2 hFit₁ hInv₀
    · omega

end EvalKernelHelpers

abbrev AdvPhaseHQ (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {ιW : Type} (G_out : OracleSpec.{0, 0} ιW)
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (w : ℕ) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : G_out.Domain → ℕ)
    {r : ℕ} (P : RAMProgram r) (t : ℕ) (Q : PhaseQSpec)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (inp : List Bool) : Prop :=
  RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w P t Q.qTotal (bankSz w)
      (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) post snap inp ∧
    StagePhaseQBound (sessPrimSpec ℓ Pt) G_out w bPrim ansG_out P t Q snap inp

/-- Helper discharging `SessAdv1Spec.hQOutSem` in 1 line for any reduction whose phase-level
game query counts satisfy `Q_init.qGame + qF * Q_step.qGame + Q_fin.qGame ≤ qOut`. -/
theorem sessAdv1Spec_hQOutSem_of_qGame_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {ansG_out : G_out.Domain → ℕ}
    {In aIn : Type} [BitCodec In] [BitCodec aIn] {dA : aIn} {w qF qOut tInit tStep tFin : ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp} {R : OracleRAMTransducer}
    {qPredIn : G_in.Domain → Prop} {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {Q_init Q_step Q_fin : PhaseQSpec}
    {Inv : In → ℕ → RAMSnapshot R.r → Prop}
    (htI : tInit ≤ R.tInit) (htS : StageStepFuelLe G_in n_in w tStep R.tStep R.tStepK qPredIn)
    (htF : tFin ≤ R.tFin)
    (hQG : Q_init.qGame + qF * Q_step.qGame + Q_fin.qGame ≤ qOut)
    (hPhases : ∀ x : In, (BitCodec.encode x).length ≤ 4096 →
      AdvPhaseHQ ℓ Pt G_out w bPrim ansG_out R.initP tInit Q_init (fun _ snap₀ => Inv x qF snap₀)
        (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv x (fuel + 1) snap →
        ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          AdvPhaseHQ ℓ Pt G_out w bPrim ansG_out R.handleP tStep Q_step
            (fun outBits snap' =>
              GameAnsOK G_in ansG_in gq outBits
                (ansPredIn gq ((gameOf G_in).decR gq outBits) ∧ Inv x fuel snap'))
            snap (BitCodec.encode gq)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv x fuel snap → ∀ b : Bool,
        AdvPhaseHQ ℓ Pt G_out w bPrim ansG_out R.finishP tFin Q_fin (fun _ _ => True) snap [b])) :
    Adv1QOutSem ℓ Pt G_in G_out n_in ansG_out In aIn dA w qF qOut primImpl R qPredIn bPrim := by
  intro hPrimShort A _ hFitA x dIn hx4
  let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
  obtain ⟨⟨hHI, hQI⟩, hStp, hFn⟩ := hPhases x hx4
  obtain ⟨hEqK, hQBK⟩ := eval1Kernel_restrictAnsAt_congr R ws x htI htS htF
    hHI (fun fuel snap hI gq hqP hgq => (hStp fuel snap hI gq hqP hgq).1)
    (fun fuel snap hI b => (hFn fuel snap hI b).1) A A
    (fun a => allHonestQueriesWhere_of_allGameQueriesWhere _ (hFitA a))
    (fun a => eqOnHonest_refl G_in ansG_in ansPredIn (A a))
  have hQGame0 := isQueryBoundP_mono_nat
    (hQBK (fun q => isSplitGame q = true) Q_init.qGame Q_step.qGame Q_fin.qGame (by simp [isSplitGame])
      (qbGame_of_split hQI) (fun f sn hI gq hqP hgq => qbGame_of_split (hStp f sn hI gq hqP hgq).2)
      (fun f sn hI b => qbGame_of_split (hFn f sn hI b).2)) hQG
  have hEqSim := eqOnAnsAt_simPrimAdv_of_short primImpl hPrimShort hEqK
  unfold eqOnAnsAt at hEqSim; rw [← hEqSim]
  exact isQueryBoundP_simPrimAdv_of_restrictAnsAt primImpl hPrimShort
    (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> simp [isSplitGame]) hQGame0)

private def simPrimAdvResImplLocal {ι₀ ιW : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bS₀ : S₀.Domain → ℕ} {ansW : W_leaf.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a) :
    QueryImpl (unifSpec + specAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW))
      (OracleComp (unifSpec + specAnsAt W_leaf ansW)) :=
  simPrimAdvSubImpl (PW := ShortAnsAt W_leaf ansW)
    (PS := ShortAnsAt (S₀ + W_leaf) (ansBudgetSum bS₀ ansW)) s0Impl
    (fun pq a ha => (shortAnsAt_sum_inl_iff _ _ bS₀ ansW pq a).2 (hShort pq a ha))
    (fun wq a ha => (shortAnsAt_sum_inr_iff _ _ bS₀ ansW wq a).2 ha)

private def simPrimCoinResImplLocal {ι₀ : Type} {S₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    {bS₀ : S₀.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ (pq : S₀.Domain) (a : S₀.Range pq),
      a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a) :
    QueryImpl (unifSpec + specAnsAt S₀ bS₀) (OracleComp unifSpec)
  | .inl u => (OracleSpec.query (spec := unifSpec) u : OracleComp unifSpec (unifSpec.Range u))
  | .inr pq =>
      (fun x =>
        (⟨x.1, hShort pq x.1 x.2⟩ : { a : S₀.Range pq // ShortAnsAt S₀ bS₀ pq a })) <$>
        MonadAttach.attach (s0Impl pq)

private theorem isQueryBoundP_bind_liftM_probComp_inv {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    {α β : Type} (u : ProbComp β) (k : β → OracleComp (unifSpec + W) α) {m : ℕ}
    (h : IsQueryBoundP ((liftM u : OracleComp (unifSpec + W) β) >>= k)
      (fun q => q.isRight = true) m) :
    ∀ x ∈ support u, IsQueryBoundP (k x) (fun q => q.isRight = true) m := by
  rw [← liftComp_eq_liftM] at h
  induction u using OracleComp.inductionOn with
  | pure _ => intro _ hy; rw [support_pure, Set.mem_singleton_iff] at hy; subst hy; simpa using h
  | query_bind _ _ ihu =>
      simp only [liftComp_bind, liftComp_query, bind_assoc] at h
      obtain ⟨_, rN⟩ := (isQueryBoundP_query_bind_iff (spec := unifSpec + W) _ _ _ _).1 h
      intro y hy; obtain ⟨r, _, hy'⟩ := (mem_support_bind_iff _ _ _).1 hy
      exact ihu r (by simpa using rN r) y hy'

private theorem simulateQ_restrictAnsAt_liftM_probComp {ιX : Type} {W : OracleSpec.{0, 0} ιX}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) {β : Type} (u : ProbComp β) :
    simulateQ (restrictAnsAt (spec := W) ansW) (liftM u : OracleComp (unifSpec + W) β) =
      (liftM u : OracleComp (unifSpec + specAnsAt W ansW) β) :=
  simulateQ_liftM_of_inl (restrictAnsAt (spec := W) ansW) (fun _ => rfl) u

private theorem mem_support_of_liftM_probComp {ιX : Type} {X_sp : OracleSpec.{0, 0} ιX} {β : Type}
    (v : ProbComp β) (x : β)
    (hx : x ∈ support (liftM v : OracleComp (unifSpec + X_sp) β)) : x ∈ support v := by
  rw [← liftComp_eq_liftM] at hx
  induction v using OracleComp.inductionOn with
  | pure _ => simpa using hx
  | query_bind n _ ihv =>
      simp only [liftComp_bind, liftComp_query, mem_support_bind_iff] at hx
      obtain ⟨r, _, hx'⟩ := hx; exact (mem_support_bind_iff _ _ _).2 ⟨r, by simp, ihv r hx'⟩

private theorem simulateQ_restrictAnsAt_simPrimAdv_eq {ι₀ ιW α : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (s0Impl : QueryImpl S₀ ProbComp) (ansW : W.Domain → ℕ)
    (Z : OracleComp (unifSpec + (S₀ + W)) α) :
    simulateQ (restrictAnsAt (spec := W) ansW) (simulateQ (simPrimAdv s0Impl W) Z) =
      simulateQ (fun q => simulateQ (restrictAnsAt (spec := W) ansW) (simPrimAdv s0Impl W q)) Z :=
  (simulateQ_restrictSub_factor (simPrimAdv s0Impl W) _ (restrictAnsAt (spec := W) ansW) (fun _ => rfl) Z).symm

private theorem cntSim_restrictAnsAt_factor {ιW ιOut α : Type}
    {W : OracleSpec.{0, 0} ιW} {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (bW : W.Domain → ℕ) (ps : (unifSpec + W).Domain → Bool)
    (sim₁ : QueryImpl (unifSpec + W) (OracleComp S_out))
    (sim₂ : QueryImpl (unifSpec + specAnsAt W bW) (OracleComp S_out))
    (hU : ∀ u, sim₁ (.inl u) = sim₂ (.inl u))
    (hW : ∀ q, sim₁ (.inr q) = Subtype.val <$> sim₂ (.inr q))
    (Z : OracleComp (unifSpec + W) α) :
    (simulateQ (cntSim ps sim₁) Z).run 0 =
      (simulateQ (cntSim ps sim₂) (simulateQ (restrictAnsAt (spec := W) bW) Z)).run 0 := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      have ihS : ∀ u s, (simulateQ (cntSim ps sim₁) (mx u)).run s =
          (simulateQ (cntSim ps sim₂) (simulateQ (restrictAnsAt (spec := W) bW) (mx u))).run s :=
        fun u s => by rw [run_simulateQ_cntSim_eq ps sim₁ _ s, run_simulateQ_cntSim_eq ps sim₂ _ s, ih u]
      rcases q with u | wq
      · rw [run_simulateQ_cntSim_query_bind]
        have hR : simulateQ (restrictAnsAt (spec := W) bW)
            (liftM ((unifSpec + W).query (.inl u)) >>= mx) =
          liftM ((unifSpec + specAnsAt W bW).query (.inl u)) >>=
            fun r => simulateQ (restrictAnsAt (spec := W) bW) (mx r) := by simp [restrictAnsAt]
        rw [hR, run_simulateQ_cntSim_query_bind, hU u]
        exact bind_congr fun r => ihS r _
      · rw [run_simulateQ_cntSim_query_bind]
        have hR : simulateQ (restrictAnsAt (spec := W) bW)
            (liftM ((unifSpec + W).query (.inr wq)) >>= mx) =
          liftM ((unifSpec + specAnsAt W bW).query (.inr wq)) >>=
            fun a => simulateQ (restrictAnsAt (spec := W) bW) (mx a.1) := by simp [restrictAnsAt]
        rw [hR, run_simulateQ_cntSim_query_bind, hW wq, bind_map_left]
        exact bind_congr fun a => ihS a.1 _

private theorem simulateQ_restrictAnsAt_factor {ιW ιOut α : Type}
    {W : OracleSpec.{0, 0} ιW} {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (bW : W.Domain → ℕ)
    (sim₁ : QueryImpl (unifSpec + W) (OracleComp S_out))
    (sim₂ : QueryImpl (unifSpec + specAnsAt W bW) (OracleComp S_out))
    (hU : ∀ u, sim₁ (.inl u) = sim₂ (.inl u))
    (hW : ∀ q, sim₁ (.inr q) = Subtype.val <$> sim₂ (.inr q))
    (Z : OracleComp (unifSpec + W) α) :
    simulateQ sim₁ Z = simulateQ sim₂ (simulateQ (restrictAnsAt (spec := W) bW) Z) :=
  simulateQ_restrictSub_factor (restrictAnsAt (spec := W) bW) sim₁ sim₂
    (fun | .inl u => by simp [restrictAnsAt, hU u]
         | .inr wq => by simp [restrictAnsAt, hW wq]) Z

private theorem simResAdv_eq_map_resImpl {ι₀ ιW : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {W : OracleSpec.{0, 0} ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {bS₀ : S₀.Domain → ℕ} {ansW : W.Domain → ℕ}
    (s0Impl : QueryImpl S₀ ProbComp)
    (hShort : ∀ pq a, a ∈ support (s0Impl pq) → ShortAnsAt S₀ bS₀ pq a)
    (q : (S₀ + W).Domain) :
    simulateQ (restrictAnsAt (spec := W) ansW) (simPrimAdv s0Impl W (.inr q)) =
      Subtype.val <$> simPrimAdvResImplLocal (bS₀ := bS₀) (ansW := ansW) s0Impl hShort (.inr q) := by
  rcases q with pq | wq
  · dsimp only [simPrimAdv, simPrimAdvResImplLocal, simPrimAdvSubImpl]
    rw [simulateQ_restrictAnsAt_liftM_probComp, Functor.map_map]
    change (liftM (s0Impl pq) : OracleComp _ _) = Subtype.val <$> liftM (MonadAttach.attach (s0Impl pq))
    rw [← liftM_map, WeaklyLawfulMonadAttach.map_attach]
  · simp [simPrimAdv, restrictAnsAt, simPrimAdvResImplLocal, simPrimAdvSubImpl]

private theorem eval12_unifBridge_eq {ι : Type} {W : OracleSpec.{0, 0} ι} {ιG ιT In : Type}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (R : TwoStageRAMTransducer) (w qF : ℕ)
    (ws : TwoStageWireSpec G_in W W T In Unit Unit Unit Bool Bool)
    (A : Unit → OracleComp (unifSpec + G_in) Bool) (x : In) :
    (do let r ← simulateQ (unifBridge W).toQueryImpl (R.eval1Kernel w RAMMacros.none ws A x qF)
        simulateQ (unifBridge W).toQueryImpl (R.eval2Kernel w RAMMacros.none ws r.2 () qF)) =
      (R.eval1Kernel w RAMMacros.none ws A x qF >>=
        fun r => R.eval2Kernel w RAMMacros.none ws r.2 () qF) := by
  rw [simulateQ_unifBridge_eq]; exact bind_congr fun _ => simulateQ_unifBridge_eq _

/-- Strip `capQ` on `P.simAdv G_out` along `restrictAnsAt ansG_out` using semantic
`IsQueryBoundP` on `simulateQ (restrictAnsAt ansG_out) (simulateQ (simPrimAdv P.impl G_out) X_R')`
and primitive `IsQueryBoundP` on `simulateQ (restrictAnsAt ...) X_R'`. -/
theorem simPrimAdv_eqOnAnsAt_capQ {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [∀ t, Inhabited (G_out t)]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {ansG_out : G_out.Domain → ℕ}
    (P : SessPrimArgs ℓ Pt)
    (hPrimShort : ∀ pq a, a ∈ support (P.impl pq) →
      ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a)
    (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {qOut c_map : ℕ}
    {X_R' X_R : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + G_out)) Bool}
    (hEqK : eqOnAnsAt (spec := sessPrimSpec ℓ Pt + G_out)
      (ansBudgetSum bPrim ansG_out) X_R' X_R)
    (hQGameSem : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
        (simulateQ (simPrimAdv P.impl G_out) X_R'))
      (fun q => q.isRight = true) qOut)
    (hQPrim : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out)
        (ansBudgetSum bPrim ansG_out)) X_R')
      (fun q => q matches .inr (.inl _)) c_map) :
    eqOnAnsAt (spec := G_out) ansG_out
      (simulateQ (simPrimAdv P.impl G_out) X_R')
      (simulateQ (P.simAdv G_out)
        (capQ (advCls ℓ Pt ιW) ![qOut, c_map] (advDflt ℓ Pt G_out) X_R)) := by
  let S_W := unifSpec + specAnsAt G_out ansG_out
  let ansB := ansBudgetSum (W₁ := sessPrimSpec ℓ Pt) (W₂ := G_out) bPrim ansG_out
  have hSimAdvEq : P.simAdv G_out = simPrimAdv P.impl G_out := by
    funext q; rcases q with u | (p | t) <;> rfl
  let simResAdv : QueryImpl (unifSpec + (sessPrimSpec ℓ Pt + G_out)) (OracleComp S_W) :=
    fun q => simulateQ (restrictAnsAt (spec := G_out) ansG_out) (simPrimAdv P.impl G_out q)
  have hCntFactor := fun ps (Z : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + G_out)) Bool) =>
    cntSim_restrictAnsAt_factor (W := sessPrimSpec ℓ Pt + G_out) ansB ps
      simResAdv (simPrimAdvResImplLocal P.impl hPrimShort)
      (fun _ => by simp [simResAdv, simPrimAdv, restrictAnsAt, simPrimAdvResImplLocal, simPrimAdvSubImpl])
      (simResAdv_eq_map_resImpl P.impl hPrimShort) Z
  have hEqSim := eqOnAnsAt_simPrimAdv_of_short P.impl hPrimShort hEqK
  have hSimAdv0 : ∀ (Z : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + G_out)) Bool) (s m : ℕ),
      IsQueryBoundP (simulateQ simResAdv Z) (fun q => q.isRight = true) m →
      ∀ z ∈ support ((simulateQ (cntSim (advCls ℓ Pt ιW 0) simResAdv) Z).run s), z.2 ≤ s + m := by
    intro Z
    induction Z using OracleComp.inductionOn with
    | pure _ => intro s m _ z hz; simp at hz; subst hz; omega
    | query_bind q mx ih =>
        intro s m hQBZ z hz
        rw [run_simulateQ_cntSim_query_bind, mem_support_bind_iff] at hz
        obtain ⟨r, hr, hz'⟩ := hz
        rcases q with u | (pq | wq)
        · have hL : simResAdv (.inl u) = (OracleSpec.query (spec := S_W) (.inl u) : OracleComp S_W _) := by
            simp [simResAdv, simPrimAdv, restrictAnsAt]
          simp only [simulateQ_bind, simulateQ_spec_query, hL] at hQBZ
          exact ih r s m (by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQBZ).2 r) z hz'
        · have hL : simResAdv (.inr (.inl pq)) = (liftM (P.impl pq) : OracleComp S_W _) :=
            simulateQ_restrictAnsAt_liftM_probComp ansG_out (P.impl pq)
          simp only [simulateQ_bind, simulateQ_spec_query, hL] at hQBZ
          rw [hL] at hr
          exact ih r s m (isQueryBoundP_bind_liftM_probComp_inv (P.impl pq) _ hQBZ r
            (mem_support_of_liftM_probComp _ r hr)) z hz'
        · have hL : simResAdv (.inr (.inr wq)) = Subtype.val <$> liftM (S_W.query (.inr wq)) := by
            simp [simResAdv, simPrimAdv, restrictAnsAt]
          simp only [simulateQ_bind, simulateQ_spec_query, hL, bind_map_left] at hQBZ
          obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQBZ
          have hmPos : 0 < m := hPos.resolve_left (by simp)
          rw [hL, support_map, Set.mem_image] at hr
          obtain ⟨a, _, rfl⟩ := hr
          have := ih a.1 (s + 1) (m - 1) (by simpa using rQB a) z hz'; omega
  have hSimBnd : ∀ j : Fin 2, SimBound X_R simResAdv (advCls ℓ Pt ιW j) (![qOut, c_map] j) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => Fin.elim0 k) i)
    · intro z hz
      have hQGameR : IsQueryBoundP (simulateQ simResAdv X_R) (fun q => q.isRight = true) qOut := by
        rw [← simulateQ_restrictAnsAt_simPrimAdv_eq]; unfold eqOnAnsAt at hEqSim; rw [← hEqSim]; exact hQGameSem
      simpa using hSimAdv0 X_R 0 qOut hQGameR z hz
    · intro z hz
      rw [hCntFactor, ← hEqK] at hz
      exact simBound_of_isQueryBoundP (simPrimAdvResImplLocal P.impl hPrimShort)
        (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> simp [advCls]) hQPrim) z hz
  have hCap := @simulateQ_capQ_eq_of_simBound _ _ _ S_W 2
    (advCls ℓ Pt ιW) (advDflt ℓ Pt G_out) simResAdv
    (fun | .inl _ => ⟨⟨0, Nat.zero_lt_succ _⟩⟩ | .inr gq => let ⟨a, ha⟩ := hNEOut gq; ⟨⟨a, ha⟩⟩)
    Bool X_R ![qOut, c_map] hSimBnd
  unfold eqOnAnsAt at hEqSim ⊢
  rw [hSimAdvEq, simulateQ_restrictAnsAt_simPrimAdv_eq P.impl ansG_out (capQ _ _ _ _)]
  change _ = simulateQ simResAdv (capQ _ _ _ _)
  rw [hCap, ← simulateQ_restrictAnsAt_simPrimAdv_eq P.impl ansG_out X_R, hEqSim]

/-- Strip `closeAdvSub`'s `capInrChal fuel` under `eqOnAnsAt ansW` from semantic
`IsQueryBoundP` on `simulateQ (restrictAnsAt ansW) (simulateQ (simPrimAdv s0Impl W_leaf) oa)`! -/
theorem eqOnAnsAt_simPrimAdv_capInrChal_of_isQueryBoundP {ι₀ ιW : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (s0Impl : QueryImpl S₀ ProbComp) {ansW : W_leaf.Domain → ℕ}
    {fuel : ℕ} {oa : OracleComp (unifSpec + (S₀ + W_leaf)) Bool}
    (hQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W_leaf) ansW)
        (simulateQ (simPrimAdv s0Impl W_leaf) oa))
      (fun q => q.isRight = true) fuel) :
    eqOnAnsAt (spec := W_leaf) ansW
      (simulateQ (simPrimAdv s0Impl W_leaf) (capInrChal fuel oa))
      (simulateQ (simPrimAdv s0Impl W_leaf) oa) := by
  let S_W := unifSpec + specAnsAt W_leaf ansW
  let capRes : ℕ → OracleComp S_W Bool → OracleComp S_W Bool := fun st Y =>
    OracleComp.construct (C := fun _ => ℕ → OracleComp S_W Bool) (fun b _ => pure b)
      (fun q _ rec k => match q with
        | .inl u => (OracleSpec.query (spec := S_W) (.inl u) : OracleComp S_W _) >>= fun r => rec r k
        | .inr wq => match k with
          | 0 => pure false
          | k' + 1 => (OracleSpec.query (spec := S_W) (.inr wq) : OracleComp S_W _) >>= fun a => rec a k') Y st
  have hComm : ∀ (st : ℕ) (X : OracleComp (unifSpec + (S₀ + W_leaf)) Bool),
      simulateQ (restrictAnsAt (spec := W_leaf) ansW) (simulateQ (simPrimAdv s0Impl W_leaf) (capInrChal st X)) =
      capRes st (simulateQ (restrictAnsAt (spec := W_leaf) ansW) (simulateQ (simPrimAdv s0Impl W_leaf) X)) := by
    intro st X
    induction X using OracleComp.inductionOn generalizing st with
    | pure _ => rfl
    | query_bind q _ ih =>
        rcases q with u | (pq | wq)
        · simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
            simPrimAdv, restrictAnsAt]
          exact bind_congr fun r => ih r st
        · simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
            simPrimAdv, simulateQ_restrictAnsAt_liftM_probComp]
          have hSub : ∀ {β : Type} (u : ProbComp β) (k : β → OracleComp S_W Bool),
              capRes st ((liftM u : OracleComp S_W β) >>= k) =
                (liftM u : OracleComp S_W β) >>= fun x => capRes st (k x) := by
            intro β u; rw [← liftComp_eq_liftM]
            induction u using OracleComp.inductionOn with
            | pure _ => intro _; simp [capRes]
            | query_bind _ _ ihu =>
                intro k; simp only [liftComp_bind, liftComp_query, bind_assoc]
                exact bind_congr fun r => ihu r k
          rw [hSub (s0Impl pq)]; exact bind_congr fun a => ih a st
        · cases st with
          | zero =>
              simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_pure, simulateQ_bind,
                simulateQ_spec_query, simPrimAdv, restrictAnsAt, bind_map_left]; rfl
          | succ st' =>
              simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_spec_query,
                simPrimAdv, restrictAnsAt, bind_map_left]
              exact bind_congr fun a => ih a.1 st'
  have hId : ∀ (st : ℕ) (Y : OracleComp S_W Bool),
      IsQueryBoundP Y (fun q => q.isRight = true) st → capRes st Y = Y := by
    intro st Y
    induction Y using OracleComp.inductionOn generalizing st with
    | pure _ => intro _; rfl
    | query_bind q _ ih =>
        intro hY; obtain ⟨hP, rN⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hY
        rcases q with u | wq
        · exact bind_congr fun r => ih r st (by simpa using rN r)
        · obtain ⟨st', rfl⟩ : ∃ st', st = st' + 1 := ⟨st - 1, by have := hP.resolve_left (by simp); omega⟩
          exact bind_congr fun a => ih a st' (by simpa using rN a)
  unfold eqOnAnsAt; rw [hComm fuel oa, hId fuel _ hQB]

/-- Strip `capQ` on `P.simCoin` using `IsQueryBoundP` on `simulateQ (restrictAnsAt ...) X_R'`. -/
theorem simPrimCoin_eq_capQ {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (P : SessPrimArgs ℓ Pt)
    (hPrimShort : ∀ pq a, a ∈ support (P.impl pq) →
      ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a)
    {c_map : ℕ}
    {X_R' X_R : OracleComp (unifSpec + sessPrimSpec ℓ Pt) Bool}
    (hEqK : eqOnAnsAt (spec := sessPrimSpec ℓ Pt) bPrim X_R' X_R)
    (hQPrim : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) bPrim) X_R')
      (fun q => q.isRight = true) c_map) :
    simulateQ (simPrimCoin P.impl) X_R' =
      simulateQ P.simCoin (capQ (coinCls ℓ Pt) ![c_map] (coinDflt ℓ Pt) X_R) := by
  let simCoinOC : QueryImpl (unifSpec + sessPrimSpec ℓ Pt) (OracleComp unifSpec) := simPrimCoin P.impl
  have hSimCoinEq : P.simCoin = simCoinOC := by funext q; rcases q with u | p <;> rfl
  have hCntFactor := fun ps (Z : OracleComp (unifSpec + sessPrimSpec ℓ Pt) Bool) =>
    cntSim_restrictAnsAt_factor (W := sessPrimSpec ℓ Pt) bPrim ps
      simCoinOC (simPrimCoinResImplLocal P.impl hPrimShort)
      (fun _ => by simp [simCoinOC, simPrimCoin, simPrimCoinResImplLocal])
      (fun pq => by
        dsimp only [simCoinOC, simPrimCoin, simPrimCoinResImplLocal]
        rw [Functor.map_map]; exact WeaklyLawfulMonadAttach.map_attach.symm) Z
  have hSimBnd : ∀ j : Fin 1, SimBound X_R simCoinOC (coinCls ℓ Pt j) (![c_map] j) := by
    intro j z hz
    rw [hCntFactor, ← hEqK] at hz
    refine Fin.cases ?_ (fun i => Fin.elim0 i) j z hz
    exact simBound_of_isQueryBoundP (simPrimCoinResImplLocal P.impl hPrimShort)
      (isQueryBoundP_of_iff (by rintro (_ | _) <;> simp [coinCls]) hQPrim)
  have hCap := @simulateQ_capQ_eq_of_simBound _ _ _ unifSpec 1
    (coinCls ℓ Pt) (coinDflt ℓ Pt) simCoinOC (fun _ => ⟨⟨0, Nat.zero_lt_succ _⟩⟩) Bool X_R ![c_map] hSimBnd
  rw [hSimCoinEq, hCap]
  exact eq_simPrimCoin_of_eqOnAnsAt P.impl hPrimShort hEqK

/-- Helper discharging `SessAdv2Spec.hQOutSem` in 1 line for any 2-stage reduction whose phase-level
game query counts satisfy `Q_init.qGame + qF * Q_pre.qGame + Q_res.qGame + qF * Q_post.qGame + Q_cd.qGame + Q_fin.qGame ≤ qOut`. -/
theorem sessAdv2Spec_hQOutSem_of_qGame_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {ansG_out : G_out.Domain → ℕ}
    {In : Type} [BitCodec In] {w qF qOut tInit tPre tRes tPost tCD tFin : ℕ}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp} {R : TwoStageRAMTransducer}
    {qPredIn : G_in.Domain → Prop} {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : In → ℕ → RAMSnapshot R.r → Prop} {InvFin : In → RAMSnapshot R.r → Prop}
    (htI : tInit ≤ R.tInit) (htPr : StageStepFuelLe G_in n_in w tPre R.tPre R.tPreK qPredIn)
    (htR : tRes ≤ R.tRes) (htPo : StageStepFuelLe G_in n_in w tPost R.tPost R.tPostK qPredIn)
    (htC : tCD ≤ R.tCD) (htF : tFin ≤ R.tFin)
    (hQG : Q_init.qGame + qF * Q_pre.qGame + Q_res.qGame +
      qF * Q_post.qGame + Q_cd.qGame + Q_fin.qGame ≤ qOut)
    (hPhases : ∀ x : In, (BitCodec.encode x).length ≤ 4096 →
      AdvPhaseHQ ℓ Pt G_out w bPrim ansG_out R.initP tInit Q_init (fun _ snap₀ => InvPre x qF snap₀)
        (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
      (∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r), InvPre x (fuel₁' + 1) snap →
        ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          AdvPhaseHQ ℓ Pt G_out w bPrim ansG_out R.handlePreP tPre Q_pre
            (TwoStagePrePost G_in ansG_in gq (InvPre x fuel₁') fun snap' =>
              AdvPhaseHQ ℓ Pt G_out w bPrim ansG_out R.resumeP tRes Q_res
                (fun respBits snap₁ => GameAnsOK G_in ansG_in gq respBits (InvPost x qF snap₁))
                snap' [])
            snap (BitCodec.encode gq)) ∧
      (∀ (fuel₂' : ℕ) (snap : RAMSnapshot R.r), InvPost x (fuel₂' + 1) snap →
        ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
          AdvPhaseHQ ℓ Pt G_out w bPrim ansG_out R.handlePostP tPost Q_post
            (fun outBits snap' => GameAnsOK G_in ansG_in gq outBits (InvPost x fuel₂' snap'))
            snap (BitCodec.encode gq)) ∧
      (∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r), InvPre x fuel₁ snap → ∀ b : Bool,
        AdvPhaseHQ ℓ Pt G_out w bPrim ansG_out R.chDoneP tCD Q_cd (fun _ snap' => InvFin x snap') snap [b]) ∧
      (∀ (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost x fuel₂ snap → InvFin x snap) ∧
      (∀ (snap : RAMSnapshot R.r), InvFin x snap → ∀ b : Bool,
        AdvPhaseHQ ℓ Pt G_out w bPrim ansG_out R.finishP tFin Q_fin (fun _ _ => True) snap [b])) :
    Adv2QOutSem ℓ Pt G_in G_out n_in ansG_out In w qF qOut primImpl R qPredIn bPrim := by
  intro hPrimShort A _ hFitA x dIn hx4 ws
  obtain ⟨⟨hHI, hQI⟩, hPr, hPo, hCD, hPF, hFn⟩ := hPhases x hx4
  obtain ⟨hEqK, hQBK⟩ := eval2Kernel_restrictAnsAt_congr R ws x htI htPr htR htPo htC htF
    hHI (fun f sn hI gq hqP hgq =>
      ramPhaseHaltsStepAt_mono (hPr f sn hI gq hqP hgq).1 le_rfl le_rfl le_rfl (fun _ hs => hs)
        (by rintro (_ | ⟨_ | _, _⟩) _ h <;> first | exact h | exact h.1))
    (fun f sn hI gq hqP hgq => (hPo f sn hI gq hqP hgq).1)
    (fun f sn hI b => (hCD f sn hI b).1) hPF (fun sn hI b => (hFn sn hI b).1) A A
    (allHonestQueriesWhere_of_allGameQueriesWhere _ hFitA) rfl
  have hQGame0 := isQueryBoundP_mono_nat
    (hQBK (fun q => isSplitGame q = true)
      Q_init.qGame Q_pre.qGame Q_res.qGame Q_post.qGame Q_cd.qGame Q_fin.qGame
      (by simp [isSplitGame]) (qbGame_of_split hQI)
      (fun f sn hI gq hqP hgq => qbGame_of_split (hPr f sn hI gq hqP hgq).2)
      (fun f sn hI gq hqP hgq p hp ⟨_, hTl⟩ => by
        have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts (hPr f sn hI gq hqP hgq).1 p hp
        rw [hTl] at hPostP; exact qbGame_of_split hPostP.2)
      (fun f sn hI gq hqP hgq => qbGame_of_split (hPo f sn hI gq hqP hgq).2)
      (fun f sn hI b => qbGame_of_split (hCD f sn hI b).2)
      (fun sn hI b => qbGame_of_split (hFn sn hI b).2)) hQG
  have hEqSim := eqOnAnsAt_simPrimAdv_of_short primImpl hPrimShort hEqK
  unfold eqOnAnsAt at hEqSim; rw [← hEqSim]
  exact isQueryBoundP_simPrimAdv_of_restrictAnsAt primImpl hPrimShort
    (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> simp [isSplitGame]) hQGame0)

/-- Recover `eqOnAnsAt ansG` directly from `eqOnHonest G ansG (fun _ _ => True)`. -/
theorem eqOnAnsAt_of_eqOnHonest_true {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {α : Type} {X Y : OracleComp (unifSpec + G) α}
    (h : eqOnHonest G ansG (fun _ _ => True) X Y) :
    eqOnAnsAt (spec := G) ansG X Y := by
  have hImp : ∀ q a, ShortAnsAt G ansG q a → True ∧ ShortAnsAt G ansG q a := fun _ _ hS => ⟨trivial, hS⟩
  unfold eqOnAnsAt; unfold eqOnHonest at h
  change simulateQ (restrictHonest (ShortAnsAt G ansG)) X = simulateQ (restrictHonest (ShortAnsAt G ansG)) Y
  rw [← simulateQ_mapSubImpl hImp X, ← simulateQ_mapSubImpl hImp Y, h]

section HopSimBridges

variable {ℓ : ℕ} {Pt : Type}
  [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

section AdvHopSim

variable {ιA ιG ιW ιOut : Type}
  {Prim_amb : OracleSpec.{0, 0} ιA} {G_in : OracleSpec.{0, 0} ιG}
  {G_out : OracleSpec.{0, 0} ιW} {spec_out : OracleSpec.{0, 0} ιOut}
  [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
  [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {bAmb : Prim_amb.Domain → ℕ}
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP}
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [OracleRangeCodec G_in] in
private theorem eqOnAnsAt_simPrimAdv_ambEval2Shared_eq_ambEval2 {ιT : Type} {T : OracleSpec.{0, 0} ιT}
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp} {ambImpl : QueryImpl Prim_amb ProbComp}
    (hSem : SessAmbAdvSem AE primImpl ambImpl) {nAns_in : ℕ} {outIn In : Type}
    [BitCodec outIn] [BitCodec In] {r_A w slotWords qF : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn Unit r_A w slotWords initP0 j.val}
    {R' : TwoStageRAMTransducer} {hr' : R'.r ≤ 256}
    {ws : TwoStageWireSpec G_in (sessPrimSpec ℓ Pt + G_out) (sessPrimSpec ℓ Pt + G_out) T In Unit
      Unit Unit Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode}
    {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : ℕ → RAMSnapshot R'.r → Prop} {InvFin : RAMSnapshot R'.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub
      R' hr' ws outInLen toIn inMode .unitAIn qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (hSubQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ansG_in)
        (simulateQ (simPrimAdv ambImpl G_in) (sub.comp ()))) (fun q => q.isRight = true) qF)
    (x_out : outIn) :
    eqOnAnsAt (spec := G_out) ansG_out
      (simulateQ (simPrimAdv ambImpl G_out)
        (ambEval2Shared AE.liftComp R' w RAMMacros.none ws sub.comp (toIn x_out) qF))
      (simulateQ (simPrimAdv ambImpl G_out)
        (ambEval2 AE.liftComp R' w RAMMacros.none ws sub.comp (toIn x_out) qF qF)) := by
  let S_W := unifSpec + specAnsAt G_out ansG_out
  let S_in := unifSpec + specAnsAt G_in ansG_in
  let simResOut : QueryImpl (unifSpec + (Prim_amb + G_out)) (OracleComp S_W) :=
    fun q => simulateQ (restrictAnsAt (spec := G_out) ansG_out) (simPrimAdv ambImpl G_out q)
  let simResIn : QueryImpl (unifSpec + (Prim_amb + G_in)) (OracleComp S_in) :=
    fun q => simulateQ (restrictAnsAt (spec := G_in) ansG_in) (simPrimAdv ambImpl G_in q)
  have hPhaseSupp : ∀ {α : Type} (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + G_out)) α) (p : α),
      p ∈ support (simulateQ simResOut (AE.liftComp G_out X)) →
        p ∈ support (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out)
          (ansBudgetSum bPrim ansG_out)) X) := fun X p hp => by
    rw [simulateQ_restrictAnsAt_factor (W := Prim_amb + G_out) (ansBudgetSum bAmb ansG_out)
      simResOut (simPrimAdvResImplLocal ambImpl hSem.ambShort)
      (fun _ => by simp [simResOut, simPrimAdv, restrictAnsAt, simPrimAdvResImplLocal, simPrimAdvSubImpl])
      (simResAdv_eq_map_resImpl ambImpl hSem.ambShort)] at hp
    exact S.hLiftSupp.1 X (support_simulateQ_subset _ _ hp)
  let S_dom := unifSpec + (Prim_amb + G_in)
  let PassStep {St : Type} (run : OracleComp S_dom Bool → St → OracleComp (unifSpec + (Prim_amb + G_out)) Bool) : Prop :=
    (∀ u mx st, simulateQ simResOut (run ((OracleSpec.query (spec := S_dom) (.inl u) : OracleComp S_dom _) >>= mx) st) =
      simResOut (.inl u) >>= fun r => simulateQ simResOut (run (mx r) st)) ∧
    (∀ pa mx st, simulateQ simResOut (run ((OracleSpec.query (spec := S_dom) (.inr (.inl pa)) : OracleComp S_dom _) >>= mx) st) =
      (liftM (ambImpl pa) : OracleComp S_W _) >>= fun a => simulateQ simResOut (run (mx a) st))
  have hLoopEq : ∀ {St : Type}
      (runL runR : OracleComp S_dom Bool → St → OracleComp (unifSpec + (Prim_amb + G_out)) Bool)
      (Inv : ℕ → St → Prop),
      (∀ b st q_r, Inv q_r st → simulateQ simResOut (runL (pure b) st) = simulateQ simResOut (runR (pure b) st)) →
      PassStep runL → PassStep runR →
      (∀ gq mx st q_r, Inv q_r st → 0 < q_r → qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        (∀ a, ShortAnsAt G_in ansG_in gq a →
          AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn (mx a) ∧
          IsQueryBoundP (simulateQ simResIn (mx a)) (fun q => q.isRight = true) (q_r - 1)) →
        (∀ a, ShortAnsAt G_in ansG_in gq a → ∀ st', Inv (q_r - 1) st' →
          simulateQ simResOut (runL (mx a) st') = simulateQ simResOut (runR (mx a) st')) →
        simulateQ simResOut (runL ((OracleSpec.query (spec := S_dom) (.inr (.inr gq)) : OracleComp S_dom _) >>= mx) st) =
          simulateQ simResOut (runR ((OracleSpec.query (spec := S_dom) (.inr (.inr gq)) : OracleComp S_dom _) >>= mx) st)) →
      ∀ (oa : OracleComp S_dom Bool) (q_r : ℕ) (st : St),
        AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa →
        IsQueryBoundP (simulateQ simResIn oa) (fun q => q.isRight = true) q_r → Inv q_r st →
        simulateQ simResOut (runL oa st) = simulateQ simResOut (runR oa st) := by
    intro St runL runR Inv hP hPL hPR hG oa
    induction oa using OracleComp.inductionOn with
    | pure b => intro q_r st _ _ hI; exact hP b st q_r hI
    | query_bind q mx ih =>
        intro q_r st hSh hQB hI
        rcases q with u | (pa | gq)
        · have hInU : simResIn (.inl u) = (OracleSpec.query (spec := S_in) (.inl u) : OracleComp S_in _) := by
            simp [simResIn, simPrimAdv, restrictAnsAt]
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, hInU] at hQB; rw [hPL.1, hPR.1]
          exact bind_congr fun r => ih r q_r st (hSh r)
            (by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQB).2 r) hI
        · have hInPa : simResIn (.inr (.inl pa)) = (liftM (ambImpl pa) : OracleComp S_in _) :=
            simulateQ_restrictAnsAt_liftM_probComp ansG_in (ambImpl pa)
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          simp only [simulateQ_bind, simulateQ_spec_query, hInPa] at hQB; rw [hPL.2, hPR.2]
          refine bind_congr_of_forall_mem_support _ fun a ha => ?_
          have haS := mem_support_of_liftM_probComp (ambImpl pa) a ha
          exact ih a q_r st (hSh a (hSem.ambShort pa a haS))
            (isQueryBoundP_bind_liftM_probComp_inv (ambImpl pa) _ hQB a haS) hI
        · have hInGQ : simResIn (.inr (.inr gq)) = Subtype.val <$> liftM (S_in.query (.inr gq)) := by
            simp [simResIn, simPrimAdv, restrictAnsAt]
          simp only [simulateQ_bind, simulateQ_spec_query, hInGQ, bind_map_left] at hQB
          obtain ⟨hPos, rQB⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
          simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
          exact hG gq mx st q_r hI (hPos.resolve_left (by simp)) hSh.1 hSh.2.1
            (fun a hA => ⟨hSh.2.2 a hA, by simpa using rQB ⟨a, hA⟩⟩)
            (fun a hA st' hI' => ih a (q_r - 1) st' (hSh.2.2 a hA) (by simpa using rQB ⟨a, hA⟩) hI')
  have hOutPa := fun pa => simulateQ_restrictAnsAt_liftM_probComp ansG_out (ambImpl pa)
  let loopPost := ambHandleLoop (G_out := G_out) AE.liftComp w RAMMacros.none R'.handlePostP
    (stepFuel w R'.tPost R'.tPostK ws.game) ws.game ws.cAOut
  let postC := ambPostCont (G_out := G_out) AE.liftComp R' w RAMMacros.none ws
  have hPassPost : ∀ {St : Type} (fF : St → ℕ) (fS : St → RAMSnapshot R'.r),
      PassStep (fun o st => loopPost o (fF st) (fS st) >>= postC) := fun _ _ =>
    ⟨fun _ _ _ => by simp only [loopPost, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind, simulateQ_spec_query],
     fun pa _ _ => by simp only [loopPost, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind, simulateQ_spec_query,
       show simResOut (.inr (.inl pa)) = liftM (ambImpl pa) from hOutPa pa]; rfl⟩
  have hPostFuelEq : ∀ oa q_rem f₁ f₂ snap, q_rem ≤ f₁ → f₁ ≤ f₂ →
      AllGameQueriesShortWhere Prim_amb G_in bAmb ansG_in n_in qPredIn oa →
      IsQueryBoundP (simulateQ simResIn oa) (fun q => q.isRight = true) q_rem → InvPost f₂ snap →
      simulateQ simResOut (loopPost oa f₁ snap >>= postC) =
      simulateQ simResOut (loopPost oa f₂ snap >>= postC) := fun oa q_rem f₁ f₂ snap hq1 h12 hSh hQB hIP =>
    hLoopEq (St := ℕ × ℕ × RAMSnapshot R'.r)
      (fun o st => loopPost o st.1 st.2.2 >>= postC) (fun o st => loopPost o st.2.1 st.2.2 >>= postC)
      (fun qr st => qr ≤ st.1 ∧ st.1 ≤ st.2.1 ∧ InvPost st.2.1 st.2.2)
      (fun _ _ _ _ => by simp only [loopPost, ambHandleLoop, OracleComp.construct_pure, pure_bind])
      (hPassPost (St := ℕ × ℕ × RAMSnapshot R'.r) Prod.fst (fun s => s.2.2))
      (hPassPost (St := ℕ × ℕ × RAMSnapshot R'.r) (fun s => s.2.1) (fun s => s.2.2))
      (fun gq _ ⟨a₁, a₂, sn⟩ _ ⟨h1, h2, hIPo⟩ hq0 hqP hgq _ hRec => by
        dsimp only at h1 h2 hIPo
        obtain ⟨a₁', rfl⟩ : ∃ k, a₁ = k + 1 := ⟨a₁ - 1, by omega⟩
        obtain ⟨a₂', rfl⟩ : ∃ k, a₂ = k + 1 := ⟨a₂ - 1, by omega⟩
        obtain ⟨hHP, _, _⟩ := S.hPost a₂' sn hIPo gq hqP hgq
        simp only [loopPost, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
        refine bind_congr_of_forall_mem_support _ fun p hp => ?_
        obtain ⟨hLen, hSig, hI'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHP p (hPhaseSupp _ p hp)
        simpa only [loopPost, ambHandleLoop, simulateQ_bind] using
          hRec _ (shortAnsAt_of_pair_encode_append hLen hSig) (a₁', a₂', p.2) ⟨by dsimp only; omega, by dsimp only; omega, hI'⟩)
      oa q_rem (f₁, f₂, snap) hSh hQB ⟨hq1, h12, hIP⟩
  unfold eqOnAnsAt; rw [simulateQ_restrictAnsAt_simPrimAdv_eq, simulateQ_restrictAnsAt_simPrimAdv_eq]
  dsimp only [ambEval2Shared, ambEval2]; rw [simulateQ_bind, simulateQ_bind]
  obtain ⟨hHI, _, _⟩ := S.hInit x_out
  refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
  obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (hPhaseSupp _ p₀ hp₀)
  let stg1Sh := ambStage1LoopShared (G_out := G_out) AE.liftComp w RAMMacros.none R'.handlePreP
    (stepFuel w R'.tPre R'.tPreK ws.game) R'.chDoneP R'.tCD ws.game ws.cCh ws.cAOut
  let stg1 := ambStage1Loop (G_out := G_out) AE.liftComp w RAMMacros.none R'.handlePreP
    (stepFuel w R'.tPre R'.tPreK ws.game) R'.chDoneP R'.tCD ws.game ws.cCh ws.cAOut
  let stg2C := ambStage2Cont (G_out := G_out) AE.liftComp R' w RAMMacros.none ws
  exact hLoopEq (St := ℕ × RAMSnapshot R'.r)
    (fun o st => stg1Sh o st.1 st.2 >>= fun fr => stg2C fr.1 fr.2)
    (fun o st => stg1 o st.1 st.2 >>= stg2C qF)
    (fun qr st => qr ≤ st.1 ∧ st.1 ≤ qF ∧ InvPre st.1 st.2)
    (fun _ _ _ _ => by simp only [stg1Sh, stg1, ambStage1LoopShared, ambStage1Loop, OracleComp.construct_pure, bind_assoc, pure_bind, stg2C, ambStage2Cont])
    ⟨fun _ _ _ => by simp only [stg1Sh, ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind, simulateQ_spec_query],
     fun pa _ _ => by simp only [stg1Sh, ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind, simulateQ_spec_query,
       show simResOut (.inr (.inl pa)) = liftM (ambImpl pa) from hOutPa pa]; rfl⟩
    ⟨fun _ _ _ => by simp only [stg1, ambStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind, simulateQ_spec_query],
     fun pa _ _ => by simp only [stg1, ambStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind, simulateQ_spec_query,
       show simResOut (.inr (.inl pa)) = liftM (ambImpl pa) from hOutPa pa]; rfl⟩
    (fun gq _ ⟨f₁, sn⟩ qr ⟨hq1, hfQ, hIPre⟩ hq0 hqP hgq hNext hRec => by
      dsimp only at hq1 hfQ hIPre
      obtain ⟨f₁', rfl⟩ : ∃ k, f₁ = k + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨hHPre, _, _⟩ := S.hPre f₁' sn hIPre gq hqP hgq
      simp only [stg1Sh, stg1, ambStage1LoopShared, ambStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
      refine bind_congr_of_forall_mem_support _ fun p hp => ?_
      have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p (hPhaseSupp _ p hp)
      rcases p with ⟨_ | ⟨_ | _, tl⟩, sn'⟩
      · obtain ⟨hLen, hSig, hI'⟩ := hPostP
        simpa only [stg1Sh, stg1, ambStage1LoopShared, ambStage1Loop, simulateQ_bind] using
          hRec _ (shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)) (f₁', sn') ⟨by omega, by omega, hI'⟩
      · obtain ⟨hLen, hSig, hI'⟩ := hPostP
        simpa only [stg1Sh, stg1, ambStage1LoopShared, ambStage1Loop, simulateQ_bind] using
          hRec _ (shortAnsAt_of_pair_encode_append hLen hSig) (f₁', sn') ⟨by omega, by omega, hI'⟩
      · obtain ⟨hHRes, _, _⟩ := hPostP
        simp only [simulateQ_pure, pure_bind, stg2C, ambStage2Cont, simulateQ_bind]
        refine bind_congr_of_forall_mem_support _ fun pr hpr => ?_
        obtain ⟨hLen, hSig, hIP₁⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr (hPhaseSupp _ pr hpr)
        have hShA := shortAnsAt_of_pair_encode_append hLen hSig
        simpa only [loopPost, postC, simulateQ_bind] using
          hPostFuelEq _ (qr - 1) f₁' qF pr.2 (by omega) (by omega) (hNext _ hShA).1 (hNext _ hShA).2 hIP₁)
    (sub.comp (ws.cAIn.decodeOut p₀.1)) qF (qF, p₀.2) (sub.hShort _)
    (by have hU : ws.cAIn.decodeOut p₀.1 = () := rfl; rw [hU, ← simulateQ_restrictAnsAt_simPrimAdv_eq]; exact hSubQB)
    ⟨le_rfl, le_rfl, hInv₀⟩

variable [∀ t, Inhabited (G_out t)] {P : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl Prim_amb ProbComp}

omit [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)] in
private theorem simPrimAdv_hop_close {qOut c_map : ℕ}
    (hPrimShort : ∀ pq a, a ∈ support (P.impl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a)
    (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {comp_out : OracleComp (unifSpec + (Prim_amb + G_out)) Bool}
    {X_R' X_R X_cl : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + G_out)) Bool}
    (hStepEq : simulateQ (simPrimAdv ambImpl G_out) comp_out = simulateQ (simPrimAdv P.impl G_out) X_R')
    (hEqK : eqOnAnsAt (spec := sessPrimSpec ℓ Pt + G_out) (ansBudgetSum bPrim ansG_out) X_R' X_R)
    (hEqK_cl : eqOnAnsAt (spec := sessPrimSpec ℓ Pt + G_out) (ansBudgetSum bPrim ansG_out) X_R' X_cl)
    (hQGameCl : IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
      (simulateQ (simPrimAdv P.impl G_out) X_cl)) (fun q => q.isRight = true) qOut)
    (hQPrim0 : IsQueryBoundP (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + G_out)
      (ansBudgetSum bPrim ansG_out)) X_R') (fun q => isSplitPrim q = true) c_map) :
    eqOnAnsAt (spec := G_out) ansG_out (simulateQ (simPrimAdv ambImpl G_out) comp_out)
      (simulateQ (P.simAdv G_out) (capQ (advCls ℓ Pt ιW) ![qOut, c_map] (advDflt ℓ Pt G_out) X_R)) ∧
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
      (simulateQ (simPrimAdv ambImpl G_out) comp_out)) (fun q => q.isRight = true) qOut := by
  have hEqSimCl := eqOnAnsAt_simPrimAdv_of_short P.impl hPrimShort hEqK_cl
  unfold eqOnAnsAt at hEqSimCl
  have hQGameSem : IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
      (simulateQ (simPrimAdv P.impl G_out) X_R')) (fun q => q.isRight = true) qOut := by
    rw [hEqSimCl]; exact hQGameCl
  rw [hStepEq]
  exact ⟨simPrimAdv_eqOnAnsAt_capQ P hPrimShort hNEOut hEqK hQGameSem
    (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> simp [isSplitPrim]) hQPrim0), hQGameSem⟩

/-- **1-Stage `step1AdvSub` Semantic `capQ`-Stripping Hop Bridge (`step1_sim_eqOnAnsAt_runAdv`):**
relates `simulateQ (simPrimAdv ambImpl G_out) ((step1AdvSub S).comp x_out)` directly to
`runAdv P G_out (gameOf G_in) dIn dA w qF qOut c_map R A_map (toIn x_out)` under `eqOnAnsAt ansG_out`,
from `eqOnHonest G_in ansG_in ansPredIn` + `restrictAnsAt`-semantic `IsQueryBoundP` on the child
adversary, AND propagates `restrictAnsAt`-semantic `IsQueryBoundP ... qOut` to the next hop! -/
theorem step1_sim_eqOnAnsAt_runAdv
    (hSem : SessAmbAdvSem AE P.impl ambImpl) (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec In] [BitCodec aIn] {dIn : In} {dA : aIn}
    {r_A w slotWords qF qOut c_map tInit tStep tFin : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    (hSubCallers : sub.numCallers + 3 < immCapC)
    {R : OracleRAMTransducer} {hr' : (tighten1 R tInit tStep tFin).r ≤ 256}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {Q_init Q_step Q_fin : PhaseQSpec}
    {Inv : ℕ → RAMSnapshot (tighten1 R tInit tStep tFin).r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub
      (tighten1 R tInit tStep tFin) hr' (advWire ℓ Pt G_out (gameOf G_in) dIn dA)
      outInLen toIn inMode paMode qF Q_init Q_step Q_fin Inv)
    (hStepPred : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv (fuel + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + G_out) w R.handleP tStep Q_step.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            GameAnsOK G_in ansG_in gq outBits
              (ansPredIn gq ((gameOf G_in).decR gq outBits) ∧ Inv fuel snap'))
          snap (BitCodec.encode gq))
    (htI : tInit ≤ R.tInit) (htS : StageStepFuelLe G_in n_in w tStep R.tStep R.tStepK qPredIn)
    (htF : tFin ≤ R.tFin)
    (hQP : Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map)
    (hQOutSem : Adv1QOutSem ℓ Pt G_in G_out n_in ansG_out In aIn dA w qF qOut P.impl R qPredIn bPrim)
    {A_map : aIn → OracleComp (unifSpec + G_in) Bool}
    (hSubQB : ∀ a : aIn, IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ansG_in)
      (simulateQ (simPrimAdv ambImpl G_in) (sub.comp a))) (fun q => q.isRight = true) qF)
    (hEqSub : ∀ a : aIn, eqOnHonest G_in ansG_in ansPredIn
      (simulateQ (simPrimAdv ambImpl G_in) (sub.comp a)) (A_map a))
    (x_out : outIn) (hIn4096 : (BitCodec.encode (toIn x_out)).length ≤ 4096) :
    let comp_out := (step1AdvSub j G_geom sub hSubCallers (tighten1 R tInit tStep tFin) hr'
      (advWire ℓ Pt G_out (gameOf G_in) dIn dA) outInLen toIn inMode paMode qF
      Q_init Q_step Q_fin S).comp x_out
    eqOnAnsAt (spec := G_out) ansG_out (simulateQ (simPrimAdv ambImpl G_out) comp_out)
      (runAdv P G_out (gameOf G_in) dIn dA w qF qOut c_map R A_map (toIn x_out)) ∧
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
      (simulateQ (simPrimAdv ambImpl G_out) comp_out)) (fun q => q.isRight = true) qOut := by
  intro comp_out
  let ws := advWire ℓ Pt G_out (gameOf G_in) dIn dA
  let oa_sim := fun a => simulateQ (simPrimAdv ambImpl G_in) (sub.comp a)
  let A_cl := fun a => clampGameAdv qF n_in qPredIn (oa_sim a)
  have hFitSub := fun a =>
    allHonestQueriesWhere_of_allGameQueriesShortWhere ambImpl hSem.ambShort ansPredIn (sub.hShort a)
  have hEqCl := fun a => eqOnHonest_clampGameAdv
    (isQueryBoundP_restrictHonest_of_restrictAnsAt ansPredIn (hSubQB a)) (hFitSub a)
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out
  have hInit0 := ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h) (fun _ _ h => h.2)
  have hFin0 := fun fuel snap hInv b => (S.hFin fuel snap hInv b).1
  obtain ⟨hEqK, hQBK⟩ := eval1Kernel_restrictAnsAt_congr R ws (toIn x_out) htI htS htF
    hInit0 hStepPred hFin0 oa_sim A_map hFitSub hEqSub
  obtain ⟨hEqK_cl, _⟩ := eval1Kernel_restrictAnsAt_congr R ws (toIn x_out) htI htS htF
    hInit0 hStepPred hFin0 oa_sim A_cl hFitSub hEqCl
  have hQPrim0 := isQueryBoundP_mono_nat
    (hQBK (fun q => isSplitPrim q = true) Q_init.qPrim Q_step.qPrim Q_fin.qPrim (by simp [isSplitPrim])
      (qbPrim_of_split hQI)
      (fun fuel snap hInv gq hqP hgq => qbPrim_of_split
        (by simpa [StagePhaseQBound, tighten1, stepFuel] using (S.hStep fuel snap hInv gq hqP hgq).2.2))
      (fun fuel snap hInv b => qbPrim_of_split (S.hFin fuel snap hInv b).2.2)) hQP
  unfold runAdv OracleRAMTransducer.eval; dsimp only [advWire]; rw [simulateQ_unifBridge_eq]
  exact simPrimAdv_hop_close hSem.primShort hNEOut
    (hSem.sim_ambEval1 _ w RAMMacros.none ws sub.comp (toIn x_out) qF) hEqK hEqK_cl
    (hQOutSem hSem.primShort A_cl (fun a => clampGameAdv_isQueryBoundP qF n_in qPredIn (oa_sim a))
      (fun a => clampGameAdv_allGameQueriesWhere qF n_in qPredIn (oa_sim a)) (toIn x_out) dIn hIn4096) hQPrim0

section Step2Sim

variable (hSem : SessAmbAdvSem AE P.impl ambImpl) {nAns_in : ℕ}
  (hNEOut : ShortAnsNonemptyAt G_out ansG_out)
  {outIn In : Type} [BitCodec outIn] [BitCodec In] {dIn : In}
  {r_A w slotWords qF qOut c_map tInit tPre tRes tPost tCD tFin : ℕ}
  {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {j : Fin 8} {G_geom : BankGeom w slotWords}
  {sub : AdvSubWhere AE ansG_in n_in qPredIn Unit r_A w slotWords initP0 j.val}
  (hSubCallers : sub.numCallers + 6 < immCapC)
  {R : TwoStageRAMTransducer} {hr' : (tighten2 R tInit tPre tRes tPost tCD tFin).r ≤ 256}
  {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode}
  {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
  {InvPre InvPost : ℕ → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop}
  {InvFin : RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop}
  (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub
    (tighten2 R tInit tPre tRes tPost tCD tFin) hr' (advWire2 ℓ Pt G_out (gameOf G_in) dIn ())
    outInLen toIn inMode .unitAIn qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin
    InvPre InvPost InvFin)
  (htI : tInit ≤ R.tInit) (htPr : StageStepFuelLe G_in n_in w tPre R.tPre R.tPreK qPredIn)
  (htR : tRes ≤ R.tRes) (htPo : StageStepFuelLe G_in n_in w tPost R.tPost R.tPostK qPredIn)
  (htC : tCD ≤ R.tCD) (htF : tFin ≤ R.tFin)
  (hQP : Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
    Q_cd.qPrim + Q_fin.qPrim ≤ c_map)
  (hQOutSem : Adv2QOutSem ℓ Pt G_in G_out n_in ansG_out In w qF qOut P.impl R qPredIn bPrim)
  {A_map : Unit → OracleComp (unifSpec + G_in) Bool}
  (hSubQB : IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_in) ansG_in)
    (simulateQ (simPrimAdv ambImpl G_in) (sub.comp ()))) (fun q => q.isRight = true) qF)
  (hEqSub : eqOnAnsAt (spec := G_in) ansG_in
    (simulateQ (simPrimAdv ambImpl G_in) (sub.comp ())) (A_map ()))
  (x_out : outIn) (hIn4096 : (BitCodec.encode (toIn x_out)).length ≤ 4096)

include hSem hNEOut htI htPr htR htPo htC htF hQP hQOutSem hSubQB hEqSub hIn4096

/-- **2-Stage `step2AdvSub` Semantic `capQ`-Stripping Hop Bridge (`step2_sim_eqOnAnsAt_runAdv2`).** -/
theorem step2_sim_eqOnAnsAt_runAdv2 :
    let comp_out := (step2AdvSub j G_geom sub hSubCallers (tighten2 R tInit tPre tRes tPost tCD tFin) hr'
      (advWire2 ℓ Pt G_out (gameOf G_in) dIn ()) outInLen toIn inMode .unitAIn qF qF
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S).comp x_out
    eqOnAnsAt (spec := G_out) ansG_out (simulateQ (simPrimAdv ambImpl G_out) comp_out)
      (runAdv2 P G_out (gameOf G_in) dIn () w qF qOut c_map R A_map (toIn x_out)) ∧
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
      (simulateQ (simPrimAdv ambImpl G_out) comp_out)) (fun q => q.isRight = true) qOut := by
  intro comp_out
  let ws := advWire2 ℓ Pt G_out (gameOf G_in) dIn ()
  let oa_sim := fun a => simulateQ (simPrimAdv ambImpl G_in) (sub.comp a)
  let A_cl : Unit → OracleComp (unifSpec + G_in) Bool := fun () => clampGameAdv qF n_in qPredIn (oa_sim ())
  have hFitSub :=
    allHonestQueriesWhere_of_allGameQueriesShortWhere ambImpl hSem.ambShort (fun _ _ => True) (sub.hShort ())
  have hEqCl : eqOnAnsAt (spec := G_in) ansG_in (oa_sim ()) (A_cl ()) :=
    eqOnAnsAt_of_eqOnHonest_true (eqOnHonest_clampGameAdv
      (isQueryBoundP_restrictHonest_of_restrictAnsAt (fun _ _ => True) hSubQB) hFitSub)
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out
  have hInit0 := ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h) (fun _ _ h => h.2)
  have hRunCongr := fun (B : Unit → OracleComp (unifSpec + G_in) Bool)
      (hEqB : eqOnAnsAt (spec := G_in) ansG_in (oa_sim ()) (B ())) =>
    eval2Kernel_restrictAnsAt_congr R ws (toIn x_out) htI htPr htR htPo htC htF
      hInit0 (fun f sn hI gq hqP hgq =>
        ramPhaseHaltsStepAt_mono (S.hPre f sn hI gq hqP hgq).1 (by simp [tighten2, stepFuel])
          le_rfl le_rfl (fun _ h => h) fun outB _ hO => by
            rcases outB with _ | ⟨_ | _, _⟩ <;> first | exact hO | exact hO.1)
      (fun f sn hI gq hqP hgq => (S.hPost f sn hI gq hqP hgq).1)
      (fun f sn hI b => (S.hCD f sn hI b).1) S.hPostFin (fun sn hI b => (S.hFin sn hI b).1)
      oa_sim B hFitSub hEqB
  obtain ⟨hEqK, hQBK⟩ := hRunCongr A_map hEqSub
  obtain ⟨hEqK_cl, _⟩ := hRunCongr A_cl hEqCl
  have hQPrim0 := isQueryBoundP_mono_nat
    (hQBK (fun q => isSplitPrim q = true)
      Q_init.qPrim Q_pre.qPrim Q_res.qPrim Q_post.qPrim Q_cd.qPrim Q_fin.qPrim
      (by simp [isSplitPrim]) (qbPrim_of_split hQI)
      (fun f sn hI gq hqP hgq => qbPrim_of_split
        (by simpa [StagePhaseQBound, tighten2, stepFuel] using (S.hPre f sn hI gq hqP hgq).2.2))
      (fun f sn hI gq hqP hgq p hp ⟨_, hTl⟩ => by
        have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts
          (ramPhaseHaltsStepAt_mono (S.hPre f sn hI gq hqP hgq).1
            (by simp [tighten2, stepFuel]) le_rfl le_rfl (fun _ h => h) (fun _ _ h => h)) p hp
        rw [hTl] at hPostP; exact qbPrim_of_split hPostP.2.2)
      (fun f sn hI gq hqP hgq => qbPrim_of_split
        (by simpa [StagePhaseQBound, tighten2, stepFuel] using (S.hPost f sn hI gq hqP hgq).2.2))
      (fun f sn hI b => qbPrim_of_split (S.hCD f sn hI b).2.2)
      (fun sn hI b => qbPrim_of_split (S.hFin sn hI b).2.2)) hQP
  unfold runAdv2 TwoStageRAMTransducer.eval1 TwoStageRAMTransducer.eval2
  change eqOnAnsAt (spec := G_out) ansG_out _
    (simulateQ (P.simAdv G_out) (capQ _ _ _
      (do let r ← simulateQ (unifBridge _).toQueryImpl (R.eval1Kernel w RAMMacros.none ws A_map (toIn x_out) qF)
          simulateQ (unifBridge _).toQueryImpl (R.eval2Kernel w RAMMacros.none ws r.2 () qF)))) ∧ _
  rw [eval12_unifBridge_eq R w qF ws A_map (toIn x_out)]
  exact simPrimAdv_hop_close hSem.primShort hNEOut
    (hSem.sim_ambEval2 _ w RAMMacros.none ws sub.comp (toIn x_out) qF qF) hEqK hEqK_cl
    (hQOutSem hSem.primShort A_cl (clampGameAdv_isQueryBoundP qF n_in qPredIn (oa_sim ()))
      (clampGameAdv_allGameQueriesWhere qF n_in qPredIn (oa_sim ())) (toIn x_out) dIn hIn4096) hQPrim0

/-- **Shared-Fuel 2-Stage `step2AdvSubShared` `eqOnAnsAt` Hop Bridge (`step2Shared_sim_eqOnAnsAt_runAdv2`).** -/
theorem step2Shared_sim_eqOnAnsAt_runAdv2 :
    let comp_out := (step2AdvSubShared j G_geom sub hSubCallers (tighten2 R tInit tPre tRes tPost tCD tFin) hr'
      (advWire2 ℓ Pt G_out (gameOf G_in) dIn ()) outInLen toIn inMode .unitAIn qF
      Q_init Q_pre Q_res Q_post Q_cd Q_fin S).comp x_out
    eqOnAnsAt (spec := G_out) ansG_out (simulateQ (simPrimAdv ambImpl G_out) comp_out)
      (runAdv2 P G_out (gameOf G_in) dIn () w qF qOut c_map R A_map (toIn x_out)) ∧
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
      (simulateQ (simPrimAdv ambImpl G_out) comp_out)) (fun q => q.isRight = true) qOut := by
  intro comp_out
  obtain ⟨hEqUnsh, hQBUnsh⟩ := step2_sim_eqOnAnsAt_runAdv2 hSem hNEOut hSubCallers S
    htI htPr htR htPo htC htF hQP hQOutSem hSubQB hEqSub x_out hIn4096
  have hSharedEq := eqOnAnsAt_simPrimAdv_ambEval2Shared_eq_ambEval2 hSem S hSubQB x_out
  refine ⟨hSharedEq.trans hEqUnsh, ?_⟩
  unfold eqOnAnsAt at hSharedEq
  change IsQueryBoundP (simulateQ (restrictAnsAt (spec := G_out) ansG_out)
    (simulateQ (simPrimAdv ambImpl G_out)
      (ambEval2Shared AE.liftComp (tighten2 R tInit tPre tRes tPost tCD tFin) w RAMMacros.none
        (advWire2 ℓ Pt G_out (gameOf G_in) dIn ()) sub.comp (toIn x_out) qF))) _ _
  rw [hSharedEq]; exact hQBUnsh

end Step2Sim

end AdvHopSim

section CoinHopSim

variable {ι₀ ιG : Type} {S₀ : OracleSpec.{0, 0} ι₀} {G_in : OracleSpec.{0, 0} ιG}
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)] [OracleRangeCodec G_in]
  {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
  {CE : CoinTopEnv (sessPrimSpec ℓ Pt) bPrim S₀ bS₀}
  {P : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl S₀ ProbComp}
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {Ctx In : Type} [BitCodec In] {dIn : In} {r_A w slotWords qF c_map : ℕ}
  {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {j : Fin 8} {G_geom : BankGeom w slotWords}
  {sub : ∀ o : Ctx,
    AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val}
  {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}

/-- **1-Stage `ambCoinEval1` Exact `=` Hop Bridge (`coin1_sim_eq_runCoin`).** -/
theorem coin1_sim_eq_runCoin (hSem : SessCoinTopSem CE P.impl ambImpl)
    {ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop}
    {tInit tStep tFin : ℕ} {R : OracleRAMTransducer} {hr' : (tighten1 R tInit tStep tFin).r ≤ 256}
    {Q_init Q_step Q_fin : CoinPhaseQSpec}
    {Inv : Ctx → ℕ → RAMSnapshot (tighten1 R tInit tStep tFin).r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom
      (tighten1 R tInit tStep tFin) hr' (coinWire ℓ Pt (gameOf G_in) dIn ())
      toIn inMode qF Q_init Q_step Q_fin Inv)
    (hStepPred : ∀ (o : Ctx) (fuel : ℕ) (snap : RAMSnapshot R.r), Inv o (fuel + 1) snap →
      ∀ gq : G_in.Domain, qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R.handleP tStep Q_step.qPrim
          (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            GameAnsOK G_in ansG_in gq outBits
              (ansPredIn gq ((gameOf G_in).decR gq outBits) ∧ Inv o fuel snap'))
          snap (BitCodec.encode gq))
    (htI : tInit ≤ R.tInit) (htS : StageStepFuelLe G_in n_in w tStep R.tStep R.tStepK qPredIn)
    (htF : tFin ≤ R.tFin)
    (hQP : Q_init.qPrim + qF * Q_step.qPrim + Q_fin.qPrim ≤ c_map)
    (o : Ctx) {A_map : Unit → OracleComp (unifSpec + G_in) Bool}
    (hEqSub : eqOnHonest G_in ansG_in ansPredIn
      (simulateQ (simPrimAdv ambImpl G_in) ((sub o).comp ())) (A_map ()))
    (rc : BitVec 256 × BitVec 256) :
    simulateQ (simPrimCoin ambImpl)
      (ambCoinEval1 CE.liftCoin (tighten1 R tInit tStep tFin) w RAMMacros.none
        (coinWire ℓ Pt (gameOf G_in) dIn ()) (sub o).comp (toIn o rc) qF) =
    runCoin P (gameOf G_in) dIn () w qF c_map R A_map (toIn o rc) := by
  let ws := coinWire ℓ Pt (gameOf G_in) dIn ()
  let oa_sim := fun a => simulateQ (simPrimAdv ambImpl G_in) ((sub o).comp a)
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc
  obtain ⟨hEqK, hQBK⟩ := eval1Kernel_restrictAnsAt_congr R ws (toIn o rc) htI htS htF
    hHI (hStepPred o)
    (fun fuel snap hInv b => by rw [S.hAOutEnc b]; exact (S.hFin o fuel snap hInv b).1)
    oa_sim A_map
    (fun a => allHonestQueriesWhere_of_allGameQueriesShortWhere ambImpl hSem.ambSem.ambShort
      ansPredIn ((sub o).hShort a))
    (fun () => hEqSub)
  have hQPrim0 := isQueryBoundP_mono_nat
    (hQBK (fun q => q.isRight = true) Q_init.qPrim Q_step.qPrim Q_fin.qPrim (by simp)
      (isQueryBoundP_of_coinQWithin hQI)
      (fun f sn hI gq hqP hgq => isQueryBoundP_of_coinQWithin (S.hStep o f sn hI gq hgq hqP).2.2)
      (fun f sn hI b => by rw [S.hAOutEnc b]; exact isQueryBoundP_of_coinQWithin (S.hFin o f sn hI b).2.2)) hQP
  rw [hSem.sim_ambCoinEval1]; unfold runCoin OracleRAMTransducer.eval
  dsimp only [coinWire]; rw [simulateQ_unifBridge_eq]
  exact simPrimCoin_eq_capQ P hSem.ambSem.primShort hEqK hQPrim0

/-- **2-Stage `ambCoinEval2` Exact `=` Hop Bridge (`coin2_sim_eq_runCoin2`).** -/
theorem coin2_sim_eq_runCoin2 (hSem : SessCoinTopSem CE P.impl ambImpl) {nAns_in : ℕ}
    {tInit tPre tRes tPost tCD tFin : ℕ} {R : TwoStageRAMTransducer}
    {hr' : (tighten2 R tInit tPre tRes tPost tCD tFin).r ≤ 256}
    {Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec}
    {InvPre InvPost : Ctx → ℕ → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop}
    {InvFin : Ctx → RAMSnapshot (tighten2 R tInit tPre tRes tPost tCD tFin).r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in nAns_in j
      G_geom (tighten2 R tInit tPre tRes tPost tCD tFin) hr' (coinWire2 ℓ Pt (gameOf G_in) dIn ())
      toIn inMode qF qF Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (htI : tInit ≤ R.tInit) (htPr : StageStepFuelLe G_in n_in w tPre R.tPre R.tPreK qPredIn)
    (htR : tRes ≤ R.tRes) (htPo : StageStepFuelLe G_in n_in w tPost R.tPost R.tPostK qPredIn)
    (htC : tCD ≤ R.tCD) (htF : tFin ≤ R.tFin)
    (hQP : Q_init.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_post.qPrim +
      Q_cd.qPrim + Q_fin.qPrim ≤ c_map)
    (o : Ctx) {A_map : Unit → OracleComp (unifSpec + G_in) Bool}
    (hEqSub : eqOnAnsAt (spec := G_in) ansG_in
      (simulateQ (simPrimAdv ambImpl G_in) ((sub o).comp ())) (A_map ()))
    (rc : BitVec 256 × BitVec 256) :
    simulateQ (simPrimCoin ambImpl)
      (ambCoinEval2 CE.liftCoin (tighten2 R tInit tPre tRes tPost tCD tFin) w RAMMacros.none
        (coinWire2 ℓ Pt (gameOf G_in) dIn ()) (sub o).comp (toIn o rc) qF qF) =
    runCoin2 P (gameOf G_in) dIn () w qF c_map R A_map (toIn o rc) := by
  let ws := coinWire2 ℓ Pt (gameOf G_in) dIn ()
  let oa_sim := fun a => simulateQ (simPrimAdv ambImpl G_in) ((sub o).comp a)
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc
  obtain ⟨hEqK, hQBK⟩ := eval2Kernel_restrictAnsAt_congr R ws (toIn o rc) htI htPr htR htPo htC htF
    hHI (fun f sn hI gq hqP hgq =>
      ramPhaseHaltsStepAt_mono (S.hPre o f sn hI gq hgq hqP).1 (by simp [tighten2, stepFuel])
        le_rfl le_rfl (fun _ h => h) fun outB _ hO => by
          rcases outB with _ | ⟨_ | _, _⟩
          · exact hO
          · exact hO
          · rw [S.hIn2Enc]; exact hO.1)
    (fun f sn hI gq hqP hgq => (S.hPost o f sn hI gq hgq hqP).1)
    (fun f sn hI b => by rw [S.hAOutEnc b]; exact (S.hCD o f sn hI b).1)
    (S.hPostFin o)
    (fun sn hI b => by rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]; exact (S.hFin o sn hI b).1)
    oa_sim A_map
    (allHonestQueriesWhere_of_allGameQueriesShortWhere ambImpl hSem.ambSem.ambShort
      (fun _ _ => True) ((sub o).hShort ())) hEqSub
  have hQPrim0 := isQueryBoundP_mono_nat
    (hQBK (fun q => q.isRight = true)
      Q_init.qPrim Q_pre.qPrim Q_res.qPrim Q_post.qPrim Q_cd.qPrim Q_fin.qPrim
      (by simp) (isQueryBoundP_of_coinQWithin hQI)
      (fun f sn hI gq hqP hgq => isQueryBoundP_of_coinQWithin (S.hPre o f sn hI gq hgq hqP).2.2)
      (fun f sn hI gq hqP hgq p hp ⟨_, hTl⟩ => by
        have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts (S.hPre o f sn hI gq hgq hqP).1 p hp
        rw [hTl] at hPostP; rw [S.hIn2Enc]; exact isQueryBoundP_of_coinQWithin hPostP.2.2)
      (fun f sn hI gq hqP hgq => isQueryBoundP_of_coinQWithin (S.hPost o f sn hI gq hgq hqP).2.2)
      (fun f sn hI b => by rw [S.hAOutEnc b]; exact isQueryBoundP_of_coinQWithin (S.hCD o f sn hI b).2.2)
      (fun sn hI b => by rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]; exact isQueryBoundP_of_coinQWithin (S.hFin o sn hI b).2.2)) hQP
  rw [hSem.sim_ambCoinEval2]; unfold runCoin2 TwoStageRAMTransducer.eval1 TwoStageRAMTransducer.eval2
  change _ = simulateQ P.simCoin (capQ _ _ _
    (do let r ← simulateQ (unifBridge _).toQueryImpl (R.eval1Kernel w RAMMacros.none ws A_map (toIn o rc) qF)
        simulateQ (unifBridge _).toQueryImpl (R.eval2Kernel w RAMMacros.none ws r.2 () qF)))
  rw [eval12_unifBridge_eq R w qF ws A_map (toIn o rc)]
  exact simPrimCoin_eq_capQ P hSem.ambSem.primShort hEqK hQPrim0

end CoinHopSim
end HopSimBridges

end ConvertersAndCapStrip

/-! ## §4. Unconditional `Step1Spec` & `eqOnHonest` Bridge for `refuseCorrB0Transducer` -/

section RefuseCorrB0Stage

section RefuseNarrowHelpers

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem ramCanonQueriesWhere_mono
    {r w maxTime : ℕ} {q₁ q₂ : ℕ → List Bool → Prop} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    (hImp : ∀ rawLen bs, q₁ rawLen bs → q₂ rawLen bs) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere spec w q₁ p maxTime ansB fuel c →
      ramCanonQueriesWhere spec w q₂ p maxTime ansB fuel c
  | 0, _, _ => trivial
  | _ + 1, c, ⟨hHere, hNext⟩ =>
      ⟨by rcases hp : p[c.pc]? with _ | ins
          · trivial
          · rw [hp] at hHere; cases ins with
            | query _ _ _ _ => exact fun hT => hImp _ _ (hHere hT)
            | _ => trivial,
       fun st hst => by
         cases st with
         | next _ => exact ramCanonQueriesWhere_mono hImp (hNext _ hst)
         | _ => trivial⟩

private def narrowAnsImpl {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q) :
    QueryImpl (unifSpec + specAnsAt spec b₂) (OracleComp (unifSpec + specAnsAt spec b₁)) :=
  mapSubImpl (P₁ := ShortAnsAt spec b₁) (P₂ := ShortAnsAt spec b₂)
    fun q _ h => le_trans h (Nat.add_le_add_left (hb q) _)

private theorem simulateQ_narrowAnsImpl {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q) {α : Type}
    (X : OracleComp (unifSpec + spec) α) :
    simulateQ (narrowAnsImpl hb) (simulateQ (restrictAnsAt (spec := spec) b₂) X) =
      simulateQ (restrictAnsAt (spec := spec) b₁) X :=
  simulateQ_mapSubImpl (P₁ := ShortAnsAt spec b₁) (P₂ := ShortAnsAt spec b₂) _ X

private theorem eqOnHonest_mono_ans {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q)
    {honestW : (q : spec.Domain) → spec.Range q → Prop} {α : Type}
    {X Y : OracleComp (unifSpec + spec) α} (h : eqOnHonest spec b₂ honestW X Y) :
    eqOnHonest spec b₁ honestW X Y := by
  have hImp : ∀ q a, (honestW q a ∧ ShortAnsAt spec b₁ q a) → (honestW q a ∧ ShortAnsAt spec b₂ q a) :=
    fun q _ ⟨h1, h2⟩ => ⟨h1, le_trans h2 (Nat.add_le_add_left (hb q) _)⟩
  unfold eqOnHonest at h ⊢
  rw [← simulateQ_mapSubImpl hImp X, ← simulateQ_mapSubImpl hImp Y, h]

private theorem supportAnsAt_mono_budget_local {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q)
    {α : Type} (X : OracleComp (unifSpec + spec) α) :
    supportAnsAt b₁ X ⊆ supportAnsAt b₂ X := by
  unfold supportAnsAt; rw [← simulateQ_narrowAnsImpl hb X]; exact support_simulateQ_subset _ _

private theorem ramCanonQueriesWhere_antitone_local {r w maxTime : ℕ}
    {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r} {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere spec w qBufOK p maxTime b₂ fuel c →
      ramCanonQueriesWhere spec w qBufOK p maxTime b₁ fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hCur, hStep⟩ =>
      ⟨hCur, fun st hst => by
        have hC := hStep st (supportAnsAt_mono_budget_local hb _ hst)
        cases st with
        | next c' => exact ramCanonQueriesWhere_antitone_local hb fuel c' hC
        | _ => trivial⟩

private theorem ramPhaseHaltsStepAt_antitone_local {r w T Q S : ℕ} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hb : ∀ q, b₁ q ≤ b₂ q)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt spec w p T Q S b₂ memOK post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S b₁ memOK post snap bs := by
  let rec go : ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt spec w p T Q S b₂ memOK post fuel c →
      ramRunHaltsAt spec w p T Q S b₁ memOK post fuel c
    | 0, _, hc => hc
    | fuel + 1, c, ⟨h1, h2, h3, h4, h5, hStep⟩ =>
        ⟨h1, h2, h3, h4, h5, fun st hst => by
          have hC := hStep st (supportAnsAt_mono_budget_local hb _ hst)
          cases st with | next c' => exact go fuel c' hC | _ => exact hC⟩
  obtain ⟨c₀, hL, hRun⟩ := h; exact ⟨c₀, hL, go T c₀ hRun⟩

private theorem ramRunHaltsAt_strengthen_of_support {r w maxTime Q S : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post₁ post₂ : List Bool → RAMSnapshot r → Prop} :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt spec w p maxTime Q S ansB memOK post₁ fuel c →
      (∀ out c', some (out, c') ∈ supportAnsAt ansB (ramRunWithin w RAMMacros.none p maxTime fuel c) →
        post₂ out ⟨c'.data, c'.touched⟩) →
      ramRunHaltsAt spec w p maxTime Q S ansB memOK (fun out σ => post₁ out σ ∧ post₂ out σ) fuel c
  | 0, _, h, _ => h
  | fuel + 1, c, ⟨h1, h2, h3, h4, h5, hStep⟩, hSupp =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hC := hStep st hst
        cases st with
        | fault => exact hC
        | halt out c' =>
            refine ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2, hSupp out c' ?_⟩
            unfold supportAnsAt at hst ⊢
            change some (out, c') ∈ support (simulateQ (restrictAnsAt (spec := spec) ansB)
              (ramStepWithin w RAMMacros.none maxTime p c >>= _))
            rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨.halt out c', hst, by simp⟩
        | next c' =>
            refine ramRunHaltsAt_strengthen_of_support fuel c' hC fun out c'' ho => hSupp out c'' ?_
            unfold supportAnsAt at hst ho ⊢
            change some (out, c'') ∈ support (simulateQ (restrictAnsAt (spec := spec) ansB)
              (ramStepWithin w RAMMacros.none maxTime p c >>= _))
            rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨.next c', hst, ho⟩⟩

end RefuseNarrowHelpers

section RefuseTheorems

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {ιA ιOut : Type} {Prim_amb : OracleSpec.{0, 0} ιA} {spec_out : OracleSpec.{0, 0} ιOut}
  [BitCodec Prim_amb.Domain] [BitCodec (Σ q : Prim_amb.Domain, Prim_amb.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {bAmb : Prim_amb.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
  {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {r_A slotWords : ℕ}
  {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}

/-- Per-query answer-budget `Step1Spec` for `refuseCorrB0Transducer M` at any `ansSess`
satisfying `1 ≤ ansSess gq ≤ M.nAns`. -/
theorem refuseCorrB0_step1Spec_at
    (AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (hLiftSupp : AmbEnvLiftSupp AE) (hLawPt : LawfulBitCodec Pt)
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (j : Fin 8) (M : RefuseParams) (ansSess : (SessG ℓ).Domain → ℕ)
    (hAnsPos : ∀ gq, 1 ≤ ansSess gq) (hAnsLe : ∀ gq, ansSess gq ≤ M.nAns)
    (G_geom : BankGeom M.w slotWords) (hB : M.BoundsOK (bankSz M.w))
    (sub : AdvSubWhere AE ansSess M.n (fun _ => True) Unit r_A M.w slotWords initP0 j.val)
    (hSlotN : wordsFor M.w M.n ≤ slotWords)
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 m₁ r₁ → (∀ a, IsSavedMemBelow M.w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂)
    (hSubAInLen : sub.aInLen = 0) (hQFit : Fits M.w M.q) (hQSm : M.q < immCapC)
    (hTStepBank : M.stepBudget ≤ bankSz M.w) (hwTStep : M.w * M.stepBudget < 2 ^ M.w) :
    Step1Spec AE ansSess M.n ansSess M.n M.nAns (fun _ => True) j G_geom sub
      (refuseCorrB0Transducer M) (by dsimp [refuseCorrB0Transducer, rRefuse]; decide)
      (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()) 0 id (.constBits []) .unitAIn M.q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (LoopInv M (bankSz M.w)) := by
  have hw64 : 64 ≤ M.w := G_geom.hw_lo
  have hPow64 : 2 ^ 64 ≤ 2 ^ M.w := Nat.pow_le_pow_right (by decide) hw64
  have hFitN : Fits M.w M.n := by have := hB.bits_fit; unfold Fits; omega
  have hFitTot : Fits M.w (M.n + M.nAns + 1) := by have := hB.bits_fit; unfold Fits; omega
  have hBufOut : wordsFor M.w (M.n + M.nAns) ≤ bankSz M.w := by
    have h1 := wordsFor_mono M.w (show M.n + M.nAns ≤ 1 + M.n + M.nAns by omega)
    have h2 : wordsFor M.w (1 + M.n + M.nAns) ≤ M.memTop := by
      unfold RefuseParams.memTop RefuseParams.arenaBase RefuseParams.transBase
        RefuseParams.scratchCBase RefuseParams.outBufBase; omega
    exact le_trans h1 (le_trans h2 hB.mem_le)
  have h16Bank : 16 ≤ bankSz M.w := by
    unfold bankSz; have : 2 ^ 60 ≤ 2 ^ (M.w - 4) := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hw16 : M.w * 16 < 2 ^ M.w := by have := G_geom.hw_hi; omega
  have hNarrow : ∀ q : (sessPrimSpec ℓ Pt + SessG ℓ).Domain,
      ansBudgetSum bPrim ansSess q ≤ ansBudgetSum bPrim (fun _ => M.nAns) q := by
    rintro (_ | gq); exact le_rfl; exact hAnsLe gq
  let mkS := fun {r} (P : RAMProgram r) (hP : P.length < 2 ^ 64) =>
    lt_of_le_of_lt (advQuerySitesAux_length_le 0 P) (lt_of_lt_of_le hP hPow64)
  exact
    { hLiftSupp := hLiftSupp, hLawPrim := lawful_sessPrimDomain ℓ Pt hLawPt
      hLawOut := lawful_sessG_domain ℓ, hAOutEnc := fun _ => rfl, hAOutDef := rfl
      hOutDec := fun _ => rfl, hGameEnc := fun _ => rfl, hSlotIn := hSlotN, hFitIn := hFitN
      hSlotOut := hSlotN, hAnsOutLe := fun q _ _ => hAnsLe q, hFitTotOut := hFitTot, hBufOut := hBufOut
      hInFits := ⟨Nat.two_pow_pos M.w, by rw [packBits_nil]; simp; exact le_trans (by decide : 1 ≤ 4) G_geom.bank_ge_four⟩
      hInSmall := ⟨by unfold immCapC; decide, by rw [packBits_nil]; simp; exact lt_of_lt_of_le (by decide : 0 < 4) G_geom.bank_ge_four⟩
      hInSpec := fun () _ _ _ => rfl, hInitP0Pres := hInitP0Pres, hPassAFits := trivial
      hSubAInLen := hSubAInLen
      hSitesInit := mkS _ (by dsimp [refuseCorrB0Transducer]; decide)
      hSitesHandle := mkS _ (by dsimp [refuseCorrB0Transducer]; rw [handleProg_length]; decide)
      hSitesFin := mkS _ (by dsimp [refuseCorrB0Transducer]; decide)
      hTInitBank := h16Bank, hwTInit := hw16, hTStepBank := hTStepBank, hwTStep := hwTStep
      hTFinBank := h16Bank, hwTFin := hw16, hQFuelFit := hQFit, hQFuelSmall := hQSm
      hInit := fun () => by
        have hHI := ramPhaseHaltsStepAt_antitone_local hNarrow
          (initProg_haltsStep (Prim := sessPrimSpec ℓ Pt) (ℓ := ℓ) M hB hNEPrim)
        obtain ⟨sn₀, hEv₀⟩ := initProg_eval_pure (Prim := sessPrimSpec ℓ Pt) (ℓ := ℓ) M hB
        refine ⟨ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h)
          (by rintro _ _ ⟨rfl, hL⟩; exact ⟨rfl, hL⟩),
          fun c₀ hL => ramCanonQueriesWhere_antitone_local hNarrow _ c₀ (initProg_canonQueries M c₀ hL), ?_⟩
        unfold StagePhaseQBound; dsimp only [refuseCorrB0Transducer, advWire, nativeWire]
        rw [hEv₀, simulateQ_pure]; trivial
      hStep := fun fuel snap hInv gq _ hgq => by
        have hSF : stepFuel M.w (refuseCorrB0Transducer M).tStep (refuseCorrB0Transducer M).tStepK
            (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()).game gq = M.stepBudget := by
          simp [refuseCorrB0Transducer, stepFuel]
        rw [hSF]; dsimp only [refuseCorrB0Transducer, advWire, gameOf, nativeGameCodec, nativeGameCodecR]
        obtain ⟨hHS_u, hEvS_u⟩ := handleProg_haltsStep_and_eval (Prim := sessPrimSpec ℓ Pt)
          (bPrim := bPrim) M hB hNEPrim snap hInv gq hgq
        obtain ⟨c₀, hLoad, hRun_n⟩ := ramPhaseHaltsStepAt_antitone_local hNarrow hHS_u
        have hRun_str := ramRunHaltsAt_strengthen_of_support
            (post₂ := fun outBits _ => outBits.length ≤ ansSess gq) M.stepBudget c₀ hRun_n
            fun out c' ho => by
          have ho' : some (out, c') ∈ supportAnsAt (ansBudgetSum bPrim ansSess)
              (ramExec (spec := sessPrimSpec ℓ Pt + SessG ℓ) M.w (handleProg M) M.stepBudget c₀) := by
            rwa [← ramRunWithin_eq_ramExec M.w (handleProg M) M.stepBudget M.stepBudget c₀ (Nat.le_add_left _ _)]
          by_cases hRef : shouldRefuseCorr (snap.data.regs regEpA) (snap.data.regs regEpB) gq = true
          · obtain ⟨_, hExec, _, _, _, _, _, _⟩ :=
              handleProg_refuse_exec (spec := sessPrimSpec ℓ Pt + SessG ℓ) (maxTime := M.stepBudget)
                M hB snap hInv gq hgq hRef c₀ hLoad (by unfold RefuseParams.stepBudget; omega)
            rw [hExec] at ho'
            simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff,
              Option.some.injEq, Prod.mk.injEq] at ho'
            rw [ho'.1]; exact hAnsPos gq
          · obtain ⟨f_end, hSim_u, _⟩ :=
              handleProg_pass_exec (bPrim := bPrim) M hB snap hInv gq hgq (Bool.eq_false_iff.2 hRef) c₀ hLoad
            have hSim_n := congrArg (simulateQ (narrowAnsImpl hNarrow)) hSim_u
            rw [simulateQ_narrowAnsImpl hNarrow] at hSim_n
            simp only [simulateQ_bind, simulateQ_spec_query, narrowAnsImpl, mapSubImpl,
              bind_map_left, simulateQ_pure] at hSim_n
            rw [supportAnsAt, hSim_n, mem_support_bind_iff] at ho'
            obtain ⟨sub₁, _, hoSub⟩ := ho'
            rw [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hoSub
            rw [hoSub.1]
            have hSh : (BitCodec.encode (⟨.inr gq, sub₁.1⟩ :
                Σ q : (sessPrimSpec ℓ Pt + SessG ℓ).Domain, (sessPrimSpec ℓ Pt + SessG ℓ).Range q)).length ≤
                (BitCodec.encode (.inr gq : (sessPrimSpec ℓ Pt + SessG ℓ).Domain)).length + ansSess gq := by
              simpa [ShortAnsAt, ansBudgetSum] using sub₁.2
            have hDom : (BitCodec.encode (.inr gq : (sessPrimSpec ℓ Pt + SessG ℓ).Domain)).length =
                1 + (BitCodec.encode gq).length := by change (true :: BitCodec.encode gq).length = _; simp; omega
            rw [encode_prim_sessG_inr (Prim := sessPrimSpec ℓ Pt) gq sub₁.1, hDom] at hSh
            simp only [List.length_cons, List.length_append] at hSh; omega
        have hHS : RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SessG ℓ) M.w (handleProg M)
            M.stepBudget 1 (bankSz M.w) (ansBudgetSum bPrim ansSess) (fun s => ∀ a ∈ s, a < bankSz M.w)
            (fun outBits σ => GameAnsOK (SessG ℓ) ansSess gq outBits (LoopInv M (bankSz M.w) fuel σ))
            snap (BitCodec.encode gq) :=
          ramPhaseHaltsStepAt_mono ⟨c₀, hLoad, hRun_str⟩ le_rfl le_rfl le_rfl (fun _ h => h)
            (fun _ _ ⟨⟨_, hEnc, hLp⟩, hLen⟩ => ⟨hLen, hEnc, hLp⟩)
        have hCS := handleProg_canonQueries (Prim := sessPrimSpec ℓ Pt) (bPrim := bPrim) M hB snap hInv gq hgq
        refine ⟨hHS,
          fun cInit hLd => ramCanonQueriesWhere_mono (fun rawLen bs ⟨hRL, gq', hBs⟩ => by
            rw [hBs]; exact ⟨by omega, gq', trivial, rfl⟩)
            (ramCanonQueriesWhere_antitone_local hNarrow _ cInit (hCS cInit hLd)), ?_⟩
        unfold StagePhaseQBound
        rcases hEvS_u with ⟨_, hPure⟩ | ⟨_, hQry⟩
        · have hPure' := congrArg (simulateQ (narrowAnsImpl hNarrow)) hPure
          rw [simulateQ_narrowAnsImpl hNarrow, simulateQ_pure] at hPure'; rw [hPure']; trivial
        · have hQry' := congrArg (simulateQ (narrowAnsImpl hNarrow)) hQry
          rw [simulateQ_narrowAnsImpl hNarrow] at hQry'
          simp only [simulateQ_bind, simulateQ_spec_query, narrowAnsImpl, mapSubImpl,
            bind_map_left, simulateQ_pure] at hQry'
          rw [hQry']; exact ⟨le_rfl, fun _ => trivial⟩
      hFin := fun fuel snap hInv b => by
        have hHF := ramPhaseHaltsStepAt_antitone_local hNarrow
          (finProg_haltsStep (Prim := sessPrimSpec ℓ Pt) (ℓ := ℓ) M hB hNEPrim snap hInv b)
        obtain ⟨_, hEv₁⟩ := finProg_eval_pure (Prim := sessPrimSpec ℓ Pt) (ℓ := ℓ) M hB snap hInv b
        refine ⟨ramPhaseHaltsStepAt_mono hHF le_rfl le_rfl le_rfl (fun _ h => h) (fun _ _ _ => trivial),
          fun c₀ hL => ramCanonQueriesWhere_antitone_local hNarrow _ c₀ (finProg_canonQueries M snap _ c₀ hL), ?_⟩
        unfold StagePhaseQBound; dsimp only [refuseCorrB0Transducer, advWire, nativeWire]
        change SplitQWithin M.w bPrim ansSess 512
          (simulateQ (restrictAnsAt _) (evalRAMPhase M.w RAMMacros.none (finProg M) 16 snap [b])) 0 0 0
        rw [hEv₁, simulateQ_pure]; trivial }

/-- Unconditional `Step1Spec` for `refuseCorrB0Transducer M` (`Q_init = Q_fin = ⟨0, 0, 512, 0⟩`,
`Q_step = ⟨0, 1, 512, 0⟩`). -/
theorem refuseCorrB0_step1Spec [Inhabited Pt]
    (AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP)
    (hLiftSupp : AmbEnvLiftSupp AE) (hLawPt : LawfulBitCodec Pt)
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (j : Fin 8) (M : RefuseParams) (G_geom : BankGeom M.w slotWords) (hB : M.BoundsOK (bankSz M.w))
    (sub : AdvSubWhere AE (fun _ => M.nAns) M.n (fun _ => True) Unit r_A M.w slotWords initP0 j.val)
    (hSlotN : wordsFor M.w M.n ≤ slotWords)
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 m₁ r₁ → (∀ a, IsSavedMemBelow M.w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂)
    (hSubAInLen : sub.aInLen = 0) (hQFit : Fits M.w M.q) (hQSm : M.q < immCapC)
    (hTStepBank : M.stepBudget ≤ bankSz M.w) (hwTStep : M.w * M.stepBudget < 2 ^ M.w) :
    Step1Spec AE (fun _ => M.nAns) M.n (fun _ => M.nAns) M.n M.nAns (fun _ => True) j G_geom sub
      (refuseCorrB0Transducer M) (by dsimp [refuseCorrB0Transducer, rRefuse]; decide)
      (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()) 0 id (.constBits []) .unitAIn M.q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ (LoopInv M (bankSz M.w)) :=
  refuseCorrB0_step1Spec_at AE hLiftSupp hLawPt hNEPrim j M (fun _ => M.nAns)
    (fun _ => hB.nAns_pos) (fun _ => le_rfl) G_geom hB sub hSlotN hInitP0Pres hSubAInLen
    hQFit hQSm hTStepBank hwTStep

private theorem simulateQ_simPrimAdv_liftSessToPrim {ιP : Type} {Prim : OracleSpec.{0, 0} ιP}
    {ℓ' : ℕ} (primImpl : QueryImpl Prim ProbComp) {α : Type}
    (X : OracleComp (unifSpec + SessG ℓ') α) :
    simulateQ (simPrimAdv primImpl (SessG ℓ')) (simulateQ (liftSessToPrim Prim ℓ') X) = X := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q _ ih => rcases q with u | gq <;> simp [liftSessToPrim, simPrimAdv, ih]

section RefuseSim

variable [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {AE : AmbEnv (sessPrimSpec ℓ Pt) bPrim Prim_amb bAmb spec_out ansOut mode clsP}
  {P : SessPrimArgs ℓ Pt} {ambImpl : QueryImpl Prim_amb ProbComp}

omit [Inhabited Pt] in
/-- Per-query answer-budget `eqOnHonest` hop bridge for `refuseCorrB0Transducer M`. -/
theorem refuseCorrB0_sim_eqOnHonest_at
    (hSem : SessAmbAdvSem AE P.impl ambImpl) {j : Fin 8} (M : RefuseParams)
    (ansSess : (SessG ℓ).Domain → ℕ) (hAnsLe : ∀ gq, ansSess gq ≤ M.nAns)
    {G_geom : BankGeom M.w slotWords} (hB : M.BoundsOK (bankSz M.w))
    {sub : AdvSubWhere AE ansSess M.n (fun _ => True) Unit r_A M.w slotWords initP0 j.val}
    (hSubCallers : sub.numCallers + 3 < immCapC) {hrRef : (refuseCorrB0Transducer M).r ≤ 256}
    (S_ref : Step1Spec AE ansSess M.n ansSess M.n M.nAns (fun _ => True) j
      G_geom sub (refuseCorrB0Transducer M) hrRef
      (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()) 0 id
      (.constBits []) .unitAIn M.q ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩
      (LoopInv M (bankSz M.w)))
    {A_map : OracleComp (unifSpec + SessG ℓ) Bool}
    (hQB : MakesAtMostQueries A_map M.q) (hFit : AllGameQueriesFit M.n A_map)
    (hEqSub : eqOnAnsAt (spec := SessG ℓ) ansSess
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) (sub.comp ())) A_map) :
    let comp_ref := (step1AdvSub j G_geom sub hSubCallers (refuseCorrB0Transducer M) hrRef
      (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()) 0 id (.constBits []) .unitAIn M.q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ S_ref).comp ()
    eqOnHonest (SessG ℓ) ansSess (SessHonestAns M.ctCap M.w)
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref) (refuseCorrB0 A_map) ∧
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessG ℓ) ansSess)
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref)) (fun q => q.isRight = true) M.q := by
  intro comp_ref
  let Tr := refuseCorrB0Transducer M
  let ws := advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()
  let oa_sim := simulateQ (simPrimAdv ambImpl (SessG ℓ)) (sub.comp ())
  obtain ⟨hHI, _, hQI⟩ := S_ref.hInit ()
  obtain ⟨hEqK, hQBK⟩ := eval1Kernel_restrictAnsAt_congr (qPredIn := fun _ => True)
    (ansPredIn := fun _ _ => True) (tInit := Tr.tInit) (tStep := Tr.tStep) (tFin := Tr.tFin)
    Tr ws () le_rfl (fun _ _ _ => by simp [Tr, refuseCorrB0Transducer, stepFuel]) le_rfl
    (ramPhaseHaltsStepAt_mono hHI le_rfl le_rfl le_rfl (fun _ h => h) (fun _ _ h => h.2))
    (fun fuel snap hInv gq hqP hgq =>
      ramPhaseHaltsStepAt_mono (S_ref.hStep fuel snap hInv gq hqP hgq).1
        (by simp [Tr, refuseCorrB0Transducer, stepFuel]) le_rfl le_rfl
        (fun _ h => h) (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, trivial, h3⟩))
    (fun fuel snap hInv b => (S_ref.hFin fuel snap hInv b).1) (fun _ => oa_sim) (fun _ => A_map)
    (fun () => allHonestQueriesWhere_of_allGameQueriesShortWhere ambImpl hSem.ambShort
      (fun _ _ => True) (sub.hShort ()))
    (fun () => eqOnHonest_of_eqOnAnsAt (fun _ _ => True) hEqSub)
  have hStep1Eq : simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref =
      simulateQ (simPrimAdv P.impl (SessG ℓ)) (Tr.evalKernel M.w RAMMacros.none ws (fun _ => oa_sim) () M.q) :=
    hSem.sim_ambEval1 Tr M.w RAMMacros.none ws sub.comp () M.q
  have hQBSem : IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessG ℓ) ansSess)
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref)) (fun q => q.isRight = true) M.q := by
    have hRaw := hQBK (fun q => isSplitGame q = true) 0 1 0 (by simp [isSplitGame])
      (qbGame_of_split hQI)
      (fun f sn hI gq hqP hgq => qbGame_of_split
        (by simpa [StagePhaseQBound, Tr, refuseCorrB0Transducer, stepFuel] using (S_ref.hStep f sn hI gq hqP hgq).2.2))
      (fun f sn hI b => qbGame_of_split (S_ref.hFin f sn hI b).2.2)
    rw [hStep1Eq]
    exact isQueryBoundP_simPrimAdv_of_restrictAnsAt P.impl hSem.primShort
      (isQueryBoundP_mono_nat (isQueryBoundP_of_iff (by rintro (_ | (_ | _)) <;> simp [isSplitGame]) hRaw) (by omega))
  have hNarrow : ∀ q : (sessPrimSpec ℓ Pt + SessG ℓ).Domain,
      ansBudgetSum bPrim ansSess q ≤ ansBudgetSum bPrim (fun _ => M.nAns) q :=
    fun | .inl _ => le_rfl | .inr gq => hAnsLe gq
  have hRefSim : eqOnHonest (SessG ℓ) ansSess (SessHonestAns M.ctCap M.w)
      (simulateQ (simPrimAdv P.impl (SessG ℓ)) (Tr.evalKernel M.w RAMMacros.none ws (fun _ => oa_sim) () M.q))
      (simulateQ (simPrimAdv P.impl (SessG ℓ))
        (simulateQ (liftSessToPrim (sessPrimSpec ℓ Pt) ℓ) (refuseCorrB0 A_map))) := by
    refine (eqOnHonest_of_eqOnAnsAt _ (eqOnAnsAt_simPrimAdv_of_short P.impl hSem.primShort hEqK)).trans
      (eqOnHonest_simPrimAdv_of_honest (W_leaf := SessG ℓ) (ansW := ansSess)
        (SessHonestAns M.ctCap M.w) P.impl hSem.primShort ?_)
    have hRawN := eqOnHonest_mono_ans hNarrow (evalKernel_eq_lift_refuseCorrB0 (Prim := sessPrimSpec ℓ Pt)
      (bPrim := bPrim) M hB A_map hQB hFit)
    convert hRawN using 1
    · funext q a; rcases q with _ | _ <;> rfl
    · rfl
  rw [simulateQ_simPrimAdv_liftSessToPrim] at hRefSim
  rw [hStep1Eq]; exact ⟨hRefSim, by rw [← hStep1Eq]; exact hQBSem⟩

omit [Inhabited Pt] in
/-- **`refuseCorrB0Transducer` `eqOnHonest` Hop Bridge (`refuseCorrB0_sim_eqOnHonest`).** -/
theorem refuseCorrB0_sim_eqOnHonest
    (hSem : SessAmbAdvSem AE P.impl ambImpl) {j : Fin 8} (M : RefuseParams)
    {G_geom : BankGeom M.w slotWords} (hB : M.BoundsOK (bankSz M.w))
    {sub : AdvSubWhere AE (fun _ => M.nAns) M.n (fun _ => True) Unit r_A M.w slotWords initP0 j.val}
    (hSubCallers : sub.numCallers + 3 < immCapC) {hrRef : (refuseCorrB0Transducer M).r ≤ 256}
    (S_ref : Step1Spec AE (fun _ => M.nAns) M.n (fun _ => M.nAns) M.n M.nAns (fun _ => True) j
      G_geom sub (refuseCorrB0Transducer M) hrRef
      (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()) 0 id
      (.constBits []) .unitAIn M.q ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩
      (LoopInv M (bankSz M.w)))
    {A_map : OracleComp (unifSpec + SessG ℓ) Bool}
    (hQB : MakesAtMostQueries A_map M.q) (hFit : AllGameQueriesFit M.n A_map)
    (hEqSub : eqOnAnsAt (spec := SessG ℓ) (fun _ => M.nAns)
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) (sub.comp ())) A_map) :
    let comp_ref := (step1AdvSub j G_geom sub hSubCallers (refuseCorrB0Transducer M) hrRef
      (advWire ℓ Pt (SessG ℓ) (gameOf (SessG ℓ)) () ()) 0 id (.constBits []) .unitAIn M.q
      ⟨0, 0, 512, 0⟩ ⟨0, 1, 512, 0⟩ ⟨0, 0, 512, 0⟩ S_ref).comp ()
    eqOnHonest (SessG ℓ) (fun _ => M.nAns) (SessHonestAns M.ctCap M.w)
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref) (refuseCorrB0 A_map) ∧
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessG ℓ) (fun _ => M.nAns))
      (simulateQ (simPrimAdv ambImpl (SessG ℓ)) comp_ref)) (fun q => q.isRight = true) M.q :=
  refuseCorrB0_sim_eqOnHonest_at hSem M (fun _ => M.nAns) (fun _ => le_rfl) hB hSubCallers S_ref
    hQB hFit hEqSub

end RefuseSim
end RefuseTheorems

end RefuseCorrB0Stage

end Computational.Proofs.WordRAM.Session.BankedSessionSpecs
