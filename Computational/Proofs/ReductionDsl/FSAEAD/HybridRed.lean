/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.FSAEAD.HybridRedBase
public import Computational.Proofs.SpecLemmas.Reductions.Primitives.FSAEAD.CostedTables -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.Primitives.PRG.CostedTables -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Samplers
public import Computational.Proofs.CryptoGames.FSAEAD.HybridWithProofDefs
public import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Session.ACD19.Ratchet.LibsignalBound
public import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out -- proof-setup: allow-public-import

/-!
# Soundness and query bounds for the costed ACD19 Theorem 5 reductions

Evaluation soundness and OT-CCA query bounds for `prgRedZeroProg`, `multiRedProg`,
`prgRedAuthProg`, and `multiRedAuthProg`.
-/

public section

set_option autoImplicit false

namespace CryptoGames.FSAEAD.Thm5.Costed

open ReductionDsl CryptoGames.FSAEAD.Costed CryptoGames.PRG.Costed CryptoGames.OTCCA.Costed
open OracleComp OracleSpec CryptoVerification.LibsignalSession
open Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out
  (advBit cumulativeChainPrgReductionOut multiSlotOtccaReductionOut)

section TopLevel

variable {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  [SampleableType MK] [SampleableType CK]
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (kPRG kAEAD : ℕ)
  (ideal : ℕ × AD → ProbComp C) (kIdeal : ℕ)

local notation "RSpec" => spec (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M (ℕ × C)
local notation "OTSpec" => AEADScheme.otccaSpec (ℕ × AD) M C

theorem prgRedZeroProg_eval (q maxSkip j : ℕ)
    (A : RatchetAdversary CK MK AD M C)
    (hA : A.IsQueryBoundP (isGameQuery (G := RSpec)) q) (mt : CK × MK) :
    evalTwoStage1 (prgRedZeroProg ae G kPRG kAEAD ideal kIdeal q maxSkip j)
        q false (fun _ => A) mt =
      cumulativeChainPrgReduction ideal ae G maxSkip j A mt :=
  prgRed_eval_gen ae G kPRG kAEAD ideal kIdeal q maxSkip j
    (hybFinishC ae G kPRG kAEAD (isLookaheadHop j)) (hOut (isLookaheadHop j))
    (fun b' s => hybFinishC_eval ae G kPRG kAEAD (isLookaheadHop j) b' () s) A hA mt

theorem multiRedProg_eval (q maxSkip N : ℕ) (la : Bool)
    (A : RatchetAdversary CK MK AD M C)
    (hA : A.IsQueryBoundP (isGameQuery (G := RSpec)) q) :
    evalTwoStage1 (multiRedProg ae G kPRG kAEAD ideal kIdeal q maxSkip N la)
        q false (fun _ => A) () =
      multiSlotOtccaReduction ideal ae G maxSkip N la A :=
  multiRed_eval_gen ae G kPRG kAEAD ideal kIdeal q maxSkip N la
    (hybFinishC ae G kPRG kAEAD la) (hOut la)
    (fun b' s => hybFinishC_eval ae G kPRG kAEAD la b' () s) A hA

theorem multiRedProg_queries (q maxSkip N : ℕ) (la : Bool)
    (A : RatchetAdversary CK MK AD M C)
    (_hA : A.IsQueryBoundP (isGameQuery (G := RSpec)) q) :
    (evalTwoStage1 (multiRedProg ae G kPRG kAEAD ideal kIdeal q maxSkip N la)
      q false (fun _ => A) ()).IsQueryBoundP (isGameQuery (G := OTSpec)) q := by
  simpa [evalTwoStage1] using isQueryBoundP_bind
    (multiRedProg_eval1_queries ae G kPRG kAEAD ideal kIdeal q maxSkip N la A)
    (fun pm _ => multiRedProg_eval2_queries ae G kPRG kAEAD ideal kIdeal q maxSkip N la pm.2)

theorem prgRedAuthProg_eval (q maxSkip j : ℕ)
    (A : RatchetAdversary CK MK AD M C)
    (hA : A.IsQueryBoundP (isGameQuery (G := RSpec)) q) (mt : CK × MK) :
    evalTwoStage1 (prgRedAuthProg ae G kPRG kAEAD ideal kIdeal q maxSkip j)
        q false (fun _ => A) mt =
      cumulativeChainPrgReductionOut ideal ae G maxSkip j advBit A mt :=
  prgRed_eval_gen ae G kPRG kAEAD ideal kIdeal q maxSkip j
    (hybFinishAuthC ae G kPRG kAEAD) (fun z => advBit z.1 z.2.1) (fun _ _ => rfl) A hA mt

theorem multiRedAuthProg_eval (q maxSkip N : ℕ) (la : Bool)
    (A : RatchetAdversary CK MK AD M C)
    (hA : A.IsQueryBoundP (isGameQuery (G := RSpec)) q) :
    evalTwoStage1 (multiRedAuthProg ae G kPRG kAEAD ideal kIdeal q maxSkip N la)
        q false (fun _ => A) () =
      multiSlotOtccaReductionOut ideal ae G maxSkip N la advBit A :=
  multiRed_eval_gen ae G kPRG kAEAD ideal kIdeal q maxSkip N la
    (hybFinishAuthC ae G kPRG kAEAD) (fun z => advBit z.1 z.2.1) (fun _ _ => rfl) A hA

theorem multiRedAuthProg_queries (q maxSkip N : ℕ) (la : Bool)
    (A : RatchetAdversary CK MK AD M C)
    (_hA : A.IsQueryBoundP (isGameQuery (G := RSpec)) q) :
    (evalTwoStage1 (multiRedAuthProg ae G kPRG kAEAD ideal kIdeal q maxSkip N la)
      q false (fun _ => A) ()).IsQueryBoundP (isGameQuery (G := OTSpec)) q := by
  let R := multiRedAuthProg ae G kPRG kAEAD ideal kIdeal q maxSkip N la
  have h1 : (R.eval1 (fun _ => A) () q false).IsQueryBoundP (isGameQuery (G := OTSpec)) q :=
    (R.eval1_queryBound (isGameQuery (G := OTSpec)) (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
      (fun n => by simp [Iface.withSamp, otccaIface, isGameQuery]) (fun _ => A) () q false).mono (le_of_eq <| by
      simp [R, multiRedAuthProg, hybHandlePreC, hybChDoneC, transmitBody, challengeBody,
        corruptSenderBody, deliverBody, injectBody, receiveBody, genUpToC, genUpToBody,
        genStepKcBody, encIdxBody, decIdxBody, prependNewSkippedBody, senderKeyBody, revealBody,
        chainFromC, chainFromBody, otSpecialEncC, otSpecialDecC, callC, Comp.queries])
  have h2 : ∀ m, (R.eval2 m () q false).IsQueryBoundP (isGameQuery (G := OTSpec)) 0 := fun m =>
    (R.eval2_queryBound (isGameQuery (G := OTSpec)) (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
      (fun n => by simp [Iface.withSamp, otccaIface, isGameQuery]) m () q false).mono (le_of_eq <| by
      simp [R, multiRedAuthProg, hybResumeC, hybHandlePostC, hybFinishAuthC,
        corruptReceiverResumeBody, corruptReceiverDBody, senderKeyBody, revealBody,
        chainFromC, chainFromBody, callC, Comp.queries])
  simpa [evalTwoStage1, R] using isQueryBoundP_bind h1 (fun pm _ => h2 pm.2)

end TopLevel

end CryptoGames.FSAEAD.Thm5.Costed
