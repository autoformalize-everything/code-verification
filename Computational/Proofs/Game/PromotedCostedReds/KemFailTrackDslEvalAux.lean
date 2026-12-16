/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
public import LibsignalBinary.Specifications.LibsignalE2E.State
public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendDefs
import Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitness

/-!
# Tracker Invariants and ML-KEM Evaluation Lemmas

Proves `KemTrackDeliverInv` preservation across tracker initialization, send, and deliver steps,
together with `.eval` characterizations for `issue1275FixEsC` and `honestExchangeFailsC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslEvalAux

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp
  iterM bytesToWordLE spqrMsgPayloadSuffix
  atomicSig AtomicPureOp AtomicSpqrKemOp B BV256 BV512)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (keyToBytesVec32)
open CryptoGames.Ratchet.LibsignalSim (SimKemSeed SimKemEncRand SimKemFailTrack
  simInitKemFailTrack simStepKemFailSend simStepKemFailDeliver)
open CryptoGames.LibsignalSession (Crypto ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes coinBytes_length
  swapAdjacentPairs flipEndiannessOfEncapsulationStateBytes
  potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
  (KemTrackOpEmbed kemCandVecToBv kemCandBvToVec
   boolOrE bytes2EqLitE issue1275ScanStepE swapPairsStep64E swapChunk64StepC
   issue1275FixEsC honestExchangeFailsC)

/-! ## Word/byte roundtrips and `KemTrackDeliverInv` preservation -/

theorem coinBytes_bytesToWordLE512 (bs : Bytes) (h : bs.length = 64) :
    coinBytes (bytesToWordLE 512 bs) = bs :=
  KemFailRedLoopAndCost.coinBytes_bytesToWordLE512 bs h

theorem keyToBytes32_bytesToWordLE256 (bs : Bytes) (h : bs.length = 32) :
    keyToBytes32 (bytesToWordLE 256 bs) = bs :=
  KemFailRedLoopAndCost.keyToBytes32_bytesToWordLE256 bs h

theorem bytesToWordLE512_coinBytes (seed : BitVec 512) :
    bytesToWordLE 512 (coinBytes seed) = seed :=
  KemFailRedLoopAndCost.bytesToWordLE512_coinBytes seed

theorem bytesToWordLE256_keyToBytes32 (rand : BitVec 256) :
    bytesToWordLE 256 (keyToBytes32 rand) = rand :=
  KemFailRedLoopAndCost.bytesToWordLE256_keyToBytes32 rand

@[simp] theorem kemCandBvToVec_kemCandVecToBv (p : SimKemSeed × SimKemEncRand) :
    kemCandBvToVec (kemCandVecToBv p) = p :=
  Prod.ext (Subtype.ext (coinBytes_bytesToWordLE512 p.1.toList p.1.2))
    (Subtype.ext (keyToBytes32_bytesToWordLE256 p.2.toList p.2.2))

@[simp] theorem kemCandVecToBv_kemCandBvToVec (p : BitVec 512 × BitVec 256) :
    kemCandVecToBv (kemCandBvToVec p) = p :=
  Prod.ext (bytesToWordLE512_coinBytes p.1) (bytesToWordLE256_keyToBytes32 p.2)

/-- Invariant on `SimKemFailTrack` ensuring bounded `sentB` length and lossless `V1State` and
`SimBraidMsg` roundtrips. -/
structure KemTrackDeliverInv (F : ShaCompress) (K : MlKem) (L : ℕ)
    (tr : SimKemFailTrack F) : Prop where
  sentB_len : tr.sentB.length ≤ L
  bOk : ∀ Q : Party, BOkTight (tr.st Q)
  sentB_deser : ∀ mc ∈ tr.sentB,
    CryptoVerification.LibsignalSpqrV1.Message.deserialize
      CryptoVerification.LibsignalSpqrV1.spqrPolyApi mc.1.epoch (spqrMsgPayloadSuffix mc.1) =
      .ok mc.1

theorem KemTrackDeliverInv.mono {F : ShaCompress} {K : MlKem} {L L' : ℕ}
    {tr : SimKemFailTrack F} (h : KemTrackDeliverInv F K L tr) (hLL : L ≤ L') :
    KemTrackDeliverInv F K L' tr :=
  ⟨h.sentB_len.trans hLL, h.bOk, h.sentB_deser⟩

theorem KemTrackDeliverInv.withCand {F : ShaCompress} {K : MlKem} {L : ℕ}
    {tr : SimKemFailTrack F} (h : KemTrackDeliverInv F K L tr)
    (cand' : Option (SimKemSeed × SimKemEncRand)) :
    KemTrackDeliverInv F K L { tr with cand := cand' } :=
  ⟨h.sentB_len, h.bOk, h.sentB_deser⟩

theorem kemTrackDeliverInv_initSim (F : ShaCompress) (K : MlKem) (L : ℕ) (pqrKey : BitVec 256) :
    KemTrackDeliverInv F K L (simInitKemFailTrack F pqrKey) :=
  let h := KemFailRedDeliverWitness.kemTrackDeliverInv_init F K L pqrKey
  ⟨h.sentB_len, h.bOk, h.sentB_deser⟩

theorem kemTrackDeliverInv_stepDeliverSim (F : ShaCompress) (K : MlKem) (L : ℕ)
    (tr : SimKemFailTrack F) (Q : Party) (j : ℕ) (hInv : KemTrackDeliverInv F K L tr) :
    KemTrackDeliverInv F K L (simStepKemFailDeliver F K tr Q j) :=
  let h := KemFailRedDeliverWitness.kemTrackDeliverInv_stepSim F K L tr Q j
    ⟨hInv.sentB_len, hInv.bOk, hInv.sentB_deser⟩
  ⟨h.sentB_len, h.bOk, h.sentB_deser⟩

theorem kemTrackDeliverInv_stepSendSim (F : ShaCompress) (K : MlKem) (L : ℕ)
    (tr : SimKemFailTrack F) (Q : Party) (r : BitVec 512)
    (hInv : KemTrackDeliverInv F K L tr) :
    KemTrackDeliverInv F K (L + 1) (simStepKemFailSend F K tr Q r) :=
  let h := KemFailRedDeliverWitness.kemTrackDeliverInv_stepSendSim F K L tr Q r
    ⟨hInv.sentB_len, hInv.bOk, hInv.sentB_deser⟩
  ⟨h.sentB_len, h.bOk, h.sentB_deser⟩

/-! ## ML-KEM evaluation lemmas -/

section KemEval

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {K : MlKem} {O : Ops (atomicSig ℓ Pt)}

local notation "ASig" => atomicSig ℓ Pt

open Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
  (issue1275ScanStepFn issue1275ScanStepFn_iter_none
   swapAdjacentPairs_length swapPairsStep64Fn swapPairsStep64Fn_iter
   swapChunk64StepFn swapChunk64StepFn_iter honestExchangeFails_eval_core)

theorem iterM_pure_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (f : α → α) (n : ℕ) (a : α) :
    iterM (fun x => (pure (f x) : m α)) n a = pure (f^[n] a) :=
  KemFailBadHalted.iterM_pure_eq f n a

private theorem issue1275ScanStepE_eval (emb : KemTrackOpEmbed ℓ Pt C K O)
    {Γ : List (Ty ASig)} (ρ : Env Γ)
    (st : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 512) (Ty.opt .bool)).denote) :
    (issue1275ScanStepE emb).eval (.cons st ρ) = issue1275ScanStepFn st := by
  have hOr (a b : Bool) : (if a = true then true else b) = (a || b) := by cases a <;> rfl
  have hp2 : ((2 : ℕ+) : ℕ) = 2 := rfl
  rcases st with ⟨rem, _ | b⟩
  · by_cases hlen : 1 < rem.length <;>
      simp only [issue1275ScanStepE, issue1275ScanStepFn, bytes2EqLitE, boolOrE, Expr.eval,
        Expr.v0, Expr.v1, Env.get, emb.eval_pureE, AtomicPureOp.eval, hp2, hlen,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hOr]
  · rfl

private theorem swapPairsStep64E_eval (emb : KemTrackOpEmbed ℓ Pt C K O)
    {Γ : List (Ty ASig)} (ρ : Env Γ)
    (st : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 64) (B (ℓ := ℓ) (Pt := Pt) 64)).denote) :
    (swapPairsStep64E emb).eval (.cons st ρ) = swapPairsStep64Fn st := by
  have hp1 : ((1 : ℕ+) : ℕ) = 1 := rfl
  have hp64 : ((64 : ℕ+) : ℕ) = 64 := rfl
  rcases st with ⟨rem, acc⟩
  by_cases hlen : 1 < rem.length <;>
    simp only [swapPairsStep64E, swapPairsStep64Fn, Expr.eval, Expr.v0, Env.get,
      emb.eval_pureE, AtomicPureOp.eval, hp1, hp64, hlen,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem swapChunk64StepC_eval (emb : KemTrackOpEmbed ℓ Pt C K O)
    {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (ρ : Env Γ)
    (st : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 2048) (B (ℓ := ℓ) (Pt := Pt) 2048)).denote) :
    (swapChunk64StepC emb (I := I)).eval (.cons st ρ) = pure (swapChunk64StepFn st) := by
  rcases st with ⟨rem, acc⟩
  have hp64 : ((64 : ℕ+) : ℕ) = 64 := rfl
  have hp2048 : ((2048 : ℕ+) : ℕ) = 2048 := rfl
  by_cases hlen : 63 < rem.length
  · simp only [swapChunk64StepC, swapChunk64StepFn, Comp.eval, Expr.eval,
      Expr.v0, Expr.v1, Env.get, emb.eval_pureE, AtomicPureOp.eval,
      hp64, hp2048, hlen, decide_true, ↓reduceIte]
    have hInner :
        iterM (m := OracleComp T)
          (fun a => pure ((swapPairsStep64E emb).eval
            (.cons a (Env.cons (t := .prod (B (ℓ := ℓ) (Pt := Pt) 2048)
              (B (ℓ := ℓ) (Pt := Pt) 2048)) (rem, acc) ρ))))
          32 (rem.take 64, []) =
        pure (swapPairsStep64Fn^[32] (rem.take 64, [])) := by
      simp only [swapPairsStep64E_eval]; exact iterM_pure_eq swapPairsStep64Fn 32 _
    rw [hInner, pure_bind, swapPairsStep64Fn_iter 32 (rem.take 64) [] (by simp; omega) (by simp)]
    simp
  · simp only [swapChunk64StepC, swapChunk64StepFn, Comp.eval, Expr.eval,
      Expr.v0, Env.get, emb.eval_pureE, AtomicPureOp.eval,
      hlen, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem issue1275FixEsC_eval (emb : KemTrackOpEmbed ℓ Pt C K O)
    {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (esE : Expr O Γ (B 2080)) (ρ : Env Γ) (es : Bytes)
    (hes : esE.eval ρ = es) (hlen : es.length = 2080) :
    (issue1275FixEsC emb (I := I) esE).eval ρ =
      pure ((potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes es).getD es) := by
  let esD : (B (ℓ := ℓ) (Pt := Pt) 2080).denote := es
  have hes' : esE.eval ρ = esD := hes
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl; have hp512 : ((512 : ℕ+) : ℕ) = 512 := rfl
  have hp2048 : ((2048 : ℕ+) : ℕ) = 2048 := rfl; have hp2080 : ((2080 : ℕ+) : ℕ) = 2080 := rfl
  simp only [issue1275FixEsC, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get, hes',
    emb.eval_pureE, AtomicPureOp.eval, hp32, hp512, hp2048, hp2080, pure_bind]
  have hIter1 :
      iterM (m := OracleComp T)
        (fun a => pure ((issue1275ScanStepE emb).eval (.cons a (.cons esD ρ))))
        256 ((esD.drop 1536).take 512, none) =
      pure (issue1275ScanStepFn^[256] ((esD.drop 1536).take 512, none)) := by
    simp only [issue1275ScanStepE_eval]; exact iterM_pure_eq issue1275ScanStepFn 256 _
  rw [hIter1, pure_bind]
  have hScan := issue1275ScanStepFn_iter_none 256 ((esD.drop 1536).take 512)
    (le_trans (List.length_take_le 512 _) (by omega))
  generalize issue1275ScanStepFn^[256] ((esD.drop 1536).take 512, none) = stScan at hScan ⊢
  rcases stScan with ⟨remS, _ | b⟩
  · dsimp only at hScan; change pure esD = _
    simp [potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes,
      show 2080 - 32 - 1536 = 512 by decide, ← hScan, esD]
  · cases b
    · dsimp only at hScan; change pure esD = _
      simp [potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes,
        show 2080 - 32 - 1536 = 512 by decide, ← hScan, esD]
    · dsimp only at hScan ⊢
      have hIter2 :
          iterM (m := OracleComp T)
            (fun a => (swapChunk64StepC emb (I := I)).eval
              (.cons a (Env.cons (t := .prod (B (ℓ := ℓ) (Pt := Pt) 512) (.opt .bool))
                (remS, some true) (.cons esD ρ))))
            32 (esD.take 2048, []) =
          pure (swapChunk64StepFn^[32] (esD.take 2048, [])) := by
        simp only [swapChunk64StepC_eval]; exact iterM_pure_eq swapChunk64StepFn 32 _
      rw [hIter2, pure_bind]
      simp [Expr.eval, Expr.v2,
        swapChunk64StepFn_iter 32 (esD.take 2048) [] (by simp [esD, hlen]) (by simp),
        potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes,
        flipEndiannessOfEncapsulationStateBytes,
        show 2080 - 32 - 1536 = 512 by decide, show 2080 - 32 = 2048 by decide,
        List.take_of_length_le (show (es.drop 2048).length ≤ 32 by simp [hlen]),
        List.take_of_length_le (show (swapAdjacentPairs (es.take 2048) ++ es.drop 2048).length ≤
          2080 by simp [swapAdjacentPairs_length, hlen]),
        ← hScan, esD, hlen]

theorem honestExchangeFailsC_eval (emb : KemTrackOpEmbed ℓ Pt C K O)
    {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (seedE : Expr O Γ BV512) (randE : Expr O Γ BV256) (ρ : Env Γ)
    (seed : BitVec 512) (rand : BitVec 256)
    (hs : seedE.eval ρ = seed) (hr : randE.eval ρ = rand) :
    (honestExchangeFailsC emb (I := I) seedE randE).eval ρ =
      pure (K.honestExchangeFails ⟨coinBytes seed, coinBytes_length seed⟩ (keyToBytesVec32 rand)) := by
  simp only [honestExchangeFailsC, Comp.eval, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get,
    hs, hr, emb.eval_spqrE, emb.eval_pureE,
    AtomicSpqrKemOp.eval, AtomicPureOp.eval, pure_bind]
  refine Eq.trans ?_ (honestExchangeFails_eval_core K seed rand
    (fun hdr ek dk x =>
      (issue1275FixEsC emb (I := I) (.fst (.snd .v0))).eval
        (Env.cons (t := .prod (B 960) (.prod (B 2080) BV256)) x
          (Env.cons (t := .prod (AtomicSpqrKemOp.kem768FromSeed.cod ℓ Pt) BV256) ((hdr, ek, dk), rand) ρ)))
    (fun _ _ _ _ es _ hlen => issue1275FixEsC_eval emb _ _ es rfl hlen))
  cases K.encaps1 _ _ with
  | none => rfl
  | some _ =>
    simp only [Option.map_some, List.Vector.toList_length, ↓reduceDIte]
    split_ifs
    · rfl
    · refine bind_congr fun _ => congrArg pure ?_
      split_ifs <;> simp only [List.Vector.toList_length, ↓reduceDIte]

end KemEval

end Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslEvalAux
