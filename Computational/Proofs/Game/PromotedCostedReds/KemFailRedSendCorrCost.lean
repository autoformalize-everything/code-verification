/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Reductions.ReductionDsl.Core
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Atomic Braid-Tracker Send Program and Cost Bounds for `KemFailRed`

Defines the `atomicSessionOps` combinators implementing `KemFailRed`'s braid-tracker send
step (`stepKemFailSendAtomicC`) and its sub-gadgets, together with static query and cost bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost

open _root_.ReductionDsl (Ty Ops Expr Comp atomicSig atomicSessionOps coinOnlyIface
  B U32 U64 BV256 BV512)
open CryptoGames.CKA (DHFun)
open CryptoGames.SM (pGet pSet)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (sOpPure sOpSpqr eLet)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
  (kemCoinsT kemSentEntryT kemTrackT)

section Definitions

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sPure" => sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)
local notation "sSpqr" => sOpSpqr (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

/-! ## Structural accessors -/

@[expose] def boolOrE {O' : Ops ASig} {Γ : List (Ty ASig)} (a b : Expr O' Γ .bool) :
    Expr O' Γ .bool :=
  .ite a (.bool true) b

@[expose] def boolEqE {O' : Ops ASig} {Γ : List (Ty ASig)} (a b : Expr O' Γ .bool) :
    Expr O' Γ .bool :=
  .ite a b (.not b)

@[expose] def trE_e {O' : Ops ASig} {Γ : List (Ty ASig)} (tr : Expr O' Γ (kemTrackT ℓ Pt)) :
    Expr O' Γ U64 := .fst tr

@[expose] def trE_c {O' : Ops ASig} {Γ : List (Ty ASig)} (tr : Expr O' Γ (kemTrackT ℓ Pt)) :
    Expr O' Γ (kemCoinsT ℓ Pt) := .fst (.snd tr)

@[expose] def trE_st {O' : Ops ASig} {Γ : List (Ty ASig)} (tr : Expr O' Γ (kemTrackT ℓ Pt)) :
    Expr O' Γ (.prod (B 32) (B 32)) := .fst (.snd (.snd tr))

@[expose] def trE_sentB {O' : Ops ASig} {Γ : List (Ty ASig)} (tr : Expr O' Γ (kemTrackT ℓ Pt)) :
    Expr O' Γ (.list (kemSentEntryT ℓ Pt)) := .fst (.snd (.snd (.snd tr)))

@[expose] def trE_sendCtr {O' : Ops ASig} {Γ : List (Ty ASig)} (tr : Expr O' Γ (kemTrackT ℓ Pt)) :
    Expr O' Γ (.prod (.tbl .nat) (.tbl .nat)) := .fst (.snd (.snd (.snd (.snd tr))))

@[expose] def trE_cand {O' : Ops ASig} {Γ : List (Ty ASig)} (tr : Expr O' Γ (kemTrackT ℓ Pt)) :
    Expr O' Γ (.opt (.prod BV512 BV256)) := .snd (.snd (.snd (.snd (.snd tr))))

@[expose] def trMk {O' : Ops ASig} {Γ : List (Ty ASig)}
    (e : Expr O' Γ U64) (c : Expr O' Γ (kemCoinsT ℓ Pt))
    (st : Expr O' Γ (.prod (B 32) (B 32)))
    (sentB : Expr O' Γ (.list (kemSentEntryT ℓ Pt)))
    (sendCtr : Expr O' Γ (.prod (.tbl .nat) (.tbl .nat)))
    (cand : Expr O' Γ (.opt (.prod BV512 BV256))) : Expr O' Γ (kemTrackT ℓ Pt) :=
  .pair e (.pair c (.pair st (.pair sentB (.pair sendCtr cand))))

/-! ## Issue-1275 fixup and `honestExchangeFailsAtomicC` -/

@[expose] def bytes2EqLitE {Γ : List (Ty ASig)} (x : Expr AOps Γ (B 2)) (b0 b1 : BitVec 8) :
    Expr AOps Γ .bool :=
  sPure (.bytesEq 2 2) (.pair x (sPure (.bytesLit 2 [b0, b1]) .unit))

@[expose] def issue1275ScanStepE {Γ : List (Ty ASig)} :
    Expr AOps (.prod (B 512) (.opt .bool) :: Γ) (.prod (B 512) (.opt .bool)) :=
  let rem : Expr AOps (.prod (B 512) (.opt .bool) :: Γ) (B 512) := .fst .v0
  .caseOpt (.snd .v0)
    (.ite (.lt (.nat 1) (sPure (.bytesLen 512) rem))
      (eLet (sPure (.bytesTakeK 512 2) rem)
        (let p2 : Expr AOps (B 2 :: .prod (B 512) (.opt .bool) :: Γ) (B 2) := .v0
         let rem1 : Expr AOps (B 2 :: .prod (B 512) (.opt .bool) :: Γ) (B 512) := .fst .v1
         let b2eq := bytes2EqLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
           (encT := encT) (decT := decT) (lam := lam) p2
         let isCont := boolOrE (b2eq 0x00#8 0x00#8) (b2eq 0xff#8 0xff#8)
         let isFlip := boolOrE (b2eq 0x00#8 0x01#8)
           (boolOrE (b2eq 0x00#8 0x02#8) (b2eq 0xff#8 0xfe#8))
         .ite isCont
           (.pair (sPure (.bytesDrop 512) (.pair (.nat 2) rem1)) .none)
           (.pair rem1 (.some isFlip))))
      (.pair rem (.some (.bool false))))
    .v1

@[expose] def swapPairsStepE {Γ : List (Ty ASig)} :
    Expr AOps (.prod (B 2048) (B 2048) :: Γ) (.prod (B 2048) (B 2048)) :=
  let rem : Expr AOps (.prod (B 2048) (B 2048) :: Γ) (B 2048) := .fst .v0
  let acc : Expr AOps (.prod (B 2048) (B 2048) :: Γ) (B 2048) := .snd .v0
  .ite (.lt (.nat 1) (sPure (.bytesLen 2048) rem))
    (let b0 := sPure (.bytesTakeK 2048 1) rem
     let b1 := sPure (.bytesTakeK 2048 1) (sPure (.bytesDrop 2048) (.pair (.nat 1) rem))
     let swapped2 : Expr AOps (.prod (B 2048) (B 2048) :: Γ) (B 2) :=
       sPure (.bytesCat 1 1) (.pair b1 b0)
     let rem' := sPure (.bytesDrop 2048) (.pair (.nat 2) rem)
     let acc' := sPure (.bytesTakeK 2050 2048) (sPure (.bytesCat 2048 2) (.pair acc swapped2))
     .pair rem' acc')
    .v0

/-- Atomic `Comp` computing `(potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes es).getD es`
for `es` of length `2080`. -/
@[expose] def issue1275FixEsC {Γ : List (Ty ASig)} (esE : Expr AOps Γ (B 2080)) :
    Comp AOps (coinOnlyIface ℓ Pt) Γ (B 2080) :=
  .bind (.ret esE)
    (let errSlice : Expr AOps (B 2080 :: Γ) (B 512) :=
       sPure (.bytesTakeK 2080 512) (sPure (.bytesDrop 2080) (.pair (.nat 1536) .v0))
     .bind
       (.iter 256 (.pair errSlice .none)
         (.ret (issue1275ScanStepE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
           (encT := encT) (decT := decT) (lam := lam))))
       (let needsFlip : Expr AOps (.prod (B 512) (.opt .bool) :: B 2080 :: Γ) .bool :=
          .caseOpt (.snd .v0) (.bool false) .v0
        .ite needsFlip
          (let initSwap : Expr AOps (.prod (B 512) (.opt .bool) :: B 2080 :: Γ)
              (.prod (B 2048) (B 2048)) :=
             .pair (sPure (.bytesTakeK 2080 2048) .v1) (sPure (.bytesLit 2048 []) .unit)
           .bind
             (.iter 1024 initSwap
               (.ret (swapPairsStepE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                 (encT := encT) (decT := decT) (lam := lam))))
             (let tail32 := sPure (.bytesTakeK 2080 32)
                (sPure (.bytesDrop 2080) (.pair (.nat 2048) .v2))
              .ret (sPure (.bytesCat 2048 32) (.pair (.snd .v0) tail32))))
          (.ret .v1)))

/-- Atomic `Comp` computing `K.honestExchangeFails ⟨coinBytes seed, _⟩ (keyToBytesVec32 rand)`. -/
@[expose] def honestExchangeFailsAtomicC {Γ : List (Ty ASig)}
    (seedE : Expr AOps Γ BV512) (randE : Expr AOps Γ BV256) :
    Comp AOps (coinOnlyIface ℓ Pt) Γ .bool :=
  .bind (.ret (.pair (sSpqr .kem768FromSeed seedE) randE))
    (let hdr1 := Expr.fst (.fst .v0)
     let rand1 := Expr.snd .v0
     .caseOpt (sSpqr .kem768Encaps1 (.pair hdr1 rand1))
       (.ret (.bool true))
       (let hdr2 := Expr.fst (.fst .v1)
        let ek2 := Expr.fst (.snd (.fst .v1))
        let es2 := Expr.fst (.snd .v0)
        .ite (.not (sSpqr .kem768ValidPk (.pair hdr2 ek2)))
          (.ret (.bool true))
          (.bind
            (issue1275FixEsC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) es2)
            (let ek3 := Expr.fst (.snd (.fst .v2))
             .ret
               (Expr.caseOpt (sSpqr .kem768Encaps2 (.pair .v0 ek3))
                 (.bool true)
                 (Expr.caseOpt
                   (sSpqr .kem768Decaps (.pair (.snd (.snd (.fst .v3))) (.pair (.fst .v2) .v0)))
                   (.bool true)
                   (.not (sPure .bv256Eq (.pair .v0 (.snd (.snd .v3)))))))))))

/-! ## Braid-tracker send step -/

@[expose] def encRandBvAtomicE {Γ : List (Ty ASig)} (rqE : Expr AOps Γ BV512) :
    Expr AOps Γ BV256 :=
  sPure .bytesToBv256 (sPure (.bytesTakeK 64 32) (sPure .bv512ToBytes64 rqE))

/-- Test whether `V1State.encodeRaw st.into_pb` encodes `.keysUnsampled _` (wire tag `0x0a#8`). -/
@[expose] def isKeysUnsampledV1E {Γ : List (Ty ASig)} (v1E : Expr AOps Γ (B 32)) :
    Expr AOps Γ .bool :=
  sPure (.bytesEq 1 1)
    (.pair (sPure (.bytesTakeK 32 1) v1E) (sPure (.bytesLit 1 [0x0a#8]) .unit))

/-- Test whether `V1State.encodeRaw st.into_pb` encodes `.headerReceived _` (wire tag `0x3a#8`). -/
@[expose] def isHeaderReceivedV1E {Γ : List (Ty ASig)} (v1E : Expr AOps Γ (B 32)) :
    Expr AOps Γ .bool :=
  sPure (.bytesEq 1 1)
    (.pair (sPure (.bytesTakeK 32 1) v1E) (sPure (.bytesLit 1 [0x3a#8]) .unit))

@[expose] def ekSideIsAE {Γ : List (Ty ASig)} (eE : Expr AOps Γ U64) : Expr AOps Γ .bool :=
  .eqN (.modK 2 (sPure .u64ToNat eE)) (.nat 1)

@[expose] def nextKemCoinsAtomicE {Γ : List (Ty ASig)}
    (cE : Expr AOps Γ (kemCoinsT ℓ Pt)) (v1QE : Expr AOps Γ (B 32))
    (rqE : Expr AOps Γ BV512) : Expr AOps Γ (kemCoinsT ℓ Pt) :=
  eLet (.pair cE (.pair v1QE rqE))
    (let c0 : Expr AOps _ (kemCoinsT ℓ Pt) := .fst .v0
     .caseSum c0
       (.ite
         (isKeysUnsampledV1E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
           (decT := decT) (lam := lam) (.fst (.snd .v1)))
         (.inr (.inl (.snd (.snd .v1))))
         (.inl .unit))
       (.caseSum .v0
         (.ite
           (isHeaderReceivedV1E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
             (decT := decT) (lam := lam) (.fst (.snd .v2)))
           (.inr (.inr
             (.pair .v0
               (encRandBvAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                 (decT := decT) (lam := lam) (.snd (.snd .v2))))))
           (.inr (.inl .v0)))
         (.inr (.inr .v0))))

@[expose] def nextKemCandAtomicC {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) :
    Comp AOps (coinOnlyIface ℓ Pt) Γ (.opt (.prod BV512 BV256)) :=
  .bind (.ret (.pair trE (.pair qBE rqE)))
    (let tr0 : Expr AOps _ (kemTrackT ℓ Pt) := .fst .v0
     let q0 : Expr AOps _ .bool := .fst (.snd .v0)
     .caseOpt (trE_cand tr0)
       (let v1Q := pGet (trE_st tr0) q0
        let cond :=
          Expr.and
            (boolEqE
              (ekSideIsAE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                (decT := decT) (lam := lam) (trE_e tr0))
              q0)
            (isHeaderReceivedV1E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) v1Q)
        .ite cond
          (.caseSum (trE_c tr0)
            (.ret .none)
            (.caseSum .v0
              (let rq2 := Expr.snd (.snd .v2)
               let mBv := encRandBvAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                 (encT := encT) (decT := decT) (lam := lam) rq2
               .bind
                 (honestExchangeFailsAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                   (encT := encT) (decT := decT) (lam := lam) .v0 mBv)
                 (.ret
                   (.ite .v0
                     (.some
                       (.pair .v1
                         (encRandBvAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                           (encT := encT) (decT := decT) (lam := lam) (.snd (.snd .v3)))))
                     .none)))
              (.ret .none)))
          (.ret .none))
       (.ret (.some .v0)))

@[expose] def stepPostKemSendE (q : ℕ) {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) (candE : Expr AOps Γ (.opt (.prod BV512 BV256))) :
    Expr AOps Γ (.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)) :=
  eLet (.pair trE (.pair qBE (.pair rqE candE)))
    (let tr0 : Expr AOps _ (kemTrackT ℓ Pt) := .fst .v0
     let q0 : Expr AOps _ .bool := .fst (.snd .v0)
     let rq0 : Expr AOps _ BV512 := .fst (.snd (.snd .v0))
     let cand0 : Expr AOps _ (.opt (.prod BV512 BV256)) := .snd (.snd (.snd .v0))
     let v1Q := pGet (trE_st tr0) q0
     let trCandOnly := trMk (trE_e tr0) (trE_c tr0) (trE_st tr0)
       (trE_sentB tr0) (trE_sendCtr tr0) cand0
     .caseOpt (.snd (sSpqr .spqrBraidSend (.pair v1Q rq0)))
       (.pair trCandOnly trCandOnly)
       (let tr1 : Expr AOps _ (kemTrackT ℓ Pt) := .fst .v1
        let q1 : Expr AOps _ .bool := .fst (.snd .v1)
        let rq1 : Expr AOps _ BV512 := .fst (.snd (.snd .v1))
        let cand1 : Expr AOps _ (.opt (.prod BV512 BV256)) := .snd (.snd (.snd .v1))
        let newV1 := Expr.fst .v0
        let msgEpoch := Expr.fst (.snd .v0)
        let payloadSuffix := Expr.snd (.snd (.snd .v0))
        let epIdx := Expr.sub (sPure .u64ToNat msgEpoch) (.nat 1)
        let ctrTblQ := pGet (trE_sendCtr tr1) q1
        let n1 := Expr.add (.tget ctrTblQ epIdx) (.nat 1)
        let ctrBv := sPure .u32OfNat n1
        let newEntry : Expr AOps _ (kemSentEntryT ℓ Pt) :=
          .pair (.pair msgEpoch payloadSuffix) ctrBv
        let sentB' := Expr.appendL (q + 1) (trE_sentB tr1) (.cons newEntry .nil)
        let sendCtr' := pSet (trE_sendCtr tr1) q1 (.tset ctrTblQ epIdx n1)
        let st' := pSet (trE_st tr1) q1 newV1
        let c' := nextKemCoinsAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (trE_c tr1) (pGet (trE_st tr1) q1) rq1
        let trFull := trMk (trE_e tr1) c' st' sentB' sendCtr' cand1
        let trCandOnly1 := trMk (trE_e tr1) (trE_c tr1) (trE_st tr1)
          (trE_sentB tr1) (trE_sendCtr tr1) cand1
        .pair trFull trCandOnly1))

/-- Atomic `Comp` computing `(stepKemFailSend tr Q rq, { tr with cand := (stepKemFailSend tr Q rq).cand })`. -/
@[expose] def stepKemFailSendAtomicC (q : ℕ) {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) :
    Comp AOps (coinOnlyIface ℓ Pt) Γ (.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)) :=
  .bind (.ret (.pair trE (.pair qBE rqE)))
    (.bind
      (nextKemCandAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
      (.ret
        (stepPostKemSendE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) q (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0)))

end Definitions

/-! ## Query and cost bounds -/

section CostAndDescBounds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

@[simp] theorem issue1275FixEsC_queries_zero {Γ : List (Ty ASig)}
    (esE : Expr AOps Γ (B 2080)) (w : Empty → ℕ) :
    (issue1275FixEsC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) esE).queries w (fun _ => 0) = 0 := by
  simp [issue1275FixEsC, Comp.queries]

@[simp] theorem honestExchangeFailsAtomicC_queries_zero {Γ : List (Ty ASig)}
    (seedE : Expr AOps Γ BV512) (randE : Expr AOps Γ BV256) (w : Empty → ℕ) :
    (honestExchangeFailsAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) seedE randE).queries w (fun _ => 0) = 0 := by
  simp [honestExchangeFailsAtomicC, Comp.queries]

@[simp] theorem stepKemFailSendAtomicC_queries_zero (q : ℕ) {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) (w : Empty → ℕ) :
    (stepKemFailSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) q trE qBE rqE).queries w (fun _ => 0) = 0 := by
  simp [stepKemFailSendAtomicC, nextKemCandAtomicC, Comp.queries]

omit [SampleableType Pt] in
private theorem swapPairsStepE_cost {Γ : List (Ty ASig)} :
    (swapPairsStepE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ)).cost ≤ 14444 := by
  rdsl_ub_step! using [SimFig8State.cost_sOpPure]
  simp only [Sum.elim, ReductionDsl.Ops.sum, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
    ReductionDsl.atomicPureOps, ReductionDsl.AtomicPureOp.cost, PNat.val_ofNat]
  omega

omit [SampleableType Pt] in
private theorem issue1275ScanStepE_cost {Γ : List (Ty ASig)} :
    (issue1275ScanStepE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ)).cost ≤ 1096 := by
  rdsl_ub! using [SimFig8State.cost_sOpPure]

private theorem issue1275FixEsC_cost {Γ : List (Ty ASig)} (esE : Expr AOps Γ (B 2080)) :
    (issue1275FixEsC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) esE).cost ≤ esE.cost + 15091000 := by
  rdsl_ub_step! using [issue1275ScanStepE_cost, swapPairsStepE_cost, SimFig8State.cost_sOpPure]
  simp only [Sum.elim, ReductionDsl.Ops.sum, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
    ReductionDsl.atomicPureOps, ReductionDsl.AtomicPureOp.cost, PNat.val_ofNat]
  omega

theorem honestExchangeFailsAtomicC_cost {Γ : List (Ty ASig)}
    (seedE : Expr AOps Γ BV512) (randE : Expr AOps Γ BV256) :
    (honestExchangeFailsAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) seedE randE).cost ≤
      seedE.cost + randE.cost + 15160000 := by
  rdsl_ub_step! using [issue1275FixEsC_cost, SimFig8State.cost_sOpPure, SimFig8State.cost_sOpSpqr]
  dsimp only [BV512, BV256]; omega

theorem stepKemFailSendAtomicC_cost (q : ℕ) {Γ : List (Ty ASig)}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) :
    (stepKemFailSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) q trE qBE rqE).cost ≤
      trE.cost + qBE.cost + rqE.cost + 4 * q + 15180000 := by
  rdsl_ub! using [honestExchangeFailsAtomicC_cost, SimFig8State.cost_sOpPure,
    SimFig8State.cost_sOpSpqr]

end CostAndDescBounds

end Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost
