/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
public import LibsignalBinary.Specifications.LibsignalSpqrV1.KemFailFind
public import Computational.Proofs.ReductionDsl.Size -- proof-setup: allow-public-import
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# ML-KEM Honest-Exchange-Failure Combinators over `atomicSessionOps`

Defines `issue1275FixEsPolyC` and `honestExchangeFailsPolyC` over `atomicSessionOps`, together
with their query, cost, size, and evaluation characterizations.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp iterM bits
  atomicSig atomicPureOps atomicSpqrKemOps atomicSessionOps
  AtomicPureOp AtomicSpqrKemOp B BV256 BV512)
open CryptoGames.CKA (DHFun)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (keyToBytesVec32)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes coinBytes_length
  issue1275NeedsFlip swapAdjacentPairs flipEndiannessOfEncapsulationStateBytes
  potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes)
open CryptoVerification.E2E (Bytes)

section Definitions

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

@[expose] def sessPureE {Γ : List (Ty ASig)} (o : AtomicPureOp) (e : Expr AOps Γ (o.dom ℓ Pt)) :
    Expr AOps Γ (o.cod ℓ Pt) :=
  ReductionDsl.Expr.op (O := AOps) (Sum.inl (Sum.inl (Sum.inl (Sum.inl o)))) e

@[expose] def sessSpqrE {Γ : List (Ty ASig)} (o : AtomicSpqrKemOp) (e : Expr AOps Γ (o.dom ℓ Pt)) :
    Expr AOps Γ (o.cod ℓ Pt) :=
  ReductionDsl.Expr.op (O := AOps) (Sum.inr o) e

@[expose] def boolOrE {Γ : List (Ty ASig)} (a b : Expr AOps Γ .bool) : Expr AOps Γ .bool :=
  .ite a (.bool true) b

@[expose] def bytes2EqLitE {Γ : List (Ty ASig)} (x : Expr AOps Γ (B 2)) (b0 b1 : BitVec 8) :
    Expr AOps Γ .bool :=
  sessPureE (.bytesEq 2 2) (.pair x (sessPureE (.bytesLit 2 [b0, b1]) .unit))

@[expose] def issue1275ScanStepPolyE {Γ : List (Ty ASig)} :
    Expr AOps (.prod (B 512) (.opt .bool) :: Γ) (.prod (B 512) (.opt .bool)) :=
  let rem : Expr AOps (.prod (B 512) (.opt .bool) :: Γ) (B 512) := .fst .v0
  .caseOpt (.snd .v0)
    (.ite (.lt (.nat 1) (sessPureE (.bytesLen 512) rem))
      (.letE (sessPureE (.bytesTakeK 512 2) rem)
        (let p2 : Expr AOps (B 2 :: .prod (B 512) (.opt .bool) :: Γ) (B 2) := .v0
         let rem1 : Expr AOps (B 2 :: .prod (B 512) (.opt .bool) :: Γ) (B 512) := .fst .v1
         let b2eq := bytes2EqLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
           (encT := encT) (decT := decT) (lam := lam) p2
         let isCont := boolOrE (b2eq 0x00#8 0x00#8) (b2eq 0xff#8 0xff#8)
         let isFlip := boolOrE (b2eq 0x00#8 0x01#8)
           (boolOrE (b2eq 0x00#8 0x02#8) (b2eq 0xff#8 0xfe#8))
         .ite isCont
           (.pair (sessPureE (.bytesDrop 512) (.pair (.nat 2) rem1)) .none)
           (.pair rem1 (.some isFlip))))
      (.pair rem (.some (.bool false))))
    .v1

@[expose] def swapPairsStep64E {Γ : List (Ty ASig)} :
    Expr AOps (.prod (B 64) (B 64) :: Γ) (.prod (B 64) (B 64)) :=
  let rem : Expr AOps (.prod (B 64) (B 64) :: Γ) (B 64) := .fst .v0
  let acc : Expr AOps (.prod (B 64) (B 64) :: Γ) (B 64) := .snd .v0
  .ite (.lt (.nat 1) (sessPureE (.bytesLen 64) rem))
    (let b0 := sessPureE (.bytesTakeK 64 1) rem
     let b1 := sessPureE (.bytesTakeK 64 1) (sessPureE (.bytesDrop 64) (.pair (.nat 1) rem))
     let swapped2 : Expr AOps _ (B 2) := sessPureE (.bytesCat 1 1) (.pair b1 b0)
     let rem' := sessPureE (.bytesDrop 64) (.pair (.nat 2) rem)
     let acc' := sessPureE (.bytesTakeK 66 64) (sessPureE (.bytesCat 64 2) (.pair acc swapped2))
     .pair rem' acc')
    .v0

@[expose] def swapChunk64StepC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} {Γ : List (Ty ASig)} :
    Comp AOps I (.prod (B 2048) (B 2048) :: Γ) (.prod (B 2048) (B 2048)) :=
  .ite (.lt (.nat 63) (sessPureE (.bytesLen 2048) (.fst .v0)))
    (.bind
      (.iter 32
        (.pair (sessPureE (.bytesTakeK 2048 64) (.fst .v0)) (sessPureE (.bytesLit 64 []) .unit))
        (.ret (swapPairsStep64E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam))))
      (.ret
        (.pair
          (sessPureE (.bytesDrop 2048) (.pair (.nat 64) (.fst .v1)))
          (sessPureE (.bytesTakeK 2112 2048)
            (sessPureE (.bytesCat 2048 64) (.pair (.snd .v1) (.snd .v0)))))))
    (.ret .v0)

/-- Compute `(potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes es).getD es` for `es`
of length `2080`. -/
@[expose] def issue1275FixEsPolyC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (esE : Expr AOps Γ (B 2080)) :
    Comp AOps I Γ (B 2080) :=
  .bind (.ret esE)
    (let errSlice : Expr AOps (B 2080 :: Γ) (B 512) :=
       sessPureE (.bytesTakeK 2080 512) (sessPureE (.bytesDrop 2080) (.pair (.nat 1536) .v0))
     .bind
       (.iter 256 (.pair errSlice .none)
         (.ret (issue1275ScanStepPolyE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
           (encT := encT) (decT := decT) (lam := lam))))
       (let needsFlip : Expr AOps (.prod (B 512) (.opt .bool) :: B 2080 :: Γ) .bool :=
          .caseOpt (.snd .v0) (.bool false) .v0
        .ite needsFlip
          (let initSwap : Expr AOps _ (.prod (B 2048) (B 2048)) :=
             .pair (sessPureE (.bytesTakeK 2080 2048) .v1) (sessPureE (.bytesLit 2048 []) .unit)
           .bind
             (.iter 32 initSwap
               (swapChunk64StepC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                 (encT := encT) (decT := decT) (lam := lam)))
             (let tail32 := sessPureE (.bytesTakeK 2080 32)
                (sessPureE (.bytesDrop 2080) (.pair (.nat 2048) .v2))
              .ret (sessPureE (.bytesCat 2048 32) (.pair (.snd .v0) tail32))))
          (.ret .v1)))

@[expose] def honestExchangeFailsPolyC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (seedE : Expr AOps Γ BV512) (randE : Expr AOps Γ BV256) :
    Comp AOps I Γ .bool :=
  .bind (.ret (.pair (sessSpqrE .kem768FromSeed seedE) randE))
    (let hdr1 := Expr.fst (.fst .v0)
     let rand1 := Expr.snd .v0
     .caseOpt (sessSpqrE .kem768Encaps1 (.pair hdr1 rand1))
       (.ret (.bool true))
       (let hdr2 := Expr.fst (.fst .v1)
        let ek2 := Expr.fst (.snd (.fst .v1))
        let es2 := Expr.fst (.snd .v0)
        .ite (.not (sessSpqrE .kem768ValidPk (.pair hdr2 ek2)))
          (.ret (.bool true))
          (.bind
            (issue1275FixEsPolyC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) es2)
            (let ek3 := Expr.fst (.snd (.fst .v2))
             .ret
               (Expr.caseOpt (sessSpqrE .kem768Encaps2 (.pair .v0 ek3))
                 (.bool true)
                 (Expr.caseOpt
                   (sessSpqrE .kem768Decaps (.pair (.snd (.snd (.fst .v3))) (.pair (.fst .v2) .v0)))
                   (.bool true)
                   (.not (sessPureE .bv256Eq (.pair .v0 (.snd (.snd .v3)))))))))))

end Definitions

/-! ## Pure characterization -/

theorem tapePairFails_coinBytes_eq (K : MlKem) (r₁ r₂ : BitVec 512) :
    K.tapePairFails (coinBytes r₁) (coinBytes r₂) =
      K.honestExchangeFails ⟨coinBytes r₁, coinBytes_length r₁⟩
        ⟨(coinBytes r₂).take 32, by simp [coinBytes_length r₂]⟩ := by
  unfold MlKem.tapePairFails
  simp [coinBytes_length r₁, coinBytes_length r₂]

/-! ## Query, cost, and size bounds -/

section CostAndSizeBounds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

@[simp] theorem eval_sessPureE {Γ : List (Ty ASig)} (o : AtomicPureOp)
    (e : Expr AOps Γ (o.dom ℓ Pt)) (ρ : Env Γ) :
    (sessPureE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) o e).eval ρ = AtomicPureOp.eval ℓ Pt o (e.eval ρ) := rfl

@[simp] theorem cost_sessPureE {Γ : List (Ty ASig)} (o : AtomicPureOp)
    (e : Expr AOps Γ (o.dom ℓ Pt)) :
    (sessPureE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) o e).cost = e.cost + AtomicPureOp.cost ℓ o := rfl

@[simp] theorem size_sessPureE {Γ : List (Ty ASig)} (o : AtomicPureOp)
    (e : Expr AOps Γ (o.dom ℓ Pt)) :
    (sessPureE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) o e).size = e.size + o.opSize + 1 := rfl

@[simp] theorem eval_sessSpqrE {Γ : List (Ty ASig)} (o : AtomicSpqrKemOp)
    (e : Expr AOps Γ (o.dom ℓ Pt)) (ρ : Env Γ) :
    (sessSpqrE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) o e).eval ρ = AtomicSpqrKemOp.eval ℓ Pt C K o (e.eval ρ) := rfl

@[simp] theorem cost_sessSpqrE {Γ : List (Ty ASig)} (o : AtomicSpqrKemOp)
    (e : Expr AOps Γ (o.dom ℓ Pt)) :
    (sessSpqrE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) o e).cost = e.cost + AtomicSpqrKemOp.cost o := rfl

@[simp] theorem size_sessSpqrE {Γ : List (Ty ASig)} (o : AtomicSpqrKemOp)
    (e : Expr AOps Γ (o.dom ℓ Pt)) :
    (sessSpqrE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) o e).size = e.size + 1 := rfl

@[simp] theorem swapChunk64StepC_queries_zero {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (swapChunk64StepC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)).queries w ws = 0 := by
  simp [swapChunk64StepC, Comp.queries]

@[simp] theorem issue1275FixEsPolyC_queries_zero {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (esE : Expr AOps Γ (B 2080)) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (issue1275FixEsPolyC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) esE).queries w ws = 0 := by
  simp [issue1275FixEsPolyC, Comp.queries]

@[simp] theorem honestExchangeFailsPolyC_queries_zero {ι : Type} {T : OracleSpec ι}
    {I : Iface ASig T} {Γ : List (Ty ASig)}
    (seedE : Expr AOps Γ BV512) (randE : Expr AOps Γ BV256)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (honestExchangeFailsPolyC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) seedE randE).queries w ws = 0 := by
  simp [honestExchangeFailsPolyC, Comp.queries]

private theorem hopCost (o : AtomicPureOp) :
    (AOps).cost (.inl (.inl (.inl (.inl o)))) = o.cost ℓ := rfl

private theorem hopSize (o : AtomicPureOp) :
    (AOps).opSize (.inl (.inl (.inl (.inl o)))) = o.opSize := rfl

private theorem issue1275ScanStepPolyE_cost {Γ : List (Ty ASig)} :
    (issue1275ScanStepPolyE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)).cost = 1096 := by
  have hp2 : ((2 : ℕ+) : ℕ) = 2 := rfl; have hp512 : ((512 : ℕ+) : ℕ) = 512 := rfl
  simp only [issue1275ScanStepPolyE, bytes2EqLitE, boolOrE, cost_sessPureE,
    Expr.cost, AtomicPureOp.cost, Expr.v0, Expr.v1, List.length_cons, List.length_nil,
    hp2, hp512]; decide

private theorem swapPairsStep64E_cost {Γ : List (Ty ASig)} :
    (swapPairsStep64E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)).cost ≤ 489 := by
  have hb64 : bits 64 = 7 := by decide
  rdsl_ub_step [swapPairsStep64E, sessPureE, AtomicPureOp.cost] using [hopCost]
  simp only [PNat.val_ofNat, hb64]; omega

private theorem swapChunk64StepC_cost {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} :
    (swapChunk64StepC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)).cost ≤ 26320 := by
  have hb2048 : bits 2048 = 12 := by decide
  rdsl_ub_step [swapChunk64StepC, sessPureE, AtomicPureOp.cost]
    using [swapPairsStep64E_cost, hopCost]
  simp only [PNat.val_ofNat, List.length_nil, hb2048]; omega

private theorem issue1275FixEsPolyC_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (esE : Expr AOps Γ (B 2080)) :
    (issue1275FixEsPolyC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) esE).cost ≤ esE.cost + 1148000 := by
  rdsl_ub_step [issue1275FixEsPolyC, sessPureE, AtomicPureOp.cost]
    using [issue1275ScanStepPolyE_cost, swapChunk64StepC_cost, hopCost]
  simp only [PNat.val_ofNat, List.length_nil]; omega

theorem honestExchangeFailsPolyC_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (seedE : Expr AOps Γ BV512) (randE : Expr AOps Γ BV256) :
    (honestExchangeFailsPolyC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) seedE randE).cost ≤
      seedE.cost + randE.cost + 1149000 := by
  have hfix := issue1275FixEsPolyC_cost_le (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (Γ := .prod (B 960) (.prod (B 2080) BV256) ::
      .prod (AtomicSpqrKemOp.kem768FromSeed.cod ℓ Pt) BV256 :: Γ) (.fst (.snd .v0))
  simp only [honestExchangeFailsPolyC, Comp.cost, cost_sessSpqrE, cost_sessPureE,
    AtomicSpqrKemOp.cost, AtomicPureOp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hfix ⊢
  omega

private theorem issue1275ScanStepPolyE_size {Γ : List (Ty ASig)} :
    (issue1275ScanStepPolyE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)).size ≤ 78 := by
  rdsl_ub_step [issue1275ScanStepPolyE, bytes2EqLitE, boolOrE, sessPureE, AtomicPureOp.opSize]
    using [hopSize]
  simp only [List.length_cons, List.length_nil]; omega

private theorem swapPairsStep64E_size {Γ : List (Ty ASig)} :
    (swapPairsStep64E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)).size ≤ 33 := by
  rdsl_ub [swapPairsStep64E, sessPureE, AtomicPureOp.opSize] using [hopSize]

private theorem swapChunk64StepC_size {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} :
    (swapChunk64StepC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)).size ≤ 82 := by
  rdsl_ub_step [swapChunk64StepC, sessPureE, AtomicPureOp.opSize]
    using [swapPairsStep64E_size, hopSize]
  simp only [List.length_nil]; omega

private theorem issue1275FixEsPolyC_size_le {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (esE : Expr AOps Γ (B 2080)) :
    (issue1275FixEsPolyC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) esE).size ≤ esE.size + 235 := by
  rdsl_ub_step [issue1275FixEsPolyC, sessPureE, AtomicPureOp.opSize]
    using [issue1275ScanStepPolyE_size, swapChunk64StepC_size, hopSize]
  simp only [List.length_nil]; omega

theorem honestExchangeFailsPolyC_size_le {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (seedE : Expr AOps Γ BV512) (randE : Expr AOps Γ BV256) :
    (honestExchangeFailsPolyC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) seedE randE).size ≤
      seedE.size + randE.size + 300 := by
  rdsl_ub [honestExchangeFailsPolyC, AtomicPureOp.opSize]
    using [issue1275FixEsPolyC_size_le, size_sessSpqrE, size_sessPureE]

end CostAndSizeBounds

/-! ## Evaluation semantics -/

section EvalProofs

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

theorem iterM_pure_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (f : α → α) (n : ℕ) (a : α) :
    iterM (fun x => (pure (f x) : m α)) n a = pure (f^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [iterM, ih, Function.iterate_succ_apply]

private def pack16 (b0 b1 : BitVec 8) : BitVec 16 :=
  (b1.zeroExtend 16 <<< 8) ||| b0.zeroExtend 16

private theorem pack16_beq (a0 a1 b0 b1 : BitVec 8) :
    (pack16 a0 a1 == pack16 b0 b1) = ([a0, a1] == [b0, b1]) := by
  have hExt : ∀ c0 c1 : BitVec 8,
      (pack16 c0 c1).extractLsb' 0 8 = c0 ∧ (pack16 c0 c1).extractLsb' 8 8 = c1 := fun c0 c1 =>
    ⟨BitVec.eq_of_getLsbD_eq fun i hi => by simp [pack16, hi]; omega,
     BitVec.eq_of_getLsbD_eq fun i hi => by
       have h16 : 8 + i < 16 := by omega
       have h8 : ¬ (8 + i < 8) := by omega
       simp [pack16, hi, h16, h8]⟩
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, List.cons.injEq, and_true]
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h0, h1⟩ => h0 ▸ h1 ▸ rfl⟩
  · simpa [(hExt a0 a1).1, (hExt b0 b1).1] using congrArg (·.extractLsb' 0 8) h
  · simpa [(hExt a0 a1).2, (hExt b0 b1).2] using congrArg (·.extractLsb' 8 8) h

@[expose] def issue1275ScanStepFn : Bytes × Option Bool → Bytes × Option Bool
  | (rem, some b) => (rem, some b)
  | (rem, none) =>
    if 1 < rem.length then
      let p2 := rem.take 2
      let isCont := (p2 == [0x00#8, 0x00#8]) || (p2 == [0xff#8, 0xff#8])
      let isFlip := (p2 == [0x00#8, 0x01#8]) || ((p2 == [0x00#8, 0x02#8]) || (p2 == [0xff#8, 0xfe#8]))
      if isCont then (rem.drop 2, none) else (rem, some isFlip)
    else (rem, some false)

private theorem issue1275ScanStepPolyE_eval {Γ : List (Ty ASig)} (ρ : Env Γ)
    (st : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 512) (Ty.opt .bool)).denote) :
    (issue1275ScanStepPolyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam)).eval (.cons st ρ) = issue1275ScanStepFn st := by
  have hOr (a b : Bool) : (if a = true then true else b) = (a || b) := by cases a <;> rfl
  rcases st with ⟨rem, _ | b⟩
  · by_cases hlen : 1 < rem.length
    · simp only [issue1275ScanStepPolyE, issue1275ScanStepFn, bytes2EqLitE, boolOrE, Expr.eval,
        Expr.v0, Expr.v1, Env.get, eval_sessPureE, AtomicPureOp.eval, hlen, decide_true,
        ↓reduceIte, hOr]; rfl
    · simp only [issue1275ScanStepPolyE, issue1275ScanStepFn, Expr.eval, Expr.v0, Env.get,
        eval_sessPureE, AtomicPureOp.eval, hlen, decide_false, Bool.false_eq_true, ↓reduceIte]
  · rfl

private theorem issue1275ScanStepFn_iter_some (n : ℕ) (rem : Bytes) (b : Bool) :
    issue1275ScanStepFn^[n] (rem, some b) = (rem, some b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, issue1275ScanStepFn, ih]

private theorem issue1275_two_byte_step (b0 b1 : BitVec 8) (rest : Bytes) :
    let p2 := [b0, b1]
    let isCont := (p2 == [0x00#8, 0x00#8]) || (p2 == [0xff#8, 0xff#8])
    let isFlip := (p2 == [0x00#8, 0x01#8]) ||
      ((p2 == [0x00#8, 0x02#8]) || (p2 == [0xff#8, 0xfe#8]))
    issue1275NeedsFlip (b0 :: b1 :: rest) =
      if isCont then issue1275NeedsFlip rest else isFlip := by
  dsimp only
  rw [issue1275NeedsFlip]
  change (let w := pack16 b0 b1
    if (w == pack16 0x00#8 0x00#8 || w == pack16 0xff#8 0xff#8) = true then _
    else if (w == pack16 0x01#8 0x00#8 || w == pack16 0x02#8 0x00#8 ||
      w == pack16 0xfe#8 0xff#8) = true then false
    else if (w == pack16 0x00#8 0x01#8 || w == pack16 0x00#8 0x02#8 ||
      w == pack16 0xff#8 0xfe#8) = true then true
    else false) = _
  simp only [pack16_beq]
  cases hc : ([b0, b1] == [0x00#8, 0x00#8] || [b0, b1] == [0xff#8, 0xff#8])
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hf : ([b0, b1] == [0x00#8, 0x01#8] ||
        ([b0, b1] == [0x00#8, 0x02#8] || [b0, b1] == [0xff#8, 0xfe#8])) = true
    · simp only [Bool.or_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hf
      clear hc; rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · have hf'' : ([b0, b1] == [0x00#8, 0x01#8] ||
          ([b0, b1] == [0x00#8, 0x02#8] || [b0, b1] == [0xff#8, 0xfe#8])) = false :=
        Bool.eq_false_iff.mpr hf
      have hf' : ([b0, b1] == [0x00#8, 0x01#8] || [b0, b1] == [0x00#8, 0x02#8] ||
          [b0, b1] == [0xff#8, 0xfe#8]) = false := by
        simpa [Bool.or_assoc] using hf''
      rw [hf', hf'']
      cases ([b0, b1] == [0x01#8, 0x00#8] || [b0, b1] == [0x02#8, 0x00#8] ||
        [b0, b1] == [0xfe#8, 0xff#8]) <;> rfl
  · rfl

theorem issue1275ScanStepFn_iter_none (n : ℕ) :
    ∀ (rem : Bytes), rem.length ≤ 2 * n →
      ((issue1275ScanStepFn^[n] (rem, none)).2).getD false = issue1275NeedsFlip rem := by
  induction n with
  | zero =>
    rintro (_ | _) hlen
    · rfl
    · simp at hlen
  | succ n ih =>
    intro rem hlen
    rw [Function.iterate_succ_apply]
    rcases rem with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · simp [issue1275ScanStepFn, issue1275ScanStepFn_iter_some, issue1275NeedsFlip]
    · simp [issue1275ScanStepFn, issue1275ScanStepFn_iter_some, issue1275NeedsFlip]
    · have hgt : 1 < (b0 :: b1 :: rest).length := by simp
      have hrest : rest.length ≤ 2 * n := by simp at hlen; omega
      rw [issue1275_two_byte_step b0 b1 rest]
      simp only [issue1275ScanStepFn, hgt, ↓reduceIte, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero]
      split
      · exact ih rest hrest
      · rw [issue1275ScanStepFn_iter_some]; rfl

@[expose] def swapPairsStep64Fn : Bytes × Bytes → Bytes × Bytes
  | (rem, acc) =>
    if 1 < rem.length then
      (rem.drop 2, (acc ++ ((rem.drop 1).take 1 ++ rem.take 1)).take 64)
    else (rem, acc)

private theorem swapPairsStep64E_eval {Γ : List (Ty ASig)} (ρ : Env Γ)
    (st : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 64) (B (ℓ := ℓ) (Pt := Pt) 64)).denote) :
    (swapPairsStep64E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam)).eval (.cons st ρ) = swapPairsStep64Fn st := by
  rcases st with ⟨rem, acc⟩
  by_cases hlen : 1 < rem.length <;>
    (simp only [swapPairsStep64E, swapPairsStep64Fn, Expr.eval, Expr.v0, Env.get,
      eval_sessPureE, AtomicPureOp.eval, hlen, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte]; try rfl)

theorem swapAdjacentPairs_length :
    ∀ xs : Bytes, (swapAdjacentPairs xs).length = xs.length
  | [] | [_] => rfl
  | _ :: _ :: rest => by simp [swapAdjacentPairs, swapAdjacentPairs_length rest]

private theorem swapAdjacentPairs_append_two_mul (k : ℕ) :
    ∀ (u v : Bytes), u.length = 2 * k →
      swapAdjacentPairs (u ++ v) = swapAdjacentPairs u ++ swapAdjacentPairs v := by
  induction k with
  | zero => rintro (_ | _) v hlen <;> simp_all [swapAdjacentPairs]
  | succ k ih =>
    rintro (_ | ⟨b0, _ | ⟨b1, rest⟩⟩) v hlen
    · simp at hlen
    · simp at hlen; omega
    · simp [swapAdjacentPairs, ih rest v (by simp at hlen; omega)]

theorem swapPairsStep64Fn_iter (n : ℕ) :
    ∀ (rem acc : Bytes), rem.length = 2 * n → acc.length + 2 * n ≤ 64 →
      swapPairsStep64Fn^[n] (rem, acc) = ([], acc ++ swapAdjacentPairs rem) := by
  induction n with
  | zero => rintro (_ | _) acc hlen _ <;> simp_all [swapAdjacentPairs]
  | succ n ih =>
    rintro (_ | ⟨b0, _ | ⟨b1, rest⟩⟩) acc hlen hacc
    · simp at hlen
    · simp at hlen; omega
    · have hgt : 1 < (b0 :: b1 :: rest).length := by simp
      have htk : (acc ++ [b1, b0]).take 64 = acc ++ [b1, b0] :=
        List.take_of_length_le (by simp; omega)
      rw [Function.iterate_succ_apply]
      simp only [swapPairsStep64Fn, hgt, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero]
      change swapPairsStep64Fn^[n] (rest, (acc ++ [b1, b0]).take 64) = _
      rw [htk, ih rest (acc ++ [b1, b0]) (by simp at hlen; omega) (by simp; omega)]
      simp [swapAdjacentPairs, List.append_assoc]

@[expose] def swapChunk64StepFn : Bytes × Bytes → Bytes × Bytes
  | (rem, acc) =>
    if 63 < rem.length then
      (rem.drop 64, (acc ++ swapAdjacentPairs (rem.take 64)).take 2048)
    else (rem, acc)

private theorem swapChunk64StepC_eval {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (ρ : Env Γ)
    (st : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 2048) (B (ℓ := ℓ) (Pt := Pt) 2048)).denote) :
    (swapChunk64StepC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam)).eval (.cons st ρ) = pure (swapChunk64StepFn st) := by
  rcases st with ⟨rem, acc⟩
  have hp64 : ((64 : ℕ+) : ℕ) = 64 := rfl
  by_cases hlen : 63 < rem.length
  · simp only [swapChunk64StepC, swapChunk64StepFn, Comp.eval, Expr.eval,
      Expr.v0, Expr.v1, Env.get, eval_sessPureE, AtomicPureOp.eval,
      hp64, hlen, decide_true, ↓reduceIte]
    have hInner :
        iterM (m := OracleComp T)
          (fun a => pure ((swapPairsStep64E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)).eval
            (.cons a (Env.cons (t := .prod (B (ℓ := ℓ) (Pt := Pt) 2048)
              (B (ℓ := ℓ) (Pt := Pt) 2048)) (rem, acc) ρ))))
          32 (rem.take 64, []) =
        pure (swapPairsStep64Fn^[32] (rem.take 64, [])) := by
      simp only [swapPairsStep64E_eval]; exact iterM_pure_eq swapPairsStep64Fn 32 _
    rw [hInner, pure_bind, swapPairsStep64Fn_iter 32 (rem.take 64) [] (by simp; omega) (by simp)]
    simp only [sessPureE, Expr.eval, Env.get]
    dsimp only [atomicSessionOps, _root_.ReductionDsl.atomicFig8Ops,
      _root_.ReductionDsl.atomicFsOps, _root_.ReductionDsl.atomicPureOps,
      Ops.sum, AtomicPureOp.eval]
    simp
  · simp only [swapChunk64StepC, swapChunk64StepFn, Comp.eval, Expr.eval,
      Expr.v0, Env.get, eval_sessPureE, AtomicPureOp.eval,
      hlen, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem swapChunk64StepFn_iter (m : ℕ) :
    ∀ (rem acc : Bytes), rem.length = 64 * m → acc.length + 64 * m ≤ 2048 →
      swapChunk64StepFn^[m] (rem, acc) = ([], acc ++ swapAdjacentPairs rem) := by
  induction m with
  | zero => rintro (_ | _) acc hlen _ <;> simp_all [swapAdjacentPairs]
  | succ m ih =>
    intro rem acc hlen hacc
    have hgt : 63 < rem.length := by omega
    have hu : (rem.take 64).length = 2 * 32 := by simp; omega
    have hsu : (swapAdjacentPairs (rem.take 64)).length = 64 := by
      rw [swapAdjacentPairs_length]; omega
    have htk : (acc ++ swapAdjacentPairs (rem.take 64)).take 2048 =
        acc ++ swapAdjacentPairs (rem.take 64) :=
      List.take_of_length_le (by simp [hsu]; omega)
    rw [Function.iterate_succ_apply]
    simp only [swapChunk64StepFn, hgt, ↓reduceIte, htk]
    rw [ih (rem.drop 64) (acc ++ swapAdjacentPairs (rem.take 64)) (by simp; omega)
      (by simp [hsu]; omega)]
    rw [List.append_assoc, ← swapAdjacentPairs_append_two_mul 32 (rem.take 64) (rem.drop 64) hu,
      List.take_append_drop]

private theorem issue1275FixEsPolyC_eval {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (esE : Expr AOps Γ (B 2080)) (ρ : Env Γ) (es : Bytes)
    (hes : esE.eval ρ = es) (hlen : es.length = 2080) :
    (issue1275FixEsPolyC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) esE).eval ρ =
      pure ((potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes es).getD es) := by
  let esD : (B (ℓ := ℓ) (Pt := Pt) 2080).denote := es
  have hes' : esE.eval ρ = esD := hes
  have hp512 : ((512 : ℕ+) : ℕ) = 512 := rfl
  have hp2048 : ((2048 : ℕ+) : ℕ) = 2048 := rfl
  simp only [issue1275FixEsPolyC, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get, hes',
    eval_sessPureE, AtomicPureOp.eval, hp512, hp2048, pure_bind]
  have hIter1 :
      iterM (m := OracleComp T)
        (fun a => pure ((issue1275ScanStepPolyE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)).eval (.cons a (.cons esD ρ))))
        256 ((esD.drop 1536).take 512, none) =
      pure (issue1275ScanStepFn^[256] ((esD.drop 1536).take 512, none)) := by
    simp only [issue1275ScanStepPolyE_eval]; exact iterM_pure_eq issue1275ScanStepFn 256 _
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
            (fun a => (swapChunk64StepC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam)).eval
              (.cons a (Env.cons (t := .prod (B (ℓ := ℓ) (Pt := Pt) 512) (.opt .bool))
                (remS, some true) (.cons esD ρ))))
            32 (esD.take 2048, []) =
          pure (swapChunk64StepFn^[32] (esD.take 2048, [])) := by
        simp only [swapChunk64StepC_eval]; exact iterM_pure_eq swapChunk64StepFn 32 _
      rw [hIter2, pure_bind]
      simp only [sessPureE, Expr.eval, Env.get, Expr.v2,
        swapChunk64StepFn_iter 32 (esD.take 2048) [] (by simp [esD, hlen]) (by simp)]
      dsimp only [atomicSessionOps, _root_.ReductionDsl.atomicFig8Ops,
        _root_.ReductionDsl.atomicFsOps, _root_.ReductionDsl.atomicPureOps,
        Ops.sum, AtomicPureOp.eval]
      simp [potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes,
        flipEndiannessOfEncapsulationStateBytes,
        show 2080 - 32 - 1536 = 512 by decide, show 2080 - 32 = 2048 by decide,
        List.take_of_length_le (show (es.drop 2048).length ≤ 32 by simp [hlen]),
        ← hScan, esD, hlen]

private theorem issue1275_except_eq (es : Bytes) (hlen : es.length = 2080) :
    CryptoVerification.LibsignalSpqrV1.potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275 es =
      .ok (potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes es) ∧
    ((potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes es).getD es).length = 2080 := by
  unfold CryptoVerification.LibsignalSpqrV1.potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275
    potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes
    CryptoVerification.LibsignalSpqrV1.flip_endianness_of_encapsulation_state
  have hNe : (es.length != CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_STATE_SIZE) = false := by
    simp [CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_STATE_SIZE, hlen]
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]
  cases issue1275NeedsFlip ((es.drop 1536).take (2080 - 32 - 1536))
  · exact ⟨rfl, hlen⟩
  · simp [flipEndiannessOfEncapsulationStateBytes, swapAdjacentPairs_length, hlen]; rfl

private theorem extractLsb'_bytesToKey32 (bs : List (BitVec 8)) (j : ℕ)
    (hj : j < bs.length) (h32 : j < 32) :
    (bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    cases j with
    | zero =>
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h256 : i < 256 := by omega
      simp [bytesToKey32, hi, h256]
    | succ j =>
      have hstep : ((bytesToKey32 rest <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * (j + 1)) 8 =
          (bytesToKey32 rest).extractLsb' (8 * j) 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
        have h1 : ¬ (8 * (j + 1) + i < 8) := by omega
        have h2 : 8 * (j + 1) + i < 256 := by omega
        have h3 : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
        have hb : b.getLsbD (8 * (j + 1) + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [h1, h2, h3, hb]
      rw [show bytesToKey32 (b :: rest) = (bytesToKey32 rest <<< 8) ||| b.zeroExtend 256 from rfl,
        hstep, List.getElem_cons_succ]
      exact ih j (by simpa using hj) (by omega)

private theorem bytesToKey32_beq_iff {a b : Bytes} (ha : a.length = 32) (hb : b.length = 32) :
    (!(bytesToKey32 a == bytesToKey32 b)) = decide (a ≠ b) := by
  have hInv : ∀ bs : Bytes, bs.length = 32 → keyToBytes32 (bytesToKey32 bs) = bs := fun bs h =>
    List.ext_getElem (by simp [keyToBytes32, h]) fun j _ h2 => by
      simp only [keyToBytes32, List.getElem_ofFn]
      exact extractLsb'_bytesToKey32 bs j h2 (by omega)
  suffices h : (bytesToKey32 a = bytesToKey32 b) ↔ a = b by
    by_cases hab : a = b <;> simp [hab, h]
  exact ⟨fun heq => by rw [← hInv a ha, heq, hInv b hb], fun h => by rw [h]⟩

theorem honestExchangeFails_eval_core {ι : Type} {T : OracleSpec ι} (K : MlKem)
    (seed : BitVec 512) (rand : BitVec 256)
    (fixC : Bytes → Bytes → Bytes → (Bytes × Bytes × BitVec 256) → OracleComp T Bytes)
    (hFix : ∀ hdr ek dk ct1 es ssB, es.length = 2080 →
      fixC hdr ek dk (ct1, es, ssB) =
        pure ((potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes es).getD es)) :
    (match
        Option.map (fun x => (x.1.toList, x.2.1.toList, bytesToKey32 x.2.2.toList))
          (K.encaps1 (K.fromSeed ⟨coinBytes seed, coinBytes_length seed⟩).1.toList (keyToBytesVec32 rand)) with
      | none => pure true
      | some x =>
        if (!K.validPkBytes (K.fromSeed ⟨coinBytes seed, coinBytes_length seed⟩).1.toList
            (K.fromSeed ⟨coinBytes seed, coinBytes_length seed⟩).2.1.toList) = true then pure true
        else do
          let es' ← fixC
            (K.fromSeed ⟨coinBytes seed, coinBytes_length seed⟩).1.toList
            (K.fromSeed ⟨coinBytes seed, coinBytes_length seed⟩).2.1.toList
            (K.fromSeed ⟨coinBytes seed, coinBytes_length seed⟩).2.2.toList x
          pure
            (match
                if h1 : es'.length = 2080 then
                  if h2 : (K.fromSeed ⟨coinBytes seed, coinBytes_length seed⟩).2.1.toList.length = 1152 then
                    some (K.encaps2 ⟨es', h1⟩
                      ⟨(K.fromSeed ⟨coinBytes seed, coinBytes_length seed⟩).2.1.toList, h2⟩).toList
                  else none
                else none with
              | none => true
              | some ct2 =>
                match
                  if h1 : (K.fromSeed ⟨coinBytes seed, coinBytes_length seed⟩).2.2.toList.length = 2400 then
                    if h2 : x.1.length = 960 then
                      if h3 : ct2.length = 128 then
                        some (bytesToKey32 (K.decaps
                          ⟨(K.fromSeed ⟨coinBytes seed, coinBytes_length seed⟩).2.2.toList, h1⟩
                          ⟨x.1, h2⟩ ⟨ct2, h3⟩).toList)
                      else none
                    else none
                  else none with
                | none => true
                | some ssA => !(ssA == x.2.2))) =
      pure (K.honestExchangeFails ⟨coinBytes seed, coinBytes_length seed⟩ (keyToBytesVec32 rand)) := by
  set seedVec : List.Vector (BitVec 8) 64 := ⟨coinBytes seed, coinBytes_length seed⟩
  set mVec : List.Vector (BitVec 8) 32 := keyToBytesVec32 rand
  have hGen : CryptoVerification.LibsignalSpqrV1.generate K seedVec.toList =
      let (hdr, ek, dk) := K.fromSeed seedVec
      .ok ({ ek := ek.toList, dk := dk.toList, hdr := hdr.toList }, []) := by
    unfold CryptoVerification.LibsignalSpqrV1.generate
    rw [List.take_of_length_le (by simp [seedVec, coinBytes_length,
          CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE]),
        List.drop_eq_nil_of_le (by simp [seedVec, coinBytes_length,
          CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE])]
    simp [CryptoVerification.LibsignalSpqrV1.bytesToVector?,
      CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE, coinBytes_length, seedVec]
  unfold MlKem.honestExchangeFails
  rw [hGen]
  rcases hFrom : K.fromSeed seedVec with ⟨hdr, ek, dk⟩
  dsimp only
  have hEnc1Rhs : CryptoVerification.LibsignalSpqrV1.encaps1 K hdr.toList mVec.toList =
      match K.encaps1 hdr.toList mVec with
      | none => .error .encaps1Failed
      | some (ct1, es, ss) => .ok ((ct1.toList, es.toList, ss.toList), []) := by
    unfold CryptoVerification.LibsignalSpqrV1.encaps1
    rw [List.take_of_length_le (by simp [CryptoVerification.LibsignalSpqrV1.SHARED_SECRET_SIZE]),
        List.drop_eq_nil_of_le (by simp [CryptoVerification.LibsignalSpqrV1.SHARED_SECRET_SIZE])]
    simp only [CryptoVerification.LibsignalSpqrV1.bytesToVector?,
      CryptoVerification.LibsignalSpqrV1.SHARED_SECRET_SIZE, List.Vector.toList_length, ↓reduceDIte]
    generalize_proofs pf
    rw [show (⟨mVec.toList, pf⟩ : List.Vector (BitVec 8) 32) = mVec from Subtype.ext rfl]
    rcases K.encaps1 hdr.toList mVec with _ | ⟨ct1, es, ss⟩ <;> rfl
  rw [hEnc1Rhs]
  rcases hE1 : K.encaps1 hdr.toList mVec with _ | ⟨ct1, es, ssB⟩
  · rfl
  · simp only [Option.map_some, CryptoVerification.LibsignalSpqrV1.ek_matches_header]
    by_cases hPk : K.validPkBytes hdr.toList ek.toList = true
    · simp only [hPk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine Eq.trans (congrArg (· >>= _) (hFix _ _ _ _ _ _ es.2)) ?_
      rw [pure_bind]
      obtain ⟨hFixOk, hEs'Len⟩ := issue1275_except_eq es.toList es.2
      set es' := (potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes es.toList).getD es.toList
      have hVecEq {n : ℕ} (v : List.Vector (BitVec 8) n) (h : v.toList.length = n) :
          (⟨v.toList, h⟩ : List.Vector (BitVec 8) n) = v := Subtype.ext rfl
      have hEnc2Rhs : CryptoVerification.LibsignalSpqrV1.encaps2 K ek.toList es.toList =
          .ok (K.encaps2 ⟨es', hEs'Len⟩ ek).toList := by
        unfold CryptoVerification.LibsignalSpqrV1.encaps2
          CryptoVerification.LibsignalSpqrV1.bytesToVector?
        rw [hFixOk]; dsimp only [Bind.bind, Except.bind]
        rw [show (potentiallyFixStateIncorrectlyEncodedByLibcruxIssue1275Bytes es.toList).getD
          es.toList = es' from rfl]
        simp only [CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_STATE_SIZE,
          CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hEs'Len,
          List.Vector.toList_length, ↓reduceDIte]; rfl
      rw [hEnc2Rhs]; dsimp only
      set ct2 := K.encaps2 ⟨es', hEs'Len⟩ ek
      have hDecRhs : CryptoVerification.LibsignalSpqrV1.decaps K dk.toList ct1.toList ct2.toList =
          .ok (K.decaps dk ct1 ct2).toList := by
        unfold CryptoVerification.LibsignalSpqrV1.decaps
          CryptoVerification.LibsignalSpqrV1.bytesToVector?
        simp only [CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE,
          CryptoVerification.LibsignalSpqrV1.CIPHERTEXT2_SIZE,
          CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE,
          List.Vector.toList_length, ↓reduceDIte]; rfl
      rw [hDecRhs]; dsimp only
      simp only [hEs'Len, List.Vector.toList_length, ↓reduceDIte, hVecEq]
      exact congrArg pure (bytesToKey32_beq_iff (K.decaps dk ct1 ct2).2 ssB.2)
    · simp only [hPk, Bool.not_false, ↓reduceIte]

theorem honestExchangeFailsPolyC_eval {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {Γ : List (Ty ASig)} (seedE : Expr AOps Γ BV512) (randE : Expr AOps Γ BV256) (ρ : Env Γ)
    (seed : BitVec 512) (rand : BitVec 256)
    (hs : seedE.eval ρ = seed) (hr : randE.eval ρ = rand) :
    (honestExchangeFailsPolyC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) seedE randE).eval ρ =
      pure (K.honestExchangeFails ⟨coinBytes seed, coinBytes_length seed⟩ (keyToBytesVec32 rand)) := by
  simp only [honestExchangeFailsPolyC, Comp.eval, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get,
    hs, hr, eval_sessSpqrE, eval_sessPureE,
    AtomicSpqrKemOp.eval, AtomicPureOp.eval, pure_bind]
  refine Eq.trans ?_ (honestExchangeFails_eval_core K seed rand
    (fun hdr ek dk x =>
      (issue1275FixEsPolyC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (.fst (.snd .v0))).eval
        (Env.cons (t := .prod (B 960) (.prod (B 2080) BV256)) x
          (Env.cons (t := .prod (AtomicSpqrKemOp.kem768FromSeed.cod ℓ Pt) BV256) ((hdr, ek, dk), rand) ρ)))
    (fun _ _ _ _ es _ hlen => issue1275FixEsPolyC_eval _ _ es rfl hlen))
  cases K.encaps1 _ _ with
  | none => rfl
  | some _ =>
    simp only [Option.map_some, List.Vector.toList_length, ↓reduceDIte]
    split_ifs
    · rfl
    · refine bind_congr fun _ => congrArg pure ?_
      split_ifs <;> simp only [List.Vector.toList_length, ↓reduceDIte]

end EvalProofs

end Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
