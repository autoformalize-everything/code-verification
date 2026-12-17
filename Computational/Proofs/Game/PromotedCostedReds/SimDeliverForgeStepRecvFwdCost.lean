/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
import Computational.Proofs.ReductionDsl.Ratchet.LibsignalSimDF
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SpqrDesc
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Receive Pipeline Programs and Cost Bounds for `SimDeliverForge`

Defines the atomic `ReductionDsl` expressions and computations for the `SimDeliverForge` receive
pipeline over `fig8SmIfaceDF`, together with query, step-cost, and description-bit bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost

open _root_.ReductionDsl (Ty Expr Comp SMTagDF bits atomicSig atomicSessionOps fig8SmIfaceDF
  B PK PlainT PtT lpubT lctT fig8CtT fig8CtV fig8CtOfV smRrT smRrDec partyToBool)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.Ratchet.LibsignalSim (Fig8C)
open CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState)
open CryptoGames.SM (RecvResult orE boolEq pGet pSet)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSessionOpDescBits atomicCompDescBits)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (simMirT ghostChainT simBaseT keptT sentEntryT simFullT simFullEnc simFullDec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State
  (eLet sOpPure srecPos mWin mEpoch mSafeInjE mInTransitE mAcceptE mChallContainsE mTrivialE
   mInWinE ssMir ssPq ssPn ssUnackA ssHonest ssChains ssAmb ssStopped ssMk ssSetAmb ssSetMirWin
   scBase scKept scSent scSnaps scMk scSetBase
   ghostAcceptC ghostRejectsE pushChainE findChainIdxE getChainDE modifyChainAcceptC
   anyChainKeyNoneE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
  (kDecOutT parseOutT knownSeedDecryptAtomicFastC lctSaltEqOfLctAtomicE injOKAtomicE
   isZeroPtOptAtomicE parseRecvAtomicC toWireAtomicE toWireAtomicE_cost toWireAtomicE_descBits_le)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
  (sameWireFig8AtomicE eqFig8CAtomicE defaultMcAtomicE fsReceiveAtomicE fig8ReceiveAtomicE
   keptRecvAtomicE keptEvalAtomicE sentEvalAtomicE)

/-- Combined `(sC, sent)` state type in `atomicSig ℓ Pt` for `SimDeliverForge`. -/
@[expose, reducible] def dfStepT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))

@[expose, reducible] def dfStepDec {ℓ : ℕ} {Pt : Type} (v : (dfStepT ℓ Pt).denote) :
    LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt) :=
  (simFullDec v.1, v.2.map fig8CtOfV)

@[expose] def dfStepEnc {ℓ : ℕ} {Pt : Type}
    (st : LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt)) :
    (dfStepT ℓ Pt).denote :=
  (simFullEnc st.1, st.2.map fig8CtV)

/-- Output type `(rr?, (sC', sent'))` of a `SimDeliverForge` receive sub-branch. -/
@[expose, reducible] def dfRecvOutT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt (smRrT (ℓ := ℓ) (Pt := Pt) (PlainT (ℓ := ℓ) (Pt := Pt)))) (dfStepT ℓ Pt)

@[expose, reducible] def dfRecvOutDec {ℓ : ℕ} {Pt : Type} (v : (dfRecvOutT ℓ Pt).denote) :
    Option (RecvResult (Plain ℓ)) ×
      (LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt)) :=
  (v.1.map (smRrDec id), dfStepDec v.2)

@[expose, reducible] def dfFwdEvictInT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (dfStepT ℓ Pt)
    (.prod .bool (.prod (B 32) (.prod .bool
      (.prod PK (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))))))

@[expose, reducible] def dfFwdInT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (dfStepT ℓ Pt)
    (.prod .bool (.prod (B 32) (.prod .bool (.prod (.opt .nat)
      (.prod PK (.prod (B 32)
        (.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) (fig8CtT (ℓ := ℓ) (Pt := Pt)))))))))

@[expose, reducible] def dfRecvNewInT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (dfStepT ℓ Pt)
    (.prod .bool (.prod (B 32) (.prod .bool
      (.prod (parseOutT ℓ Pt) (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))))))

@[expose, reducible] def dfRecvSameInT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (dfStepT ℓ Pt)
    (.prod .bool (.prod (B 32) (.prod .bool
      (.prod (parseOutT ℓ Pt) (.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) .nat)))))

@[expose, reducible] def dfRecvInT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (dfStepT ℓ Pt) (.prod .bool (.prod (B 32) .bool))

section Builders

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "IDF" => fig8SmIfaceDF ℓ Pt

/-! ## Cost lemmas for `SimFig8Kept` operations -/

private theorem bits_le_succ_nat_local (n : ℕ) : bits n ≤ n + 1 := by
  have hpow : ∀ m : ℕ, m < 2 ^ (m + 1) := by
    intro m; induction m with
    | zero => omega
    | succ m ih => rw [Nat.pow_succ]; omega
  exact Computational.Proofs.Game.PromotedCostedReds.SimFig8State.bits_le_of_lt_pow
    (by omega) (hpow n)

omit [SampleableType Pt] in
private theorem fsReceiveAtomicE_cost_tight20 (T B : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (fsReceiveAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB T B stE cE).cost ≤
      stE.cost + cE.cost + 20 * T + 3 * bits B + 16 * (ℓ / 32) + 2200300 := by
  rdsl_ub! using [SimFig8State.cost_runFig8WithIds,
    Computational.Proofs.ReductionDsl.Fig8Atomic.fsRecvExpr_cost]

omit [SampleableType Pt] in
private theorem fig8ReceiveAtomicE_cost_tight20 (T B : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (ReductionDsl.fig8StT (ℓ := ℓ) (Pt := Pt)))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (fig8ReceiveAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB T B stE cE).cost ≤
      stE.cost + cE.cost + 20 * T + 5 * bits B + 16 * (ℓ / 32) + 2350000 := by
  rdsl_ub! using [SimFig8State.cost_runFig8WithIds,
    Computational.Proofs.ReductionDsl.Fig8Atomic.ckaRecvExpr_cost,
    Computational.Proofs.ReductionDsl.Fig8Atomic.prngUpExpr_cost,
    fsReceiveAtomicE_cost_tight20]

theorem keptRecvAtomicE_cost_tight (T : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr AOps Γ (keptT ℓ Pt))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (keptRecvAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB T kE cE).cost ≤
      kE.cost + cE.cost + 21 * T + 16 * (ℓ / 32) + 2600000 := by
  let _ := (inferInstance : SampleableType Pt)
  have hbT : bits T ≤ T + 1 := bits_le_succ_nat_local T
  rdsl_ub! using [SimFig8Kept.sanRSAtomicE_cost, fsReceiveAtomicE_cost_tight20,
    SimFig8Kept.sanAtAtomicE_cost, fig8ReceiveAtomicE_cost_tight20]

theorem keptEvalAtomicE_cost_tight (T B_cap : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr AOps Γ (keptT ℓ Pt))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (keptEvalAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB T B_cap kE cE).cost ≤
      kE.cost + cE.cost + 21 * T + 5 * bits B_cap + 16 * (ℓ / 32) + 2600000 := by
  let _ := (inferInstance : SampleableType Pt)
  have hbT : bits T ≤ T + 1 := bits_le_succ_nat_local T
  rdsl_ub! using [SimFig8Kept.sanRSAtomicE_cost, fsReceiveAtomicE_cost_tight20,
    SimFig8Kept.sanAtAtomicE_cost, fig8ReceiveAtomicE_cost_tight20]

theorem sentEvalAtomicE_cost_tight (L B_cap : ℕ) {Γ : List (Ty ASig)}
    (sentE : Expr AOps Γ (.list (sentEntryT ℓ Pt)))
    (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (sentEvalAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB L B_cap sentE cE c'E).cost ≤
      sentE.cost + cE.cost + c'E.cost + L * (ℓ / 16 + 230) +
        3 * bits B_cap + 16 * (ℓ / 32) + 2400000 := by
  let _ := (inferInstance : SampleableType Pt)
  rdsl_ub_step! using [SimFig8Kept.eqFig8CAtomicE_cost, SimFig8Kept.senderToFreshVrAtomicE_cost,
    fsReceiveAtomicE_cost_tight20]
  have := Nat.mul_le_mul_left L (by omega : 5 + (ℓ / 16 + 210) + 1 ≤ ℓ / 16 + 230)
  omega

/-! ## Pure receive helpers -/

@[expose] def fwdOrElseOptE {Γ : List (Ty ASig)} {a : Ty ASig}
    (e1 e2 : Expr AOps Γ (.opt a)) : Expr AOps Γ (.opt a) :=
  eLet (.pair e1 e2) (.caseOpt (.fst .v0) (.snd .v0) (.some .v0))

@[expose] def fwdNoneOutE {Γ : List (Ty ASig)} (stE : Expr AOps Γ (dfStepT ℓ Pt)) :
    Expr AOps Γ (dfRecvOutT ℓ Pt) :=
  .pair .none stE

@[expose] def fwdRejOutE {Γ : List (Ty ASig)} (stE : Expr AOps Γ (dfStepT ℓ Pt)) :
    Expr AOps Γ (dfRecvOutT ℓ Pt) :=
  .pair (.some (.inl .unit)) stE

@[expose] def fwdAccRrE {Γ : List (Ty ASig)} (tE iE : Expr AOps Γ .nat)
    (mOptE : Expr AOps Γ (.opt (PlainT (ℓ := ℓ) (Pt := Pt)))) :
    Expr AOps Γ (.opt (smRrT (ℓ := ℓ) (Pt := Pt) (PlainT (ℓ := ℓ) (Pt := Pt)))) :=
  .some (.inr (.pair tE (.pair iE mOptE)))

@[expose] def fwdOnAcceptFinishE (qep Lq : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simBaseT ℓ Pt))
    (csE : Expr AOps Γ (.list (ghostChainT ℓ Pt)))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool)
    (tE iE : Expr AOps Γ .nat) (mE : Expr AOps Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (pq'E : Expr AOps Γ (B 32)) :
    Expr AOps Γ
      (.prod (.opt (smRrT (ℓ := ℓ) (Pt := Pt) (PlainT (ℓ := ℓ) (Pt := Pt)))) (simBaseT ℓ Pt)) :=
  let tupT := Ty.prod (simBaseT ℓ Pt) (.prod (.list (ghostChainT ℓ Pt))
    (.prod .bool (.prod (B 32) (.prod .bool (.prod .nat (.prod .nat
      (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (B 32))))))))
  eLet (a := tupT)
    (.pair sE (.pair csE (.pair qBE (.pair wE (.pair isDelE (.pair tE (.pair iE (.pair mE pq'E))))))))
    (let s0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst x
     let cs0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd x)
     let q0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd x))
     let w0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd x)))
     let isDel0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd x))))
     let t0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd x)))))
     let i0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
     let m0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd x)))))))
     let pq0 {Δ} (x : Expr AOps Δ tupT) := Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd x)))))))
     let mkS' {Δ} (x : Expr AOps Δ tupT) (mirE : Expr AOps Δ (simMirT ℓ Pt)) :=
       ssMk mirE (pSet (ssPq (s0 x)) (q0 x) (pq0 x)) (ssPn (s0 x))
         (.and (ssUnackA (s0 x)) (q0 x)) (ssHonest (s0 x))
         (pSet (ssChains (s0 x)) (q0 x) (cs0 x)) (ssAmb (s0 x)) (ssStopped (s0 x))
     .ite (isDel0 .v0)
       (.caseOpt (mInTransitE Lq (ssMir (s0 .v0)) (.not (q0 .v0)) (w0 .v0))
         (.pair .none (s0 .v0))
         (let rPos := srecPos .v0
          let mOpt := Expr.ite (mChallContainsE Lq (ssMir (s0 .v1)) rPos) .none (.some (m0 .v1))
          let mir' := mAcceptE Lq (ssMir (s0 .v1)) (q0 .v1) rPos
          .pair (fwdAccRrE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (t0 .v1) (i0 .v1) mOpt) (mkS' .v1 mir')))
       (.ite (.lt (.nat (qep + 1)) (t0 .v0))
         (.pair (.some (.inl .unit)) (s0 .v0))
         (let posE := Expr.pair (.not (q0 .v0)) (.pair (t0 .v0) (i0 .v0))
          .ite (mTrivialE Lq (ssMir (s0 .v0)) posE)
            (.pair (fwdAccRrE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                (decT := decT) (lam := lam) (t0 .v0) (i0 .v0) (.some (m0 .v0)))
              (mkS' .v0 (mAcceptE Lq (ssMir (s0 .v0)) (q0 .v0) posE)))
            (.pair (.some (.inl .unit)) (ssSetMirWin (s0 .v0))))))

@[expose] def fwdInTE (Lq : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) : Expr AOps Γ .bool :=
  eLet (.pair sE (.pair qBE c'E))
    (.and
      (.anyB Lq (ssHonest (.fst .v0))
        (eqFig8CAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (.snd .v0) (.snd (.snd .v1))))
      (.caseOpt
        (mInTransitE Lq (ssMir (.fst .v0)) (.not (.fst (.snd .v0)))
          (toWireAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (.snd (.snd .v0))))
        (.bool false) (.bool true)))

@[expose] def fwdScAcceptUpdateE (T : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (base'E : Expr AOps Γ (simBaseT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Expr AOps Γ (simFullT ℓ Pt) :=
  eLet (.pair sCE (.pair base'E (.pair qBE cE)))
    (let sC0 := Expr.fst .v0
     let b0 := Expr.fst (.snd .v0)
     let q0 := Expr.fst (.snd (.snd .v0))
     let c0 := Expr.snd (.snd (.snd .v0))
     let kept' := pSet (scKept sC0) q0
       (keptRecvAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
         (decT := decT) (lam := lam) idA idB T (pGet (scKept sC0) q0) c0)
     scMk b0 kept' (scSent sC0) (scSnaps sC0))

@[expose] def fwdMkCE {Γ : List (Ty ASig)}
    (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (tE : Expr AOps Γ .nat) (T?E : Expr AOps Γ (.opt PtT))
    (lctE : Expr AOps Γ (lctT (ℓ := ℓ) (Pt := Pt))) :
    Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
  eLet (.pair honestCE (.pair tE (.pair T?E lctE)))
    (.caseOpt (.fst .v0)
      (.pair (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))) (.snd (.snd (.snd .v0))))
      (.ite
        (lctSaltEqOfLctAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) .v0 (.snd (.snd (.snd .v1))))
        .v0
        (.pair (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))) (.snd (.snd (.snd .v1))))))

@[expose] def fwdEvictedE {Γ : List (Ty ASig)}
    (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (qBE : Expr AOps Γ .bool) : Expr AOps Γ .bool :=
  eLet (.pair honestCE (.pair sE qBE))
    (.caseOpt (.fst .v0)
      (.bool false)
      (.not (.eqN (.fst (.fst .v0))
        (.add (pGet (mEpoch (ssMir (.fst (.snd .v1)))) (.snd (.snd .v1))) (.nat 1)))))

@[expose] def fwdSaltEqE {Γ : List (Ty ASig)}
    (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (lctE : Expr AOps Γ (lctT (ℓ := ℓ) (Pt := Pt))) : Expr AOps Γ .bool :=
  eLet (.pair honestCE lctE)
    (.caseOpt (.fst .v0)
      (.bool false)
      (lctSaltEqOfLctAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) .v0 (.snd .v1)))

@[expose] def fwdAmbCondE {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (qBE : Expr AOps Γ .bool) : Expr AOps Γ .bool :=
  eLet (.pair sE qBE)
    (orE (mInWinE (ssMir (.fst .v0)) (.snd .v0))
      (.and (.not (.snd .v0))
        (anyChainKeyNoneE (pGet (ssChains (.fst .v0)) (.snd .v0)))))

@[expose] def fwdScAmbE {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool) :
    Expr AOps Γ (simFullT ℓ Pt) :=
  eLet (.pair sCE qBE)
    (let sC0 := Expr.fst .v0
     let b0 := scBase sC0
     let q0 := Expr.snd .v0
     .ite (fwdAmbCondE C K Dh encPt encT decT lam b0 q0)
       (scSetBase sC0 (ssSetAmb b0 (.add (ssAmb b0) (.nat 1))))
       sC0)

@[expose] def fwdNewGuardRejectE {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (iE : Expr AOps Γ .nat) : Expr AOps Γ .bool :=
  eLet (.pair sE (.pair qBE iE))
    (orE
      (orE (mInWinE (ssMir (.fst .v0)) (.fst (.snd .v0)))
        (.lt (.nat 25000) (.sub (.snd (.snd .v0)) (.nat 1))))
      (.not (.lt (.snd (.snd .v0)) (.nat (2 ^ 32)))))

@[expose] def fwdRefuseE (Lq : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool) : Expr AOps Γ .bool :=
  eLet (.pair sE (.pair qBE (.pair wE isDelE)))
    (let s0 := Expr.fst .v0
     let q0 := Expr.fst (.snd .v0)
     let w0 := Expr.fst (.snd (.snd .v0))
     let d0 := Expr.snd (.snd (.snd .v0))
     let mir0 := ssMir s0
     let inTrOpt := mInTransitE Lq mir0 (.not q0) w0
     let inTrNone := Expr.caseOpt inTrOpt (.bool true) (.bool false)
     let inTrSome := Expr.caseOpt inTrOpt (.bool false) (.bool true)
     orE (orE (ssStopped s0) (mWin mir0))
       (orE (.and d0 inTrNone)
         (.and (.not d0)
           (orE (orE inTrSome (.not (mSafeInjE mir0)))
             (.not (injOKAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
               (decT := decT) (lam := lam) w0))))))

@[expose] def fwdHonestCE (Lq : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) :
    Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) :=
  eLet (.pair sE (.pair qBE wE))
    (.caseOpt
      (.findB Lq (ssHonest (.fst .v0))
        (.and
          (sOpPure (.bytesEq 32 32) (.pair (.fst .v0) (.snd (.snd .v1))))
          (boolEq (.eqN (.modK 2 (.fst (.fst (.snd .v0)))) (.nat 0))
            (.not (.fst (.snd .v1))))))
      .none
      (.some (.snd .v0)))

/-! ## Atomic receive computations -/

@[expose] def fwdOnAcceptC (qep Lq : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simBaseT ℓ Pt))
    (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK)
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool)
    (tE iE : Expr AOps Γ .nat) (mE : Expr AOps Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (pq'E : Expr AOps Γ (B 32)) :
    Comp AOps IDF Γ
      (.prod (.opt (smRrT (ℓ := ℓ) (Pt := Pt) (PlainT (ℓ := ℓ) (Pt := Pt)))) (simBaseT ℓ Pt)) :=
  let tupT := Ty.prod (simBaseT ℓ Pt) (.prod (.opt .nat) (.prod PK
    (.prod .bool (.prod (B 32) (.prod .bool (.prod .nat (.prod .nat
      (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (B 32)))))))))
  let s0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst x
  let ci0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd x)
  let pk0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd x))
  let q0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd x)))
  let w0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd x))))
  let isDel0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd x)))))
  let t0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
  let i0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd x)))))))
  let m0 {Δ} (x : Expr AOps Δ tupT) :=
    Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))))
  let pq0 {Δ} (x : Expr AOps Δ tupT) :=
    Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))))
  .bind (.ret (t := tupT)
      (.pair sE (.pair ci?E (.pair pkE (.pair qBE (.pair wE (.pair isDelE
        (.pair tE (.pair iE (.pair mE pq'E))))))))))
    (.bind
      (.caseOpt (ci0 .v0)
        (.bind
          (ghostAcceptC IDF
            (.pair (.some (pk0 .v0)) (.pair (t0 .v0) (.pair (.nat 0) .nil)))
            (i0 .v0))
          (.ret (pushChainE (pGet (ssChains (s0 .v1)) (q0 .v1)) .v0)))
        (modifyChainAcceptC IDF (pGet (ssChains (s0 .v1)) (q0 .v1)) .v0 (i0 .v1)))
      (.ret
        (fwdOnAcceptFinishE C K Dh encPt encT decT lam qep Lq
          (s0 .v1) .v0 (q0 .v1) (w0 .v1) (isDel0 .v1) (t0 .v1) (i0 .v1) (m0 .v1) (pq0 .v1))))

@[expose] def fwdProbeC (Lq : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr AOps Γ .bool)
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (exE : Expr AOps Γ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))) :
    Comp AOps IDF Γ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) :=
  .bind (.ret (.pair qBE (.pair c'E exE)))
    (.caseOpt
      (.findB Lq (.snd (.snd .v0))
        (sameWireFig8AtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) .v0 (.fst (.snd .v1))))
      (.ret (.snd (.snd .v0)))
      (.bind (Comp.query (I := IDF) SMTagDF.df (.pair (.fst .v1) (.pair .v0 (.fst (.snd .v1)))))
        (.ret (.snd (.snd .v2)))))

@[expose] def fwdEvalCKSC (Lq T Kc B_cap : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Comp AOps IDF Γ (.opt (.opt (kDecOutT ℓ Pt))) :=
  .bind (.ret (.pair sCE (.pair qBE (.pair wE (.pair cE c'E)))))
    (let sC0 := Expr.fst .v0
     let q0 := Expr.fst (.snd .v0)
     let w0 := Expr.fst (.snd (.snd .v0))
     let c0 := Expr.fst (.snd (.snd (.snd .v0)))
     let c'0 := Expr.snd (.snd (.snd (.snd .v0)))
     let predE :=
       fwdOrElseOptE C K Dh encPt encT decT lam
         (keptEvalAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
           (decT := decT) (lam := lam) idA idB T B_cap (pGet (scKept sC0) q0) c'0)
         (sentEvalAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
           (decT := decT) (lam := lam) idA idB Lq B_cap (scSent sC0) c0 c'0)
     .caseOpt predE
       (knownSeedDecryptAtomicFastC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
         (decT := decT) (lam := lam) idA idB Lq Kc B_cap IDF
         (scSnaps sC0) q0 (.fst (.fst c0)) w0 c'0)
       (.ret (.some .v0)))

@[expose] def fwdResyncC (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (rE : Expr AOps Γ (.opt (kDecOutT ℓ Pt))) :
    Comp AOps IDF Γ (dfRecvOutT ℓ Pt) :=
  let tupT := Ty.prod (dfStepT ℓ Pt) (.prod .bool (.prod (B 32)
    (.prod (.opt .nat) (.prod PK (.prod (B 32)
      (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (.opt (kDecOutT ℓ Pt))))))))
  let st0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst x
  let q0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd x)
  let w0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd x))
  let ci0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd x)))
  let pk0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd x))))
  let pq0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd x)))))
  let c0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
  let r0 {Δ} (x : Expr AOps Δ tupT) := Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))
  .bind (.ret (t := tupT)
      (.pair stE (.pair qBE (.pair wE (.pair ci?E (.pair pkE (.pair pq'E (.pair cE rE))))))))
    (.caseOpt (r0 .v0)
      (.ret (fwdRejOutE C K Dh encPt encT decT lam (st0 .v0)))
      (.bind (Comp.query (I := IDF) SMTagDF.dl (.pair (q0 .v1) (c0 .v1)))
        (.caseOpt .v0
          (.ret (fwdRejOutE C K Dh encPt encT decT lam (st0 .v2)))
          (.caseSum .v0
            (.ret (fwdRejOutE C K Dh encPt encT decT lam (st0 .v4)))
            (.bind
              (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq
                (scBase (.fst (st0 .v4))) (ci0 .v4) (pk0 .v4) (q0 .v4) (w0 .v4) (.bool true)
                (.fst .v3) (.fst (.snd .v3)) (.snd (.snd (.snd .v3))) (pq0 .v4))
              (.ret
                (.pair (.fst .v0)
                  (.pair
                    (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T
                      (.fst (st0 .v5)) (.snd .v0) (q0 .v5) (c0 .v5))
                    (.snd (st0 .v5))))))))))

@[expose] def fwdAnswerC (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (ci?E : Expr AOps Γ (.opt .nat))
    (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Comp AOps IDF Γ (dfRecvOutT ℓ Pt) :=
  let tupT := Ty.prod (dfStepT ℓ Pt) (.prod .bool (.prod (B 32)
    (.prod .bool (.prod (.opt .nat) (.prod PK (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))))))
  let st0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst x
  let q0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd x)
  let w0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd x))
  let isDel0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd x)))
  let ci0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd x))))
  let pk0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd x)))))
  let pq0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
  let c'0 {Δ} (x : Expr AOps Δ tupT) := Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))
  .bind (.ret (t := tupT)
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair ci?E (.pair pkE (.pair pq'E c'E))))))))
    (.bind
      (.ite (fwdInTE C K Dh encPt encT decT lam Lq (scBase (.fst (st0 .v0))) (q0 .v0) (c'0 .v0))
        (Comp.query (I := IDF) SMTagDF.dl (.pair (q0 .v0) (c'0 .v0)))
        (Comp.query (I := IDF) SMTagDF.ij (.pair (q0 .v0) (c'0 .v0))))
      (.caseOpt .v0
        (.ret (fwdRejOutE C K Dh encPt encT decT lam (st0 .v1)))
        (.caseSum .v0
          (.ret (fwdRejOutE C K Dh encPt encT decT lam (st0 .v3)))
          (.bind
            (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq
              (scBase (.fst (st0 .v3))) (ci0 .v3) (pk0 .v3) (q0 .v3) (w0 .v3) (isDel0 .v3)
              (.fst .v0) (.fst (.snd .v0))
              (.caseOpt (.snd (.snd .v0))
                (.snd (.fst (defaultMcAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                  (encT := encT) (decT := decT) (lam := lam))))
                (.snd .v0))
              (pq0 .v3))
            (.ret
              (.pair (.fst .v0)
                (.pair
                  (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T
                    (.fst (st0 .v4)) (.snd .v0) (q0 .v4) (c'0 .v4))
                  (.snd (st0 .v4)))))))))

@[expose] def fwdEvictC (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Comp AOps IDF Γ (dfRecvOutT ℓ Pt) :=
  let Lq := q
  let T := 50000 * q
  let tupT := dfFwdEvictInT ℓ Pt
  let st0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst x
  let q0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd x)
  let w0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd x))
  let isDel0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd x)))
  let pk0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd x))))
  let pq0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd x)))))
  let c'0 {Δ} (x : Expr AOps Δ tupT) := Expr.snd (.snd (.snd (.snd (.snd (.snd x)))))
  .bind (.ret (t := tupT)
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair pkE (.pair pq'E c'E)))))))
    (.ite (.and (isDel0 .v0) (.not (mSafeInjE (ssMir (scBase (.fst (st0 .v0)))))))
      (.bind (fwdProbeC C K Dh encPt encT decT lam Lq (q0 .v0) (c'0 .v0) (.snd (st0 .v0)))
        (.ret (fwdRejOutE C K Dh encPt encT decT lam (.pair (.fst (st0 .v1)) .v0))))
      (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T
        (st0 .v0) (q0 .v0) (w0 .v0) (isDel0 .v0) .none (pk0 .v0) (pq0 .v0) (c'0 .v0)))

@[expose] def fwdHookC (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (ci?E : Expr AOps Γ (.opt .nat))
    (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Comp AOps IDF Γ (dfRecvOutT ℓ Pt) :=
  let Lq := q
  let T := 50000 * q
  let Kc := 25001 * q + 25000
  let B_cap := 2 ^ 32
  let tupT := dfFwdInT ℓ Pt
  let st0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst x
  let q0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd x)
  let w0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd x))
  let isDel0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd x)))
  let ci0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd x))))
  let pk0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd x)))))
  let pq0 {Δ} (x : Expr AOps Δ tupT) :=
    Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
  let hc0 {Δ} (x : Expr AOps Δ tupT) :=
    Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd x)))))))
  let c'0 {Δ} (x : Expr AOps Δ tupT) :=
    Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd x)))))))
  .bind (.ret (t := tupT)
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair ci?E
        (.pair pkE (.pair pq'E (.pair honestCE c'E)))))))))
    (.caseOpt (hc0 .v0)
      (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T
        (st0 .v0) (q0 .v0) (w0 .v0) (isDel0 .v0) (ci0 .v0) (pk0 .v0) (pq0 .v0) (c'0 .v0))
      (.ite
        (.and
          (.not (eqFig8CAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) .v0 (c'0 .v1)))
          (.and (isDel0 .v1) (.not (mSafeInjE (ssMir (scBase (.fst (st0 .v1))))))))
        (.bind
          (fwdEvalCKSC C K idA idB Dh encPt encT decT lam Lq T Kc B_cap
            (.fst (st0 .v1)) (q0 .v1) (w0 .v1) .v0 (c'0 .v1))
          (.caseOpt .v0
            (.bind
              (fwdProbeC C K Dh encPt encT decT lam Lq (q0 .v2) (c'0 .v2) (.snd (st0 .v2)))
              (.ret (fwdRejOutE C K Dh encPt encT decT lam (.pair (.fst (st0 .v3)) .v0))))
            (fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T
              (st0 .v3) (q0 .v3) (w0 .v3) (ci0 .v3) (pk0 .v3) (pq0 .v3) .v2 .v0)))
        (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T
          (st0 .v1) (q0 .v1) (w0 .v1) (isDel0 .v1) (ci0 .v1) (pk0 .v1) (pq0 .v1) (c'0 .v1))))

/-- Atomic computation for the new-epoch (`findIdx? = none`) receive branch of `semRecvHookS`. -/
@[expose] def fwdRecvNewC (qep q : ℕ) :
    Comp AOps IDF [dfRecvNewInT ℓ Pt] (dfRecvOutT ℓ Pt) :=
  let tupT := dfRecvNewInT ℓ Pt
  let st0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst x
  let q0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd x)
  let w0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd x))
  let isDel0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd x)))
  let parsed0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd x))))
  let pq0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (parsed0 x)
  let i0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (parsed0 x))
  let pk0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (parsed0 x)))
  let T?0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd (.snd (parsed0 x))))
  let lct0 {Δ} (x : Expr AOps Δ tupT) := Expr.snd (.snd (.snd (.snd (parsed0 x))))
  let hc0 {Δ} (x : Expr AOps Δ tupT) := Expr.snd (.snd (.snd (.snd (.snd x))))
  let base0 {Δ} (x : Expr AOps Δ tupT) := scBase (.fst (st0 x))
  let evicted0 {Δ} (x : Expr AOps Δ tupT) :=
    fwdEvictedE C K Dh encPt encT decT lam (hc0 x) (base0 x) (q0 x)
  let saltEq0 {Δ} (x : Expr AOps Δ tupT) :=
    fwdSaltEqE C K Dh encPt encT decT lam (hc0 x) (lct0 x)
  let stAmb0 {Δ} (x : Expr AOps Δ tupT) : Expr AOps Δ (dfStepT ℓ Pt) :=
    .pair (fwdScAmbE C K Dh encPt encT decT lam (.fst (st0 x)) (q0 x)) (.snd (st0 x))
  .ite (.and (evicted0 .v0) (saltEq0 .v0))
    (.ret (fwdRejOutE C K Dh encPt encT decT lam (st0 .v0)))
    (.ite
      (isZeroPtOptAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (T?0 .v0))
      (.ret (fwdRejOutE C K Dh encPt encT decT lam (st0 .v0)))
      (.ite (fwdNewGuardRejectE C K Dh encPt encT decT lam (base0 .v0) (q0 .v0) (i0 .v0))
        (.ret (fwdRejOutE C K Dh encPt encT decT lam (stAmb0 .v0)))
        (.caseOpt (T?0 .v0)
          (.ret (fwdRejOutE C K Dh encPt encT decT lam (stAmb0 .v0)))
          (let nextEp := Expr.add (pGet (mEpoch (ssMir (base0 .v1))) (q0 .v1)) (.nat 1)
           let evC := Expr.pair (.pair nextEp (.some .v0)) (lct0 .v1)
           let mkC := fwdMkCE C K Dh encPt encT decT lam (hc0 .v1) nextEp (.some .v0) (lct0 .v1)
           .ite (evicted0 .v1)
             (fwdEvictC C K idA idB Dh encPt encT decT lam qep q
               (stAmb0 .v1) (q0 .v1) (w0 .v1) (isDel0 .v1) (pk0 .v1) (pq0 .v1) evC)
             (fwdHookC C K idA idB Dh encPt encT decT lam qep q
               (stAmb0 .v1) (q0 .v1) (w0 .v1) (isDel0 .v1) .none (pk0 .v1) (pq0 .v1)
               (hc0 .v1) mkC)))))

/-- Atomic computation for the existing-epoch (`findIdx? = some ci`) receive branch of `semRecvHookS`. -/
@[expose] def fwdRecvSameC (qep q : ℕ) :
    Comp AOps IDF [dfRecvSameInT ℓ Pt] (dfRecvOutT ℓ Pt) :=
  let st0 := Expr.fst (O := AOps) (Γ := [dfRecvSameInT ℓ Pt]) .v0
  let q0 := Expr.fst (.snd .v0)
  let w0 := Expr.fst (.snd (.snd .v0))
  let isDel0 := Expr.fst (.snd (.snd (.snd .v0)))
  let parsed0 := Expr.fst (.snd (.snd (.snd (.snd .v0))))
  let pq0 := Expr.fst parsed0
  let i0 := Expr.fst (.snd parsed0)
  let pk0 := Expr.fst (.snd (.snd parsed0))
  let T?0 := Expr.fst (.snd (.snd (.snd parsed0)))
  let lct0 := Expr.snd (.snd (.snd (.snd parsed0)))
  let hc0 := Expr.fst (.snd (.snd (.snd (.snd (.snd .v0)))))
  let ci0 := Expr.snd (.snd (.snd (.snd (.snd (.snd .v0)))))
  let g0 := getChainDE (pGet (ssChains (scBase (.fst st0))) q0) ci0
  let c'0 := fwdMkCE C K Dh encPt encT decT lam hc0 (.fst (.snd g0)) T?0 lct0
  .ite (ghostRejectsE g0 i0)
    (.ret (fwdRejOutE C K Dh encPt encT decT lam st0))
    (fwdHookC C K idA idB Dh encPt encT decT lam qep q
      st0 q0 w0 isDel0 (.some ci0) pk0 pq0 hc0 c'0)

@[expose] def singletonWk {A : Ty ASig} {Δ : List (Ty ASig)} :
    ∀ {u : Ty ASig}, _root_.ReductionDsl.Var [A] u → _root_.ReductionDsl.Var (A :: Δ) u
  | _, .zero => .zero

/-- Full `semRecvHookS` dispatcher combining wire refusal, parsing, and chain-index dispatch. -/
@[expose] def fwdRecvDispatchC (q : ℕ)
    (newBranchC : Comp AOps IDF [dfRecvNewInT ℓ Pt] (dfRecvOutT ℓ Pt))
    (sameBranchC : Comp AOps IDF [dfRecvSameInT ℓ Pt] (dfRecvOutT ℓ Pt)) :
    Comp AOps IDF [dfRecvInT ℓ Pt] (dfRecvOutT ℓ Pt) :=
  let tupT := dfRecvInT ℓ Pt
  let st0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst x
  let q0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd x)
  let w0 {Δ} (x : Expr AOps Δ tupT) := Expr.fst (.snd (.snd x))
  let isDel0 {Δ} (x : Expr AOps Δ tupT) := Expr.snd (.snd (.snd x))
  let base0 {Δ} (x : Expr AOps Δ tupT) := scBase (.fst (st0 x))
  .ite (fwdRefuseE C K Dh encPt encT decT lam q (base0 .v0) (q0 .v0) (w0 .v0) (isDel0 .v0))
    (.ret (fwdNoneOutE C K Dh encPt encT decT lam (st0 .v0)))
    (.bind
      (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) IDF idA idB (2 ^ 32)
        (q0 .v0) (pGet (ssPq (base0 .v0)) (q0 .v0)) (w0 .v0))
      (.caseOpt .v0
        (.ret (fwdRejOutE C K Dh encPt encT decT lam (st0 .v1)))
        (let pkE := Expr.fst (.snd (.snd .v0))
         let hcE := fwdHonestCE C K Dh encPt encT decT lam q (base0 .v2) (q0 .v2) (w0 .v2)
         .caseOpt
           (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
             (decT := decT) (lam := lam) (pGet (ssChains (base0 .v2)) (q0 .v2)) pkE)
           (.bind
             (.ret (t := dfRecvNewInT ℓ Pt)
               (.pair (st0 .v2) (.pair (q0 .v2) (.pair (w0 .v2) (.pair (isDel0 .v2)
                 (.pair .v0 hcE))))))
             (AtomicSessionBridge.renComp singletonWk newBranchC))
           (.bind
             (.ret (t := dfRecvSameInT ℓ Pt)
               (.pair (st0 .v3) (.pair (q0 .v3) (.pair (w0 .v3) (.pair (isDel0 .v3)
                 (.pair .v1 (.pair
                   (fwdHonestCE C K Dh encPt encT decT lam q (base0 .v3) (q0 .v3) (w0 .v3))
                   .v0)))))))
             (AtomicSessionBridge.renComp singletonWk sameBranchC)))))

/-! ## Query, cost, and description-bit bounds -/

local notation "eBits" => KemFailRedLoopAndCost.atomicExprDescBits atomicSessionOpDescBits
local notation "cBits" => atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)

private theorem fwdOnAcceptC_queries (qep Lq : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK)
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool)
    (tE iE : Expr AOps Γ .nat) (mE : Expr AOps Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (pq'E : Expr AOps Γ (B 32)) (wt : (IDF).Tag → ℕ) (ws : (IDF).smp.Samp → ℕ) :
    (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq sE ci?E pkE qBE wE isDelE tE iE mE pq'E).queries
      wt ws = 0 := by
  simp [fwdOnAcceptC, Comp.queries, SimFig8State.ghostAcceptC_queries,
    SimFig8State.modifyChainAcceptC_queries]

private theorem fwdProbeC_queries (Lq : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr AOps Γ .bool) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (exE : Expr AOps Γ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))) :
    (fwdProbeC C K Dh encPt encT decT lam Lq qBE c'E exE).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  simp [fwdProbeC, Comp.queries]

private theorem fwdEvalCKSC_queries (Lq T Kc B_cap : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (wt : (IDF).Tag → ℕ) (ws : (IDF).smp.Samp → ℕ) :
    (fwdEvalCKSC C K idA idB Dh encPt encT decT lam Lq T Kc B_cap sCE qBE wE cE c'E).queries
      wt ws = 0 := by
  simp [fwdEvalCKSC, Comp.queries, SimFig8Crypto.knownSeedDecryptAtomicFastC_queries]

private theorem fwdResyncC_queries (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (rE : Expr AOps Γ (.opt (kDecOutT ℓ Pt))) :
    (fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE ci?E pkE pq'E cE rE).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  simp [fwdResyncC, Comp.queries, fwdOnAcceptC_queries]

private theorem fwdAnswerC_queries (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK)
    (pq'E : Expr AOps Γ (B 32)) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE isDelE ci?E pkE pq'E c'E).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  simp [fwdAnswerC, Comp.queries, fwdOnAcceptC_queries]

private theorem fwdEvictC_queries (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (fwdEvictC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE pkE pq'E c'E).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  simp only [fwdEvictC, Comp.queries, Nat.zero_add, Nat.add_zero, Nat.max_le]
  exact ⟨fwdProbeC_queries C K Dh encPt encT decT lam q _ _ _,
    fwdAnswerC_queries C K idA idB Dh encPt encT decT lam qep q (50000 * q) _ _ _ _ _ _ _ _⟩

private theorem fwdHookC_queries (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK)
    (pq'E : Expr AOps Γ (B 32)) (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (fwdHookC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E honestCE c'E).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  simp only [fwdHookC, Comp.queries, fwdEvalCKSC_queries, Nat.zero_add, Nat.add_zero, Nat.max_le]
  exact ⟨fwdAnswerC_queries C K idA idB Dh encPt encT decT lam qep q (50000 * q) _ _ _ _ _ _ _ _,
    ⟨fwdProbeC_queries C K Dh encPt encT decT lam q _ _ _,
     fwdResyncC_queries C K idA idB Dh encPt encT decT lam qep q (50000 * q) _ _ _ _ _ _ _ _⟩,
    fwdAnswerC_queries C K idA idB Dh encPt encT decT lam qep q (50000 * q) _ _ _ _ _ _ _ _⟩

private theorem fwdScAcceptUpdateE_cost (T : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (base'E : Expr AOps Γ (simBaseT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T sCE base'E qBE cE).cost ≤
      sCE.cost + base'E.cost + qBE.cost + cE.cost + 21 * T + 16 * (ℓ / 32) + 2600100 := by
  rdsl_ub! using [keptRecvAtomicE_cost_tight]

private theorem fwdOnAcceptC_cost (qep Lq : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK)
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool)
    (tE iE : Expr AOps Γ .nat) (mE : Expr AOps Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (pq'E : Expr AOps Γ (B 32)) :
    (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq sE ci?E pkE qBE wE isDelE tE iE mE pq'E).cost ≤
      sE.cost + ci?E.cost + pkE.cost + qBE.cost + wE.cost + isDelE.cost + tE.cost +
        iE.cost + mE.cost + pq'E.cost + 700 * Lq + bits (qep + 1) + 256000 := by
  rdsl_ub! using [SimFig8State.ghostAcceptC_cost, SimFig8State.cost_pushChainE,
    SimFig8State.modifyChainAcceptC_cost, SimFig8State.cost_mInTransitE,
    SimFig8State.cost_mChallContainsE, SimFig8State.cost_mAcceptE,
    SimFig8State.cost_mTrivialE, SimFig8State.cost_ssSetMirWin]

private theorem fwdProbeC_cost (Lq : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (qBE : Expr AOps Γ .bool) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (exE : Expr AOps Γ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))) :
    (fwdProbeC C K Dh encPt encT decT lam Lq qBE c'E exE).cost ≤
      qBE.cost + c'E.cost + exE.cost + 63000 * Lq + 100100 := by
  rdsl_ub_step! using [SimFig8Kept.sameWireFig8AtomicE_cost]
  have := Nat.mul_le_mul_left Lq (by omega : 4 + (ℓ / 16 + 180) + 1 ≤ 63000); omega

private theorem fwdEvalCKSC_cost (q : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (fwdEvalCKSC C K idA idB Dh encPt encT decT lam q (50000 * q) (25001 * q + 25000) (2 ^ 32)
      sCE qBE wE cE c'E).cost ≤
      sCE.cost + qBE.cost + wE.cost + cE.cost + c'E.cost + 2000000 * q + 7200000 := by
  have hbKc := bits_le_succ_nat_local (25001 * q + 25000)
  rdsl_ub_step! using [keptEvalAtomicE_cost_tight, sentEvalAtomicE_cost_tight,
    SimFig8Crypto.knownSeedDecryptAtomicFastC_cost]
  have := Nat.mul_le_mul_left q (by omega : ℓ / 16 + 230 ≤ 62800); omega

private theorem fwdResyncC_cost (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (rE : Expr AOps Γ (.opt (kDecOutT ℓ Pt))) :
    (fwdResyncC C K idA idB Dh encPt encT decT lam qep q (50000 * q)
      stE qBE wE ci?E pkE pq'E cE rE).cost ≤
      stE.cost + qBE.cost + wE.cost + ci?E.cost + pkE.cost + pq'E.cost + cE.cost + rE.cost +
        1100000 * q + bits (qep + 1) + 3500000 := by
  rdsl_ub! using [fwdOnAcceptC_cost, fwdScAcceptUpdateE_cost]

private theorem fwdAnswerC_cost (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK)
    (pq'E : Expr AOps Γ (B 32)) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (fwdAnswerC C K idA idB Dh encPt encT decT lam qep q (50000 * q)
      stE qBE wE isDelE ci?E pkE pq'E c'E).cost ≤
      stE.cost + qBE.cost + wE.cost + isDelE.cost + ci?E.cost + pkE.cost + pq'E.cost + c'E.cost +
        1200000 * q + bits (qep + 1) + 3600000 := by
  rdsl_ub_step! using [SimFig8Kept.eqFig8CAtomicE_cost, toWireAtomicE_cost,
    SimFig8State.cost_mInTransitE, SimFig8Kept.defaultMcAtomicE_cost,
    fwdOnAcceptC_cost, fwdScAcceptUpdateE_cost]
  have := Nat.mul_le_mul_left q (by omega : 5 + (ℓ / 16 + 210) + 1 ≤ 62800); omega

private theorem fwdEvictC_cost (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (fwdEvictC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE pkE pq'E c'E).cost ≤
      stE.cost + qBE.cost + wE.cost + isDelE.cost + pkE.cost + pq'E.cost + c'E.cost +
        1200000 * q + bits (qep + 1) + 3700000 := by
  rdsl_ub! using [SimFig8State.cost_mSafeInjE, fwdProbeC_cost, fwdAnswerC_cost]

private theorem fwdHookC_cost (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK)
    (pq'E : Expr AOps Γ (B 32)) (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (fwdHookC C K idA idB Dh encPt encT decT lam qep q
      stE qBE wE isDelE ci?E pkE pq'E honestCE c'E).cost ≤
      stE.cost + qBE.cost + wE.cost + isDelE.cost + ci?E.cost + pkE.cost + pq'E.cost +
        honestCE.cost + c'E.cost + 3200000 * q + bits (qep + 1) + 11000000 := by
  rdsl_ub_step! using [fwdAnswerC_cost, SimFig8Kept.eqFig8CAtomicE_cost, SimFig8State.cost_mSafeInjE,
    fwdEvalCKSC_cost, fwdProbeC_cost, fwdResyncC_cost]
  simp only [add_max, max_add, Nat.max_le]; repeat refine ⟨?_, ?_⟩
  all_goals omega

theorem fwdRecvNewC_queries (qep q : ℕ) :
    (fwdRecvNewC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  dsimp only [fwdRecvNewC]; simp only [Comp.queries]
  refine Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega,
    Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨fwdEvictC_queries C K idA idB Dh encPt encT decT lam qep q
      _ _ _ _ _ _ _, fwdHookC_queries C K idA idB Dh encPt encT decT lam qep q _ _ _ _ _ _ _ _ _⟩⟩⟩⟩⟩

theorem fwdRecvNewC_cost (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    (fwdRecvNewC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q).cost ≤
      25000000 + 15000000 * q + 512 * bits (qep + 1) := by
  rdsl_ub! using [SimFig8Crypto.lctSaltEqOfLctAtomicE_cost, SimFig8Crypto.isZeroPtOptAtomicE_cost,
    SimFig8State.cost_mInWinE, SimFig8State.cost_anyChainKeyNoneE, SimFig8State.cost_ssSetAmb,
    SimFig8State.cost_scSetBase, fwdEvictC_cost, fwdHookC_cost]

private theorem hb_ell (hℓ : ℓ < 10 ^ 6) : bits ℓ ≤ 20 :=
  SimFig8State.bits_le_of_lt_pow (by omega) (by omega)

private theorem bits_50k_le_budget (q qep : ℕ) :
    bits (50000 * q) ≤ 16 + bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have hq := SimFig8SpqrDesc.bits_L_le_budget q qep
  have h1 := SimFig8SpqrDesc.bits_mul_le_add (a := 50000) (b := q) (k := 16) (by omega) (by omega)
  omega

private theorem bits_25k1_le_budget (q qep : ℕ) :
    bits (25001 * q + 25000) ≤ 16 + bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have hbud := SessionProgCommon.session_cost_le_ratchetCostBudget q (qep + 1) 1 0 1 0 0
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have h1 := _root_.ReductionDsl.bits_mono (show 25001 * q + 25000 ≤
    2 ^ 15 * (ratchetCostBudget q (qep + 1) + (qep + 1)) by omega)
  have h2 := SimFig8SpqrDesc.bits_mul_le_add (a := 2 ^ 15) (k := 15) (by omega) (le_refl _)
    (b := ratchetCostBudget q (qep + 1) + (qep + 1))
  omega

omit [SampleableType Pt] in
private theorem fsReceiveAtomicE_descBits_tight (B0 B_cap : ℕ) {Γ : List (Ty ASig)}
    (vE : Expr AOps Γ (ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    eBits (fsReceiveAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB B0 B_cap vE cE) ≤
      eBits vE + eBits cE + 6 * bits B0 + 4 * bits B_cap + 18000 := by
  rdsl_ub! using [SimFig8State.descBits_runFig8WithIds, SimFig8SpqrDesc.fsRecvExpr_descBits_le]

omit [SampleableType Pt] in
private theorem fig8ReceiveAtomicE_descBits_tight (B0 B_cap : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (ReductionDsl.fig8StT (ℓ := ℓ) (Pt := Pt)))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    eBits (fig8ReceiveAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB B0 B_cap stE cE) ≤
      eBits stE + eBits cE + 6 * bits B0 + 8 * bits B_cap + 23000 := by
  rdsl_ub! using [SimFig8State.descBits_runFig8WithIds, SimFig8SpqrDesc.ckaRecvExpr_descBits_le,
    SimFig8SpqrDesc.prngUpExpr_descBits_le, fsReceiveAtomicE_descBits_tight,
    SimFig8State.atomicTyDescBits_fig8StT]

omit [SampleableType Pt] in
private theorem sanAtAtomicE_descBits_tight (T : ℕ) {Γ : List (Ty ASig)}
    (tE : Expr AOps Γ .nat) (stE : Expr AOps Γ (ReductionDsl.fig8StT (ℓ := ℓ) (Pt := Pt))) :
    eBits (SimFig8Kept.sanAtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) T tE stE) ≤ eBits tE + eBits stE + 2 * bits T + 2000 := by
  rdsl_ub! using [SimFig8Kept.sanRSAtomicE_descBits_le, SimFig8Kept.sanGammaAtomicE_descBits_le,
    SimFig8State.atomicTyDescBits_fsRecvStT]

omit [SampleableType Pt] in
private theorem fwdScAcceptUpdateE_descBits_le (T : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (base'E : Expr AOps Γ (simBaseT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    eBits (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T sCE base'E qBE cE) ≤
      eBits sCE + eBits base'E + eBits qBE + eBits cE + 16 * bits T + 46000 := by
  rdsl_ub! using [SimFig8Kept.sanRSAtomicE_descBits_le, fsReceiveAtomicE_descBits_tight,
    sanAtAtomicE_descBits_tight, fig8ReceiveAtomicE_descBits_tight,
    SimFig8State.atomicTyDescBits_fig8StT, SimFig8State.atomicTyDescBits_fsRecvStT]

private theorem fwdOnAcceptC_descBits_le (hℓ : ℓ < 10 ^ 6) (qep Lq : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK)
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool)
    (tE iE : Expr AOps Γ .nat) (mE : Expr AOps Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (pq'E : Expr AOps Γ (B 32)) :
    cBits (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq sE ci?E pkE qBE wE isDelE tE iE mE pq'E) ≤
      eBits sE + eBits ci?E + eBits pkE + eBits qBE + eBits wE + eBits isDelE + eBits tE +
      eBits iE + eBits mE + eBits pq'E + 24 * bits Lq + 2 * bits (qep + 1) + 31000 := by
  have _ := hb_ell (ℓ := ℓ) hℓ
  rdsl_ub! using [SimFig8State.ghostAcceptC_descBits_le, SimFig8State.pushChainE_descBits_le,
    SimFig8State.modifyChainAcceptC_descBits_le, SimFig8State.mInTransitE_descBits_le,
    SimFig8State.mChallContainsE_descBits_le, SimFig8State.mAcceptE_descBits_le,
    SimFig8State.mTrivialE_descBits_le, SimFig8State.ssSetMirWin_descBits_le]

private theorem fwdProbeC_descBits_le (Lq : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr AOps Γ .bool) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (exE : Expr AOps Γ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))) :
    cBits (fwdProbeC C K Dh encPt encT decT lam Lq qBE c'E exE) ≤
      eBits qBE + eBits c'E + eBits exE + 2 * bits Lq + 1100 := by
  rdsl_ub! using [SimFig8Kept.sameWireFig8AtomicE_descBits_le]

private theorem fwdEvalCKSC_descBits_le (hℓ : ℓ < 10 ^ 6) (Lq T Kc B_cap : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    cBits (fwdEvalCKSC C K idA idB Dh encPt encT decT lam Lq T Kc B_cap sCE qBE wE cE c'E) ≤
      eBits sCE + eBits qBE + eBits wE + eBits cE + eBits c'E +
      12 * bits Lq + 16 * bits T + 4 * bits Kc + 20 * bits B_cap + 83000 := by
  have _ := hb_ell (ℓ := ℓ) hℓ
  rdsl_ub! using [SimFig8Kept.sanRSAtomicE_descBits_le, fsReceiveAtomicE_descBits_tight,
    sanAtAtomicE_descBits_tight, fig8ReceiveAtomicE_descBits_tight,
    SimFig8Kept.eqFig8CAtomicE_descBits_le, SimFig8Kept.senderToFreshVrAtomicE_descBits_le,
    SimFig8Crypto.knownSeedDecryptAtomicFastC_descBits_le]

private theorem fwdResyncC_descBits_le (hℓ : ℓ < 10 ^ 6) (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (rE : Expr AOps Γ (.opt (kDecOutT ℓ Pt))) :
    cBits (fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE ci?E pkE pq'E cE rE) ≤
      eBits stE + eBits qBE + eBits wE + eBits ci?E + eBits pkE + eBits pq'E + eBits cE +
      eBits rE + 24 * bits Lq + 16 * bits T + 2 * bits (qep + 1) + 80000 := by
  have _ := hb_ell (ℓ := ℓ) hℓ
  rdsl_ub! using [fwdOnAcceptC_descBits_le, fwdScAcceptUpdateE_descBits_le]

private theorem fwdAnswerC_descBits_le (hℓ : ℓ < 10 ^ 6) (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK)
    (pq'E : Expr AOps Γ (B 32)) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    cBits (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE isDelE ci?E pkE pq'E c'E) ≤
      eBits stE + eBits qBE + eBits wE + eBits isDelE + eBits ci?E + eBits pkE + eBits pq'E +
      eBits c'E + 28 * bits Lq + 16 * bits T + 2 * bits (qep + 1) + 83000 := by
  have _ := hb_ell (ℓ := ℓ) hℓ
  rdsl_ub! using [SimFig8Kept.eqFig8CAtomicE_descBits_le, toWireAtomicE_descBits_le,
    SimFig8State.mInTransitE_descBits_le, SimFig8Kept.defaultMcAtomicE_descBits_le,
    fwdOnAcceptC_descBits_le, fwdScAcceptUpdateE_descBits_le]

private theorem fwdEvictC_descBits_le (hℓ : ℓ < 10 ^ 6) (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    cBits (fwdEvictC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE pkE pq'E c'E) ≤
      eBits stE + eBits qBE + eBits wE + eBits isDelE + eBits pkE + eBits pq'E + eBits c'E +
      48 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) + 87000 := by
  have _ := hb_ell (ℓ := ℓ) hℓ; have _ := SimFig8SpqrDesc.bits_L_le_budget q qep
  have _ := bits_50k_le_budget q qep; have _ := SimFig8SpqrDesc.bits_qep1_le_budget q qep
  rdsl_ub! using [SimFig8State.mSafeInjE_descBits_le, fwdProbeC_descBits_le, fwdAnswerC_descBits_le]

private theorem fwdHookC_descBits_le (hℓ : ℓ < 10 ^ 6) (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfStepT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (isDelE : Expr AOps Γ .bool) (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK)
    (pq'E : Expr AOps Γ (B 32)) (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    cBits (fwdHookC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E honestCE c'E) ≤
      eBits stE + eBits qBE + eBits wE + eBits isDelE + eBits ci?E + eBits pkE + eBits pq'E +
      eBits honestCE + eBits c'E + 200 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) + 340000 := by
  have _ := hb_ell (ℓ := ℓ) hℓ; have _ := SimFig8SpqrDesc.bits_L_le_budget q qep
  have _ := bits_50k_le_budget q qep; have _ := bits_25k1_le_budget q qep
  have _ := SimFig8SpqrDesc.bits_qep1_le_budget q qep
  rdsl_ub! using [fwdAnswerC_descBits_le, SimFig8Kept.eqFig8CAtomicE_descBits_le,
    SimFig8State.mSafeInjE_descBits_le, fwdEvalCKSC_descBits_le, fwdProbeC_descBits_le,
    fwdResyncC_descBits_le]

theorem fwdRecvNewC_descBits_le (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    cBits (fwdRecvNewC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) ≤
      2 ^ 19 + 2 ^ 11 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have _ := hb_ell (ℓ := ℓ) hℓ
  rdsl_ub! using [SimFig8Crypto.lctSaltEqOfLctAtomicE_descBits_le,
    SimFig8Crypto.isZeroPtOptAtomicE_descBits_le, SimFig8State.mInWinE_descBits_le,
    SimFig8State.anyChainKeyNoneE_descBits_le, SimFig8State.ssSetAmb_descBits_le,
    SimFig8State.scSetBase_descBits_le, fwdEvictC_descBits_le, fwdHookC_descBits_le]

theorem fwdRecvSameC_queries (qep q : ℕ) :
    (fwdRecvSameC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  dsimp only [fwdRecvSameC]; simp only [Comp.queries]
  exact Nat.max_le.mpr ⟨by omega,
    fwdHookC_queries C K idA idB Dh encPt encT decT lam qep q _ _ _ _ _ _ _ _ _⟩

theorem fwdRecvSameC_cost (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    (fwdRecvSameC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q).cost ≤
      26000000 + 15000000 * q + 512 * bits (qep + 1) := by
  rdsl_ub! using [SimFig8State.cost_getChainDE, SimFig8State.cost_ghostRejectsE,
    SimFig8Crypto.lctSaltEqOfLctAtomicE_cost, fwdHookC_cost]

theorem fwdRecvSameC_descBits_le (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    cBits (fwdRecvSameC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) ≤
      2 ^ 19 + 2 ^ 11 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have _ := hb_ell (ℓ := ℓ) hℓ
  rdsl_ub! using [SimFig8State.getChainDE_descBits_le, SimFig8State.ghostRejectsE_descBits_le,
    SimFig8Crypto.lctSaltEqOfLctAtomicE_descBits_le, fwdHookC_descBits_le]

theorem fwdRecvDispatchC_queries (q : ℕ)
    (newBranchC : Comp AOps IDF [dfRecvNewInT ℓ Pt] (dfRecvOutT ℓ Pt))
    (sameBranchC : Comp AOps IDF [dfRecvSameInT ℓ Pt] (dfRecvOutT ℓ Pt))
    (hnew : newBranchC.queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (hsame : sameBranchC.queries (fun _ => 1) (fun _ => 0) ≤ 1) :
    (fwdRecvDispatchC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam q
      newBranchC sameBranchC).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  dsimp only [fwdRecvDispatchC]
  simp only [Comp.queries, SimFig8Crypto.parseRecvAtomicC_queries,
    AtomicSessionBridge.renComp_queries, Nat.zero_add]
  exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨hnew, hsame⟩⟩⟩

theorem fwdRecvDispatchC_cost (q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (newBranchC : Comp AOps IDF [dfRecvNewInT ℓ Pt] (dfRecvOutT ℓ Pt))
    (sameBranchC : Comp AOps IDF [dfRecvSameInT ℓ Pt] (dfRecvOutT ℓ Pt)) :
    (fwdRecvDispatchC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam q
      newBranchC sameBranchC).cost ≤
      135000000 + 1000000 * q + max newBranchC.cost sameBranchC.cost := by
  rdsl_ub! using [SimFig8State.cost_mInTransitE, SimFig8State.cost_mSafeInjE,
    SimFig8Crypto.injOKAtomicE_cost, SimFig8Crypto.parseRecvAtomicC_cost,
    SimFig8State.cost_findChainIdxE, SimFig8State.cost_sOpPure, AtomicSessionBridge.renComp_cost]

theorem fwdRecvDispatchC_descBits_le (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (newBranchC : Comp AOps IDF [dfRecvNewInT ℓ Pt] (dfRecvOutT ℓ Pt))
    (sameBranchC : Comp AOps IDF [dfRecvSameInT ℓ Pt] (dfRecvOutT ℓ Pt)) :
    cBits (fwdRecvDispatchC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam q
        newBranchC sameBranchC) ≤
      2 ^ 18 + 2 ^ 10 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) +
      cBits newBranchC + cBits sameBranchC := by
  have _ := hb_ell (ℓ := ℓ) hℓ; have _ := SimFig8SpqrDesc.bits_L_le_budget q qep
  have hwk : ∀ {A : Ty ASig} {Δ : List (Ty ASig)} {u : Ty ASig} (v : _root_.ReductionDsl.Var [A] u),
      KemFailRedLoopAndCost.varIdx (singletonWk (Δ := Δ) v) = KemFailRedLoopAndCost.varIdx v :=
    fun v => by match v with | .zero => rfl
  have hrn1 := SimFig8SpqrDesc.renComp_descBits_eq atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
    (singletonWk (A := dfRecvNewInT ℓ Pt) (Δ := [parseOutT ℓ Pt, Ty.opt (parseOutT ℓ Pt), dfRecvInT ℓ Pt]))
    newBranchC hwk
  have hrn2 := SimFig8SpqrDesc.renComp_descBits_eq atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
    (singletonWk (A := dfRecvSameInT ℓ Pt)
      (Δ := [Ty.nat, parseOutT ℓ Pt, Ty.opt (parseOutT ℓ Pt), dfRecvInT ℓ Pt])) sameBranchC hwk
  let _ := (inferInstance : SampleableType Pt)
  rdsl_ub_step! keeping [AtomicSessionBridge.renComp] using [SimFig8State.mInTransitE_descBits_le,
    SimFig8State.mSafeInjE_descBits_le, SimFig8Crypto.injOKAtomicE_descBits_le,
    SimFig8Crypto.parseRecvAtomicC_descBits_le, SimFig8State.findChainIdxE_descBits_le,
    SimFig8State.descBits_sOpPure]
  rw [hrn1, hrn2]; omega

end Builders

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
