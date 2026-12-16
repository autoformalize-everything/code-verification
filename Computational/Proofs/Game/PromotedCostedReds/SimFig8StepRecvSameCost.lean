/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SpqrDesc
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Atomic `SimFig8` Receive Programs and Static Bounds

Defines the `ReductionDsl` programs over `atomicSessionOps` and `fig8SmIface` for the `SimFig8`
existing-chain receive path and proves their static query, cost, and description-bit bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp bits
  atomicSig atomicSessionOps fig8SmIface GhostStT smQT smRT smRrT
  recvResultT B PK PtT PlainT lpubT lctT fig8CtT SMTag)
open CryptoGames.CKA (DHFun)
open CryptoGames.SM (posTy orE boolEq isSomeE otherE senderOfE pGet pSet)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSessionOpDescBits atomicExprDescBits atomicCompDescBits)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (simFullT simBaseT simMirT simRecT ghostChainT keptT snapT sentEntryT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State
  (sOpPure eLet eMapOpt srecPos mSafeInjE mInTransitE mAcceptE mChallContainsE mTrivialE
   ghostAcceptC ghostRejectsE pushChainE findChainIdxE getChainDE modifyChainAcceptC
   ssMir ssPq ssPn ssUnackA ssHonest ssChains ssAmb ssStopped ssMk ssSetMirWin
   scBase scKept scSent scSnaps scMk)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
  (kDecOutT orElseOptE knownSeedDecryptAtomicFastC lctSaltEqOfLctAtomicE injOKAtomicE
   parseOutT parseRecvAtomicC toWireAtomicE toWireAtomicE_cost toWireAtomicE_descBits_le)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
  (eqFig8CAtomicE keptRecvAtomicE keptEvalAtomicE sentEvalAtomicE)

/-! ## Input and output types -/

abbrev recvOutT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simFullT ℓ Pt)

abbrev smRrFullT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)

/-- Input tuple `(s, (qB, (w, (isDel, (t, (i, (m, (ci?, (Tpk, pq')))))))))` for `onAcceptPure`. -/
abbrev onAcceptInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simBaseT ℓ Pt) (.prod .bool (.prod (B 32) (.prod .bool
    (.prod .nat (.prod .nat (.prod PlainT (.prod (.opt .nat) (.prod PK (B 32)))))))))

/-- Input tuple `(s, (qB, (w, (isDel, (ci?, (Tpk, (pq', res)))))))` for `onAnswerPure`. -/
abbrev onAnswerInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simBaseT ℓ Pt) (.prod .bool (.prod (B 32) (.prod .bool
    (.prod (.opt .nat) (.prod PK (.prod (B 32) (.opt (smRrFullT ℓ Pt))))))))

/-- Input tuple `(sC, (qB, (w, (c, c'))))` for `evalCKS`. -/
abbrev evalCKInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.prod .bool (.prod (B 32)
    (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)))))

/-- Input tuple `(sC, (qB, (w, (ci?, (Tpk, (pq', (c, r)))))))` for `semResyncHookS`. -/
abbrev resyncInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.prod .bool (.prod (B 32) (.prod (.opt .nat)
    (.prod PK (.prod (B 32) (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (.opt (kDecOutT ℓ Pt))))))))

/-- Input tuple `(sC, (qB, (w, (isDel, (ci?, (Tpk, (pq', c')))))))` for `semFwdAnswerHookS`. -/
abbrev fwdAnsInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.prod .bool (.prod (B 32) (.prod .bool
    (.prod (.opt .nat) (.prod PK (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))))))

/-- Input tuple `(sC, (qB, (w, (isDel, (ci?, (Tpk, (pq', (honestC, c'))))))))` for `semFwdHookS`. -/
abbrev fwdHookInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.prod .bool (.prod (B 32) (.prod .bool (.prod (.opt .nat)
    (.prod PK (.prod (B 32) (.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))
      (fig8CtT (ℓ := ℓ) (Pt := Pt)))))))))

/-- Input tuple `(sC, (qB, (w, (isDel, (parsed, (honestC, ci))))))` for `semRecvSameBranch`. -/
abbrev recvSameInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.prod .bool (.prod (B 32) (.prod .bool
    (.prod (parseOutT ℓ Pt) (.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) .nat)))))

/-- Input tuple `(sC, (qB, (w, (isDel, (parsed, honestC)))))` for `semRecvNewBranch`. -/
abbrev recvNewInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.prod .bool (.prod (B 32) (.prod .bool
    (.prod (parseOutT ℓ Pt) (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))))))

/-! ## Atomic programs -/

section Programs

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {ℓ : ℕ} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "FIface" => fig8SmIface ℓ Pt

@[expose] def onAccBase {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAcceptInpT ℓ Pt)) : Expr O' Γ (simBaseT ℓ Pt) := .fst x
@[expose] def onAccQ {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAcceptInpT ℓ Pt)) : Expr O' Γ .bool := .fst (.snd x)
@[expose] def onAccW {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAcceptInpT ℓ Pt)) : Expr O' Γ (B 32) := .fst (.snd (.snd x))
@[expose] def onAccIsDel {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAcceptInpT ℓ Pt)) : Expr O' Γ .bool := .fst (.snd (.snd (.snd x)))
@[expose] def onAccT {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAcceptInpT ℓ Pt)) : Expr O' Γ .nat := .fst (.snd (.snd (.snd (.snd x))))
@[expose] def onAccI {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAcceptInpT ℓ Pt)) : Expr O' Γ .nat := .fst (.snd (.snd (.snd (.snd (.snd x)))))
@[expose] def onAccM {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAcceptInpT ℓ Pt)) : Expr O' Γ PlainT := .fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
@[expose] def onAccCi? {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAcceptInpT ℓ Pt)) : Expr O' Γ (.opt .nat) := .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd x)))))))
@[expose] def onAccPk {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAcceptInpT ℓ Pt)) : Expr O' Γ PK := .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))))
@[expose] def onAccPq' {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAcceptInpT ℓ Pt)) : Expr O' Γ (B 32) := .snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))))

@[expose] def ssAcceptUpdate {O' : Ops ASig} {Γ}
    (sE : Expr O' Γ (simBaseT ℓ Pt)) (qE : Expr O' Γ .bool) (mirE : Expr O' Γ (simMirT ℓ Pt))
    (csE : Expr O' Γ (.list (ghostChainT ℓ Pt))) (pq'E : Expr O' Γ (B 32)) :
    Expr O' Γ (simBaseT ℓ Pt) :=
  ssMk mirE (pSet (ssPq sE) qE pq'E) (ssPn sE) (.and (ssUnackA sE) qE)
    (ssHonest sE) (pSet (ssChains sE) qE csE) (ssAmb sE) (ssStopped sE)

/-- Atomic computation implementing `onAcceptPure`. -/
@[expose] def onAcceptPureAtomicC (L qep : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (onAcceptInpT ℓ Pt)) :
    Comp AOps FIface Γ (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)) :=
  .bind (.ret inpE)
    (.bind
      (.caseOpt (onAccCi? .v0)
        (.bind
          (ghostAcceptC FIface
            (.pair (.some (onAccPk .v0)) (.pair (onAccT .v0) (.pair (.nat 0) .nil)))
            (onAccI .v0))
          (.ret (pushChainE (pGet (ssChains (onAccBase .v1)) (onAccQ .v1)) .v0)))
        (modifyChainAcceptC FIface (pGet (ssChains (onAccBase .v1)) (onAccQ .v1)) .v0 (onAccI .v1)))
      (.ret
        (let cs0 : Expr AOps _ (.list (ghostChainT ℓ Pt)) := .v0
         let x0 : Expr AOps _ (onAcceptInpT ℓ Pt) := .v1
         let s0 := onAccBase x0
         let q0 := onAccQ x0
         let w0 := onAccW x0
         let isDel0 := onAccIsDel x0
         let t0 := onAccT x0
         let i0 := onAccI x0
         let m0 := onAccM x0
         let pq'0 := onAccPq' x0
         .ite isDel0
           (.caseOpt (mInTransitE L (ssMir s0) (otherE q0) w0)
             (.pair .none s0)
             (let r0 : Expr AOps _ (simRecT ℓ Pt) := .v0
              let cs1 : Expr AOps _ (.list (ghostChainT ℓ Pt)) := .v1
              let x1 : Expr AOps _ (onAcceptInpT ℓ Pt) := .v2
              let s1 := onAccBase x1
              let q1 := onAccQ x1
              let t1 := onAccT x1
              let i1 := onAccI x1
              let m1 := onAccM x1
              let pq'1 := onAccPq' x1
              let posR := srecPos r0
              .pair
                (.some (.inr (.pair t1 (.pair i1
                  (.ite (mChallContainsE L (ssMir s1) posR) .none (.some m1))))))
                (ssAcceptUpdate s1 q1 (mAcceptE L (ssMir s1) q1 posR) cs1 pq'1)))
           (.ite (.lt (.nat (qep + 1)) t0)
             (.pair (.some (.inl .unit)) s0)
             (let posInj : Expr AOps _ posTy := .pair (otherE q0) (.pair t0 i0)
              .ite (mTrivialE L (ssMir s0) posInj)
                (.pair
                  (.some (.inr (.pair t0 (.pair i0 (.some m0)))))
                  (ssAcceptUpdate s0 q0 (mAcceptE L (ssMir s0) q0 posInj) cs0 pq'0))
                (.pair (.some (.inl .unit)) (ssSetMirWin s0)))))))

@[expose] def onAnsBase {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAnswerInpT ℓ Pt)) : Expr O' Γ (simBaseT ℓ Pt) := .fst x
@[expose] def onAnsQ {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAnswerInpT ℓ Pt)) : Expr O' Γ .bool := .fst (.snd x)
@[expose] def onAnsW {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAnswerInpT ℓ Pt)) : Expr O' Γ (B 32) := .fst (.snd (.snd x))
@[expose] def onAnsIsDel {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAnswerInpT ℓ Pt)) : Expr O' Γ .bool := .fst (.snd (.snd (.snd x)))
@[expose] def onAnsCi? {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAnswerInpT ℓ Pt)) : Expr O' Γ (.opt .nat) := .fst (.snd (.snd (.snd (.snd x))))
@[expose] def onAnsPk {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAnswerInpT ℓ Pt)) : Expr O' Γ PK := .fst (.snd (.snd (.snd (.snd (.snd x)))))
@[expose] def onAnsPq' {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAnswerInpT ℓ Pt)) : Expr O' Γ (B 32) := .fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
@[expose] def onAnsRes {O' : Ops ASig} {Γ} (x : Expr O' Γ (onAnswerInpT ℓ Pt)) : Expr O' Γ (.opt (smRrFullT ℓ Pt)) := .snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))

/-- Atomic computation implementing `onAnswerPure`. -/
@[expose] def onAnswerPureAtomicC (L qep : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (onAnswerInpT ℓ Pt)) :
    Comp AOps FIface Γ (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)) :=
  .bind (.ret inpE)
    (.caseOpt (onAnsRes .v0)
      (.ret (.pair (.some (.inl .unit)) (onAnsBase .v0)))
      (.caseSum .v0
        (.ret (.pair (.some (.inl .unit)) (onAnsBase .v2)))
        (let acc0 : Expr AOps _ (.prod .nat (.prod .nat (.opt (.prod lpubT PlainT)))) := .v0
         let x2 : Expr AOps _ (onAnswerInpT ℓ Pt) := .v2
         let mDef : Expr AOps _ PlainT :=
           .caseOpt (.snd (.snd acc0)) (sOpPure .plainDefault .unit) (.snd .v0)
         onAcceptPureAtomicC L qep
           (.pair (onAnsBase x2) (.pair (onAnsQ x2) (.pair (onAnsW x2)
             (.pair (onAnsIsDel x2) (.pair (.fst acc0) (.pair (.fst (.snd acc0))
               (.pair mDef (.pair (onAnsCi? x2) (.pair (onAnsPk x2) (onAnsPq' x2)))))))))))))

/-- Atomic computation implementing `evalCKS`. -/
@[expose] def evalCKSAtomicC (idA idB : IdentityKey) (L B_cap T Kc : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (evalCKInpT ℓ Pt)) :
    Comp AOps FIface Γ (.opt (.opt (kDecOutT ℓ Pt))) :=
  .bind (.ret inpE)
    (let sC0 : Expr AOps _ (simFullT ℓ Pt) := .fst .v0
     let q0 : Expr AOps _ .bool := .fst (.snd .v0)
     let w0 : Expr AOps _ (B 32) := .fst (.snd (.snd .v0))
     let c0 : Expr AOps _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd (.snd (.snd .v0)))
     let c'0 : Expr AOps _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd (.snd (.snd .v0)))
     let predE : Expr AOps _ (.opt (.opt (kDecOutT ℓ Pt))) :=
       orElseOptE
         (keptEvalAtomicE idA idB T B_cap (pGet (scKept sC0) q0) c'0)
         (sentEvalAtomicE idA idB L B_cap (scSent sC0) c0 c'0)
     .caseOpt predE
       (knownSeedDecryptAtomicFastC idA idB L Kc B_cap FIface
         (scSnaps sC0) q0 (.fst (.fst c0)) w0 c'0)
       (.ret (.some .v0)))

@[expose] def inTransitHonestE (L : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) : Expr AOps Γ .bool :=
  eLet (.pair sCE (.pair qBE c'E))
    (.and
      (.anyB L (ssHonest (scBase (.fst .v0)))
        (eqFig8CAtomicE (.snd .v0) (.snd (.snd .v1))))
      (isSomeE (mInTransitE L (ssMir (scBase (.fst .v0)))
        (otherE (.fst (.snd .v0))) (toWireAtomicE (.snd (.snd .v0))))))

@[expose] def honestFindE (L : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) :=
  eLet (.pair sCE (.pair qBE wE))
    (eMapOpt
      (.findB L (ssHonest (scBase (.fst .v0)))
        (.and
          (sOpPure (.bytesEq 32 32) (.pair (.fst .v0) (.snd (.snd .v1))))
          (boolEq (senderOfE (.fst (.fst (.snd .v0)))) (otherE (.fst (.snd .v1))))))
      (.snd .v0))

@[expose] def mkCE {Γ : List (Ty ASig)}
    (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (tE : Expr AOps Γ .nat) (T?E : Expr AOps Γ (.opt PtT))
    (lctE : Expr AOps Γ (lctT (ℓ := ℓ) (Pt := Pt))) :
    Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
  eLet (.pair honestCE (.pair (.pair tE T?E) lctE))
    (.caseOpt (.fst .v0) (.snd .v0)
      (.ite (lctSaltEqOfLctAtomicE .v0 (.snd (.snd .v1))) .v0 (.snd .v1)))

@[expose] def recvRefuseE (L : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool) : Expr AOps Γ .bool :=
  eLet (.pair sCE (.pair qBE (.pair wE isDelE)))
    (let base0 : Expr AOps _ (simBaseT ℓ Pt) := scBase (.fst .v0)
     let mir0 : Expr AOps _ (simMirT ℓ Pt) := ssMir base0
     let q0 : Expr AOps _ .bool := .fst (.snd .v0)
     let w0 : Expr AOps _ (B 32) := .fst (.snd (.snd .v0))
     let isDel0 : Expr AOps _ .bool := .snd (.snd (.snd .v0))
     let inTrSome : Expr AOps _ .bool := isSomeE (mInTransitE L mir0 (otherE q0) w0)
     orE (ssStopped base0)
       (orE (Expr.fst (.snd mir0))
         (orE (.and isDel0 (.not inTrSome))
           (.and (.not isDel0)
             (orE inTrSome
               (orE (.not (mSafeInjE mir0)) (.not (injOKAtomicE w0))))))))

@[expose] def scUpdateKeptRecv (idA idB : IdentityKey) (T : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Expr AOps Γ (.prod (keptT ℓ Pt) (keptT ℓ Pt)) :=
  pSet (scKept sCE) qBE (keptRecvAtomicE idA idB T (pGet (scKept sCE) qBE) cE)

@[expose] def rsySC {O' : Ops ASig} {Γ} (x : Expr O' Γ (resyncInpT ℓ Pt)) : Expr O' Γ (simFullT ℓ Pt) := .fst x
@[expose] def rsyQ {O' : Ops ASig} {Γ} (x : Expr O' Γ (resyncInpT ℓ Pt)) : Expr O' Γ .bool := .fst (.snd x)
@[expose] def rsyW {O' : Ops ASig} {Γ} (x : Expr O' Γ (resyncInpT ℓ Pt)) : Expr O' Γ (B 32) := .fst (.snd (.snd x))
@[expose] def rsyCi? {O' : Ops ASig} {Γ} (x : Expr O' Γ (resyncInpT ℓ Pt)) : Expr O' Γ (.opt .nat) := .fst (.snd (.snd (.snd x)))
@[expose] def rsyPk {O' : Ops ASig} {Γ} (x : Expr O' Γ (resyncInpT ℓ Pt)) : Expr O' Γ PK := .fst (.snd (.snd (.snd (.snd x))))
@[expose] def rsyPq' {O' : Ops ASig} {Γ} (x : Expr O' Γ (resyncInpT ℓ Pt)) : Expr O' Γ (B 32) := .fst (.snd (.snd (.snd (.snd (.snd x)))))
@[expose] def rsyC {O' : Ops ASig} {Γ} (x : Expr O' Γ (resyncInpT ℓ Pt)) : Expr O' Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
@[expose] def rsyR {O' : Ops ASig} {Γ} (x : Expr O' Γ (resyncInpT ℓ Pt)) : Expr O' Γ (.opt (kDecOutT ℓ Pt)) := .snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))

/-- Atomic computation implementing `semResyncHookS` with `fig8IdSemHook none`. -/
@[expose] def semResyncAtomicC (idA idB : IdentityKey) (L qep T : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (resyncInpT ℓ Pt)) :
    Comp AOps FIface Γ (recvOutT ℓ Pt) :=
  .bind (.ret inpE)
    (.caseOpt (rsyR .v0)
      (.ret (.pair (.some (.inl .unit)) (rsySC .v0)))
      (.bind (.query SMTag.dl (.pair (rsyQ .v1) (rsyC .v1)))
        (.caseOpt .v0
          (.ret (.pair (.some (.inl .unit)) (rsySC .v2)))
          (.caseSum .v0
            (.ret (.pair (.some (.inl .unit)) (rsySC .v4)))
            (.bind
              (onAcceptPureAtomicC L qep
                (.pair (scBase (rsySC .v4)) (.pair (rsyQ .v4) (.pair (rsyW .v4)
                  (.pair (.bool true) (.pair (.fst .v3) (.pair (.fst (.snd .v3))
                    (.pair (.snd (.snd (.snd .v3)))
                      (.pair (rsyCi? .v4) (.pair (rsyPk .v4) (rsyPq' .v4)))))))))))
              (.ret
                (.pair (.fst .v0)
                  (scMk (.snd .v0)
                    (scUpdateKeptRecv idA idB T (rsySC .v5) (rsyQ .v5) (rsyC .v5))
                    (scSent (rsySC .v5)) (scSnaps (rsySC .v5))))))))))

@[expose] def fwaSC {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdAnsInpT ℓ Pt)) : Expr O' Γ (simFullT ℓ Pt) := .fst x
@[expose] def fwaQ {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdAnsInpT ℓ Pt)) : Expr O' Γ .bool := .fst (.snd x)
@[expose] def fwaW {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdAnsInpT ℓ Pt)) : Expr O' Γ (B 32) := .fst (.snd (.snd x))
@[expose] def fwaIsDel {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdAnsInpT ℓ Pt)) : Expr O' Γ .bool := .fst (.snd (.snd (.snd x)))
@[expose] def fwaCi? {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdAnsInpT ℓ Pt)) : Expr O' Γ (.opt .nat) := .fst (.snd (.snd (.snd (.snd x))))
@[expose] def fwaPk {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdAnsInpT ℓ Pt)) : Expr O' Γ PK := .fst (.snd (.snd (.snd (.snd (.snd x)))))
@[expose] def fwaPq' {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdAnsInpT ℓ Pt)) : Expr O' Γ (B 32) := .fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
@[expose] def fwaC' {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdAnsInpT ℓ Pt)) : Expr O' Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))

@[expose] def isResAcceptedE {O' : Ops ASig} {Γ} (resE : Expr O' Γ (.opt (smRrFullT ℓ Pt))) :
    Expr O' Γ .bool :=
  .caseOpt resE (.bool false) (.caseSum .v0 (.bool false) (.bool true))

/-- Atomic computation implementing `semFwdAnswerHookS` with `fig8IdSemHook none`. -/
@[expose] def semFwdAnswerAtomicC (idA idB : IdentityKey) (L qep T : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (fwdAnsInpT ℓ Pt)) :
    Comp AOps FIface Γ (recvOutT ℓ Pt) :=
  .bind (.ret inpE)
    (.bind
      (Comp.ite (t := .opt (smRrFullT ℓ Pt))
        (inTransitHonestE L (fwaSC .v0) (fwaQ .v0) (fwaC' .v0))
        (Comp.query (I := FIface) SMTag.dl (.pair (fwaQ .v0) (fwaC' .v0)))
        (Comp.query (I := FIface) SMTag.ij (.pair (fwaQ .v0) (fwaC' .v0))))
      (.bind
        (onAnswerPureAtomicC L qep
          (.pair (scBase (fwaSC .v1)) (.pair (fwaQ .v1) (.pair (fwaW .v1)
            (.pair (fwaIsDel .v1) (.pair (fwaCi? .v1)
              (.pair (fwaPk .v1) (.pair (fwaPq' .v1) .v0))))))))
        (.ret
          (let sC2 := fwaSC .v2
           let keptNew :=
             .ite (isResAcceptedE .v1)
               (scUpdateKeptRecv idA idB T sC2 (fwaQ .v2) (fwaC' .v2))
               (scKept sC2)
           .pair (.fst .v0)
             (scMk (.snd .v0) keptNew (scSent sC2) (scSnaps sC2))))))

@[expose] def fwhSC {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdHookInpT ℓ Pt)) : Expr O' Γ (simFullT ℓ Pt) := .fst x
@[expose] def fwhQ {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdHookInpT ℓ Pt)) : Expr O' Γ .bool := .fst (.snd x)
@[expose] def fwhW {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdHookInpT ℓ Pt)) : Expr O' Γ (B 32) := .fst (.snd (.snd x))
@[expose] def fwhIsDel {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdHookInpT ℓ Pt)) : Expr O' Γ .bool := .fst (.snd (.snd (.snd x)))
@[expose] def fwhCi? {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdHookInpT ℓ Pt)) : Expr O' Γ (.opt .nat) := .fst (.snd (.snd (.snd (.snd x))))
@[expose] def fwhPk {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdHookInpT ℓ Pt)) : Expr O' Γ PK := .fst (.snd (.snd (.snd (.snd (.snd x)))))
@[expose] def fwhPq' {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdHookInpT ℓ Pt)) : Expr O' Γ (B 32) := .fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
@[expose] def fwhHonest {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdHookInpT ℓ Pt)) : Expr O' Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) := .fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd x)))))))
@[expose] def fwhC' {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdHookInpT ℓ Pt)) : Expr O' Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd x)))))))

@[expose] def fwhToAnsInp {O' : Ops ASig} {Γ} (x : Expr O' Γ (fwdHookInpT ℓ Pt)) :
    Expr O' Γ (fwdAnsInpT ℓ Pt) :=
  .pair (fwhSC x) (.pair (fwhQ x) (.pair (fwhW x) (.pair (fwhIsDel x)
    (.pair (fwhCi? x) (.pair (fwhPk x) (.pair (fwhPq' x) (fwhC' x)))))))

/-- Atomic computation implementing `semFwdHookS` with `fig8IdSemHook none`. -/
@[expose] def semFwdHookAtomicC (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (fwdHookInpT ℓ Pt)) :
    Comp AOps FIface Γ (recvOutT ℓ Pt) :=
  .bind (.ret inpE)
    (.caseOpt (fwhHonest .v0)
      (semFwdAnswerAtomicC idA idB L qep T (fwhToAnsInp .v0))
      (.ite
        (.and (.not (eqFig8CAtomicE .v0 (fwhC' .v1)))
          (.and (fwhIsDel .v1) (.not (mSafeInjE (ssMir (scBase (fwhSC .v1)))))))
        (.bind
          (evalCKSAtomicC idA idB L B_cap T Kc
            (.pair (fwhSC .v1) (.pair (fwhQ .v1) (.pair (fwhW .v1) (.pair .v0 (fwhC' .v1))))))
          (.caseOpt .v0
            (.ret (.pair (.some (.inl .unit)) (fwhSC .v2)))
            (semResyncAtomicC idA idB L qep T
              (.pair (fwhSC .v3) (.pair (fwhQ .v3) (.pair (fwhW .v3) (.pair (fwhCi? .v3)
                (.pair (fwhPk .v3) (.pair (fwhPq' .v3) (.pair .v2 .v0))))))))))
        (semFwdAnswerAtomicC idA idB L qep T (fwhToAnsInp .v1))))

@[expose] def poPq' {O' : Ops ASig} {Γ} (p : Expr O' Γ (parseOutT ℓ Pt)) : Expr O' Γ (B 32) := .fst p
@[expose] def poI {O' : Ops ASig} {Γ} (p : Expr O' Γ (parseOutT ℓ Pt)) : Expr O' Γ .nat := .fst (.snd p)
@[expose] def poPk {O' : Ops ASig} {Γ} (p : Expr O' Γ (parseOutT ℓ Pt)) : Expr O' Γ PK := .fst (.snd (.snd p))
@[expose] def poT? {O' : Ops ASig} {Γ} (p : Expr O' Γ (parseOutT ℓ Pt)) : Expr O' Γ (.opt PtT) := .fst (.snd (.snd (.snd p)))
@[expose] def poLct {O' : Ops ASig} {Γ} (p : Expr O' Γ (parseOutT ℓ Pt)) : Expr O' Γ (lctT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd (.snd (.snd p)))

@[expose] def rsmSC {O' : Ops ASig} {Γ} (x : Expr O' Γ (recvSameInpT ℓ Pt)) : Expr O' Γ (simFullT ℓ Pt) := .fst x
@[expose] def rsmQ {O' : Ops ASig} {Γ} (x : Expr O' Γ (recvSameInpT ℓ Pt)) : Expr O' Γ .bool := .fst (.snd x)
@[expose] def rsmW {O' : Ops ASig} {Γ} (x : Expr O' Γ (recvSameInpT ℓ Pt)) : Expr O' Γ (B 32) := .fst (.snd (.snd x))
@[expose] def rsmIsDel {O' : Ops ASig} {Γ} (x : Expr O' Γ (recvSameInpT ℓ Pt)) : Expr O' Γ .bool := .fst (.snd (.snd (.snd x)))
@[expose] def rsmParsed {O' : Ops ASig} {Γ} (x : Expr O' Γ (recvSameInpT ℓ Pt)) : Expr O' Γ (parseOutT ℓ Pt) := .fst (.snd (.snd (.snd (.snd x))))
@[expose] def rsmHonest {O' : Ops ASig} {Γ} (x : Expr O' Γ (recvSameInpT ℓ Pt)) : Expr O' Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) := .fst (.snd (.snd (.snd (.snd (.snd x)))))
@[expose] def rsmCi {O' : Ops ASig} {Γ} (x : Expr O' Γ (recvSameInpT ℓ Pt)) : Expr O' Γ .nat := .snd (.snd (.snd (.snd (.snd (.snd x)))))

/-- Atomic computation implementing the existing-chain receive branch `semRecvSameBranch`. -/
@[expose] def recvSameBranchAtomicC (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (recvSameInpT ℓ Pt)) :
    Comp AOps FIface Γ (recvOutT ℓ Pt) :=
  .bind (.ret inpE)
    (let gE := getChainDE (pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0)) (rsmCi .v0)
     let p0 := rsmParsed .v0
     .ite (ghostRejectsE gE (poI p0))
       (.ret (.pair (.some (.inl .unit)) (rsmSC .v0)))
       (semFwdHookAtomicC idA idB L qep B_cap T Kc
         (.pair (rsmSC .v0) (.pair (rsmQ .v0) (.pair (rsmW .v0) (.pair (rsmIsDel .v0)
           (.pair (.some (rsmCi .v0)) (.pair (poPk p0) (.pair (poPq' p0)
             (.pair (rsmHonest .v0)
               (mkCE (rsmHonest .v0) (.fst (.snd gE)) (poT? p0) (poLct p0))))))))))))

end Programs

/-! ## Static cost and description bounds -/

section StaticBounds

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {ℓ : ℕ} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

set_option linter.unusedSimpArgs false

open _root_.ReductionDsl (fsRecvStT fsSendStT fig8StT fig8HdrT ckaStT wireSaltCtT IdKey
  U32 U64 BV256 PB bits_mono AtomicPureOp AtomicSymOp)
open CryptoGames.SM (sendsInE)
open CryptoGames.LibsignalSession (maxForwardJumps)
open CryptoVerification.E2E (toU8 vecU8)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (varIdx atomicTyDescBits atomicSortDescBits atomicPureOpDescBits atomicSymOpDescBits)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State
  (bits_zero bits_eq_of_bounds bits_le_of_lt_pow atomicFig8OpDescBits runFig8WithIds
   cost_runFig8WithIds descBits_runFig8WithIds cost_eLet descBits_eLet cost_eMapOpt descBits_eMapOpt
   cost_sOpPure descBits_sOpPure cost_mSafeInjE mSafeInjE_descBits_le
   cost_mInTransitE mInTransitE_descBits_le cost_mAcceptE mAcceptE_descBits_le
   cost_mChallContainsE mChallContainsE_descBits_le cost_mTrivialE mTrivialE_descBits_le
   cost_ssSetMirWin ssSetMirWin_descBits_le ghostAcceptC_queries ghostAcceptC_cost
   ghostAcceptC_descBits_le cost_ghostRejectsE ghostRejectsE_descBits_le
   cost_pushChainE pushChainE_descBits_le cost_findChainIdxE findChainIdxE_descBits_le
   cost_getChainDE getChainDE_descBits_le modifyChainAcceptC_queries modifyChainAcceptC_cost
   modifyChainAcceptC_descBits_le atomicTyDescBits_fig8StT atomicTyDescBits_fsRecvStT
   atomicTyDescBits_simRecT atomicTyDescBits_simMirT atomicTyDescBits_simBaseT
   atomicTyDescBits_simFullT atomicTyDescBits_fig8CtT atomicTyDescBits_ghostChainT
   atomicTyDescBits_keptT atomicTyDescBits_snapT atomicTyDescBits_sentEntryT atomicTyDescBits_posTy)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SpqrDesc
  (small_bits_bounds bits_mul_le_add bits_clampB_le_budget bits_skipB_le_budget
   bits_L_le_budget bits_qep1_le_budget bits_add_le
   fsRecvExpr_descBits_tight ckaRecvExpr_descBits_le prngUpExpr_descBits_le)
open Computational.Proofs.ReductionDsl.Fig8Atomic
  (fsRecvExpr_cost ckaRecvExpr_cost prngUpExpr_cost)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
  (f8Mk f8Id f8Root f8VS f8VR f8Gamma f8Cur f8Tcur fsReceiveAtomicE fig8ReceiveAtomicE
   sanRSAtomicE sanRSAtomicE_cost sanRSAtomicE_descBits_le sanGammaAtomicE sanGammaAtomicE_descBits_le
   sanAtAtomicE sanAtAtomicE_cost senderToFreshVrAtomicE senderToFreshVrAtomicE_cost
   senderToFreshVrAtomicE_descBits_le eqFig8CAtomicE_cost eqFig8CAtomicE_descBits_le)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
  (cost_orElseOptE descBits_orElseOptE knownSeedDecryptAtomicFastC_queries knownSeedDecryptAtomicFastC_cost
   knownSeedDecryptAtomicFastC_descBits_le lctSaltEqOfLctAtomicE_cost lctSaltEqOfLctAtomicE_descBits_le
   injOKAtomicE_cost injOKAtomicE_descBits_le)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "FIface" => fig8SmIface ℓ Pt
local notation "ADesc" => atomicSessionOpDescBits (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
  (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private theorem bits_le_succ_nat (n : ℕ) : bits n ≤ n + 1 := by
  have h := bits_add_le 0 n; simpa [bits_zero, Nat.add_comm] using h

omit [SampleableType Pt] in
private theorem fsReceiveAtomicE_cost_tight (idA idB : IdentityKey) (B0 B : ℕ) {Γ : List (Ty ASig)}
    (vE : Expr AOps Γ fsRecvStT) (cE : Expr AOps Γ fig8CtT) :
    (fsReceiveAtomicE idA idB B0 B vE cE).cost ≤ vE.cost + cE.cost + 20 * B0 + 3 * bits B + 16 * (ℓ / 32) + 2200300 := by
  rdsl_ub! using [cost_runFig8WithIds, fsRecvExpr_cost]

omit [SampleableType Pt] in
private theorem fsReceiveAtomicE_descBits_tight (idA idB : IdentityKey) (B0 B : ℕ) {Γ : List (Ty ASig)}
    (vE : Expr AOps Γ fsRecvStT) (cE : Expr AOps Γ fig8CtT) :
    atomicExprDescBits ADesc (fsReceiveAtomicE idA idB B0 B vE cE) ≤
      atomicExprDescBits ADesc vE + atomicExprDescBits ADesc cE + 6 * bits B0 + 4 * bits B + 6620 := by
  rdsl_ub! using [descBits_runFig8WithIds, fsRecvExpr_descBits_tight]

omit [SampleableType Pt] in
private theorem fig8ReceiveAtomicE_cost_tight (idA idB : IdentityKey) (B0 B : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ fig8StT) (cE : Expr AOps Γ fig8CtT) :
    (fig8ReceiveAtomicE idA idB B0 B stE cE).cost ≤ stE.cost + cE.cost + 20 * B0 + 5 * bits B + 16 * (ℓ / 32) + 2320000 := by
  rdsl_ub! using [cost_runFig8WithIds, ckaRecvExpr_cost, prngUpExpr_cost, fsReceiveAtomicE_cost_tight]

omit [SampleableType Pt] in
private theorem fig8ReceiveAtomicE_descBits_tight (idA idB : IdentityKey) (B0 B : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ fig8StT) (cE : Expr AOps Γ fig8CtT) :
    atomicExprDescBits ADesc (fig8ReceiveAtomicE idA idB B0 B stE cE) ≤
      atomicExprDescBits ADesc stE + atomicExprDescBits ADesc cE + 6 * bits B0 + 8 * bits B + 11500 := by
  rdsl_ub! using [descBits_runFig8WithIds, ckaRecvExpr_descBits_le, prngUpExpr_descBits_le,
    fsReceiveAtomicE_descBits_tight]

omit [SampleableType Pt] in
private theorem sanAtAtomicE_descBits_tight (T : ℕ) {Γ : List (Ty ASig)}
    (tE : Expr AOps Γ .nat) (stE : Expr AOps Γ fig8StT) :
    atomicExprDescBits ADesc (sanAtAtomicE T tE stE) ≤
      atomicExprDescBits ADesc tE + atomicExprDescBits ADesc stE + 2 * bits T + 1250 := by
  rdsl_ub! using [sanRSAtomicE_descBits_le, sanGammaAtomicE_descBits_le]

omit [SampleableType Pt] in
private theorem keptRecvAtomicE_cost_tight (idA idB : IdentityKey) (T : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr AOps Γ (keptT ℓ Pt)) (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (keptRecvAtomicE idA idB T kE cE).cost ≤
      kE.cost + cE.cost + 21 * T + 16 * (ℓ / 32) + 2420000 := by
  have _ : bits T ≤ T + 1 := bits_le_succ_nat T
  rdsl_ub! using [sanRSAtomicE_cost, fsReceiveAtomicE_cost_tight, sanAtAtomicE_cost, fig8ReceiveAtomicE_cost_tight]

omit [SampleableType Pt] in
private theorem keptRecvAtomicE_descBits_tight (idA idB : IdentityKey) (T : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr AOps Γ (keptT ℓ Pt)) (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    atomicExprDescBits ADesc (keptRecvAtomicE idA idB T kE cE) ≤
      atomicExprDescBits ADesc kE + atomicExprDescBits ADesc cE + 16 * bits T + 20350 := by
  rdsl_ub! using [sanRSAtomicE_descBits_le, fsReceiveAtomicE_descBits_tight, sanAtAtomicE_descBits_tight, fig8ReceiveAtomicE_descBits_tight]

omit [SampleableType Pt] in
private theorem keptEvalAtomicE_cost_tight (idA idB : IdentityKey) (T B : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr AOps Γ (keptT ℓ Pt)) (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (keptEvalAtomicE idA idB T B kE cE).cost ≤
      kE.cost + cE.cost + 21 * T + 5 * bits B + 16 * (ℓ / 32) + 2420000 := by
  have _ : bits T ≤ T + 1 := bits_le_succ_nat T
  rdsl_ub! using [sanRSAtomicE_cost, fsReceiveAtomicE_cost_tight, sanAtAtomicE_cost, fig8ReceiveAtomicE_cost_tight]

omit [SampleableType Pt] in
private theorem keptEvalAtomicE_descBits_tight (idA idB : IdentityKey) (T B : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr AOps Γ (keptT ℓ Pt)) (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    atomicExprDescBits ADesc (keptEvalAtomicE idA idB T B kE cE) ≤
      atomicExprDescBits ADesc kE + atomicExprDescBits ADesc cE + 16 * bits T + 12 * bits B + 20350 := by
  rdsl_ub! using [sanRSAtomicE_descBits_le, fsReceiveAtomicE_descBits_tight, sanAtAtomicE_descBits_tight, fig8ReceiveAtomicE_descBits_tight]

omit [SampleableType Pt] in
private theorem sentEvalAtomicE_cost_tight (idA idB : IdentityKey) (L B : ℕ) {Γ : List (Ty ASig)}
    (sentE : Expr AOps Γ (.list (sentEntryT ℓ Pt))) (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (sentEvalAtomicE idA idB L B sentE cE c'E).cost ≤
      sentE.cost + cE.cost + c'E.cost + L * (ℓ / 16 + 230) + 3 * bits B + 16 * (ℓ / 32) + 2201000 := by
  rdsl_ub_step! using [eqFig8CAtomicE_cost, senderToFreshVrAtomicE_cost, fsReceiveAtomicE_cost_tight]
  have := Nat.mul_le_mul_left L (by omega : 5 + (ℓ / 16 + 210) + 1 ≤ ℓ / 16 + 230); omega

omit [SampleableType Pt] in
private theorem sentEvalAtomicE_descBits_tight (idA idB : IdentityKey) (L B : ℕ) {Γ : List (Ty ASig)}
    (sentE : Expr AOps Γ (.list (sentEntryT ℓ Pt))) (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    atomicExprDescBits ADesc (sentEvalAtomicE idA idB L B sentE cE c'E) ≤
      atomicExprDescBits ADesc sentE + atomicExprDescBits ADesc cE + atomicExprDescBits ADesc c'E + 2 * bits L + 4 * bits B + 8550 := by
  rdsl_ub! using [eqFig8CAtomicE_descBits_le, senderToFreshVrAtomicE_descBits_le, fsReceiveAtomicE_descBits_tight]

private theorem bits_T_le_budget (q qep : ℕ) :
    bits (50000 * q) ≤ 16 + bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have _ := bits_skipB_le_budget q qep
  have _ := bits_mul_le_add (k := 1) (a := 2) (b := 25000 * q) (by omega) (by omega)
  exact le_trans (bits_mono (b := 2 * (25000 * q)) (by omega)) (by omega)

private theorem bits_Kc_le_budget (q qep : ℕ) :
    bits (25001 * q + 25000) ≤ 49 + bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have _ := bits_clampB_le_budget q qep
  have _ := bits_mul_le_add (k := 15) (a := 25001) (b := 2 ^ 32 + q + 2) (by omega) (by omega)
  exact le_trans (bits_mono (b := 25001 * (2 ^ 32 + q + 2)) (by omega)) (by omega)

private theorem bits_clampB_cost (q : ℕ) : bits (2 ^ 32 + q + 2) ≤ q + 35 := by
  have h1 := bits_add_le (2 ^ 32) (q + 2)
  have h232 : bits (2 ^ 32) = 33 := small_bits_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [show 2 ^ 32 + q + 2 = 2 ^ 32 + (q + 2) by omega]; omega

private theorem onAcceptPureAtomicC_queries (L qep : ℕ) {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (onAcceptInpT ℓ Pt)) :
    (onAcceptPureAtomicC L qep inpE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [onAcceptPureAtomicC, Comp.queries, ghostAcceptC_queries, modifyChainAcceptC_queries]

private theorem onAcceptPureAtomicC_cost (L qep : ℕ) {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (onAcceptInpT ℓ Pt)) :
    (onAcceptPureAtomicC L qep inpE).cost ≤ inpE.cost + 650 * L + bits (qep + 1) + 255000 := by
  have _ : 1 ≤ bits (qep + 1) := by unfold bits; omega
  rdsl_ub! using [ghostAcceptC_cost, cost_pushChainE, modifyChainAcceptC_cost,
    cost_mInTransitE, cost_mChallContainsE, cost_mAcceptE, cost_mTrivialE, cost_ssSetMirWin]

private theorem onAcceptPureAtomicC_descBits_le (L qep : ℕ) {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (onAcceptInpT ℓ Pt)) :
    atomicCompDescBits ADesc (fun _ => 8) (fun _ => 8)
      (onAcceptPureAtomicC L qep inpE) ≤
      atomicExprDescBits ADesc inpE + 24 * bits L + 2 * bits (qep + 1) + 28500 := by
  rdsl_ub! using [ghostAcceptC_descBits_le, pushChainE_descBits_le, modifyChainAcceptC_descBits_le,
    mInTransitE_descBits_le, mChallContainsE_descBits_le, mAcceptE_descBits_le,
    mTrivialE_descBits_le, ssSetMirWin_descBits_le]

private theorem onAnswerPureAtomicC_queries (L qep : ℕ) {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (onAnswerInpT ℓ Pt)) :
    (onAnswerPureAtomicC L qep inpE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [onAnswerPureAtomicC, Comp.queries, onAcceptPureAtomicC_queries]

private theorem onAnswerPureAtomicC_cost (L qep : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (onAnswerInpT ℓ Pt)) :
    (onAnswerPureAtomicC L qep inpE).cost ≤ inpE.cost + 650 * L + bits (qep + 1) + 382000 := by
  rdsl_ub! using [onAcceptPureAtomicC_cost, cost_sOpPure]

private theorem onAnswerPureAtomicC_descBits_le (L qep : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (onAnswerInpT ℓ Pt)) :
    atomicCompDescBits ADesc (fun _ => 8) (fun _ => 8)
      (onAnswerPureAtomicC L qep inpE) ≤
      atomicExprDescBits ADesc inpE + 24 * bits L + 2 * bits (qep + 1) + 29350 := by
  have _ : bits ℓ ≤ 20 := bits_le_of_lt_pow (by omega) (by omega)
  rdsl_ub! using [onAcceptPureAtomicC_descBits_le, descBits_sOpPure]

omit [SampleableType Pt] in
private theorem inTransitHonestE_cost (L : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (inTransitHonestE L sCE qBE c'E).cost ≤
      sCE.cost + qBE.cost + c'E.cost + 63100 * L + 200 := by
  rdsl_ub_step! using [eqFig8CAtomicE_cost, toWireAtomicE_cost, cost_mInTransitE]
  have := Nat.mul_le_mul_left L (by omega : 1 + (2 + (ℓ / 16 + 210)) + 1 ≤ 62800)
  have := Nat.mul_le_mul_left L (by omega : 5 + (ℓ / 16 + 210) + 1 ≤ 62800); omega

omit [SampleableType Pt] in
private theorem inTransitHonestE_descBits_le (L : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    atomicExprDescBits ADesc (inTransitHonestE L sCE qBE c'E) ≤
      atomicExprDescBits ADesc sCE + atomicExprDescBits ADesc qBE + atomicExprDescBits ADesc c'E + 4 * bits L + 1900 := by
  rdsl_ub! using [eqFig8CAtomicE_descBits_le, toWireAtomicE_descBits_le, mInTransitE_descBits_le]

private theorem semFwdAnswerAtomicC_queries (idA idB : IdentityKey) (q qep : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (fwdAnsInpT ℓ Pt)) :
    (semFwdAnswerAtomicC idA idB q qep (50000 * q) inpE).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  simp [semFwdAnswerAtomicC, Comp.queries, onAnswerPureAtomicC_queries]

private theorem semFwdAnswerAtomicC_cost (idA idB : IdentityKey) (q qep : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (fwdAnsInpT ℓ Pt)) (hℓ : ℓ < 10 ^ 6) :
    (semFwdAnswerAtomicC idA idB q qep (50000 * q) inpE).cost ≤
      inpE.cost + 4000000 + 1200000 * q + 64 * bits (qep + 1) := by
  rdsl_ub! using [inTransitHonestE_cost, onAnswerPureAtomicC_cost, keptRecvAtomicE_cost_tight]

private theorem semFwdAnswerAtomicC_descBits_tight (idA idB : IdentityKey) (q qep : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (fwdAnsInpT ℓ Pt)) (hℓ : ℓ < 10 ^ 6) :
    atomicCompDescBits ADesc (fun _ => 8) (fun _ => 8)
      (semFwdAnswerAtomicC idA idB q qep (50000 * q) inpE) ≤
      atomicExprDescBits ADesc inpE + 54350 + 46 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have _ := bits_L_le_budget q qep; have _ := bits_qep1_le_budget q qep; have _ := bits_T_le_budget q qep
  rdsl_ub! using [inTransitHonestE_descBits_le, onAnswerPureAtomicC_descBits_le, keptRecvAtomicE_descBits_tight]

private theorem evalCKSAtomicC_cost (idA idB : IdentityKey) (q : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (evalCKInpT ℓ Pt)) :
    (evalCKSAtomicC idA idB q (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) inpE).cost ≤
      inpE.cost + 6750000 + 5000000 * q := by
  have _ := bits_clampB_cost q
  have _ : bits (25001 * q + 25000) ≤ 25001 * q + 25001 := bits_le_succ_nat _
  have _ : q * (ℓ / 16 + 230) ≤ 62730 * q :=
    (Nat.mul_le_mul_left q (by omega : ℓ / 16 + 230 ≤ 62730)).trans_eq (Nat.mul_comm _ _)
  rdsl_ub! using [keptEvalAtomicE_cost_tight, sentEvalAtomicE_cost_tight, cost_orElseOptE, knownSeedDecryptAtomicFastC_cost]

private theorem evalCKSAtomicC_descBits_le (idA idB : IdentityKey) (q qep : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (evalCKInpT ℓ Pt)) :
    atomicCompDescBits ADesc (fun _ => 8) (fun _ => 8)
      (evalCKSAtomicC idA idB q (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) inpE) ≤
      atomicExprDescBits ADesc inpE + 47050 + 52 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have _ := bits_L_le_budget q qep; have _ := bits_clampB_le_budget q qep
  have _ := bits_T_le_budget q qep; have _ := bits_Kc_le_budget q qep
  rdsl_ub! using [keptEvalAtomicE_descBits_tight, sentEvalAtomicE_descBits_tight,
    descBits_orElseOptE, knownSeedDecryptAtomicFastC_descBits_le]

private theorem semResyncAtomicC_cost (idA idB : IdentityKey) (q qep : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (resyncInpT ℓ Pt)) :
    (semResyncAtomicC idA idB q qep (50000 * q) inpE).cost ≤ inpE.cost + 3240000 + 1051000 * q + bits (qep + 1) := by
  rdsl_ub! using [onAcceptPureAtomicC_cost, keptRecvAtomicE_cost_tight]

private theorem semResyncAtomicC_descBits_le (idA idB : IdentityKey) (q qep : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (resyncInpT ℓ Pt)) :
    atomicCompDescBits ADesc (fun _ => 8) (fun _ => 8)
      (semResyncAtomicC idA idB q qep (50000 * q) inpE) ≤
      atomicExprDescBits ADesc inpE + 51150 + 42 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have _ := bits_L_le_budget q qep; have _ := bits_qep1_le_budget q qep; have _ := bits_T_le_budget q qep
  rdsl_ub! using [onAcceptPureAtomicC_descBits_le, keptRecvAtomicE_descBits_tight]

private theorem semFwdHookAtomicC_descBits_tight (idA idB : IdentityKey) (q qep : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (fwdHookInpT ℓ Pt)) (hℓ : ℓ < 10 ^ 6) :
    atomicCompDescBits ADesc (fun _ => 8) (fun _ => 8)
      (semFwdHookAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) inpE) ≤
      atomicExprDescBits ADesc inpE + 211400 + 186 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have hev : ∀ {Δ} (e : Expr AOps Δ (evalCKInpT ℓ Pt)),
      atomicCompDescBits ADesc (fun _ => 8) (fun _ => 8)
        (evalCKSAtomicC idA idB q (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) e) ≤
        atomicExprDescBits ADesc e + 47050 + 52 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) :=
    fun e => evalCKSAtomicC_descBits_le idA idB q qep e
  rdsl_ub! using [semFwdAnswerAtomicC_descBits_tight, eqFig8CAtomicE_descBits_le,
    mSafeInjE_descBits_le, hev, semResyncAtomicC_descBits_le]

theorem semFwdHookAtomicC_queries (idA idB : IdentityKey) (q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fwdHookInpT ℓ Pt)) :
    (semFwdHookAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) inpE).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  have h0 := semFwdAnswerAtomicC_queries (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) idA idB q qep (Γ := fwdHookInpT ℓ Pt :: Γ) (fwhToAnsInp .v0)
  have h1 := semFwdAnswerAtomicC_queries (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) idA idB q qep (Γ := fig8CtT (ℓ := ℓ) (Pt := Pt) :: fwdHookInpT ℓ Pt :: Γ)
    (fwhToAnsInp .v1)
  dsimp only [semFwdHookAtomicC, evalCKSAtomicC, semResyncAtomicC]
  simp only [Comp.queries, onAcceptPureAtomicC_queries, knownSeedDecryptAtomicFastC_queries] at h0 h1 ⊢
  omega

theorem semFwdHookAtomicC_cost (idA idB : IdentityKey) (q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fwdHookInpT ℓ Pt))
    (hℓ : ℓ < 10 ^ 6) :
    (semFwdHookAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) inpE).cost ≤
      inpE.cost + 12000000 + 7000000 * q + 64 * bits (qep + 1) := by
  rdsl_ub! using [semFwdAnswerAtomicC_cost, eqFig8CAtomicE_cost, cost_mSafeInjE,
    evalCKSAtomicC_cost, semResyncAtomicC_cost]

theorem semFwdHookAtomicC_descBits_le (idA idB : IdentityKey) (q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fwdHookInpT ℓ Pt))
    (hℓ : ℓ < 10 ^ 6) :
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
      (semFwdHookAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) inpE) ≤
      atomicExprDescBits atomicSessionOpDescBits inpE +
        250000 + 256 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have h := semFwdHookAtomicC_descBits_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q qep inpE hℓ
  omega

theorem recvSameBranchAtomicC_queries (idA idB : IdentityKey) (q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (recvSameInpT ℓ Pt)) :
    (recvSameBranchAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) inpE).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  simpa [recvSameBranchAtomicC, Comp.queries] using
    semFwdHookAtomicC_queries (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB q qep (Γ := recvSameInpT ℓ Pt :: Γ) _

theorem recvSameBranchAtomicC_cost (idA idB : IdentityKey) (q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (recvSameInpT ℓ Pt))
    (hℓ : ℓ < 10 ^ 6) :
    (recvSameBranchAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) inpE).cost ≤
      inpE.cost + 13000000 + 7000000 * q + 64 * bits (qep + 1) := by
  rdsl_ub! using [cost_getChainDE, cost_ghostRejectsE, lctSaltEqOfLctAtomicE_cost, semFwdHookAtomicC_cost]

theorem recvSameBranchAtomicC_descBits_le (idA idB : IdentityKey) (q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (recvSameInpT ℓ Pt))
    (hℓ : ℓ < 10 ^ 6) :
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
      (recvSameBranchAtomicC idA idB q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) inpE) ≤
      atomicExprDescBits atomicSessionOpDescBits inpE +
        260000 + 256 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  rdsl_ub! using [getChainDE_descBits_le, ghostRejectsE_descBits_le,
    lctSaltEqOfLctAtomicE_descBits_le, semFwdHookAtomicC_descBits_tight]

end StaticBounds

end Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost
