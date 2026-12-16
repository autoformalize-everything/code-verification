/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.MacroLift -- proof-setup: allow-public-import
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Concrete `Comp` Programs and Cost Bounds for `simFig8` New-Epoch Receive

Defines the atomic `ReductionDsl` programs for the new-chain receive branch (`recvNewOfFwdC`),
outer `semRecvHookS` dispatcher (`recvHookOfBranchesC`), and deliver/inject arm wrappers
(`recvArmC`), together with static query, cost, and description-bit bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface bits
  liftRen atomicSig atomicSessionOps fig8SmIface
  B PK PtT PlainT fig8CtT lctT recvResultT)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes paramsV1)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C inReceiveOnlyEpoch)
open CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState)
open CryptoGames.SM (RecvResult orE boolEq isSomeE otherE senderOfE pGet)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
  (semFwdEvictHookS semFwdHookS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State
  (eLet eMapOpt sOpPure cost_sOpPure descBits_sOpPure
   scBase scSetBase cost_scSetBase scSetBase_descBits_le
   ssMir ssPq ssHonest ssChains ssAmb ssStopped ssSetAmb cost_ssSetAmb ssSetAmb_descBits_le
   mWin mEpoch mSafeInjE cost_mSafeInjE mSafeInjE_descBits_le
   mInTransitE cost_mInTransitE mInTransitE_descBits_le
   mInWinE cost_mInWinE mInWinE_descBits_le
   findChainIdxE cost_findChainIdxE findChainIdxE_descBits_le
   anyChainKeyNoneE cost_anyChainKeyNoneE anyChainKeyNoneE_descBits_le
   rename_descBits_eq)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
  (parseOutT parseRecvAtomicC parseRecvAtomicC_cost parseRecvAtomicC_descBits_le
   lctSaltEqOfLctAtomicE lctSaltEqOfLctAtomicE_cost lctSaltEqOfLctAtomicE_descBits_le
   injOKAtomicE injOKAtomicE_cost injOKAtomicE_descBits_le
   isZeroPtOptAtomicE isZeroPtOptAtomicE_cost isZeroPtOptAtomicE_descBits_le)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (simBaseT simFullT fig8IdSemHook)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (varIdx atomicSessionOpDescBits atomicExprDescBits atomicCompDescBits)

section Defs

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8))
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

/-! ## Input and output types -/

/-- Encoded `(Option (RecvResult (Plain ℓ)) × LibsignalToModularSchemeSimState Bytes Pt ℓ)`. -/
@[expose, reducible] def recvOutT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simFullT ℓ Pt)

/-- Input tuple `(sC, (qB, (w, (isDel, (ci?, (pk, (pq', (honestC, c'))))))))` to `semFwdHookS`. -/
@[expose, reducible] def fwdHookInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.prod .bool (.prod (B 32) (.prod .bool (.prod (.opt .nat)
    (.prod PK (.prod (B 32) (.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))
      (fig8CtT (ℓ := ℓ) (Pt := Pt)))))))))

/-- Input tuple `(sC, (qB, (w, (isDel, (parsed, (honestC, ci))))))` to same-chain branch. -/
@[expose, reducible] def recvSameInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.prod .bool (.prod (B 32) (.prod .bool
    (.prod (parseOutT ℓ Pt) (.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) .nat)))))

/-- Input tuple `(sC, (qB, (w, (isDel, (parsed, honestC)))))` to new-chain branch. -/
@[expose, reducible] def recvNewInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.prod .bool (.prod (B 32) (.prod .bool
    (.prod (parseOutT ℓ Pt) (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))))))

/-- Input tuple `(sC, (qB, (w, isDel)))` to `semRecvHookS`. -/
@[expose, reducible] def recvHookInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.prod .bool (.prod (B 32) .bool))

/-- Deliver / Inject query payload `(qB, w)`. -/
@[expose, reducible] def smRecvArgT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool (B 32)

/-! ## Pure helper expressions -/

@[expose, reducible] def wkTop1Comp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a t : Ty S} (c : Comp O I [a] t) : Comp O I (a :: Γ) t :=
  Comp.renameM
    (fun ⦃_⦄ v => match v with
      | .zero => .zero
      | .succ w => nomatch w) c

@[expose] def callSub1C {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a t : Ty S}
    (c : Comp O I [a] t) (argE : Expr O Γ a) : Comp O I Γ t :=
  .bind (.ret argE) (wkTop1Comp c)

@[expose] def rejOutE {O' : Ops ASig} {Γ : List (Ty ASig)}
    (sCE : Expr O' Γ (simFullT ℓ Pt)) : Expr O' Γ (recvOutT ℓ Pt) :=
  .pair (.some (.inl .unit)) sCE

@[expose] def noneOutE {O' : Ops ASig} {Γ : List (Ty ASig)}
    (sCE : Expr O' Γ (simFullT ℓ Pt)) : Expr O' Γ (recvOutT ℓ Pt) :=
  .pair .none sCE

@[expose] def mkCAtomicE {Γ : List (Ty ASig)}
    (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (tE : Expr AOps Γ .nat)
    (tOptE : Expr AOps Γ (.opt PtT))
    (lctE : Expr AOps Γ (lctT (ℓ := ℓ) (Pt := Pt))) :
    Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
  eLet (.pair honestCE (.pair (.pair tE tOptE) lctE))
    (.caseOpt (.fst .v0)
      (.snd .v0)
      (.ite
        (lctSaltEqOfLctAtomicE .v0 (.snd (.snd .v1)))
        .v0
        (.snd .v1)))

@[expose] def recvNewEvictedE {O' : Ops ASig} {Γ : List (Ty ASig)}
    (honestCE : Expr O' Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (ep1E : Expr O' Γ .nat) : Expr O' Γ .bool :=
  eLet (.pair honestCE ep1E)
    (.caseOpt (.fst .v0)
      (.bool false)
      (.not (.eqN (.fst (.fst .v0)) (.snd .v1))))

@[expose] def recvNewSaltEqE {Γ : List (Ty ASig)}
    (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (lctE : Expr AOps Γ (lctT (ℓ := ℓ) (Pt := Pt))) : Expr AOps Γ .bool :=
  eLet (.pair honestCE lctE)
    (.caseOpt (.fst .v0)
      (.bool false)
      (lctSaltEqOfLctAtomicE .v0 (.snd .v1)))

@[expose] def recvNewSCAmbE {O' : Ops ASig} {Γ : List (Ty ASig)}
    (sCE : Expr O' Γ (simFullT ℓ Pt)) (qBE : Expr O' Γ .bool) :
    Expr O' Γ (simFullT ℓ Pt) :=
  eLet (.pair sCE qBE)
    (let s0 : Expr O' _ (simFullT ℓ Pt) := .fst .v0
     let q0 : Expr O' _ .bool := .snd .v0
     let b0 : Expr O' _ (simBaseT ℓ Pt) := scBase s0
     let ambE : Expr O' _ .bool :=
       orE (mInWinE (ssMir b0) q0)
         (.and (.not q0) (anyChainKeyNoneE (pGet (ssChains b0) q0)))
     .ite ambE
       (scSetBase s0 (ssSetAmb b0 (.add (ssAmb b0) (.nat 1))))
       s0)

@[expose] def recvNewRangeBadE {O' : Ops ASig} {Γ : List (Ty ASig)}
    (sCE : Expr O' Γ (simFullT ℓ Pt)) (qBE : Expr O' Γ .bool)
    (iE : Expr O' Γ .nat) : Expr O' Γ .bool :=
  orE (orE (mInWinE (ssMir (scBase sCE)) qBE) (.lt (.nat 25000) (.sub iE (.nat 1))))
    (.not (.lt iE (.nat (2 ^ 32))))

@[expose] def recvRefuseE (Lq : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B (ℓ := ℓ) (Pt := Pt) 32)) (isDelE : Expr AOps Γ .bool) :
    Expr AOps Γ .bool :=
  eLet (.pair sCE (.pair qBE (.pair wE isDelE)))
    (let v0_outer : Expr AOps (recvHookInpT ℓ Pt :: Γ) (recvHookInpT ℓ Pt) := .v0
     let s0 := Expr.fst v0_outer
     let q0 := Expr.fst (.snd v0_outer)
     let w0 := Expr.fst (.snd (.snd v0_outer))
     let b0 := scBase s0
     let m0 := ssMir b0
     eLet (isSomeE (mInTransitE Lq m0 (otherE q0) w0))
       (let inTr : Expr AOps (.bool :: recvHookInpT ℓ Pt :: Γ) .bool := .v0
        let v1_outer : Expr AOps (.bool :: recvHookInpT ℓ Pt :: Γ) (recvHookInpT ℓ Pt) := .v1
        let s1 := Expr.fst v1_outer
        let w1 := Expr.fst (.snd (.snd v1_outer))
        let d1 := Expr.snd (.snd (.snd v1_outer))
        let b1 := scBase s1
        let m1 := ssMir b1
        orE
          (orE
            (orE (ssStopped b1) (mWin m1))
            (.and d1 (.not inTr)))
          (.and (.not d1)
            (orE
              (orE inTr (.not (mSafeInjE m1)))
              (.not (injOKAtomicE w1))))))

@[expose] def honestLookupE (Lq : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr AOps Γ (simFullT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B (ℓ := ℓ) (Pt := Pt) 32)) :
    Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) :=
  eLet (.pair sCE (.pair qBE wE))
    (eMapOpt
      (.findB Lq (ssHonest (scBase (.fst .v0)))
        (.and
          (sOpPure (.bytesEq 32 32) (.pair (.fst .v0) (.snd (.snd .v1))))
          (boolEq (senderOfE (.fst (.fst (.snd .v0)))) (otherE (.fst (.snd .v1))))))
      (.snd .v0))

/-! ## Concrete `Comp` programs -/

/-- New-chain (`findIdx? = none`) receive branch in `Comp`, calling `fwdHookC` at most once. -/
@[expose] def recvNewOfFwdC
    (fwdHookC : Comp AOps (fig8SmIface ℓ Pt) [fwdHookInpT ℓ Pt] (recvOutT ℓ Pt)) :
    Comp AOps (fig8SmIface ℓ Pt) [recvNewInpT ℓ Pt] (recvOutT ℓ Pt) :=
  let inp0 : Expr AOps [recvNewInpT ℓ Pt] (recvNewInpT ℓ Pt) := .v0
  let sC0 := Expr.fst inp0
  let qB0 := Expr.fst (.snd inp0)
  let parsed0 := Expr.fst (.snd (.snd (.snd (.snd inp0))))
  let honestC0 := Expr.snd (.snd (.snd (.snd (.snd inp0))))
  let tOpt0 := Expr.fst (.snd (.snd (.snd parsed0)))
  let lct0 := Expr.snd (.snd (.snd (.snd parsed0)))
  let ep1_0 := Expr.add (pGet (mEpoch (ssMir (scBase sC0))) qB0) (.nat 1)
  let earlyRej0 :=
    orE
      (.and (recvNewEvictedE honestC0 ep1_0)
        (recvNewSaltEqE C K Dh encPt encT decT lam honestC0 lct0))
      (isZeroPtOptAtomicE tOpt0)
  .ite earlyRej0
    (.ret (rejOutE sC0))
    (.bind (.ret (recvNewSCAmbE sC0 qB0))
      (let sCAmb1 : Expr AOps [simFullT ℓ Pt, recvNewInpT ℓ Pt] (simFullT ℓ Pt) := .v0
       let inp1 : Expr AOps [simFullT ℓ Pt, recvNewInpT ℓ Pt] (recvNewInpT ℓ Pt) := .v1
       let sC1 := Expr.fst inp1
       let qB1 := Expr.fst (.snd inp1)
       let parsed1 := Expr.fst (.snd (.snd (.snd (.snd inp1))))
       let i1 := Expr.fst (.snd parsed1)
       let tOpt1 := Expr.fst (.snd (.snd (.snd parsed1)))
       .ite (recvNewRangeBadE sC1 qB1 i1)
         (.ret (rejOutE sCAmb1))
         (.caseOpt tOpt1
           (.ret (rejOutE sCAmb1))
           (let t0_2 : Expr AOps [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] PtT := .v0
            let sCAmb2 : Expr AOps [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] (simFullT ℓ Pt) := .v1
            let inp2 : Expr AOps [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] (recvNewInpT ℓ Pt) := .v2
            let sC2 := Expr.fst inp2
            let qB2 := Expr.fst (.snd inp2)
            let w2 := Expr.fst (.snd (.snd inp2))
            let isDel2 := Expr.fst (.snd (.snd (.snd inp2)))
            let parsed2 := Expr.fst (.snd (.snd (.snd (.snd inp2))))
            let honestC2 := Expr.snd (.snd (.snd (.snd (.snd inp2))))
            let pq'2 := Expr.fst parsed2
            let pk2 := Expr.fst (.snd (.snd parsed2))
            let lct2 := Expr.snd (.snd (.snd (.snd parsed2)))
            let ep1_2 := Expr.add (pGet (mEpoch (ssMir (scBase sC2))) qB2) (.nat 1)
            let evicted2 := recvNewEvictedE honestC2 ep1_2
            let evictProbeRej2 :=
              Expr.and evicted2 (.and isDel2 (.not (mSafeInjE (ssMir (scBase sCAmb2)))))
            let honestArg2 : Expr AOps _ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) :=
              .ite evicted2 .none honestC2
            let c'Arg2 : Expr AOps _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
              .ite evicted2
                (.pair (.pair ep1_2 (.some t0_2)) lct2)
                (mkCAtomicE C K Dh encPt encT decT lam honestC2 ep1_2 (.some t0_2) lct2)
            let fwdInp2 : Expr AOps _ (fwdHookInpT ℓ Pt) :=
              .pair sCAmb2 (.pair qB2 (.pair w2 (.pair isDel2 (.pair .none
                (.pair pk2 (.pair pq'2 (.pair honestArg2 c'Arg2)))))))
            .ite evictProbeRej2
              (.ret (rejOutE sCAmb2))
              (callSub1C fwdHookC fwdInp2)))))

/-- Full `semRecvHookS` in `Comp`, parameterized by `sameBranchC` and `newBranchC`. -/
@[expose] def recvHookOfBranchesC (idA idB : IdentityKey) (Lq : ℕ)
    (sameBranchC : Comp AOps (fig8SmIface ℓ Pt) [recvSameInpT ℓ Pt] (recvOutT ℓ Pt))
    (newBranchC : Comp AOps (fig8SmIface ℓ Pt) [recvNewInpT ℓ Pt] (recvOutT ℓ Pt)) :
    Comp AOps (fig8SmIface ℓ Pt) [recvHookInpT ℓ Pt] (recvOutT ℓ Pt) :=
  let inp0 : Expr AOps [recvHookInpT ℓ Pt] (recvHookInpT ℓ Pt) := .v0
  let sC0 := Expr.fst inp0
  let qB0 := Expr.fst (.snd inp0)
  let w0 := Expr.fst (.snd (.snd inp0))
  let isDel0 := Expr.snd (.snd (.snd inp0))
  .ite
    (recvRefuseE C K Dh encPt encT decT lam Lq sC0 qB0 w0 isDel0)
    (.ret (noneOutE sC0))
    (.bind
      (parseRecvAtomicC (fig8SmIface ℓ Pt) idA idB (2 ^ 32) qB0 (pGet (ssPq (scBase sC0)) qB0) w0)
      (.caseOpt .v0
        (.ret (rejOutE (.fst .v1)))
        (let inp1 : Expr AOps
              [parseOutT ℓ Pt, .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt]
              (recvHookInpT ℓ Pt) := .v2
         let sC1 := Expr.fst inp1
         let qB1 := Expr.fst (.snd inp1)
         let w1 := Expr.fst (.snd (.snd inp1))
         .bind
           (.ret (honestLookupE C K Dh encPt encT decT lam Lq sC1 qB1 w1))
           (let honest2 : Expr AOps
                [.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)), parseOutT ℓ Pt,
                 .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt]
                (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) := .v0
            let parsed2 : Expr AOps
                [.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)), parseOutT ℓ Pt,
                 .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt]
                (parseOutT ℓ Pt) := .v1
            let inp2 : Expr AOps
                [.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)), parseOutT ℓ Pt,
                 .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt]
                (recvHookInpT ℓ Pt) := .v3
            let sC2 := Expr.fst inp2
            let qB2 := Expr.fst (.snd inp2)
            let w2 := Expr.fst (.snd (.snd inp2))
            let isDel2 := Expr.snd (.snd (.snd inp2))
            let pk2 := Expr.fst (.snd (.snd parsed2))
            .caseOpt
              (findChainIdxE (pGet (ssChains (scBase sC2)) qB2) pk2)
              (callSub1C newBranchC
                (.pair sC2 (.pair qB2 (.pair w2 (.pair isDel2 (.pair parsed2 honest2))))))
              (let ci3 : Expr AOps
                    [.nat, .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)), parseOutT ℓ Pt,
                     .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt]
                    .nat := .v0
               let honest3 : Expr AOps
                    [.nat, .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)), parseOutT ℓ Pt,
                     .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt]
                    (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) := .v1
               let parsed3 : Expr AOps
                    [.nat, .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)), parseOutT ℓ Pt,
                     .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt]
                    (parseOutT ℓ Pt) := .v2
               let inp3 : Expr AOps
                    [.nat, .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)), parseOutT ℓ Pt,
                     .opt (parseOutT ℓ Pt), recvHookInpT ℓ Pt]
                    (recvHookInpT ℓ Pt) := .v4
               let sC3 := Expr.fst inp3
               let qB3 := Expr.fst (.snd inp3)
               let w3 := Expr.fst (.snd (.snd inp3))
               let isDel3 := Expr.snd (.snd (.snd inp3))
               callSub1C sameBranchC
                 (.pair sC3 (.pair qB3 (.pair w3 (.pair isDel3
                   (.pair parsed3 (.pair honest3 ci3)))))))))))

/-- Two-variable arm `[simFullT ℓ Pt, smRecvArgT ℓ Pt] → recvOutT ℓ Pt` for Deliver (`isDel = true`)
or Inject (`isDel = false`). -/
@[expose] def recvArmC (isDel : Bool)
    (recvHookC : Comp AOps (fig8SmIface ℓ Pt) [recvHookInpT ℓ Pt] (recvOutT ℓ Pt)) :
    Comp AOps (fig8SmIface ℓ Pt) [simFullT ℓ Pt, smRecvArgT ℓ Pt] (recvOutT ℓ Pt) :=
  callSub1C recvHookC
    (.pair .v0 (.pair (.fst .v1) (.pair (.snd .v1) (.bool isDel))))

/-- Semantic new-epoch (`findIdx? = none`) sub-branch of `semRecvHookS` with `fig8IdSemHook none`
(projecting away the `Unit` extra state). -/
@[expose] def semRecvNewBranch
    (idA idB : IdentityKey) (qep B T Kc : ℕ)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ)
    (Q : Party) (w : Bytes) (isDel : Bool)
    (pq' : Bytes) (i : ℕ) (pk : PublicKey) (T? : Option Pt)
    (lct : ℕ × LibsignalCiphertextWithSalt32)
    (honestC : Option (Fig8C Pt)) :
    OracleComp
      (unifSpec + CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) (Fig8C Pt))
      (Option (RecvResult (Plain ℓ)) × LibsignalToModularSchemeSimState Bytes Pt ℓ) :=
  let P := paramsV1 C K idA idB
  let sh := fig8IdSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ) none
  let mkC (t : ℕ) (To : Option Pt) : Fig8C Pt :=
    match honestC with
    | some c => if c.2.2.2 = lct.2.2 then c else ((t, To), lct)
    | none => ((t, To), lct)
  let evicted := (honestC.map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true
  let saltEq := (honestC.map fun c => decide (c.2.2.2 = lct.2.2)) == some true
  let amb := inReceiveOnlyEpoch sC.base.mir Q ||
    (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
  let sCAmb : LibsignalToModularSchemeSimState Bytes Pt ℓ :=
    { sC with base := if amb then { sC.base with amb := sC.base.amb + 1 } else sC.base }
  Prod.map id Prod.fst <$>
    (if evicted && saltEq then
      pure (some .rejected, (sC, ()))
    else if T? == some 0 then
      pure (some .rejected, (sC, ()))
    else if inReceiveOnlyEpoch sC.base.mir Q || decide (25000 < i - 1) || decide (2 ^ 32 ≤ i) then
      pure (some .rejected, (sCAmb, ()))
    else
      match T? with
      | none => pure (some .rejected, (sCAmb, ()))
      | some T₀ =>
        if evicted then
          semFwdEvictHookS P Dh encPt encT lam T sh qep sCAmb () Q w isDel pk pq'
            ((sC.base.mir.epoch Q + 1, some T₀), lct)
        else
          semFwdHookS P Dh encPt encT lam T Kc sh qep B sCAmb () Q w isDel none pk pq'
            honestC (mkC (sC.base.mir.epoch Q + 1) (some T₀)))

/-! ## Query, cost, and `descBits` bounds -/

private theorem liftRen_varIdx {S : Sig} {Γ₁ Γ₂ : List (Ty S)} {a : Ty S}
    {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u}
    (hξ : ∀ u (v : Var Γ₁ u), varIdx (ξ v) = varIdx v) :
    ∀ u (v : Var (a :: Γ₁) u), varIdx (liftRen ξ v) = varIdx v
  | _, .zero => rfl
  | _, .succ w => by simp [liftRen, varIdx, hξ _ w]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem comp_renameM_descBits_eq {O' : Ops ASig}
    {ι : Type} {T : OracleSpec ι} {I' : Iface ASig T}
    (opB : O'.Op → ℕ) (sB : I'.smp.Samp → ℕ) (qB : I'.Tag → ℕ)
    {Γ₁ : List (Ty ASig)} {t : Ty ASig} (c : Comp O' I' Γ₁ t) :
    ∀ {Γ₂ : List (Ty ASig)} (ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u),
      (∀ u (v : Var Γ₁ u), varIdx (ξ v) = varIdx v) →
      atomicCompDescBits opB sB qB (Comp.renameM ξ c) =
        atomicCompDescBits opB sB qB c := by
  induction c with
  | ret _ | sample _ _ | query _ _ =>
    intro Γ₂ ξ hξ
    simp only [Comp.renameM, atomicCompDescBits, rename_descBits_eq opB _ _ hξ]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    intro Γ₂ ξ hξ
    simp only [Comp.renameM, atomicCompDescBits, rename_descBits_eq opB _ _ hξ]
    try rw [ih1 ξ hξ]
    try rw [ih1 (liftRen ξ) (liftRen_varIdx hξ)]
    try rw [ih2 ξ hξ]
    try rw [ih2 (liftRen ξ) (liftRen_varIdx hξ)]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    intro Γ₂ ξ hξ
    simp only [Comp.renameM, atomicCompDescBits, rename_descBits_eq opB _ _ hξ,
      rename_descBits_eq opB _ _ (liftRen_varIdx hξ), ih (liftRen ξ) (liftRen_varIdx hξ)]
  | foldM _ _ _ _ ihf =>
    intro Γ₂ ξ hξ
    simp only [Comp.renameM, atomicCompDescBits, rename_descBits_eq opB _ _ hξ,
      ihf (liftRen (liftRen ξ)) (liftRen_varIdx (liftRen_varIdx hξ))]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem wkTop1Comp_descBits_eq {O' : Ops ASig}
    {ι : Type} {T : OracleSpec ι} {I' : Iface ASig T}
    (opB : O'.Op → ℕ) (sB : I'.smp.Samp → ℕ) (qB : I'.Tag → ℕ)
    {Γ : List (Ty ASig)} {a t : Ty ASig} (c : Comp O' I' [a] t) :
    atomicCompDescBits opB sB qB (wkTop1Comp (Γ := Γ) c) =
      atomicCompDescBits opB sB qB c :=
  comp_renameM_descBits_eq opB sB qB c _ fun _ v => by
    cases v with
    | zero => rfl
    | succ w => nomatch w

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem callSub1C_descBits_eq {O' : Ops ASig}
    {ι : Type} {T : OracleSpec ι} {I' : Iface ASig T}
    (opB : O'.Op → ℕ) (sB : I'.smp.Samp → ℕ) (qB : I'.Tag → ℕ)
    {Γ : List (Ty ASig)} {a t : Ty ASig}
    (c : Comp O' I' [a] t) (argE : Expr O' Γ a) :
    atomicCompDescBits opB sB qB (callSub1C c argE) =
      (atomicExprDescBits opB argE + 6) + atomicCompDescBits opB sB qB c + 6 := by
  simp only [callSub1C, atomicCompDescBits, wkTop1Comp_descBits_eq]

theorem recvNewOfFwdC_queries
    (fwdHookC : Comp AOps (fig8SmIface ℓ Pt) [fwdHookInpT ℓ Pt] (recvOutT ℓ Pt))
    (w : (fig8SmIface ℓ Pt).Tag → ℕ)
    (ws : (fig8SmIface ℓ Pt).smp.Samp → ℕ) :
    (recvNewOfFwdC C K Dh encPt encT decT lam fwdHookC).queries w ws =
      fwdHookC.queries w ws := by
  simp [recvNewOfFwdC, callSub1C, wkTop1Comp, Comp.queries]

theorem recvNewOfFwdC_cost
    (fwdHookC : Comp AOps (fig8SmIface ℓ Pt) [fwdHookInpT ℓ Pt] (recvOutT ℓ Pt)) :
    (recvNewOfFwdC C K Dh encPt encT decT lam fwdHookC).cost ≤
      fwdHookC.cost + 10000 := by
  rdsl_ub! using [lctSaltEqOfLctAtomicE_cost, isZeroPtOptAtomicE_cost, cost_mInWinE,
    cost_anyChainKeyNoneE, cost_ssSetAmb, cost_scSetBase, cost_mSafeInjE, Comp.renameM_cost]

theorem recvNewOfFwdC_descBits_le
    (fwdHookC : Comp AOps (fig8SmIface ℓ Pt) [fwdHookInpT ℓ Pt] (recvOutT ℓ Pt))
    (sB : (fig8SmIface ℓ Pt).smp.Samp → ℕ)
    (qB : (fig8SmIface ℓ Pt).Tag → ℕ) :
    atomicCompDescBits atomicSessionOpDescBits sB qB
      (recvNewOfFwdC C K Dh encPt encT decT lam fwdHookC) ≤
      atomicCompDescBits atomicSessionOpDescBits sB qB fwdHookC + 25000 := by
  rdsl_ub! using [callSub1C_descBits_eq, lctSaltEqOfLctAtomicE_descBits_le,
    isZeroPtOptAtomicE_descBits_le, mInWinE_descBits_le, anyChainKeyNoneE_descBits_le,
    ssSetAmb_descBits_le, scSetBase_descBits_le, mSafeInjE_descBits_le]

theorem recvHookOfBranchesC_queries (idA idB : IdentityKey) (Lq : ℕ)
    (sameBranchC : Comp AOps (fig8SmIface ℓ Pt) [recvSameInpT ℓ Pt] (recvOutT ℓ Pt))
    (newBranchC : Comp AOps (fig8SmIface ℓ Pt) [recvNewInpT ℓ Pt] (recvOutT ℓ Pt))
    (w : (fig8SmIface ℓ Pt).Tag → ℕ)
    (ws : (fig8SmIface ℓ Pt).smp.Samp → ℕ) :
    (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB Lq sameBranchC newBranchC).queries w ws =
      max (newBranchC.queries w ws) (sameBranchC.queries w ws) := by
  simp [recvHookOfBranchesC, callSub1C, wkTop1Comp, Comp.queries]

theorem recvHookOfBranchesC_cost (idA idB : IdentityKey) (Lq : ℕ)
    (sameBranchC : Comp AOps (fig8SmIface ℓ Pt) [recvSameInpT ℓ Pt] (recvOutT ℓ Pt))
    (newBranchC : Comp AOps (fig8SmIface ℓ Pt) [recvNewInpT ℓ Pt] (recvOutT ℓ Pt)) :
    (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB Lq sameBranchC newBranchC).cost ≤
      max newBranchC.cost sameBranchC.cost + 2 * (ℓ / 32) + 500 * Lq + 131220000 := by
  rdsl_ub! using [cost_mInTransitE, cost_mSafeInjE, injOKAtomicE_cost, parseRecvAtomicC_cost,
    cost_findChainIdxE, cost_sOpPure, Comp.renameM_cost]

theorem recvHookOfBranchesC_descBits_le (idA idB : IdentityKey) (Lq : ℕ)
    (sameBranchC : Comp AOps (fig8SmIface ℓ Pt) [recvSameInpT ℓ Pt] (recvOutT ℓ Pt))
    (newBranchC : Comp AOps (fig8SmIface ℓ Pt) [recvNewInpT ℓ Pt] (recvOutT ℓ Pt))
    (sB : (fig8SmIface ℓ Pt).smp.Samp → ℕ)
    (qB : (fig8SmIface ℓ Pt).Tag → ℕ) :
    atomicCompDescBits atomicSessionOpDescBits sB qB
      (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB Lq sameBranchC newBranchC) ≤
      atomicCompDescBits atomicSessionOpDescBits sB qB newBranchC +
      atomicCompDescBits atomicSessionOpDescBits sB qB sameBranchC +
      8 * bits Lq + 130000 := by
  rdsl_ub! using [callSub1C_descBits_eq, mInTransitE_descBits_le, mSafeInjE_descBits_le,
    injOKAtomicE_descBits_le, parseRecvAtomicC_descBits_le, findChainIdxE_descBits_le,
    descBits_sOpPure]

end Defs

end Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost
