/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEClamp2
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SpqrDesc
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Send and Corrupt Step Programs and Cost Bounds for `SimDeliverForge`

Defines the atomic `.send` (`dfSendStepC`) and `.corrupt` (`dfCorrStepC`) step computations for
`SimDeliverForge` over `fig8SmIfaceDF`, together with query, step-cost, and description-bit bounds.-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost

open _root_.ReductionDsl (Ty Expr Comp Ops atomicSig atomicSessionOps fig8SmIfaceDF
  UniformSamplerTag AtomicUnifBase SMTagDF
  GhostStT PlainT BV256 BV512 U32 B smRT fig8CtT fig8CtOfV fig8StT lpubT ckaStT fsSendStT)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.SM (pGet pSet sendsInE)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget)
open _root_.CryptoVerification.E2E (Bytes paramsV1)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (simFullT simFullDec simMirT simBaseT keptT sentEntryT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State
  (sOpPure sOpPtEnc sOpGrp eLet mWin mEpoch mIdx mSafeChE mEpMgmtE mRecordE
   mCorrAllowedFastE mAfterCorrFastE mInWinE mNoBobEpoch0E mNoSpkCorrE
   revealSpkChainsE toGhostE
   ssMir ssPq ssPn ssUnackA ssHonest ssChains ssAmb ssStopped ssMk
   scBase scKept scSent scSnaps scMk)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
  (optBytesLitE mkPubAtomicC mkPubAtomicC_queries toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
  (f8Id f8VS f8Gamma f8Tcur keptOfStAtomicE keptSendAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSessionOpDescBits atomicExprDescBits atomicCompDescBits)

/-- Combined `(sC, sent)` state type in `atomicSig ℓ Pt` for `SimDeliverForge`. -/
@[expose, reducible] def dfSendCorrStateT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))

@[expose, reducible] def dfSendCorrStateDec {ℓ : ℕ} {Pt : Type} (v : (dfSendCorrStateT ℓ Pt).denote) :
    LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt) :=
  (simFullDec v.1, v.2.map fig8CtOfV)

section Helpers

variable {ℓ : ℕ} {Pt : Type}

local notation "ASig" => atomicSig ℓ Pt

@[expose] def dfOrE {O' : Ops ASig} {Γ : List (Ty ASig)} (a b : Expr O' Γ .bool) : Expr O' Γ .bool :=
  .ite a (.bool true) b

@[expose] def dfIsSomeE {O' : Ops ASig} {Γ : List (Ty ASig)} {a : Ty ASig}
    (e : Expr O' Γ (.opt a)) : Expr O' Γ .bool :=
  .caseOpt e (.bool false) (.bool true)

@[expose] def dfNatNeE {O' : Ops ASig} {Γ : List (Ty ASig)} (a b : Expr O' Γ .nat) : Expr O' Γ .bool :=
  eLet (.pair a b) (dfOrE (.lt (.fst .v0) (.snd .v0)) (.lt (.snd .v0) (.fst .v0)))

@[expose] def dfSmRNoneE {O' : Ops ASig} {Γ : List (Ty ASig)} :
    Expr O' Γ (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) :=
  .pair .none (.pair .none .none)

@[expose] def dfSmRSendSomeE {O' : Ops ASig} {Γ : List (Ty ASig)}
    (wE : Expr O' Γ (B (ℓ := ℓ) (Pt := Pt) 32)) :
    Expr O' Γ (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) :=
  .pair (.some wE) (.pair .none .none)

@[expose] def dfSmRCorrSomeE {O' : Ops ASig} {Γ : List (Ty ASig)}
    (ghE : Expr O' Γ (GhostStT (ℓ := ℓ) (Pt := Pt))) :
    Expr O' Γ (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) :=
  .pair .none (.pair .none (.some ghE))

end Helpers

section StepComps

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "DFIface" => fig8SmIfaceDF ℓ Pt

@[expose] def dfIdxPredU32E {Γ : List (Ty ASig)} (idxE : Expr AOps Γ .nat) :
    Expr AOps Γ (U32 (ℓ := ℓ) (Pt := Pt)) :=
  eLet idxE
    (.ite (.lt .v0 (.nat 1))
      (sOpPure (.u32Lit 0#32) .unit)
      (sOpPure .u32Sub
        (.pair (sOpPure .u32OfNat .v0) (sOpPure (.u32Lit 1#32) .unit))))

@[expose] def dfDrawSendCoinsC {Γ : List (Ty ASig)}
    (rE : Expr AOps Γ (.opt (BV512 (ℓ := ℓ) (Pt := Pt)))) :
    Comp AOps DFIface Γ
      (.prod (BV512 (ℓ := ℓ) (Pt := Pt)) (.opt (BV256 (ℓ := ℓ) (Pt := Pt)))) :=
  .caseOpt rE
    (.bind (.sample (I := DFIface) (UniformSamplerTag.base AtomicUnifBase.bv512) .unit)
      (.ret (.pair .v0 .none)))
    (.bind (.sample (I := DFIface) (UniformSamplerTag.base AtomicUnifBase.bv256) .unit)
      (.ret (.pair .v1 (.some .v0))))

@[expose, reducible] def dfPostSendArgT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (dfSendCorrStateT ℓ Pt)
    (.prod (simMirT ℓ Pt)
      (.prod .bool
        (.prod (PlainT (ℓ := ℓ) (Pt := Pt))
          (.prod .bool
            (.prod (B (ℓ := ℓ) (Pt := Pt) 32)
              (.prod (U32 (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt))))))))

@[expose] def dfPostSendStateE (idA idB : IdentityKey) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt))
    (s1E : Expr AOps Γ (simMirT ℓ Pt))
    (qE : Expr AOps Γ .bool)
    (m0E : Expr AOps Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (isChallE : Expr AOps Γ .bool)
    (pq'E : Expr AOps Γ (B (ℓ := ℓ) (Pt := Pt) 32))
    (pnE : Expr AOps Γ (U32 (ℓ := ℓ) (Pt := Pt)))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    Expr AOps Γ
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
        (dfSendCorrStateT ℓ Pt)) :=
  let argT := dfPostSendArgT ℓ Pt
  let Γ1 := argT :: Γ
  let arg0 : Expr AOps Γ1 argT := .v0
  let c0 : Expr AOps Γ1 (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
    .snd (.snd (.snd (.snd (.snd (.snd (.snd arg0))))))
  let Γ2 := B (ℓ := ℓ) (Pt := Pt) 32 :: Γ1
  let w0 : Expr AOps Γ2 (B (ℓ := ℓ) (Pt := Pt) 32) := .v0
  let st1 : Expr AOps Γ2 argT := .v1
  let sC1 : Expr AOps Γ2 (simFullT ℓ Pt) := .fst (.fst st1)
  let ex1 : Expr AOps Γ2 (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) := .snd (.fst st1)
  let base1 : Expr AOps Γ2 (simBaseT ℓ Pt) := scBase sC1
  let s1' : Expr AOps Γ2 (simMirT ℓ Pt) := .fst (.snd st1)
  let q1 : Expr AOps Γ2 .bool := .fst (.snd (.snd st1))
  let m1 : Expr AOps Γ2 (PlainT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd (.snd (.snd st1)))
  let isCh1 : Expr AOps Γ2 .bool := .fst (.snd (.snd (.snd (.snd st1))))
  let pq'1 : Expr AOps Γ2 (B (ℓ := ℓ) (Pt := Pt) 32) :=
    .fst (.snd (.snd (.snd (.snd (.snd st1)))))
  let pn1 : Expr AOps Γ2 (U32 (ℓ := ℓ) (Pt := Pt)) :=
    .fst (.snd (.snd (.snd (.snd (.snd (.snd st1))))))
  let c1 : Expr AOps Γ2 (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
    .snd (.snd (.snd (.snd (.snd (.snd (.snd st1))))))
  let posE := Expr.pair q1 (.pair (pGet (mEpoch s1') q1) (.add (pGet (mIdx s1') q1) (.nat 1)))
  let recE := Expr.pair posE (.pair m1 w0)
  let mir' := mRecordE s1' q1 recE isCh1
  let base' := ssMk mir'
    (pSet (ssPq base1) q1 pq'1)
    (pSet (ssPn base1) q1 pn1)
    (ssUnackA base1)
    (.cons (.pair w0 c1) (ssHonest base1))
    (ssChains base1)
    (ssAmb base1)
    (ssStopped base1)
  let keptQ : Expr AOps Γ2 (keptT ℓ Pt) := pGet (scKept sC1) q1
  let Γ3 := fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ2
  let stFig3 : Expr AOps Γ3 (fig8StT (ℓ := ℓ) (Pt := Pt)) := .v0
  let arg3 : Expr AOps Γ3 argT := .v2
  let Γ4 := fsSendStT (ℓ := ℓ) (Pt := Pt) :: Γ3
  let vs4 : Expr AOps Γ4 (fsSendStT (ℓ := ℓ) (Pt := Pt)) := .v0
  let arg4 : Expr AOps Γ4 argT := .var (.succ (.succ (.succ .zero)))
  let c4 : Expr AOps Γ4 (fig8CtT (ℓ := ℓ) (Pt := Pt)) :=
    .snd (.snd (.snd (.snd (.snd (.snd (.snd arg4))))))
  let sent' : Expr AOps Γ2 (.list (sentEntryT ℓ Pt)) :=
    .caseOpt (.fst keptQ)
      (scSent sC1)
      (.ite (sendsInE (f8Id stFig3) (.add (f8Tcur stFig3) (.nat 1)))
        (scSent (.fst (.fst arg3)))
        (.caseOpt (f8VS stFig3)
          (scSent (.fst (.fst arg3)))
          (.cons (.pair c4 vs4) (scSent (.fst (.fst arg4))))))
  let kept' := pSet (scKept sC1) q1
    (keptSendAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB keptQ)
  let sC' := scMk base' kept' sent' (scSnaps sC1)
  eLet (.pair stE (.pair s1E (.pair qE (.pair m0E (.pair isChallE (.pair pq'E (.pair pnE cE)))))))
    (eLet (toWireAtomicE c0)
      (.pair (dfSmRSendSomeE w0) (.pair sC' (.cons c1 ex1))))

@[expose, reducible] def dfSendInpT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (dfSendCorrStateT ℓ Pt)
    (.prod .bool
      (.prod (PlainT (ℓ := ℓ) (Pt := Pt))
        (.prod (.opt (PlainT (ℓ := ℓ) (Pt := Pt))) (.opt (BV512 (ℓ := ℓ) (Pt := Pt))))))

/-- Atomic `.send` step computation for `SimDeliverForge` handling transmit and challenge queries. -/
@[expose] def dfSendStepC (idA idB : IdentityKey) (qep : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt))
    (qE : Expr AOps Γ .bool)
    (m0E : Expr AOps Γ (PlainT (ℓ := ℓ) (Pt := Pt)))
    (chalE : Expr AOps Γ (.opt (PlainT (ℓ := ℓ) (Pt := Pt))))
    (rE : Expr AOps Γ (.opt (BV512 (ℓ := ℓ) (Pt := Pt)))) :
    Comp AOps DFIface Γ
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
        (dfSendCorrStateT ℓ Pt)) :=
  let inpT := dfSendInpT ℓ Pt
  let coinsT : Ty ASig := .prod (BV512 (ℓ := ℓ) (Pt := Pt)) (.opt (BV256 (ℓ := ℓ) (Pt := Pt)))
  let pubPairT : Ty ASig := .prod (B (ℓ := ℓ) (Pt := Pt) 32) (lpubT (ℓ := ℓ) (Pt := Pt))
  let Γ0 := inpT :: Γ
  let inp0 : Expr AOps Γ0 inpT := .v0
  let st0 : Expr AOps Γ0 (dfSendCorrStateT ℓ Pt) := .fst inp0
  let q0 : Expr AOps Γ0 .bool := .fst (.snd inp0)
  let r0 : Expr AOps Γ0 (.opt (BV512 (ℓ := ℓ) (Pt := Pt))) := .snd (.snd (.snd (.snd inp0)))
  let base0 := scBase (.fst st0)
  let mir0 := ssMir base0
  let earlyGuard :=
    dfOrE (ssStopped base0) (dfOrE (mWin mir0) (.not (mNoBobEpoch0E mir0 q0)))
  let Γ1 := simMirT ℓ Pt :: Γ0
  let s1 : Expr AOps Γ1 (simMirT ℓ Pt) := .v0
  let inp1 : Expr AOps Γ1 inpT := .v1
  let st1 : Expr AOps Γ1 (dfSendCorrStateT ℓ Pt) := .fst inp1
  let q1 : Expr AOps Γ1 .bool := .fst (.snd inp1)
  let chal1 : Expr AOps Γ1 (.opt (PlainT (ℓ := ℓ) (Pt := Pt))) := .fst (.snd (.snd (.snd inp1)))
  let r1 : Expr AOps Γ1 (.opt (BV512 (ℓ := ℓ) (Pt := Pt))) := .snd (.snd (.snd (.snd inp1)))
  let Γ2 := coinsT :: Γ1
  let s1_2 : Expr AOps Γ2 (simMirT ℓ Pt) := .v1
  let inp2 : Expr AOps Γ2 inpT := .v2
  let st2 : Expr AOps Γ2 (dfSendCorrStateT ℓ Pt) := .fst inp2
  let q2 : Expr AOps Γ2 .bool := .fst (.snd inp2)
  let base2 := scBase (.fst st2)
  let mir2 := ssMir base2
  let pn2 : Expr AOps Γ2 (U32 (ℓ := ℓ) (Pt := Pt)) :=
    .ite (dfNatNeE (pGet (mEpoch s1_2) q2) (pGet (mEpoch mir2) q2))
      (dfIdxPredU32E (pGet (mIdx mir2) q2))
      (pGet (ssPn base2) q2)
  let Γ3 := U32 (ℓ := ℓ) (Pt := Pt) :: Γ2
  let pn3 : Expr AOps Γ3 (U32 (ℓ := ℓ) (Pt := Pt)) := .v0
  let rq3 : Expr AOps Γ3 (BV512 (ℓ := ℓ) (Pt := Pt)) := .fst .v1
  let inp3 : Expr AOps Γ3 inpT := .var (.succ (.succ (.succ .zero)))
  let st3 : Expr AOps Γ3 (dfSendCorrStateT ℓ Pt) := .fst inp3
  let q3 : Expr AOps Γ3 .bool := .fst (.snd inp3)
  let base3 := scBase (.fst st3)
  let addr3 :=
    Expr.ite (.and (.not q3) (ssUnackA base3))
      (optBytesLitE (paramsV1 C K idA idB).addrAB)
      .none
  let Γ4 := Ty.opt pubPairT :: Γ3
  let optPub4 : Expr AOps Γ4 (.opt pubPairT) := .v0
  let inp4 : Expr AOps Γ4 inpT := .var (.succ (.succ (.succ (.succ .zero))))
  let Γ5 := pubPairT :: Γ4
  let pub5 : Expr AOps Γ5 (lpubT (ℓ := ℓ) (Pt := Pt)) := .snd .v0
  let rc5 : Expr AOps Γ5 (.opt (BV256 (ℓ := ℓ) (Pt := Pt))) :=
    .snd (.var (.succ (.succ (.succ .zero))))
  let inp5 : Expr AOps Γ5 inpT := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
  let q5 : Expr AOps Γ5 .bool := .fst (.snd inp5)
  let m0_5 : Expr AOps Γ5 (PlainT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd (.snd inp5))
  let chal5 : Expr AOps Γ5 (.opt (PlainT (ℓ := ℓ) (Pt := Pt))) := .fst (.snd (.snd (.snd inp5)))
  let Γ5c := PlainT (ℓ := ℓ) (Pt := Pt) :: Γ5
  let m1_6 : Expr AOps Γ5c (PlainT (ℓ := ℓ) (Pt := Pt)) := .v0
  let pub6 : Expr AOps Γ5c (lpubT (ℓ := ℓ) (Pt := Pt)) := .snd .v1
  let rc6 : Expr AOps Γ5c (.opt (BV256 (ℓ := ℓ) (Pt := Pt))) :=
    .snd (.var (.succ (.succ (.succ (.succ .zero)))))
  let inp6 : Expr AOps Γ5c inpT :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  let q6 : Expr AOps Γ5c .bool := .fst (.snd inp6)
  let m0_6 : Expr AOps Γ5c (PlainT (ℓ := ℓ) (Pt := Pt)) := .fst (.snd (.snd inp6))
  let Γ6 := Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: Γ5
  let res6 : Expr AOps Γ6 (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) := .v0
  let inp6_none : Expr AOps Γ6 inpT :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  let Γ7 := fig8CtT (ℓ := ℓ) (Pt := Pt) :: Γ6
  let c7 : Expr AOps Γ7 (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .v0
  let pq'7 : Expr AOps Γ7 (B (ℓ := ℓ) (Pt := Pt) 32) := .fst (.var (.succ (.succ .zero)))
  let pn7 : Expr AOps Γ7 (U32 (ℓ := ℓ) (Pt := Pt)) :=
    .var (.succ (.succ (.succ (.succ .zero))))
  let s1_7 : Expr AOps Γ7 (simMirT ℓ Pt) :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  let inp7 : Expr AOps Γ7 inpT :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  .bind (.ret (.pair stE (.pair qE (.pair m0E (.pair chalE rE)))))
    (.ite earlyGuard
      (.ret (.pair dfSmRNoneE st0))
      (.caseOpt (mEpMgmtE qep mir0 q0 (dfIsSomeE r0))
        (.ret (.pair dfSmRNoneE st0))
        (.ite (.and (dfIsSomeE chal1) (.not (mSafeChE s1 q1)))
          (.ret (.pair dfSmRNoneE st1))
          (.bind (dfDrawSendCoinsC r1)
            (.bind (.ret pn2)
              (.bind (mkPubAtomicC DFIface (.pair (pGet (ssPq base3) q3) (.pair rq3 (.pair pn3 addr3))))
                (.caseOpt optPub4
                  (.ret (.pair dfSmRNoneE (.fst inp4)))
                  (.bind
                    (.caseOpt chal5
                      (.query (I := DFIface) (g := SMTagDF.tr) (.pair q5 (.pair (.pair pub5 m0_5) rc5)))
                      (.query (I := DFIface) (g := SMTagDF.ch)
                        (.pair q6 (.pair (.pair pub6 m0_6) (.pair (.pair pub6 m1_6) rc6)))))
                    (.caseOpt res6
                      (.ret (.pair dfSmRNoneE (.fst inp6_none)))
                      (.ret (dfPostSendStateE idA idB
                        (.fst inp7) s1_7 (.fst (.snd inp7)) (.fst (.snd (.snd inp7)))
                        (dfIsSomeE (.fst (.snd (.snd (.snd inp7))))) pq'7 pn7 c7)))))))))))

@[expose] def dfPostCorrStateE (idA idB : IdentityKey) (q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt))
    (qE : Expr AOps Γ .bool)
    (fig8stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    Expr AOps Γ
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
        (dfSendCorrStateT ℓ Pt)) :=
  eLet (.pair stE (.pair qE fig8stE))
    (let st0 : Expr AOps _ (dfSendCorrStateT ℓ Pt) := .fst .v0
     let sC0 : Expr AOps _ (simFullT ℓ Pt) := .fst st0
     let base0 : Expr AOps _ (simBaseT ℓ Pt) := scBase sC0
     let mir0 : Expr AOps _ (simMirT ℓ Pt) := ssMir base0
     let q0 : Expr AOps _ .bool := .fst (.snd .v0)
     let fig8st0 : Expr AOps _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd .v0)
     let chainsE :=
       Expr.ite (.and q0 (.lt (.snd (mEpoch mir0)) (.nat 1)))
         (.caseSum (f8Gamma fig8st0)
           (ssChains (scBase (.fst (.fst .v1))))
           (.pair
             (revealSpkChainsE
               (.fst (ssChains (scBase (.fst (.fst .v1)))))
               (sOpPtEnc .ptEncPk (sOpGrp .ptDh (.pair .v0 (sOpGrp .ptBase .unit)))))
             (.snd (ssChains (scBase (.fst (.fst .v1)))))))
         (ssChains base0)
     eLet chainsE
       (let cs1 := Expr.v0
        let st1 : Expr AOps _ (dfSendCorrStateT ℓ Pt) := .fst .v1
        let sC1 : Expr AOps _ (simFullT ℓ Pt) := .fst st1
        let base1 : Expr AOps _ (simBaseT ℓ Pt) := scBase sC1
        let mir1 : Expr AOps _ (simMirT ℓ Pt) := ssMir base1
        let q1 : Expr AOps _ .bool := .fst (.snd .v1)
        let fig8st1 : Expr AOps _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd .v1)
        let baseForGhost := ssMk mir1 (ssPq base1) (ssPn base1) (ssUnackA base1)
          .nil cs1 (ssAmb base1) (ssStopped base1)
        eLet (toGhostE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) idA idB (25000 * q) baseForGhost q1 fig8st1)
          (let gh2 : Expr AOps _ (GhostStT (ℓ := ℓ) (Pt := Pt)) := .v0
           let cs2 := Expr.v1
           let st2 : Expr AOps _ (dfSendCorrStateT ℓ Pt) := .fst .v2
           let sC2 : Expr AOps _ (simFullT ℓ Pt) := .fst st2
           let ex2 : Expr AOps _ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) := .snd st2
           let base2 : Expr AOps _ (simBaseT ℓ Pt) := scBase sC2
           let mir2 : Expr AOps _ (simMirT ℓ Pt) := ssMir base2
           let q2 : Expr AOps _ .bool := .fst (.snd .v2)
           let fig8st2 : Expr AOps _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd .v2)
           let base' := ssMk (mAfterCorrFastE q mir2 q2) (ssPq base2) (ssPn base2) (ssUnackA base2)
             (ssHonest base2) cs2 (ssAmb base2) (ssStopped base2)
           let kept' := pSet (scKept sC2) q2 (keptOfStAtomicE fig8st2)
           let snaps' := Expr.cons (.pair q2 (.pair (pGet (mEpoch mir2) q2) gh2)) (scSnaps sC2)
           let sC' := scMk base' kept' (scSent sC2) snaps'
           .pair (dfSmRCorrSomeE gh2) (.pair sC' ex2))))

/-- Atomic `.corrupt` step computation for `SimDeliverForge` matching `semCorrHookTGB`. -/
@[expose] def dfCorrStepC (idA idB : IdentityKey) (q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt))
    (qE : Expr AOps Γ .bool) :
    Comp AOps DFIface Γ
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
        (dfSendCorrStateT ℓ Pt)) :=
  .bind (.ret (.pair stE qE))
    (let st0 : Expr AOps _ (dfSendCorrStateT ℓ Pt) := .fst .v0
     let q0 : Expr AOps _ .bool := .snd .v0
     let base0 := scBase (.fst st0)
     let mir0 := ssMir base0
     let corrGuard :=
       dfOrE (ssStopped base0)
         (dfOrE (mWin mir0)
           (dfOrE (.not (mCorrAllowedFastE q mir0 q0))
             (dfOrE (mInWinE mir0 q0) (.not (mNoSpkCorrE mir0 q0)))))
     .ite corrGuard
       (.ret (.pair dfSmRNoneE st0))
       (.bind (.query (I := DFIface) (g := SMTagDF.cr) q0)
         (.caseOpt .v0
           (.ret (.pair dfSmRNoneE (.fst .v1)))
           (.ret (dfPostCorrStateE idA idB q (.fst .v2) (.snd .v2) .v0)))))

end StepComps

section StaticBounds

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "eBits" => atomicExprDescBits atomicSessionOpDescBits
local notation "cBits" => atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)

theorem dfSendStepC_queries {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (m0E : Expr AOps Γ PlainT) (chalE : Expr AOps Γ (.opt PlainT))
    (rE : Expr AOps Γ (.opt BV512)) :
    (dfSendStepC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB qep stE qE m0E chalE rE).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  simp [dfSendStepC, dfDrawSendCoinsC, Comp.queries, mkPubAtomicC_queries]

theorem dfCorrStepC_queries {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr AOps Γ .bool) :
    (dfCorrStepC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB q stE qE).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  simp [dfCorrStepC, Comp.queries]

omit [SampleableType Pt] in
private theorem dfPostCorrStateE_cost {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (fig8stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    (dfPostCorrStateE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB q stE qE fig8stE).cost ≤
      stE.cost + qE.cost + fig8stE.cost + 1630000 + 25002000 * q := by
  rdsl_ub! using [SimFig8State.cost_revealSpkChainsE, SimFig8State.cost_toGhostE,
    SimFig8State.cost_mAfterCorrFastE, SimFig8Kept.keptOfStAtomicE_cost,
    SimFig8State.cost_sOpPtEnc, SimFig8State.cost_sOpGrp]

omit [SampleableType Pt] in
theorem dfPostSendStateE_cost (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt)) (s1E : Expr AOps Γ (simMirT ℓ Pt))
    (qE : Expr AOps Γ .bool) (m0E : Expr AOps Γ PlainT) (isChallE : Expr AOps Γ .bool)
    (pq'E : Expr AOps Γ (B 32)) (pnE : Expr AOps Γ U32)
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (dfPostSendStateE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB stE s1E qE m0E isChallE pq'E pnE cE).cost ≤
      stE.cost + s1E.cost + qE.cost + m0E.cost + isChallE.cost + pq'E.cost + pnE.cost +
        cE.cost + 700000 := by
  rdsl_ub! using [SimFig8WireSnap.toWireAtomicE_cost, SimFig8State.cost_mRecordE,
    SimFig8Kept.keptSendAtomicE_cost]

theorem dfSendStepC_cost (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (m0E : Expr AOps Γ PlainT) (chalE : Expr AOps Γ (.opt PlainT))
    (rE : Expr AOps Γ (.opt BV512)) :
    (dfSendStepC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB qep stE qE m0E chalE rE).cost ≤
      stE.cost + qE.cost + m0E.cost + chalE.cost + rE.cost +
        20000000 + 30000000 * q + 512 * _root_.ReductionDsl.bits (qep + 1) := by
  have _ : _root_.ReductionDsl.bits qep ≤ _root_.ReductionDsl.bits (qep + 1) :=
    _root_.ReductionDsl.bits_mono (Nat.le_succ qep)
  have hab : ∀ {Δ}, (optBytesLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Δ)
      (paramsV1 C K idA idB).addrAB).cost ≤ 70 :=
    fun {_} => SimFig8WireSnap.optBytesLitE_cost _ 36
      (SimFig8Crypto.serializedPartyAddresses_len_le_36 .A .B)
  have hdc : ∀ {Δ} (e : Expr AOps Δ (.opt BV512)), (dfDrawSendCoinsC e).cost ≤ e.cost + 50 :=
    fun e => by
      dsimp only [dfDrawSendCoinsC, fig8SmIfaceDF, _root_.ReductionDsl.atomicSamplers,
        _root_.ReductionDsl.unifSamplers, _root_.ReductionDsl.AtomicUnifBase.cost,
        Expr.v0, Expr.v1, Comp.cost, Expr.cost]; omega
  rdsl_ub! using [SimFig8State.cost_mNoBobEpoch0E, SimFig8State.cost_mEpMgmtE,
    SimFig8State.cost_mSafeChE, hdc, SimFig8State.cost_sOpPure,
    SimFig8WireSnap.mkPubAtomicC_cost, hab, dfPostSendStateE_cost]

theorem dfCorrStepC_cost (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr AOps Γ .bool) :
    (dfCorrStepC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB q stE qE).cost ≤
      stE.cost + qE.cost + 20000000 + 30000000 * q := by
  let _ := hℓ
  rdsl_ub! using [SimFig8State.cost_mCorrAllowedFastE, SimFig8State.cost_mInWinE,
    SimFig8State.cost_mNoSpkCorrE, dfPostCorrStateE_cost]

omit [SampleableType Pt] in
private theorem dfPostCorrStateE_descBits_le {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (fig8stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    eBits (dfPostCorrStateE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB q stE qE fig8stE) ≤
      eBits stE + eBits qE + eBits fig8stE + 52 * _root_.ReductionDsl.bits (q + 1) + 75000 := by
  have _ : _root_.ReductionDsl.bits q ≤ _root_.ReductionDsl.bits (q + 1) :=
    _root_.ReductionDsl.bits_mono (Nat.le_succ q)
  have _ : _root_.ReductionDsl.bits (25000 * q) ≤ _root_.ReductionDsl.bits (q + 1) + 15 := by
    apply SimFig8State.bits_le_of_lt_pow (by omega)
    have hn : q + 1 < 2 ^ _root_.ReductionDsl.bits (q + 1) := by
      unfold _root_.ReductionDsl.bits
      simpa using Nat.lt_pow_succ_log_self (by omega : 1 < 2) (q + 1)
    rw [Nat.pow_add]; omega
  rdsl_ub! using [SimFig8State.revealSpkChainsE_descBits_le, SimFig8State.toGhostE_descBits_le,
    SimFig8State.mAfterCorrFastE_descBits_le, SimFig8Kept.keptOfStAtomicE_descBits_le,
    SimFig8State.descBits_sOpPtEnc, SimFig8State.descBits_sOpGrp]

omit [SampleableType Pt] in
theorem dfPostSendStateE_descBits_le {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt)) (s1E : Expr AOps Γ (simMirT ℓ Pt))
    (qE : Expr AOps Γ .bool) (m0E : Expr AOps Γ PlainT) (isChallE : Expr AOps Γ .bool)
    (pq'E : Expr AOps Γ (B 32)) (pnE : Expr AOps Γ U32)
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    eBits (dfPostSendStateE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB stE s1E qE m0E isChallE pq'E pnE cE) ≤
      eBits stE + eBits s1E + eBits qE + eBits m0E + eBits isChallE +
      eBits pq'E + eBits pnE + eBits cE + 35000 := by
  have hks : ∀ {Δ} (kE : Expr AOps Δ (keptT ℓ Pt)),
      eBits (keptSendAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB kE) ≤ eBits kE + 30000 := fun kE => by
    rdsl_ub! using [SimFig8Kept.defaultMcAtomicE_descBits_le, SimFig8State.descBits_runFig8WithIds,
      SimFig8SpqrDesc.ckaSendExpr_descBits_le, SimFig8SpqrDesc.prngUpExpr_descBits_le,
      SimFig8SpqrDesc.defaultEExpr_descBits_le, SimFig8SpqrDesc.fsSendExpr_descBits_le]
  rdsl_ub! using [SimFig8WireSnap.toWireAtomicE_descBits_le, SimFig8State.mRecordE_descBits_le, hks]

theorem dfSendStepC_descBits_le (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (m0E : Expr AOps Γ PlainT) (chalE : Expr AOps Γ (.opt PlainT))
    (rE : Expr AOps Γ (.opt BV512)) :
    cBits (dfSendStepC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB qep stE qE m0E chalE rE) ≤
      8 * (eBits stE + eBits qE + eBits m0E + eBits chalE + eBits rE) +
        2 ^ 18 + 2 ^ 10 * _root_.ReductionDsl.bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  let _ := hℓ
  have _ : _root_.ReductionDsl.bits qep ≤
      _root_.ReductionDsl.bits (ratchetCostBudget q (qep + 1) + (qep + 1)) :=
    Nat.le_trans (_root_.ReductionDsl.bits_mono (Nat.le_succ qep))
      (KemFailRedLoopAndCost.bits_qep_le_ratchetCostBudget q (qep + 1))
  have hab : ∀ {Δ}, eBits (optBytesLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Δ)
      (paramsV1 C K idA idB).addrAB) ≤ 1100 :=
    fun {_} => SimFig8WireSnap.optBytesLitE_descBits_le _
      (fun v hv => Nat.le_trans (SimFig8Crypto.serializedPartyAddresses_len_le_36 .A .B v hv) (by omega))
  rdsl_ub! using [SimFig8State.mNoBobEpoch0E_descBits_le, SimFig8State.mEpMgmtE_descBits_le,
    SimFig8State.mSafeChE_descBits_le, SimFig8State.descBits_sOpPure,
    SimFig8WireSnap.mkPubAtomicC_descBits_le, hab, dfPostSendStateE_descBits_le]

theorem dfCorrStepC_descBits_le (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr AOps Γ .bool) :
    cBits (dfCorrStepC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB q stE qE) ≤
      8 * (eBits stE + eBits qE) +
        2 ^ 18 + 2 ^ 10 * _root_.ReductionDsl.bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  let _ := hℓ
  have _ : _root_.ReductionDsl.bits (q + 1) ≤
      _root_.ReductionDsl.bits (ratchetCostBudget q (qep + 1) + (qep + 1)) :=
    Nat.le_trans (_root_.ReductionDsl.bits_mono (by omega : q + 1 ≤ 2 * q + 2))
      (KemFailRedLoopAndCost.bits_two_mul_add_two_le_ratchetCostBudget q (qep + 1))
  have _ : _root_.ReductionDsl.bits q ≤ _root_.ReductionDsl.bits (q + 1) :=
    _root_.ReductionDsl.bits_mono (Nat.le_succ q)
  rdsl_ub! using [SimFig8State.mCorrAllowedFastE_descBits_le, SimFig8State.mInWinE_descBits_le,
    SimFig8State.mNoSpkCorrE_descBits_le, dfPostCorrStateE_descBits_le]

end StaticBounds

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
