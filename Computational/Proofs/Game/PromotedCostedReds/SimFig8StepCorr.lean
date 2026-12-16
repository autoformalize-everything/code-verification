/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SpqrDesc
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Corrupt Branch of the Concrete Atomic `simFig8` Step

Defines `simFig8StepCorrBody` and `simFig8StepCorrC` over `atomicSessionOps` and `fig8SmIface`
implementing the `.corrupt` branch of `simFig8OracleSan`, with cost, description-bit, and `.eval`
proofs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr

open OracleSpec OracleComp
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C SimCStateBounded)
open CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState)
open CryptoGames.SM (partyEnc orE orE_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes paramsV1)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSessionOpDescBits atomicExprDescBits atomicCompDescBits)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
  (fig8StTruncSkB semCorrHookTGB semHandleHookDedupS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
  (f8Gamma keptOfStAtomicE keptOfStAtomicE_cost keptOfStAtomicE_descBits_le keptOfStAtomicE_eval
   simMirEnc_simMirDec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (fig8IdSemHook fig8StTruncSk ghostChainDec ghostChainDec_ghostChainEnc ghostChainEnc ghostChainT
   simBaseDec simBaseEnc simBaseT simFullDec simFullT simMirDec simMirDec_simMirEnc simMirEnc simMirT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling (SanSnapExtra)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle (simFig8OracleSan)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State
  (bits_le_of_lt_pow cost_mAfterCorrFastE cost_mCorrAllowedFastE cost_mInWinE cost_mNoSpkCorrE
   cost_revealSpkChainsE cost_sOpGrp cost_sOpPtEnc cost_toGhostE descBits_sOpGrp descBits_sOpPtEnc
   eLet eval_eLet eval_revealSpkChainsE eval_sOpGrp eval_sOpPtEnc eval_toGhostE
   mAfterCorrFastE mAfterCorrFastE_descBits_le mAfterCorrFastE_eval
   mCorrAllowedFastE mCorrAllowedFastE_descBits_le mCorrAllowedFastE_eval
   mEpoch mInWinE mInWinE_descBits_le mInWinE_eval mNoSpkCorrE mNoSpkCorrE_descBits_le mNoSpkCorrE_eval
   mWin revealSpkChainsE revealSpkChainsE_descBits_le sOpGrp sOpPtEnc
   scBase scKept scMk scSent scSnaps ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq ssStopped ssUnackA
   toGhostE toGhostE_descBits_le)
open _root_.ReductionDsl (B BV256 Comp Env Expr GhostStT Iface Ops PK PlainT PtT Ty Var
  atomicSessionOps atomicSig bits bits_mono ckaStV e2eSessionCodec fig8SmIface fig8StT fig8StV
  handlerImpl smQT smQenc smRT smRdec)

section StepCorr

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

@[expose] def corrNoneReplyE {O' : Ops ASig} {Γ : List (Ty ASig)} :
    Expr O' Γ (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) :=
  .pair .none (.pair .none .none)

@[expose] def corrBlockedE {Γ : List (Ty ASig)} (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool) :
    Expr AOps Γ .bool :=
  eLet (.pair sE qE)
    (let base0 := scBase (.fst .v0)
     let mir0 := ssMir base0
     let q0 : Expr AOps _ .bool := .snd .v0
     orE (ssStopped base0)
       (orE (mWin mir0)
         (orE (.not (mCorrAllowedFastE q mir0 q0))
           (orE (mInWinE mir0 q0) (.not (mNoSpkCorrE mir0 q0))))))

@[expose] def corrChainsUpdE {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    Expr AOps Γ (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))) :=
  eLet (.pair sE (.pair qE stE))
    (let base0 := scBase (.fst .v0)
     let mir0 := ssMir base0
     let q0 : Expr AOps _ .bool := .fst (.snd .v0)
     let st0 : Expr AOps _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd .v0)
     let isBobEp0 := ReductionDsl.Expr.and q0 (.eqN (.snd (mEpoch mir0)) (.nat 0))
     .ite isBobEp0
       (.caseSum (f8Gamma st0)
         (ssChains (scBase (.fst .v1)))
         (let pkE := sOpPtEnc .ptEncPk
            (sOpGrp .ptDh
              (.pair .v0
                (sOpGrp .ptBase .unit)))
          let cs0 := ssChains (scBase (.fst .v1))
          .pair (revealSpkChainsE (.fst cs0) pkE) (.snd cs0)))
       (ssChains base0))

@[expose] def corrSomeOutE {Γ : List (Ty ASig)} (idA idB : IdentityKey) (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    Expr AOps Γ (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)) :=
  eLet (.pair sE (.pair qE stE))
    (let s0 : Expr AOps _ (simFullT ℓ Pt) := .fst .v0
     let q0 : Expr AOps _ .bool := .fst (.snd .v0)
     let st0 : Expr AOps _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd .v0)
     eLet (corrChainsUpdE s0 q0 st0)
       (let s1 : Expr AOps _ (simFullT ℓ Pt) := .fst .v1
        let q1 : Expr AOps _ .bool := .fst (.snd .v1)
        let st1 : Expr AOps _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd .v1)
        let b1 := scBase s1
        let baseForGhost := ssMk (ssMir b1) (ssPq b1) (ssPn b1) (ssUnackA b1)
          .nil .v0 (ssAmb b1) (ssStopped b1)
        eLet (toGhostE idA idB (25000 * q) baseForGhost q1 st1)
          (let s2 : Expr AOps _ (simFullT ℓ Pt) := .fst .v2
           let q2 : Expr AOps _ .bool := .fst (.snd .v2)
           let st2 : Expr AOps _ (fig8StT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd .v2)
           let b2 := scBase s2
           let mir2 := ssMir b2
           let base' := ssMk (mAfterCorrFastE q mir2 q2) (ssPq b2) (ssPn b2) (ssUnackA b2)
             (ssHonest b2) .v1 (ssAmb b2) (ssStopped b2)
           let keptSt := keptOfStAtomicE st2
           let kept' := ReductionDsl.Expr.ite q2 (.pair (.fst (scKept s2)) keptSt)
             (.pair keptSt (.snd (scKept s2)))
           let epQ := ReductionDsl.Expr.ite q2 (.snd (mEpoch mir2)) (.fst (mEpoch mir2))
           let snapEntry := ReductionDsl.Expr.pair q2 (.pair epQ .v0)
           let sC' := scMk base' kept' (scSent s2) (.cons snapEntry (scSnaps s2))
           .pair (.pair .none (.pair .none (.some .v0))) sC')))

/-- Context-polymorphic atomic `Comp` implementing the `.corrupt Q` branch of `simFig8OracleSan`
at `(L, Bsk) = (q, 25000 * q)`. -/
@[expose] def simFig8StepCorrBody {Γ : List (Ty ASig)} (idA idB : IdentityKey) (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool) :
    Comp AOps (fig8SmIface ℓ Pt) Γ (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)) :=
  .bind (.ret (.pair sE qE))
    (.ite (corrBlockedE q (.fst (.var .zero)) (.snd (.var .zero)))
      (.ret (.pair corrNoneReplyE (.fst (.var .zero))))
      (.bind (.query (I := fig8SmIface ℓ Pt) ReductionDsl.SMTag.cr (.snd (.var .zero)))
        (.caseOpt (.var .zero)
          (.ret (.pair corrNoneReplyE (.fst (.var (.succ .zero)))))
          (.ret (corrSomeOutE idA idB q
                  (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero))))
                  (.var .zero))))))

/-- Standalone `Comp` on `[simFullT ℓ Pt, smQT]` handling `.corrupt P` (`Sum.inr P`). -/
@[expose] def simFig8StepCorrC (idA idB : IdentityKey) (q : ℕ) :
    Comp AOps (fig8SmIface ℓ Pt) [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)) :=
  let noop {Γ} (sVar : Var Γ (simFullT ℓ Pt)) :
      Comp AOps (fig8SmIface ℓ Pt) Γ (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)) :=
    .ret (.pair corrNoneReplyE (.var sVar))
  .caseSum (.var (.succ .zero)) (noop (.succ .zero))
    (.caseSum (.var .zero) (noop (.succ (.succ .zero)))
      (.caseSum (.var .zero) (noop (.succ (.succ (.succ .zero))))
        (.caseSum (.var .zero) (noop (.succ (.succ (.succ (.succ .zero)))))
          (simFig8StepCorrBody (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) idA idB q
            (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)))))

private theorem bits_25000_mul_le (q : ℕ) : bits (25000 * q) ≤ bits (q + 1) + 15 := by
  apply bits_le_of_lt_pow (by omega)
  have hq : q + 1 < 2 ^ bits (q + 1) := by
    unfold bits; simpa using Nat.lt_pow_succ_log_self (by omega : 1 < 2) (q + 1)
  rw [Nat.pow_add]; omega

omit [SampleableType Pt] in
private theorem corrBlockedE_cost {Γ : List (Ty ASig)} (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool) :
    (corrBlockedE q sE qE).cost ≤ sE.cost + qE.cost + 600 * q + 500 := by
  rdsl_ub! using [cost_mCorrAllowedFastE, cost_mInWinE, cost_mNoSpkCorrE]

omit [SampleableType Pt] in
private theorem corrBlockedE_descBits_le {Γ : List (Ty ASig)} (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool) :
    atomicExprDescBits atomicSessionOpDescBits (corrBlockedE q sE qE) ≤
      atomicExprDescBits atomicSessionOpDescBits sE +
      atomicExprDescBits atomicSessionOpDescBits qE + 10 * bits q + 3000 := by
  rdsl_ub! using [mCorrAllowedFastE_descBits_le, mInWinE_descBits_le, mNoSpkCorrE_descBits_le]

omit [SampleableType Pt] in
private theorem corrChainsUpdE_cost {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    (corrChainsUpdE sE qE stE).cost ≤ sE.cost + qE.cost + stE.cost + 300 := by
  rdsl_ub! using [cost_revealSpkChainsE, cost_sOpPtEnc, cost_sOpGrp]

omit [SampleableType Pt] in
private theorem corrChainsUpdE_descBits_le {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    atomicExprDescBits atomicSessionOpDescBits (corrChainsUpdE sE qE stE) ≤
      atomicExprDescBits atomicSessionOpDescBits sE +
      atomicExprDescBits atomicSessionOpDescBits qE +
      atomicExprDescBits atomicSessionOpDescBits stE + 1000 := by
  rdsl_ub! using [revealSpkChainsE_descBits_le, descBits_sOpPtEnc, descBits_sOpGrp]

omit [SampleableType Pt] in
private theorem corrSomeOutE_cost {Γ : List (Ty ASig)} (idA idB : IdentityKey) (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    (corrSomeOutE idA idB q sE qE stE).cost ≤
      sE.cost + qE.cost + stE.cost + 1650000 + 25010000 * q := by
  rdsl_ub! using [corrChainsUpdE_cost, cost_toGhostE, cost_mAfterCorrFastE, keptOfStAtomicE_cost]

omit [SampleableType Pt] in
private theorem corrSomeOutE_descBits_le {Γ : List (Ty ASig)} (idA idB : IdentityKey) (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) :
    atomicExprDescBits atomicSessionOpDescBits (corrSomeOutE idA idB q sE qE stE) ≤
      atomicExprDescBits atomicSessionOpDescBits sE +
      atomicExprDescBits atomicSessionOpDescBits qE +
      atomicExprDescBits atomicSessionOpDescBits stE + 90 * bits (q + 1) + 120000 := by
  have _ : bits q ≤ bits (q + 1) := bits_mono (Nat.le_succ q)
  have _ := bits_25000_mul_le q
  rdsl_ub! using [corrChainsUpdE_descBits_le, toGhostE_descBits_le, mAfterCorrFastE_descBits_le,
    keptOfStAtomicE_descBits_le]

private theorem simFig8StepCorrBody_cost {Γ : List (Ty ASig)} (idA idB : IdentityKey) (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool) (_hℓ : ℓ < 10 ^ 6) :
    (simFig8StepCorrBody (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB q sE qE).cost ≤ sE.cost + qE.cost + 2000000 + 25100000 * q := by
  rdsl_ub! using [corrBlockedE_cost, corrSomeOutE_cost]

private theorem simFig8StepCorrBody_descBits_le {Γ : List (Ty ASig)} (idA idB : IdentityKey) (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool) (_hℓ : ℓ < 10 ^ 6) :
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
      (simFig8StepCorrBody (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB q sE qE) ≤
      atomicExprDescBits atomicSessionOpDescBits sE +
      atomicExprDescBits atomicSessionOpDescBits qE + 131072 + 128 * bits (q + 1) := by
  have _ : bits q ≤ bits (q + 1) := bits_mono (Nat.le_succ q)
  rdsl_ub! using [corrBlockedE_descBits_le, corrSomeOutE_descBits_le]

theorem simFig8StepCorrC_queries (idA idB : IdentityKey) (q : ℕ) :
    (simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q).queries (fun _ => 1) (fun _ => 0) ≤ 1 :=
  Nat.le_refl 1

theorem simFig8StepCorrC_cost (idA idB : IdentityKey) (q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    (simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB q).cost ≤ 2000100 + 25100000 * q := by
  rdsl_ub! using [simFig8StepCorrBody_cost]

theorem simFig8StepCorrC_descBits_le (idA idB : IdentityKey) (q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
      (simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) idA idB q) ≤ 132000 + 128 * bits (q + 1) := by
  rdsl_ub! using [simFig8StepCorrBody_descBits_le]

omit [SampleableType Pt] in
private theorem corrBlockedE_eval {Γ : List (Ty ASig)} (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (ρ : Env Γ) (P : Party) (hq : qE.eval ρ = partyEnc P)
    (hBound : SimCStateBounded q (simFullDec (sE.eval ρ))) :
    (corrBlockedE q sE qE).eval ρ =
      let sC := simFullDec (sE.eval ρ)
      (sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed P) ||
        CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir P ||
        !(CryptoGames.SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir P)) := by
  set sC := simFullDec (sE.eval ρ)
  have hmir : (sE.eval ρ).1.1 = simMirEnc sC.base.mir := (simMirEnc_simMirDec _).symm
  dsimp only [corrBlockedE]; rw [eval_eLet]
  simp only [orE_eval, Expr.eval, scBase, ssMir, ssStopped, mWin, Expr.v0, Env.get]
  rw [mCorrAllowedFastE_eval q _ _ _ sC.base.mir P hBound.base.trans_le hBound.base.chall_le
      hBound.base.comp_le (by simpa [Expr.eval, scBase, ssMir, Expr.v0, Env.get] using hmir)
      (by simpa [Expr.eval, Expr.v0, Env.get] using hq),
    mInWinE_eval _ _ _ sC.base.mir P
      (by simpa [Expr.eval, scBase, ssMir, Expr.v0, Env.get] using hmir)
      (by simpa [Expr.eval, Expr.v0, Env.get] using hq),
    mNoSpkCorrE_eval _ _ _ sC.base.mir P
      (by simpa [Expr.eval, scBase, ssMir, Expr.v0, Env.get] using hmir)
      (by simpa [Expr.eval, Expr.v0, Env.get] using hq)]
  rcases hv : sE.eval ρ with ⟨⟨⟨_, _, _⟩, _, _, _, _, _, _, _⟩, _⟩
  simp [sC, hv, simFullDec, simBaseDec, simMirDec, Bool.or_assoc]

private def corrChainsAfter (encT : Pt → PublicKey) (Dh : DHFun (BitVec 256) Pt)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (P : Party) (fig8st : Fig8St Pt) :
    Party → List CryptoGames.Ratchet.LibsignalSim.GhostChain :=
  if P == CryptoGames.Party.B && sC.base.mir.epoch CryptoGames.Party.B == 0 then
    match fig8st.γ with
    | .exp x => Function.update sC.base.chains CryptoGames.Party.A
        ((sC.base.chains CryptoGames.Party.A).map fun g =>
          if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
    | _ => sC.base.chains
  else sC.base.chains

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem corrChainsAfter_bounds (encT : Pt → PublicKey) (Dh : DHFun (BitVec 256) Pt)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (P R : Party) (fig8st : Fig8St Pt)
    (hch : ∀ Q, (sC.base.chains Q).length ≤ 5 ∧ ∀ g ∈ sC.base.chains Q, g.skipped.length ≤ 2000) :
    ((corrChainsAfter encT Dh sC P fig8st R).length ≤ 5) ∧
      (∀ g ∈ corrChainsAfter encT Dh sC P fig8st R, g.skipped.length ≤ 2000) := by
  unfold corrChainsAfter; split_ifs
  · cases fig8st.γ with
    | pub _ => exact hch R
    | exp x =>
      cases R with
      | B => simpa [Function.update] using hch .B
      | A =>
        simp only [Function.update_self, List.length_map, List.mem_map]
        refine ⟨(hch .A).1, ?_⟩
        rintro g ⟨g0, hg0, rfl⟩; by_cases hk : g0.key.isNone <;> simp [hk, (hch .A).2 g0 hg0]
  · exact hch R

omit [SampleableType Pt] in
private theorem corrChainsUpdE_eval {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ) (P : Party) (fig8st : Fig8St Pt)
    (hq : qE.eval ρ = partyEnc P) (hst : stE.eval ρ = fig8StV fig8st)
    (hchA : ((simFullDec (sE.eval ρ)).base.chains .A).length ≤ 5) :
    (corrChainsUpdE sE qE stE).eval ρ =
      ((corrChainsAfter encT Dh (simFullDec (sE.eval ρ)) P fig8st .A).map ghostChainEnc,
       (corrChainsAfter encT Dh (simFullDec (sE.eval ρ)) P fig8st .B).map ghostChainEnc) := by
  rcases hv : sE.eval ρ with
    ⟨⟨mirV, pqAB, pnAB, unackA, honestV, ⟨chainsAV, chainsBV⟩, amb, stopped⟩, keptAB, sentV, snapsV⟩
  have hgR : (ghostChainEnc (ℓ := ℓ) (Pt := Pt) ∘ ghostChainDec) = id := by funext ⟨_, _, _, _⟩; rfl
  have hencA : (chainsAV.map (ghostChainDec (ℓ := ℓ) (Pt := Pt))).map ghostChainEnc = chainsAV := by
    simp only [List.map_map, hgR, List.map_id]
  have hencB : (chainsBV.map (ghostChainDec (ℓ := ℓ) (Pt := Pt))).map ghostChainEnc = chainsBV := by
    simp only [List.map_map, hgR, List.map_id]
  have hmirB : (simMirDec (ℓ := ℓ) (Pt := Pt) mirV).epoch .B = mirV.2.2.1.2 := by
    rcases mirV with ⟨_, _, ⟨_, _⟩, _⟩; rfl
  have hbob : ∀ n, (partyEnc P && decide (n = 0)) = (P == Party.B && n == 0) := by
    intro n; cases P <;> cases n <;> rfl
  dsimp only [corrChainsUpdE]; rw [eval_eLet]
  simp only [scBase, ssMir, ssChains, mEpoch, f8Gamma, Expr.v0, Expr.v1, Expr.eval, Env.get,
    hv, hq, hst, ← hmirB, hbob]
  unfold corrChainsAfter; simp only [simFullDec, simBaseDec]
  by_cases hcond : (P == Party.B && (simMirDec (ℓ := ℓ) (Pt := Pt) mirV).epoch .B == 0) = true
  · simp only [hcond, ↓reduceIte]
    cases hγ : fig8st.γ with
    | pub T => simp [fig8StV, hγ, ckaStV, hencA, hencB]
    | exp x =>
      simp only [fig8StV, hγ, ckaStV]
      rw [eval_revealSpkChainsE _ _ _ (chainsAV.map (ghostChainDec (ℓ := ℓ) (Pt := Pt)))
        (by simp [Expr.eval, hencA]) (by simpa [hv, simFullDec, simBaseDec] using hchA)]
      simp [eval_sOpPtEnc, eval_sOpGrp, ReductionDsl.AtomicGroupOp.eval, Expr.eval, Function.update,
        List.map_map, hencB]
  · simp only [Bool.not_eq_true] at hcond; simp [hcond, hencA, hencB]

omit [SampleableType Pt] in
private theorem corrSomeOutE_eval {Γ : List (Ty ASig)} (idA idB : IdentityKey) (q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ) (P : Party) (fig8st : Fig8St Pt)
    (hq : qE.eval ρ = partyEnc P) (hst : stE.eval ρ = fig8StV fig8st)
    (hBound : SimCStateBounded q (simFullDec (sE.eval ρ)))
    (hExtra : SanSnapExtra C K (simFullDec (sE.eval ρ))) :
    Prod.map ((e2eSessionCodec ℓ Pt).rdec (.inr P)) simFullDec
      ((corrSomeOutE idA idB q sE qE stE).eval ρ) =
      let sC := simFullDec (sE.eval ρ)
      let chains' := corrChainsAfter encT Dh sC P fig8st
      let ghostOut := CryptoGames.Ratchet.LibsignalSim.toGhost (paramsV1 C K idA idB)
        { sC.base with chains := chains' } P (fig8StTruncSkB (25000 * q) fig8st)
      (some ghostOut,
       { base := { sC.base with
           mir := Computational.Proofs.GameHop.CompDedup.afterCorrDedup sC.base.mir P, chains := chains' }
         kept := Function.update sC.kept P (CryptoGames.Ratchet.LibsignalSimC.Kept.ofSt fig8st)
         sent := sC.sent
         snaps := (P, sC.base.mir.epoch P, ghostOut) :: sC.snaps }) := by
  set sC := simFullDec (sE.eval ρ)
  set chains' := corrChainsAfter encT Dh sC P fig8st
  have hchUpd := corrChainsUpdE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (.fst (.v0 : Expr AOps
      (.prod (simFullT ℓ Pt) (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt))) :: Γ) _))
    (.fst (.snd .v0)) (.snd (.snd .v0)) (.cons (sE.eval ρ, (qE.eval ρ, stE.eval ρ)) ρ)
    P fig8st hq hst hBound.base.chainsA_le
  have hcb := corrChainsAfter_bounds encT Dh sC P P fig8st hExtra.2.1
  have hmirEnc : (sE.eval ρ).1.1 = simMirEnc sC.base.mir := (simMirEnc_simMirDec _).symm
  have hbaseGhost :
      (let b1 := scBase (.fst (.v1 : Expr AOps
        (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt)) ::
          .prod (simFullT ℓ Pt) (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt))) :: Γ) _))
       ssMk (ssMir b1) (ssPq b1) (ssPn b1) (ssUnackA b1) .nil .v0 (ssAmb b1) (ssStopped b1)).eval
        (.cons ((chains' .A).map ghostChainEnc, (chains' .B).map ghostChainEnc)
          (.cons (sE.eval ρ, (qE.eval ρ, stE.eval ρ)) ρ)) =
      simBaseEnc { sC.base with honest := [], chains := chains' } := by
    rcases hv : sE.eval ρ with ⟨⟨_, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, _, _⟩, _, _, _⟩
    simp [sC, hv, simFullDec, simBaseDec, simBaseEnc, simMirEnc_simMirDec,
      scBase, ssMk, ssMir, ssPq, ssPn, ssUnackA, ssAmb, ssStopped, Expr.v0, Expr.v1, Expr.eval]
  dsimp only [corrSomeOutE]; rw [eval_eLet, eval_eLet]; dsimp only [Expr.eval]
  rw [hchUpd, eval_eLet]
  erw [eval_toGhostE idA idB (25000 * q) _ (.fst (.snd .v1)) (.snd (.snd .v1)) _
    { sC.base with honest := [], chains := chains' } P fig8st hbaseGhost hq hst hcb.1 hcb.2]
  let ρs2 : Env (GhostStT (ℓ := ℓ) (Pt := Pt) ::
      .prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt)) ::
      .prod (simFullT ℓ Pt) (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt))) :: Γ) :=
    .cons (CryptoGames.Ratchet.LibsignalSim.toGhost (paramsV1 C K idA idB)
        { sC.base with honest := [], chains := chains' } P (fig8StTruncSk (25000 * q) fig8st))
      (.cons ((chains' .A).map ghostChainEnc, (chains' .B).map ghostChainEnc)
        (.cons (sE.eval ρ, (qE.eval ρ, stE.eval ρ)) ρ))
  have hmc := mAfterCorrFastE_eval (O' := AOps) q (ssMir (scBase (.fst .v2))) (.fst (.snd .v2))
    ρs2 sC.base.mir P hBound.base.trans_le hBound.base.comp_u
    (by simpa [ρs2, ssMir, scBase, Expr.v2, Expr.eval, Env.get] using hmirEnc) hq
  have hkp := keptOfStAtomicE_eval (O' := AOps) (.snd (.snd .v2)) ρs2 fig8st hst
  dsimp only [ρs2, Prod.map, e2eSessionCodec, smRdec, Expr.eval, scMk, ssMk, scBase, scKept,
    scSent, scSnaps, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssAmb, ssStopped, mEpoch,
    Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hmc hkp ⊢
  rw [hmc, hkp]; refine Prod.ext rfl ?_
  dsimp only [sC, simFullDec, simBaseDec]; rw [simMirDec_simMirEnc]
  have hgc : (ghostChainDec (ℓ := ℓ) (Pt := Pt) ∘ ghostChainEnc) = id := funext ghostChainDec_ghostChainEnc
  congr 1
  · congr 1; funext R; cases R <;> simp only [List.map_map, hgc, List.map_id]
  · funext R; cases P <;> cases R <;> simp [hq, Function.update, partyEnc]
  · cases P <;> (rw [hq]; rfl)

private theorem simFig8StepCorrBody_eval {Γ : List (Ty ASig)} (idA idB : IdentityKey) (qep q : ℕ)
    (sE : Expr AOps Γ (simFullT ℓ Pt)) (qE : Expr AOps Γ .bool) (ρ : Env Γ) (P : Party)
    (_hℓ : ℓ < 10 ^ 6) (hq : qE.eval ρ = partyEnc P)
    (hBound : SimCStateBounded q (simFullDec (sE.eval ρ)))
    (hExtra : SanSnapExtra C K (simFullDec (sE.eval ρ))) :
    (Prod.map ((e2eSessionCodec ℓ Pt).rdec (.inr P)) simFullDec <$>
      (simFig8StepCorrBody (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB q sE qE).eval ρ) =
    ((simFig8OracleSan (paramsV1 C K idA idB) Dh encPt encT decT lam qep
      (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q)
      (.inr (.inr P))).run (simFullDec (sE.eval ρ))) := by
  set sC := simFullDec (sE.eval ρ)
  let ρ0 : Env (.prod (simFullT ℓ Pt) .bool :: Γ) := .cons ((Expr.pair sE qE).eval ρ) ρ
  have hblk := corrBlockedE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) q (.fst (.var .zero)) (.snd (.var .zero)) ρ0 P hq hBound
  have hblk' : (corrBlockedE q (.fst (.var .zero)) (.snd (.var .zero))).eval ρ0 =
      (sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed P) ||
        CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir P ||
        !(CryptoGames.SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir P)) := hblk
  dsimp only [simFig8StepCorrBody, Comp.eval, simFig8OracleSan, StateT.run, StateT.mk,
    semHandleHookDedupS, semCorrHookTGB]
  rw [pure_bind]; change (Prod.map _ simFullDec <$> (if (corrBlockedE _ _ _).eval ρ0 = true then _ else _)) = _
  rw [hblk']
  by_cases hcond : (sC.base.stopped || sC.base.mir.win || !(sC.base.mir.corrAllowed P) ||
      CryptoGames.Ratchet.LibsignalSim.inReceiveOnlyEpoch sC.base.mir P ||
      !(CryptoGames.SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir P)) = true
  · simp only [hcond, ↓reduceIte, map_pure]; rfl
  · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte, fig8IdSemHook]
    have hqcr : ReductionDsl.boolToParty ((Expr.snd (O := AOps) (.var .zero)).eval ρ0) = P := by
      dsimp only [ρ0, Expr.eval, Env.get_cons_zero]; rw [hq]; cases P <;> rfl
    rw [hqcr]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    refine bind_congr fun res => ?_
    cases res with
    | none => rfl
    | some fig8st =>
      dsimp only [Option.map, Expr.eval, Env.get_cons_zero, Comp.eval]; rw [pure_bind]
      let ρ2 : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: .opt (fig8StT (ℓ := ℓ) (Pt := Pt)) ::
          .prod (simFullT ℓ Pt) .bool :: Γ) := .cons (fig8StV fig8st) (.cons (some (fig8StV fig8st)) ρ0)
      exact congrArg pure (corrSomeOutE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB q (.fst (.var (.succ (.succ .zero))))
        (.snd (.var (.succ (.succ .zero)))) (.var .zero) ρ2 P fig8st hq rfl hBound hExtra)

theorem simFig8StepCorrC_run (idA idB : IdentityKey) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (s_raw : (simFullT ℓ Pt).denote)
    (hBound : SimCStateBounded q (simFullDec s_raw))
    (hExtra : SanSnapExtra C K (simFullDec s_raw)) :
    (Prod.map id simFullDec <$>
      ((handlerImpl (C := e2eSessionCodec ℓ Pt)
        (simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q)
        (.inr (.inr P))).run s_raw)) =
    ((simFig8OracleSan (paramsV1 C K idA idB) Dh encPt encT decT lam qep
      (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q)
      (.inr (.inr P))).run (simFullDec s_raw)) := by
  dsimp only [handlerImpl, StateT.run, StateT.mk, id_eq, e2eSessionCodec, smQenc, simFig8StepCorrC]
  have hmap : ∀ {ι : Type} {T : OracleSpec ι} {α β γ δ : Type}
      (m : OracleComp T (α × β)) (f : α → γ) (g : β → δ),
      (Prod.map id g <$> (m >>= fun p => pure (f p.1, p.2))) = (Prod.map f g <$> m) := by
    intros; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq]
  change (Prod.map id simFullDec <$> ((simFig8StepCorrBody idA idB q
      (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)).eval _ >>= _)) = _
  rw [hmap]
  exact simFig8StepCorrBody_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) idA idB qep q (.var (.succ (.succ (.succ (.succ .zero)))))
    (.var .zero) _ P hℓ (by cases P <;> rfl) hBound hExtra

end StepCorr

end Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
