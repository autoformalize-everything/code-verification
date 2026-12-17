/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SpqrDesc
public import Computational.Proofs.ReductionDsl.Ratchet.LibsignalSimDF -- proof-setup: allow-public-import

/-!
# Atomic Step Program for `SimDeliverForge`

Packages the single-query atomic step computation matching `simDeliverForgeOracleSanQ`.-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStep

open OracleSpec OracleComp
open _root_.ReductionDsl (Ops Ty Expr Comp Env handlerImpl bits atomicSig atomicSessionOps
  fig8SmIfaceDF e2eSessionCodec GhostStT PlainT BV512 B smQT smRT smQenc smRdec
  recvResultT recvResultDec smRrDec partyToBool fig8CtT fig8CtOfV)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.SM (partyEnc)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C SimCStateBounded deliverForgeSemHook)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget)
open _root_.CryptoVerification.E2E (Bytes paramsV1)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore (semHandleHookDedupS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling (SanSnapExtra)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simFullT simFullDec)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSortDescBits atomicTyDescBits varIdx atomicSessionOpDescBits
   atomicExprDescBits atomicCompDescBits)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (wk1Comp wk1Comp_queries wk1Comp_cost wk1Comp_eval)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SpqrDesc (wk1Comp_descBits_eq)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfRecvOutDec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
  (dfRecvHookC dfRecvHookC_queries dfRecvHookC_cost dfRecvHookC_descBits_le dfRecvHookC_eval)

section

@[expose, reducible] def dfStepT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (simFullT ℓ Pt) (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))

@[expose, reducible] def dfStepDec {ℓ : ℕ} {Pt : Type} (v : (dfStepT ℓ Pt).denote) :
    LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt) :=
  (simFullDec v.1, v.2.map fig8CtOfV)

/-- Specification record for the single-query `SimDeliverForge` step computation matching
`simDeliverForgeOracleSanQ`. -/
structure SimDeliverForgeRawStepSpec (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) where
  step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt)
    [dfStepT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
    (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (dfStepT ℓ Pt))
  hstep_q : step.queries (fun _ => 1) (fun _ => 0) ≤ 1
  hstep_c : ℓ < 10 ^ 6 →
    step.cost ≤ 199000000 + 100000000 * q + 4096 * bits (qep + 1)
  hstep_d : ℓ < 10 ^ 6 →
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) step ≤
      2 ^ 21 + 2 ^ 13 * bits (ratchetCostBudget q (qep + 1) + (qep + 1))
  hstep : ℓ < 10 ^ 6 → ∀ t (s_raw : (dfStepT ℓ Pt).denote),
    SimCStateBounded q (dfStepDec s_raw).1 →
    (dfStepDec s_raw).2.length ≤ q →
    SanSnapExtra C K (dfStepDec s_raw).1 →
    (Prod.map id dfStepDec <$>
      ((handlerImpl (C := e2eSessionCodec ℓ Pt) step (.inr t)).run s_raw)) =
    semHandleHookDedupS (paramsV1 C K idA idB) Dh encPt encT decT lam
      (50000 * q) (25001 * q + 25000) (25000 * q)
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ))
      qep (2 ^ 32) t (dfStepDec s_raw).1 (dfStepDec s_raw).2

private abbrev dfSendArgT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512)))

private abbrev dfRecvArgT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool (.prod (B 32) .bool)

private abbrev dfClassT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum (dfSendArgT ℓ Pt) (.sum (dfRecvArgT ℓ Pt) .bool)

private def classifySmQE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} (qE : Expr O Γ (smQT (ℓ := ℓ) (Pt := Pt))) :
    Expr O Γ (dfClassT ℓ Pt) :=
  .caseSum qE
    (.inl (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair .none (.snd (.snd .v0))))))
    (.caseSum .v0
      (.inl (.pair (.fst .v0) (.pair (.fst (.snd .v0))
        (.pair (.some (.fst (.snd (.snd .v0)))) (.snd (.snd (.snd .v0)))))))
      (.caseSum .v0
        (.inr (.inl (.pair (.fst .v0) (.pair (.snd .v0) (.bool true)))))
        (.caseSum .v0
          (.inr (.inl (.pair (.fst .v0) (.pair (.snd .v0) (.bool false)))))
          (.inr (.inr .v0)))))

private def dfStepC {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt)
      [dfStepT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (dfStepT ℓ Pt)) :=
  let sc := simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q
  .caseSum (classifySmQE (.var (.succ .zero)))
    (sc.sendC .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))
    (.caseSum .v0
      (.bind (.bind (.ret (.pair (.var (.succ (.succ .zero))) .v0))
          (wk1Comp (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q)))
        (.ret (.pair (.pair .none (.pair (.fst .v0) .none)) (.snd .v0))))
      (sc.corrC (.var (.succ (.succ .zero))) .v0))

private theorem dfStepC_queries {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    (dfStepC ℓ C K idA idB Dh encPt encT decT lam qep q).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  have hs := (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hsend_q
    (Γ := [dfSendArgT ℓ Pt, dfStepT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
    .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
  have hr : (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 :=
    dfRecvHookC_queries (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q
  have hc := (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hcorr_q
    (Γ := [.bool, .sum (dfRecvArgT ℓ Pt) .bool, dfStepT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
    (.var (.succ (.succ .zero))) .v0
  simp only [dfStepC, Comp.queries, wk1Comp_queries] at hs hr hc ⊢; omega

private theorem dfStepC_cost {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    (dfStepC ℓ C K idA idB Dh encPt encT decT lam qep q).cost ≤
      199000000 + 100000000 * q + 4096 * bits (qep + 1) := by
  have hs := (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hsend_c hℓ
    (Γ := [dfSendArgT ℓ Pt, dfStepT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
    .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
  have hr : (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q).cost ≤
      185000000 + 40000000 * q + 512 * bits (qep + 1) :=
    dfRecvHookC_cost (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q hℓ
  have hc := (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hcorr_c hℓ
    (Γ := [.bool, .sum (dfRecvArgT ℓ Pt) .bool, dfStepT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
    (.var (.succ (.succ .zero))) .v0
  simp only [dfStepC, classifySmQE, Comp.cost, Expr.cost, Expr.v0, Expr.v1, wk1Comp_cost] at hs hc ⊢
  omega

private theorem dfStepC_descBits_le {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
      (dfStepC ℓ C K idA idB Dh encPt encT decT lam qep q) ≤
      2 ^ 21 + 2 ^ 13 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) := by
  have hs := (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hsend_d hℓ
    (Γ := [dfSendArgT ℓ Pt, dfStepT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
    .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
  have hr : atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
      (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) ≤
      (2 ^ 20 + 2 ^ 18) + (2 ^ 12 + 2 ^ 10) * bits (ratchetCostBudget q (qep + 1) + (qep + 1)) :=
    dfRecvHookC_descBits_le (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q hℓ
  have hc := (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hcorr_d hℓ
    (Γ := [.bool, .sum (dfRecvArgT ℓ Pt) .bool, dfStepT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
    (.var (.succ (.succ .zero))) .v0
  have h0 : bits 0 = 1 := by decide
  have h1 : bits 1 = 1 := by decide
  have h2 : bits 2 = 2 := by decide
  have hp32 : bits (32 : ℕ+) = 6 := by decide
  simp only [dfStepC, classifySmQE, dfClassT, dfSendArgT, dfRecvArgT, PlainT, BV512, B, GhostStT,
    recvResultT, atomicCompDescBits, atomicExprDescBits, atomicTyDescBits, atomicSortDescBits,
    Expr.v0, Expr.v1, varIdx, Nat.reduceAdd, h0, h1, h2, hp32, wk1Comp_descBits_eq] at hs hr hc ⊢
  omega

private theorem dfStepC_eval {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (t : (CryptoGames.SM.spec (CryptoGames.LibsignalSession.GhostState Bytes)
      (Plain ℓ) (BitVec 512) Bytes).Domain)
    (s_raw : (dfStepT ℓ Pt).denote)
    (hbnd : SimCStateBounded q (dfStepDec s_raw).1)
    (hex : (dfStepDec s_raw).2.length ≤ q) (hextra : SanSnapExtra C K (dfStepDec s_raw).1) :
    (Prod.map id dfStepDec <$>
      ((handlerImpl (C := e2eSessionCodec ℓ Pt)
        (dfStepC ℓ C K idA idB Dh encPt encT decT lam qep q) (.inr t)).run s_raw)) =
    semHandleHookDedupS (paramsV1 C K idA idB) Dh encPt encT decT lam
      (50000 * q) (25001 * q + 25000) (25000 * q)
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ))
      qep (2 ^ 32) t (dfStepDec s_raw).1 (dfStepDec s_raw).2 := by
  let Γs : List (Ty (atomicSig ℓ Pt)) := [dfSendArgT ℓ Pt, dfStepT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  let Γc : List (Ty (atomicSig ℓ Pt)) :=
    [.bool, .sum (dfRecvArgT ℓ Pt) .bool, dfStepT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  have hp : ∀ Q : Party, partyToBool Q = partyEnc Q := fun Q => by cases Q <;> rfl
  have hfunRecv : (fun (out : (SimDeliverForgeStepRecvFwdCost.dfRecvOutT ℓ Pt).denote) =>
      (Option.map recvResultDec out.1, dfStepDec out.2)) = dfRecvOutDec := by
    funext ⟨x, st⟩; rcases x with _ | v
    · rfl
    · exact Prod.ext (congrArg some (by rcases v with ⟨⟩ | ⟨t, i, _ | m⟩ <;> rfl)) rfl
  rcases t with (((⟨Q, m, r⟩ | ⟨Q, m0, m1, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q
  · simp only [StateT.run, StateT.mk, handlerImpl, e2eSessionCodec, smQenc, dfStepC, classifySmQE,
      Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get, bind_pure_comp, Functor.map_map, smRdec,
      semHandleHookDedupS]
    exact (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hsend_eval hℓ
      (Γ := Γs) .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
      (.cons (partyToBool Q, (m, (none, r)))
        (.cons s_raw (.cons (t := smQT (ℓ := ℓ) (Pt := Pt)) (.inl (partyToBool Q, (m, r))) .nil)))
      Q (hp Q) hbnd hextra
  · simp only [StateT.run, StateT.mk, handlerImpl, e2eSessionCodec, smQenc, dfStepC, classifySmQE,
      Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get, bind_pure_comp, Functor.map_map, smRdec,
      semHandleHookDedupS]
    exact (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hsend_eval hℓ
      (Γ := Γs) .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))
      (.cons (partyToBool Q, (m0, (some m1, r)))
        (.cons s_raw (.cons (t := smQT (ℓ := ℓ) (Pt := Pt)) (.inr (.inl (partyToBool Q, (m0, (m1, r))))) .nil)))
      Q (hp Q) hbnd hextra
  · simp only [StateT.run, StateT.mk, handlerImpl, e2eSessionCodec, smQenc, dfStepC, classifySmQE,
      Comp.eval, Expr.eval, Expr.v0, Env.get, pure_bind, wk1Comp_eval, bind_pure_comp,
      Functor.map_map, smRdec, hp]
    change (fun (out : (SimDeliverForgeStepRecvFwdCost.dfRecvOutT ℓ Pt).denote) =>
      (Option.map recvResultDec out.1, dfStepDec out.2)) <$> _ = _
    rw [hfunRecv, dfRecvHookC_eval C K idA idB Dh encPt encT decT lam qep q hℓ s_raw Q w true hbnd hex hextra]
    simp [semHandleHookDedupS, deliverForgeSemHook]
  · simp only [StateT.run, StateT.mk, handlerImpl, e2eSessionCodec, smQenc, dfStepC, classifySmQE,
      Comp.eval, Expr.eval, Expr.v0, Env.get, pure_bind, wk1Comp_eval, bind_pure_comp,
      Functor.map_map, smRdec, hp, semHandleHookDedupS]
    change (fun (out : (SimDeliverForgeStepRecvFwdCost.dfRecvOutT ℓ Pt).denote) =>
      (Option.map recvResultDec out.1, dfStepDec out.2)) <$> _ = _
    rw [hfunRecv]; exact dfRecvHookC_eval C K idA idB Dh encPt encT decT lam qep q hℓ s_raw Q w false hbnd hex hextra
  · simp only [StateT.run, StateT.mk, handlerImpl, e2eSessionCodec, smQenc, dfStepC, classifySmQE,
      Comp.eval, Expr.eval, Expr.v0, Env.get, bind_pure_comp, Functor.map_map, smRdec,
      semHandleHookDedupS]
    change (fun (r : ((smRT (ℓ := ℓ) (Pt := Pt) GhostStT).prod (dfStepT ℓ Pt)).denote) =>
      (Option.map id r.1.2.2, dfStepDec r.2)) <$> _ = _
    rw [show (fun (r : ((smRT (ℓ := ℓ) (Pt := Pt) GhostStT).prod (dfStepT ℓ Pt)).denote) =>
      (Option.map id r.1.2.2, dfStepDec r.2)) = Prod.map (fun r => r.2.2) dfStepDec by
      funext r; simp [Prod.map]]
    exact (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hcorr_eval hℓ
      (Γ := Γc) (.var (.succ (.succ .zero))) .v0
      (.cons (partyToBool Q) (.cons (t := .sum (dfRecvArgT ℓ Pt) .bool) (.inr (partyToBool Q))
        (.cons s_raw (.cons (t := smQT (ℓ := ℓ) (Pt := Pt)) (.inr (.inr (.inr (.inr (partyToBool Q))))) .nil))))
      Q (hp Q) hbnd hextra

@[nospecialize] def simDeliverForgeRawStepSpec
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    SimDeliverForgeRawStepSpec Pt ℓ C K idA idB Dh encPt encT decT lam qep q where
  step := dfStepC ℓ C K idA idB Dh encPt encT decT lam qep q
  hstep_q := dfStepC_queries ℓ C K idA idB Dh encPt encT decT lam qep q
  hstep_c := dfStepC_cost ℓ C K idA idB Dh encPt encT decT lam qep q
  hstep_d := dfStepC_descBits_le ℓ C K idA idB Dh encPt encT decT lam qep q
  hstep := dfStepC_eval ℓ C K idA idB Dh encPt encT decT lam qep q

end

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStep
