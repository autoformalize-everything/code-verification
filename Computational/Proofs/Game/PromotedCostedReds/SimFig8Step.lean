/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewSkip
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Concrete Atomic Step Program for `simFig8`

Packages the single-query atomic step computation matching `simFig8OracleSan`
at `(L, B, T, Kc, Bsk) = (q, 2 ^ 32 + q + 2, 50000 * q, 25001 * q + 25000, 25000 * q)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8Step

open _root_.ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp handlerImpl bits bits_mono
  atomicSig atomicSessionOps fig8SmIface e2eSessionCodec GhostStT smQT smRT smQenc smRdec
  B partyToBool recvResultDec)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.Ratchet.LibsignalSim (SimCStateBounded)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open CryptoVerification.E2E (Bytes paramsV1)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore (semRecvHookS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle (simFig8OracleSan)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling (SanSnapExtra)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (simFullEnc_simFullDec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (simFullT simFullEnc simFullDec fig8IdSemHook)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSessionOpDescBits atomicCompDescBits bits_two_mul_add_two_le_ratchetCostBudget)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (simFig8SendStepSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
  (simFig8StepCorrC simFig8StepCorrC_queries simFig8StepCorrC_cost
   simFig8StepCorrC_descBits_le simFig8StepCorrC_run)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame
  (semRecvSameBranch simFig8FwdHookSpec simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost
  (recvOutT recvHookInpT wkTop1Comp callSub1C callSub1C_descBits_eq recvHookOfBranchesC
   recvHookOfBranchesC_queries recvHookOfBranchesC_cost recvHookOfBranchesC_descBits_le)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewSkip (callSub1C_eval)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew
  (simFig8RecvNewSpec_of_fwd recvHookOfBranchesC_eval
   simFig8OracleSan_deliver_eq simFig8OracleSan_inject_eq)

section

def extractRecvOptE {ℓ : ℕ} {Pt : Type} {O' : Ops (atomicSig ℓ Pt)} :
    Expr O' [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.opt (.prod .bool (.prod (B 32) .bool))) :=
  .caseSum (.var (.succ .zero)) .none
    (.caseSum .v0 .none
      (.caseSum .v0
        (.some (.pair (.fst .v0) (.pair (.snd .v0) (.bool true))))
        (.caseSum .v0
          (.some (.pair (.fst .v0) (.pair (.snd .v0) (.bool false))))
          .none)))

def isSendOrChallE {ℓ : ℕ} {Pt : Type} {O' : Ops (atomicSig ℓ Pt)} :
    Expr O' [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] .bool :=
  .caseSum (.var (.succ .zero)) (.bool true) (.caseSum .v0 (.bool true) (.bool false))

def stepDispatchC {ℓ : ℕ} {Pt : Type}
    {O' : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (cSend cCorr : Comp O' I' [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (cRecv : Comp O' I' [recvHookInpT ℓ Pt] (recvOutT ℓ Pt)) :
    Comp O' I' [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)) :=
  .caseOpt (extractRecvOptE (ℓ := ℓ) (Pt := Pt))
    (.ite (isSendOrChallE (ℓ := ℓ) (Pt := Pt)) cSend cCorr)
    (.bind (callSub1C cRecv (.pair .v1 .v0))
      (.ret (.pair (.pair .none (.pair (.fst .v0) .none)) (.snd .v0))))

private theorem stepDispatchC_queries {ℓ : ℕ} {Pt : Type}
    {O' : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (cSend cCorr : Comp O' I' [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (cRecv : Comp O' I' [recvHookInpT ℓ Pt] (recvOutT ℓ Pt))
    (w : I'.Tag → ℕ) (ws : I'.smp.Samp → ℕ) :
    (stepDispatchC cSend cCorr cRecv).queries w ws ≤
      max (max (cSend.queries w ws) (cCorr.queries w ws)) (cRecv.queries w ws) := by
  simp only [stepDispatchC, callSub1C, wkTop1Comp, Comp.queries, Comp.renameM_queries]; omega

private theorem stepDispatchC_cost {ℓ : ℕ} {Pt : Type}
    {O' : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (cSend cCorr : Comp O' I' [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (cRecv : Comp O' I' [recvHookInpT ℓ Pt] (recvOutT ℓ Pt)) :
    (stepDispatchC cSend cCorr cRecv).cost ≤ max (max cSend.cost cCorr.cost) cRecv.cost + 50 := by
  simp only [stepDispatchC, extractRecvOptE, isSendOrChallE, callSub1C, wkTop1Comp,
    Comp.cost, Comp.renameM_cost, Expr.cost, Expr.v0, Expr.v1]; omega

private theorem stepDispatchC_descBits_le {ℓ : ℕ} {Pt : Type}
    {O' : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (opB : O'.Op → ℕ) (sB : I'.smp.Samp → ℕ) (qB : I'.Tag → ℕ)
    (cSend cCorr : Comp O' I' [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)))
    (cRecv : Comp O' I' [recvHookInpT ℓ Pt] (recvOutT ℓ Pt)) :
    atomicCompDescBits opB sB qB (stepDispatchC cSend cCorr cRecv) ≤
      atomicCompDescBits opB sB qB cSend + atomicCompDescBits opB sB qB cCorr +
      atomicCompDescBits opB sB qB cRecv + 500 := by
  rdsl_ub! using [callSub1C_descBits_eq]

private theorem stepDispatchC_run_recv {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O' : Ops (atomicSig ℓ Pt)}
    (cRecv : Comp O' (fig8SmIface ℓ Pt) [recvHookInpT ℓ Pt] (recvOutT ℓ Pt))
    (P : Party) (w : Bytes) (isDel : Bool) (s_raw : (simFullT ℓ Pt).denote)
    (qEnc : (smQT (ℓ := ℓ) (Pt := Pt)).denote) :
    (Prod.map id simFullDec <$>
      (((callSub1C cRecv (.pair .v1 .v0)).bind
        (.ret (t := .prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt))
          (.pair (.pair .none (.pair (.fst .v0) .none)) (.snd .v0)))).eval
          (.cons (partyToBool P, (w, isDel)) (.cons s_raw (.cons qEnc .nil))) >>=
        fun p => pure (p.1.2.1.map recvResultDec, p.2))) =
    (Prod.map (Option.map recvResultDec) simFullDec <$>
      cRecv.eval (.cons (s_raw, (partyToBool P, (w, isDel))) .nil)) := by
  rw [Comp.eval, callSub1C_eval]
  simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v1, Env.get,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq]

/-- Specification record for the concrete single-query `SimFig8` step `Comp` matching
`simFig8OracleSan` at `(L, B, T, Kc, Bsk) = (q, 2 ^ 32 + q + 2, 50000 * q, 25001 * q + 25000, 25000 * q)`. -/
structure SimFig8RawStepSpec (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) where
  step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
    [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
    (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt))
  hstep_q : step.queries (fun _ => 1) (fun _ => 0) ≤ 1
  hstep_c : ℓ < 10 ^ 6 → step.cost ≤ 199000000 + 100000000 * q + 4096 * bits (qep + 1)
  hstep_d : ℓ < 10 ^ 6 →
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) step ≤
      2 ^ 21 + 2 ^ 13 * bits (ratchetCostBudget q (qep + 1) + (qep + 1))
  hstep : ℓ < 10 ^ 6 → ∀ t (s_raw : (simFullT ℓ Pt).denote),
    SimCStateBounded q (simFullDec s_raw) → SanSnapExtra C K (simFullDec s_raw) →
    (Prod.map id simFullDec <$>
      ((handlerImpl (C := e2eSessionCodec ℓ Pt) step (.inr t)).run s_raw)) =
    ((simFig8OracleSan (paramsV1 C K idA idB) Dh encPt encT decT lam qep
      (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) (25000 * q)
      (.inr t)).run (simFullDec s_raw))

private theorem nat_step_cost_combine {a b c d e f ℓ q bq : ℕ}
    (h1 : a ≤ max (max b c) d + 50)
    (h2 : b ≤ 60000000 + 30000000 * q + 1024 * bq)
    (h3 : c ≤ 2000100 + 25100000 * q)
    (h4 : d ≤ max e f + 2 * (ℓ / 32) + 500 * q + 131220000)
    (h5 : e ≤ 24010005 + 20000000 * q + 128 * bq)
    (h6 : f ≤ 25000005 + 20000000 * q + 128 * bq)
    (hℓ : ℓ < 10 ^ 6) :
    a ≤ 199000000 + 100000000 * q + 4096 * bq := by
  omega

private theorem nat_step_queries_combine {a b c d e f : ℕ}
    (h1 : a ≤ max (max b c) d) (h2 : b ≤ 1) (h3 : c ≤ 1)
    (h4 : d = max e f) (h5 : e ≤ 1) (h6 : f ≤ 1) : a ≤ 1 := by
  omega

@[nospecialize] def simFig8RawStepSpec {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    SimFig8RawStepSpec Pt ℓ C K idA idB Dh encPt encT decT lam qep q :=
  let sendSpec := simFig8SendStepSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
    idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
  let cSend := sendSpec.step
  let cCorr := simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q
  let cRecv := recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q sameSpec.comp newSpec.comp
  { step := stepDispatchC cSend cCorr cRecv
    hstep_q :=
      nat_step_queries_combine
        (stepDispatchC_queries cSend cCorr cRecv (fun _ => 1) (fun _ => 0))
        sendSpec.hstep_q
        (simFig8StepCorrC_queries (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q)
        (recvHookOfBranchesC_queries C K Dh encPt encT decT lam idA idB q
          sameSpec.comp newSpec.comp (fun _ => 1) (fun _ => 0))
        newSpec.hq sameSpec.hq
    hstep_c := fun hℓ =>
      nat_step_cost_combine
        (stepDispatchC_cost cSend cCorr cRecv)
        (sendSpec.hstep_c hℓ)
        (simFig8StepCorrC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q hℓ)
        (recvHookOfBranchesC_cost C K Dh encPt encT decT lam idA idB q sameSpec.comp newSpec.comp)
        (newSpec.hcost hℓ) (sameSpec.hcost hℓ) hℓ
    hstep_d := fun hℓ => by
      have h1 := stepDispatchC_descBits_le atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) cSend cCorr cRecv
      have h2 := sendSpec.hstep_d hℓ
      have h3 := simFig8StepCorrC_descBits_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q hℓ
      have h4 := recvHookOfBranchesC_descBits_le C K Dh encPt encT decT lam idA idB q
        sameSpec.comp newSpec.comp (fun _ => 8) (fun _ => 8)
      have h5 := newSpec.hdesc hℓ; have h6 := sameSpec.hdesc hℓ
      have := bits_two_mul_add_two_le_ratchetCostBudget q (qep + 1)
      have : bits q ≤ bits (2 * q + 2) := bits_mono (by omega)
      have : bits (q + 1) ≤ bits (2 * q + 2) := bits_mono (by omega)
      generalize (stepDispatchC cSend cCorr cRecv) = _s at h1 ⊢
      dsimp only [cSend, cCorr, cRecv] at h1 h4
      generalize atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) _s = da at h1 ⊢
      generalize atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) sendSpec.step = db at h1 h2
      generalize atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) (simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q) = dc at h1 h3
      generalize atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) (recvHookOfBranchesC C K Dh encPt encT decT lam idA idB q sameSpec.comp newSpec.comp) = dd at h1 h4
      generalize atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) sameSpec.comp = de at h4 h6
      generalize atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) newSpec.comp = df at h4 h5
      omega
    hstep := by
      intro hℓ t s_raw hbnd hextra
      have hrecv : ∀ (Q : Party) (w : Bytes) (isDel : Bool),
          (Prod.map (Option.map recvResultDec) simFullDec <$>
            cRecv.eval (.cons (s_raw, (partyToBool Q, (w, isDel))) .nil)) =
          (Prod.map id Prod.fst <$>
            semRecvHookS (paramsV1 C K idA idB) Dh encPt encT decT lam (50000 * q) (25001 * q + 25000)
              (fig8IdSemHook (PQC := BitVec 512) none) qep (2 ^ 32 + q + 2) (simFullDec s_raw) () Q w isDel) := by
        intro Q w isDel
        conv_lhs => rw [(simFullEnc_simFullDec s_raw).symm]
        exact recvHookOfBranchesC_eval C K Dh encPt encT decT lam idA idB
          q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) sameSpec.comp newSpec.comp
          (fun sC₀ Q₀ w₀ isDel₀ pq'₀ i₀ pk₀ T?₀ lct₀ honestC₀ ci₀ hb₀ hs₀ => by
            rw [sameSpec.heval hℓ sC₀ Q₀ w₀ isDel₀ pq'₀ i₀ pk₀ T?₀ lct₀ honestC₀ ci₀ hb₀ hs₀]
            dsimp only [semRecvSameBranch]; split_ifs
            · simp only [map_pure, Prod.map, id_eq]
            · rfl)
          (newSpec.heval hℓ) (simFullDec s_raw) Q w isDel hbnd hextra
      rcases t with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, w⟩) | ⟨P, w⟩) | P
      · exact sendSpec.hstep_tr hℓ P m r s_raw hbnd hextra
      · exact sendSpec.hstep_ch hℓ P m₀ m₁ r s_raw hbnd hextra
      · exact (stepDispatchC_run_recv cRecv P w true s_raw
          (Sum.inr (Sum.inr (Sum.inl (partyToBool P, w))))).trans
          (by rw [hrecv P w true, ← simFig8OracleSan_deliver_eq])
      · exact (stepDispatchC_run_recv cRecv P w false s_raw
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl (partyToBool P, w)))))).trans
          (by rw [hrecv P w false, ← simFig8OracleSan_inject_eq])
      · exact simFig8StepCorrC_run idA idB qep q hℓ P s_raw hbnd hextra }

end

end Computational.Proofs.Game.PromotedCostedReds.SimFig8Step
