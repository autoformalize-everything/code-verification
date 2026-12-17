/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst2

/-!
# HNDL 2-Stage Prefix Reduction DSL Definitions (`HndlPrefixDslDefs`)

Constructs the HNDL clamped finish subprogram (`finishPrefixHndlClampedC`,
`finishPrefixHndlHaltedClampedC`), raw reduction (`hndlPrefixRedRaw`), and lifted pure
reduction (`haltedPurePrefixRed2SatHndl`) with post-quantum freshness (`useRo = false`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Iface TwoStageCostedReduction Ty UniformSamplerTag
  atomicE2EOps atomicPureOps atomicSig prefixCtxT)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (BHE2EDrvState e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs)
open Computational.Proofs.Hndl.CompCli.Defs (allTestedSessionsFreshHndl bhHndlShallowFinishPrefix)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (drvPaused drvSt e2eDrvStateEnc e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.FreshnessSim (boolXorE cost_boolXorE cost_drvWonE
  cost_keyIndPartnerE cost_orE drvWonE eval_boolXorE eval_drvWonE eval_keyIndPartnerE
  finishPrefixClampedCost initStillFreshStepCost keyIndPartnerE)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvEnc drvTy finishPrefixHaltedClampedCost
  liftVal_e2eDrvStateEnc_eq)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp lift1Comp_cost lift1Comp_eval)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext eAny eLet e2eInitiatorEntryToVal
  e2eInitiatorEntryTy e2eKeyIndStateToVal e2eKeyIndStateTy e2eRespEntryToVal e2eRespEntryTy
  eval_orE ieFresh iePqHon ieRev ieTested liftP_bind liftP_pure orE reRev reSendHon stListBounded
  stResp stSess stepAIface v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftVal)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2
  prefixLiftIface)

@[local simp] private theorem env_get_zero {S : _root_.ReductionDsl.Sig} {t : Ty S}
    {Γ : List (Ty S)} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

@[local simp] private theorem env_get_succ {S : _root_.ReductionDsl.Sig} {t u : Ty S}
    {Γ : List (Ty S)} (x : t.denote) (ρ : Env Γ) (v : _root_.ReductionDsl.Var Γ u) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

section HndlFinish

variable {ℓ : ℕ} {S : Setup} {Pt : Type}
  {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "E2EExpr" => Expr (e2eOps ℓ P C K decT encT)

private theorem list_all_eq_not_any_not {α : Type} (l : List α) (p : α → Bool) :
    l.all p = !(l.any (fun x => !(p x))) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.all_cons, List.any_cons, ih]

private theorem foldr_ieTested_filter {Γ : List (Ty (e2eSig ℓ))}
    (ρ0 : Env (e2eKeyIndStateTy ℓ S :: Γ))
    (xs : List (SignalPqxdh.KeyIndInitiatorEntry S)) :
    (xs.map (e2eInitiatorEntryToVal (ℓ := ℓ))).foldr
      (fun x (acc : (Ty.list (e2eInitiatorEntryTy ℓ S)).denote) =>
        if (ieTested (O := e2eOps ℓ P C K decT encT) Expr.v0).eval
            (Env.cons (t := e2eInitiatorEntryTy ℓ S) x
              (Env.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc ρ0)) = true then
          (Expr.v0 (O := e2eOps ℓ P C K decT encT)).eval
              (Env.cons (t := e2eInitiatorEntryTy ℓ S) x
                (Env.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc ρ0)) ::
            (Expr.v1 (O := e2eOps ℓ P C K decT encT)).eval
              (Env.cons (t := e2eInitiatorEntryTy ℓ S) x
                (Env.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc ρ0))
        else (Expr.v1 (O := e2eOps ℓ P C K decT encT)).eval
            (Env.cons (t := e2eInitiatorEntryTy ℓ S) x
              (Env.cons (t := .list (e2eInitiatorEntryTy ℓ S)) acc ρ0)))
      ([] : (Ty.list (e2eInitiatorEntryTy ℓ S)).denote) =
    (xs.filter (·.tested)).map (e2eInitiatorEntryToVal (ℓ := ℓ)) := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.foldr_cons, List.filter_cons]
    change (if _ = true then _ else _) = _
    rw [ih]
    cases h : s.tested <;> simp [ieTested, e2eInitiatorEntryToVal, Expr.eval, Expr.v0, Expr.v1, h]

private theorem filter_tested_any_not_eq {α : Type} (t Q : α → Bool) :
    ∀ xs : List α,
      (xs.filter t).any (fun s => !(Q s)) = xs.any (fun s => !(!(t s) || Q s))
  | [] => rfl
  | s :: rest => by
    simp only [List.filter_cons, List.any_cons]
    cases t s <;> simp [filter_tested_any_not_eq t Q rest]

/-- Post-quantum HNDL (`useRo = false`) initiator freshness expression. -/
@[expose] def isKeyIndInitStillFreshHndlE (nResp : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (respE : E2EExpr Γ (.list (e2eRespEntryTy ℓ S)))
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S)) : E2EExpr Γ .bool :=
  eLet (.pair respE sE) fun p =>
    .and (.and (.and (ieFresh (.snd (v p))) (iePqHon (.snd (v p)))) (.not (ieRev (.snd (v p)))))
      (.not (eAny nResp (.fst (v p)) fun r =>
        .not (orE (.not (keyIndPartnerE (.snd (v p)) (v r)))
          (.and (reSendHon (v r)) (.not (reRev (v r)))))))

private theorem eval_isKeyIndInitStillFreshHndlE (nResp : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (respE : E2EExpr Γ (.list (e2eRespEntryTy ℓ S)))
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S)) (ρ : Env Γ)
    {principals : List (ℕ × SignalPqxdh.PrincipalEntry)}
    {spkBundles : List ((ℕ × ℕ) × SignalPqxdh.SpkBundleEntry)}
    {respSessions : List (SignalPqxdh.KeyIndRespEntry S)}
    {s : SignalPqxdh.KeyIndInitiatorEntry S}
    (hr : respE.eval ρ = respSessions.map e2eRespEntryToVal)
    (hs : sE.eval ρ = e2eInitiatorEntryToVal s)
    (hResp : respSessions.length ≤ nResp) :
    (isKeyIndInitStillFreshHndlE nResp respE sE).eval ρ =
      SignalPqxdh.isKeyIndInitStillFresh P false principals spkBundles respSessions s := by
  have hResp' : (respSessions.map (e2eRespEntryToVal (ℓ := ℓ))).length ≤ nResp := by simp [hResp]
  set ρ0 : Env ((Ty.list (e2eRespEntryTy ℓ S)).prod (e2eInitiatorEntryTy ℓ S) :: Γ) :=
    .cons (respSessions.map e2eRespEntryToVal, e2eInitiatorEntryToVal s) ρ with hρ0
  have hFr0 : (ieFresh (O := e2eOps ℓ P C K decT encT) (.snd (.var .zero))).eval ρ0 = s.fresh := rfl
  have hPq0 : (iePqHon (O := e2eOps ℓ P C K decT encT) (.snd (.var .zero))).eval ρ0 = s.pqspkHonest := rfl
  have hRev0 : (ieRev (O := e2eOps ℓ P C K decT encT) (.snd (.var .zero))).eval ρ0 = s.revealed := rfl
  simp only [isKeyIndInitStillFreshHndlE, SignalPqxdh.isKeyIndInitStillFresh,
    SignalPqxdh.keyIndInitCorruptionClause, list_all_eq_not_any_not,
    Bool.false_eq_true, ↓reduceIte, eLet, v, Ext.wk, Expr.eval,
    hr, hs, ← hρ0, hFr0, hPq0, hRev0]
  dsimp only [eAny, Expr.eval]
  simp only [show (ρ0.get .zero).1 = respSessions.map e2eRespEntryToVal from rfl,
    List.take_of_length_le hResp', List.any_map]
  congr 2; apply List.any_congr rfl; intro r
  dsimp only [Function.comp_apply]
  set ρr : Env (e2eRespEntryTy ℓ S :: (Ty.list (e2eRespEntryTy ℓ S)).prod (e2eInitiatorEntryTy ℓ S) :: Γ) :=
    .cons (e2eRespEntryToVal r) ρ0
  have hsh : (reSendHon (O := e2eOps ℓ P C K decT encT) (.var .zero)).eval ρr = r.senderHonest := rfl
  have hrr : (reRev (O := e2eOps ℓ P C K decT encT) (.var .zero)).eval ρr = r.revealed := rfl
  simp only [Expr.eval, eval_orE,
    eval_keyIndPartnerE (C := C) (K := K) (decT := decT) (encT := encT) hP
      (.snd (.var (.succ .zero))) (.var .zero) ρr (s := s) (r := r) rfl rfl,
    hsh, hrr]

private theorem cost_isKeyIndInitStillFreshHndlE (nResp : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (respE : E2EExpr Γ (.list (e2eRespEntryTy ℓ S)))
    (sE : E2EExpr Γ (e2eInitiatorEntryTy ℓ S)) :
    (isKeyIndInitStillFreshHndlE nResp respE sE).cost ≤
      respE.cost + sE.cost + nResp * 6950 + 80 := by
  let Δr := e2eRespEntryTy ℓ S :: (Ty.list (e2eRespEntryTy ℓ S)).prod (e2eInitiatorEntryTy ℓ S) :: Γ
  have hkp := cost_keyIndPartnerE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := Δr) (.snd (.var (.succ .zero))) (.var .zero)
  simp only [Expr.cost, Nat.reduceAdd] at hkp
  unfold isKeyIndInitStillFreshHndlE
  simp only [ieFresh, iePqHon, ieRev, reSendHon, reRev, eLet, eAny, v, Ext.wk,
    Expr.cost, cost_orE, Nat.reduceAdd]
  have hmul := Nat.mul_le_mul_left nResp
    (show (keyIndPartnerE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) (Γ := Δr) (.snd (.var (.succ .zero))) (.var .zero)).cost + 1 + 21 + 4 + 1 + 1 ≤
      6950 by omega)
  omega

/-- Clamped HNDL freshness expression over `stE : e2eKeyIndStateTy`. -/
@[expose] def testedInitSessionsFreshHndlE (nInst nSend nRecv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) : E2EExpr Γ .bool :=
  eLet stE fun st =>
    let testedListE : E2EExpr (e2eKeyIndStateTy ℓ S :: Γ) (.list (e2eInitiatorEntryTy ℓ S)) :=
      .foldrB nSend (stSess (v st)) .nil (.ite (ieTested .v0) (.cons .v0 .v1) .v1)
    .not (eAny nInst testedListE fun s =>
      .not (isKeyIndInitStillFreshHndlE nRecv (stResp (v st)) (v s)))

private theorem eval_testedInitSessionsFreshHndlE (nInst nSend nRecv : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) (ρ : Env Γ)
    {st : SignalPqxdh.KeyIndState S}
    (hst : stE.eval ρ = e2eKeyIndStateToVal st)
    (hTested : (st.sessions.filter (·.tested)).length ≤ nInst)
    (hInit : st.sessions.length ≤ nSend) (hResp : st.respSessions.length ≤ nRecv)
    (hRespUntested : ∀ r ∈ st.respSessions, r.tested = false) :
    (testedInitSessionsFreshHndlE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      nInst nSend nRecv stE).eval ρ =
      allTestedSessionsFreshHndl P st := by
  have hInit' : (st.sessions.map (e2eInitiatorEntryToVal (ℓ := ℓ))).length ≤ nSend := by simp [hInit]
  have hTested' : ((st.sessions.filter (·.tested)).map (e2eInitiatorEntryToVal (ℓ := ℓ))).length ≤ nInst := by
    simp [hTested]
  set ρ0 : Env (e2eKeyIndStateTy ℓ S :: Γ) := .cons (e2eKeyIndStateToVal st) ρ with hρ0
  have hSess0 : (stSess (O := e2eOps ℓ P C K decT encT) (.var .zero)).eval ρ0 =
      st.sessions.map e2eInitiatorEntryToVal := rfl
  simp only [testedInitSessionsFreshHndlE, allTestedSessionsFreshHndl, list_all_eq_not_any_not,
    eLet, v, Ext.wk, Expr.eval, hst, ← hρ0]
  dsimp only [eAny, Expr.eval]
  rw [hSess0, List.take_of_length_le hInit', foldr_ieTested_filter,
    List.take_of_length_le hTested', List.any_map]
  have hanyInit :
      (st.sessions.filter (·.tested)).any ((fun x =>
        !((isKeyIndInitStillFreshHndlE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
            nRecv (stResp (.var (.succ .zero))) (.var .zero)).eval (.cons x ρ0))) ∘
        e2eInitiatorEntryToVal) =
      (st.sessions.filter (·.tested)).any (fun s =>
        !(SignalPqxdh.isKeyIndInitStillFresh P false st.principals st.spkBundles
            st.respSessions s)) := by
    apply List.any_congr rfl; intro s; dsimp only [Function.comp_apply]
    simp only [eval_isKeyIndInitStillFreshHndlE (C := C) (K := K) (decT := decT) (encT := encT)
      nRecv hP (stResp (.var (.succ .zero))) (.var .zero) (.cons (e2eInitiatorEntryToVal s) ρ0)
      (principals := st.principals) (spkBundles := st.spkBundles)
      (respSessions := st.respSessions) (s := s) rfl rfl hResp]
  have hanyResp' :
      st.respSessions.any (fun r =>
        !(!r.tested ||
          SignalPqxdh.isKeyIndRespStillFresh P false st.principals st.spkBundles st.sessions r)) = false := by
    rw [List.any_eq_false]; intro r hr; simp [hRespUntested r hr]
  rw [hanyInit, filter_tested_any_not_eq (fun x : SignalPqxdh.KeyIndInitiatorEntry S => x.tested), hanyResp']
  simp

private theorem cost_testedInitSessionsFreshHndlE (nInst nSend nId nSpk nRecv : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (stE : E2EExpr Γ (e2eKeyIndStateTy ℓ S)) :
    (testedInitSessionsFreshHndlE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      nInst nSend nRecv stE).cost ≤
      stE.cost + 24 * nSend + nInst * initStillFreshStepCost nId nSpk nRecv + 32 := by
  let Δs := e2eInitiatorEntryTy ℓ S :: e2eKeyIndStateTy ℓ S :: Γ
  have hs := cost_isKeyIndInitStillFreshHndlE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := Δs) nRecv (stResp (.var (.succ .zero))) (.var .zero)
  simp only [stResp, Expr.cost, Nat.reduceAdd] at hs
  unfold testedInitSessionsFreshHndlE
  simp only [stSess, stResp, ieTested, eLet, eAny, v, Ext.wk, Expr.v0, Expr.v1,
    Expr.cost, Nat.reduceAdd]
  have hsM := Nat.mul_le_mul_left nInst
    (show (isKeyIndInitStillFreshHndlE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Γ := Δs) nRecv
        (.fst (.snd (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))) (.var .zero)).cost + 1 + 1 ≤
      initStillFreshStepCost nId nSpk nRecv by simp only [initStillFreshStepCost]; omega)
  rw [show max 3 1 = 3 from rfl]
  omega

/-- Clamped end-of-game HNDL freshness check and bit decision `bhHndlShallowFinishPrefix`. -/
@[expose] def finishPrefixHndlClampedC {ι : Type} {T : OracleSpec ι} (I₀ : Iface (e2eSig ℓ) T)
    (qStart nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (b'E flipE : E2EExpr Γ .bool) :
    Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ I₀) Γ .bool :=
  let nSend := min nAdv S.N_send_tot
  let nRecv := min nAdv S.N_recv_tot
  let nInst := min qStart nSend
  .bind (.ret (.pair σE (.pair b'E flipE)))
    (.ite (.not (drvPaused (.fst .v0)))
      (.ret (.bool false))
      (.ite (.not (testedInitSessionsFreshHndlE nInst nSend nRecv (drvSt (.fst .v0))))
        (.bind (.sample (I := stepAIface ℓ I₀) UniformSamplerTag.bool .unit)
          (.ret (boolXorE .v0 (.snd (.snd .v1)))))
        (.ret (boolXorE
          (.ite (drvWonE nInst (.fst .v0) (.bool true)) (.bool true)
            (.ite (drvWonE nInst (.fst .v0) (.bool false)) (.bool false) (.fst (.snd .v0))))
          (.snd (.snd .v0))))))

private theorem eval_finishPrefixHndlClampedC {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (e2eSig ℓ) T) (qStart nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (b'E flipE : E2EExpr Γ .bool) (ρ : Env Γ)
    {σ : BHE2EDrvState S ℓ} (hP : SignalPqxdh.WellFormedPrimitivesδ P)
    (hσ : σE.eval ρ = e2eDrvStateEnc σ)
    (hInsts : σ.insts.length ≤ min qStart (min nAdv S.N_send_tot))
    (hTested : (σ.st.sessions.filter (·.tested)).length ≤ min qStart (min nAdv S.N_send_tot))
    (hInit : σ.st.sessions.length ≤ min nAdv S.N_send_tot)
    (hResp : σ.st.respSessions.length ≤ min nAdv S.N_recv_tot)
    (hRespUntested : ∀ r ∈ σ.st.respSessions, r.tested = false) :
    (finishPrefixHndlClampedC I₀ qStart nAdv σE b'E flipE).eval ρ =
      (stepAIface ℓ I₀).liftP (bhHndlShallowFinishPrefix P σ (b'E.eval ρ) (flipE.eval ρ)) := by
  set nSend := min nAdv S.N_send_tot
  set nRecv := min nAdv S.N_recv_tot
  set nInst := min qStart nSend
  set ρ0 : Env ((e2eDrvStateTy S ℓ).prod (.prod .bool .bool) :: Γ) :=
    .cons (e2eDrvStateEnc σ, (b'E.eval ρ, flipE.eval ρ)) ρ with hρ0
  have hFresh := eval_testedInitSessionsFreshHndlE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nInst nSend nRecv hP (drvSt (.fst .v0)) ρ0 rfl hTested
    hInit hResp hRespUntested
  have hWonT := eval_drvWonE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nInst (.fst .v0) (.bool true) ρ0 rfl hInsts
  have hWonF := eval_drvWonE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nInst (.fst .v0) (.bool false) ρ0 rfl hInsts
  dsimp only [finishPrefixHndlClampedC, bhHndlShallowFinishPrefix, Comp.eval, Expr.eval, Expr.v0, Expr.v1]
  rw [hσ]
  change (pure (e2eDrvStateEnc σ, (b'E.eval ρ, flipE.eval ρ)) >>= _) = _
  rw [pure_bind]
  change (if !σ.paused = true then _ else _) = _
  cases σ.paused
  · simp [stepAIface, liftP_pure]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if (!(testedInitSessionsFreshHndlE nInst nSend nRecv (drvSt (.fst .v0))).eval ρ0) = true then
        _ else _) = _
    rw [hFresh]
    cases allTestedSessionsFreshHndl P σ.st
    · simp only [Bool.not_false, ↓reduceIte, liftP_bind]
      congr 1; funext coin
      simp only [eval_boolXorE, Expr.eval, env_get_zero, env_get_succ, liftP_pure]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, eval_boolXorE, Expr.eval, liftP_pure]
      dsimp only [Expr.v0] at hWonT hWonF; rw [← hρ0, hWonT, hWonF]; rfl

private theorem cost_finishPrefixHndlClampedC {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (e2eSig ℓ) T) (qStart nAdv : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : E2EExpr Γ (e2eDrvStateTy S ℓ)) (b'E flipE : E2EExpr Γ .bool) :
    (finishPrefixHndlClampedC I₀ qStart nAdv σE b'E flipE).cost ≤
      σE.cost + b'E.cost + flipE.cost + finishPrefixClampedCost S qStart nAdv := by
  let Δ0 := (e2eDrvStateTy S ℓ).prod (.prod .bool .bool) :: Γ
  have hf := cost_testedInitSessionsFreshHndlE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (min qStart (min nAdv S.N_send_tot)) (min nAdv S.N_send_tot)
    (min nAdv S.N_id) (min nAdv S.N_spk_tot) (min nAdv S.N_recv_tot) (Γ := Δ0) (drvSt (.fst .v0))
  have hwT := cost_drvWonE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (min qStart (min nAdv S.N_send_tot)) (Γ := Δ0) (.fst .v0) (.bool true)
  have hwF := cost_drvWonE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (min qStart (min nAdv S.N_send_tot)) (Γ := Δ0) (.fst .v0) (.bool false)
  simp only [drvSt, Expr.v0, Expr.cost, Nat.reduceAdd] at hf hwT hwF
  unfold finishPrefixHndlClampedC finishPrefixClampedCost
  dsimp only
  simp only [drvPaused, drvSt, cost_boolXorE, Expr.v0, Expr.v1, Comp.cost, Expr.cost, Nat.reduceAdd]
  omega

/-- Atomic-signature HNDL clamped finish subprogram matching `finishPrefixHaltedClampedC`. -/
@[expose] def finishPrefixHndlHaltedClampedC (b : QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (bOutE flipE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool) :
    Comp (atomicE2EOps ℓ P C K decT encT) (ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ .bool :=
  lift1Comp (a := .prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)) (b := .bool)
    (.pair σE (.pair bOutE flipE))
    (finishPrefixHndlClampedC (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
      qStart b.q_total (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))

theorem finishPrefixHndlHaltedClampedC_cost (b : QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (bOutE flipE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool) :
    (finishPrefixHndlHaltedClampedC b qStart σE bOutE flipE).cost ≤
      σE.cost + bOutE.cost + flipE.cost + finishPrefixHaltedClampedCost S b qStart := by
  have hb := cost_finishPrefixHndlClampedC (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
    qStart b.q_total (Γ := [.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)])
    (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
  simp only [finishPrefixHndlHaltedClampedC, finishPrefixHaltedClampedCost,
    lift1Comp_cost, Expr.cost, Expr.v0] at hb ⊢
  omega

theorem finishPrefixHndlHaltedClampedC_eval (b : QueryBudget) (qStart : ℕ)
    (hP : SignalPqxdh.WellFormedPrimitivesδ P) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (bOutE flipE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool)
    (ρ : Env Γ) (σ : BHE2EDrvState S ℓ) (hσ : σE.eval ρ = drvEnc σ)
    (hInsts : σ.insts.length ≤ min qStart (min b.q_total S.N_send_tot))
    (hTested : (σ.st.sessions.filter (·.tested)).length ≤ min qStart (min b.q_total S.N_send_tot))
    (hRespUntested : ∀ r ∈ σ.st.respSessions, r.tested = false)
    (hst : stListBounded S b.q_total σ.st) :
    (finishPrefixHndlHaltedClampedC b qStart σE bOutE flipE).eval ρ =
      (ReductionDsl.e2eSessionTargetIface ℓ Pt).liftP
        (bhHndlShallowFinishPrefix P σ (bOutE.eval ρ) (flipE.eval ρ)) := by
  have harg : (Expr.pair σE (.pair bOutE flipE)).eval ρ =
      liftVal (Pt := Pt) (t := .prod (e2eDrvStateTy S ℓ) (.prod .bool .bool))
        (e2eDrvStateEnc σ, (bOutE.eval ρ, flipE.eval ρ)) := by
    dsimp only [Expr.eval]; rw [hσ, ← liftVal_e2eDrvStateEnc_eq]; rfl
  rw [finishPrefixHndlHaltedClampedC, lift1Comp_eval _ _ ρ _ harg,
    eval_finishPrefixHndlClampedC _ qStart b.q_total _ _ _ _ hP rfl hInsts hTested
      (Nat.le_min.mpr ⟨hst.sessions_fuel_le, hst.setup.sessions_le⟩)
      (Nat.le_min.mpr ⟨hst.respSessions_fuel_le, hst.setup.respSessions_le⟩) hRespUntested]
  exact id_map _

end HndlFinish

section HndlPrefixRed

/-- Raw `atomicE2EOps` HNDL prefix reduction: identical to `redsHalted.prefixRed k` on
`σ, π, init, handlePre, chDone, resume, handlePost`, with `finish` replaced by
`finishPrefixHndlHaltedClampedC`. -/
@[expose] def hndlPrefixRedRaw {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT)
      (ReductionDsl.e2eSessionTargetIface ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
  let R0 := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k
  { R0 with
    finish := finishPrefixHndlHaltedClampedC (S := S) (ℓ := ℓ) (Pt := Pt)
      (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (onlineClampedBudget b) qStart
      (.fst .v0) .v1 .v2 }

/-- Lifted, pureified, codec-saturated HNDL prefix reduction before `.revealDhSecrets`/`SM.corr`
wrapping (identical to `haltedPurePrefixRed2Sat` on all phases except `finish`). -/
@[expose] def haltedPurePrefixRed2SatHndl {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
  liftPureRed2 MP
    (withCodec2Sat w
      (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
        (hndlPrefixRedRaw S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst k)))

end HndlPrefixRed

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs
