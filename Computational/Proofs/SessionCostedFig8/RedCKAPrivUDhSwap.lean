/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Fig8SchemeBridge -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem12.Stage2Defs -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.SwapCore

/-!
# `dhSchemeFb Dh → dhScheme Dh` Swap for Stage-2 `redCKAPrivU` (`hooksCKAU`)
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open scoped ENNReal
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb)
open Computational.Proofs.SessionCostedFig8.SwapCore (CkaSyncPkg initCKA_optCKASync
  simulateQ_implE_ckaSync_eq vSend_ckaSync_of_step1)
open CryptoGames (CKAScheme FSAEADScheme PRFPRNG Party)
open CryptoGames.CKA (DHFun dhScheme)
open CryptoGames.SM (Record)
open CryptoGames.SM.Construction (CKAUState Header Mode PartyState SchemeAdversary cacheCU
  hooksCKAU initCKA initCKAU liftC redCKAPrivU runCKAU sampleT)
open CryptoGames.SM.Engine (Ctx EState HM VP abortE commitE engRun run_liftH_bind vRecv
  vRecvStep1 vRecv_eq_bind vSend vSendStep1)
open CryptoVerification.LibsignalSession.Fig8SchemeBridge
  (DdhRoleOk CkaStateInv OptPartySync OptCKASync ckaFullImpl
   optPartySync_of_epoch_eq simulateQ_ckaFullImpl_liftProb
   liftC_corrQuery_support liftC_receiveQuery_support liftC_sendFamily_support
   dhSchemeFb_send_of_roleOk dhSchemeFb_receive_of_roleOk
   ckaStateInv_init ckaBranch_dhSchemeFb_eq accept_st_eq)

namespace Computational.Proofs.SessionCostedFig8.RedCKAPrivUDhSwap

local notation "DdhSt" Pt:arg => CryptoGames.CKA.DDH.State (BitVec 256) Pt

section InterpretedCKAUSwap

variable {Pt KR RSt SS RS M E : Type}

private lemma simulateQ_stateTLift_ckau_eq [SampleableType Pt] {K α : Type}
    (cka : CKAScheme (BitVec 256) (DdhSt Pt) (BitVec 256) Pt Pt) (Δ tStar : ℕ)
    (m : CryptoGames.SM.Engine.TComp (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) α)
    (hu : CKAUState Pt Pt K) (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) :
    (simulateQ (ckaFullImpl cka Δ tStar) ((StateT.lift m).run hu)).run sc =
      (fun w => ((w.1.1, hu), w.2)) <$>
        (simulateQ (ckaFullImpl cka Δ tStar) ((liftC m).run hu.1)).run sc := by
  simp only [liftC, StateT.run_lift, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

private lemma liftU_corrQuery_support [Zero Pt] [SampleableType Pt] {K : Type}
    (Dh : DHFun (BitVec 256) Pt) (Δ tStar : ℕ) (P : Party) (hu : CKAUState Pt Pt K)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hsc : CkaStateInv sc)
    {z : (Option (DdhSt Pt) × CKAUState Pt Pt K) × CryptoGames.CKA.GameState (DdhSt Pt) Pt}
    (hz : z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δ tStar)
      ((StateT.lift (CryptoGames.CKA.corrQuery P)).run hu)).run sc)) :
    z.2 = sc ∧ ∀ γ, z.1.1 = some γ → DdhRoleOk P (sc.epoch P) γ := by
  rw [simulateQ_stateTLift_ckau_eq, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact liftC_corrQuery_support Dh Δ tStar P hu.1 sc hsc hw

private lemma liftU_receiveQuery_support [Zero Pt] [SampleableType Pt] {K : Type}
    (Dh : DHFun (BitVec 256) Pt) (Δ tStar : ℕ) (P : Party) (hu : CKAUState Pt Pt K)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hsc : CkaStateInv sc)
    {z : (Option Unit × CKAUState Pt Pt K) × CryptoGames.CKA.GameState (DdhSt Pt) Pt}
    (hz : z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δ tStar)
      ((StateT.lift (CryptoGames.CKA.receiveQuery P)).run hu)).run sc)) :
    CkaStateInv z.2 ∧
    (z.1.1 = none → z.2 = sc) ∧
    (z.1.1 = some () → z.2.epoch P = sc.epoch P + 1 ∧ ∀ Q, Q ≠ P → z.2.epoch Q = sc.epoch Q) := by
  rw [simulateQ_stateTLift_ckau_eq, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact liftC_receiveQuery_support Dh Δ tStar P hu.1 sc hsc hw

private lemma liftU_sendFamily_support [Zero Pt] [SampleableType Pt] {K : Type}
    (Dh : DHFun (BitVec 256) Pt) (Δ tStar tH t : ℕ) (P : Party) (r : Option (BitVec 256))
    (hu : CKAUState Pt Pt K) (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt)
    (hsc : CkaStateInv sc)
    {z : (Option (Pt × Pt) × CKAUState Pt Pt K) × CryptoGames.CKA.GameState (DdhSt Pt) Pt}
    (hz : z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δ tStar)
      ((match r with
        | some c => StateT.lift (CryptoGames.CKA.sendWithAdversaryCoinsQuery P c)
        | none =>
          if t = tH then StateT.lift (CryptoGames.CKA.challQuery P)
          else StateT.lift (CryptoGames.CKA.sendQuery P)).run hu)).run sc)) :
    CkaStateInv z.2 ∧
    (∀ T' Ik, z.1.1 = some (T', Ik) →
      z.2.epoch P = sc.epoch P + 1 ∧ ∀ Q, Q ≠ P → z.2.epoch Q = sc.epoch Q) := by
  have hMap :
      (simulateQ (ckaFullImpl (dhScheme Dh) Δ tStar)
        ((match r with
          | some c => StateT.lift (CryptoGames.CKA.sendWithAdversaryCoinsQuery P c)
          | none =>
            if t = tH then StateT.lift (CryptoGames.CKA.challQuery P)
            else StateT.lift (CryptoGames.CKA.sendQuery P)).run hu)).run sc =
      (fun w => ((w.1.1, hu), w.2)) <$>
        (simulateQ (ckaFullImpl (dhScheme Dh) Δ tStar)
          ((match r with
            | some c => liftC (CryptoGames.CKA.sendWithAdversaryCoinsQuery P c)
            | none =>
              if t = tH then liftC (CryptoGames.CKA.challQuery P)
              else liftC (CryptoGames.CKA.sendQuery P)).run hu.1)).run sc := by
    rcases r with _ | c
    · split_ifs <;> exact simulateQ_stateTLift_ckau_eq _ _ _ _ _ _
    · exact simulateQ_stateTLift_ckau_eq _ _ _ _ _ _
  rw [hMap, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact liftC_sendFamily_support Dh Δ tStar tH t P r hu.1 sc hsc hw

private def startSendContU {K : Type} [SampleableType K]
    (prng : PRFPRNG KR RSt Pt K) (fs : FSAEADScheme K SS RS (Header Pt) M E)
    (Δcka : ℕ) (mo : Mode) (P : Party) (t : ℕ) (σ : RSt) (kOld : Option K) :
    Option (Pt × Pt) →
      HM (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) (CKAUState Pt Pt K)
        (Option (Option (DdhSt Pt) × Pt × RSt × SS))
  | none => pure none
  | some (T', Ik) => do
    cacheCU t (T', Ik)
    let p := prng.up σ Ik
    let (kEpoch, kOpt1) ←
      if t = mo.tStar then do
        let kU ← StateT.lift (sampleT K)
        pure (kU, some kU)
      else pure (p.2, kOld)
    modify fun st => (st.1, kOpt1)
    if mo.tH + Δcka ≤ t then
      match ← StateT.lift (CryptoGames.CKA.corrQuery P) with
      | none => pure none
      | some γ => pure (some (some γ, T', p.1, fs.initSender kEpoch))
    else pure (some (none, T', p.1, fs.initSender kEpoch))

private lemma startSend_hooksCKAU_none_eq [DecidableEq Pt] [Zero Pt] {K : Type} [SampleableType K]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δcka : ℕ) (mo : Mode)
    (ctx : Ctx (Option (DdhSt Pt)) Pt RSt SS RS M E) (P : Party) (t : ℕ) (σ : RSt)
    (r : Option (BitVec 256)) (hu : CKAUState Pt Pt K) :
    ((hooksCKAU (dhScheme Dh) prng fs Δcka mo).startSend ctx P t none σ r).run hu =
      (((match r with
        | some c => StateT.lift (CryptoGames.CKA.sendWithAdversaryCoinsQuery P c)
        | none =>
          if t = mo.tH then StateT.lift (CryptoGames.CKA.challQuery P)
          else StateT.lift (CryptoGames.CKA.sendQuery P)) >>=
        startSendContU prng fs Δcka mo P t σ hu.2).run hu) := by
  dsimp only [hooksCKAU]
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  rcases r with _ | c
  on_goal 1 =>
    by_cases htH : t = mo.tH
    on_goal 1 =>
      have hite : ∀ {α : Type} (x y : α), (if t = mo.tH then x else y) = x :=
        fun _ _ => by simp only [htH, ↓reduceIte]
      rw [hite, hite]
    on_goal 2 =>
      have hite : ∀ {α : Type} (x y : α), (if t = mo.tH then x else y) = y :=
        fun _ _ => by simp only [htH, ↓reduceIte]
      rw [hite, hite]
  all_goals
    simp only [StateT.run_bind]
    congr 1; funext ⟨ans, hu₁⟩; rcases ans with _ | ⟨T', Ik⟩
    · rfl
    · dsimp only [startSendContU]
      by_cases hfin : mo.tH + Δcka ≤ t
      · simp only [hfin, ↓reduceIte]
        by_cases ht : t = mo.tStar
        · simp only [ht, ↓reduceIte, cacheCU, StateT.run_bind, StateT.run_lift,
            StateT.run_modify, bind_assoc, pure_bind]
          exact bind_congr fun _ => bind_congr fun cA => by rcases cA with _ | γ <;> rfl
        · simp only [ht, ↓reduceIte, cacheCU, StateT.run_bind, StateT.run_lift,
            StateT.run_modify, bind_assoc, pure_bind]
          exact bind_congr fun cA => by rcases cA with _ | γ <;> rfl
      · simp only [hfin, ↓reduceIte]

private lemma vSend_ckaUSync_eq [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {K : Type} [SampleableType K] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δcka tStar : ℕ) (mo : Mode)
    (ctx : Ctx (Option (DdhSt Pt)) Pt RSt SS RS M E) (P : Party)
    (s : VP (Option (DdhSt Pt)) Pt RSt SS RS) (m : M)
    (pair : Option (M × M)) (r : Option (BitVec 256)) (hu : CKAUState Pt Pt K)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt)
    (hsc : CkaStateInv sc) (hs : OptPartySync sc P s) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
      ((vSend (hooksCKAU (dhSchemeFb Dh) prng fs Δcka mo) ctx P s m pair r).run hu)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
      ((vSend (hooksCKAU (dhScheme Dh) prng fs Δcka mo) ctx P s m pair r).run hu)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
      ((vSend (hooksCKAU (dhScheme Dh) prng fs Δcka mo) ctx P s m pair r).run hu)).run sc),
      CkaStateInv z.2 ∧
      (∀ st' ct, z.1.1 = some (st', ct) →
        OptPartySync z.2 P st' ∧ ∀ Q, Q ≠ P → z.2.epoch Q = sc.epoch Q) := by
  refine vSend_ckaSync_of_step1 (hk₁ := hooksCKAU (dhSchemeFb Dh) prng fs Δcka mo)
    (hk₂ := hooksCKAU (dhScheme Dh) prng fs Δcka mo) rfl
    (fun _ _ _ ss hdr m' _ => ⟨(fs.send ss hdr m').1, (fs.send ss hdr m').2, rfl⟩) ?_
  unfold vSendStep1
  by_cases hSend : s.id.sendsIn (s.tcur + 1) = true
  · have hPSend : P.sendsIn (s.tcur + 1) = true := hs.1 ▸ hSend
    simp only [hSend, ↓reduceIte]
    have hStart :
        (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
          (((hooksCKAU (dhSchemeFb Dh) prng fs Δcka mo).startSend ctx P (s.tcur + 1) s.γ s.root r).run hu)).run sc =
        (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
          (((hooksCKAU (dhScheme Dh) prng fs Δcka mo).startSend ctx P (s.tcur + 1) s.γ s.root r).run hu)).run sc ∧
        ∀ q ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
          (((hooksCKAU (dhScheme Dh) prng fs Δcka mo).startSend ctx P (s.tcur + 1) s.γ s.root r).run hu)).run sc),
          CkaStateInv q.2 ∧
          (∀ γ' T' σ' ss, q.1.1 = some (γ', T', σ', ss) →
            (match γ' with | some g => DdhRoleOk P (s.tcur + 1) g | none => s.tcur + 1 = q.2.epoch P) ∧
            ∀ Q, Q ≠ P → q.2.epoch Q = sc.epoch Q) := by
      rcases hγ : s.γ with _ | γ
      · refine ⟨rfl, fun w hw => ?_⟩
        rw [startSend_hooksCKAU_none_eq] at hw
        rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
        obtain ⟨⟨⟨ans, hu₁⟩, sc₁⟩, hans, hw⟩ := hw
        have ⟨hsc₁, hep₁⟩ := liftU_sendFamily_support Dh Δcka tStar mo.tH (s.tcur + 1) P r hu sc hsc hans
        have hstcur : s.tcur = sc.epoch P := by have h2 := hs.2; rw [hγ] at h2; exact h2
        rcases ans with _ | ⟨T', Ik⟩
        · simp only [startSendContU, StateT.run_pure, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hw
          subst hw; exact ⟨hsc₁, fun _ _ _ _ hEq => nomatch hEq⟩
        · have ⟨hepP, hepQ⟩ := hep₁ T' Ik rfl
          dsimp only [startSendContU] at hw
          have hw_mid : ∃ (kEpoch : K) (hu₂ : CKAUState Pt Pt K),
              w ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
                ((if mo.tH + Δcka ≤ s.tcur + 1 then
                    StateT.lift (CryptoGames.CKA.corrQuery P) >>= fun corrAns =>
                      match corrAns with
                      | none => pure none
                      | some γ => pure (some (some γ, T', (prng.up s.root Ik).1, fs.initSender kEpoch))
                  else pure (some (none, T', (prng.up s.root Ik).1, fs.initSender kEpoch))).run hu₂)).run sc₁) := by
            by_cases ht : s.tcur + 1 = mo.tStar
            · simp only [ht, ↓reduceIte, cacheCU, StateT.run_bind, StateT.run_lift, StateT.run_modify,
                bind_assoc, pure_bind, simulateQ_bind] at hw
              rw [sampleT, simulateQ_ckaFullImpl_liftProb] at hw
              simp only [bind_assoc, pure_bind, mem_support_bind_iff] at hw
              obtain ⟨kU, _, hw⟩ := hw; exact ⟨kU, _, by rwa [ht]⟩
            · simp only [ht, ↓reduceIte, cacheCU, StateT.run_bind, StateT.run_modify, pure_bind] at hw
              exact ⟨(prng.up s.root Ik).2, _, hw⟩
          obtain ⟨kEpoch, hu₂, hw⟩ := hw_mid
          by_cases hfin : mo.tH + Δcka ≤ s.tcur + 1
          · simp only [hfin, ↓reduceIte] at hw
            rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
            obtain ⟨⟨⟨corrAns, hu₃⟩, sc₂⟩, hcorr, hw⟩ := hw
            have ⟨hsc₂_eq, hRole₂⟩ := liftU_corrQuery_support Dh Δcka tStar P _ sc₁ hsc₁ hcorr
            dsimp only at hsc₂_eq hRole₂; subst hsc₂_eq
            rcases corrAns with _ | γ' <;>
              (simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
               subst hw)
            · exact ⟨hsc₁, fun _ _ _ _ hEq => nomatch hEq⟩
            · exact ⟨hsc₁, fun _ _ _ _ hEq => by
                cases hEq; exact ⟨by rw [hstcur, ← hepP]; exact hRole₂ γ' rfl, hepQ⟩⟩
          · simp only [hfin, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
              Set.mem_singleton_iff] at hw
            subst hw
            exact ⟨hsc₁, fun _ _ _ _ hEq => by cases hEq; dsimp only at hepP ⊢; exact ⟨by omega, hepQ⟩⟩
      · dsimp only [hooksCKAU]
        have hRole : DdhRoleOk P s.tcur γ := by have h2 := hs.2; rw [hγ] at h2; exact h2
        have hCoinsEq : ∀ coins : BitVec 256,
            (dhSchemeFb Dh).send γ coins = (dhScheme Dh).send γ coins ∧
              DdhRoleOk P (s.tcur + 1) ((dhScheme Dh).send γ coins).1 :=
          fun coins => dhSchemeFb_send_of_roleOk Dh hRole hPSend coins
        have hPostCoins : ∀ (coins : BitVec 256) w,
            w ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
              ((do
                let p := (dhScheme Dh).send γ coins
                cacheCU (s.tcur + 1) (p.2.1, p.2.2)
                if s.tcur + 1 = mo.tStar then do
                  let kU ← StateT.lift (sampleT K)
                  modify fun st => (st.1, some kU)
                  pure (some (some p.1, p.2.1, (prng.up s.root p.2.2).1, fs.initSender kU))
                else do
                  modify fun st => (st.1, hu.2)
                  pure (some (some p.1, p.2.1, (prng.up s.root p.2.2).1,
                    fs.initSender (prng.up s.root p.2.2).2))).run hu)).run sc) →
            CkaStateInv w.2 ∧ ∀ γ' T' σ' ss, w.1.1 = some (γ', T', σ', ss) →
              (match γ' with | some g => DdhRoleOk P (s.tcur + 1) g | none => s.tcur + 1 = w.2.epoch P) ∧
              ∀ Q, Q ≠ P → w.2.epoch Q = sc.epoch Q := by
          intro coins w hw
          by_cases ht : s.tcur + 1 = mo.tStar
          · simp only [ht, ↓reduceIte, cacheCU, StateT.run_bind, StateT.run_lift, StateT.run_modify,
              StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure] at hw
            rw [sampleT, simulateQ_ckaFullImpl_liftProb] at hw
            simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
              Set.mem_singleton_iff] at hw
            obtain ⟨_, _, hw⟩ := hw; subst hw
            exact ⟨hsc, fun _ _ _ _ hEq => by cases hEq; exact ⟨(hCoinsEq coins).2, fun _ _ => rfl⟩⟩
          · simp only [ht, ↓reduceIte, cacheCU, StateT.run_bind, StateT.run_modify, StateT.run_pure,
              pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
            subst hw
            exact ⟨hsc, fun _ _ _ _ hEq => by cases hEq; exact ⟨(hCoinsEq coins).2, fun _ _ => rfl⟩⟩
        have hStepEq : ∀ (cka : CKAScheme (BitVec 256) (DdhSt Pt) (BitVec 256) Pt Pt)
            (coins : BitVec 256),
            ((do
                let c := cka.send γ coins
                cacheCU (s.tcur + 1) (c.2.1, c.2.2)
                let p := prng.up s.root c.2.2
                let (kEpoch, kOpt1) ←
                  if s.tcur + 1 = mo.tStar then do
                    let kU ← StateT.lift (sampleT K)
                    pure (kU, some kU)
                  else pure (p.2, hu.2)
                modify fun st => (st.1, kOpt1)
                pure (some (some c.1, c.2.1, p.1, fs.initSender kEpoch)) :
                HM (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) (CKAUState Pt Pt K) _).run hu) =
            ((do
                let p := cka.send γ coins
                cacheCU (s.tcur + 1) (p.2.1, p.2.2)
                if s.tcur + 1 = mo.tStar then do
                  let kU ← StateT.lift (sampleT K)
                  modify fun st => (st.1, some kU)
                  pure (some (some p.1, p.2.1, (prng.up s.root p.2.2).1, fs.initSender kU))
                else do
                  modify fun st => (st.1, hu.2)
                  pure (some (some p.1, p.2.1, (prng.up s.root p.2.2).1,
                    fs.initSender (prng.up s.root p.2.2).2)) :
                HM (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) (CKAUState Pt Pt K) _).run hu) := by
          intro cka coins
          by_cases ht : s.tcur + 1 = mo.tStar <;>
            simp only [ht, ↓reduceIte, cacheCU, StateT.run_bind, StateT.run_lift, StateT.run_modify,
              StateT.run_pure, bind_assoc, pure_bind]
        rcases r with _ | c
        · have hSamp : (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
              ((StateT.lift (sampleT (BitVec 256)) :
                HM (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) (CKAUState Pt Pt K) _).run hu)).run sc =
              (do let coins ← ($ᵗ (BitVec 256) : ProbComp _); pure ((coins, hu), sc)) := by
            simp only [sampleT, StateT.run_lift, simulateQ_bind, simulateQ_pure, StateT.run_bind,
              StateT.run_pure, simulateQ_ckaFullImpl_liftProb, bind_assoc, pure_bind]
          have hUnf : ∀ (cka : CKAScheme (BitVec 256) (DdhSt Pt) (BitVec 256) Pt Pt),
              (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
                ((do
                  let s0 ← get
                  let coins ← StateT.lift (sampleT (BitVec 256))
                  let c := cka.send γ coins
                  cacheCU (s.tcur + 1) (c.2.1, c.2.2)
                  let p := prng.up s.root c.2.2
                  let (kEpoch, kOpt1) ←
                    if s.tcur + 1 = mo.tStar then do
                      let kU ← StateT.lift (sampleT K)
                      pure (kU, some kU)
                    else pure (p.2, s0.2)
                  modify fun st => (st.1, kOpt1)
                  pure (some (some c.1, c.2.1, p.1, fs.initSender kEpoch)) :
                  HM (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) (CKAUState Pt Pt K) _).run hu)).run sc =
              (do let coins ← ($ᵗ (BitVec 256) : ProbComp _)
                  (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
                    ((do
                      let p := cka.send γ coins
                      cacheCU (s.tcur + 1) (p.2.1, p.2.2)
                      if s.tcur + 1 = mo.tStar then do
                        let kU ← StateT.lift (sampleT K)
                        modify fun st => (st.1, some kU)
                        pure (some (some p.1, p.2.1, (prng.up s.root p.2.2).1, fs.initSender kU))
                      else do
                        modify fun st => (st.1, hu.2)
                        pure (some (some p.1, p.2.1, (prng.up s.root p.2.2).1,
                          fs.initSender (prng.up s.root p.2.2).2)) :
                      HM (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) (CKAUState Pt Pt K) _).run hu)).run sc) := by
            intro cka
            rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, simulateQ_bind,
              StateT.run_bind, hSamp, bind_assoc]
            refine bind_congr fun coins => ?_
            rw [pure_bind, hStepEq cka coins]
          rw [hUnf (dhSchemeFb Dh), hUnf (dhScheme Dh)]
          refine ⟨bind_congr fun coins => by rw [(hCoinsEq coins).1], fun w hw => ?_⟩
          rw [mem_support_bind_iff] at hw
          obtain ⟨coins, _, hw⟩ := hw; exact hPostCoins coins w hw
        · have hUnf : ∀ (cka : CKAScheme (BitVec 256) (DdhSt Pt) (BitVec 256) Pt Pt),
              ((do
                  let s0 ← get
                  let coins ← pure c
                  let p := cka.send γ coins
                  cacheCU (s.tcur + 1) (p.2.1, p.2.2)
                  let q := prng.up s.root p.2.2
                  let (kEpoch, kOpt1) ←
                    if s.tcur + 1 = mo.tStar then do
                      let kU ← StateT.lift (sampleT K)
                      pure (kU, some kU)
                    else pure (q.2, s0.2)
                  modify fun st => (st.1, kOpt1)
                  pure (some (some p.1, p.2.1, q.1, fs.initSender kEpoch)) :
                  HM (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) (CKAUState Pt Pt K) _).run hu) =
              ((do
                  let p := cka.send γ c
                  cacheCU (s.tcur + 1) (p.2.1, p.2.2)
                  if s.tcur + 1 = mo.tStar then do
                    let kU ← StateT.lift (sampleT K)
                    modify fun st => (st.1, some kU)
                    pure (some (some p.1, p.2.1, (prng.up s.root p.2.2).1, fs.initSender kU))
                  else do
                    modify fun st => (st.1, hu.2)
                    pure (some (some p.1, p.2.1, (prng.up s.root p.2.2).1,
                      fs.initSender (prng.up s.root p.2.2).2)) :
                  HM (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) (CKAUState Pt Pt K) _).run hu) := by
            intro cka
            rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_pure,
              pure_bind, hStepEq cka c]
          rw [hUnf (dhSchemeFb Dh), hUnf (dhScheme Dh), (hCoinsEq c).1]
          exact ⟨rfl, fun w hw => hPostCoins c w hw⟩
    rw [StateT.run_bind, StateT.run_bind, simulateQ_bind, simulateQ_bind,
      StateT.run_bind, StateT.run_bind, hStart.1]
    refine ⟨rfl, fun w hw => ?_⟩
    rw [mem_support_bind_iff] at hw
    obtain ⟨⟨⟨res, hu₁⟩, sc₁⟩, hq, hw⟩ := hw
    have ⟨hsc₁, hqPost⟩ := hStart.2 _ hq
    rcases res with _ | ⟨γ', T', σ', ss⟩ <;>
      (simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw)
    · exact ⟨hsc₁, fun _ hEq => nomatch hEq⟩
    · have ⟨hRole', hepQ⟩ := hqPost γ' T' σ' ss rfl
      exact ⟨hsc₁, fun s₁ hs₁ => by dsimp at hs₁; cases hs₁; exact ⟨⟨hs.1, hRole'⟩, hepQ⟩⟩
  · simp only [hSend, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure,
      support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun w hw => by
      subst hw; exact ⟨hsc, fun s₁ hs₁ => by dsimp at hs₁; cases hs₁; exact ⟨hs, fun _ _ => rfl⟩⟩⟩

private lemma vRecv_hooksCKAU_pure_eq [DecidableEq Pt] [Zero Pt] {K : Type} [SampleableType K]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δcka : ℕ) (mo : Mode)
    (ctx : Ctx (Option (DdhSt Pt)) Pt RSt SS RS M E) (P : Party)
    (s : VP (Option (DdhSt Pt)) Pt RSt SS RS) (c : Header Pt × E)
    (rec_ : Option (Record M (Header Pt × E))) (hu : CKAUState Pt Pt K)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hs : OptPartySync sc P s) :
    (vRecv (hooksCKAU (dhSchemeFb Dh) prng fs Δcka mo) ctx P s c rec_).run hu =
      (vRecv (hooksCKAU (dhScheme Dh) prng fs Δcka mo) ctx P s c rec_).run hu ∧
    ∃ out,
      (vRecv (hooksCKAU (dhScheme Dh) prng fs Δcka mo) ctx P s c rec_).run hu = pure out ∧
      ∀ st' t' i' m', out.1 = some (some (st', t', i', m')) →
        st'.id = P ∧
        (((s.tcur < st'.tcur && s.γ.isNone) = false ∧ OptPartySync sc P st') ∨
         ((s.tcur < st'.tcur && s.γ.isNone) = true ∧ st'.γ = none ∧ st'.tcur = sc.epoch P + 1)) := by
  rw [vRecv_eq_bind, vRecv_eq_bind]
  by_cases href : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = true
  · simp only [href, ↓reduceIte, StateT.run_pure]
    exact ⟨trivial, _, rfl, fun _ _ _ _ hEq => by cases hEq⟩
  · simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    have hNotSend : s.id.sendsIn c.1.1 = false :=
      (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr href)).1
    have hStep1 :
        ∃ out1,
          (vRecvStep1 (hooksCKAU (dhSchemeFb Dh) prng fs Δcka mo) ctx P s c).run hu = pure out1 ∧
          (vRecvStep1 (hooksCKAU (dhScheme Dh) prng fs Δcka mo) ctx P s c).run hu = pure out1 ∧
          ∀ s₁, out1.1 = some (some s₁) →
            s₁.id = P ∧
            (((s.tcur < s₁.tcur && s.γ.isNone) = false ∧ OptPartySync sc P s₁) ∨
             ((s.tcur < s₁.tcur && s.γ.isNone) = true ∧ s₁.γ = none ∧ s₁.tcur = sc.epoch P + 1)) := by
      unfold vRecvStep1
      by_cases ht : c.1.1 = s.tcur + 1
      · simp only [ht, ↓reduceIte]
        rcases hTn : c.1.2 with _ | Tn
        · exact ⟨_, StateT.run_pure _ _, StateT.run_pure _ _, fun _ hEq => by cases hEq⟩
        · have hPRecv : P.sendsIn (s.tcur + 1) = false := by rw [← hs.1, ← ht]; exact hNotSend
          dsimp only [hooksCKAU]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
          have hMapEq : (s.γ.map fun γ => ((dhSchemeFb Dh).receive γ Tn).1) =
              (s.γ.map fun γ => ((dhScheme Dh).receive γ Tn).1) := by
            rcases hγ : s.γ with _ | γ
            · rfl
            · have hRole : DdhRoleOk P s.tcur γ := by have h2 := hs.2; rw [hγ] at h2; exact h2
              exact congrArg (fun p => some p.1) (dhSchemeFb_receive_of_roleOk Dh hRole hPRecv Tn).1
          rcases hcache : hu.1.cache (s.tcur + 1) with _ | ⟨Tc, Ik⟩
          · by_cases hauth : (mo.auth && decide (s.tcur + 1 = mo.tStar)) = true
            · simp only [hauth, ↓reduceIte]
              rcases hγ : s.γ with _ | γ
              · simp only [StateT.run_pure, pure_bind]
                exact ⟨_, rfl, rfl, fun _ h => nomatch h⟩
              · have hRole : DdhRoleOk P s.tcur γ := by have h2 := hs.2; rw [hγ] at h2; exact h2
                have ⟨hEq, hRole'⟩ := dhSchemeFb_receive_of_roleOk Dh hRole hPRecv Tn
                simp only [hEq, StateT.run_pure, pure_bind]
                exact ⟨_, rfl, rfl, fun s₁ hs₁ => by
                  dsimp at hs₁; cases hs₁; exact ⟨hs.1, Or.inl ⟨by simp, ⟨hs.1, hRole'⟩⟩⟩⟩
            · simp only [hauth, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
              exact ⟨_, rfl, rfl, fun _ hEq => nomatch hEq⟩
          · by_cases hTc : Tc = Tn
            · simp only [hTc, ↓reduceIte, hMapEq, StateT.run_pure, pure_bind]
              refine ⟨_, rfl, rfl, fun s₁ hs₁ => ?_⟩
              dsimp at hs₁; cases hs₁
              rcases hγ : s.γ with _ | γ
              · refine ⟨hs.1, Or.inr ⟨by simp, rfl, ?_⟩⟩
                have h2 := hs.2; rw [hγ] at h2; dsimp; omega
              · have hRole : DdhRoleOk P s.tcur γ := by have h2 := hs.2; rw [hγ] at h2; exact h2
                have ⟨_, hRole'⟩ := dhSchemeFb_receive_of_roleOk Dh hRole hPRecv Tn
                exact ⟨hs.1, Or.inl ⟨by simp, ⟨hs.1, hRole'⟩⟩⟩
            · simp only [hTc, ↓reduceIte]
              by_cases hauth : (mo.auth && decide (s.tcur + 1 = mo.tStar)) = true
              · simp only [hauth, ↓reduceIte]
                rcases hγ : s.γ with _ | γ
                · simp only [StateT.run_pure, pure_bind]
                  exact ⟨_, rfl, rfl, fun _ h => nomatch h⟩
                · have hRole : DdhRoleOk P s.tcur γ := by have h2 := hs.2; rw [hγ] at h2; exact h2
                  have ⟨hEq, hRole'⟩ := dhSchemeFb_receive_of_roleOk Dh hRole hPRecv Tn
                  simp only [hEq, StateT.run_pure, pure_bind]
                  exact ⟨_, rfl, rfl, fun s₁ hs₁ => by
                    dsimp at hs₁; cases hs₁; exact ⟨hs.1, Or.inl ⟨by simp, ⟨hs.1, hRole'⟩⟩⟩⟩
              · simp only [hauth, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
                exact ⟨_, rfl, rfl, fun _ hEq => nomatch hEq⟩
      · simp only [ht, ↓reduceIte, StateT.run_pure]
        exact ⟨_, rfl, rfl, fun s₁ hs₁ => by
          dsimp at hs₁; cases hs₁; exact ⟨hs.1, Or.inl ⟨by simp, hs⟩⟩⟩
    obtain ⟨⟨s₁?, hu₁⟩, hPureFb, hPureDh, hPost1⟩ := hStep1
    rw [hPureFb, hPureDh, pure_bind, pure_bind]
    rcases s₁? with _ | (_ | s₁)
    · exact ⟨rfl, _, StateT.run_pure _ _, fun _ _ _ _ hEq => nomatch hEq⟩
    · exact ⟨rfl, _, StateT.run_pure _ _, fun _ _ _ _ hEq => nomatch hEq⟩
    · dsimp only
      rcases hvR : s₁.vR c.1.1 with _ | v
      · rw [StateT.run_pure]; exact ⟨rfl, _, rfl, fun _ _ _ _ hEq => nomatch hEq⟩
      · dsimp only [hooksCKAU]; rw [pure_bind]
        rcases hrc : fs.receive v c.1 c.2 with _ | ⟨v', i', m'⟩
        · exact ⟨rfl, _, StateT.run_pure _ _, fun _ _ _ _ hEq => nomatch hEq⟩
        · exact ⟨rfl, _, StateT.run_pure _ _, fun st' _ _ _ hEq => by
            dsimp at hEq; cases hEq; exact hPost1 s₁ rfl⟩

private lemma commitE_ckaUSync [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {K : Type} [SampleableType K]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δcka tStar : ℕ) (mo : Mode)
    (s : Ctx (Option (DdhSt Pt)) Pt RSt SS RS M E) (P : Party)
    (old new : VP (Option (DdhSt Pt)) Pt RSt SS RS) (pos : CryptoGames.SM.Pos)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) (CKAUState Pt Pt K))
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hsc : CkaStateInv sc)
    (hS : ∀ Q, OptPartySync sc Q (s.st Q))
    (_hEs : es.abort = false → ∀ Q, OptPartySync sc Q (es.g.st Q))
    (hNew : new.id = P ∧
      (((old.tcur < new.tcur && old.γ.isNone) = false ∧ OptPartySync sc P new) ∨
       ((old.tcur < new.tcur && old.γ.isNone) = true ∧ new.γ = none ∧ new.tcur = sc.epoch P + 1))) :
    (commitE (hooksCKAU (dhSchemeFb Dh) prng fs Δcka mo) s P old new pos).run es =
      (commitE (hooksCKAU (dhScheme Dh) prng fs Δcka mo) s P old new pos).run es ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
      ((commitE (hooksCKAU (dhScheme Dh) prng fs Δcka mo) s P old new pos).run es)).run sc),
      CkaStateInv z.2 ∧
      (z.1.1 = none → OptCKASync z.1.2 z.2) ∧
      (∀ s₁, z.1.1 = some s₁ → z.1.2.abort = es.abort ∧ ∀ Q, OptPartySync z.2 Q (s₁.st Q)) := by
  refine ⟨rfl, fun z hz => ?_⟩
  unfold commitE abortE at hz; dsimp only [hooksCKAU] at hz; rw [run_liftH_bind] at hz
  rcases hNew.2 with ⟨hCond, hSyncNew⟩ | ⟨hCond, hγNone, htcurNew⟩
  · rw [hCond] at hz
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind,
      simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; dsimp only
    refine ⟨hsc, (fun hEq => by cases hEq), fun s₁ hs₁ => ⟨rfl, fun Q => ?_⟩⟩
    cases hs₁; by_cases hQP : Q = P
    · subst hQP; simp [hSyncNew]
    · simp [Function.update_of_ne hQP, accept_st_eq, hS Q]
  · rw [hCond] at hz; simp only [↓reduceIte] at hz
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨⟨rcvAns, hu₁⟩, sc₁⟩, hrcv, hz⟩ := hz
    have ⟨hsc₁, _, hRcvOk⟩ := liftU_receiveQuery_support Dh Δcka tStar P es.h sc hsc hrcv
    rcases rcvAns with _ | ⟨⟩
    · simp only [StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_modify,
        simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨hsc₁, fun _ => ⟨hsc₁, fun hab => by cases hab⟩, fun _ hEq => by cases hEq⟩
    · have ⟨hepP, hepQ⟩ := hRcvOk rfl; dsimp only at hsc₁ hepP hepQ
      by_cases hfin : mo.tH + Δcka ≤ new.tcur
      · simp only [hfin, ↓reduceIte] at hz
        rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
        obtain ⟨⟨⟨corrAns, hu₂⟩, sc₂⟩, hcorr, hz⟩ := hz
        have ⟨hsc₂_eq, hRole₂⟩ := liftU_corrQuery_support Dh Δcka tStar P hu₁ sc₁ hsc₁ hcorr
        dsimp only at hsc₂_eq hRole₂; subst hsc₂_eq
        rcases corrAns with _ | γ'
        · simp only [StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_modify,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨hsc₁, fun _ => ⟨hsc₁, fun hab => by cases hab⟩, fun _ hEq => by cases hEq⟩
        · simp only [StateT.run_pure, pure_bind, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hz
          subst hz; dsimp only
          refine ⟨hsc₁, (fun hEq => by cases hEq), fun s₁ hs₁ => ⟨rfl, fun Q => ?_⟩⟩
          cases hs₁; by_cases hQP : Q = P
          · subst hQP
            simp only [Function.update_self, accept_st_eq]
            exact ⟨hNew.1, by rw [htcurNew, ← hepP]; exact hRole₂ γ' rfl⟩
          · simp only [Function.update_of_ne hQP, accept_st_eq]
            exact optPartySync_of_epoch_eq (hS Q) (hepQ Q hQP)
      · simp only [hfin, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
          support_pure, Set.mem_singleton_iff] at hz
        subst hz; dsimp only
        refine ⟨hsc₁, (fun hEq => by cases hEq), fun s₁ hs₁ => ⟨rfl, fun Q => ?_⟩⟩
        cases hs₁; by_cases hQP : Q = P
        · subst hQP; simp only [Function.update_self, accept_st_eq]
          exact ⟨hNew.1, by rw [hγNone, htcurNew, hepP]⟩
        · simp only [Function.update_of_ne hQP, accept_st_eq]
          exact optPartySync_of_epoch_eq (hS Q) (hepQ Q hQP)

private lemma hooksCKAU_ckaSyncPkg [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {K : Type} [SampleableType K] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (Δcka tStar : ℕ) (mo : Mode) :
    CkaSyncPkg Dh Δcka tStar
      (hooksCKAU (dhSchemeFb Dh) prng fs Δcka mo)
      (hooksCKAU (dhScheme Dh) prng fs Δcka mo) where
  vSend_sync := vSend_ckaUSync_eq Dh prng fs Δcka tStar mo
  vRecv_pure := vRecv_hooksCKAU_pure_eq Dh prng fs Δcka mo
  commit_sync := commitE_ckaUSync Dh prng fs Δcka tStar mo
  reveal_sync := ⟨rfl, fun ctx P vp hu sc hsc z hz => by
    dsimp only [hooksCKAU] at hz
    rcases hγ : vp.γ with _ | γ
    · simp only [hγ, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨⟨corrAns, _⟩, _⟩, hcorr, hz⟩ := hz
      have ⟨heq, _⟩ := liftU_corrQuery_support Dh Δcka tStar P hu sc hsc hcorr
      subst heq
      rcases corrAns with _ | γ' <;>
        (simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
         exact (Prod.mk.inj hz).2)
    · simp only [hγ, pure_bind, StateT.run_pure, simulateQ_pure, support_pure,
        Set.mem_singleton_iff] at hz
      exact (Prod.mk.inj hz).2⟩

private lemma simulateQ_runCKAU_dhSchemeFb_eq [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {K : Type} [SampleableType KR] [SampleableType K] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (lam : Pt) (Δcka tStar qep : ℕ) (mo : Mode)
    (b : Bool)
    (A : SchemeAdversary (DdhSt Pt) Pt RSt SS RS M (BitVec 256) E)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt)
    (hsc : CkaStateInv sc) (hep₀ : ∀ P, sc.epoch P = 0) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
      (runCKAU (dhSchemeFb Dh) prng fs lam Δcka qep mo b A)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
      (runCKAU (dhScheme Dh) prng fs lam Δcka qep mo b A)).run sc := by
  unfold runCKAU engRun
  have hInit : initCKAU (dhSchemeFb Dh) prng fs lam mo = initCKAU (dhScheme Dh) prng fs lam mo := rfl
  rw [hInit, simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨vs, hu⟩, sc₁⟩ hmem => ?_
  have hInitRun : (initCKAU (dhScheme Dh) prng fs lam mo).run ({}, none) =
      ((initCKA (dhScheme Dh) prng fs lam mo).run {} >>= fun x => pure (x.1, (x.2, none))) := rfl
  rw [hInitRun] at hmem
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
  obtain ⟨⟨⟨vs₀, h₀⟩, sc₁'⟩, hmem₀, hEqU⟩ := hmem
  rcases Prod.mk.inj hEqU with ⟨hEqU1, rfl⟩
  rcases Prod.mk.inj hEqU1 with ⟨rfl, rfl⟩
  obtain ⟨hscEq, hSyncInit⟩ := initCKA_optCKASync Dh prng fs lam Δcka tStar mo b sc hsc hep₀ hmem₀
  rw [hscEq]
  rcases vs with _ | ⟨vA, vB⟩
  · rfl
  · dsimp only
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
    rw [simulateQ_implE_ckaSync_eq (hooksCKAU_ckaSyncPkg Dh prng fs Δcka tStar mo)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy A _ sc (hSyncInit vA vB rfl)]

theorem ckaBranch_redCKAPrivU_dhSchemeFb_eq [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {K : Type} [SampleableType KR] [SampleableType K] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (lam : Pt) (Δcka tStar qep : ℕ)
    (tL : Option ℕ) (i : ℕ) (b : Bool)
    (A : SchemeAdversary (DdhSt Pt) Pt RSt SS RS M (BitVec 256) E) :
    CryptoGames.CKA.branch (dhSchemeFb Dh) Δcka tStar b
      (redCKAPrivU (dhSchemeFb Dh) prng fs lam Δcka qep tL i A) =
    CryptoGames.CKA.branch (dhScheme Dh) Δcka tStar b
      (redCKAPrivU (dhScheme Dh) prng fs lam Δcka qep tL i A) := by
  rw [ckaBranch_dhSchemeFb_eq]
  unfold CryptoGames.CKA.branch redCKAPrivU
  refine bind_congr fun k => ?_
  rw [StateT.run'_eq, StateT.run'_eq]; refine congrArg (Prod.fst <$> ·) ?_
  simp only [simulateQ_bind, StateT.run_bind]
  rw [sampleT, simulateQ_ckaFullImpl_liftProb]; simp only [bind_assoc, pure_bind]
  refine bind_congr fun bSM => ?_
  rw [simulateQ_runCKAU_dhSchemeFb_eq Dh prng fs lam Δcka tStar qep ⟨false, tL, i⟩ bSM A
    (CryptoGames.CKA.initState (dhScheme Dh) k b) (ckaStateInv_init Dh k b) (fun _ => rfl)]

end InterpretedCKAUSwap

end Computational.Proofs.SessionCostedFig8.RedCKAPrivUDhSwap
