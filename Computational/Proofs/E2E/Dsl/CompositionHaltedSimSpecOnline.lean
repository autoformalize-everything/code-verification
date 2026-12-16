/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.LibsignalCli.StatementPqElf  -- proof-setup: allow-public-import
public import Computational.Specifications.Game.ModelIface
public import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore -- proof-setup: allow-public-import
import Computational.Proofs.E2E.BinaryHarnessCostedRedsV1
public import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.CompositionHaltedSimSpecInst -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.KindRedHaltedEval
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitnessInst
import Computational.Proofs.ReductionDsl.Soundness

/-!
# Online-Clamped One-Stage and Two-Stage Simulation Engines

Specializes the unified `CompositionHaltedSimSpecInst` simulation engines to the online-clamped
handshake query bound `onlineClampedBudget b`, where `.roQuery` does not consume `qKiDone`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators

namespace Computational.Proofs.E2E.Dsl.CompositionHaltedSimSpecOnline

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec Env Expr Comp Mid CostedReduction
  TwoStageCostedReduction runFuel atomicSig e2eKeyIndTargetIface e2eSessionTargetIface prefixCtxT)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (GhostState IdentityKey)
open CryptoVerification.E2E (BHTargetQuery BHTargetResp BHPrefixCtx BhShallowRed
  BhShallowTwoStageRed Bytes bhTargetGameSpec bhTargetQenc bhTargetRdec
  e2eTargetGameCodec stageOneAsProbComp bhShallowRunFuel)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (bhClassifyTarget bhClassifyTargetOnly)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (HaltedTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitnessInst (isQueryBoundP_min)
open Computational.Proofs.E2E.Dsl.CompositionHaltedSimSpecInst (OneStageAtomicSimSpecInst
  TwoStageAtomicSimSpecInst isKiQ isSendQ isStartQ isSessQ oneStage_eval_eq_core
  twoStage_eval1_eq_core twoStage_eval2_eq_core twoStage_stage12_comp_eq_core)
open Computational.Proofs.E2E.Dsl.KindRedHaltedEval (atomicKindRespEnc)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval (atomicGameRespEnc
  mapMidEnc mapOut1Enc mapPreEnc)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)

/-- Online PQXDH handshake query predicate on `unifSpec + bhTargetGameSpec`, excluding `.roQuery`. -/
abbrev isOnlineKiQ {S : SignalPqxdh.Setup} {ℓ : ℕ} :
    (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop :=
  fun q => bhClassifyTarget (fun kq => !(kq matches .roQuery _))
    (fun _ => false) (fun _ => false) q = true

instance {S : SignalPqxdh.Setup} {ℓ : ℕ} : DecidablePred (isOnlineKiQ (S := S) (ℓ := ℓ)) :=
  fun _ => inferInstanceAs (Decidable (_ = true))
private instance {S : SignalPqxdh.Setup} {ℓ : ℕ} : DecidablePred (isSendQ (S := S) (ℓ := ℓ)) :=
  fun _ => inferInstanceAs (Decidable (_ = true))
private instance {S : SignalPqxdh.Setup} {ℓ : ℕ} : DecidablePred (isStartQ (S := S) (ℓ := ℓ)) :=
  fun _ => inferInstanceAs (Decidable (_ = true))
private instance {S : SignalPqxdh.Setup} {ℓ : ℕ} (k : ℕ) :
    DecidablePred (isSessQ (S := S) (ℓ := ℓ) k) :=
  fun _ => inferInstanceAs (Decidable (_ = true))
private instance {S : SignalPqxdh.Setup} {ℓ : ℕ} : DecidablePred (isKiQ (S := S) (ℓ := ℓ)) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

private theorem isQueryBoundP_of_imp_le {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p q : ι → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ x, p x → q x) :
    ∀ {oa : OracleComp spec α} {m n : ℕ},
      m ≤ n → oa.IsQueryBoundP q m → oa.IsQueryBoundP p n := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ => intro m n _ _; exact isQueryBoundP_pure _ _ _
  | query_bind t mx ih =>
    intro m n hmn hq
    rw [isQueryBoundP_query_bind_iff] at hq ⊢
    by_cases hp : p t
    · have hqt : q t := hpq t hp
      have hpos : 0 < m := hq.1.resolve_left (fun hnq => hnq hqt)
      simp only [hp, ↓reduceIte]
      refine ⟨Or.inr (by omega), fun u => ih u (m := m - 1) (n := n - 1) (by omega) ?_⟩
      simpa [hqt] using hq.2 u
    · simp only [hp, ↓reduceIte]
      refine ⟨Or.inl not_false, fun u => ?_⟩
      by_cases hqt : q t
      · exact ih u (m := m - 1) (n := n) (by omega) (by simpa [hqt] using hq.2 u)
      · exact ih u (m := m) (n := n) hmn (by simpa [hqt] using hq.2 u)

theorem isOnlineKiQ_imp_isKiQ {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (x : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (h : isOnlineKiQ x) : isKiQ x := by
  rcases x with _ | ⟨(kq | _) | _⟩ <;>
    simp [isOnlineKiQ, isKiQ, bhClassifyTarget, bhClassifyTargetOnly] at h ⊢

theorem isQueryBoundP_isOnlineKiQ_bOn {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
    {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    B_A.IsQueryBoundP isOnlineKiQ (onlineClampedBudget b).q_total :=
  isQueryBoundP_min B_A isOnlineKiQ hB.2.2.2.2.1
    (isQueryBoundP_of_imp_le isOnlineKiQ_imp_isKiQ (Nat.le_refl _) hB.2.2.2.1)

theorem isOnlineKiQ_of_ne_roQuery {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {kq : SignalPqxdh.KeyIndQuery S} (hne : ∀ sec, kq ≠ .roQuery sec) :
    isOnlineKiQ (S := S) (ℓ := ℓ) (.inr (.inl (.inl kq))) := by
  cases kq with
  | roQuery sec => exact absurd rfl (hne sec)
  | _ => rfl

theorem unpack_qb {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : ι → Prop} [DecidablePred P] {q : ι} {mx : spec.Range q → OracleComp spec α} {n : ℕ}
    (h : (liftM (OracleSpec.query (spec := spec) q) >>= mx).IsQueryBoundP P n) :
    (P q → 0 < n ∧ ∀ v, (mx v).IsQueryBoundP P (n - 1)) ∧
    (¬P q → ∀ v, (mx v).IsQueryBoundP P n) := by
  rw [isQueryBoundP_query_bind_iff] at h
  refine ⟨fun hp => ⟨h.1.resolve_left (fun hnp => hnp hp), fun v => ?_⟩, fun hnp v => ?_⟩
  · simpa [hp] using h.2 v
  · simpa [hnp] using h.2 v

/-- Extension of `OneStageAtomicSimSpecInst` at `onlineClampedBudget b` adding `.roQuery sec`
evaluation and unchanged-counter invariant preservation. -/
structure OneStageAtomicSimSpecOnline (S : SignalPqxdh.Setup) (Pt : Type) (ℓ : ℕ)
    (O : Ops (atomicSig ℓ Pt))
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (DrvSt : Type)
    extends OneStageAtomicSimSpecInst S Pt ℓ O (onlineClampedBudget b) qStart qs DrvSt where
  ro_eq : ∀ {qKiDone qSendDone qStartDone : ℕ} {qSessDone : ℕ → ℕ} {σ : DrvSt},
    Inv qKiDone qSendDone qStartDone qSessDone σ →
    ∀ sec : SignalPqxdh.Bytes,
      R.handle.eval
        (.cons (drvEnc σ)
          (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) =
        Prod.map atomicKindRespEnc drvEnc <$>
          handleRef σ (bhTargetQenc (.inl (.inl (.roQuery sec))))
  ro_inv : ∀ {qKiDone qSendDone qStartDone : ℕ} {qSessDone : ℕ → ℕ} {σ : DrvSt},
    Inv qKiDone qSendDone qStartDone qSessDone σ →
    ∀ (sec : SignalPqxdh.Bytes)
      (rs : _), rs ∈ support (handleRef σ (bhTargetQenc (.inl (.inl (.roQuery sec))))) →
      Inv qKiDone qSendDone qStartDone qSessDone rs.2

section OnlineOneStageSimProofs

variable {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ}
  {O : Ops (atomicSig ℓ Pt)}
  {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {DrvSt : Type}

/-- Exact `.eval` equivalence between `spec.R` and `spec.R_ref` on any
`HaltedTargetAdvPerInstanceBounded` adversary `B_A` under `OneStageAtomicSimSpecOnline`. -/
theorem oneStage_eval_eq_online
    (spec : OneStageAtomicSimSpecOnline S Pt ℓ O b qStart qs DrvSt)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    spec.R.eval (fun _ => B_A) () = spec.R_ref.eval (fun _ => B_A) () := by
  have hOn := isQueryBoundP_isOnlineKiQ_bOn hB
  rcases hB with ⟨_, hSend, _, _, _, hStSend, hStQ, _, hSess⟩
  exact oneStage_eval_eq_core true spec.toOneStageAtomicSimSpecInst
    (fun _ => spec.ro_eq) (fun _ => spec.ro_inv)
    B_A hOn hSend (isQueryBoundP_min B_A isStartQ hStQ hStSend) hSess

end OnlineOneStageSimProofs

/-- Extension of `TwoStageAtomicSimSpecInst` at `onlineClampedBudget b` adding step-preservation
and evaluation obligations on `.roQuery sec` at unchanged `(qKiDone, qSendDone, qStartDone, qSessDone)`. -/
structure TwoStageAtomicSimSpecOnline (S : SignalPqxdh.Setup) (Pt : Type) (ℓ : ℕ)
    (O : Ops (atomicSig ℓ Pt))
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (DrvSt π_ref : Type)
    extends TwoStageAtomicSimSpecInst S Pt ℓ O (onlineClampedBudget b) qStart qs DrvSt π_ref where
  roPre_eq : ∀ {qKiDone qSendDone qStartDone : ℕ} {qSessDone : ℕ → ℕ} {σ : DrvSt},
    Inv qKiDone qSendDone qStartDone qSessDone σ →
    ∀ sec : SignalPqxdh.Bytes,
      R.handlePre.eval
        (.cons (drvEnc σ)
          (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) =
        mapPreEnc drvEnc πEnc <$>
          R_ref.handlePre σ (bhTargetQenc (.inl (.inl (.roQuery sec))))
  roPre_inv : ∀ {qKiDone qSendDone qStartDone : ℕ} {qSessDone : ℕ → ℕ} {σ : DrvSt},
    Inv qKiDone qSendDone qStartDone qSessDone σ →
    ∀ (sec : SignalPqxdh.Bytes)
      (res : _), res ∈ support (R_ref.handlePre σ (bhTargetQenc (.inl (.inl (.roQuery sec))))) →
      match res with
      | .inl (_, σ1) => Inv qKiDone qSendDone qStartDone qSessDone σ1
      | .inr _ => False
  roPost_eq : ∀ {qKiDone qSendDone qStartDone : ℕ} {qSessDone : ℕ → ℕ} {σ : DrvSt},
    Inv qKiDone qSendDone qStartDone qSessDone σ → PausedInv σ →
    ∀ sec : SignalPqxdh.Bytes,
      R.handlePost.eval
        (.cons (drvEnc σ)
          (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) =
        Prod.map atomicGameRespEnc drvEnc <$>
          R_ref.handlePost σ (bhTargetQenc (.inl (.inl (.roQuery sec))))
  roPost_inv : ∀ {qKiDone qSendDone qStartDone : ℕ} {qSessDone : ℕ → ℕ} {σ : DrvSt},
    Inv qKiDone qSendDone qStartDone qSessDone σ → PausedInv σ →
    ∀ (sec : SignalPqxdh.Bytes)
      (p : _), p ∈ support (R_ref.handlePost σ (bhTargetQenc (.inl (.inl (.roQuery sec))))) →
      PausedInv p.2 ∧ Inv qKiDone qSendDone qStartDone qSessDone p.2

section OnlineTwoStageSimProofs

variable {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ}
  {O : Ops (atomicSig ℓ Pt)}
  {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {DrvSt π_ref : Type}

theorem twoStage_eval1_eq_online
    (spec : TwoStageAtomicSimSpecOnline S Pt ℓ O b qStart qs DrvSt π_ref)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) (fuel : ℕ) (dflt : Bool) :
    spec.R.eval1 (fun _ => B_A) () fuel dflt =
      mapOut1Enc spec.drvEnc spec.πEnc <$>
        spec.R_ref.eval1 (fun _ => B_A) () fuel dflt := by
  have hOnMin := isQueryBoundP_isOnlineKiQ_bOn hB
  rcases hB with ⟨_, hSend, _, _, _, hStSend, hStQ, _, hSess⟩
  exact twoStage_eval1_eq_core true spec.toTwoStageAtomicSimSpecInst
    (fun _ => spec.roPre_eq) (fun _ => spec.roPre_inv)
    B_A hOnMin hSend (isQueryBoundP_min B_A isStartQ hStQ hStSend) hSess fuel dflt

theorem twoStage_eval2_eq_online
    (spec : TwoStageAtomicSimSpecOnline S Pt ℓ O b qStart qs DrvSt π_ref)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs)
    (fuel1 fuel2 : ℕ) (dflt : Bool) :
    ∀ o ∈ support (stageOneAsProbComp
        (spec.R_ref.eval1 (fun _ => B_A) () fuel1 dflt)),
      ∀ flip : Bool,
        spec.R.eval2 (mapMidEnc spec.drvEnc spec.πEnc o.2) flip fuel2 dflt =
          spec.R_ref.eval2 o.2 flip fuel2 dflt := by
  have hOnMin := isQueryBoundP_isOnlineKiQ_bOn hB
  rcases hB with ⟨_, hSend, _, _, _, hStSend, hStQ, _, hSess⟩
  exact twoStage_eval2_eq_core true spec.toTwoStageAtomicSimSpecInst
    (fun _ => spec.roPre_eq) (fun _ => spec.roPre_inv)
    (fun _ => spec.roPost_eq) (fun _ => spec.roPost_inv)
    B_A hOnMin hSend (isQueryBoundP_min B_A isStartQ hStQ hStSend) hSess fuel1 fuel2 dflt

/-- Full two-stage `ProbComp` equality under `HaltedTargetAdvPerInstanceBounded B_A b qStart qs`
at online-clamped budget `onlineClampedBudget b`. -/
theorem twoStage_stage12_comp_eq_online
    (spec : TwoStageAtomicSimSpecOnline S Pt ℓ O b qStart qs DrvSt π_ref)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs)
    {β : Type}
    (game2 : IdentityKey → IdentityKey → BitVec 256 →
      OracleComp
        (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool →
      ProbComp β)
    (fuel1 fuel2 : ℕ) (dflt flip : Bool) :
    (stageOneAsProbComp (spec.R.eval1 (fun _ => B_A) () fuel1 dflt) >>= fun o =>
      game2 o.1.1 o.1.2.1 o.1.2.2 (spec.R.eval2 o.2 flip fuel2 dflt)) =
    (stageOneAsProbComp (spec.R_ref.eval1 (fun _ => B_A) () fuel1 dflt) >>= fun o =>
      game2 o.1.idA o.1.idB o.1.spkCoins (spec.R_ref.eval2 o.2 flip fuel2 dflt)) := by
  have hOnMin := isQueryBoundP_isOnlineKiQ_bOn hB
  rcases hB with ⟨_, hSend, _, _, _, hStSend, hStQ, _, hSess⟩
  exact twoStage_stage12_comp_eq_core true spec.toTwoStageAtomicSimSpecInst
    (fun _ => spec.roPre_eq) (fun _ => spec.roPre_inv)
    (fun _ => spec.roPost_eq) (fun _ => spec.roPost_inv)
    B_A hOnMin hSend (isQueryBoundP_min B_A isStartQ hStQ hStSend) hSess game2 fuel1 fuel2 dflt flip

theorem evalDist_twoStage_stage12_eq_online
    (spec : TwoStageAtomicSimSpecOnline S Pt ℓ O b qStart qs DrvSt π_ref)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs)
    {β : Type} [MeasurableSpace β]
    (game2 : IdentityKey → IdentityKey → BitVec 256 →
      OracleComp
        (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool →
      ProbComp β)
    (fuel1 fuel2 : ℕ) (dflt flip : Bool) :
    𝒟[stageOneAsProbComp (spec.R.eval1 (fun _ => B_A) () fuel1 dflt) >>= fun o =>
      game2 o.1.1 o.1.2.1 o.1.2.2 (spec.R.eval2 o.2 flip fuel2 dflt)] =
    𝒟[stageOneAsProbComp (spec.R_ref.eval1 (fun _ => B_A) () fuel1 dflt) >>= fun o =>
      game2 o.1.idA o.1.idB o.1.spkCoins (spec.R_ref.eval2 o.2 flip fuel2 dflt)] :=
  congrArg evalDist (twoStage_stage12_comp_eq_online spec B_A hB game2 fuel1 fuel2 dflt flip)

end OnlineTwoStageSimProofs

end Computational.Proofs.E2E.Dsl.CompositionHaltedSimSpecOnline
