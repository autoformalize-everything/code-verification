/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyCoupling
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyPre
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyDefs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthCoreSim

/-!
# Creation-Order One-Key `KeyInd` Hop `G2 -> G3` (`KemShCr`) and `G0 -> G3` Combiner

Proves the creation-order `KemShCr` union bound `badKemShCrProbKeyInd1Key_le_kemShCr_active` via
`shcrReductionKeyInd1KeyActive`, combines the `G0 -> G3` active hops into `KI1KeyActiveHopG0G3Stmt`,
and proves `prob_hasBadKemCorrRecords_1Key_le_active`.
-/

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory (measure_ne_top)
open OracleSpec OracleComp
open MonadAttach (mem_support_bind)
open Set (mem_singleton_iff mem_image)
open StateT (run_pure run_bind run_get run_set run_monadLift)
open SignalPqxdh
open SignalPqxdh.Security hiding InitKemRecord RecvKemRecord hasBadKemShCrRecords
open SignalPqxdh.Security.RoKem hiding InitKemRecord RecvKemRecord
open Proofs.SignalPqxdh.Security Proofs.SignalPqxdh.Security.PqxdhDelta
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths (
  keyIndActiveLengths_of_runKeyInd1KeyShCrSim)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (pqxdhKeyInd1KeyActiveCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrHop

public section
/-! ## Creation-order `KemShCr` / `KemCorr` shared coupling -/

private abbrev ShSt (S : Setup) := KeyIndShCrState S
private abbrev rawImpl := pqxdhKeyInd1KeyShCrCachedImpl
private abbrev actPrim := pqxdhKeyIndShCrActivePrimImpl1Key
private abbrev redAt := shcrReductionKeyInd1KeyActiveAt
private abbrev redAct := shcrReductionKeyInd1KeyActive

private abbrev genSpkBaseKi {S : Setup} (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv) :=
  genSpkBaseGeneric (Base := KeyIndState S) P KeyIndState.principals KeyIndState.spkBundles
    (fun st bs => { st with spkBundles := bs }) KeyIndResponse.noneResp KeyIndResponse.bundleResp u j

private abbrev genSpkTargetKi {S : Setup} (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv) :=
  genSpkTargetGeneric (Base := KeyIndState S) P KeyIndState.principals KeyIndState.spkBundles
    (fun st bs => { st with spkBundles := bs }) KeyIndResponse.noneResp KeyIndResponse.bundleResp u j

private abbrev genSpkBaseKi_supp {S : Setup} (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv) :=
  mem_support_genSpkBaseGeneric (Base := KeyIndState S) P KeyIndState.principals KeyIndState.spkBundles
    (fun st bs => { st with spkBundles := bs }) KeyIndResponse.noneResp KeyIndResponse.bundleResp u j

private abbrev genSpkTargetKi_supp {S : Setup} (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv) :=
  mem_support_genSpkTargetGeneric (Base := KeyIndState S) P KeyIndState.principals KeyIndState.spkBundles
    (fun st bs => { st with spkBundles := bs }) KeyIndResponse.noneResp KeyIndResponse.bundleResp u j

private abbrev initStep {S : Setup} (P : Primitives) (sid : SessionId S) (u : Fin S.N_id)
    (bu : PreKeyBundleInput) (skip : Bool) : StateT (ShSt S) ProbComp KeyIndResponse :=
  if skip then pure .noneResp else runShCrInitiate2 P KeyIndState.principals .noneResp
    (preCheckKeyInd S P sid u bu) sid bu (finishKeyIndBase S P sid bu)

private def genSpkAct (e : Bool) (S : Setup) (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv) :
    StateT (ShSt S) ProbComp KeyIndResponse := fun hst =>
  if !e then (liftShCrBase (genSpkBaseKi P u j)).run hst
  else match hst.targetBIdx? with
    | none => (liftShCrBase (genSpkBaseKi P u j)).run hst
    | some ord =>
      if hst.base.spkBundles.length == ord then (genSpkTargetKi P u j).run hst
      else (liftShCrBase (genSpkBaseKi P u j)).run hst

private def actImpl (e : Bool) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (ShSt S) ProbComp)
  | .initPrin u => liftKeyIndShCrBase (pqxdhKeyIndImpl1KeyRo S P (.initPrin u))
  | .genSPK u j => genSpkAct e S P u j
  | q           => pqxdhKeyIndShCrCachedImpl e S P q

private abbrev unifLift (S : Setup) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ShSt S) ProbComp)
private abbrev fullAct (e : Bool) (S : Setup) (P : Primitives) := unifLift S + actImpl e S P
private abbrev fullRaw (S : Setup) (P : Primitives) := unifLift S + rawImpl false S P

private theorem bindMono {α : Type} (oa : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ x ∈ support oa, 𝒟[f x] {true} ≤ 𝒟[g x] {true}) :
    𝒟[oa >>= f] {true} ≤ 𝒟[oa >>= g] {true} :=
  evalDist_bind_apply_mono_of_support oa f g MeasurableSet.of_discrete h

private theorem actImpl_eq_raw (e : Bool) (S : Setup) (P : Primitives) (q : KeyIndQuery S)
    (hNG : ∀ u j, q ≠ .genSPK u j) : actImpl e S P q = rawImpl e S P q := by
  cases q <;> first | rfl | exact False.elim (hNG _ _ rfl)

private def tryPauseAct (S : Setup) (P : Primitives) (sIdx : Nat) (gq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : ShSt S) : Option (PausedShCrKem S (KeyIndState S)) :=
  match gq, cont with
  | .initiateOPK u i bu, cont =>
    if bu.opkB?.isNone then none
    else tryPause2 P KeyIndState.principals (actImpl true S P) (preCheckKeyInd S P (.sendOPK u i) u bu)
      (.sendOPK u i) bu (finishKeyIndBase S P (.sendOPK u i) bu) sIdx cont hst
  | .initiateNoOPK u i bu, cont =>
    if bu.opkB?.isSome then none
    else tryPause2 P KeyIndState.principals (actImpl true S P) (preCheckKeyInd S P (.sendNoOPK u i) u bu)
      (.sendNoOPK u i) bu (finishKeyIndBase S P (.sendNoOPK u i) bu) sIdx cont hst
  | _, _ => none

private def choosePkAct (S : Setup) (P : Primitives) (ord sIdx : Nat) (A : KeyIndAdversary S) :
    Bytes → Bytes → ProbComp (Bytes × (Bytes → Bytes → ProbComp Bytes)) :=
  shcrChoosePkGenericAt P ($ᵗ Bool >>= fun secb => pure (KeyIndState.empty S secb))
    (actImpl true S P) (tryPauseAct S P) ord sIdx A.run

private def badPairAt {S : Setup} (pred : InitKemRecord S → RecvKemRecord → Bool)
    (ord sIdx : Nat) (hst : ShSt S) : Bool :=
  match hst.base.spkBundles.reverse[ord]? with
  | none => false
  | some (_, bE) =>
    hst.initKemRecs.any fun i => (i.sendIdx == sIdx) &&
      hst.recvKemRecs.any fun r => (r.pqspkPk == bE.pqspkPk) && (r.pqspkSk == bE.pqspkSk) && pred i r

private theorem genSpkAct_supp {S : Setup} (e : Bool) (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv)
    (hst : ShSt S) {x : KeyIndResponse × ShSt S} (hx : x ∈ support ((genSpkAct e S P u j).run hst)) :
    (x ∈ support ((liftShCrBase (genSpkBaseKi P u j)).run hst) ∧
      (e = false ∨ hst.targetBIdx? = none ∨ ∃ s0, hst.targetBIdx? = some s0 ∧ hst.base.spkBundles.length ≠ s0)) ∨
    (e = true ∧ ∃ ord, hst.targetBIdx? = some ord ∧
      hst.base.spkBundles.length = ord ∧ x ∈ support ((genSpkTargetKi P u j).run hst)) := by
  unfold genSpkAct at hx; change x ∈ support (if !e then _ else _) at hx
  cases e
  · exact Or.inl ⟨by simpa only [Bool.not_false, ↓reduceIte] using hx, Or.inl rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hx
    cases htb : hst.targetBIdx? with
    | none => rw [htb] at hx; exact Or.inl ⟨hx, Or.inr (Or.inl rfl)⟩
    | some ord =>
      rw [htb] at hx; dsimp only at hx; split_ifs at hx with hlen
      · exact Or.inr ⟨rfl, ord, rfl, beq_iff_eq.mp hlen, hx⟩
      · exact Or.inl ⟨hx, Or.inr (Or.inr ⟨ord, rfl, beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hlen)⟩)⟩

private def NoGenStep (bs bs' : List ((Nat × Nat) × SpkBundleEntry)) : Prop :=
  bs' = bs ∨ ∃ u j : Nat, bs' = bs.map (fun (idx, b) =>
    if idx == (u, j) then (idx, { b with revealed := true }) else (idx, b))

private theorem raw_spkStep {S : Setup} (P : Primitives) (q : KeyIndQuery S) (hst : ShSt S) :
    ∀ x ∈ support ((rawImpl false S P q).run hst),
      (NoGenStep hst.base.spkBundles x.2.base.spkBundles ∨ ∃ e, x.2.base.spkBundles = e :: hst.base.spkBundles) ∧
      ((∀ u j, q ≠ .genSPK u j) → NoGenStep hst.base.spkBundles x.2.base.spkBundles) := by
  have hEqOf {x : (keyIndSpec S).Range q × ShSt S} (heq : x.2.base.spkBundles = hst.base.spkBundles) :
      (NoGenStep hst.base.spkBundles x.2.base.spkBundles ∨ ∃ e, x.2.base.spkBundles = e :: hst.base.spkBundles) ∧
      ((∀ u j, q ≠ .genSPK u j) → NoGenStep hst.base.spkBundles x.2.base.spkBundles) :=
    ⟨Or.inl (Or.inl heq), fun _ => Or.inl heq⟩
  have hInit (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (skip : Bool)
      {x : KeyIndResponse × ShSt S} (hx : x ∈ support ((initStep P sid u bu skip).run hst)) :
      x.2.base.spkBundles = hst.base.spkBundles := by
    cases skip
    · simp only [initStep, Bool.false_eq_true, ↓reduceIte] at hx
      exact runShCrInitiate2_preserves_bundles P KeyIndState.principals KeyIndState.spkBundles .noneResp
        (preCheckKeyInd S P sid u bu) sid bu (finishKeyIndBase S P sid bu) hst
        (fun uI ek ss ct out hout => finishKeyIndBase_spkBundles S P sid bu uI ek ss ct hst.base out hout) x hx
    · simp only [initStep, ↓reduceIte, run_pure, support_pure, mem_singleton_iff] at hx; subst hx; rfl
  cases q with
  | initPrin u =>
    exact fun x hx => hEqOf (liftShCrBase_preserves_bundles KeyIndState.spkBundles
      (pqxdhKeyIndImpl1KeyRo S P (.initPrin u)) hst (pqxdhKeyIndImpl1KeyRo_initPrin_preserves_spkBundles S P u hst.base) x hx)
  | genSPK u j =>
    intro x hx; change x ∈ support ((liftShCrBase (genSpkBaseKi P u j)).run hst) at hx
    simp only [liftShCrBase, StateT.run, mem_support_bind, support_pure, mem_singleton_iff] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases genSpkBaseKi_supp P u j hst.base y hy with rfl | ⟨_, _, _, _, _, _, _, rfl⟩
    · exact ⟨Or.inl (Or.inl rfl), fun h => False.elim (h u j rfl)⟩
    · exact ⟨Or.inr ⟨_, rfl⟩, fun h => False.elim (h u j rfl)⟩
  | revealSpkSk u j =>
    intro x hx
    change x ∈ support ((liftShCrBase (pqxdhKeyIndImpl true S P (.revealSpkSk u j))).run hst) at hx
    simp only [liftShCrBase, StateT.run, mem_support_bind, support_pure, mem_singleton_iff] at hx
    rcases hx with ⟨y, hy, rfl⟩
    change y ∈ support ((pqxdhKeyIndImpl true S P (.revealSpkSk u j)).run hst.base) at hy
    unfold pqxdhKeyIndImpl at hy; simp only [run_bind, run_get, pure_bind] at hy
    cases hf : hst.base.spkBundles.find? (fun x => x.1 == (u.val, j.val)) with
    | none => rw [hf] at hy; simp only [run_pure, support_pure, mem_singleton_iff] at hy; subst hy; exact hEqOf rfl
    | some _ =>
      rw [hf] at hy; simp only [run_bind, run_set, run_pure, pure_bind, support_pure, mem_singleton_iff] at hy
      subst hy; exact ⟨Or.inl (Or.inr ⟨u.val, j.val, rfl⟩), fun _ => Or.inr ⟨u.val, j.val, rfl⟩⟩
  | initiateOPK u i bu => exact fun _ hx => hEqOf (hInit (.sendOPK u i) u bu bu.opkB?.isNone hx)
  | initiateNoOPK u i bu => exact fun _ hx => hEqOf (hInit (.sendNoOPK u i) u bu bu.opkB?.isSome hx)
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr =>
    exact fun x hx => hEqOf (runShCrAcceptGeneric_preserves_bundles P KeyIndState.spkBundles
      isNoneKeyIndResp (pqxdhKeyIndCachedImpl true S P _) k j hdr hst
      (pqxdhKeyIndCachedImpl_preserves_spkBundles S P _ hst.base (by intro _ _; simp) (by intro _ _; simp)) x hx)
  | _ =>
    exact fun x hx => hEqOf (liftShCrBase_preserves_bundles KeyIndState.spkBundles _ hst
      (pqxdhKeyIndCachedImpl_preserves_spkBundles S P _ hst.base (by intro _ _; simp) (by intro _ _; simp)) x hx)

private theorem nonGen_setTgt {S : Setup} (P : Primitives) (ord : Nat) (q : KeyIndQuery S)
    (hNG : ∀ u j, q ≠ .genSPK u j) (hst : ShSt S) (pk sk : Bytes) :
    (actImpl true S P q).run (setShCrTarget hst ord pk sk) =
      Prod.map id (fun s' => setShCrTarget s' ord pk sk) <$> (rawImpl false S P q).run hst := by
  have hInit (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (skip : Bool) :
      (initStep P sid u bu skip).run (setShCrTarget hst ord pk sk) =
      Prod.map id (fun s' => setShCrTarget s' ord pk sk) <$> (initStep P sid u bu skip).run hst := by
    cases skip
    · exact runShCrInitiate2_setShCrTarget P KeyIndState.principals .noneResp
        (preCheckKeyInd S P sid u bu) sid bu (finishKeyIndBase S P sid bu) hst ord pk sk
    · simp [initStep, Prod.map, setShCrTarget]
  cases q with
  | initPrin u => exact liftShCrBase_setShCrTarget (pqxdhKeyIndImpl1KeyRo S P (.initPrin u)) hst ord pk sk
  | genSPK u j => exact False.elim (hNG u j rfl)
  | initiateOPK u i bu => exact hInit (.sendOPK u i) u bu bu.opkB?.isNone
  | initiateNoOPK u i bu => exact hInit (.sendNoOPK u i) u bu bu.opkB?.isSome
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr =>
    exact runShCrAcceptGeneric_setShCrTarget P KeyIndState.spkBundles isNoneKeyIndResp
      (pqxdhKeyIndCachedImpl true S P _) k j hdr hst ord pk sk
  | _ => exact liftShCrBase_setShCrTarget (pqxdhKeyIndCachedImpl true S P _) hst ord pk sk

private theorem afterGen {S : Setup} (P : Primitives) (ord : Nat) (q : KeyIndQuery S) (hst : ShSt S)
    (hGen : ord < hst.base.spkBundles.length) :
    (∀ pk sk, (actImpl true S P q).run (setShCrTarget hst ord pk sk) =
      Prod.map id (fun s' => setShCrTarget s' ord pk sk) <$> (rawImpl false S P q).run hst) ∧
    (∀ x ∈ support ((rawImpl false S P q).run hst), ord < x.2.base.spkBundles.length) := by
  refine ⟨?_, fun x hx => Nat.lt_of_lt_of_le hGen (by
    rcases (raw_spkStep P q hst x hx).1 with (heq | ⟨_, _, heq⟩) | ⟨_, heq⟩ <;> simp [heq])⟩
  by_cases hG : ∃ u j, q = .genSPK u j
  · rcases hG with ⟨u, j, rfl⟩; intro pk sk
    change (if hst.base.spkBundles.length == ord then _ else _) = _
    simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hGen), Bool.false_eq_true, ↓reduceIte]
    exact liftShCrBase_setShCrTarget _ hst ord pk sk
  · exact nonGen_setTgt P ord q (fun u j h => hG ⟨u, j, h⟩) hst

private theorem beforeGen {S : Setup} (P : Primitives) (ord : Nat) (q : KeyIndQuery S) (hst : ShSt S)
    (hClr : clearShCrTarget hst = hst) :
    (∀ pk sk, (actImpl true S P q).run (setShCrTarget hst ord pk sk) =
      Prod.map id (fun s' => setShCrTarget s' ord pk sk) <$> (rawImpl false S P q).run hst) ∨
    ((∀ obs : (keyIndSpec S).Range q × ShSt S → ProbComp Bool,
      𝒟[sampleKemKeyGen P >>= fun pair => (actImpl true S P q).run (setShCrTarget hst ord pair.1 pair.2) >>=
          fun x => obs (x.1, clearShCrTarget x.2)] =
      𝒟[(rawImpl false S P q).run hst >>= obs]) ∧
     (∀ pk sk, ∀ x ∈ support ((actImpl true S P q).run (setShCrTarget hst ord pk sk)),
       x.2 = setShCrTarget (clearShCrTarget x.2) ord pk sk ∧ ord < (clearShCrTarget x.2).base.spkBundles.length)) := by
  by_cases hG : ∃ u j, q = .genSPK u j
  · rcases hG with ⟨u, j, rfl⟩
    cases hlen : (hst.base.spkBundles.length == ord)
    · left; intro pk sk; change (if hst.base.spkBundles.length == ord then _ else _) = _
      simp only [hlen, Bool.false_eq_true, ↓reduceIte]; exact liftShCrBase_setShCrTarget _ hst ord pk sk
    · have hEarly (hBr : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = true ∨
          hst.base.principals.find? (fun (idx, _) => idx == u.val) = none) (pk sk : Bytes) :
          (actImpl true S P (.genSPK u j)).run (setShCrTarget hst ord pk sk) =
            Prod.map id (fun s' => setShCrTarget s' ord pk sk) <$> (rawImpl false S P (.genSPK u j)).run hst := by
        change (if hst.base.spkBundles.length == ord then _ else _) = _
        simp only [hlen, ↓reduceIte]
        change (genSpkTargetKi P u j).run (setShCrTarget hst ord pk sk) =
          Prod.map id (fun s' => setShCrTarget s' ord pk sk) <$> (liftShCrBase (genSpkBaseKi P u j)).run hst
        unfold genSpkTargetKi genSpkTargetGeneric liftShCrBase genSpkBaseKi genSpkBaseGeneric
        dsimp only [setShCrTarget]; simp only [run_bind, run_get, pure_bind]; unfold StateT.run; dsimp only
        rcases hBr with hA | hF
        · rw [hA]; simp [Prod.map]
        · cases hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) <;> simp [hF, Prod.map]
      cases hany : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
      · cases hf : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => exact Or.inl (hEarly (Or.inr hf))
        | some pair =>
          rcases pair with ⟨_, uE⟩; right
          have hCS (b' : KeyIndState S) (pk sk : Bytes) :
              clearShCrTarget ({ setShCrTarget hst ord pk sk with base := b' } : ShSt S) = { hst with base := b' } := by
            rw [clearShCrTarget_eq_iff] at hClr; cases hst; dsimp only at hClr; rcases hClr with ⟨rfl, rfl, rfl⟩; rfl
          have hTgt (p : Bytes × Bytes) :
              (actImpl true S P (.genSPK u j)).run (setShCrTarget hst ord p.1 p.2) =
              (sampleScalar32 >>= fun spkSk => sampleRandom64 >>= fun rSpk => sampleRandom64 >>= fun rPq =>
                let (bE, bO) := mkSpkBundlePair P j.val uE spkSk rSpk p.1 p.2 rPq
                pure (.bundleResp bO, { setShCrTarget hst ord p.1 p.2 with base :=
                  { hst.base with spkBundles := ((u.val, j.val), bE) :: hst.base.spkBundles } })) := by
            change (if hst.base.spkBundles.length == ord then _ else _) = _
            simp only [hlen, ↓reduceIte]; unfold genSpkTargetKi genSpkTargetGeneric StateT.run
            dsimp only [setShCrTarget]; rw [hany, hf]; rfl
          refine ⟨fun obs => ?_, fun pk sk x hx => ?_⟩
          · have hBs : (rawImpl false S P (.genSPK u j)).run hst =
                (sampleScalar32 >>= fun spkSk => sampleRandom64 >>= fun rSpk =>
                  sampleKemKeyGen P >>= fun p => sampleRandom64 >>= fun rPq =>
                  let (bE, bO) := mkSpkBundlePair P j.val uE spkSk rSpk p.1 p.2 rPq
                  pure (.bundleResp bO, { hst with base :=
                    { hst.base with spkBundles := ((u.val, j.val), bE) :: hst.base.spkBundles } })) := by
              change (liftShCrBase (genSpkBaseKi P u j)).run hst = _
              unfold liftShCrBase genSpkBaseKi genSpkBaseGeneric StateT.run
              simp only [run_bind, run_get, pure_bind, hany, Bool.false_eq_true, ↓reduceIte, hf,
                run_monadLift, monadLift_self, run_set, run_pure, bind_assoc]
            simp only [hTgt, hBs, bind_assoc, pure_bind]
            rw [OracleComp.evalDist_bind_bind_swap (sampleKemKeyGen P) sampleScalar32]
            refine evalDist_bind_congr_of_support _ _ _ fun _ _ => ?_
            rw [OracleComp.evalDist_bind_bind_swap (sampleKemKeyGen P) sampleRandom64]
            exact evalDist_bind_congr_of_support _ _ _ fun _ _ =>
              evalDist_bind_congr_of_support _ _ _ fun _ _ =>
              evalDist_bind_congr_of_support _ _ _ fun _ _ => by rw [hCS]
          · rw [hTgt (pk, sk)] at hx; simp only [mem_support_bind, support_pure, mem_singleton_iff] at hx
            rcases hx with ⟨_, _, _, _, _, _, rfl⟩
            exact ⟨rfl, by dsimp only [clearShCrTarget]; simp [beq_iff_eq.mp hlen]⟩
      · exact Or.inl (hEarly (Or.inl hany))
  · exact Or.inl (nonGen_setTgt P ord q (fun u j h => hG ⟨u, j, h⟩) hst)

private theorem sim_true_eq_false {S : Setup} {α : Type} (P : Primitives) (ord : Nat)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : ShSt S) (hClr : clearShCrTarget hst = hst)
    (hGen : ord < hst.base.spkBundles.length) (pk sk : Bytes) :
    Prod.map id clearShCrTarget <$> (simulateQ (fullAct true S P) oa).run (setShCrTarget hst ord pk sk) =
      (simulateQ (fullRaw S P) oa).run hst := by
  induction oa using OracleComp.inductionOn generalizing hst with
  | pure _ => simp [run_pure, Prod.map, hClr]
  | query_bind q _ ih =>
    cases q with
    | inl _ => simp_rw [simulateQ_run_query_inl, map_bind]; exact bind_congr fun u => ih u hst hClr hGen
    | inr gq =>
      simp_rw [simulateQ_run_query_inr]
      rcases afterGen P ord gq hst hGen with ⟨hStep, hMono⟩
      rw [hStep pk sk, bind_map_left, map_bind]
      exact bind_congr_of_support _ _ _ fun x hx =>
        ih x.1 x.2 (pqxdhKeyInd1KeyShCrCachedImpl_clearFalse S P gq hst hClr x hx) (hMono x hx)

private theorem embed_eq {S : Setup} {α : Type} (P : Primitives) (ord : Nat)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : ShSt S) (hClr : clearShCrTarget hst = hst)
    (obs : α × ShSt S → ProbComp Bool) :
    𝒟[sampleKemKeyGen P >>= fun p =>
      (simulateQ (fullAct true S P) oa).run (setShCrTarget hst ord p.1 p.2) >>= fun x => obs (x.1, clearShCrTarget x.2)] =
    𝒟[(simulateQ (fullRaw S P) oa).run hst >>= obs] := by
  induction oa using OracleComp.inductionOn generalizing hst with
  | pure a =>
    rw [evalDist_bind_congr_of_support _ _ (fun _ => obs (a, hst)) (fun _ _ => by simp [run_pure, hClr]),
      OracleComp.evalDist_bind_const]; simp [run_pure]
  | query_bind q oa ih =>
    by_cases hGen : ord < hst.base.spkBundles.length
    · rw [evalDist_bind_congr_of_support _ _
            (fun _ => (simulateQ (fullRaw S P) (liftM (OracleSpec.query q) >>= oa)).run hst >>= obs)
            (fun ⟨pk, sk⟩ _ => by rw [← sim_true_eq_false P ord _ hst hClr hGen pk sk, bind_map_left]; rfl),
          OracleComp.evalDist_bind_const]
    · cases q with
      | inl _ =>
        simp_rw [simulateQ_run_query_inl, bind_assoc]; rw [OracleComp.evalDist_bind_bind_swap]
        exact evalDist_bind_congr_of_support _ _ _ fun u _ => ih u hst hClr
      | inr gq =>
        simp_rw [simulateQ_run_query_inr, bind_assoc]
        rcases beforeGen P ord gq hst hClr with hL | ⟨hD, hS⟩
        · rw [evalDist_bind_congr_of_support _ _
                (fun p => (rawImpl false S P gq).run hst >>= fun x =>
                  (simulateQ (fullAct true S P) (oa x.1)).run (setShCrTarget x.2 ord p.1 p.2) >>=
                    fun y => obs (y.1, clearShCrTarget y.2))
                (fun ⟨pk, sk⟩ _ => by rw [hL pk sk, bind_map_left]; rfl),
              OracleComp.evalDist_bind_bind_swap]
          exact evalDist_bind_congr_of_support _ _ _ fun x hx =>
            ih x.1 x.2 (pqxdhKeyInd1KeyShCrCachedImpl_clearFalse S P gq hst hClr x hx)
        · rw [evalDist_bind_congr_of_support _ _
                (fun p => (actImpl true S P gq).run (setShCrTarget hst ord p.1 p.2) >>= fun x =>
                  (simulateQ (fullRaw S P) (oa x.1)).run (clearShCrTarget x.2) >>= obs)
                (fun ⟨pk, sk⟩ _ => evalDist_bind_congr_of_support _ _ _ fun x hx => by
                  rcases hS pk sk x hx with ⟨hxS, hxG⟩
                  have hsim := sim_true_eq_false P ord (oa x.1) (clearShCrTarget x.2) (clearShCrTarget_idem x.2) hxG pk sk
                  rw [← hxS] at hsim; rw [← hsim, bind_map_left]; rfl)]
          exact hD (fun x => (simulateQ (fullRaw S P) (oa x.1)).run x.2 >>= obs)

private def ValidRecv {S : Setup} (ord : Nat) (pk sk : Bytes) (hst : ShSt S) : Prop :=
  hst.targetBIdx? = some ord ∧ hst.targetPk = pk ∧ hst.targetSk = sk ∧
  ∀ p, hst.base.spkBundles.reverse[ord]? = some p → p.2.pqspkPk = pk ∧ p.2.pqspkSk = sk

private theorem validStep {S : Setup} (P : Primitives) (ord : Nat) (pk sk : Bytes) (q : KeyIndQuery S)
    (hst : ShSt S) (hV : ValidRecv ord pk sk hst) :
    ∀ x ∈ support ((actImpl true S P q).run hst), ValidRecv ord pk sk x.2 := by
  by_cases hG : ∃ u j, q = .genSPK u j
  · rcases hG with ⟨u, j, rfl⟩; intro x hx
    rcases genSpkAct_supp true P u j hst hx with ⟨hB, hC⟩ | ⟨_, s0, htb, hlen, hT⟩
    · have hne : hst.base.spkBundles.length ≠ ord := by
        rcases hC with h | h | ⟨s0, htb, hne⟩
        · cases h
        · rw [hV.1] at h; cases h
        · rw [hV.1] at htb; cases htb; exact hne
      simp only [liftShCrBase, StateT.run, mem_support_bind, support_pure, mem_singleton_iff] at hB
      rcases hB with ⟨y, hy, rfl⟩
      rcases genSpkBaseKi_supp P u j hst.base y hy with rfl | ⟨_, _, _, _, _, _, _, rfl⟩
      · exact hV
      · refine ⟨hV.1, hV.2.1, hV.2.2.1, fun p hp => ?_⟩
        dsimp only at hp; rw [List.reverse_cons] at hp
        by_cases hlt : ord < hst.base.spkBundles.length
        · rw [List.getElem?_append_left (by simp [hlt])] at hp; exact hV.2.2.2 p hp
        · rw [List.getElem?_eq_none (by simp; omega)] at hp; cases hp
    · rw [hV.1] at htb; cases htb
      rcases genSpkTargetKi_supp P u j hst x hT with rfl | ⟨_, _, _, _, _, rfl⟩
      · exact hV
      · refine ⟨hV.1, hV.2.1, hV.2.2.1, fun p hp => ?_⟩
        dsimp only at hp; rw [List.reverse_cons, List.getElem?_append_right (by simp [hlen])] at hp
        simp only [List.length_reverse, hlen, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp; simp [mkSpkBundlePair, hV.2.1, hV.2.2.1]
  · intro x hx
    have hNG : ∀ u j, q ≠ .genSPK u j := fun u j h => hG ⟨u, j, h⟩
    have hEqH : hst = setShCrTarget (clearShCrTarget hst) ord pk sk := by
      rcases hV with ⟨h1, h2, h3, _⟩; cases hst; dsimp only at h1 h2 h3; subst h1 h2 h3; rfl
    rw [hEqH, nonGen_setTgt P ord q hNG (clearShCrTarget hst) pk sk, support_map, mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases (raw_spkStep P q (clearShCrTarget hst) y hy).2 hNG with hSame | ⟨u0, j0, hMap⟩
    · exact ⟨rfl, rfl, rfl, fun p hp => hV.2.2.2 p (by simpa [setShCrTarget, clearShCrTarget, hSame] using hp)⟩
    · refine ⟨rfl, rfl, rfl, fun p hp => ?_⟩
      dsimp only [Prod.map, id, setShCrTarget] at hp
      rw [hMap, ← List.map_reverse, List.getElem?_map] at hp; dsimp only [clearShCrTarget] at hp
      cases hpr : hst.base.spkBundles.reverse[ord]? with
      | none => rw [hpr] at hp; cases hp
      | some p0 =>
        rw [hpr, Option.map_some, Option.some.injEq] at hp; rcases p0 with ⟨idx0, b0⟩
        subst hp; dsimp only; cases (idx0 == (u0, j0)) <;> exact hV.2.2.2 (idx0, b0) hpr

private theorem genSpkAct_send {S : Setup} (e : Bool) (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv)
    (hst : ShSt S) : ∀ x ∈ support ((genSpkAct e S P u j).run hst),
      x.2.sendCount = hst.sendCount ∧ x.2.initKemRecs = hst.initKemRecs := fun x hx => by
  rcases genSpkAct_supp e P u j hst hx with ⟨hB, _⟩ | ⟨_, _, _, _, hT⟩
  · simp only [liftShCrBase, StateT.run, mem_support_bind, support_pure, mem_singleton_iff] at hB
    rcases hB with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases genSpkTargetKi_supp P u j hst x hT with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨rfl, rfl⟩

private theorem sendStep {S : Setup} (P : Primitives) (q : KeyIndQuery S) (hst : ShSt S) :
    ∀ x ∈ support ((actImpl true S P q).run hst),
      hst.sendCount ≤ x.2.sendCount ∧ (∀ i ∈ x.2.initKemRecs, i ∈ hst.initKemRecs ∨
        (i.sendIdx = hst.sendCount ∧ hst.sendCount < x.2.sendCount)) := by
  by_cases hG : ∃ u j, q = .genSPK u j
  · rcases hG with ⟨u, j, rfl⟩; intro x hx
    rcases genSpkAct_send true P u j hst x hx with ⟨hS, hI⟩; exact ⟨by omega, fun i hi => Or.inl (hI ▸ hi)⟩
  · rw [actImpl_eq_raw true S P q (fun u j h => hG ⟨u, j, h⟩)]; exact pqxdhKeyInd1KeyShCrCachedImpl_sendStep S P q hst

private theorem pauseNone {S : Setup} (P : Primitives) (sIdx : Nat) (gq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : ShSt S) (hLe : hst.sendCount ≤ sIdx) (hNone : tryPauseAct S P sIdx gq cont hst = none) :
    ∀ x ∈ support ((actImpl true S P gq).run hst), x.2.sendCount ≤ sIdx := by
  have hInit (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (skip : Bool)
      (hN : (if skip then none else tryPause2 P KeyIndState.principals (actImpl true S P)
        (preCheckKeyInd S P sid u bu) sid bu (finishKeyIndBase S P sid bu) sIdx cont hst) = none) :
      ∀ x ∈ support ((initStep P sid u bu skip).run hst), x.2.sendCount ≤ sIdx := by
    cases skip
    · simp only [initStep, Bool.false_eq_true, ↓reduceIte] at hN ⊢
      exact runShCrInitiate2_pauseNone P KeyIndState.principals (actImpl true S P) .noneResp
        (preCheckKeyInd S P sid u bu) sid bu (finishKeyIndBase S P sid bu) sIdx cont hst hLe hN
    · simp only [initStep, ↓reduceIte, run_pure, support_pure, mem_singleton_iff]; rintro _ rfl; exact hLe
  cases gq with
  | initPrin u =>
    intro x hx; dsimp only [actImpl, liftKeyIndShCrBase] at hx
    simp only [liftShCrBase, StateT.run, mem_support_bind, support_pure, mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; exact hLe
  | genSPK u j => exact fun x hx => (genSpkAct_send true P u j hst x hx).1 ▸ hLe
  | initiateOPK u i bu => exact hInit (.sendOPK u i) u bu bu.opkB?.isNone hNone
  | initiateNoOPK u i bu => exact hInit (.sendNoOPK u i) u bu bu.opkB?.isSome hNone
  | _ => exact pqxdhKeyIndShCrCachedImpl_pauseNone S P sIdx _ cont hst hLe rfl

private theorem init_pauseSome {S : Setup} (P : Primitives) (sid : SessionId S) (u : Fin S.N_id)
    (bu : PreKeyBundleInput) (ord sIdx : Nat) (pk sk : Bytes)
    (cont : KeyIndResponse → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : ShSt S) (paused : PausedShCrKem S (KeyIndState S)) (hV : ValidRecv ord pk sk hst)
    (hSome : tryPause2 P KeyIndState.principals (actImpl true S P) (preCheckKeyInd S P sid u bu)
      sid bu (finishKeyIndBase S P sid bu) sIdx cont hst = some paused) :
    ∃ (noneOut : KeyIndResponse) (postKem : Bytes → Bytes → ProbComp (KeyIndResponse × ShSt S)),
      (∀ ss ct, paused.resume ss ct = (postKem ss ct >>= fun y => (simulateQ (fullAct true S P) (cont y.1)).run y.2)) ∧
      (∀ obs : KeyIndResponse × ShSt S → ProbComp Bool,
        𝒟[(runShCrInitiate2 P KeyIndState.principals .noneResp (preCheckKeyInd S P sid u bu) sid bu
            (finishKeyIndBase S P sid bu)).run hst >>= obs] =
        𝒟[sampleCoins32 >>= fun r => match P.kemEncaps paused.bundle.pqspkB r with
          | none => obs (noneOut, { hst with sendCount := sIdx + 1 })
          | some (ss, ct) => postKem ss ct >>= obs]) ∧
      (∀ ss ct, ∀ y ∈ support (postKem ss ct),
        ValidRecv ord pk sk y.2 ∧ sIdx < y.2.sendCount ∧
        (∀ i ∈ y.2.initKemRecs, i ∈ hst.initKemRecs ∨
          (i.sendIdx = sIdx ∧ i.pqspkPk = paused.bundle.pqspkB ∧ i.kemCt = ct ∧ i.kemSs = ss))) := by
  unfold tryPause2 at hSome
  cases hpre : preCheckKeyInd S P sid u bu hst.base with
  | none => rw [hpre] at hSome; cases hSome
  | some uInfo =>
    rw [hpre] at hSome; dsimp only at hSome
    cases hsig : checkBundleSigs P hst.base.principals bu
    · rw [hsig] at hSome; simp at hSome
    · rw [hsig] at hSome; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSome
      cases hcnt : (hst.sendCount == sIdx)
      · rw [hcnt] at hSome; simp at hSome
      · rw [hcnt] at hSome; simp only [↓reduceIte, Option.some.injEq] at hSome; subst hSome
        have hsIdx := beq_iff_eq.mp hcnt
        refine ⟨.noneResp, postKem2 sid bu uInfo (finishKeyIndBase S P sid bu) hst, fun _ _ => rfl, ?_, ?_⟩
        · intro obs; unfold runShCrInitiate2 StateT.run postKem2; dsimp only; rw [hpre]; dsimp only
          simp only [hsig, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
          rw [OracleComp.evalDist_bind_bind_swap sampleScalar32 sampleCoins32]
          refine evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
          cases P.kemEncaps bu.pqspkB r with
          | none => simp only [pure_bind, hsIdx]; exact OracleComp.evalDist_bind_const _ _
          | some _ => simp only [bind_map_left]
        · intro ss ct y hy
          unfold postKem2 at hy; simp only [mem_support_bind, support_map, mem_image] at hy
          rcases hy with ⟨ekASk, _, out, hout, rfl⟩
          have hB := applyShCrFinish_bundles KeyIndState.spkBundles sid bu.pqspkB ss ct hst out
            (finishKeyIndBase_spkBundles S P sid bu uInfo ekASk ss ct hst.base out hout)
          have hVy : ValidRecv ord pk sk (applyShCrFinish sid bu.pqspkB ss ct hst out).2 := by
            rcases out with ⟨_, none | _⟩ <;> exact ⟨hV.1, hV.2.1, hV.2.2.1, by rw [hB]; exact hV.2.2.2⟩
          rcases applyShCrFinish_send sid bu.pqspkB ss ct hst out with ⟨hSend, hInit⟩
          exact ⟨hVy, by omega, fun i hi => (hInit i hi).elim Or.inl fun ⟨a, b, c, d⟩ => Or.inr ⟨a.trans hsIdx, b, c, d⟩⟩

private theorem pauseSome {S : Setup} (P : Primitives) (ord sIdx : Nat) (pk sk : Bytes) (gq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hst : ShSt S) (paused : PausedShCrKem S (KeyIndState S)) (hV : ValidRecv ord pk sk hst)
    (hSome : tryPauseAct S P sIdx gq cont hst = some paused) :
    ∃ (noneOut : (keyIndSpec S).Range gq)
      (postKem : Bytes → Bytes → ProbComp ((keyIndSpec S).Range gq × ShSt S)),
      (∀ ss ct, paused.resume ss ct = (postKem ss ct >>= fun y => (simulateQ (fullAct true S P) (cont y.1)).run y.2)) ∧
      (∀ obs : (keyIndSpec S).Range gq × ShSt S → ProbComp Bool,
        𝒟[(actImpl true S P gq).run hst >>= obs] =
        𝒟[sampleCoins32 >>= fun r => match P.kemEncaps paused.bundle.pqspkB r with
          | none => obs (noneOut, { hst with sendCount := sIdx + 1 })
          | some (ss, ct) => postKem ss ct >>= obs]) ∧
      (∀ ss ct, ∀ y ∈ support (postKem ss ct),
        ValidRecv ord pk sk y.2 ∧ sIdx < y.2.sendCount ∧
        (∀ i ∈ y.2.initKemRecs, i ∈ hst.initKemRecs ∨
          (i.sendIdx = sIdx ∧ i.pqspkPk = paused.bundle.pqspkB ∧ i.kemCt = ct ∧ i.kemSs = ss))) := by
  cases gq with
  | initiateOPK u i bu =>
    dsimp only [tryPauseAct, actImpl, pqxdhKeyIndShCrCachedImpl] at hSome ⊢
    cases h : bu.opkB?.isNone <;> rw [h] at hSome
    · simp only [Bool.false_eq_true, ↓reduceIte] at hSome ⊢
      exact init_pauseSome P (.sendOPK u i) u bu ord sIdx pk sk cont hst paused hV hSome
    · simp at hSome
  | initiateNoOPK u i bu =>
    dsimp only [tryPauseAct, actImpl, pqxdhKeyIndShCrCachedImpl] at hSome ⊢
    cases h : bu.opkB?.isSome <;> rw [h] at hSome
    · simp only [Bool.false_eq_true, ↓reduceIte] at hSome ⊢
      exact init_pauseSome P (.sendNoOPK u i) u bu ord sIdx pk sk cont hst paused hV hSome
    · simp at hSome
  | _ => cases hSome

private theorem badPairAt_false {S : Setup} (pred : InitKemRecord S → RecvKemRecord → Bool)
    (ord sIdx : Nat) (hst : ShSt S) (hne : ∀ i ∈ hst.initKemRecs, i.sendIdx ≠ sIdx) :
    badPairAt pred ord sIdx hst = false := by
  unfold badPairAt; cases hst.base.spkBundles.reverse[ord]? with
  | none => rfl
  | some _ => rw [List.any_eq_false]; intro i hi ht; simp only [Bool.and_eq_true, beq_iff_eq] at ht; exact hne i hi ht.1

private theorem post_sIdx_inv {S : Setup} {α : Type} (P : Primitives) (ord sIdx : Nat) (pk sk : Bytes)
    (PR : InitKemRecord S → Prop) (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : ShSt S)
    (hV : ValidRecv ord pk sk hst) (hLt : sIdx < hst.sendCount)
    (hRec : ∀ i ∈ hst.initKemRecs, i.sendIdx = sIdx → PR i) :
    ∀ x ∈ support ((simulateQ (fullAct true S P) oa).run hst),
      ValidRecv ord pk sk x.2 ∧ sIdx < x.2.sendCount ∧ (∀ i ∈ x.2.initKemRecs, i.sendIdx = sIdx → PR i) := by
  induction oa using OracleComp.inductionOn generalizing hst with
  | pure _ => intro x hx; simp only [simulateQ_pure, run_pure, support_pure, mem_singleton_iff] at hx; subst hx; exact ⟨hV, hLt, hRec⟩
  | query_bind q _ ih =>
    cases q with
    | inl _ => intro x hx; rw [simulateQ_run_query_inl, mem_support_bind] at hx; rcases hx with ⟨u, _, hx⟩; exact ih u hst hV hLt hRec x hx
    | inr gq =>
      intro x hx; rw [simulateQ_run_query_inr, mem_support_bind] at hx; rcases hx with ⟨y, hy, hx⟩
      rcases sendStep P gq hst y hy with ⟨hLe, hInit⟩
      exact ih y.1 y.2 (validStep P ord pk sk gq hst hV y hy) (Nat.lt_of_lt_of_le hLt hLe)
        (fun i hi his => (hInit i hi).elim (fun h => hRec i h his) fun _ => by omega) x hx

private theorem stepUntil_le {S : Setup} (P : Primitives) (pred : InitKemRecord S → RecvKemRecord → Bool)
    (ord sIdx : Nat) (pk sk : Bytes) (winObs : Bytes → Bytes → Bytes → Bool × ShSt S → Bool)
    (hWin : ∀ (cpk ct ss : Bytes) (x : Bool × ShSt S), ValidRecv ord pk sk x.2 →
      (∀ i ∈ x.2.initKemRecs, i.sendIdx = sIdx → i.pqspkPk = cpk ∧ i.kemCt = ct ∧ i.kemSs = ss) →
      badPairAt pred ord sIdx x.2 = true → winObs cpk ct ss x = true)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (hst : ShSt S)
    (hV : ValidRecv ord pk sk hst) (hLe : hst.sendCount ≤ sIdx)
    (hILt : ∀ i ∈ hst.initKemRecs, i.sendIdx < hst.sendCount) :
    𝒟[(simulateQ (fullAct true S P) oa).run hst >>= fun x => pure (badPairAt pred ord sIdx x.2)] {true} ≤
    𝒟[stepUntilShCr (actImpl true S P) (tryPauseAct S P sIdx) oa hst >>= fun res =>
      let cpk := match res with | Sum.inl _ => pk | Sum.inr p => p.bundle.pqspkB
      sampleCoins32 >>= fun r => match P.kemEncaps cpk r with
      | none => pure false
      | some (ss, ct) =>
        (match res with | Sum.inl d => pure d | Sum.inr p => p.resume ss ct) >>= fun x => pure (winObs cpk ct ss x)] {true} := by
  induction oa using OracleComp.inductionOn generalizing hst with
  | pure _ =>
    have hne : ∀ i ∈ hst.initKemRecs, i.sendIdx ≠ sIdx := fun i hi => by have := hILt i hi; omega
    simp [run_pure, badPairAt_false pred ord sIdx hst hne, evalDist_pure]
  | query_bind q oa ih =>
    cases q with
    | inl _ => rw [simulateQ_run_query_inl, stepUntilShCr_query_inl, bind_assoc, bind_assoc]; exact bindMono _ _ _ fun u _ => ih u hst hV hLe hILt
    | inr gq =>
      rw [simulateQ_run_query_inr, stepUntilShCr_query_inr, bind_assoc]
      cases hP : tryPauseAct S P sIdx gq oa hst with
      | none =>
        dsimp only; rw [bind_assoc]; refine bindMono _ _ _ fun x hx => ?_
        rcases sendStep P gq hst x hx with ⟨hSL, hI⟩
        exact ih x.1 x.2 (validStep P ord pk sk gq hst hV x hx) (pauseNone P sIdx gq oa hst hLe hP x hx)
          (fun i hi => (hI i hi).elim (fun h => Nat.lt_of_lt_of_le (hILt i h) hSL) fun _ => by omega)
      | some paused =>
        rcases pauseSome P ord sIdx pk sk gq oa hst paused hV hP with ⟨nO, pK, hRes, hD, hPS⟩
        dsimp only
        rw [pure_bind, hD (fun x => (simulateQ (fullAct true S P) (oa x.1)).run x.2 >>= fun y => pure (badPairAt pred ord sIdx y.2))]
        refine bindMono _ _ _ fun r _ => ?_
        cases P.kemEncaps paused.bundle.pqspkB r with
        | none =>
          have hPost := post_sIdx_inv P ord sIdx pk sk (fun _ => False) (oa nO) { hst with sendCount := sIdx + 1 }
            hV (Nat.lt_succ_self _) (fun i hi => by have := hILt i hi; omega)
          rw [evalDist_bind_congr_of_support _ _ (fun _ => (pure false : ProbComp Bool))
            (fun x hx => by rw [badPairAt_false pred ord sIdx x.2 fun i hi heq => (hPost x hx).2.2 i hi heq]),
            OracleComp.evalDist_bind_const]
        | some kemP =>
          rcases kemP with ⟨ss, ct⟩; dsimp only; rw [hRes ss ct, bind_assoc]
          refine bindMono _ _ _ fun y hy => ?_
          rcases hPS ss ct y hy with ⟨hVy, hLty, hIy⟩
          have hRy : ∀ i ∈ y.2.initKemRecs, i.sendIdx = sIdx →
              i.pqspkPk = paused.bundle.pqspkB ∧ i.kemCt = ct ∧ i.kemSs = ss :=
            fun i hi his => (hIy i hi).elim (fun h => by have := hILt i h; omega) fun ⟨_, a, b, c⟩ => ⟨a, b, c⟩
          have hPost := post_sIdx_inv P ord sIdx pk sk
            (fun i => i.pqspkPk = paused.bundle.pqspkB ∧ i.kemCt = ct ∧ i.kemSs = ss) (oa y.1) y.2 hVy hLty hRy
          refine bindMono _ _ _ fun x hx => ?_
          cases hbad : badPairAt pred ord sIdx x.2
          · simp [evalDist_pure]
          · rcases hPost x hx with ⟨hVx, _, hRx⟩; simp [hWin paused.bundle.pqspkB ct ss x hVx hRx hbad]

private theorem sim_cached_comm {S : Setup} (P : Primitives) (A : KeyIndAdversary S) (secb : Bool) :
    (simulateQ (fullRaw S P) A.run).run { base := KeyIndState.empty S secb } =
      Prod.map id (cacheShCrAdvKeys S P) <$>
        (simulateQ (unifLift S + pqxdhKeyInd1KeyShCrImpl false S P) A.run).run { base := KeyIndState.empty S secb } := by
  have h := CommutesRel.simulateQ_add_unif (cacheShCrAdvKeys S P) (rawImpl false S P)
    (pqxdhKeyInd1KeyShCrImpl false S P) (pqxdhKeyInd1KeyShCrCachedImpl_false_commutes_cache S P)
    A.run { base := KeyIndState.empty S secb }
  have hInit : cacheShCrAdvKeys S P { base := KeyIndState.empty S secb } = { base := KeyIndState.empty S secb } := rfl
  unfold CommutesRel at h; rwa [hInit] at h

private theorem sim_eq_cached (S : Setup) (P : Primitives) (A : KeyIndAdversary S)
    (f : ShSt S → Bool) (hf : ∀ h, f (cacheShCrAdvKeys S P h) = f h) :
    (runKeyInd1KeyShCrSim S P A >>= fun w => pure (f w.2.2)) =
      (($ᵗ Bool >>= fun secb => (simulateQ (fullRaw S P) A.run).run { base := KeyIndState.empty S secb } >>=
        fun (b', h) => pure (secb, b', h)) >>= fun w => pure (f w.2.2)) := by
  unfold runKeyInd1KeyShCrSim; simp only [bind_assoc, pure_bind]
  refine bind_congr fun secb => ?_
  rw [sim_cached_comm P A secb, bind_map_left]
  exact bind_congr fun _ => by dsimp only [Prod.map, id]; rw [hf]

private theorem badPairAt_elim {S : Setup} {pred : InitKemRecord S → RecvKemRecord → Bool}
    {ord sIdx : Nat} {pk sk cpk ct ss : Bytes} {hst : ShSt S} (hV : ValidRecv ord pk sk hst)
    (hRec : ∀ i ∈ hst.initKemRecs, i.sendIdx = sIdx → i.pqspkPk = cpk ∧ i.kemCt = ct ∧ i.kemSs = ss)
    (hbad : badPairAt pred ord sIdx hst = true) :
    ∃ i ∈ hst.initKemRecs, ∃ r ∈ hst.recvKemRecs,
      r.pqspkPk = pk ∧ r.pqspkSk = sk ∧ i.pqspkPk = cpk ∧ i.kemCt = ct ∧ i.kemSs = ss ∧ pred i r = true := by
  unfold badPairAt at hbad
  cases hrev : hst.base.spkBundles.reverse[ord]? with
  | none => rw [hrev] at hbad; cases hbad
  | some p =>
    rw [hrev] at hbad; rcases p with ⟨kj, bE⟩; rcases hV.2.2.2 (kj, bE) hrev with ⟨hBpk, hBsk⟩
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hbad
    rcases hbad with ⟨i, hiM, hiI, r, hrM, ⟨hrP, hrS⟩, hp⟩
    rcases hRec i hiM hiI with ⟨hiP, hiC, hiS⟩
    exact ⟨i, hiM, r, hrM, hrP.trans hBpk, hrS.trans hBsk, hiP, hiC, hiS, hp⟩

private theorem sim_pair_le (S : Setup) (P : Primitives) (pred : InitKemRecord S → RecvKemRecord → Bool)
    (winObs : Bytes → Bytes → Bytes → Bytes → Bytes → Bool × ShSt S → Bool)
    (hWin : ∀ (ord sIdx : Nat) (pk sk cpk ct ss : Bytes) (x : Bool × ShSt S), ValidRecv ord pk sk x.2 →
      (∀ i ∈ x.2.initKemRecs, i.sendIdx = sIdx → i.pqspkPk = cpk ∧ i.kemCt = ct ∧ i.kemSs = ss) →
      badPairAt pred ord sIdx x.2 = true → winObs pk sk cpk ct ss x = true)
    (ord sIdx : Nat) (A : KeyIndAdversary S) :
    𝒟[runKeyInd1KeyShCrSim S P A >>= fun (_, _, h) => pure (badPairAt pred ord sIdx h)] {true} ≤
      𝒟[sampleKemKeyGen P >>= fun (pk, sk) => $ᵗ Bool >>= fun secb =>
        stepUntilShCr (actImpl true S P) (tryPauseAct S P sIdx) A.run
          (setShCrTarget ({ base := KeyIndState.empty S secb } : ShSt S) ord pk sk) >>= fun res =>
        let cpk := match res with | Sum.inl _ => pk | Sum.inr p => p.bundle.pqspkB
        sampleCoins32 >>= fun r => match P.kemEncaps cpk r with
        | none => pure false
        | some (ss, ct) =>
          (match res with | Sum.inl d => pure d | Sum.inr p => p.resume ss ct) >>= fun x =>
          pure (winObs pk sk cpk ct ss x)] {true} := by
  rw [sim_eq_cached S P A (badPairAt pred ord sIdx) (fun _ => rfl)]; simp only [bind_assoc, pure_bind]
  have hEmb :
      𝒟[$ᵗ Bool >>= fun secb => (simulateQ (fullRaw S P) A.run).run { base := KeyIndState.empty S secb } >>=
          fun x => pure (badPairAt pred ord sIdx x.2)] =
      𝒟[$ᵗ Bool >>= fun secb => sampleKemKeyGen P >>= fun p =>
          (simulateQ (fullAct true S P) A.run).run (setShCrTarget { base := KeyIndState.empty S secb } ord p.1 p.2) >>=
          fun x => pure (badPairAt pred ord sIdx x.2)] :=
    evalDist_bind_congr_of_support _ _ _ fun secb _ =>
      (embed_eq P ord A.run { base := KeyIndState.empty S secb } rfl (fun x => pure (badPairAt pred ord sIdx x.2))).symm
  rw [hEmb, OracleComp.evalDist_bind_bind_swap]
  refine bindMono _ _ _ fun ⟨pk, sk⟩ _ => bindMono _ _ _ fun secb _ =>
    stepUntil_le P pred ord sIdx pk sk (winObs pk sk) (hWin ord sIdx pk sk) A.run
      (setShCrTarget ({ base := KeyIndState.empty S secb } : ShSt S) ord pk sk)
      ⟨rfl, rfl, rfl, fun _ hp => by simp [setShCrTarget, KeyIndState.empty] at hp⟩
      (Nat.zero_le _) (fun _ hi => by simp [setShCrTarget] at hi)

private theorem shcrAt_le (S : Setup) (P : Primitives) (ord sIdx : Nat) (A : KeyIndAdversary S) :
    (𝒟[runKeyInd1KeyShCrSim S P A >>= fun (_, _, h) => pure (badPairAt (isKemShCrPair P) ord sIdx h)] {true}).toReal ≤
      (𝒟[kemShCrExpProb P (choosePkAct S P ord sIdx A)] {true}).toReal := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (le_trans (sim_pair_le S P (isKemShCrPair P)
    (fun pk sk cpk ct ss x =>
      let ct' := extractCollidingKemCt P pk sk cpk ct ss x.2.recvKemRecs
      decide (P.kemDecaps sk ct' = some ss) && decide (ct' ≠ ct ∨ cpk ≠ pk))
    (fun _ _ pk sk cpk ct ss x hVx hRx hbad => by
      rcases badPairAt_elim hVx hRx hbad with ⟨i, _, r, hr, hpk, hsk, hipk, hict, hiss, hp⟩
      exact extractCollidingKemCt_wins_of_mem_recvRecs P pk sk cpk ct ss x.2.recvKemRecs i r hr hsk hpk hipk hict hiss hp)
    ord sIdx A) ?_)
  unfold kemShCrExpProb choosePkAct shcrChoosePkGenericAt; simp only [bind_assoc, pure_bind]
  refine bindMono _ _ _ fun ⟨pk, sk⟩ _ => bindMono _ _ _ fun _ _ => bindMono _ _ _ fun res _ => bindMono _ _ _ fun r _ => ?_
  cases res with
  | inl _ => cases P.kemEncaps pk r <;> simp only [pure_bind, le_rfl]
  | inr p =>
    cases P.kemEncaps p.bundle.pqspkB r with
    | none => exact le_rfl
    | some _ => dsimp only; rw [bind_assoc]; exact bindMono _ _ _ fun _ _ => by simp only [pure_bind, le_rfl]

/-! ## `PrimBaseSpec` equivalence and active `KemShCr` union bound -/

private theorem validEc_step (e : Bool) (S : Setup) (P : Primitives) (gq : KeyIndQuery S)
    (hst : ShSt S) (hV : ValidKeyIndEcC S P hst.base) :
    ∀ x ∈ support ((actImpl e S P gq).run hst),
      ValidKeyIndEcC S P x.2.base ∧ x.2.recvKemRecs.length ≤ hst.recvKemRecs.length + 1 := by
  by_cases hG : ∃ u j, gq = .genSPK u j
  · rcases hG with ⟨u, j, rfl⟩; intro x hx
    rcases genSpkAct_supp e P u j hst hx with ⟨hB, _⟩ | ⟨_, _, _, _, hT⟩
    · exact pqxdhKeyInd1KeyShCrCachedImpl_validKeyIndEc_and_recvKemRecs false S P (.genSPK u j) hst hV x hB
    · rcases genSpkTargetKi_supp P u j hst x hT with rfl | ⟨_, _, _, _, hFr, rfl⟩
      · exact ⟨hV, by simp⟩
      · exact ⟨⟨⟨hV.1.1, (validSpkBundles_cons S u j _ hst.base.spkBundles hV.1.2.1 hFr).1,
          hV.1.2.2.1, hV.1.2.2.2⟩, hV.2⟩, by simp⟩
  · rw [actImpl_eq_raw e S P gq (fun u j h => hG ⟨u, j, h⟩)]
    exact pqxdhKeyInd1KeyShCrCachedImpl_validKeyIndEc_and_recvKemRecs e S P gq hst hV

private theorem sim_actPrim (e : Bool) (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (gq : KeyIndQuery S) (hst : ShSt S) (hV : ValidKeyIndEcC S P hst.base) :
    simulateQ (primBaseImpl P) ((actPrim e S gq).run hst) = (actImpl e S P gq).run hst := by
  cases gq with
  | initPrin u => exact simulateQ_liftShCrBasePrim P _ _ hst (simulateQ_pqxdhKeyIndImpl1KeyRoPrim_initPrin S P u hst.base)
  | genSPK u j =>
    rcases validKeyIndEc_lengths_le S P hst.base hV.1 with ⟨hPr, hSp, hOp, hSe⟩
    dsimp only [actPrim, pqxdhKeyIndShCrActivePrimImpl1Key, actImpl, runKeyIndShCrActiveGenSPKPrim, genSpkAct, StateT.run]
    have hBs : simulateQ (primBaseImpl P) ((liftShCrBasePrim (pqxdhKeyIndImplPrim true S (.genSPK u j))).run hst) =
        (liftShCrBase (genSpkBaseKi P u j)).run hst := by
      rw [simulateQ_liftShCrBasePrim P _ _ hst (simulateQ_pqxdhKeyIndImplPrim true S P hP
        (.genSPK u j) hst.base hPr hSp hOp hSe (validKeyIndResp_length_le S hst.base hV.2.2) hV.2.1)]; rfl
    split_ifs
    · exact hBs
    · cases hst.targetBIdx? with
      | none => exact hBs
      | some _ => dsimp only; split_ifs <;> [exact simulateQ_genSpkTargetKeyIndPrim S P u j hst; exact hBs]
  | _ =>
    dsimp only [actPrim, pqxdhKeyIndShCrActivePrimImpl1Key, actImpl]
    exact simulateQ_pqxdhKeyIndShCrPrimImpl e S P hP _ hst hV

private def toPaused {S : Setup} (P : Primitives) (d : PausedShCrData S) : PausedShCrKem S (KeyIndState S) where
  bundle := d.bundle
  resume := fun ss ct =>
    postKem2 d.sid d.bundle d.uEntry (finishKeyIndBase S P d.sid d.bundle) d.hst ss ct >>= fun y =>
      (simulateQ (fullAct true S P) (d.cont y.1)).run y.2

private theorem map_toPaused (S : Setup) (P : Primitives) (sIdx : Nat) (gq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range gq → OracleComp (unifSpec + keyIndSpec S) Bool) (hst : ShSt S) :
    (tryPauseKeyIndQueryData S P sIdx gq cont hst).map (toPaused P) = tryPauseAct S P sIdx gq cont hst := by
  cases gq with
  | initiateOPK u i bu =>
    dsimp only [tryPauseKeyIndQueryData, tryPauseKeyIndBranch, tryPauseAct, tryPause2]
    cases bu.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases preCheckKeyInd S P (.sendOPK u i) u bu hst.base with | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    · rfl
  | initiateNoOPK u i bu =>
    dsimp only [tryPauseKeyIndQueryData, tryPauseKeyIndBranch, tryPauseAct, tryPause2]
    cases bu.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases preCheckKeyInd S P (.sendNoOPK u i) u bu hst.base with | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    · rfl
  | _ => rfl

private theorem sim_runFuel (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (hst : ShSt S) (fuel : Nat)
    (hV : ValidKeyIndEcC S P hst.base) (hb : IsQueryBoundP oa (fun q => isGameQuery q = true) fuel) :
    simulateQ (primBaseImpl P) (runWithFuelKeyInd1KeyActiveShCrPrim S oa hst fuel) =
      (simulateQ (fullAct true S P) oa).run hst := by
  induction oa using OracleComp.inductionOn generalizing hst fuel with
  | pure _ => simp [runWithFuelKeyInd1KeyActiveShCrPrim]
  | query_bind q _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hb
    cases q with
    | inl _ =>
      rcases hb with ⟨_, hC⟩; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at hC
      simp only [runWithFuelKeyInd1KeyActiveShCrPrim, construct_query_bind, simulateQ_bind, simulateQ_embedUnif,
        run_bind, QueryImpl.simulateQ_add_query_left, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        run_monadLift, monadLift_self, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u hst fuel hV (hC u)
    | inr gq =>
      rcases hb with ⟨hA | _, hC⟩; · exact False.elim (hA rfl)
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [isGameQuery, ↓reduceIte, Nat.add_sub_cancel] at hC
        simp only [runWithFuelKeyInd1KeyActiveShCrPrim, construct_query_bind, simulateQ_bind,
          sim_actPrim true S P hP gq hst hV, run_bind, QueryImpl.simulateQ_add_query_right]
        exact bind_congr_of_support _ _ _ fun x hx => ih x.1 x.2 f (validEc_step true S P gq hst hV x hx).1 (hC x.1)

private theorem sim_validEc (e : Bool) (S : Setup) (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (hst : ShSt S) (fuel : Nat)
    (hV : ValidKeyIndEcC S P hst.base) (hb : IsQueryBoundP oa (fun q => isGameQuery q = true) fuel) :
    ∀ x ∈ support ((simulateQ (fullAct e S P) oa).run hst),
      ValidKeyIndEcC S P x.2.base ∧ x.2.recvKemRecs.length ≤ hst.recvKemRecs.length + fuel := by
  induction oa using OracleComp.inductionOn generalizing hst fuel with
  | pure _ => intro x hx; simp only [simulateQ_pure, run_pure, support_pure, mem_singleton_iff] at hx; subst hx; exact ⟨hV, Nat.le_add_right _ _⟩
  | query_bind q _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hb
    cases q with
    | inl _ =>
      rcases hb with ⟨_, hC⟩; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at hC
      intro x hx; rw [simulateQ_run_query_inl, mem_support_bind] at hx; rcases hx with ⟨u, _, hx⟩; exact ih u hst fuel hV (hC u) x hx
    | inr gq =>
      rcases hb with ⟨hA | _, hC⟩; · exact False.elim (hA rfl)
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [isGameQuery, ↓reduceIte, Nat.add_sub_cancel] at hC
        intro x hx; rw [simulateQ_run_query_inr, mem_support_bind] at hx; rcases hx with ⟨y, hy, hx⟩
        have ⟨hVy, _⟩ := validEc_step e S P gq hst hV y hy
        have ⟨hVx, _⟩ := ih y.1 y.2 f hVy (hC y.1) x hx; exact ⟨hVx, by omega⟩

private theorem sim_stepUntil (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (sIdx : Nat) (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (hst : ShSt S) (fuel : Nat)
    (hV : ValidKeyIndEcC S P hst.base) (hb : IsQueryBoundP oa (fun q => isGameQuery q = true) fuel) :
    (Sum.map id (toPaused P) <$> simulateQ (primBaseImpl P) (stepUntilShCrFuelKeyInd1KeyActivePrim S sIdx oa hst fuel) =
      stepUntilShCr (actImpl true S P) (tryPauseAct S P sIdx) oa hst) ∧
    (∀ res ∈ support (simulateQ (primBaseImpl P) (stepUntilShCrFuelKeyInd1KeyActivePrim S sIdx oa hst fuel)),
      match res with
      | Sum.inl d => d.2.recvKemRecs.length ≤ hst.recvKemRecs.length + fuel
      | Sum.inr d => ValidPausedShCrData S P (hst.recvKemRecs.length + fuel) d) := by
  induction oa using OracleComp.inductionOn generalizing hst fuel with
  | pure _ =>
    refine ⟨by simp [stepUntilShCrFuelKeyInd1KeyActivePrim, stepUntilShCr], fun res hres => ?_⟩
    simp only [stepUntilShCrFuelKeyInd1KeyActivePrim, construct_pure, simulateQ_pure, support_pure, mem_singleton_iff] at hres
    subst hres; exact Nat.le_add_right _ _
  | query_bind q oa ih =>
    rw [isQueryBoundP_query_bind_iff] at hb
    cases q with
    | inl _ =>
      rcases hb with ⟨_, hC⟩; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at hC
      refine ⟨?_, fun res hres => ?_⟩
      · rw [stepUntilShCr_query_inl]
        simp only [stepUntilShCrFuelKeyInd1KeyActivePrim, construct_query_bind, simulateQ_bind, simulateQ_embedUnif, map_bind]
        exact bind_congr fun u => (ih u hst fuel hV (hC u)).1
      · simp only [stepUntilShCrFuelKeyInd1KeyActivePrim, construct_query_bind, simulateQ_bind, simulateQ_embedUnif, mem_support_bind] at hres
        rcases hres with ⟨u, _, hres⟩; exact (ih u hst fuel hV (hC u)).2 res hres
    | inr gq =>
      rcases hb with ⟨hA | _, hC⟩; · exact False.elim (hA rfl)
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [isGameQuery, ↓reduceIte, Nat.add_sub_cancel] at hC
        have hT := simulateQ_tryPauseKeyIndQueryPrim S P sIdx gq oa hst hV
        have hM := map_toPaused S P sIdx gq oa hst
        refine ⟨?_, fun res hres => ?_⟩
        · rw [stepUntilShCr_query_inr]
          simp only [stepUntilShCrFuelKeyInd1KeyActivePrim, construct_query_bind, simulateQ_bind, hT, pure_bind, ← hM]
          cases tryPauseKeyIndQueryData S P sIdx gq oa hst with
          | some _ => simp [simulateQ_pure]
          | none =>
            simp only [Option.map_none, simulateQ_bind, sim_actPrim true S P hP gq hst hV, map_bind]
            exact bind_congr_of_support _ _ _ fun x hx => (ih x.1 x.2 f (validEc_step true S P gq hst hV x hx).1 (hC x.1)).1
        · simp only [stepUntilShCrFuelKeyInd1KeyActivePrim, construct_query_bind, simulateQ_bind, hT, pure_bind] at hres
          cases hd : tryPauseKeyIndQueryData S P sIdx gq oa hst with
          | some d =>
            rw [hd] at hres; simp only [simulateQ_pure, support_pure, mem_singleton_iff] at hres; subst hres
            rcases tryPauseKeyIndQueryData_some_props S P sIdx gq oa hst d hd with ⟨hh, hsid, hfr, hcb⟩
            exact ⟨hh ▸ hV, hsid, hfr, f, by rw [hh]; omega, hcb f hC⟩
          | none =>
            rw [hd] at hres; simp only [simulateQ_bind, sim_actPrim true S P hP gq hst hV, mem_support_bind] at hres
            rcases hres with ⟨x, hx, hres⟩
            have ⟨hVx, _⟩ := validEc_step true S P gq hst hV x hx
            have hih := (ih x.1 x.2 f hVx (hC x.1)).2 res hres
            cases res with
            | inl _ => omega
            | inr _ => rcases hih with ⟨a, b, c, f', _, hc⟩; exact ⟨a, b, c, f', by omega, hc⟩

private theorem exp_at_eq (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (b : QueryBudget) (ord sIdx : Nat) (A : BoundedAdv (KeyIndAdversary S) b) :
    kemShCrExp P (redAt (some ord) sIdx S b A) =
      kemShCrExpProb P (choosePkAct S P ord sIdx A.1) := by
  unfold kemShCrExp redAt shcrReductionKeyInd1KeyActiveAt kemShCrExpProb choosePkAct shcrChoosePkGenericAt
    choosePkKeyInd1KeyActivePrimAt findCollisionKeyInd1KeyActivePrim
  dsimp only; congr 1; ext ⟨pk, sk⟩
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_embedUnif, bind_assoc, pure_bind]
  refine bind_congr fun secb => ?_
  let st0 : ShSt S := { base := KeyIndState.empty S secb, targetBIdx? := some ord, targetPk := pk, targetSk := sk }
  have hV0 : ValidKeyIndEcC S P st0.base := ⟨validEcLists_nil S, (fun _ h => False.elim (List.not_mem_nil h)), validKeyIndResp_empty S secb⟩
  have ⟨hSim, hSup⟩ := sim_stepUntil S P hP sIdx A.1.run st0 b.q_total hV0 A.2.2.2.2.1
  rw [← hSim, bind_map_left]; refine bind_congr_of_support _ _ _ fun res hres => ?_
  have hVR := hSup res hres; simp only [st0, List.length_nil, Nat.zero_add] at hVR
  cases res with
  | inl done =>
    dsimp only [Sum.map, Sum.elim, Function.comp_def, id] at hVR ⊢; congr 1; ext r
    cases hE : P.kemEncaps pk r with
    | none => rfl
    | some p =>
      rcases p with ⟨ss, ct⟩; dsimp only
      rw [pure_bind, simulateQ_extractCollidingKemCtPrim b.q_total P pk sk pk ct ss done.2.recvKemRecs hVR, pure_bind]
      exact kemShCrWin_pure_eq_of_cwf P hP hE
  | inr d =>
    dsimp only [Sum.map, Sum.elim, Function.comp_def, toPaused] at hVR ⊢; congr 1; ext r
    cases hE : P.kemEncaps d.bundle.pqspkB r with
    | none => rfl
    | some p =>
      rcases p with ⟨ss, ct⟩; dsimp only; rcases hVR with ⟨hVd, hSid, hFr, f, _, hC⟩
      have hSR : simulateQ (primBaseImpl P) (resumePausedKeyInd1KeyActivePrim S b.q_total d ss ct) = (toPaused P d).resume ss ct := by
        unfold resumePausedKeyInd1KeyActivePrim toPaused; dsimp only
        rw [simulateQ_bind, simulateQ_postKemKeyIndPrim S P d.sid d.bundle d.uEntry d.hst ss ct hVd]
        exact bind_congr_of_support _ _ _ fun y hy => sim_runFuel S P hP (d.cont y.1) y.2 b.q_total
          (postKem2_validKeyIndEc_and_recvKemRecs S P d.sid hSid d.bundle d.uEntry d.hst ss ct hVd hFr y hy).1 ((hC y.1).mono (by omega))
      rw [simulateQ_bind, hSR, bind_assoc, bind_assoc]
      refine bind_congr_of_support ((toPaused P d).resume ss ct) _ _ fun z hz => ?_
      have hRZ : z.2.recvKemRecs.length ≤ b.q_total := by
        unfold toPaused at hz; dsimp only at hz; rw [mem_support_bind] at hz; rcases hz with ⟨y, hy, hz⟩
        have ⟨hVy, hRy⟩ := postKem2_validKeyIndEc_and_recvKemRecs S P d.sid hSid d.bundle d.uEntry d.hst ss ct hVd hFr y hy
        have ⟨_, hRz⟩ := sim_validEc true S P (d.cont y.1) y.2 f hVy (hC y.1) z hz; rw [hRy] at hRz; omega
      rw [simulateQ_extractCollidingKemCtPrim b.q_total P pk sk d.bundle.pqspkB ct ss z.2.recvKemRecs hRZ, pure_bind]
      exact kemShCrWin_pure_eq_of_cwf P hP hE

private theorem sum_div_mod (n m : Nat) (hm : 0 < m) (f : Nat → Nat → ℝ) :
    (∑ idx ∈ Finset.range (n * m), f (idx / m) (idx % m)) = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, f i j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]; congr 1
    refine Finset.sum_congr rfl fun j hj => ?_; have hj' := Finset.mem_range.mp hj
    rw [Nat.add_comm (k * m) j, Nat.add_mul_div_right j k hm, Nat.div_eq_of_lt hj',
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']

private def OnlineInv {S : Setup} (hst : ShSt S) : Prop :=
  (∀ i ∈ hst.initKemRecs, i.sendIdx < hst.sendCount) ∧
  (∀ r ∈ hst.recvKemRecs, ∃ p ∈ hst.base.spkBundles, r.pqspkPk = p.2.pqspkPk ∧ r.pqspkSk = p.2.pqspkSk)

private theorem onlineStep {S : Setup} (P : Primitives) (q : KeyIndQuery S) (hst : ShSt S) (hInv : OnlineInv hst) :
    let d := if isKeyIndOnlineQuery (.inr q) then 1 else 0
    ∀ x ∈ support ((rawImpl false S P q).run hst), OnlineInv x.2 ∧ x.2.sendCount ≤ hst.sendCount + d := by
  intro d x hx; rcases hInv with ⟨hILt, hRecv⟩
  have hBStep := (raw_spkStep P q hst x hx).1
  let MidP (w : ShSt S) : Prop := w.sendCount ≤ hst.sendCount + d ∧ (∀ i ∈ w.initKemRecs, i.sendIdx < w.sendCount) ∧
    (∀ r ∈ w.recvKemRecs, r ∈ hst.recvKemRecs ∨
      ∃ p ∈ w.base.spkBundles, r.pqspkPk = p.2.pqspkPk ∧ r.pqspkSk = p.2.pqspkSk)
  suffices hM : MidP x.2 by
    refine ⟨⟨hM.2.1, fun r hr => (hM.2.2 r hr).elim (fun hOld => ?_) id⟩, hM.1⟩
    rcases hRecv r hOld with ⟨p, hp, hpk, hsk⟩
    rcases hBStep with (heq | ⟨u, j, heq⟩) | ⟨e, heq⟩
    · exact ⟨p, heq ▸ hp, hpk, hsk⟩
    · refine ⟨_, heq ▸ List.mem_map_of_mem hp, ?_⟩
      rcases p with ⟨idx, b⟩; dsimp only at hpk hsk ⊢; split_ifs <;> exact ⟨hpk, hsk⟩
    · exact ⟨p, heq ▸ List.mem_cons_of_mem e hp, hpk, hsk⟩
  have hLift {R : Type} (m : StateT (KeyIndState S) ProbComp R) (w : R × ShSt S)
      (hw : w ∈ support ((liftShCrBase m).run hst)) : MidP w.2 := by
    simp only [liftShCrBase, StateT.run, mem_support_bind, support_pure, mem_singleton_iff] at hw
    rcases hw with ⟨_, _, rfl⟩; exact ⟨Nat.le_add_right _ _, hILt, fun _ hr => Or.inl hr⟩
  have hInit (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput) (skip : Bool) (hd1 : d = 1)
      (w : KeyIndResponse × ShSt S) (hw : w ∈ support ((initStep P sid u bu skip).run hst)) : MidP w.2 := by
    cases skip
    · simp only [initStep, Bool.false_eq_true, ↓reduceIte] at hw
      rcases mem_support_runShCrInitiate2 P KeyIndState.principals .noneResp
        (preCheckKeyInd S P sid u bu) sid bu (finishKeyIndBase S P sid bu) hst w hw with
        ⟨rfl, _⟩ | ⟨_, _, _, rfl | ⟨_, ss, ct, out, _, rfl⟩⟩
      · exact ⟨Nat.le_add_right _ _, hILt, fun _ hr => Or.inl hr⟩
      · exact ⟨by dsimp only; omega, fun i hi => Nat.lt_succ_of_lt (hILt i hi), fun _ hr => Or.inl hr⟩
      · rcases applyShCrFinish_send sid bu.pqspkB ss ct hst out with ⟨hS, hI⟩
        have hR : (applyShCrFinish sid bu.pqspkB ss ct hst out).2.recvKemRecs = hst.recvKemRecs := by
          unfold applyShCrFinish; cases out.2 <;> rfl
        exact ⟨by omega, fun i hi => (hI i hi).elim (fun h => by have := hILt i h; omega) fun _ => by omega,
          fun _ hr => Or.inl (hR ▸ hr)⟩
    · simp only [initStep, ↓reduceIte, run_pure, support_pure, mem_singleton_iff] at hw; subst hw
      exact ⟨Nat.le_add_right _ _, hILt, fun _ hr => Or.inl hr⟩
  revert hx
  cases q with
  | initPrin _ | genSPK _ _ => exact hLift _ x
  | initiateOPK u i bu => exact hInit (.sendOPK u i) u bu bu.opkB?.isNone rfl x
  | initiateNoOPK u i bu => exact hInit (.sendNoOPK u i) u bu bu.opkB?.isSome rfl x
  | acceptOPK k j _ hdr | acceptNoOPK k j _ hdr =>
    intro hw
    simp only [rawImpl, pqxdhKeyInd1KeyShCrCachedImpl, pqxdhKeyIndShCrCachedImpl, runShCrAcceptGeneric, run_bind,
      mem_support_bind] at hw
    rcases hw with ⟨y, hy, hw⟩
    simp only [liftShCrBase, StateT.run, mem_support_bind, support_pure, mem_singleton_iff] at hy
    rcases hy with ⟨z, _, rfl⟩
    rcases mem_support_recordAcceptKemGeneric P KeyIndState.spkBundles isNoneKeyIndResp k j hdr z.1
      { hst with base := z.2 } x hw with rfl | ⟨idxP, bE, _, hf, _, rfl⟩
    · exact ⟨Nat.le_add_right _ _, hILt, fun _ hr => Or.inl hr⟩
    · exact ⟨Nat.le_add_right _ _, hILt, fun r hr =>
        (List.mem_cons.mp hr).elim (fun h => Or.inr ⟨(idxP, bE), h ▸ List.mem_of_find?_eq_some hf, h ▸ rfl, h ▸ rfl⟩) Or.inl⟩
  | _ => exact hLift _ x

private theorem onlineInv {α : Type} {S : Setup} (P : Primitives) (oa : OracleComp (unifSpec + keyIndSpec S) α)
    (hst : ShSt S) (n : Nat) (hInv : OnlineInv hst) (hOn : oa.IsQueryBoundP isKeyIndOnlineQuery n) :
    ∀ x ∈ support ((simulateQ (fullRaw S P) oa).run hst), OnlineInv x.2 ∧ x.2.sendCount ≤ hst.sendCount + n := by
  induction oa using OracleComp.inductionOn generalizing hst n with
  | pure _ => intro x hx; simp only [simulateQ_pure, run_pure, support_pure, mem_singleton_iff] at hx; subst hx; exact ⟨hInv, Nat.le_add_right _ _⟩
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hOn; rcases hOn with ⟨hCan, hC⟩
    cases t with
    | inl uq =>
      intro x hx; rw [simulateQ_run_query_inl, mem_support_bind] at hx; rcases hx with ⟨u, _, hx⟩
      have hCU := hC u; simp only [show ¬ isKeyIndOnlineQuery (S := S) (.inl uq) from id, ↓reduceIte] at hCU
      exact ih u hst n hInv hCU x hx
    | inr gq =>
      intro x hx; rw [simulateQ_run_query_inr, mem_support_bind] at hx; rcases hx with ⟨y, hy, hx⟩
      rcases onlineStep P gq hst hInv y hy with ⟨hInvy, hSy⟩
      by_cases hq : isKeyIndOnlineQuery (.inr gq)
      · have hn : 0 < n := hCan.resolve_left (not_not.mpr hq)
        have hCY := hC y.1; simp only [hq, ↓reduceIte] at hSy hCY
        rcases ih y.1 y.2 (n - 1) hInvy hCY x hx with ⟨hIx, _⟩; exact ⟨hIx, by omega⟩
      · have hCY := hC y.1; simp only [hq, ↓reduceIte] at hSy hCY
        rcases ih y.1 y.2 n hInvy hCY x hx with ⟨hIx, _⟩; exact ⟨hIx, by omega⟩

private theorem flat_sum_le (S : Setup) (P : Primitives) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)
    (pred : InitKemRecord S → RecvKemRecord → Bool) (statP : List (InitKemRecord S) → List RecvKemRecord → Bool)
    (hDef : ∀ (is : List (InitKemRecord S)) (rs : List RecvKemRecord), statP is rs = true →
      ∃ idx < S.N_spk_tot * S.N_send_tot, ∃ i ∈ is, i.sendIdx = idx % S.N_send_tot ∧ ∃ r ∈ rs, pred i r = true) :
    let n_spk := activeSpkCount S b.q_on; let n_send := activeSendCount S b.q_on
    (𝒟[runKeyInd1KeyShCrSim S P A.1 >>= fun (_, _, h) => pure (statP h.initKemRecs h.recvKemRecs)] {true}).toReal ≤
      ∑ idx ∈ Finset.range (n_spk * n_send),
        (𝒟[runKeyInd1KeyShCrSim S P A.1 >>= fun (_, _, h) => pure (badPairAt pred (idx / n_send) (idx % n_send) h)] {true}).toReal := by
  intro n_spk n_send
  refine le_trans ?_ (toReal_any_range_le_sum (runKeyInd1KeyShCrSim S P A.1) (n_spk * n_send)
    (fun idx (_, _, h) => badPairAt pred (idx / n_send) (idx % n_send) h))
  rw [sim_eq_cached S P A.1 (fun h => statP h.initKemRecs h.recvKemRecs) (fun _ => rfl),
      sim_eq_cached S P A.1 (fun h => (List.range (n_spk * n_send)).any
        fun idx => badPairAt pred (idx / n_send) (idx % n_send) h) (fun _ => rfl)]
  refine toReal_bind_bool_mono_of_support _ _ _ fun w hw hBad => ?_
  simp only [mem_support_bind, support_pure, mem_singleton_iff] at hw
  rcases hw with ⟨secb, _, ⟨b', hst⟩, hx, rfl⟩
  have hSpkAct : hst.base.spkBundles.length ≤ n_spk := by
    have hx' := hx; rw [sim_cached_comm P A.1 secb, support_map] at hx'
    rcases hx' with ⟨⟨b0, h0⟩, hh0, hEq⟩
    have hMem : (secb, b0, h0) ∈ support (runKeyInd1KeyShCrSim S P A.1) := by
      unfold runKeyInd1KeyShCrSim; simp only [mem_support_bind, support_pure, mem_singleton_iff]
      exact ⟨secb, by simp, (b0, h0), hh0, rfl⟩
    have hL := (keyIndActiveLengths_of_runKeyInd1KeyShCrSim S P b A _ hMem).spkBundles_le
    rw [← (Prod.mk.inj hEq).2]; exact hL
  rcases onlineInv P A.1.run { base := KeyIndState.empty S secb } b.q_on
      ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
      A.2.2.2.2.2 (b', hst) hx with ⟨⟨hILt, hRecv⟩, hSF⟩
  have hSLen : hst.sendCount ≤ b.q_on := by simpa using hSF
  rcases hDef hst.initKemRecs hst.recvKemRecs hBad with ⟨idx, hlt, i, hiM, him, r, hrM, hpr⟩
  have hiSt : i.sendIdx < S.N_send_tot := him ▸ Nat.mod_lt idx (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt)
  have hiAct : i.sendIdx < n_send := Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le (hILt i hiM) hSLen, hiSt⟩
  have hm : 0 < n_send := Nat.lt_of_le_of_lt (Nat.zero_le _) hiAct
  rcases hRecv r hrM with ⟨p, hp, hrP, hrS⟩
  rcases List.mem_iff_getElem.mp (List.mem_reverse.mpr hp) with ⟨ord, hOrd, hGet⟩
  have hOrdAct : ord < n_spk := Nat.lt_of_lt_of_le (by simpa using hOrd) hSpkAct
  have hIdxLt : ord * n_send + i.sendIdx < n_spk * n_send := by
    have := Nat.mul_le_mul_right n_send hOrdAct; rw [Nat.add_one_mul] at this; omega
  rw [List.any_eq_true]; refine ⟨ord * n_send + i.sendIdx, List.mem_range.mpr hIdxLt, ?_⟩
  rw [Nat.add_comm (ord * n_send) i.sendIdx, Nat.add_mul_div_right i.sendIdx ord hm,
    Nat.div_eq_of_lt hiAct, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiAct]
  unfold badPairAt; rw [List.getElem?_eq_getElem hOrd, hGet]; rcases p with ⟨kj, bE⟩
  dsimp only at hrP hrS ⊢; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨i, hiM, rfl, r, hrM, ⟨hrP, hrS⟩, hpr⟩

/-- Active creation-order union bound on `badKemShCrProbKeyInd1Key` via `shcrReductionKeyInd1KeyActive`. -/
theorem badKemShCrProbKeyInd1Key_le_kemShCr_active (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    badKemShCrProbKeyInd1Key S P A.1 ≤
      ((activeSpkCount S b.q_on * activeSendCount S b.q_on : Nat) : ℝ) *
        KemShCrReal P (shcrReductionKeyInd1KeyActive S b A) := by
  let n_spk := activeSpkCount S b.q_on; let n_send := activeSendCount S b.q_on
  have hFlat := flat_sum_le S P b A (isKemShCrPair P) (hasBadKemShCrRecords S P) fun _ _ hB => by
    unfold hasBadKemShCrRecords hasBadKemShCrRecordsAt at hB
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hB
    rcases hB with ⟨idx, hlt, i, hi, him, r, hr, _, hp⟩; exact ⟨idx, hlt, i, hi, him, r, hr, hp⟩
  have hSum : badKemShCrProbKeyInd1Key S P A.1 ≤ ∑ ord ∈ Finset.range n_spk, ∑ sIdx ∈ Finset.range n_send,
      (𝒟[runKeyInd1KeyShCrSim S P A.1 >>= fun (_, _, h) => pure (badPairAt (isKemShCrPair P) ord sIdx h)] {true}).toReal := by
    refine le_trans hFlat ?_
    by_cases hm : 0 < n_send
    · exact le_of_eq (sum_div_mod n_spk n_send hm fun ord sIdx =>
        (𝒟[runKeyInd1KeyShCrSim S P A.1 >>= fun (_, _, h) => pure (badPairAt (isKemShCrPair P) ord sIdx h)] {true}).toReal)
    · simp [n_spk, n_send, Nat.eq_zero_of_not_pos hm]
  have hSumEq : (∑ ord ∈ Finset.range n_spk, ∑ sIdx ∈ Finset.range n_send,
      KemShCrReal P (redAt (some ord) sIdx S b A)) =
      ((n_spk * n_send : Nat) : ℝ) * KemShCrReal P (redAct S b A) := by
    by_cases h0 : n_spk * n_send = 0
    · rcases Nat.mul_eq_zero.mp h0 with h | h <;> simp [n_spk, n_send, h]
    · have hm : 0 < n_send := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
      have hSwap : 𝒟[kemShCrExp P (redAct S b A)] =
          𝒟[sampleIndexRange (n_spk * n_send) >>= fun idx =>
            kemShCrExp P (redAt (some (idx / n_send)) (idx % n_send) S b A)] := by
        unfold kemShCrExp redAct shcrReductionKeyInd1KeyActive shcrReductionKeyInd1KeyActiveCore
          redAt shcrReductionKeyInd1KeyActiveAt
        dsimp only; simp only [n_spk, n_send] at h0
        simp only [h0, ↓reduceIte, simulateQ_bind, simulateQ_embedUnif, bind_assoc]
        rw [OracleComp.evalDist_bind_bind_swap]
      have hMul : ((n_spk * n_send : Nat) : ℝ) * KemShCrReal P (redAct S b A) =
          ∑ idx ∈ Finset.range (n_spk * n_send),
            KemShCrReal P (redAt (some (idx / n_send)) (idx % n_send) S b A) := by
        unfold KemShCrReal KemShCr; rw [hSwap]; exact mul_toReal_sampleIndexRange_bind_eq_sum _ _
      rw [hMul]; exact (sum_div_mod n_spk n_send hm _).symm
  calc badKemShCrProbKeyInd1Key S P A.1
      ≤ ∑ ord ∈ Finset.range n_spk, ∑ sIdx ∈ Finset.range n_send,
          (𝒟[runKeyInd1KeyShCrSim S P A.1 >>= fun (_, _, h) => pure (badPairAt (isKemShCrPair P) ord sIdx h)] {true}).toReal := hSum
    _ ≤ ∑ ord ∈ Finset.range n_spk, ∑ sIdx ∈ Finset.range n_send,
          KemShCrReal P (redAt (some ord) sIdx S b A) :=
        Finset.sum_le_sum fun ord _ => Finset.sum_le_sum fun sIdx _ => by
          unfold KemShCrReal KemShCr; rw [exp_at_eq S P hP b ord sIdx A]; exact shcrAt_le S P ord sIdx A.1
    _ = ((n_spk * n_send : Nat) : ℝ) * KemShCrReal P (redAct S b A) := hSumEq

/-! ## `KI1KeyActiveHopG0G3Stmt` combiner -/

/-- Assembles `KI1KeyActiveHopG0G3Stmt` for `pqxdhKeyInd1KeyActiveCostedSims S` from the active
    collision bounds, the `G0_1 -> G2` signature hop, and the DSL advantage equalities. -/
theorem ki1KeyActiveHopG0G3_of_active_hops (S : Setup)
    (hG0_G0_1 : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
        let n_dh := activeDhCount S b.q_on
        let n_send := activeSendCount S b.q_on
        |keyInd1KeyAdvG0 S P A.1 - keyInd1KeyAdvG0_1 S P A.1| ≤
          ((n_dh * (n_dh - 1) + n_send * (n_send - 1) : Nat) : ℝ) / (2 : ℝ) ^ 251)
    (hG0_1_G2 : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
        |keyInd1KeyAdvG0_1 S P A.1 - keyInd1KeyAdvG2 S P A.1| ≤
          (activeIdCount S b.q_on : ℝ) *
            GapSigEufCmaReal P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A))
    (hG2_G2_1 : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
        let n_spk := activeSpkCount S b.q_on
        |keyInd1KeyAdvG2 S P A.1 - keyInd1KeyAdvG2_1 S P A.1| ≤
          ((n_spk * (n_spk - 1) : Nat) : ℝ) / (2 : ℝ) ^ 256)
    (hSigEq : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
        GapSigEufCmaReal P P.isValidDhTriple ((pqxdhKeyInd1KeyActiveCostedSims S).eval.sig b A) =
          GapSigEufCmaReal P P.isValidDhTriple (sigReductionKeyInd1KeyActive S b A))
    (hShcrEq : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
        KemShCrReal P ((pqxdhKeyInd1KeyActiveCostedSims S).eval.shcr b A) =
          KemShCrReal P (shcrReductionKeyInd1KeyActive S b A)) :
    KI1KeyActiveHopG0G3Stmt S (pqxdhKeyInd1KeyActiveCostedSims S).eval.sig
      (pqxdhKeyInd1KeyActiveCostedSims S).eval.shcr := by
  intro P hP b A; dsimp only
  have h001 := hG0_G0_1 P hP b A; have h012 := hG0_1_G2 P hP b A; have h221 := hG2_G2_1 P hP b A
  dsimp only at h001 h012 h221
  have h213 : |keyInd1KeyAdvG2_1 S P A.1 - keyInd1KeyAdvG3 S P A.1| ≤
      (activeSpkCount S b.q_on : ℝ) * (activeSendCount S b.q_on : ℝ) *
        KemShCrReal P (shcrReductionKeyInd1KeyActive S b A) := by
    have h := (keyInd1Key_hop_badKemShCr_le_prob S P A.1).trans (badKemShCrProbKeyInd1Key_le_kemShCr_active S P hP b A)
    rw [← keyInd1KeyAdvG2_5_eq_ShCr S P A.1] at h; simpa [Nat.cast_mul, mul_assoc] using h
  rw [keyInd1KeyAdvG0_eq S P A.1] at h001; rw [hSigEq P hP b A, hShcrEq P hP b A]
  have t1 := abs_sub_le (KeyInd1KeyRoAdvantageReal S P A.1) (keyInd1KeyAdvG0_1 S P A.1) (keyInd1KeyAdvG2 S P A.1)
  have t2 := abs_sub_le (KeyInd1KeyRoAdvantageReal S P A.1) (keyInd1KeyAdvG2 S P A.1) (keyInd1KeyAdvG3 S P A.1)
  have t3 := abs_sub_le (keyInd1KeyAdvG2 S P A.1) (keyInd1KeyAdvG2_1 S P A.1) (keyInd1KeyAdvG3 S P A.1)
  set_option exponentiation.threshold 512 in linarith

/-! ## Active creation-order KEM correctness union bound -/

private theorem corrAt_le (S : Setup) (P : Primitives) (ord sIdx : Nat) (A : KeyIndAdversary S) :
    (𝒟[runKeyInd1KeyShCrSim S P A >>= fun (_, _, h) => pure (badPairAt (isKemCorrPair P) ord sIdx h)] {true}).toReal ≤
    (𝒟[kemCorrExpProb P (fun pk sk => Prod.fst <$> choosePkAct S P ord sIdx A pk sk)] {true}).toReal := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (le_trans (sim_pair_le S P (isKemCorrPair P)
    (fun pk sk cpk ct ss _ => decide (cpk = pk) && decide (P.kemDecaps sk ct ≠ some ss))
    (fun _ _ pk sk cpk ct ss x hVx hRx hbad => by
      rcases badPairAt_elim hVx hRx hbad with ⟨i, _, r, _, hpk, hsk, hipk, hict, hiss, hp⟩
      unfold isKemCorrPair at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hPkEq : cpk = pk := hipk.symm.trans (hp.1.1.symm.trans hpk)
      have hDecNe : P.kemDecaps sk ct ≠ some ss := by rw [← hsk, ← hict, ← hp.1.2, ← hiss]; exact hp.2
      simp [hPkEq, hDecNe]) ord sIdx A) ?_)
  unfold kemCorrExpProb choosePkAct shcrChoosePkGenericAt
  simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  refine bindMono _ _ _ fun ⟨pk, sk⟩ _ => bindMono _ _ _ fun _ _ => bindMono _ _ _ fun res _ => bindMono _ _ _ fun r _ => ?_
  cases res with
  | inl _ => cases P.kemEncaps pk r <;> simp only [pure_bind, le_rfl]
  | inr p =>
    cases P.kemEncaps p.bundle.pqspkB r with
    | none => exact le_rfl
    | some _ => dsimp only; rw [OracleComp.evalDist_bind_const]

/-- Active creation-order union bound on `hasBadKemCorrRecords` in `runKeyInd1KeyShCrSim`
    (= `runKeyIndShCrSim1Key`), bounded by `activeSendCount S b.q_on * activeSpkCount S b.q_on * δ`. -/
theorem prob_hasBadKemCorrRecords_1Key_le_active (S : Setup) (P : Primitives)
    (δ : ℝ) (hδ : KemDeltaCorrectReal P δ) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    (𝒟[runKeyInd1KeyShCrSim S P A.1 >>= fun (_, _, finalHst) =>
      pure (hasBadKemCorrRecords S P finalHst.initKemRecs finalHst.recvKemRecs)] {true}).toReal ≤
      (activeSendCount S b.q_on : ℝ) * (activeSpkCount S b.q_on : ℝ) * δ := by
  let n_spk := activeSpkCount S b.q_on; let n_send := activeSendCount S b.q_on
  calc (𝒟[runKeyInd1KeyShCrSim S P A.1 >>= fun (_, _, h) =>
          pure (hasBadKemCorrRecords S P h.initKemRecs h.recvKemRecs)] {true}).toReal
      ≤ ∑ idx ∈ Finset.range (n_spk * n_send),
          (𝒟[runKeyInd1KeyShCrSim S P A.1 >>= fun (_, _, h) =>
            pure (badPairAt (isKemCorrPair P) (idx / n_send) (idx % n_send) h)] {true}).toReal :=
        flat_sum_le S P b A (isKemCorrPair P) (hasBadKemCorrRecords S P) fun _ _ hB => by
          unfold hasBadKemCorrRecords hasBadKemCorrRecordsAt at hB
          simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hB
          rcases hB with ⟨idx, hlt, i, hi, him, r, hr, _, hp⟩; exact ⟨idx, hlt, i, hi, him, r, hr, hp⟩
    _ ≤ ∑ _idx ∈ Finset.range (n_spk * n_send), δ :=
        Finset.sum_le_sum fun idx _ =>
          (corrAt_le S P (idx / n_send) (idx % n_send) A.1).trans (kemCorrExpProb_le P δ hδ _)
    _ = (activeSendCount S b.q_on : ℝ) * (activeSpkCount S b.q_on : ℝ) * δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [n_spk, n_send]; push_cast; ring

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrHop
