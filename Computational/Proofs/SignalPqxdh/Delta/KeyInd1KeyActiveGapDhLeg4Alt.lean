/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Security.FgGapDh1Key
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyA
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs -- proof-setup: allow-public-import

/-!
# Active Creation-Order `GapDhWithSign` Leg `DH4` Bound

Proves `prob_badKeyIndFgDh4OrdAt_1Key_le_gapDhWithSign_active`, bounding the `DH4` bad event at
OPK-initiator creation ordinal `sOpkOrd` and OPK creation ordinal `opkOrd` by `GapDhWithSignReal`
against `fgKeyInd1KeyGapDhActiveAdvAtOpk`.
-/

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open SignalPqxdh (Setup Bytes KeyIndQuery KeyIndResponse KeyIndState KeyIndInitiatorEntry
  KeyIndAdversary QueryBudget BoundedAdv Primitives CryptoWellFormedPrimitivesδ
  GapDhWithSignReal activeOpkCount activeSendOpkCount)
open SignalPqxdh.Security (opkSlotFlatIdx opkSlotFlatIdx_lt)
open SignalPqxdh.Security.FgGapDh (initSessionSlotIdx)
open SignalPqxdh.Security.FgGapDh.Opk (opkFlatIdx)
open SignalPqxdh.Security.FgGapDh1Key (FgKeyInd1KeySimState)
open Proofs.SignalPqxdh.Security.FgGapDh (KeyIndFgCutoffState initSessionSlotIdx_sendNoOPK_lt
  StateT_run_mk liftFgBase pqxdhKeyIndFgPreImpl fgPreInitiate eraseSessionsFg
  any_sid_eraseSessionsFg fgKeyIndStepPure simulateQ_gapDhFullImpl_fgKeyIndStep)
open Proofs.SignalPqxdh.Security.FgGapDh.Opk (eraseOpkEntriesFg any_idx_eraseOpkEntriesFg
  eraseStateFgOpk spkBundleFlatIdx_ne_noSpkIdx opkTargetIsV deadDh4
  badKeyIndFgDh4At_eq_false_of_deadDh4 fgPreGenOPK fgSimInvDh4_terminal_le
  fgGenOPKPureOpk fgKeyIndStepPureOpk simulateQ_gapDhFullImpl_fgRunAcceptOPKGdhOpk)
open Proofs.SignalPqxdh.Security.FgGapDh1Key (runKeyIndFgSim1Key pqxdhKeyIndFgPreImpl1KeyOpk
  pqxdhKeyIndFgPreImpl1KeyOpk_preserves_deadDh4 fgKeyInd1KeyStepPureOpk fgKeyInd1KeySimImplOpk
  FgSimInvDh4_1Key fgSimInvDh4_1Key_empty fgStepCoupling_dh4_1Key
  simulateQ_gapDhWithSignFullImpl_liftGdhToSign)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (activeParamsDh4
  FgKeyInd1KeyActiveSimState liftSimStep1KeyActive fgGenOPKActiveGdh fgInitiateActiveGdh
  fgKeyInd1KeyActiveStep fgKeyInd1KeyGapDhActiveAdvAtOpk)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs (
  opkSlotAtOrd opkSessions sessOpkSlotAtOrd badKeyIndFgDh4OrdAt ordLookup_of_ge
  initSessionSlotIdx_lt_of_isSendSessionId BaseBounds baseBounds_empty
  fgStepShape_of_preImpl1KeyOpk curOpkSlot curSessOpkSlot pqxdhKeyIndFgPreImpl1KeyOrdOpk
  evalDist_runKeyIndFgSim1Key_eq_preSample_ord_dh4 fgKeyInd1KeyActiveSimImpl
  fgKeyInd1KeyActiveFinishPure prob_badKeyIndFgOrd_le_gapDhWithSign_active
  stepCoupling_support_lift SlotRetarget stepOpkSlot stepSessOpkSlot nextActiveState
  nextActiveState_st1 nextActiveState_false_resolvedPrin stepOpkSlot_retarget_pre
  stepSessOpkSlot_retarget_pre active_isTargetOpk_eq active_isTargetSessOpk_eq
  sendNoOPK_beq_stepSessOpkSlot sim_fgInitPrin1KeyActiveGdh_eq_false
  sim_fgGenSPK1KeyActiveGdh_eq_none sim_fgRunInitiateActiveGdh_eq_fgRunInitiatePure)

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLeg4Alt

public section

private theorem deadDh4_retarget {S : Setup} (P : Primitives) (s1 s2 o1 o2 : ℕ) (V : Bytes)
    (hst : KeyIndFgCutoffState S)
    (hS : SlotRetarget (fun s => initSessionSlotIdx s.sid) s1 s2 hst.base.sessions)
    (hO : SlotRetarget (fun kv => opkSlotFlatIdx S kv.1) o1 o2 hst.base.opkEntries) :
    deadDh4 P s1 o1 V hst = deadDh4 P s2 o2 V hst := by
  unfold deadDh4 opkTargetIsV; rw [hO.all_eq (fun kv => kv.2.opkPk == V), hS.find?_eq]

private theorem fgSimInvDh4_1Key_retarget {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {s1 s2 o1 o2 : ℕ} {uSk vSk : Bytes}
    {huSk : uSk.length = 32} {hvSk : vSk.length = 32} {rem : ℕ}
    {hst : KeyIndFgCutoffState S} {st : FgKeyInd1KeySimState S}
    (hInv : FgSimInvDh4_1Key S b P hP s1 o1 uSk vSk huSk hvSk rem hst st)
    (hS : SlotRetarget (fun s => initSessionSlotIdx s.sid) s1 s2 hst.base.sessions)
    (hO : SlotRetarget (fun kv => opkSlotFlatIdx S kv.1) o1 o2 hst.base.opkEntries) :
    FgSimInvDh4_1Key S b P hP s2 o2 uSk vSk huSk hvSk rem hst st := by
  rcases hInv with ⟨hBase, hAdv, hCache, hFgLen, hAdvLen, hVEc, hOV1, hPrin, hSpk, hOpk1, hSess1⟩
  exact ⟨by rw [hBase]; unfold eraseStateFgOpk; rw [hO.eraseOpk, hS.eraseSess],
    hAdv, hCache, hFgLen, hAdvLen, hVEc,
    (by unfold opkTargetIsV at hOV1 ⊢
        exact (hO.all_eq (fun kv => kv.2.opkPk == P.x25519Base vSk)).symm.trans hOV1),
    hPrin, hSpk,
    fun kv hm => ⟨(hOpk1 kv hm).1, (hOpk1 kv hm).2.1, hO.imp_ne hm (hOpk1 kv hm).2.2⟩,
    fun s hm => ⟨(hSess1 s hm).1, (hSess1 s hm).2.1, hS.imp_ne hm (hSess1 s hm).2.2⟩⟩

private theorem pqxdhKeyIndFgPreImpl1KeyOrdOpk_run_eq {S : Setup} (sOpkOrd opkOrd : ℕ)
    (uSk vSk : Bytes) (P : Primitives) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hV : BaseBounds S hst.base) :
    (pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd (some uSk) (some vSk) S P q).run hst =
      (pqxdhKeyIndFgPreImpl1KeyOpk (stepSessOpkSlot sOpkOrd q hst) (stepOpkSlot opkOrd q hst)
        (some uSk) (some vSk) S P q).run hst := by
  dsimp only [pqxdhKeyIndFgPreImpl1KeyOrdOpk, StateT_run_mk]
  cases q with
  | genOPK u j o =>
    unfold pqxdhKeyIndFgPreImpl1KeyOpk
      Proofs.SignalPqxdh.Security.FgGapDh.Opk.pqxdhKeyIndFgPreImplOpk liftFgBase fgPreGenOPK
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · have h1 : (opkFlatIdx S u j o == curOpkSlot opkOrd (.genOPK u j o) hst) =
          (hst.base.opkEntries.length == opkOrd) := by
        unfold curOpkSlot; cases (hst.base.opkEntries.length == opkOrd) <;>
          simp [opkFlatIdx, Nat.ne_of_lt (opkSlotFlatIdx_lt S u.isLt j.isLt o.isLt)]
      simp only [Bool.false_eq_true, ↓reduceIte, h1, active_isTargetOpk_eq opkOrd u j o hst hV hAny]
    · simp
  | initiateOPK u i bundle =>
    unfold pqxdhKeyIndFgPreImpl1KeyOpk
      Proofs.SignalPqxdh.Security.FgGapDh.Opk.pqxdhKeyIndFgPreImplOpk pqxdhKeyIndFgPreImpl liftFgBase
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases hOpt : bundle.opkB? with
    | none => simp
    | some _ =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      unfold fgPreInitiate; simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases hAny : hst.base.sessions.any (fun e => e.sid == .sendOPK u i)
      · have h1 : (initSessionSlotIdx (.sendOPK u i) ==
            curSessOpkSlot sOpkOrd (.initiateOPK u i bundle) hst) =
            ((opkSessions hst.base).length == sOpkOrd) := by
          unfold curSessOpkSlot; cases ((opkSessions hst.base).length == sOpkOrd) <;>
            simp [Nat.ne_of_lt (initSessionSlotIdx_lt_of_isSendSessionId (.sendOPK u i) trivial)]
        simp only [Bool.false_eq_true, ↓reduceIte, h1,
          active_isTargetSessOpk_eq sOpkOrd u i bundle hst (by simp [hOpt]) hAny]
      · simp
  | initiateNoOPK u i bundle =>
    unfold pqxdhKeyIndFgPreImpl1KeyOpk
      Proofs.SignalPqxdh.Security.FgGapDh.Opk.pqxdhKeyIndFgPreImplOpk pqxdhKeyIndFgPreImpl liftFgBase
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB? with
    | some _ => simp
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      unfold fgPreInitiate; simp only [StateT.run_bind, StateT.run_get, pure_bind]
      have h1 : (initSessionSlotIdx (.sendNoOPK u i) ==
          curSessOpkSlot sOpkOrd (.initiateNoOPK u i bundle) hst) = false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (initSessionSlotIdx_sendNoOPK_lt u i))
      simp only [h1, sendNoOPK_beq_stepSessOpkSlot sOpkOrd u i bundle hst]
  | _ => rfl

private theorem pqxdhKeyIndFgPreImpl1KeyOrdOpk_preserves_deadDh4Ord {S : Setup}
    (sOpkOrd opkOrd : ℕ) (uSk vSk : Bytes) (P : Primitives) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (hV : BaseBounds S hst.base)
    (hDead : deadDh4 P (sessOpkSlotAtOrd S hst.base sOpkOrd) (opkSlotAtOrd S hst.base opkOrd)
      (P.x25519Base vSk) hst = true)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support
      ((pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd (some uSk) (some vSk) S P q).run hst)) :
    deadDh4 P (sessOpkSlotAtOrd S x.2.base sOpkOrd) (opkSlotAtOrd S x.2.base opkOrd)
      (P.x25519Base vSk) x.2 = true := by
  have hsLt : sessOpkSlotAtOrd S hst.base sOpkOrd < S.N_send_tot := by
    have hD := hDead; unfold deadDh4 at hD
    cases hF : hst.base.sessions.find? (fun s =>
        initSessionSlotIdx s.sid == sessOpkSlotAtOrd S hst.base sOpkOrd) with
    | none => rw [hF] at hD; simp at hD
    | some se =>
      have hEq : initSessionSlotIdx se.sid = sessOpkSlotAtOrd S hst.base sOpkOrd := beq_iff_eq.mp
        (List.find?_some (p := fun s : KeyIndInitiatorEntry S =>
          initSessionSlotIdx s.sid == sessOpkSlotAtOrd S hst.base sOpkOrd) hF)
      exact hEq ▸ initSessionSlotIdx_lt_of_isSendSessionId se.sid
        (hV.sess se (List.mem_of_find?_eq_some hF))
  have hStepSessEq : stepSessOpkSlot sOpkOrd q hst = sessOpkSlotAtOrd S hst.base sOpkOrd := by
    simp [stepSessOpkSlot, Nat.lt_of_not_ge fun hGe => Nat.ne_of_lt hsLt (ordLookup_of_ge hGe)]
  have hDeadPre := (deadDh4_retarget P _ _ _ _ _ hst
    (stepSessOpkSlot_retarget_pre sOpkOrd q hst hV)
    (stepOpkSlot_retarget_pre opkOrd q hst hV)).symm.trans hDead
  rw [pqxdhKeyIndFgPreImpl1KeyOrdOpk_run_eq sOpkOrd opkOrd uSk vSk P q hst hV] at hx
  have hSh := fgStepShape_of_preImpl1KeyOpk _ _ (some uSk) (some vSk) P q hst x hx
  exact (deadDh4_retarget P _ _ _ _ _ x.2 (hSh.stepSessOpkSlot_post hV sOpkOrd).1
    (hSh.stepOpkSlot_post hV opkOrd)).symm.trans
    (pqxdhKeyIndFgPreImpl1KeyOpk_preserves_deadDh4 P _ _ (hStepSessEq ▸ hsLt) uSk vSk q hst
      hDeadPre x hx)

private def FgActiveRelDh4 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sOpkOrd opkOrd : Nat) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S) : Prop :=
  FgSimInvDh4_1Key S b P hP (sessOpkSlotAtOrd S hst.base sOpkOrd) (opkSlotAtOrd S hst.base opkOrd)
    uSk vSk huSk hvSk rem hst stA.st1 ∧
  stA.resolvedPrin? = none ∧ stA.sendOpkCnt = (opkSessions hst.base).length ∧
  hst.base.spkBundles.length + rem ≤ b.q_total

private theorem fgKeyInd1KeyActiveStep_dh4_eq {S : Setup} (b : QueryBudget)
    (sOpkOrd opkOrd : Nat) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : KeyIndQuery S) (rem : Nat) (hst : KeyIndFgCutoffState S)
    (stA : FgKeyInd1KeyActiveSimState S) (hV : BaseBounds S hst.base)
    (hRel : FgActiveRelDh4 S b P hP sOpkOrd opkOrd uSk vSk huSk hvSk (rem + 1) hst stA) :
    let sIdx := stepSessOpkSlot sOpkOrd q hst
    let oIdx := stepOpkSlot opkOrd q hst
    let U := P.x25519Base uSk; let V := P.x25519Base vSk
    (fgKeyInd1KeyActiveSimImpl (activeParamsDh4 b U V sOpkOrd opkOrd) P uSk P.isValidDhTriple
        S b.q_total q).run stA =
      ((fgKeyInd1KeySimImplOpk P uSk P.isValidDhTriple sIdx oIdx S b.q_total U V q).run stA.st1 >>=
        fun p => pure (p.1, nextActiveState false 0 q stA p.2)) := by
  intro sIdx oIdx U V
  rcases hRel with ⟨hInv0, hResNone, hCntEq, hSpkRem⟩
  have hBase : stA.st1.sim.base = eraseStateFgOpk sIdx oIdx hst.base :=
    (fgSimInvDh4_1Key_retarget hInv0 (stepSessOpkSlot_retarget_pre sOpkOrd q hst hV)
      (stepOpkSlot_retarget_pre opkOrd q hst hV)).1
  dsimp only [fgKeyInd1KeyActiveSimImpl, fgKeyInd1KeySimImplOpk, StateT_run_mk]
  cases q with
  | initPrin u =>
    exact sim_fgInitPrin1KeyActiveGdh_eq_false P uSk P.isValidDhTriple 0 _ _ U U u stA
  | genSPK u j =>
    have hSpkNe : (stA.st1.sim.base.spkBundles.length == b.q_total + 1) = false :=
      beq_eq_false_iff_ne.mpr (by rw [hBase]; dsimp only [eraseStateFgOpk]; omega)
    exact sim_fgGenSPK1KeyActiveGdh_eq_none P uSk P.isValidDhTriple 0 S.N_id sIdx _ _ b.q_total U V u j stA
      hResNone (fun _ => by dsimp only [activeParamsDh4]; rw [hSpkNe, spkBundleFlatIdx_ne_noSpkIdx S u j])
  | genOPK u j o =>
    have hOpkLen : stA.st1.sim.base.opkEntries.length = hst.base.opkEntries.length := by
      rw [hBase]; simp [eraseStateFgOpk, eraseOpkEntriesFg]
    have hOpkAny : stA.st1.sim.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) =
        hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) := by
      rw [hBase]; exact any_idx_eraseOpkEntriesFg S oIdx (u.val, j.val, o.val) hst.base.opkEntries
    unfold fgKeyInd1KeyActiveStep activeParamsDh4 fgGenOPKActiveGdh fgKeyInd1KeyStepPureOpk
      fgKeyIndStepPureOpk fgGenOPKPureOpk nextActiveState; dsimp only
    cases hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · have hBeq := (active_isTargetOpk_eq opkOrd u j o hst hV hAny).symm
      dsimp only [oIdx]
      simp [hOpkAny.trans hAny, hOpkLen, hBeq]
    · simp [hOpkAny.trans hAny]
  | initiateOPK u i bundle =>
    have hSessAny : stA.st1.sim.base.sessions.any (fun e => e.sid == .sendOPK u i) =
        hst.base.sessions.any (fun e => e.sid == .sendOPK u i) := by
      rw [hBase]; exact any_sid_eraseSessionsFg sIdx (.sendOPK u i) hst.base.sessions
    unfold fgKeyInd1KeyActiveStep activeParamsDh4 fgInitiateActiveGdh fgKeyInd1KeyStepPureOpk
      fgKeyIndStepPureOpk fgKeyIndStepPure nextActiveState; dsimp only
    rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
      sim_fgRunInitiateActiveGdh_eq_fgRunInitiatePure P P.isValidDhTriple false true sOpkOrd sIdx
        S b.q_total U true (.sendOPK u i) u bundle stA.st1.sim stA.sendOpkCnt (fun hG hAnySim => by
          simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
          have hOpkSome : bundle.opkB?.isSome = true := by cases hO : bundle.opkB? <;> simp_all
          rw [hCntEq, ← active_isTargetSessOpk_eq sOpkOrd u i bundle hst hOpkSome
            (hSessAny.symm.trans hAnySim)])]
    cases bundle.opkB?.isNone <;> simp
  | initiateNoOPK u i bundle =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh4 fgInitiateActiveGdh fgKeyInd1KeyStepPureOpk
      fgKeyIndStepPureOpk fgKeyIndStepPure nextActiveState; dsimp only
    rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
      sim_fgRunInitiateActiveGdh_eq_fgRunInitiatePure P P.isValidDhTriple false true sOpkOrd sIdx
        S b.q_total U false (.sendNoOPK u i) u bundle stA.st1.sim stA.sendOpkCnt (fun _ _ => by
          dsimp only [sIdx]; simp [sendNoOPK_beq_stepSessOpkSlot sOpkOrd u i bundle hst])]
    cases bundle.opkB?.isSome <;> simp
  | acceptOPK _ _ _ _ =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh4 liftSimStep1KeyActive fgKeyInd1KeyStepPureOpk
      fgKeyIndStepPureOpk nextActiveState
    simp [simulateQ_gapDhWithSignFullImpl_liftGdhToSign, simulateQ_gapDhFullImpl_fgRunAcceptOPKGdhOpk]
  | _ =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh4 liftSimStep1KeyActive fgKeyInd1KeyStepPureOpk
      fgKeyIndStepPureOpk nextActiveState
    simp only [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
      simulateQ_gapDhFullImpl_fgKeyIndStep, simulateQ_pure, bind_assoc, pure_bind]; rfl

private theorem fgStepCoupling_dh4Ord_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sOpkOrd opkOrd : Nat) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (q : KeyIndQuery S) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S) (hV : BaseBounds S hst.base)
    (hDead : deadDh4 P (sessOpkSlotAtOrd S hst.base sOpkOrd) (opkSlotAtOrd S hst.base opkOrd)
      (P.x25519Base vSk) hst = false)
    (hRel : FgActiveRelDh4 S b P hP sOpkOrd opkOrd uSk vSk huSk hvSk (rem + 1) hst stA)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp Bool)
    (hCont : ∀ r hst' stA', BaseBounds S hst'.base →
      deadDh4 P (sessOpkSlotAtOrd S hst'.base sOpkOrd) (opkSlotAtOrd S hst'.base opkOrd)
        (P.x25519Base vSk) hst' = false →
      FgActiveRelDh4 S b P hP sOpkOrd opkOrd uSk vSk huSk hvSk rem hst' stA' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, stA')] {true})
    (hDeadCont : ∀ r hst', BaseBounds S hst'.base →
      deadDh4 P (sessOpkSlotAtOrd S hst'.base sOpkOrd) (opkSlotAtOrd S hst'.base opkOrd)
        (P.x25519Base vSk) hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd (some uSk) (some vSk) S P q).run hst >>= k1]
        {true} ≤
      𝒟[(fgKeyInd1KeyActiveSimImpl
          (activeParamsDh4 b (P.x25519Base uSk) (P.x25519Base vSk) sOpkOrd opkOrd)
          P uSk P.isValidDhTriple S b.q_total q).run stA >>= k2] {true} := by
  have hsPre := stepSessOpkSlot_retarget_pre sOpkOrd q hst hV
  have hoPre := stepOpkSlot_retarget_pre opkOrd q hst hV
  have hInvPre := fgSimInvDh4_1Key_retarget hRel.1 hsPre hoPre
  have hSLPre : stA.st1.sim.base.sessions.length = hst.base.sessions.length := by
    rw [hInvPre.1]; simp [eraseStateFgOpk, eraseSessionsFg]
  refine stepCoupling_support_lift (upd := fun st1' => nextActiveState false 0 q stA st1')
    (pqxdhKeyIndFgPreImpl1KeyOrdOpk_run_eq sOpkOrd opkOrd uSk vSk P q hst hV)
    (fgKeyInd1KeyActiveStep_dh4_eq b sOpkOrd opkOrd P hP uSk vSk huSk hvSk q rem hst stA hV hRel)
    k1 k2
    (fgStepCoupling_dh4_1Key S b P hP (stepSessOpkSlot sOpkOrd q hst) (stepOpkSlot opkOrd q hst)
      uSk vSk huSk hvSk q rem hst stA.st1
      ((deadDh4_retarget P _ _ _ _ _ hst hsPre hoPre).symm.trans hDead) hInvPre)
    hCont hDeadCont (fun r hst' hx => ?_)
  rw [pqxdhKeyIndFgPreImpl1KeyOrdOpk_run_eq sOpkOrd opkOrd uSk vSk P q hst hV] at hx
  have hSh := fgStepShape_of_preImpl1KeyOpk _ _ (some uSk) (some vSk) P q hst (r, hst') hx
  have ⟨hsPost, hCntPost⟩ := hSh.stepSessOpkSlot_post hV sOpkOrd
  have hoPost := hSh.stepOpkSlot_post hV opkOrd
  have hSpk' : hst'.base.spkBundles.length + rem ≤ b.q_total := by
    have := hSh.lengths_mono.2.2.1; dsimp only at this; have := hRel.2.2.2; omega
  refine ⟨hSh.preserves_baseBounds hV, (deadDh4_retarget P _ _ _ _ _ hst' hsPost hoPost).symm,
    fun st1' hInv' => ?_⟩
  have hSLPost : st1'.sim.base.sessions.length = hst'.base.sessions.length := by
    rw [hInv'.1]; simp [eraseStateFgOpk, eraseSessionsFg]
  exact ⟨by simpa only [nextActiveState_st1] using fgSimInvDh4_1Key_retarget hInv' hsPost hoPost,
    (nextActiveState_false_resolvedPrin 0 q stA st1').trans hRel.2.1,
    by rw [hCntPost, ← hRel.2.2.1, ← hSLPre, ← hSLPost]; cases q <;> rfl, hSpk'⟩

/-- Creation-order per-ordinal `GapDhWithSign` bound for Leg `DH4` (`EK_A` at OPK-initiator
    ordinal `sOpkOrd`, `OPK_B` at `opkOrd`) against
    `fgKeyInd1KeyGapDhActiveAdvAtOpk sOpkOrd opkOrd S b A`. -/
theorem prob_badKeyIndFgDh4OrdAt_1Key_le_gapDhWithSign_active
    (S : Setup) (b : QueryBudget) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (A : BoundedAdv (KeyIndAdversary S) b)
    {sOpkOrd opkOrd : Nat} (_hsOrd : sOpkOrd < activeSendOpkCount S b.q_on)
    (_hoOrd : opkOrd < activeOpkCount S b.q_on) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh4OrdAt P b.q_ro sOpkOrd opkOrd x.2.2.base x.2.2.advRoLog)]
        {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8
        (fgKeyInd1KeyGapDhActiveAdvAtOpk sOpkOrd opkOrd S b A) :=
  prob_badKeyIndFgOrd_le_gapDhWithSign_active S b P A
    (fun U V => activeParamsDh4 b U V sOpkOrd opkOrd)
    (fgKeyInd1KeyGapDhActiveAdvAtOpk sOpkOrd opkOrd S b A) (fun _ _ => rfl)
    (fun s => badKeyIndFgDh4OrdAt P b.q_ro sOpkOrd opkOrd s.base s.advRoLog)
    (fun uSk vSk => pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd (some uSk) (some vSk) S P)
    (evalDist_runKeyIndFgSim1Key_eq_preSample_ord_dh4 sOpkOrd opkOrd P A.1)
    (fun _ _ s1 => BaseBounds S s1.base)
    (fun _ vSk s1 => deadDh4 P (sessOpkSlotAtOrd S s1.base sOpkOrd)
      (opkSlotAtOrd S s1.base opkOrd) (P.x25519Base vSk) s1)
    (fun uSk vSk hu hv => FgActiveRelDh4 S b P hP sOpkOrd opkOrd uSk vSk hu hv)
    (fun uSk vSk _ _ q s1 hV x hx => by
      dsimp only [pqxdhKeyIndFgPreImpl1KeyOrdOpk, StateT_run_mk] at hx
      exact (fgStepShape_of_preImpl1KeyOpk _ _ (some uSk) (some vSk) P q s1 x hx).preserves_baseBounds hV)
    (fun uSk vSk _ _ q s1 hV hD x hx =>
      pqxdhKeyIndFgPreImpl1KeyOrdOpk_preserves_deadDh4Ord sOpkOrd opkOrd uSk vSk P q s1 hV hD x hx)
    (fun uSk vSk hu hv q rem s1 s2 hV hDF hRel k1 k2 hC hDC =>
      fgStepCoupling_dh4Ord_1Key S b P hP sOpkOrd opkOrd uSk vSk hu hv q rem s1 s2 hV hDF hRel
        k1 k2 hC hDC)
    (fun _ vSk _ _ s1 _ hD => by
      unfold badKeyIndFgDh4OrdAt
      exact badKeyIndFgDh4At_eq_false_of_deadDh4 P b.q_ro _ _ (P.x25519Base vSk) s1 hD)
    (fun uSk vSk hu hv a rem s1 s2 _ hDF hRel => by
      unfold badKeyIndFgDh4OrdAt fgKeyInd1KeyActiveFinishPure activeParamsDh4
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      exact fgSimInvDh4_terminal_le S b P hP b.q_ro _ _ uSk vSk hu hv a rem s1 s2.st1.sim hDF hRel.1)
    (fun uSk vSk hu hv secb => ⟨baseBounds_empty S secb,
      fgSimInvDh4_1Key_empty S b P hP _ _ uSk vSk hu hv secb, rfl, rfl,
      by simp [KeyIndFgCutoffState.empty, KeyIndState.empty]⟩)

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLeg4Alt
