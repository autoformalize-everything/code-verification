/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDh1Key -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyA
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SignalPqxdh.Security.FgGapDhF

/-!
# Active Creation-Order One-Key `GapDhWithSign` `DH1` and `DH3` Bounds

Proves creation-order per-ordinal `GapDhWithSign` bounds for `DH1` and `DH3` in one-key `KeyInd`
against `fgKeyInd1KeyGapDhActiveAdvAt`.
-/

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open SignalPqxdh (Setup Bytes PrincipalEntry SpkBundleEntry KeyIndQuery KeyIndResponse
  KeyIndState KeyIndInitiatorEntry KeyIndAdversary QueryBudget BoundedAdv Primitives
  CryptoWellFormedPrimitivesδ GapDhWithSignReal activeIdCount activeSpkCount activeSendCount)
open SignalPqxdh.Security (spkSlotFlatIdx_lt)
open SignalPqxdh.Security.FgGapDh (FgKeyIndSimState spkBundleFlatIdx initSessionSlotIdx)
open SignalPqxdh.Security.FgGapDh1Key (FgKeyInd1KeySimState)
open Proofs.SignalPqxdh.Security.FgGapDh (KeyIndFgCutoffState spkBundleFlatIdxVal
  initSessionSlotIdx_sendNoOPK_lt spkBundleFlatIdx_inj StateT_run_mk liftFgBase
  fgPreGenSPK fgPreInitiate pqxdhKeyIndFgPreImpl mem_support_pqxdhKeyIndFgPreImpl_elim
  eraseStateFg erasePrincipalsFg eraseSpkBundlesFg eraseSessionsFg erasePrincipalEntryFg
  eraseSpkBundleEntryFg eraseSessionEntryFg FgSlotReps spkTargetIsV
  spkTargetIsV_map_revealed_base spkTargetRevealed hasFiredSpk deadDh3 deadDh3Full deadDh1
  deadDh1Full deadDh1_eq_of_principals badKeyIndFgDh1At_eq_false_of_deadDh1Full
  badKeyIndFgDh3At_eq_false_of_deadDh3Full fgSimInvDh3_empty fgSimInvDh3_terminal_le
  fgKeyIndStepPure pureExtractCdhFromSimState simulateQ_gapDhFullImpl_fgRunAcceptOPKGdh
  simulateQ_gapDhFullImpl_fgKeyIndStep pqxdhKeyIndFgPreImpl_preserves_spkTargetRevealed
  pqxdhKeyIndFgPreImpl_preserves_deadDh3Full pqxdhKeyIndFgPreImpl_preserves_deadDh1Full)
open Proofs.SignalPqxdh.Security.FgGapDh1Key (runKeyIndFgSim1Key fgKeyInd1KeyStepPure
  fgKeyInd1KeySimImpl fgPreInitPrin1Key fgPreInitPrin1Key_false_eq pqxdhKeyIndFgPreImpl1Key
  pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin clearTargetSecIKAsign_base_principals
  clearTargetSecIKAsign_base_spkBundles spkTargetRevealed_eq_of_spkBundles_eq
  FgSimInvDh1_1Key fgSimInvDh1_1Key_empty fgSimInvDh1_1Key_terminal_le fgStepCoupling_dh1_1Key
  FgSimInvDh3_1Key fgStepCoupling_dh3_1Key simulateQ_gapDhWithSignFullImpl_liftGdhToSign)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (activeParamsDh1 activeParamsDh3
  FgKeyInd1KeyActiveSimState liftSimStep1KeyActive fgKeyInd1KeyActiveStep
  fgKeyInd1KeyGapDhActiveAdvAt optNatMatches)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs (
  prinSlotAtOrd spkSlotAtOrd sessSlotAtOrd badKeyIndFgDh1OrdAt badKeyIndFgDh3OrdAt
  ordLookup_of_ge ordLookup_cons_eq ordLookup_cons_of_lt ordLookup_eq_of_map any_map_eq
  initSessionSlotIdx_lt_of_isSendSessionId BaseBounds baseBounds_empty fgPreInitPrin1Key_elim
  fgStepShape_of_preImpl1Key curPrinSlot curSpkSlot curSessSlot pqxdhKeyIndFgPreImpl1KeyOrd
  evalDist_runKeyIndFgSim1Key_eq_preSample_ord fgKeyInd1KeyActiveSimImpl
  fgKeyInd1KeyActiveFinishPure prob_badKeyIndFgOrd_le_gapDhWithSign_active stepCoupling_support_lift
  SlotRetarget erasePrincipalsFg_of_absent clearTargetSecIKAsign_of_absent
  bundleSignedMessages_of_absent sigBudgetSlack toStaticSt1 fromStaticSt1 toStaticSt1_sim
  fromStaticSt1_with_sim toStaticSt1_fromStaticSt1_of_le bind_fromStaticSt1_with_sim
  toStaticSt1_empty activeSigSlack_le_of_budget activeSigSlack_or_pos_of_budget stepPrinSlot
  stepSpkSlot stepSessSlot nextActiveState nextActiveState_st1 nextActiveState_false_resolvedPrin
  stepPrinSlot_retarget_pre stepSpkSlot_retarget_pre stepSessSlot_retarget_pre
  active_isTargetPrin_eq active_isTargetSpk_eq active_isTargetEph_eq
  sim_fgInitPrin1KeyActiveGdh_eq_true sim_fgInitPrin1KeyActiveGdh_eq_false
  sim_fgGenSPK1KeyActiveGdh_eq_static sim_fgGenSPK1KeyActiveGdh_eq_none
  sim_fgGenOPKActiveGdh_eq_false sim_fgInitiateActiveGdh_to_stepPure)

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhHop

public section

/-! ## `ValidOrdInv`, slot retargeting, and dead-state preservation -/

private def ValidOrdInv {S : Setup} (spkOrd : Nat) (V : Bytes)
    (hst : KeyIndFgCutoffState S) : Prop :=
  BaseBounds S hst.base ∧ spkTargetIsV (spkSlotAtOrd S hst.base spkOrd) V hst = true

private theorem validOrdInv_empty {S : Setup} (spkOrd : Nat) (V : Bytes) (secb : Bool) :
    ValidOrdInv spkOrd V (KeyIndFgCutoffState.empty S secb) :=
  ⟨baseBounds_empty S secb, rfl⟩

private theorem spkTargetRevealed_retarget {S : Setup} (b0 b1 : Nat) (hst : KeyIndFgCutoffState S)
    (hb : SlotRetarget (fun kb => spkBundleFlatIdxVal S kb.1) b0 b1 hst.base.spkBundles) :
    spkTargetRevealed b0 hst = spkTargetRevealed b1 hst :=
  hb.elim (fun h => h ▸ rfl) fun hA => by
    have f : ∀ b, (∀ kb ∈ hst.base.spkBundles, spkBundleFlatIdxVal S kb.1 ≠ b) →
        spkTargetRevealed b hst = false := fun b hB => by
      unfold spkTargetRevealed
      have hNot : ¬ hasFiredSpk S b hst := fun ⟨_, _, hEq, hAny⟩ => by
        rcases List.any_eq_true.mp hAny with ⟨⟨k, e⟩, hm, hkEq⟩
        exact hB (k, e) hm (by simp [beq_iff_eq.mp hkEq, ← hEq, spkBundleFlatIdxVal, spkBundleFlatIdx])
      rw [decide_eq_false hNot, Bool.false_and]
    rw [f b0 (fun kb h => (hA kb h).1), f b1 (fun kb h => (hA kb h).2)]

private theorem deadDh1Full_retarget {S : Setup} (u0 u1 b0 b1 : Nat) (hst : KeyIndFgCutoffState S)
    (hu : SlotRetarget Prod.fst u0 u1 hst.base.principals)
    (hb : SlotRetarget (fun kb => spkBundleFlatIdxVal S kb.1) b0 b1 hst.base.spkBundles) :
    deadDh1Full u0 b0 hst = deadDh1Full u1 b1 hst := by
  unfold deadDh1Full deadDh1; rw [hu.find?_eq, spkTargetRevealed_retarget b0 b1 hst hb]

private theorem deadDh3Full_retarget {S : Setup} (P : Primitives) (s0 s1 b0 b1 : Nat) (V : Bytes)
    (hst : KeyIndFgCutoffState S)
    (hs : SlotRetarget (fun s => initSessionSlotIdx s.sid) s0 s1 hst.base.sessions)
    (hb : SlotRetarget (fun kb => spkBundleFlatIdxVal S kb.1) b0 b1 hst.base.spkBundles) :
    deadDh3Full P s0 b0 V hst = deadDh3Full P s1 b1 V hst := by
  unfold deadDh3Full deadDh3 spkTargetIsV
  rw [hb.all_eq (fun kb => kb.2.spkPk == V), hs.find?_eq, spkTargetRevealed_retarget b0 b1 hst hb]

private theorem fgSimInvDh1_1Key_retarget {S : Setup} {b : QueryBudget} {P : Primitives}
    {R : FgSlotReps P} {u0 u1 b0 b1 : Nat} {uSk vSk : Bytes} {rem : Nat}
    {hst : KeyIndFgCutoffState S} {st : FgKeyInd1KeySimState S}
    (hu : SlotRetarget Prod.fst u0 u1 hst.base.principals)
    (huSpk : u0 = u1 ∨ ∀ kb ∈ hst.base.spkBundles, kb.1.1 ≠ u0)
    (hb : SlotRetarget (fun kb => spkBundleFlatIdxVal S kb.1) b0 b1 hst.base.spkBundles)
    (hInv : FgSimInvDh1_1Key S b P R u0 b0 uSk vSk rem hst st) :
    FgSimInvDh1_1Key S b P R u1 b1 uSk vSk rem hst st := by
  rcases hInv with ⟨stGhost, hSim,
    ⟨hBase, hAdv, hCache, hFgLen, hAdvLen, hVEc, hSpkV, hPrin, hSpk, hOpk, hSess⟩, hBud, hSecEq⟩
  refine ⟨stGhost,
    hu.elim (fun h => h ▸ hSim) fun hA => by
      have hGP : stGhost.base.principals = hst.base.principals := by
        rw [hBase]; exact erasePrincipalsFg_of_absent u0 _ (fun kv h => (hA kv h).1)
      rw [hSim, clearTargetSecIKAsign_of_absent u0 stGhost (hGP ▸ fun kv h => (hA kv h).1),
          clearTargetSecIKAsign_of_absent u1 stGhost (hGP ▸ fun kv h => (hA kv h).2)],
    ⟨by rw [hBase]; unfold eraseStateFg; simp only [↓reduceIte, hu.erasePrin, hb.eraseSpk],
     hAdv, hCache, hFgLen, hAdvLen, hVEc,
     (by unfold spkTargetIsV at hSpkV ⊢
         exact (hb.all_eq (fun kb => kb.2.spkPk == P.x25519Base vSk)).symm.trans hSpkV),
     fun kv hm => ⟨(hPrin kv hm).1, (hPrin kv hm).2.1, hu.imp_ne hm (hPrin kv hm).2.2⟩,
     fun kb hm => ⟨(hSpk kb hm).1, (hSpk kb hm).2.1, hb.imp_ne hm (hSpk kb hm).2.2⟩,
     hOpk, hSess⟩,
    huSpk.elim (fun h => h ▸ hBud) fun hNo => by
      rw [bundleSignedMessages_of_absent u0 _ hNo] at hBud; dsimp only [List.length_nil] at hBud; omega,
    hSecEq⟩

private theorem fgSimInvDh3_1Key_retarget {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {s0 s1 b0 b1 : Nat} {uSk vSk : Bytes}
    {huSk : uSk.length = 32} {hvSk : vSk.length = 32} {rem : Nat}
    {hst : KeyIndFgCutoffState S} {st : FgKeyInd1KeySimState S}
    (hs : SlotRetarget (fun s => initSessionSlotIdx s.sid) s0 s1 hst.base.sessions)
    (hb : SlotRetarget (fun kb => spkBundleFlatIdxVal S kb.1) b0 b1 hst.base.spkBundles)
    (hInv : FgSimInvDh3_1Key S b P hP s0 b0 uSk vSk huSk hvSk rem hst st) :
    FgSimInvDh3_1Key S b P hP s1 b1 uSk vSk huSk hvSk rem hst st := by
  rcases hInv with ⟨hBase, hAdv, hCache, hFgLen, hAdvLen, hVEc, hSpkV, hPrin, hSpk, hOpk, hSess⟩
  exact ⟨by rw [hBase]; unfold eraseStateFg; simp only [Bool.false_eq_true, ↓reduceIte, hs.eraseSess, hb.eraseSpk],
    hAdv, hCache, hFgLen, hAdvLen, hVEc,
    (by unfold spkTargetIsV at hSpkV ⊢
        exact (hb.all_eq (fun kb => kb.2.spkPk == P.x25519Base vSk)).symm.trans hSpkV),
    hPrin,
    fun kb hm => ⟨(hSpk kb hm).1, (hSpk kb hm).2.1, hb.imp_ne hm (hSpk kb hm).2.2⟩,
    hOpk,
    fun s hm => ⟨(hSess s hm).1, (hSess s hm).2.1, hs.imp_ne hm (hSess s hm).2.2⟩⟩

private theorem pqxdhKeyIndFgPreImpl1KeyOrd_run_eq {S : Setup} (useDh1 : Bool)
    (tOrd spkOrd : Nat) (uSk vSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) (hV : BaseBounds S hst.base) :
    (pqxdhKeyIndFgPreImpl1KeyOrd useDh1 tOrd spkOrd (some uSk) (some vSk) S P q).run hst =
      (pqxdhKeyIndFgPreImpl1Key useDh1
        (if useDh1 then stepPrinSlot tOrd q hst else stepSessSlot tOrd q hst)
        (stepSpkSlot spkOrd q hst) (some uSk) (some vSk) S P q).run hst := by
  dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk]
  cases q with
  | initPrin u =>
    cases useDh1
    · unfold pqxdhKeyIndFgPreImpl1Key; simp only [fgPreInitPrin1Key_false_eq]
    · unfold pqxdhKeyIndFgPreImpl1Key liftFgBase fgPreInitPrin1Key
      simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte]
      cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val)
      · have h1 : (u.val == curPrinSlot tOrd (.initPrin u) hst) =
            (hst.base.principals.length == tOrd) := by
          unfold curPrinSlot; cases (hst.base.principals.length == tOrd) <;> simp [Nat.ne_of_lt u.isLt]
        simp only [Bool.false_eq_true, ↓reduceIte, h1, active_isTargetPrin_eq tOrd u hst hAny]
      · simp
  | genSPK u j =>
    unfold pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl liftFgBase fgPreGenSPK
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases hAny : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · have h1 : (spkBundleFlatIdx S u j == curSpkSlot spkOrd (.genSPK u j) hst) =
          (hst.base.spkBundles.length == spkOrd) := by
        have hNe : spkBundleFlatIdx S u j ≠ S.N_spk_tot :=
          Nat.ne_of_lt (spkSlotFlatIdx_lt S u.isLt j.isLt)
        unfold curSpkSlot; cases (hst.base.spkBundles.length == spkOrd) <;> simp [hNe]
      simp only [Bool.false_eq_true, ↓reduceIte, h1, active_isTargetSpk_eq spkOrd u j hst hV hAny]
    · simp
  | initiateOPK u i bundle =>
    cases useDh1
    · unfold pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl liftFgBase fgPreInitiate
      simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, Bool.false_eq_true, ↓reduceIte]
      cases bundle.opkB?.isNone
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
        cases hAny : hst.base.sessions.any (fun e => e.sid == .sendOPK u i)
        · have h1 : (initSessionSlotIdx (.sendOPK u i) ==
              curSessSlot tOrd (.initiateOPK u i bundle) hst) =
              (hst.base.sessions.length == tOrd) := by
            unfold curSessSlot; cases (hst.base.sessions.length == tOrd) <;>
              simp [Nat.ne_of_lt (initSessionSlotIdx_lt_of_isSendSessionId (.sendOPK u i) trivial)]
          simp only [Bool.false_eq_true, ↓reduceIte, h1,
            active_isTargetEph_eq tOrd (.sendOPK u i) trivial (.initiateOPK u i bundle) hst hAny rfl]
        · simp
      · simp
    · rfl
  | initiateNoOPK u i bundle =>
    cases useDh1
    · unfold pqxdhKeyIndFgPreImpl1Key pqxdhKeyIndFgPreImpl liftFgBase fgPreInitiate
      simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, Bool.false_eq_true, ↓reduceIte]
      cases bundle.opkB?.isSome
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
        cases hAny : hst.base.sessions.any (fun e => e.sid == .sendNoOPK u i)
        · have h1 : (initSessionSlotIdx (.sendNoOPK u i) ==
              curSessSlot tOrd (.initiateNoOPK u i bundle) hst) =
              (hst.base.sessions.length == tOrd) := by
            unfold curSessSlot; cases (hst.base.sessions.length == tOrd) <;>
              simp [Nat.ne_of_lt (initSessionSlotIdx_sendNoOPK_lt u i)]
          simp only [Bool.false_eq_true, ↓reduceIte, h1,
            active_isTargetEph_eq tOrd (.sendNoOPK u i) trivial (.initiateNoOPK u i bundle) hst hAny rfl]
        · simp
      · simp
    · rfl
  | _ => rfl

private theorem pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv {S : Setup}
    (useDh1 : Bool) (tOrd spkOrd : Nat) (uSk vSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hInv : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support
      ((pqxdhKeyIndFgPreImpl1KeyOrd useDh1 tOrd spkOrd (some uSk) (some vSk) S P q).run hst)) :
    ValidOrdInv spkOrd (P.x25519Base vSk) x.2 := by
  dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk] at hx
  have hSh := fgStepShape_of_preImpl1Key useDh1 _ _ (some uSk) (some vSk) P q hst x hx
  have hV' := hSh.preserves_baseBounds hInv.1
  refine ⟨hV', ?_⟩
  have hUnchSpk : x.2.base.spkBundles = hst.base.spkBundles →
      spkTargetIsV (spkSlotAtOrd S x.2.base spkOrd) (P.x25519Base vSk) x.2 = true := fun hS => by
    have h2 := hInv.2; unfold spkTargetIsV spkSlotAtOrd at h2 ⊢; rw [hS]; exact h2
  by_cases hInit : ∃ u, q = .initPrin u
  · rcases hInit with ⟨u, rfl⟩
    dsimp only [pqxdhKeyIndFgPreImpl1Key, StateT_run_mk] at hx
    rcases fgPreInitPrin1Key_elim useDh1 _ (some uSk) P u hst x hx with ⟨_, hB⟩ | ⟨_, _, _, hB⟩ <;>
      exact hUnchSpk (by rw [hB])
  · rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin useDh1 _ _ _ _ P q (fun u h => hInit ⟨u, h⟩)] at hx
    refine mem_support_pqxdhKeyIndFgPreImpl_elim useDh1 _ (curSpkSlot spkOrd q hst)
      (some uSk) (some vSk) P q hst x hx
      (fun _ hS _ _ => hUnchSpk hS) (fun u _ h _ _ => absurd h (fun h' => hInit ⟨u, h'⟩))
      (fun _ _ _ _ _ hB => hUnchSpk (by rw [hB]))
      (fun u j bEntry hq hAny _ hTgt hB => ?_)
      (fun _ _ _ _ _ _ _ hB => hUnchSpk (by rw [hB])) (fun _ _ _ hB => hUnchSpk (by rw [hB]))
      (fun _ _ _ _ hS _ _ => hUnchSpk hS) (fun _ _ _ _ _ _ hS _ _ => hUnchSpk hS)
      (fun u j hB => by
        have hOrdEq : spkSlotAtOrd S x.2.base spkOrd = spkSlotAtOrd S hst.base spkOrd :=
          ordLookup_eq_of_map (spkBundleFlatIdxVal S) Prod.fst S.N_spk_tot
            (by rw [hB]; simp [List.map_map, Function.comp_def]; intro a b c _; split_ifs <;> rfl) spkOrd
        rw [hOrdEq, spkTargetIsV_map_revealed_base _ _ u j hst x.2 hB]; exact hInv.2)
    rcases lt_trichotomy spkOrd hst.base.spkBundles.length with hLt | hEqLen | hGt
    · have hOrdEq : spkSlotAtOrd S x.2.base spkOrd = spkSlotAtOrd S hst.base spkOrd := by
        unfold spkSlotAtOrd; rw [hB, ordLookup_cons_of_lt _ _ _ hLt]
      have hNe : (spkBundleFlatIdx S u j == spkSlotAtOrd S hst.base spkOrd) = false := by
        have hEq := active_isTargetSpk_eq spkOrd u j hst hInv.1 hAny
        simp only [stepSpkSlot, hLt, ↓reduceIte, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hLt)] at hEq
        exact hEq.symm
      have h2 := hInv.2
      rw [hOrdEq]; unfold spkTargetIsV at h2 ⊢; rw [hB]; dsimp only; rw [List.all_cons, h2, Bool.and_true]
      simpa [spkBundleFlatIdxVal, spkBundleFlatIdx] using Or.inl hNe
    · have hOrdEq : spkSlotAtOrd S x.2.base spkOrd = spkBundleFlatIdx S u j := by
        unfold spkSlotAtOrd; rw [hB, hEqLen]; exact ordLookup_cons_eq _ _ _ _
      have hPk : bEntry.spkPk = P.x25519Base vSk :=
        (hTgt vSk rfl (by subst hq; simp [curSpkSlot, hEqLen])).2
      rw [hOrdEq]; unfold spkTargetIsV; rw [hB]; dsimp only; rw [List.all_cons]
      refine Bool.and_eq_true_iff.mpr ⟨by simp [spkBundleFlatIdxVal, spkBundleFlatIdx, hPk],
        List.all_eq_true.mpr fun ⟨k, bOld⟩ hm => ?_⟩
      have hk := hInv.1.spk (k, bOld) hm
      have hNe : (spkBundleFlatIdxVal S k == spkBundleFlatIdx S u j) = false :=
        Bool.eq_false_iff.mpr fun hE => by
          have hInj := spkBundleFlatIdx_inj S ⟨k.1, hk.1⟩ u ⟨k.2, hk.2⟩ j (beq_iff_eq.mp hE)
          exact Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
            ⟨(k, bOld), hm, beq_iff_eq.mpr
              (Prod.ext (congrArg Fin.val hInj.1) (congrArg Fin.val hInj.2))⟩))
      simp [hNe]
    · have hOrdGe : spkSlotAtOrd S x.2.base spkOrd = S.N_spk_tot :=
        ordLookup_of_ge (by rw [hB]; dsimp only [List.length_cons]; omega)
      rw [hOrdGe]; unfold spkTargetIsV
      exact List.all_eq_true.mpr fun ⟨k, e⟩ hm => by
        have hNe : (spkBundleFlatIdxVal S k == S.N_spk_tot) = false :=
          beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (spkSlotFlatIdx_lt S (hV'.spk (k, e) hm).1 (hV'.spk (k, e) hm).2))
        simp [hNe]

private theorem pqxdhKeyIndFgPreImpl1KeyOrd_preserves_deadDh1Ord {S : Setup}
    (pOrd spkOrd : Nat) (uSk vSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hInv : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (hDead : deadDh1Full (prinSlotAtOrd S hst.base pOrd) (spkSlotAtOrd S hst.base spkOrd) hst = true)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support
      ((pqxdhKeyIndFgPreImpl1KeyOrd true pOrd spkOrd (some uSk) (some vSk) S P q).run hst)) :
    deadDh1Full (prinSlotAtOrd S x.2.base pOrd) (spkSlotAtOrd S x.2.base spkOrd) x.2 = true := by
  by_cases hInit : ∃ u, q = .initPrin u
  · rcases hInit with ⟨u, rfl⟩
    dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1Key, StateT_run_mk] at hx
    rcases fgPreInitPrin1Key_elim true _ (some uSk) P u hst x hx with ⟨_, hB⟩ | ⟨hAny, _, _, hB⟩
    · have hP : x.2.base.principals = hst.base.principals := by rw [hB]
      have hS : x.2.base.spkBundles = hst.base.spkBundles := by rw [hB]
      have huE : prinSlotAtOrd S x.2.base pOrd = prinSlotAtOrd S hst.base pOrd := by
        unfold prinSlotAtOrd; rw [hP]
      have hbE : spkSlotAtOrd S x.2.base spkOrd = spkSlotAtOrd S hst.base spkOrd := by
        unfold spkSlotAtOrd; rw [hS]
      unfold deadDh1Full at hDead ⊢
      rw [huE, hbE, ← deadDh1_eq_of_principals _ (hst1 := x.2) (hst2 := hst) hP.symm,
        ← spkTargetRevealed_eq_of_spkBundles_eq _ (hst1 := x.2) (hst2 := hst) hS.symm]
      exact hDead
    · rcases Bool.or_eq_true_iff.mp hDead with hD | hR
      · unfold deadDh1 at hD
        cases hFP : hst.base.principals.find? (fun (u0, _) => u0 == prinSlotAtOrd S hst.base pOrd) with
        | none => rw [hFP] at hD; cases hD
        | some kv =>
          rcases kv with ⟨u0, e0⟩; rw [hFP] at hD
          have hu0Mem := List.mem_of_find?_eq_some hFP
          have hu0Eq : u0 = prinSlotAtOrd S hst.base pOrd := beq_iff_eq.mp
            (List.find?_some (p := fun kv : Nat × PrincipalEntry =>
              kv.1 == prinSlotAtOrd S hst.base pOrd) hFP)
          have hpLt : pOrd < hst.base.principals.length := Nat.lt_of_not_ge fun hGe =>
            Nat.ne_of_lt (hu0Eq ▸ hInv.1.prin (u0, e0) hu0Mem) (ordLookup_of_ge hGe)
          have hNeU : (u.val == prinSlotAtOrd S hst.base pOrd) = false :=
            Bool.eq_false_iff.mpr fun hE => Bool.false_ne_true (hAny.symm.trans
              (List.any_eq_true.mpr ⟨(u0, e0), hu0Mem,
                beq_iff_eq.mpr (hu0Eq.trans (beq_iff_eq.mp hE).symm)⟩))
          refine Bool.or_eq_true_iff.mpr (Or.inl ?_)
          rw [show prinSlotAtOrd S x.2.base pOrd = prinSlotAtOrd S hst.base pOrd by
            unfold prinSlotAtOrd; rw [hB, ordLookup_cons_of_lt _ _ _ hpLt]]
          unfold deadDh1; rw [hB]; dsimp only [List.find?]; rw [hNeU, hFP]; exact hD
      · refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
        have hS : x.2.base.spkBundles = hst.base.spkBundles := by rw [hB]
        rw [show spkSlotAtOrd S x.2.base spkOrd = spkSlotAtOrd S hst.base spkOrd by
            unfold spkSlotAtOrd; rw [hS],
          ← spkTargetRevealed_eq_of_spkBundles_eq _ (hst1 := x.2) (hst2 := hst) hS.symm]
        exact hR
  · rw [pqxdhKeyIndFgPreImpl1KeyOrd_run_eq true pOrd spkOrd uSk vSk P q hst hInv.1] at hx
    have hSh := fgStepShape_of_preImpl1Key true _ _ (some uSk) (some vSk) P q hst x hx
    rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin true _ _ _ _ P q (fun u h => hInit ⟨u, h⟩)] at hx
    have hDPre := (deadDh1Full_retarget _ _ _ _ hst
      (stepPrinSlot_retarget_pre pOrd q hst hInv.1).1
      (stepSpkSlot_retarget_pre spkOrd q hst hInv.1)).symm.trans hDead
    exact (deadDh1Full_retarget _ _ _ _ x.2 (Or.inl (hSh.stepPrinSlot_post pOrd))
      (hSh.stepSpkSlot_post hInv.1 spkOrd)).symm.trans
      (pqxdhKeyIndFgPreImpl_preserves_deadDh1Full P _ _ uSk vSk q hst hDPre x hx)

private theorem pqxdhKeyIndFgPreImpl1KeyOrd_preserves_deadDh3Ord {S : Setup}
    (sOrd spkOrd : Nat) (uSk vSk : Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hInv : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (hDead : deadDh3Full P (sessSlotAtOrd S hst.base sOrd) (spkSlotAtOrd S hst.base spkOrd)
      (P.x25519Base vSk) hst = true)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support
      ((pqxdhKeyIndFgPreImpl1KeyOrd false sOrd spkOrd (some uSk) (some vSk) S P q).run hst)) :
    deadDh3Full P (sessSlotAtOrd S x.2.base sOrd) (spkSlotAtOrd S x.2.base spkOrd)
      (P.x25519Base vSk) x.2 = true := by
  by_cases hInit : ∃ u, q = .initPrin u
  · rcases hInit with ⟨u, rfl⟩
    dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, pqxdhKeyIndFgPreImpl1Key, StateT_run_mk] at hx
    rcases fgPreInitPrin1Key_elim false _ (some uSk) P u hst x hx with ⟨_, hB⟩ | ⟨_, _, _, hB⟩ <;> (
      have hS : x.2.base.spkBundles = hst.base.spkBundles := by rw [hB]
      have hSe : x.2.base.sessions = hst.base.sessions := by rw [hB]
      have hsE : sessSlotAtOrd S x.2.base sOrd = sessSlotAtOrd S hst.base sOrd := by
        unfold sessSlotAtOrd; rw [hSe]
      have hbE : spkSlotAtOrd S x.2.base spkOrd = spkSlotAtOrd S hst.base spkOrd := by
        unfold spkSlotAtOrd; rw [hS]
      unfold deadDh3Full deadDh3 spkTargetIsV at hDead ⊢
      rw [hsE, hbE, hS, hSe,
        ← spkTargetRevealed_eq_of_spkBundles_eq _ (hst1 := x.2) (hst2 := hst) hS.symm]
      exact hDead)
  · rw [pqxdhKeyIndFgPreImpl1KeyOrd_run_eq false sOrd spkOrd uSk vSk P q hst hInv.1] at hx
    have hSh := fgStepShape_of_preImpl1Key false _ _ (some uSk) (some vSk) P q hst x hx
    rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin false _ _ _ _ P q (fun u h => hInit ⟨u, h⟩)] at hx
    have hsPre := stepSessSlot_retarget_pre sOrd q hst hInv.1
    have hbPre := stepSpkSlot_retarget_pre spkOrd q hst hInv.1
    have hsPost := hSh.stepSessSlot_post hInv.1 sOrd
    have hbPost := hSh.stepSpkSlot_post hInv.1 spkOrd
    rcases Bool.or_eq_true_iff.mp hDead with hD | hR
    · have hsLt : sessSlotAtOrd S hst.base sOrd < S.N_send_tot := by
        unfold deadDh3 at hD; rcases Bool.and_eq_true_iff.mp hD with ⟨_, hSF⟩
        cases hFS : hst.base.sessions.find? (fun s =>
            initSessionSlotIdx s.sid == sessSlotAtOrd S hst.base sOrd) with
        | none => rw [hFS] at hSF; cases hSF
        | some s0 =>
          have hEq : initSessionSlotIdx s0.sid = sessSlotAtOrd S hst.base sOrd := beq_iff_eq.mp
            (List.find?_some (p := fun s : KeyIndInitiatorEntry S =>
              initSessionSlotIdx s.sid == sessSlotAtOrd S hst.base sOrd) hFS)
          exact hEq ▸ initSessionSlotIdx_lt_of_isSendSessionId s0.sid
            (hInv.1.sess s0 (List.mem_of_find?_eq_some hFS))
      have hStepEq : stepSessSlot sOrd q hst = sessSlotAtOrd S hst.base sOrd := by
        simp [stepSessSlot, Nat.lt_of_not_ge fun hGe => Nat.ne_of_lt hsLt (ordLookup_of_ge hGe)]
      have hDPre := (deadDh3Full_retarget P _ _ _ _ (P.x25519Base vSk) hst hsPre hbPre).symm.trans hDead
      exact (deadDh3Full_retarget P _ _ _ _ (P.x25519Base vSk) x.2 hsPost hbPost).symm.trans
        (pqxdhKeyIndFgPreImpl_preserves_deadDh3Full P _ _ (hStepEq ▸ hsLt) uSk vSk q hst hDPre x hx)
    · have hRPre := (spkTargetRevealed_retarget _ _ hst hbPre).symm.trans hR
      exact Bool.or_eq_true_iff.mpr (Or.inr ((spkTargetRevealed_retarget _ _ x.2 hbPost).symm.trans
        (pqxdhKeyIndFgPreImpl_preserves_spkTargetRevealed false _ _ (some uSk) (some vSk) P q hst
          hRPre x hx)))

/-! ## Direct active-to-static step equivalences and coupling -/

private theorem fgSimInvDh1_1Key_maps {S : Setup} {b : QueryBudget} {P : Primitives}
    {R : FgSlotReps P} {uIdx bIdx : Nat} {uSk vSk : Bytes} {rem : Nat}
    {hst : KeyIndFgCutoffState S} {st : FgKeyInd1KeySimState S}
    (hInv : FgSimInvDh1_1Key S b P R uIdx bIdx uSk vSk rem hst st) :
    st.sim.base.principals.map Prod.fst = hst.base.principals.map Prod.fst ∧
    st.sim.base.spkBundles.map Prod.fst = hst.base.spkBundles.map Prod.fst := by
  rcases hInv with ⟨_, hSim, ⟨hBase, _⟩, _, _⟩
  refine ⟨?_, ?_⟩
  · rw [hSim, clearTargetSecIKAsign_base_principals, hBase]
    simp [eraseStateFg, erasePrincipalsFg, erasePrincipalEntryFg, List.map_map, Function.comp_def]
  · rw [hSim, clearTargetSecIKAsign_base_spkBundles, hBase]
    simp [eraseStateFg, eraseSpkBundlesFg, eraseSpkBundleEntryFg, List.map_map, Function.comp_def]

private theorem fgSimInvDh3_1Key_maps {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {sIdx bIdx : Nat} {uSk vSk : Bytes}
    {huSk : uSk.length = 32} {hvSk : vSk.length = 32} {rem : Nat}
    {hst : KeyIndFgCutoffState S} {st : FgKeyInd1KeySimState S}
    (hInv : FgSimInvDh3_1Key S b P hP sIdx bIdx uSk vSk huSk hvSk rem hst st) :
    st.sim.base.spkBundles.map Prod.fst = hst.base.spkBundles.map Prod.fst ∧
    st.sim.base.sessions.map KeyIndInitiatorEntry.sid =
      hst.base.sessions.map KeyIndInitiatorEntry.sid := by
  rcases hInv with ⟨hBase, _⟩
  refine ⟨?_, ?_⟩
  · rw [hBase]
    simp [eraseStateFg, eraseSpkBundlesFg, eraseSpkBundleEntryFg, List.map_map, Function.comp_def]
  · rw [hBase]; unfold eraseStateFg eraseSessionsFg eraseSessionEntryFg
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
    exact List.map_congr_left fun _ _ => by split_ifs <;> rfl

private theorem fgKeyInd1KeyActiveStep_dh1_eq {S : Setup} (b : QueryBudget)
    (P : Primitives) (uSk vSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (pOrd spkOrd maxLen : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S) (hV : BaseBounds S hst.base)
    (hPrinKeys : stA.st1.sim.base.principals.map Prod.fst = hst.base.principals.map Prod.fst)
    (hSpkKeys : stA.st1.sim.base.spkBundles.map Prod.fst = hst.base.spkBundles.map Prod.fst)
    (hRes : stA.resolvedPrin? =
      (if pOrd < hst.base.principals.length then some (prinSlotAtOrd S hst.base pOrd) else none))
    (hBud : sigBudgetSlack S b = 0 ∨ 1 ≤ stA.st1.sigBudget) :
    let U := P.x25519Base uSk; let V := P.x25519Base vSk
    (fgKeyInd1KeyActiveSimImpl (activeParamsDh1 b U V pOrd spkOrd) P uSk ddh S maxLen q).run stA =
      ((fgKeyInd1KeySimImpl P uSk ddh true (stepPrinSlot pOrd q hst) (stepSpkSlot spkOrd q hst)
          S maxLen U V q).run (toStaticSt1 b stA.st1) >>=
        fun p => pure (p.1, nextActiveState true pOrd q stA (fromStaticSt1 b p.2))) := by
  intro U V
  dsimp only [fgKeyInd1KeyActiveSimImpl, fgKeyInd1KeySimImpl, StateT_run_mk]
  cases q with
  | initPrin u =>
    exact sim_fgInitPrin1KeyActiveGdh_eq_true b P uSk ddh pOrd U u hst stA hPrinKeys
  | genSPK u j =>
    have hMatch : optNatMatches stA.resolvedPrin? u.val =
        (u.val == stepPrinSlot pOrd (.genSPK u j) hst) := by
      rw [hRes]; unfold stepPrinSlot
      by_cases hLt : pOrd < hst.base.principals.length
      · simp [hLt, optNatMatches]
      · simp [hLt, optNatMatches, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt u.isLt)]
    have hLenEq : stA.st1.sim.base.spkBundles.length = hst.base.spkBundles.length := by
      simpa using congrArg List.length hSpkKeys
    exact sim_fgGenSPK1KeyActiveGdh_eq_static b P uSk ddh true pOrd _ _ _ spkOrd maxLen U V u j
      stA hMatch (fun hAny => by
        rw [hLenEq]
        exact active_isTargetSpk_eq spkOrd u j hst hV
          ((any_map_eq Prod.fst (u.val, j.val) hSpkKeys).symm.trans hAny)) hBud
  | genOPK u j o =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh1 fgKeyInd1KeyStepPure nextActiveState
    dsimp only; simp only [toStaticSt1_sim, bind_fromStaticSt1_with_sim]
    exact sim_fgGenOPKActiveGdh_eq_false P uSk ddh true _ _ _ maxLen U V u j o stA
  | initiateOPK u i bundle =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh1 fgKeyInd1KeyStepPure
    dsimp only; simp only [toStaticSt1_sim, bind_assoc, pure_bind, fromStaticSt1_with_sim]
    exact sim_fgInitiateActiveGdh_to_stepPure P uSk ddh true pOrd (b.q_total + 1) _ _ maxLen U V
      true (.sendOPK u i) u bundle (.initiateOPK u i bundle) stA
      (by unfold fgKeyIndStepPure; dsimp only; cases bundle.opkB?.isNone <;> rfl)
      (fun _ => rfl) (fun _ => rfl)
  | initiateNoOPK u i bundle =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh1 fgKeyInd1KeyStepPure
    dsimp only; simp only [toStaticSt1_sim, bind_assoc, pure_bind, fromStaticSt1_with_sim]
    exact sim_fgInitiateActiveGdh_to_stepPure P uSk ddh true pOrd (b.q_total + 1) _ _ maxLen U V
      false (.sendNoOPK u i) u bundle (.initiateNoOPK u i bundle) stA
      (by unfold fgKeyIndStepPure; dsimp only; cases bundle.opkB?.isSome <;> rfl)
      (fun _ => rfl) (fun _ => rfl)
  | acceptOPK _ _ _ _ =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh1 liftSimStep1KeyActive fgKeyInd1KeyStepPure
      fgKeyIndStepPure nextActiveState
    simp only [Bool.false_eq_true, ↓reduceIte, toStaticSt1_sim, simulateQ_bind,
      simulateQ_gapDhWithSignFullImpl_liftGdhToSign, simulateQ_gapDhFullImpl_fgRunAcceptOPKGdh,
      simulateQ_pure]
    exact (bind_fromStaticSt1_with_sim b stA _).symm
  | _ =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh1 liftSimStep1KeyActive fgKeyInd1KeyStepPure
      nextActiveState
    simp only [toStaticSt1_sim, simulateQ_bind, simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
      simulateQ_gapDhFullImpl_fgKeyIndStep, simulateQ_pure]
    exact (bind_fromStaticSt1_with_sim b stA _).symm

private theorem fgKeyInd1KeyActiveStep_dh3_eq {S : Setup} (b : QueryBudget)
    (P : Primitives) (uSk vSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (sOrd spkOrd maxLen : Nat) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S) (hV : BaseBounds S hst.base)
    (hSpkKeys : stA.st1.sim.base.spkBundles.map Prod.fst = hst.base.spkBundles.map Prod.fst)
    (hSessSids : stA.st1.sim.base.sessions.map KeyIndInitiatorEntry.sid =
      hst.base.sessions.map KeyIndInitiatorEntry.sid)
    (hRes : stA.resolvedPrin? = none) :
    let U := P.x25519Base uSk; let V := P.x25519Base vSk
    (fgKeyInd1KeyActiveSimImpl (activeParamsDh3 b U V sOrd spkOrd) P uSk ddh S maxLen q).run stA =
      ((fgKeyInd1KeySimImpl P uSk ddh false (stepSessSlot sOrd q hst) (stepSpkSlot spkOrd q hst)
          S maxLen U V q).run stA.st1 >>=
        fun p => pure (p.1, nextActiveState false sOrd q stA p.2)) := by
  intro U V
  dsimp only [fgKeyInd1KeyActiveSimImpl, fgKeyInd1KeySimImpl, StateT_run_mk]
  cases q with
  | initPrin u =>
    exact sim_fgInitPrin1KeyActiveGdh_eq_false P uSk ddh sOrd _ _ U U u stA
  | genSPK u j =>
    have hLenEq : stA.st1.sim.base.spkBundles.length = hst.base.spkBundles.length := by
      simpa using congrArg List.length hSpkKeys
    exact sim_fgGenSPK1KeyActiveGdh_eq_none P uSk ddh sOrd _ _ _ spkOrd maxLen U V u j stA hRes
      (fun hAny => by
        rw [hLenEq]
        exact active_isTargetSpk_eq spkOrd u j hst hV
          ((any_map_eq Prod.fst (u.val, j.val) hSpkKeys).symm.trans hAny))
  | genOPK u j o =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh3 fgKeyInd1KeyStepPure nextActiveState
    dsimp only; simp only [bind_assoc, pure_bind]
    exact sim_fgGenOPKActiveGdh_eq_false P uSk ddh false _ _ _ maxLen U V u j o stA
  | initiateOPK u i bundle =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh3 fgKeyInd1KeyStepPure
    dsimp only; rw [bind_assoc]; simp only [pure_bind]
    refine sim_fgInitiateActiveGdh_to_stepPure P uSk ddh false sOrd sOrd _ _ maxLen U V true
      (.sendOPK u i) u bundle (.initiateOPK u i bundle) stA
      (by unfold fgKeyIndStepPure; dsimp only; cases bundle.opkB?.isNone <;> rfl)
      (fun _ => rfl) fun hAny => ?_
    have hLenEq : stA.st1.sim.base.sessions.length = hst.base.sessions.length := by
      simpa using congrArg List.length hSessSids
    simp only [Bool.not_false, Bool.true_and, hLenEq]
    exact active_isTargetEph_eq sOrd (.sendOPK u i) trivial (.initiateOPK u i bundle) hst
      ((any_map_eq KeyIndInitiatorEntry.sid (.sendOPK u i) hSessSids).symm.trans hAny) rfl
  | initiateNoOPK u i bundle =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh3 fgKeyInd1KeyStepPure
    dsimp only; rw [bind_assoc]; simp only [pure_bind]
    refine sim_fgInitiateActiveGdh_to_stepPure P uSk ddh false sOrd sOrd _ _ maxLen U V false
      (.sendNoOPK u i) u bundle (.initiateNoOPK u i bundle) stA
      (by unfold fgKeyIndStepPure; dsimp only; cases bundle.opkB?.isSome <;> rfl)
      (fun _ => rfl) fun hAny => ?_
    have hLenEq : stA.st1.sim.base.sessions.length = hst.base.sessions.length := by
      simpa using congrArg List.length hSessSids
    simp only [Bool.not_false, Bool.true_and, hLenEq]
    exact active_isTargetEph_eq sOrd (.sendNoOPK u i) trivial (.initiateNoOPK u i bundle) hst
      ((any_map_eq KeyIndInitiatorEntry.sid (.sendNoOPK u i) hSessSids).symm.trans hAny) rfl
  | acceptOPK _ _ _ _ =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh3 liftSimStep1KeyActive fgKeyInd1KeyStepPure
      fgKeyIndStepPure nextActiveState
    simp [simulateQ_gapDhWithSignFullImpl_liftGdhToSign, simulateQ_gapDhFullImpl_fgRunAcceptOPKGdh]
  | _ =>
    unfold fgKeyInd1KeyActiveStep activeParamsDh3 liftSimStep1KeyActive fgKeyInd1KeyStepPure
      nextActiveState
    simp only [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
      simulateQ_gapDhFullImpl_fgKeyIndStep, simulateQ_pure, bind_assoc, pure_bind]; rfl

private def FgActiveRelDh1 (S : Setup) (b : QueryBudget) (P : Primitives) (R : FgSlotReps P)
    (pOrd spkOrd : Nat) (uSk vSk : Bytes) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S) : Prop :=
  FgSimInvDh1_1Key S b P R (prinSlotAtOrd S hst.base pOrd) (spkSlotAtOrd S hst.base spkOrd) uSk vSk
    rem hst (toStaticSt1 b stA.st1) ∧
  stA.resolvedPrin? =
    (if pOrd < hst.base.principals.length then some (prinSlotAtOrd S hst.base pOrd) else none) ∧
  hst.base.spkBundles.length + rem ≤ b.q_total

private def FgActiveRelDh3 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sOrd spkOrd : Nat) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S) : Prop :=
  FgSimInvDh3_1Key S b P hP (sessSlotAtOrd S hst.base sOrd) (spkSlotAtOrd S hst.base spkOrd)
    uSk vSk huSk hvSk rem hst stA.st1 ∧
  stA.resolvedPrin? = none

private theorem fgStepCoupling_dh1Ord_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (pOrd spkOrd : Nat) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (q : KeyIndQuery S) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S)
    (hOrd : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (hDead : deadDh1Full (prinSlotAtOrd S hst.base pOrd) (spkSlotAtOrd S hst.base spkOrd) hst = false)
    (hRel : FgActiveRelDh1 S b P (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) pOrd spkOrd uSk vSk
      (rem + 1) hst stA)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp Bool)
    (hCont : ∀ r hst' stA', ValidOrdInv spkOrd (P.x25519Base vSk) hst' →
      deadDh1Full (prinSlotAtOrd S hst'.base pOrd) (spkSlotAtOrd S hst'.base spkOrd) hst' = false →
      FgActiveRelDh1 S b P (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) pOrd spkOrd uSk vSk rem
        hst' stA' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, stA')] {true})
    (hDeadCont : ∀ r hst', ValidOrdInv spkOrd (P.x25519Base vSk) hst' →
      deadDh1Full (prinSlotAtOrd S hst'.base pOrd) (spkSlotAtOrd S hst'.base spkOrd) hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl1KeyOrd true pOrd spkOrd (some uSk) (some vSk) S P q).run hst >>= k1]
        {true} ≤
      𝒟[(fgKeyInd1KeyActiveSimImpl
            (activeParamsDh1 b (P.x25519Base uSk) (P.x25519Base vSk) pOrd spkOrd)
            P uSk P.isValidDhTriple S b.q_total q).run stA >>= k2] {true} := by
  let R := FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  rcases hRel with ⟨hRelInv, hRelRes, hRelLen⟩
  have hBud : sigBudgetSlack S b = 0 ∨ 1 ≤ stA.st1.sigBudget := by
    rcases hRelInv with ⟨_, _, _, hB, _⟩; exact activeSigSlack_or_pos_of_budget hB hRelLen
  rcases fgSimInvDh1_1Key_maps hRelInv with ⟨hPrinKeys, hSpkKeys⟩
  have huPre := stepPrinSlot_retarget_pre pOrd q hst hOrd.1
  have hbPre := stepSpkSlot_retarget_pre spkOrd q hst hOrd.1
  refine stepCoupling_support_lift
    (upd := fun st1' => nextActiveState true pOrd q stA (fromStaticSt1 b st1'))
    (pqxdhKeyIndFgPreImpl1KeyOrd_run_eq true pOrd spkOrd uSk vSk P q hst hOrd.1)
    (fgKeyInd1KeyActiveStep_dh1_eq b P uSk vSk P.isValidDhTriple pOrd spkOrd b.q_total q
      hst stA hOrd.1 hPrinKeys hSpkKeys hRelRes hBud)
    k1 k2
    (fgStepCoupling_dh1_1Key S b P hP (stepPrinSlot pOrd q hst) (stepSpkSlot spkOrd q hst)
      uSk vSk huSk hvSk q rem hst (toStaticSt1 b stA.st1)
      ((deadDh1Full_retarget _ _ _ _ hst huPre.1 hbPre).symm.trans hDead)
      (fgSimInvDh1_1Key_retarget huPre.1 huPre.2 hbPre hRelInv))
    hCont hDeadCont (fun r hst' hx => ?_)
  have hOrd' := pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv true pOrd spkOrd uSk vSk P q
    hst hOrd (r, hst') hx
  dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk] at hx
  have hSh := fgStepShape_of_preImpl1Key true _ _ (some uSk) (some vSk) P q hst (r, hst') hx
  have huPost := hSh.stepPrinSlot_post pOrd
  have hbPost := hSh.stepSpkSlot_post hOrd.1 spkOrd
  have hLen' : hst'.base.spkBundles.length + rem ≤ b.q_total := by
    have := hSh.lengths_mono.2.2.1; dsimp only at this; omega
  refine ⟨hOrd', (deadDh1Full_retarget _ _ _ _ hst' (Or.inl huPost) hbPost).symm, fun st1' hInv' => ?_⟩
  have hInvOrd' := fgSimInvDh1_1Key_retarget (Or.inl huPost) (Or.inl huPost) hbPost hInv'
  have hRound : toStaticSt1 b (fromStaticSt1 b st1') = st1' := by
    rcases hInvOrd' with ⟨_, _, _, hB', _⟩
    exact toStaticSt1_fromStaticSt1_of_le b st1' (activeSigSlack_le_of_budget hB' hLen')
  exact ⟨by simpa only [nextActiveState_st1, hRound] using hInvOrd',
    hSh.resolvedPrin_post pOrd stA (fromStaticSt1 b st1') hPrinKeys hRelRes, hLen'⟩

private theorem fgStepCoupling_dh3Ord_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sOrd spkOrd : Nat) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (q : KeyIndQuery S) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S)
    (hOrd : ValidOrdInv spkOrd (P.x25519Base vSk) hst)
    (hDead : deadDh3Full P (sessSlotAtOrd S hst.base sOrd) (spkSlotAtOrd S hst.base spkOrd)
      (P.x25519Base vSk) hst = false)
    (hRel : FgActiveRelDh3 S b P hP sOrd spkOrd uSk vSk huSk hvSk (rem + 1) hst stA)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp Bool)
    (hCont : ∀ r hst' stA', ValidOrdInv spkOrd (P.x25519Base vSk) hst' →
      deadDh3Full P (sessSlotAtOrd S hst'.base sOrd) (spkSlotAtOrd S hst'.base spkOrd)
        (P.x25519Base vSk) hst' = false →
      FgActiveRelDh3 S b P hP sOrd spkOrd uSk vSk huSk hvSk rem hst' stA' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, stA')] {true})
    (hDeadCont : ∀ r hst', ValidOrdInv spkOrd (P.x25519Base vSk) hst' →
      deadDh3Full P (sessSlotAtOrd S hst'.base sOrd) (spkSlotAtOrd S hst'.base spkOrd)
        (P.x25519Base vSk) hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl1KeyOrd false sOrd spkOrd (some uSk) (some vSk) S P q).run hst >>= k1]
        {true} ≤
      𝒟[(fgKeyInd1KeyActiveSimImpl
            (activeParamsDh3 b (P.x25519Base uSk) (P.x25519Base vSk) sOrd spkOrd)
            P uSk P.isValidDhTriple S b.q_total q).run stA >>= k2] {true} := by
  rcases fgSimInvDh3_1Key_maps hRel.1 with ⟨hSpkKeys, hSessSids⟩
  have hsPre := stepSessSlot_retarget_pre sOrd q hst hOrd.1
  have hbPre := stepSpkSlot_retarget_pre spkOrd q hst hOrd.1
  refine stepCoupling_support_lift (upd := fun st1' => nextActiveState false sOrd q stA st1')
    (pqxdhKeyIndFgPreImpl1KeyOrd_run_eq false sOrd spkOrd uSk vSk P q hst hOrd.1)
    (fgKeyInd1KeyActiveStep_dh3_eq b P uSk vSk P.isValidDhTriple sOrd spkOrd b.q_total q
      hst stA hOrd.1 hSpkKeys hSessSids hRel.2)
    k1 k2
    (fgStepCoupling_dh3_1Key S b P hP (stepSessSlot sOrd q hst) (stepSpkSlot spkOrd q hst)
      uSk vSk huSk hvSk q rem hst stA.st1
      ((deadDh3Full_retarget P _ _ _ _ (P.x25519Base vSk) hst hsPre hbPre).symm.trans hDead)
      (fgSimInvDh3_1Key_retarget hsPre hbPre hRel.1))
    hCont hDeadCont (fun r hst' hx => ?_)
  have hOrd' := pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv false sOrd spkOrd uSk vSk P q
    hst hOrd (r, hst') hx
  dsimp only [pqxdhKeyIndFgPreImpl1KeyOrd, StateT_run_mk] at hx
  have hSh := fgStepShape_of_preImpl1Key false _ _ (some uSk) (some vSk) P q hst (r, hst') hx
  have hsPost := hSh.stepSessSlot_post hOrd.1 sOrd
  have hbPost := hSh.stepSpkSlot_post hOrd.1 spkOrd
  exact ⟨hOrd', (deadDh3Full_retarget P _ _ _ _ (P.x25519Base vSk) hst' hsPost hbPost).symm,
    fun st1' hInv' =>
      ⟨by simpa only [nextActiveState_st1] using fgSimInvDh3_1Key_retarget hsPost hbPost hInv',
       (nextActiveState_false_resolvedPrin sOrd q stA st1').trans hRel.2⟩⟩

/-! ## Public creation-order per-ordinal `DH1` and `DH3` bounds -/

/-- Creation-order per-ordinal `GapDhWithSign` bound for Leg `DH1` (`IK_A` at `pOrd`,
    `SPK_B` at `spkOrd`) against `fgKeyInd1KeyGapDhActiveAdvAt true pOrd spkOrd S b A`. -/
theorem prob_badKeyIndFgDh1OrdAt_1Key_le_gapDhWithSign_active
    (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (KeyIndAdversary S) b)
    (pOrd : Nat) (_hpOrd : pOrd < activeIdCount S b.q_on)
    (spkOrd : Nat) (_hspkOrd : spkOrd < activeSpkCount S b.q_on) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh1OrdAt P b.q_ro pOrd spkOrd x.2.2.base x.2.2.advRoLog)]
        {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8
        (fgKeyInd1KeyGapDhActiveAdvAt true pOrd spkOrd S b A) :=
  prob_badKeyIndFgOrd_le_gapDhWithSign_active S b P A
    (fun U V => activeParamsDh1 b U V pOrd spkOrd)
    (fgKeyInd1KeyGapDhActiveAdvAt true pOrd spkOrd S b A) (fun _ _ => rfl)
    (fun s => badKeyIndFgDh1OrdAt P b.q_ro pOrd spkOrd s.base s.advRoLog)
    (fun uSk vSk => pqxdhKeyIndFgPreImpl1KeyOrd true pOrd spkOrd (some uSk) (some vSk) S P)
    (evalDist_runKeyIndFgSim1Key_eq_preSample_ord true pOrd spkOrd P A.1)
    (fun _ vSk => ValidOrdInv spkOrd (P.x25519Base vSk))
    (fun _ _ s1 => deadDh1Full (prinSlotAtOrd S s1.base pOrd) (spkSlotAtOrd S s1.base spkOrd) s1)
    (fun uSk vSk hu hv => FgActiveRelDh1 S b P (FgSlotReps.ofDh1 P hP uSk vSk hu hv)
      pOrd spkOrd uSk vSk)
    (fun uSk vSk _ _ q s1 hI x hx =>
      pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv true pOrd spkOrd uSk vSk P q s1 hI x hx)
    (fun uSk vSk _ _ q s1 hI hD x hx =>
      pqxdhKeyIndFgPreImpl1KeyOrd_preserves_deadDh1Ord pOrd spkOrd uSk vSk P q s1 hI hD x hx)
    (fun uSk vSk hu hv q rem s1 s2 hI hDF hRel k1 k2 hC hDC =>
      fgStepCoupling_dh1Ord_1Key S b P hP pOrd spkOrd uSk vSk hu hv q rem s1 s2 hI hDF hRel
        k1 k2 hC hDC)
    (fun _ _ _ _ s1 _ hD => by
      unfold badKeyIndFgDh1OrdAt; exact badKeyIndFgDh1At_eq_false_of_deadDh1Full P b.q_ro _ _ s1 hD)
    (fun uSk vSk hu hv a rem s1 s2 _ hDF hRel => by
      unfold badKeyIndFgDh1OrdAt fgKeyInd1KeyActiveFinishPure activeParamsDh1
      simp only [beq_self_eq_true, ↓reduceIte]
      have hT := fgSimInvDh1_1Key_terminal_le S b P hP (FgSlotReps.ofDh1 P hP uSk vSk hu hv)
        b.q_ro _ _ uSk vSk a rem s1 (toStaticSt1 b s2.st1) hDF hRel.1
      rw [toStaticSt1_sim] at hT; exact hT)
    (fun uSk vSk hu hv secb => ⟨validOrdInv_empty spkOrd (P.x25519Base vSk) secb,
      by rw [toStaticSt1_empty]
         exact fgSimInvDh1_1Key_empty S b P (FgSlotReps.ofDh1 P hP uSk vSk hu hv) _ _ uSk vSk secb,
      by simp [KeyIndFgCutoffState.empty, FgKeyInd1KeyActiveSimState.empty, KeyIndState.empty],
      by simp [KeyIndFgCutoffState.empty, KeyIndState.empty]⟩)

/-- Creation-order per-ordinal `GapDhWithSign` bound for Leg `DH3` (`EK_A` at `sOrd`,
    `SPK_B` at `spkOrd`) against `fgKeyInd1KeyGapDhActiveAdvAt false sOrd spkOrd S b A`. -/
theorem prob_badKeyIndFgDh3OrdAt_1Key_le_gapDhWithSign_active
    (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (KeyIndAdversary S) b)
    (sOrd : Nat) (_hsOrd : sOrd < activeSendCount S b.q_on)
    (spkOrd : Nat) (_hspkOrd : spkOrd < activeSpkCount S b.q_on) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh3OrdAt P b.q_ro sOrd spkOrd x.2.2.base x.2.2.advRoLog)]
        {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8
        (fgKeyInd1KeyGapDhActiveAdvAt false sOrd spkOrd S b A) :=
  prob_badKeyIndFgOrd_le_gapDhWithSign_active S b P A
    (fun U V => activeParamsDh3 b U V sOrd spkOrd)
    (fgKeyInd1KeyGapDhActiveAdvAt false sOrd spkOrd S b A) (fun _ _ => rfl)
    (fun s => badKeyIndFgDh3OrdAt P b.q_ro sOrd spkOrd s.base s.advRoLog)
    (fun uSk vSk => pqxdhKeyIndFgPreImpl1KeyOrd false sOrd spkOrd (some uSk) (some vSk) S P)
    (evalDist_runKeyIndFgSim1Key_eq_preSample_ord false sOrd spkOrd P A.1)
    (fun _ vSk => ValidOrdInv spkOrd (P.x25519Base vSk))
    (fun _ vSk s1 => deadDh3Full P (sessSlotAtOrd S s1.base sOrd)
      (spkSlotAtOrd S s1.base spkOrd) (P.x25519Base vSk) s1)
    (fun uSk vSk hu hv => FgActiveRelDh3 S b P hP sOrd spkOrd uSk vSk hu hv)
    (fun uSk vSk _ _ q s1 hI x hx =>
      pqxdhKeyIndFgPreImpl1KeyOrd_preserves_validOrdInv false sOrd spkOrd uSk vSk P q s1 hI x hx)
    (fun uSk vSk _ _ q s1 hI hD x hx =>
      pqxdhKeyIndFgPreImpl1KeyOrd_preserves_deadDh3Ord sOrd spkOrd uSk vSk P q s1 hI hD x hx)
    (fun uSk vSk hu hv q rem s1 s2 hI hDF hRel k1 k2 hC hDC =>
      fgStepCoupling_dh3Ord_1Key S b P hP sOrd spkOrd uSk vSk hu hv q rem s1 s2 hI hDF hRel
        k1 k2 hC hDC)
    (fun _ vSk _ _ s1 _ hD => by
      unfold badKeyIndFgDh3OrdAt
      exact badKeyIndFgDh3At_eq_false_of_deadDh3Full P b.q_ro _ _ (P.x25519Base vSk) s1 hD)
    (fun uSk vSk hu hv a rem s1 s2 _ hDF hRel => by
      unfold badKeyIndFgDh3OrdAt fgKeyInd1KeyActiveFinishPure activeParamsDh3
      simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact fgSimInvDh3_terminal_le S b P hP b.q_ro _ _ uSk vSk hu hv a rem s1 s2.st1.sim hDF hRel.1)
    (fun uSk vSk hu hv secb => ⟨validOrdInv_empty spkOrd (P.x25519Base vSk) secb,
      fgSimInvDh3_empty S b P hP _ _ uSk vSk hu hv secb, rfl⟩)

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhHop
