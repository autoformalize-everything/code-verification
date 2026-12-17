/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.NodesShiftReadyCommon
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
# Shared DAG-Based `NoDhFlip`-Free Keygen Shift Non-Collision Kit

Factors out the common machinery shared across DAG-certified Binary `NodesDag` / `NodesMemoCol`
modules (such as `KeepOpk` and `EvictedChainSkippedKey`):
1. Decidable suffix checks (`isSuffixBool`) and parameterized `extraLeavesDagDisjointBool` /
   `DagExtraDisjoint` certificates.
2. Parameterized 4-way shifted memo-entry invariant `DagSafeEntryKg` and its 16-case
   `MemoCollisionOnKeygen` refutation `not_memoCollisionOnKeygen_of_dagSafeEntry`.
3. `dagSafeEntryKg_of_shiftTermReady` (M1/M2/M3 `gamma'_memo_shiftTerm` lift),
   `dagSafeEntryKg_of_noFlip` (M1/M2 `gamma'_memo_shiftTerm_noFlip` lift),
   `serialize_pqxdh_extra_dagSafeEntry`, and `gamma_recvTailTerm_ends0100`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Binary.NodesDagShiftKit

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet (RecvChain TRSignalMsg TRState litByte)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics TrialCtx VisEntry assumedInjective gamma gamma' node ofByteArray
   pubBytes randTerm trialTerms)
open DY.Libsignal.Composed.Refinement.Keygen
  (ExternContractsHoldKeygen KeygenSetup MemoCollisionOnKeygen assumedInjectiveKg
   keygenLrKyberSeed plaintextTermsKg prefixTermsKeygen realOpaqueSem)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (concatPrefixes_append_eq concatPrefixes_cons concatPrefixes_nil
   slowNat_serialize_succ slowNat_serialize_zero)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (bool_serialize_singleton_head)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (bridgeSem gamma'_patchInterpForKeygen patchInterpForKeygen patchInterpForKeygen_pubBytes)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (dhNormalized_sym dhSkSubterms dhSkSubterms_sym mapRandIdx_dhPk noOpaqueInDh_sym noRand11_17_sym
   shiftGhost shiftIdx shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
  (gamma'_memo_shiftTerm gamma_shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace (shiftLocalTR)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (assumedInjectiveKg_shiftTerm strictShiftSafe_sym strictShiftSafe_to_shiftSafe)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ShiftMemoTermOk gamma'_memo_shiftTerm_noFlip shiftPqxdhSerNameBytes
   stateAnchorPair_shiftLocalTR trStateProxyRoots_shiftLocalTR)
open BugInjection.Proofs.Binary.NodesShiftReadyCommon
  (ShiftTermReady gamma'_concat_local gamma'_lit_local gamma'_rand_local
   serialize_pqxdh_memo_all_local shiftTermReady_bool_ser shiftTermReady_computeMac
   shiftTermReady_lit shiftTermReady_recvTailTerm shiftTermReady_slowNat_ser
   shiftTermReady_slowString_ser shiftTermReady_trMsgKeys shiftTermReady_uint32_ser
   trStateProxyRoots_memo_sub_serialize_local)

/-! ## 1. Suffix Check & Parameterized DAG/Extra-Leaf Disjointness -/

/-- Decidable suffix test matching `List.IsSuffix`. -/
@[expose] def isSuffixBool (s t : HwBytes) : Bool :=
  decide (s.length ≤ t.length) && (t.drop (t.length - s.length) == s)

theorem not_isSuffix_of_bool_false {s t : HwBytes} (h : isSuffixBool s t = false) :
    ¬ (s <:+ t) := by
  intro hsuf
  obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsuf
  unfold isSuffixBool at h
  rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h
  exact h hdrop

/-- Kernel-reducible 5-part disjointness check for `extraLeaves` against a real-primitive DAG. -/
@[expose] def extraLeavesDagDisjointBool (dagSize : Nat) (dagBytesOf : Nat → HwBytes)
    (dagAiOf : Nat → Bool) (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  extraLeaves.all (fun e => decide (8 ≤ e.2.2.length)) &&
  extraLeaves.all (fun e => !(isSuffixBool [0x01#8, 0x00#8] e.2.2)) &&
  extraLeaves.all (fun e => (List.range dagSize).all (fun id => e.2.2 != dagBytesOf id)) &&
  extraLeaves.all (fun e₁ => extraLeaves.all (fun e₂ =>
    (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
    !(isSuffixBool e₂.2.2 e₁.2.2))) &&
  (List.range dagSize).all (fun id =>
    !(dagAiOf id) || extraLeaves.all (fun e => !(isSuffixBool e.2.2 (dagBytesOf id))))

/-- Bundled DAG + extra-leaf non-collision hypotheses consumed by the 16-case refutation. -/
structure DagExtraDisjoint (dagSize : Nat) (dagBytesOf : Nat → HwBytes)
    (dagAiOf : Nat → Bool) (extraLeaves : List (Nat × Nat × HwBytes)) : Prop where
  exLen : ∀ e ∈ extraLeaves, 8 ≤ e.2.2.length
  exNo0100 : ∀ e ∈ extraLeaves, ¬ ([0x01#8, 0x00#8] <:+ e.2.2)
  exNeDag : ∀ e ∈ extraLeaves, ∀ id < dagSize, e.2.2 ≠ dagBytesOf id
  exPair : ∀ e₁ ∈ extraLeaves, ∀ e₂ ∈ extraLeaves,
    e₂.2.2 <:+ e₁.2.2 → e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 ∧ e₁.2.2 = e₂.2.2
  dagNoExSuf : ∀ id < dagSize, dagAiOf id = true →
    ∀ e ∈ extraLeaves, ¬ (e.2.2 <:+ dagBytesOf id)
  aiLen : ∀ id < dagSize, dagAiOf id = true → 8 ≤ (dagBytesOf id).length
  dagNo0100 : ∀ {id}, id < dagSize → dagAiOf id = true → ¬ ([0x01#8, 0x00#8] <:+ dagBytesOf id)
  dagNoCol : ∀ id₁ < dagSize, ∀ id₂ < dagSize,
    (dagAiOf id₁ = true ∨ dagAiOf id₂ = true) → dagBytesOf id₁ = dagBytesOf id₂ → id₁ = id₂

theorem dagExtraDisjoint_of_bool {dagSize : Nat} {dagBytesOf : Nat → HwBytes}
    {dagAiOf : Nat → Bool} {extraLeaves : List (Nat × Nat × HwBytes)}
    (hExOk : extraLeavesDagDisjointBool dagSize dagBytesOf dagAiOf extraLeaves = true)
    (hAiLen : ∀ id < dagSize, dagAiOf id = true → 8 ≤ (dagBytesOf id).length)
    (hNo0100 : ∀ {id}, id < dagSize → dagAiOf id = true → ¬ ([0x01#8, 0x00#8] <:+ dagBytesOf id))
    (hNoCol : ∀ id₁ < dagSize, ∀ id₂ < dagSize,
      (dagAiOf id₁ = true ∨ dagAiOf id₂ = true) → dagBytesOf id₁ = dagBytesOf id₂ → id₁ = id₂) :
    DagExtraDisjoint dagSize dagBytesOf dagAiOf extraLeaves := by
  unfold extraLeavesDagDisjointBool at hExOk
  simp only [Bool.and_eq_true] at hExOk
  obtain ⟨⟨⟨⟨hE1, hE2⟩, hE3⟩, hE4⟩, hE5⟩ := hExOk
  refine ⟨fun e he => of_decide_eq_true (List.all_eq_true.mp hE1 e he),
    fun e he => not_isSuffix_of_bool_false
      (by simpa [Bool.not_eq_true'] using List.all_eq_true.mp hE2 e he),
    fun e he id hid => bne_iff_ne.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hE3 e he) id (List.mem_range.mpr hid)),
    fun e₁ he₁ e₂ he₂ hsuf => ?_, fun id hid hai e he => ?_, hAiLen, hNo0100, hNoCol⟩
  · have h := List.all_eq_true.mp (List.all_eq_true.mp hE4 e₁ he₁) e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | hnot
    · exact ⟨h1, h2, h3⟩
    · exact False.elim (not_isSuffix_of_bool_false hnot hsuf)
  · have h := List.all_eq_true.mp hE5 id (List.mem_range.mpr hid)
    simp only [hai, Bool.not_true, Bool.false_or] at h
    exact not_isSuffix_of_bool_false (by simpa [Bool.not_eq_true'] using List.all_eq_true.mp h e he)

/-! ## 2. 4-Way `DagSafeEntryKg` & 16-Case `MemoCollisionOnKeygen` Refutation -/

/-- Legacy 3-way DAG memo-entry invariant (matching `DagDefsReal.SafeEntry2` and
`RecvMemoRealWalk0.SafeEntry2Real`). -/
@[expose] def DagSafeEntry2Legacy (dagSize : Nat) (dagShapeOf : Nat → Bytes)
    (dagBytesOf : Nat → HwBytes) (dagAiOf : Nat → Bool)
    (pts : List Bytes) (y : Bytes × Bytes × HwBytes) : Prop :=
  (y.1 ∈ pts ∧ y.2.2.length < 8) ∨
  (assumedInjective y.1 = false ∧ (y.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ y.2.2)) ∨
  (∃ id < dagSize, y.2.1 = dagShapeOf id ∧ y.2.2 = dagBytesOf id ∧
    (assumedInjective y.1 = true → dagAiOf id = true))

/-- Shifted 4-way DAG + extra-leaves memo-entry invariant. -/
@[expose] def DagSafeEntryKg (L₀ Δ dagSize : Nat) (dagShapeOf : Nat → Bytes)
    (dagBytesOf : Nat → HwBytes) (dagAiOf : Nat → Bool)
    (extraLeaves : List (Nat × Nat × HwBytes)) (ptsN : List Bytes)
    (z : Bytes × Bytes × HwBytes) : Prop :=
  (z.1 ∈ ptsN ∧ z.2.2.length < 8) ∨
  (assumedInjectiveKg z.1 = false ∧
    (z.2.2.length < 8 ∨
     [0x01#8, 0x00#8] <:+ z.2.2 ∨
     ∃ e ∈ extraLeaves, e.2.2 <:+ z.2.2 ∧ e.2.2.length < z.2.2.length)) ∨
  (∃ id < dagSize,
    z.2.1 = shiftTerm L₀ Δ (dagShapeOf id) ∧
    z.2.2 = dagBytesOf id ∧
    (assumedInjectiveKg z.1 = true → dagAiOf id = true)) ∨
  (∃ e ∈ extraLeaves, z = (randTerm e.1 e.2.1, randTerm e.1 e.2.1, e.2.2))

/-- 16-case `MemoCollisionOnKeygen` refutation from `DagSafeEntryKg` + `DagExtraDisjoint`. -/
theorem not_memoCollisionOnKeygen_of_dagSafeEntry
    {L₀ Δ dagSize : Nat} {dagShapeOf : Nat → Bytes} {dagBytesOf : Nat → HwBytes}
    {dagAiOf : Nat → Bool} {extraLeaves : List (Nat × Nat × HwBytes)}
    {interp : ExternInterpretation} {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry} {newTerms : List Bytes}
    (hDisj : DagExtraDisjoint dagSize dagBytesOf dagAiOf extraLeaves)
    (hPref : ∀ t ∈ prefixTermsKeygen ks tr vis,
      ∀ z ∈ (gamma' interp S g t).memo,
        DagSafeEntryKg L₀ Δ dagSize dagShapeOf dagBytesOf dagAiOf extraLeaves
          (plaintextTermsKg vis) z)
    (hNew : ∀ t ∈ newTerms,
      ∀ z ∈ (gamma' interp S g t).memo,
        DagSafeEntryKg L₀ Δ dagSize dagShapeOf dagBytesOf dagAiOf extraLeaves
          (plaintextTermsKg vis) z) :
    ¬ MemoCollisionOnKeygen interp ks S g known tr vis newTerms [] := by
  rintro ⟨x₁, hx₁_raw, x₂, hx₂_raw, hsh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [List.append_nil] at hpt₁ hpt₂
  have hs₁ : DagSafeEntryKg L₀ Δ dagSize dagShapeOf dagBytesOf dagAiOf extraLeaves
      (plaintextTermsKg vis) x₁ := by
    obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁_raw
    exact hNew t₁ ht₁ x₁ hmx₁
  have hs₂ : DagSafeEntryKg L₀ Δ dagSize dagShapeOf dagBytesOf dagAiOf extraLeaves
      (plaintextTermsKg vis) x₂ := by
    rcases List.mem_append.mp hx₂_raw with hx₂_p | hx₂_n
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_p
      exact hPref t₂ ht₂ x₂ hmx₂
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_n
      exact hNew t₂ ht₂ x₂ hmx₂
  have hNonInjVsDag : ∀ {x y : Bytes × Bytes × HwBytes} {id : Nat},
      assumedInjectiveKg x.1 = false →
      (x.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ x.2.2 ∨
        ∃ e ∈ extraLeaves, e.2.2 <:+ x.2.2 ∧ e.2.2.length < x.2.2.length) →
      id < dagSize → y.2.2 = dagBytesOf id → (assumedInjectiveKg y.1 = true → dagAiOf id = true) →
      (assumedInjectiveKg x.1 = true ∨ assumedInjectiveKg y.1 = true) →
      x.2.2 = y.2.2 → False := by
    intro x y id hnai hni hid hb hai hin hbeq
    have hai' : dagAiOf id = true := by
      rcases hin with h | h
      · rw [hnai] at h; cases h
      · exact hai h
    rcases hni with hlt | hsfx | ⟨e, he, hsuf, _⟩
    · have h8 := hDisj.aiLen id hid hai'; rw [hbeq, hb] at hlt; omega
    · rw [hbeq, hb] at hsfx; exact hDisj.dagNo0100 hid hai' hsfx
    · rw [hbeq, hb] at hsuf; exact hDisj.dagNoExSuf id hid hai' e he hsuf
  have hNonInjVsEx : ∀ {x : Bytes × Bytes × HwBytes} {e₂ : Nat × Nat × HwBytes},
      (x.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ x.2.2 ∨
        ∃ e ∈ extraLeaves, e.2.2 <:+ x.2.2 ∧ e.2.2.length < x.2.2.length) →
      e₂ ∈ extraLeaves → x.2.2 = e₂.2.2 → False := by
    intro x e₂ hni he₂ hbeq
    rcases hni with hlt | hsfx | ⟨e, he, hsuf, hlt⟩
    · have h8 := hDisj.exLen e₂ he₂; rw [hbeq] at hlt; omega
    · rw [hbeq] at hsfx; exact hDisj.exNo0100 e₂ he₂ hsfx
    · rw [hbeq] at hsuf hlt
      obtain ⟨_, _, heq⟩ := hDisj.exPair e₂ he₂ e he hsuf
      rw [heq] at hlt; omega
  rcases hs₁ with ⟨hm₁, hlen₁⟩ | ⟨hnai₁, hni₁⟩ | ⟨id₁, hid₁, hsh₁, hb₁, hai₁⟩ | ⟨e₁, he₁, rfl⟩
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩ | ⟨e₂, he₂, rfl⟩
    · exact (hpt₁ hm₁).1 hm₂
    · have := (hpt₁ hm₁).2.1; rw [hnai₂] at this; cases this
    · have h8 := hDisj.aiLen id₂ hid₂ (hai₂ (hpt₁ hm₁).2.1); rw [hbytes, hb₂] at hlen₁; omega
    · have h8 := hDisj.exLen e₂ he₂; dsimp only at hbytes; rw [hbytes] at hlen₁; omega
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩ | ⟨e₂, he₂, rfl⟩
    · have := (hpt₂ hm₂).2.1; rw [hnai₁] at this; cases this
    · rcases hinj with h | h
      · rw [hnai₁] at h; cases h
      · rw [hnai₂] at h; cases h
    · exact hNonInjVsDag hnai₁ hni₁ hid₂ hb₂ hai₂ hinj hbytes
    · exact hNonInjVsEx hni₁ he₂ hbytes
  · rcases hs₂ with ⟨hm₂, hlen₂⟩ | ⟨hnai₂, hni₂⟩ | ⟨id₂, hid₂, hsh₂, hb₂, hai₂⟩ | ⟨e₂, he₂, rfl⟩
    · have h8 := hDisj.aiLen id₁ hid₁ (hai₁ (hpt₂ hm₂).2.1); rw [← hbytes, hb₁] at hlen₂; omega
    · exact hNonInjVsDag hnai₂ hni₂ hid₁ hb₁ hai₁ hinj.symm hbytes.symm
    · have hor : dagAiOf id₁ = true ∨ dagAiOf id₂ = true := by
        rcases hinj with h | h
        · exact Or.inl (hai₁ h)
        · exact Or.inr (hai₂ h)
      have hideq := hDisj.dagNoCol id₁ hid₁ id₂ hid₂ hor (hb₁.symm.trans (hbytes.trans hb₂))
      subst hideq; exact hsh (hsh₁.trans hsh₂.symm)
    · exact hDisj.exNeDag e₂ he₂ id₁ hid₁ (hbytes.symm.trans hb₁)
  · rcases hs₂ with ⟨_, hlen₂⟩ | ⟨_, hni₂⟩ | ⟨id₂, hid₂, _, hb₂, _⟩ | ⟨e₂, he₂, rfl⟩
    · have h8 := hDisj.exLen e₁ he₁; dsimp only at hbytes; rw [← hbytes] at hlen₂; omega
    · exact hNonInjVsEx hni₂ he₁ hbytes.symm
    · exact hDisj.exNeDag e₁ he₁ id₂ hid₂ (hbytes.trans hb₂)
    · dsimp only at hbytes hsh
      obtain ⟨h1, h2, _⟩ := hDisj.exPair e₁ he₁ e₂ he₂ (by rw [hbytes])
      rw [h1, h2] at hsh; exact hsh rfl

/-! ## 3. Shift-Lift Bridges (M1/M2/M3, No-Flip, Extra `PQXDHState`, and `recvTailTerm`) -/

theorem dagSafeEntryKg_of_legacy {L₀ Δ dagSize : Nat} {dagShapeOf : Nat → Bytes}
    {dagBytesOf : Nat → HwBytes} {dagAiOf : Nat → Bool}
    {extraLeaves : List (Nat × Nat × HwBytes)} {pts0 : List Bytes} {y : Bytes × Bytes × HwBytes}
    (hy : DagSafeEntry2Legacy dagSize dagShapeOf dagBytesOf dagAiOf pts0 y) :
    DagSafeEntryKg L₀ Δ dagSize dagShapeOf dagBytesOf dagAiOf extraLeaves
      (pts0.map (shiftTerm L₀ Δ)) (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2) := by
  rcases hy with ⟨hpt, hlen⟩ | ⟨hnai, hlt | hsfx⟩ | ⟨id, hid, hsh, hbs, hai⟩
  · exact Or.inl ⟨List.mem_map_of_mem hpt, hlen⟩
  · exact Or.inr (Or.inl ⟨by rw [assumedInjectiveKg_shiftTerm]; exact hnai, Or.inl hlt⟩)
  · exact Or.inr (Or.inl ⟨by rw [assumedInjectiveKg_shiftTerm]; exact hnai, Or.inr (Or.inl hsfx)⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨id, hid, congrArg (shiftTerm L₀ Δ) hsh, hbs, fun haiKg => ?_⟩))
    rw [assumedInjectiveKg_shiftTerm] at haiKg; exact hai haiKg

theorem dagSafeEntryKg_of_shiftTermReady
    {L₀ Δ dagSize : Nat} {dagShapeOf : Nat → Bytes} {dagBytesOf : Nat → HwBytes}
    {dagAiOf : Nat → Bool} {extraLeaves : List (Nat × Nat × HwBytes)}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {g0 : Ghost} {pts0 : List Bytes} {P : Bytes → Prop} {t0 : Bytes}
    (hc : ExternContractsHoldKeygen interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    (h16_in : (16, 64, keygenLrKyberSeed ks.coinsB) ∈ extraLeaves)
    (hP_dag : ∀ b, P b → ∃ id < dagSize,
      dagShapeOf id = dhPk b ∧
      pubBytes (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 b) = dagBytesOf id ∧
      dagAiOf id = true)
    (hsm2 : ∀ y ∈ (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 t0).memo,
      DagSafeEntry2Legacy dagSize dagShapeOf dagBytesOf dagAiOf pts0 y)
    (hrdy : ShiftTermReady P t0) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0)
        (shiftTerm L₀ Δ t0)).memo,
      DagSafeEntryKg L₀ Δ dagSize dagShapeOf dagBytesOf dagAiOf extraLeaves
        (pts0.map (shiftTerm L₀ Δ)) z := by
  let S0 := bridgeSem interp ks
  have hmemo_patch :
      (gamma' interp S0 g0 t0).memo =
      (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) S0 g0 t0).memo :=
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.memo
      (gamma'_patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB) S0 g0 t0).symm
  have hgam_patch : ∀ b, gamma interp S0 g0 b =
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) S0 g0 b := fun b =>
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
      (gamma'_patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB) S0 g0 b).symm
  intro z hz
  rcases gamma'_memo_shiftTerm hc.1 hL0 h11 h16 h17
      hrdy.1.1 hrdy.1.2.1 (strictShiftSafe_to_shiftSafe hrdy.1.2.2.1 interp ks g0)
      hrdy.1.2.2.2 z hz with
    ⟨y, hy, rfl, _, _⟩ | rfl | ⟨b, hb_mem, rfl, _, _, _⟩
  · exact dagSafeEntryKg_of_legacy (hsm2 y (hmemo_patch ▸ hy))
  · exact Or.inr (Or.inr (Or.inr ⟨(16, 64, keygenLrKyberSeed ks.coinsB), h16_in, rfl⟩))
  · obtain ⟨id, hid, hsh_id, hbs_id, hai_id⟩ := hP_dag b (hrdy.2 b hb_mem)
    refine Or.inr (Or.inr (Or.inl ⟨id, hid, ?_, ?_, fun _ => hai_id⟩))
    · dsimp only; rw [hsh_id]; exact (mapRandIdx_dhPk (shiftIdx L₀ Δ) b).symm
    · dsimp only; rw [hgam_patch b, ← patchInterpForKeygen_pubBytes]; exact hbs_id

theorem dagSafeEntryKg_of_noFlip
    {L₀ Δ dagSize : Nat} {dagShapeOf : Nat → Bytes} {dagBytesOf : Nat → HwBytes}
    {dagAiOf : Nat → Bool} {extraLeaves : List (Nat × Nat × HwBytes)}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {g0 : Ghost} {pts0 : List Bytes} {t0 : Bytes}
    (hc : ExternContractsHoldKeygen interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    (h16_in : (16, 64, keygenLrKyberSeed ks.coinsB) ∈ extraLeaves)
    (hsm2 : ∀ y ∈ (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 t0).memo,
      DagSafeEntry2Legacy dagSize dagShapeOf dagBytesOf dagAiOf pts0 y)
    (hok : ShiftMemoTermOk L₀ Δ t0) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0)
        (shiftTerm L₀ Δ t0)).memo,
      DagSafeEntryKg L₀ Δ dagSize dagShapeOf dagBytesOf dagAiOf extraLeaves
        (pts0.map (shiftTerm L₀ Δ)) z := by
  have hmemo_patch :
      (gamma' interp (bridgeSem interp ks) g0 t0).memo =
      (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 t0).memo :=
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.memo
      (gamma'_patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)
        (bridgeSem interp ks) g0 t0).symm
  intro z hz
  rcases gamma'_memo_shiftTerm_noFlip hc.1 hL0 h11 h16 h17 hok.1 hok.2.1 hok.2.2.1
      (strictShiftSafe_to_shiftSafe hok.2.2.2.1 interp ks g0) hok.2.2.2.2 z hz with
    ⟨y, hy, rfl, _, _⟩ | rfl
  · exact dagSafeEntryKg_of_legacy (hsm2 y (hmemo_patch ▸ hy))
  · exact Or.inr (Or.inr (Or.inr ⟨(16, 64, keygenLrKyberSeed ks.coinsB), h16_in, rfl⟩))

theorem serialize_pqxdh_extra_dagSafeEntry
    {L₀ Δ dagSize : Nat} {dagShapeOf : Nat → Bytes} {dagBytesOf : Nat → HwBytes}
    {dagAiOf : Nat → Bool} {extraLeaves : List (Nat × Nat × HwBytes)} {ptsN : List Bytes}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ls : DY.PersistentLocalState.LocalState PQXDHState} {ts sz : Nat}
    (hpart : ls.participant = "alice" ∨ ls.participant = "bob")
    (hsz : sz ≠ 0) (hsk : ls.state.sk = randTerm ts sz)
    (hmem : (ts, sz, g.σ ts sz) ∈ extraLeaves) :
    ∀ x ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo,
      DagSafeEntryKg L₀ Δ dagSize dagShapeOf dagBytesOf dagAiOf extraLeaves ptsN x := by
  intro x hx
  have hgam_sk : gamma' interp S g ls.state.sk =
      node (g.σ ts sz) (randTerm ts sz) (randTerm ts sz) [] := by
    rw [hsk]; exact gamma'_rand_local interp S g hsz
  rcases serialize_pqxdh_memo_all_local interp S g ls hpart hx with h1 | h2 | ⟨hai, hlen1 | hname⟩
  · rw [hgam_sk] at h1
    simp only [node, List.flatMap_nil, List.mem_singleton] at h1; subst h1
    exact Or.inr (Or.inr (Or.inr ⟨(ts, sz, g.σ ts sz), hmem, rfl⟩))
  · have hgb : gamma interp S g ls.state.sk = g.σ ts sz := by unfold gamma; rw [hgam_sk]; rfl
    rw [hgb] at h2
    exact Or.inr (Or.inl ⟨h2.1, Or.inr (Or.inr ⟨(ts, sz, g.σ ts sz), hmem, h2.2.1, h2.2.2⟩)⟩)
  · exact Or.inr (Or.inl ⟨hai, Or.inl (by omega)⟩)
  · exact Or.inr (Or.inl ⟨hai, Or.inl (by
      simp only [shiftPqxdhSerNameBytes, List.mem_cons, List.not_mem_nil, or_false] at hname
      rcases hname with h | h <;> rw [h] <;> decide)⟩)

private theorem slowNat_pos_split :
    ∀ (r : Nat),
      ∃ mid : List Bytes,
        (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize (r + 1) =
          mid ++ [litByte 1, litByte 0]
  | 0 => ⟨[], by
      obtain ⟨_, _, rfl, hf⟩ := bool_serialize_singleton_head false
      obtain ⟨_, _, rfl, ht⟩ := bool_serialize_singleton_head true
      rw [slowNat_serialize_succ, slowNat_serialize_zero, ht, hf]; rfl⟩
  | r + 1 => by
    obtain ⟨mid, ih⟩ := slowNat_pos_split r
    exact ⟨(_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true ++ mid,
      by rw [slowNat_serialize_succ, ih, List.append_assoc]⟩

private theorem gamma_concatPrefixes_suffix {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ (ps : List Bytes) {s : Bytes} {sfx : HwBytes},
      sfx <:+ gamma interp S g s →
      sfx <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s)
  | [], _, _, h => by rw [concatPrefixes_nil]; exact h
  | p :: ps, s, sfx, h => by
    rw [concatPrefixes_cons]
    have hc : gamma interp S g (DY.Concat.concat p (_root_.Comparse.concatPrefixes ps s)) =
        gamma interp S g p ++ gamma interp S g (_root_.Comparse.concatPrefixes ps s) := by
      unfold gamma; rw [gamma'_concat_local]; rfl
    rw [hc]
    exact (gamma_concatPrefixes_suffix ps h).trans (List.suffix_append _ _)

theorem gamma_recvTailTerm_ends0100 {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {c : RecvChain} (hr : 1 ≤ c.rIdx) :
    [0x01#8, 0x00#8] <:+ gamma interp S g (recvTailTerm c) := by
  have hr_eq : c.rIdx = (c.rIdx - 1) + 1 := by omega
  obtain ⟨mid, hmid⟩ := slowNat_pos_split (c.rIdx - 1)
  set s0 := DY.Concat.concat (litByte 0) (_root_.Comparse.BytesLike.empty : Bytes)
  set s1 := DY.Concat.concat (litByte 1) s0
  have hs1 : gamma interp S g s1 = [0x01#8, 0x00#8] := by
    unfold gamma s1 s0 litByte
    rw [gamma'_concat_local, gamma'_concat_local, gamma'_lit_local, gamma'_lit_local]
    change ofByteArray (ByteArray.mk #[1]) ++
      (ofByteArray (ByteArray.mk #[0]) ++ (gamma' interp S g (DY.Literal.literalToBytes .empty)).bytes) = _
    rw [gamma'_lit_local]; rfl
  have htail_eq : recvTailTerm c =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize c.index ++ mid)
        s1 := by
    unfold recvTailTerm
    rw [hr_eq, hmid, ← List.append_assoc, ← concatPrefixes_append_eq]
    simp only [concatPrefixes_cons, concatPrefixes_nil, s1, s0]
  rw [htail_eq]
  exact gamma_concatPrefixes_suffix _ ⟨[], by rw [List.nil_append, hs1]⟩

theorem gamma_stateAnchorPair_ends0100 {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ls : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hlast : ls.state.recv.getLast? = some cLast) (hr : 1 ≤ cLast.rIdx) :
    [0x01#8, 0x00#8] <:+
      gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2 := by
  have hanch : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
    unfold stateAnchorPair; rw [hlast]
  rw [hanch]
  exact (gamma_recvTailTerm_ends0100 hr).trans (List.suffix_append _ _)

theorem dagSafeEntryKg_shiftLocalTR_of_sm2
    {L₀ Δ dagSize : Nat} {dagShapeOf : Nat → Bytes} {dagBytesOf : Nat → HwBytes}
    {dagAiOf : Nat → Bool} {extraLeaves : List (Nat × Nat × HwBytes)}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {g0 : Ghost} {pts0 : List Bytes} {P : Bytes → Prop}
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hc : ExternContractsHoldKeygen interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    (h16_in : (16, 64, keygenLrKyberSeed ks.coinsB) ∈ extraLeaves)
    (hP_dag : ∀ b, P b → ∃ id < dagSize,
      dagShapeOf id = dhPk b ∧
      pubBytes (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
          (bridgeSem interp ks) g0 b) = dagBytesOf id ∧
      dagAiOf id = true)
    (hser_sm2 : ∀ y ∈ (gamma' (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (DY.Comparse.serialize ls)).memo,
      DagSafeEntry2Legacy dagSize dagShapeOf dagBytesOf dagAiOf pts0 y)
    (hpr_rdy : ∀ u ∈ trStateProxyRoots ls, ShiftTermReady P u)
    (hAnc0 : [0x01#8, 0x00#8] <:+
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (stateAnchorPair ls).1 ++
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (bridgeSem interp ks) g0 (stateAnchorPair ls).2) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0)
        (DY.Comparse.serialize (shiftLocalTR L₀ Δ ls))).memo,
      DagSafeEntryKg L₀ Δ dagSize dagShapeOf dagBytesOf dagAiOf extraLeaves
        (pts0.map (shiftTerm L₀ Δ)) z := by
  let interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)
  let S0 := bridgeSem interp ks
  let SN := realOpaqueSem interp
  let gN := shiftGhost ks L₀ Δ g0
  intro z hz
  rcases serialize_localTR_memo interp SN gN (shiftLocalTR L₀ Δ ls) hz with
    ⟨rN, hrN, hmrN⟩ | ⟨hnai, hsuf⟩
  · rw [trStateProxyRoots_shiftLocalTR] at hrN
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hrN
    have hu_sm2 : ∀ y ∈ (gamma' interp' S0 g0 u).memo,
        DagSafeEntry2Legacy dagSize dagShapeOf dagBytesOf dagAiOf pts0 y := fun y hy => by
      rcases trStateProxyRoots_memo_sub_serialize_local interp' S0 g0 ls hu hy with hmem | ⟨h1, h2⟩
      · exact hser_sm2 y hmem
      · exact Or.inr (Or.inl ⟨h1, Or.inl (by omega)⟩)
    exact dagSafeEntryKg_of_shiftTermReady hc hL0 h11 h16 h17 h16_in hP_dag hu_sm2 (hpr_rdy u hu) z hmrN
  · have hsg : ∀ t0, ShiftTermReady P t0 →
        gamma interp SN gN (shiftTerm L₀ Δ t0) = gamma interp' S0 g0 t0 := fun t0 hok =>
      (gamma_shiftTerm hc.1 hL0 h11 h16 h17 hok.1.1
        (strictShiftSafe_to_shiftSafe hok.1.2.2.1 interp ks g0)).trans
        (congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
          (gamma'_patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB) S0 g0 t0))
    rw [stateAnchorPair_shiftLocalTR,
        hsg _ (hpr_rdy _ (by unfold trStateProxyRoots; simp)),
        hsg _ (hpr_rdy _ (by unfold trStateProxyRoots; simp))] at hsuf
    exact Or.inr (Or.inl ⟨hnai, Or.inr (Or.inl (hAnc0.trans hsuf))⟩)

/-! ## 4. Shared `ShiftTermReady` Closure for `symDec`, `trialTerms`, and `trStateProxyRoots` -/

theorem shiftTermReady_symDec {P : Bytes → Prop} {k iv ct m : Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some m) (hct : ShiftTermReady P ct) :
    ShiftTermReady P m := by
  dsimp only [DY.SymEnc.symDec, DY.SymEnc.instCanSymEncBytes] at hdec
  split at hdec <;> try cases hdec
  next key' iv' msg hx =>
    split_ifs at hdec; cases hdec
    have hpv := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    change ct.view? DY.SymEnc.Enc.SubF = some { key := key', iv := iv', msg := m } at hx
    rw [hx] at hpv; rw [← hpv] at hct
    exact ⟨⟨(dhNormalized_sym.mp hct.1.1).2.2, (noOpaqueInDh_sym.mp hct.1.2.1).2.2,
            (strictShiftSafe_sym.mp hct.1.2.2.1).2.2, (noRand11_17_sym.mp hct.1.2.2.2).2.2⟩,
           fun u hu => hct.2 u (by
             change u ∈ dhSkSubterms (DY.SymEnc.symEnc key' iv' m)
             rw [dhSkSubterms_sym]; exact List.mem_append_right _ hu)⟩

theorem shiftTermReady_trialTerms {P : Bytes → Prop}
    {salts : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hpeer : ShiftTermReady P ctx.peerIk) (hmy : ShiftTermReady P ctx.myIk)
    (hextra : ∀ u ∈ ctx.extra, ShiftTermReady P u)
    (hsalts : ∀ s ∈ salts, ShiftTermReady P s)
    (hseed : ∀ sd, ctx.seed? = some sd → ShiftTermReady P sd)
    (hwire : ShiftTermReady P msg.wire) (hct : ShiftTermReady P msg.ciphertext) :
    ∀ t ∈ trialTerms salts msg ctx, ShiftTermReady P t := by
  intro t ht; unfold trialTerms at ht
  rcases List.mem_append.mp ht with hx | hs
  · exact hextra t hx
  · cases hsd : ctx.seed? with
    | none => rw [hsd] at hs; cases hs
    | some seed =>
      rw [hsd] at hs
      obtain ⟨salt, hsalt, hmem⟩ := List.mem_flatMap.mp hs
      have hmk := shiftTermReady_trMsgKeys (hsalts salt hsalt) (hseed seed hsd)
      rcases List.mem_append.mp hmem with h4 | hdec
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl
        · exact hmk.1
        · exact hmk.2.1
        · exact hmk.2.2
        · exact shiftTermReady_computeMac hmk.2.1 hpeer hmy hwire
      · exact shiftTermReady_symDec (Option.mem_toList.mp hdec) hct

theorem shiftTermReady_trStateProxyRoots {P : Bytes → Prop}
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hmyIk : ShiftTermReady P ls.state.myIk) (hpeerIk : ShiftTermReady P ls.state.peerIk)
    (hrk : ShiftTermReady P ls.state.rk) (hdhs : ShiftTermReady P ls.state.dhs)
    (hcks : ShiftTermReady P ls.state.cks) (hsid : ShiftTermReady P ls.state.sid)
    (hspqr : ShiftTermReady P ls.state.spqr)
    (hrecv : ∀ c ∈ ls.state.recv, ShiftTermReady P c.ratchetKey ∧ ShiftTermReady P c.chainKey) :
    ∀ r ∈ trStateProxyRoots ls, ShiftTermReady P r := by
  have hanc : ShiftTermReady P (stateAnchorPair ls).1 ∧ ShiftTermReady P (stateAnchorPair ls).2 := by
    unfold stateAnchorPair
    cases hl : ls.state.recv.getLast? with
    | none => exact ⟨hspqr, shiftTermReady_lit ByteArray.empty⟩
    | some c => exact ⟨(hrecv c (List.mem_of_getLast? hl)).2, shiftTermReady_recvTailTerm c⟩
  intro r hr; unfold trStateProxyRoots at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hr
  rcases hr with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
  · exact shiftTermReady_bool_ser true r h1
  · exact shiftTermReady_bool_ser false r h2
  · exact shiftTermReady_slowString_ser _ r h3
  · exact shiftTermReady_slowString_ser _ r h4
  · rcases h5 with rfl | rfl | rfl | rfl | rfl
    · exact hmyIk
    · exact hpeerIk
    · exact hrk
    · exact hdhs
    · exact hcks
  · exact shiftTermReady_uint32_ser _ r h6
  · exact shiftTermReady_uint32_ser _ r h7
  · subst h8; exact hsid
  · exact shiftTermReady_slowNat_ser _ r h9
  · rcases h10 with rfl | rfl | rfl | rfl
    · exact hspqr
    · exact shiftTermReady_lit ByteArray.empty
    · exact hanc.1
    · exact hanc.2
  · obtain ⟨c, hc, hrc⟩ := h11
    rcases hrc with ((rfl | rfl) | hidx) | hridx
    · exact (hrecv c hc).1
    · exact (hrecv c hc).2
    · exact shiftTermReady_uint32_ser _ r hidx
    · exact shiftTermReady_slowNat_ser _ r hridx

end BugInjection.Proofs.Binary.NodesDagShiftKit
