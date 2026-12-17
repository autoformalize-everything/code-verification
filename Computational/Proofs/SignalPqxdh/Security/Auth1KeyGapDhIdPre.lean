/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyPre -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC4 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3b -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic

/-!
# One-key `Auth` `GapDhWithSign` simulator steps, pre-sampling oracle, and `clearAuthSecSign`

**Checked by Lean.** Defines pure `ProbComp` counterparts of the one-key `Auth` simulator steps,
the pre-sampled latched `.g3` oracle `pqxdhAuthFgLatchedPreImpl1Key`, and `clearAuthSecSign`
commutation on delegated queries.
-/

public section

set_option autoImplicit false

open SignalPqxdh SignalPqxdh.Security
open OracleSpec OracleComp
open scoped ENNReal
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh1Key

namespace Proofs.SignalPqxdh.Security

/-! ## Pure one-key `Auth` simulator steps -/

@[expose] def fgAuthInitPrin1KeyPure {S : Setup} (P : Primitives)
    (prinFlag : Bool) (prinIdx : ℕ) (Up : Bytes)
    (u : Fin S.N_id) (st : FgAuth1KeySimState S) :
    ProbComp (AuthResponse × FgAuth1KeySimState S) := do
  if st.sim.base.principals.any (fun (idx, _) => idx == u.val) then
    return (.noneResp, st)
  let isTargetPrin : Bool := prinFlag && (u.val == prinIdx)
  let sk0 ← sampleScalar32
  let pk0 := P.x25519Base sk0
  let sec0 := if isTargetPrin then [] else sk0
  let ikPk := if isTargetPrin then Up else pk0
  let entry : PrincipalEntry := {
    secIKA0 := sec0, ikAPk := ikPk, secIKAsign := sec0, ikSignPk := ikPk, corrupted := false }
  let base' := { st.sim.base with principals := (u.val, entry) :: st.sim.base.principals }
  return (.initPrinResp ikPk ikPk, { st with sim := { st.sim with base := base' } })

@[expose] def fgAuthGenSPK1KeyPure (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (prinFlag : Bool) (prinIdx : ℕ)
    (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (u : Fin S.N_id) (j : Fin S.N_recv)
    (st : FgAuth1KeySimState S) :
    ProbComp (AuthResponse × FgAuth1KeySimState S) := do
  if prinFlag && (u.val == prinIdx) then
    if st.sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then
      return (.noneResp, st)
    let some (_, uEntry) := st.sim.base.principals.find? (fun (idx, _) => idx == u.val)
      | return (.noneResp, st)
    if st.sigBudget == 0 then
      return (.noneResp, st)
    let isTargetSpk : Bool := FgGapDh.spkBundleFlatIdx S u j == targetSpkIdx
    let spkSkRaw ← sampleScalar32
    let spkPkRaw := P.x25519Base spkSkRaw
    let spkSk := if isTargetSpk then [] else spkSkRaw
    let spkPk := if isTargetSpk then V else spkPkRaw
    let rSpk ← sampleRandom64
    let spkSig := P.sigSign uSk (encodeEC spkPk) rSpk
    let seedKem ← sampleRandom64
    let (pqspkPk, pqspkSk) := P.kemKeyGen seedKem
    let rPq ← sampleRandom64
    let pqspkSig := P.sigSign uSk (encodeKEM pqspkPk) rPq
    let bEntry : SpkBundleEntry := {
      spkSk := spkSk, spkPk := spkPk, spkSig := spkSig
      pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
    let base' :=
      { st.sim.base with spkBundles := ((u.val, j.val), bEntry) :: st.sim.base.spkBundles }
    let bundleOut : PreKeyBundleInput := {
      ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig
      opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
    return (.bundleResp bundleOut,
      { sim := { st.sim with base := base' }, sigBudget := st.sigBudget - 1 })
  else
    let (resp, sim') ← AuthDh3.fgAuthStepPure P ddh useDh1 targetIdx targetSpkIdx S maxLen U V
      (.genSPK u j) st.sim
    return (resp, { st with sim := sim' })

@[expose] def fgAuth1KeyStepPure (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) (q : AuthQuery S)
    (st : FgAuth1KeySimState S) :
    ProbComp (AuthResponse × FgAuth1KeySimState S) :=
  match q with
  | .initPrin u => fgAuthInitPrin1KeyPure P useDh1 targetIdx U u st
  | .genSPK u j =>
    fgAuthGenSPK1KeyPure P uSk ddh useDh1 targetIdx useDh1 targetIdx targetSpkIdx S maxLen U V
      u j st
  | q => do
    let (resp, sim') ← AuthDh3.fgAuthStepPure P ddh useDh1 targetIdx targetSpkIdx S maxLen U V q st.sim
    return (resp, { st with sim := sim' })

@[expose] def fgAuth1KeyStepHaltPure (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) (q : AuthQuery S)
    (st : FgAuth1KeySimState S) :
    ProbComp (AuthResponse × FgAuth1KeySimState S) :=
  if useDh1 && isTargetPrinCorrupted targetIdx st.sim then
    pure (.noneResp, st)
  else
    fgAuth1KeyStepPure P uSk ddh useDh1 targetIdx targetSpkIdx S maxLen U V q st

/-- Pure `StateT` query implementation of the halting one-key `Auth` simulator. -/
@[expose] def fgAuth1KeySimImpl (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) :
    QueryImpl (authSpec S) (StateT (FgAuth1KeySimState S) ProbComp) :=
  fun q => StateT.mk (fgAuth1KeyStepHaltPure P uSk ddh useDh1 targetIdx targetSpkIdx S maxLen U V q)

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_fgAuthInitPrin1KeyGdh {S : Setup}
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (prinFlag : Bool) (prinIdx : ℕ) (Up : Bytes) (u : Fin S.N_id)
    (st : FgAuth1KeySimState S) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh)
      (fgAuthInitPrin1KeyGdh prinFlag prinIdx Up u st) =
      fgAuthInitPrin1KeyPure P prinFlag prinIdx Up u st := by
  unfold fgAuthInitPrin1KeyGdh fgAuthInitPrin1KeyPure
  by_cases hAny : (st.sim.base.principals.any (fun (idx, _) => idx == u.val)) = true <;> simp [hAny]

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_fgAuthGenSPK1KeyGdh
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (prinFlag : Bool) (prinIdx : ℕ) (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) (u : Fin S.N_id) (j : Fin S.N_recv)
    (st : FgAuth1KeySimState S) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh)
      (fgAuthGenSPK1KeyGdh prinFlag prinIdx useDh1 targetIdx targetSpkIdx S maxLen U V u j st) =
      fgAuthGenSPK1KeyPure P uSk ddh prinFlag prinIdx useDh1 targetIdx targetSpkIdx S maxLen U V
        u j st := by
  unfold fgAuthGenSPK1KeyGdh fgAuthGenSPK1KeyPure
  by_cases hPrin : (prinFlag && (u.val == prinIdx)) = true
  · simp only [hPrin, ↓reduceIte]
    by_cases hAny : (st.sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
    · simp [hAny]
    · simp only [hAny, Bool.false_eq_true, ↓reduceIte]
      cases st.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp
      | some p =>
        rcases p with ⟨_, uEntry⟩; dsimp only
        by_cases hZero : (st.sigBudget == 0) = true
        · simp [hZero]
        · simp only [hZero, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
            simulateQ_gapDhWithSignFullImpl_unifGdhSign,
            simulateQ_gapDhWithSignFullImpl_primGdhSignQ_x25519Base,
            simulateQ_gapDhWithSignFullImpl_sigChalQ,
            simulateQ_gapDhWithSignFullImpl_primGdhSignQ_kemKeyGen,
            simulateQ_pure, pure_bind, bind_assoc]
  · simp only [hPrin, Bool.false_eq_true, ↓reduceIte]
    unfold liftAuthSimStep1Key
    rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
      AuthDh3.simulateQ_gapDhFullImpl_fgAuthStep]
    simp

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_fgAuth1KeyStepHalt
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (q : AuthQuery S) (st : FgAuth1KeySimState S) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh)
      (fgAuth1KeyStepHalt useDh1 targetIdx targetSpkIdx S maxLen U V q st) =
      fgAuth1KeyStepHaltPure P uSk ddh useDh1 targetIdx targetSpkIdx S maxLen U V q st := by
  unfold fgAuth1KeyStepHalt fgAuth1KeyStepHaltPure
  split_ifs
  · simp
  · cases q with
    | initPrin u => exact simulateQ_gapDhWithSignFullImpl_fgAuthInitPrin1KeyGdh P uSk ddh _ _ _ u st
    | genSPK u j =>
      exact simulateQ_gapDhWithSignFullImpl_fgAuthGenSPK1KeyGdh P uSk ddh _ _ _ _ _ S maxLen U V u j st
    | _ =>
      simp only [fgAuth1KeyStep, fgAuth1KeyStepPure, liftAuthSimStep1Key, simulateQ_bind,
        simulateQ_gapDhWithSignFullImpl_liftGdhToSign, AuthDh3.simulateQ_gapDhFullImpl_fgAuthStep,
        simulateQ_pure]

/-- Unfolds `gapDhWithSignExp` at `fgAuth1KeyGapDhAdvAt` into a pure simulation under
`fgAuth1KeySimImpl`. -/
theorem gapDhWithSignExp_fgAuth1KeyGapDhAdvAt_eq (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhAdvAt useDh1 targetIdx targetSpkIdx S b A) =
    (do
      let u ← sampleScalar32
      let v ← sampleScalar32
      let U := P.x25519Base u
      let V := P.x25519Base v
      let secb ← $ᵗ Bool
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (FgAuth1KeySimState S) ProbComp) +
        fgAuth1KeySimImpl P u ddh useDh1 targetIdx targetSpkIdx S b.q_total U V
      let (_, finalSt) ← (simulateQ impl A.1.run).run (FgAuth1KeySimState.empty S secb)
      return (pow8 (pureExtractCdhFromAuthSimState S P ddh useDh1 b.q_total U V finalSt.sim) ==
        pow8 (P.x25519 u V))) := by
  unfold gapDhWithSignExp fgAuth1KeyGapDhAdvAt
  congr 1; funext u; congr 1; funext v
  change (simulateQ (gapDhWithSignFullImpl P u ddh)
      (fgAuth1KeyGapDhRunAt useDh1 targetIdx targetSpkIdx S b A (P.x25519Base u) (P.x25519Base v)) >>=
    fun Z => pure (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))) = _
  unfold fgAuth1KeyGapDhRunAt
  rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_unifGdhSign, bind_assoc]
  congr 1; funext secb
  rw [simulateQ_bind,
    simulateQ_gapDhWithSignFullImpl_runWithGdhSignStep P u ddh _ _
      (simulateQ_gapDhWithSignFullImpl_fgAuth1KeyStepHalt P u ddh useDh1 targetIdx targetSpkIdx
        S b.q_total (P.x25519Base u) (P.x25519Base v)),
    bind_assoc]
  congr 1; funext ⟨_, finalSt⟩
  rw [simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
    simulateQ_gapDhFullImpl_extractCdhFromAuthSimState, pure_bind]

/-! ## Pre-sampled latched `.g3` oracle for one-key `Auth` -/

@[expose] def fgPreAuthInitPrin1Key (prinFlag : Bool) (prinIdx : ℕ) (optPrinSk : Option Bytes)
    (S : Setup) (P : Primitives) (u : Fin S.N_id) :
    StateT (AuthState S) ProbComp AuthResponse := do
  let st ← get
  if st.principals.any (fun (idx, _) => idx == u.val) then
    return .noneResp
  let secIKA0 ← liftM (match optPrinSk with
    | some s => if prinFlag && (u.val == prinIdx) then pure s else sampleScalar32
    | none => sampleScalar32)
  let ikAPk := P.x25519Base secIKA0
  let entry : PrincipalEntry := {
    secIKA0 := secIKA0, ikAPk := ikAPk, secIKAsign := secIKA0, ikSignPk := ikAPk,
    corrupted := false }
  set { st with principals := (u.val, entry) :: st.principals }
  return .initPrinResp ikAPk ikAPk

theorem fgPreAuthInitPrin1Key_none_eq (prinFlag : Bool) (prinIdx : ℕ) (S : Setup)
    (P : Primitives) (u : Fin S.N_id) :
    fgPreAuthInitPrin1Key prinFlag prinIdx none S P u = pqxdhAuthImpl1Key S P (.initPrin u) := rfl

/-- One-key pre-sampled latched `.g3` `Auth` oracle. -/
@[expose] def pqxdhAuthFgLatchedPreImpl1Key (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (optUsk optVsk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthFgCutoffState S) ProbComp)
  | .initPrin u => liftAuthFgBase (fgPreAuthInitPrin1Key useDh1 targetIdx optUsk S P u)
  | q => pqxdhAuthFgLatchedPreImpl useDh1 targetIdx targetSpkIdx optUsk optVsk S P q

theorem pqxdhAuthFgLatchedPreImpl1Key_of_not_initPrin {S : Setup} (useDh1 : Bool)
    (targetIdx targetSpkIdx : ℕ) (optUsk optVsk : Option Bytes) (P : Primitives)
    (q : AuthQuery S) (hq : ∀ u, q ≠ .initPrin u) :
    pqxdhAuthFgLatchedPreImpl1Key useDh1 targetIdx targetSpkIdx optUsk optVsk S P q =
      pqxdhAuthFgLatchedPreImpl useDh1 targetIdx targetSpkIdx optUsk optVsk S P q := by
  cases q <;> first | rfl | exact absurd rfl (hq _)

theorem fgPreAuthInitPrin1Key_preserves_hasFired {S : Setup} (prinFlag : Bool) (prinIdx : ℕ)
    (optPrinSk : Option Bytes) (P : Primitives) (u : Fin S.N_id) (hst : AuthFgCutoffState S)
    (x : AuthResponse × AuthFgCutoffState S)
    (hx : x ∈ support
      ((liftAuthFgBase (fgPreAuthInitPrin1Key prinFlag prinIdx optPrinSk S P u)).run hst)) :
    (∀ bIdx, hasFiredAuthSpk S bIdx hst → hasFiredAuthSpk S bIdx x.2) ∧
    (∀ uIdx, hasFiredAuthPrin S uIdx hst → hasFiredAuthPrin S uIdx x.2) ∧
    (∀ sIdx, hasFiredAuthSess S sIdx hst → hasFiredAuthSess S sIdx x.2) := by
  rcases mem_support_liftAuthFgBase _ hst x hx with ⟨hb, _⟩; clear hx
  unfold fgPreAuthInitPrin1Key at hb; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
  revert hb
  cases hst.base.principals.any (fun (idx, _) => idx == u.val)
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
    rintro ⟨_, _, hEq⟩; have hB := (Prod.mk.inj hEq).2
    exact ⟨fun bIdx ⟨u₀, j₀, h1, h2⟩ => ⟨u₀, j₀, h1, by rw [hB]; exact h2⟩,
      fun uIdx h => by unfold hasFiredAuthPrin at h ⊢; rw [hB]; simp [List.any_cons, h],
      fun sIdx h => by unfold hasFiredAuthSess at h ⊢; rw [hB]; exact h⟩
  · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
    intro hEq; have hB := (Prod.mk.inj hEq).2
    exact ⟨fun bIdx ⟨u₀, j₀, h1, h2⟩ => ⟨u₀, j₀, h1, by rw [hB]; exact h2⟩,
      fun uIdx h => by unfold hasFiredAuthPrin at h ⊢; rw [hB]; exact h,
      fun sIdx h => by unfold hasFiredAuthSess at h ⊢; rw [hB]; exact h⟩

theorem pqxdhAuthFgLatchedPreImpl1Key_preserves_hasFired {S : Setup} (useDh1 : Bool)
    (targetIdx targetSpkIdx : ℕ) (optUsk optVsk : Option Bytes) (P : Primitives)
    (q : AuthQuery S) (hst : AuthFgCutoffState S)
    (x : AuthResponse × AuthFgCutoffState S)
    (hx : x ∈ support
      ((pqxdhAuthFgLatchedPreImpl1Key useDh1 targetIdx targetSpkIdx optUsk optVsk S P q).run hst)) :
    (∀ bIdx, hasFiredAuthSpk S bIdx hst → hasFiredAuthSpk S bIdx x.2) ∧
    (∀ uIdx, hasFiredAuthPrin S uIdx hst → hasFiredAuthPrin S uIdx x.2) ∧
    (∀ sIdx, hasFiredAuthSess S sIdx hst → hasFiredAuthSess S sIdx x.2) := by
  cases q with
  | initPrin u => exact fgPreAuthInitPrin1Key_preserves_hasFired useDh1 targetIdx optUsk P u hst x hx
  | _ => exact pqxdhAuthFgLatchedPreImpl_preserves_hasFired useDh1 targetIdx targetSpkIdx optUsk optVsk P _ hst x hx

/-! ## Clearing the target signing secret (`clearAuthSecSign`) -/

local macro "splitc" : tactic =>
  `(tactic| (split <;> (rename_i hc; try simp only [hc, ↓reduceIte, Bool.false_eq_true, pure_bind])))

@[expose] def clearAuthSecSignBase {S : Setup} (tIdx : ℕ) (st : AuthState S) : AuthState S :=
  { st with principals := st.principals.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e)) }

/-- Clear `secIKAsign` at principal `tIdx` in `FgAuthSimState S`. -/
@[expose] def clearAuthSecSign {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) : FgAuthSimState S :=
  { st with base := clearAuthSecSignBase tIdx st.base }

@[simp] theorem clearAuthSecSign_base_principals {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).base.principals =
      st.base.principals.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e)) := rfl
@[simp] theorem clearAuthSecSign_base_spkBundles {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).base.spkBundles = st.base.spkBundles := rfl
@[simp] theorem clearAuthSecSign_base_opkEntries {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).base.opkEntries = st.base.opkEntries := rfl
@[simp] theorem clearAuthSecSign_base_sessions {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).base.sessions = st.base.sessions := rfl
@[simp] theorem clearAuthSecSign_base_usedSendSessions {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).base.usedSendSessions = st.base.usedSendSessions := rfl
@[simp] theorem clearAuthSecSign_base_usedRecvOPK {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).base.usedRecvOPK = st.base.usedRecvOPK := rfl
@[simp] theorem clearAuthSecSign_base_usedRecvNoOPK {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).base.usedRecvNoOPK = st.base.usedRecvNoOPK := rfl
@[simp] theorem clearAuthSecSign_base_seenKyberBaseKeys {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).base.seenKyberBaseKeys = st.base.seenKyberBaseKeys := rfl
@[simp] theorem clearAuthSecSign_base_advKeys {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).base.advKeys = st.base.advKeys := rfl
@[simp] theorem clearAuthSecSign_base_secb {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).base.secb = st.base.secb := rfl
@[simp] theorem clearAuthSecSign_fgL {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).fgL = st.fgL := rfl
@[simp] theorem clearAuthSecSign_fgRootL {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).fgRootL = st.fgRootL := rfl
@[simp] theorem clearAuthSecSign_rawRoCache {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).rawRoCache = st.rawRoCache := rfl
@[simp] theorem clearAuthSecSign_advRoLog {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).advRoLog = st.advRoLog := rfl
@[simp] theorem clearAuthSecSign_respRecs {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).respRecs = st.respRecs := rfl
@[simp] theorem clearAuthSecSign_advKeyPows {S : Setup} (tIdx : ℕ) (st : FgAuthSimState S) :
    (clearAuthSecSign tIdx st).advKeyPows = st.advKeyPows := rfl

@[simp] theorem isTargetPrinCorrupted_clearAuthSecSign {S : Setup} (targetIdx tIdx : ℕ)
    (st : FgAuthSimState S) :
    isTargetPrinCorrupted targetIdx (clearAuthSecSign tIdx st) =
      isTargetPrinCorrupted targetIdx st := by
  unfold isTargetPrinCorrupted
  rw [clearAuthSecSign_base_principals, find?_idx_map_clearTargetPrinSecSign]
  cases st.base.principals.find? (fun (idx, _) => idx == targetIdx) with
  | none => rfl
  | some p => rcases p with ⟨_, e⟩; simp

private theorem fgRunSendAuthPure_clearAuthSecSign (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (targetIdx tIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U : Bytes) (sid : SessionId S)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (st : FgAuthSimState S) :
    AuthDh3.fgRunSendAuthPure P ddh useDh1 targetIdx S maxLen U sid u bundle m0 m1
        (clearAuthSecSign tIdx st) =
      (AuthDh3.fgRunSendAuthPure P ddh useDh1 targetIdx S maxLen U sid u bundle m0 m1 st >>=
        fun p => pure (p.1, clearAuthSecSign tIdx p.2)) := by
  unfold AuthDh3.fgRunSendAuthPure
  dsimp only [clearAuthSecSign_base_usedSendSessions, clearAuthSecSign_base_spkBundles,
    clearAuthSecSign_base_opkEntries, clearAuthSecSign_base_sessions, clearAuthSecSign_base_secb,
    clearAuthSecSign_fgL, clearAuthSecSign_fgRootL, clearAuthSecSign_advKeyPows]
  simp only [clearAuthSecSign_base_principals, find?_idx_map_clearTargetPrinSecSign,
    findHonestPrincipal_take_map_clearTargetPrinSecSign,
    koskBundleOkTake_map_clearTargetPrinSecSign, resolveSigPk_take_map_clearTargetPrinSecSign]
  splitc; splitc
  cases st.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp only [Option.map_none, pure_bind]
  | some pu =>
    rcases pu with ⟨idx, uEntry⟩
    simp only [Option.map_some, clearTargetPrinSecSign_secIKA0, clearTargetPrinSecSign_ikAPk]
    rcases findHonestPrincipal P (st.base.principals.take S.N_dh) bundle.ikB with _ | ⟨k, pEntry⟩ <;>
      simp only [Option.map_none, Option.isSome_none, Option.map_some, Option.isSome_some,
        clearTargetPrinSecSign_corrupted]
    all_goals
      splitc; splitc; simp only [bind_assoc]
      congr 1; funext _; congr 1; funext kemCoins; congr 1; funext _; congr 1; funext spqrCoins
      splitc
      cases P.kemEncaps bundle.pqspkB kemCoins with
      | none => simp only [pure_bind]
      | some sc =>
        rcases sc with ⟨ss, kemCt⟩; simp only [bind_assoc]
        congr 1; funext x; congr 1; funext _
        cases P.spqrInitSend x.1.pqrKey spqrCoins with
        | none => simp only [pure_bind]; rfl
        | some z => rcases z with ⟨_, _, _⟩; simp only [pure_bind]; rfl

private theorem fgFinishRecvAuthPure_clearAuthSecSign (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (tIdx : ℕ)
    (msg : PreKeyMsg) (kEntry kEntry' : PrincipalEntry) (hk : kEntry'.ikAPk = kEntry.ikAPk)
    (hk0 : kEntry'.secIKA0 = kEntry.secIKA0) (bEntry : SpkBundleEntry) (ss : Bytes)
    (pos4? : Option FgPoS) (updBase : AuthState S → AuthState S)
    (hUpd : ∀ b, updBase (clearAuthSecSignBase tIdx b) = clearAuthSecSignBase tIdx (updBase b))
    (st : FgAuthSimState S) :
    AuthDh3.fgFinishRecvAuthPure S P ddh maxLen msg kEntry' bEntry ss pos4? updBase
        (clearAuthSecSign tIdx st) =
      (AuthDh3.fgFinishRecvAuthPure S P ddh maxLen msg kEntry bEntry ss pos4? updBase st >>=
        fun p => pure (p.1, clearAuthSecSign tIdx p.2)) := by
  unfold AuthDh3.fgFinishRecvAuthPure
  simp only [hk, hk0, clearAuthSecSign_fgL, clearAuthSecSign_fgRootL, bind_assoc]
  congr 1; funext dkL; congr 1; funext rkOut
  cases P.spqrInitRecv dkL.1.pqrKey msg.pqRatchetMsg with
  | none => simp only [pure_bind]; rfl
  | some spqr =>
    dsimp only; unfold AuthDh3.fgFinishRecvStep2AuthPure
    simp only [hk, clearAuthSecSign_base_principals, findHonestPrincipal_take_map_clearTargetPrinSecSign]
    cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed rkOut.1.2) spqr.2)
        (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
    | none => simp only [pure_bind]; rfl
    | some _ =>
      dsimp only
      have hSt : ({ clearAuthSecSign tIdx st with
          base := updBase (clearAuthSecSign tIdx st).base, fgL := dkL.2, fgRootL := rkOut.2 } :
            FgAuthSimState S) =
          clearAuthSecSign tIdx { st with base := updBase st.base, fgL := dkL.2, fgRootL := rkOut.2 } := by
        show ({ clearAuthSecSign tIdx st with
          base := updBase (clearAuthSecSignBase tIdx st.base), fgL := dkL.2, fgRootL := rkOut.2 } :
            FgAuthSimState S) = _
        rw [hUpd]; rfl
      rw [hSt]
      cases findHonestPrincipal P (st.base.principals.take S.N_dh) msg.hdr.ikAPk <;>
        simp only [Option.map_none, Option.map_some, pure_bind]

private theorem fgRunRecvOPKAuthPure_clearAuthSecSign (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (tIdx : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (st : FgAuthSimState S) :
    AuthDh3.fgRunRecvOPKAuthPure S P ddh maxLen k j o msg (clearAuthSecSign tIdx st) =
      (AuthDh3.fgRunRecvOPKAuthPure S P ddh maxLen k j o msg st >>=
        fun p => pure (p.1, clearAuthSecSign tIdx p.2)) := by
  unfold AuthDh3.fgRunRecvOPKAuthPure
  dsimp only [clearAuthSecSign_base_usedRecvOPK, clearAuthSecSign_base_spkBundles,
    clearAuthSecSign_base_opkEntries, clearAuthSecSign_base_seenKyberBaseKeys, clearAuthSecSign_advKeyPows]
  simp only [clearAuthSecSign_base_principals, koskSenderOkTake_map_clearTargetPrinSecSign,
    find?_idx_map_clearTargetPrinSecSign]
  splitc; splitc; splitc
  cases st.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => simp only [Option.map_none, pure_bind]
  | some pk =>
    rcases pk with ⟨_, kEntry⟩; simp only [Option.map_some]
    cases st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => simp only [pure_bind]
    | some pb =>
      rcases pb with ⟨_, bEntry⟩; dsimp only
      cases st.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => simp only [pure_bind]
      | some po =>
        rcases po with ⟨_, _⟩; dsimp only; splitc; splitc
        cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => simp only [pure_bind]
        | some ss =>
          dsimp only
          refine fgFinishRecvAuthPure_clearAuthSecSign S P ddh maxLen tIdx msg kEntry _
            (clearTargetPrinSecSign_ikAPk _ _ _) (clearTargetPrinSecSign_secIKA0 _ _ _)
            bEntry ss _ _ ?_ st
          intro _; rfl

private theorem fgRunRecvNoOPKAuthPure_clearAuthSecSign (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (tIdx : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (st : FgAuthSimState S) :
    AuthDh3.fgRunRecvNoOPKAuthPure S P ddh maxLen k j l msg (clearAuthSecSign tIdx st) =
      (AuthDh3.fgRunRecvNoOPKAuthPure S P ddh maxLen k j l msg st >>=
        fun p => pure (p.1, clearAuthSecSign tIdx p.2)) := by
  unfold AuthDh3.fgRunRecvNoOPKAuthPure
  dsimp only [clearAuthSecSign_base_usedRecvNoOPK, clearAuthSecSign_base_spkBundles,
    clearAuthSecSign_base_seenKyberBaseKeys, clearAuthSecSign_advKeyPows]
  simp only [clearAuthSecSign_base_principals, koskSenderOkTake_map_clearTargetPrinSecSign,
    find?_idx_map_clearTargetPrinSecSign]
  splitc; splitc; splitc
  cases st.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => simp only [Option.map_none, pure_bind]
  | some pk =>
    rcases pk with ⟨_, kEntry⟩; simp only [Option.map_some]
    cases st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => simp only [pure_bind]
    | some pb =>
      rcases pb with ⟨_, bEntry⟩; dsimp only; splitc
      cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
      | none => simp only [pure_bind]
      | some ss =>
        dsimp only
        refine fgFinishRecvAuthPure_clearAuthSecSign S P ddh maxLen tIdx msg kEntry _
          (clearTargetPrinSecSign_ikAPk _ _ _) (clearTargetPrinSecSign_secIKA0 _ _ _)
          bEntry ss _ _ ?_ st
        intro _; rfl

@[expose] def isDelegatedAuthQuery {S : Setup} : AuthQuery S → Bool
  | .initPrin _  => false
  | .corruptIK _ => false
  | .genSPK _ _  => false
  | _            => true

theorem fgAuthStepPure_clearAuthSecSign (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (targetIdx targetSpkIdx tIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) (q : AuthQuery S)
    (hq : isDelegatedAuthQuery q = true) (st : FgAuthSimState S) :
    AuthDh3.fgAuthStepPure P ddh useDh1 targetIdx targetSpkIdx S maxLen U V q
        (clearAuthSecSign tIdx st) =
      (AuthDh3.fgAuthStepPure P ddh useDh1 targetIdx targetSpkIdx S maxLen U V q st >>=
        fun p => pure (p.1, clearAuthSecSign tIdx p.2)) := by
  cases q with
  | initPrin _ | corruptIK _ | genSPK _ _ => cases hq
  | genOPK u j o =>
    dsimp only [AuthDh3.fgAuthStepPure]; simp only [clearAuthSecSign_base_opkEntries]
    by_cases hAny : (st.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true <;>
      (simp only [hAny, ↓reduceIte, Bool.false_eq_true, bind_assoc, pure_bind]; try rfl)
  | sendOPK u i bundle m0 m1 =>
    dsimp only [AuthDh3.fgAuthStepPure]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact fgRunSendAuthPure_clearAuthSecSign P ddh useDh1 targetIdx tIdx S maxLen U
        (.sendOPK u i) u bundle m0 m1 st
    · simp only [↓reduceIte, pure_bind]
  | sendNoOPK u i bundle m0 m1 =>
    dsimp only [AuthDh3.fgAuthStepPure]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact fgRunSendAuthPure_clearAuthSecSign P ddh useDh1 targetIdx tIdx S maxLen U
        (.sendNoOPK u i) u bundle m0 m1 st
    · simp only [↓reduceIte, pure_bind]
  | recvOPK k j o msg =>
    dsimp only [AuthDh3.fgAuthStepPure]
    cases (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · exact fgRunRecvOPKAuthPure_clearAuthSecSign S P ddh maxLen tIdx k j o msg st
    · exact fgRunRecvOPKAuthPure_clearAuthSecSign S P ddh maxLen tIdx k j o msg
        { st with respRecs := { bKey := (↑k, ↑j), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: st.respRecs }
  | recvNoOPK k j l msg =>
    dsimp only [AuthDh3.fgAuthStepPure]
    cases (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · exact fgRunRecvNoOPKAuthPure_clearAuthSecSign S P ddh maxLen tIdx k j l msg st
    · exact fgRunRecvNoOPKAuthPure_clearAuthSecSign S P ddh maxLen tIdx k j l msg
        { st with respRecs := { bKey := (↑k, ↑j), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: st.respRecs }
  | roQuery secrets =>
    dsimp only [AuthDh3.fgAuthStepPure]; unfold fgRoQueryAuthPure
    simp only [clearAuthSecSign_advRoLog, clearAuthSecSign_fgL, clearAuthSecSign_rawRoCache]
    cases parseRoSecrets secrets with
    | none =>
      dsimp only
      cases st.rawRoCache.find? (fun (s, _) => s == secrets) with
      | some p => rcases p with ⟨_, _⟩; dsimp only; simp only [pure_bind]; rfl
      | none => dsimp only; simp only [bind_assoc, pure_bind]; rfl
    | some tup => rcases tup with ⟨_, _, _, _, _⟩; dsimp only; simp only [bind_assoc, pure_bind]; rfl
  | roRootQuery _ _ =>
    dsimp only [AuthDh3.fgAuthStepPure]; unfold fgRoRootQueryAuthPure
    simp only [clearAuthSecSign_fgRootL, bind_assoc, pure_bind]; rfl
  | revealDhSecrets => dsimp only [AuthDh3.fgAuthStepPure]; simp only [pure_bind]
  | registerKey sk =>
    dsimp only [AuthDh3.fgAuthStepPure]
    simp only [clearAuthSecSign_base_advKeys, clearAuthSecSign_advKeyPows]
    cases sk.length != 32 <;> (simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]; try rfl)

end Proofs.SignalPqxdh.Security
