/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.KeyInd1KeyRo
public import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeyGapDh -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkCoupling
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure
import ProofLib.Solvers
public import Computational.Proofs.SignalPqxdh.Security.CollisionsC -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhA -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhB -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhC -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhIk -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpk -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpkPre -- proof-setup: allow-public-import

/-!
# One-Key `GapDhWithSign` Pre-Sampling and Pure Simulation

Provides pure `ProbComp` counterparts, signing/DDH query-budget bounds, upfront scalar
pre-sampling equivalences (`dh1`–`dh4`) for `runKeyIndFgSim1Key`, and commutation of
`fgKeyIndStepPure` with clearing `secIKAsign` at the target principal.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.FgGapDh SignalPqxdh.Security.FgGapDh1Key
open Proofs.SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh.Ik
open Proofs.SignalPqxdh.Security.FgGapDh.Opk

namespace Proofs.SignalPqxdh.Security.FgGapDh1Key

/-- Randomized XEdDSA signing-oracle implementation under challenge scalar `uSk`. -/
@[expose] def gapDhSigImpl (P : Primitives) (uSk : Bytes) : QueryImpl sigOracleSpec ProbComp :=
  fun (.sign m) => do
    let r ← sampleRandom64
    return P.sigSign uSk m r

/-- Full `GdhSignSimSpec = PrimBaseSpec + (sigOracleSpec + gapDhOracleSpec)` interpreter matching
    `gapDhWithSignExp`. -/
@[expose] def gapDhWithSignFullImpl (P : Primitives) (uSk : Bytes)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) : QueryImpl GdhSignSimSpec ProbComp :=
  primBaseImpl P + (gapDhSigImpl P uSk + gapDhDdhImpl isValidDhTriple)

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_liftGdhToSign {α : Type}
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (mx : OracleComp GdhSimSpec α) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh) (liftGdhToSign mx) =
      simulateQ (gapDhFullImpl P ddh) mx := by
  induction mx using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q k ih =>
    cases q with
    | inl bq =>
      change simulateQ (gapDhWithSignFullImpl P uSk ddh)
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl bq)) >>=
            fun u => liftGdhToSign (k u)) =
        simulateQ (gapDhFullImpl P ddh)
          (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl bq)) >>= k)
      rw [simulateQ_bind, simulateQ_bind]; congr 1; funext u; exact ih u
    | inr dq =>
      change simulateQ (gapDhWithSignFullImpl P uSk ddh)
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inr (Sum.inr dq))) >>=
            fun u => liftGdhToSign (k u)) =
        simulateQ (gapDhFullImpl P ddh)
          (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inr dq)) >>= k)
      rw [simulateQ_bind, simulateQ_bind]; congr 1; funext u; exact ih u

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_unifGdhSign {α : Type}
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool) (mx : ProbComp α) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh) (unifGdhSign mx) = mx := by
  unfold unifGdhSign
  rw [simulateQ_gapDhWithSignFullImpl_liftGdhToSign, simulateQ_gapDhFullImpl_unifGdh]

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_primGdhSignQ
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool) (op : PrimQuery) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh) (primGdhSignQ op) = primImpl P op := by
  unfold primGdhSignQ gapDhWithSignFullImpl; simp [primBaseImpl]

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_primGdhSignQ_x25519Base
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    simulateQ (α := Bytes) (gapDhWithSignFullImpl P uSk ddh) (primGdhSignQ (.x25519Base sk)) =
      pure (P.x25519Base sk) := by
  rw [simulateQ_gapDhWithSignFullImpl_primGdhSignQ]; rfl

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_primGdhSignQ_kemKeyGen
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool) (seed : Bytes) :
    simulateQ (α := Bytes × Bytes) (gapDhWithSignFullImpl P uSk ddh)
      (primGdhSignQ (.kemKeyGen seed)) = pure (P.kemKeyGen seed) := by
  rw [simulateQ_gapDhWithSignFullImpl_primGdhSignQ]; rfl

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_sigChalQ
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool) (msg : Bytes) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh) (sigChalQ msg) =
      (sampleRandom64 >>= fun r => pure (P.sigSign uSk msg r)) := by
  unfold sigChalQ gapDhWithSignFullImpl gapDhSigImpl; simp

@[simp]
theorem runWithGdhSignStep_pure {ιI : Type} {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (step : (q : ιI) → St → OracleComp GdhSignSimSpec (GSpec.Range q × St)) (a : α) (st : St) :
    runWithGdhSignStep step (pure a) st = pure (a, st) := rfl

@[simp]
theorem runWithGdhSignStep_query_inl {ιI : Type} {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (step : (q : ιI) → St → OracleComp GdhSignSimSpec (GSpec.Range q × St)) (n : Nat)
    (mx : (unifSpec + GSpec).Range (Sum.inl n) → OracleComp (unifSpec + GSpec) α) (st : St) :
    runWithGdhSignStep step (liftM (OracleSpec.query (Sum.inl n)) >>= mx) st =
      (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>=
        fun u => runWithGdhSignStep step (mx u) st) := rfl

@[simp]
theorem runWithGdhSignStep_query_inr {ιI : Type} {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (step : (q : ιI) → St → OracleComp GdhSignSimSpec (GSpec.Range q × St)) (gq : ιI)
    (mx : (unifSpec + GSpec).Range (Sum.inr gq) → OracleComp (unifSpec + GSpec) α) (st : St) :
    runWithGdhSignStep step (liftM (OracleSpec.query (Sum.inr gq)) >>= mx) st =
      (step gq st >>= fun p => runWithGdhSignStep step (mx p.1) p.2) := rfl

theorem isQueryBoundP_liftGdhToSign_sig {α : Type} (mx : OracleComp GdhSimSpec α) (n : ℕ) :
    IsQueryBoundP (liftGdhToSign mx) (fun q => isSigChalQuery q = true) n := by
  induction mx using OracleComp.inductionOn generalizing n with
  | pure _ => simp [liftGdhToSign]
  | query_bind q k ih =>
    cases q with
    | inl bq =>
      change IsQueryBoundP
        (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl bq)) >>= fun u => liftGdhToSign (k u)) _ n
      rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (fun h => by cases h), fun u => ih u n⟩
    | inr dq =>
      change IsQueryBoundP
        (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inr (Sum.inr dq))) >>= fun u => liftGdhToSign (k u)) _ n
      rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (fun h => by cases h), fun u => ih u n⟩

theorem isQueryBoundP_unifGdhSign_sig {α : Type} (mx : ProbComp α) (n : ℕ) :
    IsQueryBoundP (unifGdhSign mx) (fun q => isSigChalQuery q = true) n :=
  isQueryBoundP_liftGdhToSign_sig (unifGdh mx) n

theorem isQueryBoundP_primGdhSignQ_sig (op : PrimQuery) (n : ℕ) :
    IsQueryBoundP (primGdhSignQ op) (fun q => isSigChalQuery q = true) n :=
  ((isQueryBoundP_query_iff (spec := GdhSignSimSpec) (fun q => isSigChalQuery q = true)
    (Sum.inl (Sum.inr op)) 0).2 (fun h => by cases h)).mono (Nat.zero_le n)

theorem isQueryBoundP_sigChalQ_sig (msg : Bytes) :
    IsQueryBoundP (sigChalQ msg) (fun q => isSigChalQuery q = true) 1 :=
  (isQueryBoundP_query_iff (spec := GdhSignSimSpec) (fun q => isSigChalQuery q = true)
    (Sum.inr (Sum.inl (.sign msg))) 1).2 (fun _ => Nat.zero_lt_one)

@[expose] def fgInitPrin1KeyPure {S : Setup} (P : Primitives)
    (prinFlag : Bool) (prinIdx : ℕ) (Up : Bytes) (u : Fin S.N_id)
    (st : FgKeyInd1KeySimState S) : ProbComp (KeyIndResponse × FgKeyInd1KeySimState S) := do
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

@[expose] def fgGenSPK1KeyPure (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (prinFlag : Bool) (prinIdx : ℕ)
    (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (u : Fin S.N_id) (j : Fin S.N_recv)
    (st : FgKeyInd1KeySimState S) : ProbComp (KeyIndResponse × FgKeyInd1KeySimState S) := do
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
      spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
      pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
    let base' :=
      { st.sim.base with spkBundles := ((u.val, j.val), bEntry) :: st.sim.base.spkBundles }
    let bundleOut : PreKeyBundleInput := {
      ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
      opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
    return (.bundleResp bundleOut,
      { sim := { st.sim with base := base' }, sigBudget := st.sigBudget - 1 })
  else
    let (resp, sim') ← fgKeyIndStepPure P ddh useDh1 targetIdx targetSpkIdx S maxLen U V
      (.genSPK u j) st.sim
    return (resp, { st with sim := sim' })

/-- Pure `ProbComp` counterpart of `fgKeyInd1KeyStep` (Cases A and C). -/
@[expose] def fgKeyInd1KeyStepPure (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) (q : KeyIndQuery S)
    (st : FgKeyInd1KeySimState S) : ProbComp (KeyIndResponse × FgKeyInd1KeySimState S) :=
  match q with
  | .initPrin u => fgInitPrin1KeyPure P useDh1 targetIdx U u st
  | .genSPK u j =>
    fgGenSPK1KeyPure P uSk ddh useDh1 targetIdx useDh1 targetIdx targetSpkIdx S maxLen U V u j st
  | q => do
    let (resp, sim') ← fgKeyIndStepPure P ddh useDh1 targetIdx targetSpkIdx S maxLen U V q st.sim
    return (resp, { st with sim := sim' })

/-- Pure `ProbComp` counterpart of `fgKeyInd1KeyStepIk` (Case B). -/
@[expose] def fgKeyInd1KeyStepPureIk (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (targetIdx targetPrinIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) (q : KeyIndQuery S)
    (st : FgKeyInd1KeySimState S) : ProbComp (KeyIndResponse × FgKeyInd1KeySimState S) :=
  match q with
  | .initPrin u => fgInitPrin1KeyPure P true targetPrinIdx U u st
  | .genSPK u j =>
    fgGenSPK1KeyPure P uSk ddh true targetPrinIdx false targetIdx (FgGapDh.Ik.noSpkIdx S) S
      maxLen V U u j st
  | q => do
    let (resp, sim') ← fgKeyIndStepPure P ddh false targetIdx (FgGapDh.Ik.noSpkIdx S) S maxLen
      V U q st.sim
    return (resp, { st with sim := sim' })

/-- Pure `ProbComp` counterpart of `fgKeyInd1KeyStepOpk` (Case D). -/
@[expose] def fgKeyInd1KeyStepPureOpk (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (targetIdx targetOpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) (q : KeyIndQuery S)
    (st : FgKeyInd1KeySimState S) : ProbComp (KeyIndResponse × FgKeyInd1KeySimState S) :=
  match q with
  | .initPrin u => fgInitPrin1KeyPure P false S.N_id U u st
  | .genSPK u j =>
    fgGenSPK1KeyPure P uSk ddh false S.N_id false targetIdx (FgGapDh.Opk.noSpkIdx S) S
      maxLen U V u j st
  | q => do
    let (resp, sim') ← fgKeyIndStepPureOpk P ddh targetIdx targetOpkIdx S maxLen U V q st.sim
    return (resp, { st with sim := sim' })

@[expose] def fgKeyInd1KeySimImpl (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) :
    QueryImpl (keyIndSpec S) (StateT (FgKeyInd1KeySimState S) ProbComp) :=
  fun q => StateT.mk (fgKeyInd1KeyStepPure P uSk ddh useDh1 targetIdx targetSpkIdx S maxLen U V q)

@[expose] def fgKeyInd1KeySimImplIk (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (targetIdx targetPrinIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) :
    QueryImpl (keyIndSpec S) (StateT (FgKeyInd1KeySimState S) ProbComp) :=
  fun q => StateT.mk (fgKeyInd1KeyStepPureIk P uSk ddh targetIdx targetPrinIdx S maxLen U V q)

@[expose] def fgKeyInd1KeySimImplOpk (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (targetIdx targetOpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) :
    QueryImpl (keyIndSpec S) (StateT (FgKeyInd1KeySimState S) ProbComp) :=
  fun q => StateT.mk (fgKeyInd1KeyStepPureOpk P uSk ddh targetIdx targetOpkIdx S maxLen U V q)

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_fgInitPrin1KeyGdh {S : Setup}
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (prinFlag : Bool) (prinIdx : ℕ) (Up : Bytes) (u : Fin S.N_id)
    (st : FgKeyInd1KeySimState S) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh) (fgInitPrin1KeyGdh prinFlag prinIdx Up u st) =
      fgInitPrin1KeyPure P prinFlag prinIdx Up u st := by
  unfold fgInitPrin1KeyGdh fgInitPrin1KeyPure; split_ifs <;> simp

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_fgGenSPK1KeyGdh
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (prinFlag : Bool) (prinIdx : ℕ) (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) (u : Fin S.N_id) (j : Fin S.N_recv)
    (st : FgKeyInd1KeySimState S) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh)
      (fgGenSPK1KeyGdh prinFlag prinIdx useDh1 targetIdx targetSpkIdx S maxLen U V u j st) =
      fgGenSPK1KeyPure P uSk ddh prinFlag prinIdx useDh1 targetIdx targetSpkIdx S maxLen U V u j st := by
  unfold fgGenSPK1KeyGdh fgGenSPK1KeyPure
  split
  · split; · simp
    cases st.sim.base.principals.find? (fun (idx, _) => idx == u.val); · simp
    dsimp only; split <;> simp
  · simp [liftSimStep1Key]

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_fgKeyInd1KeyStep
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (q : KeyIndQuery S) (st : FgKeyInd1KeySimState S) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh)
      (fgKeyInd1KeyStep useDh1 targetIdx targetSpkIdx S maxLen U V q st) =
      fgKeyInd1KeyStepPure P uSk ddh useDh1 targetIdx targetSpkIdx S maxLen U V q st := by
  cases q with
  | initPrin u => exact simulateQ_gapDhWithSignFullImpl_fgInitPrin1KeyGdh P uSk ddh _ _ _ u st
  | genSPK u j => exact simulateQ_gapDhWithSignFullImpl_fgGenSPK1KeyGdh P uSk ddh _ _ _ _ _ S maxLen U V u j st
  | _ => simp only [fgKeyInd1KeyStep, fgKeyInd1KeyStepPure, liftSimStep1Key, simulateQ_bind,
      simulateQ_gapDhWithSignFullImpl_liftGdhToSign, simulateQ_gapDhFullImpl_fgKeyIndStep, simulateQ_pure]

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_fgKeyInd1KeyStepIk
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (targetIdx targetPrinIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (q : KeyIndQuery S) (st : FgKeyInd1KeySimState S) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh)
      (fgKeyInd1KeyStepIk targetIdx targetPrinIdx S maxLen U V q st) =
      fgKeyInd1KeyStepPureIk P uSk ddh targetIdx targetPrinIdx S maxLen U V q st := by
  cases q with
  | initPrin u => exact simulateQ_gapDhWithSignFullImpl_fgInitPrin1KeyGdh P uSk ddh _ _ _ u st
  | genSPK u j => exact simulateQ_gapDhWithSignFullImpl_fgGenSPK1KeyGdh P uSk ddh _ _ _ _ _ S maxLen V U u j st
  | _ => simp only [fgKeyInd1KeyStepIk, fgKeyInd1KeyStepPureIk, liftSimStep1Key, simulateQ_bind,
      simulateQ_gapDhWithSignFullImpl_liftGdhToSign, simulateQ_gapDhFullImpl_fgKeyIndStep, simulateQ_pure]

@[simp]
theorem simulateQ_gapDhWithSignFullImpl_fgKeyInd1KeyStepOpk
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (targetIdx targetOpkIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (q : KeyIndQuery S) (st : FgKeyInd1KeySimState S) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh)
      (fgKeyInd1KeyStepOpk targetIdx targetOpkIdx S maxLen U V q st) =
      fgKeyInd1KeyStepPureOpk P uSk ddh targetIdx targetOpkIdx S maxLen U V q st := by
  cases q with
  | initPrin u => exact simulateQ_gapDhWithSignFullImpl_fgInitPrin1KeyGdh P uSk ddh _ _ _ u st
  | genSPK u j => exact simulateQ_gapDhWithSignFullImpl_fgGenSPK1KeyGdh P uSk ddh _ _ _ _ _ S maxLen U V u j st
  | _ => simp only [fgKeyInd1KeyStepOpk, fgKeyInd1KeyStepPureOpk, liftSimStep1Key, simulateQ_bind,
      simulateQ_gapDhWithSignFullImpl_liftGdhToSign, simulateQ_gapDhFullImpl_fgKeyIndStepOpk, simulateQ_pure]

theorem simulateQ_gapDhWithSignFullImpl_runWithGdhSignStep {ιI : Type}
    {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (step : (q : ιI) → St → OracleComp GdhSignSimSpec (GSpec.Range q × St))
    (stepPure : (q : ιI) → St → ProbComp (GSpec.Range q × St))
    (h_step : ∀ q st, simulateQ (gapDhWithSignFullImpl P uSk ddh) (step q st) = stepPure q st)
    (mx : OracleComp (unifSpec + GSpec) α) (st : St) :
    let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) +
      (fun q => StateT.mk (stepPure q))
    simulateQ (gapDhWithSignFullImpl P uSk ddh) (runWithGdhSignStep step mx st) =
      (simulateQ impl mx).run st := by
  intro impl
  induction mx using OracleComp.inductionOn generalizing st with
  | pure _ => simp [runWithGdhSignStep_pure, simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    cases q with
    | inl n =>
      dsimp only [impl]
      rw [runWithGdhSignStep_query_inl, simulateQ_bind, simulateQ_run_query_inl]
      congr 1; funext u; exact ih u st
    | inr gq =>
      dsimp only [impl]
      rw [runWithGdhSignStep_query_inr, simulateQ_bind, h_step gq st, simulateQ_run_query_inr]
      dsimp only [StateT.run]; congr 1; funext p; exact ih p.1 p.2

theorem gapDhWithSignExp_fgKeyInd1Key_eq_gen (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (S : Setup) (A : KeyIndAdversary S)
    (stepGdh : Bytes → Bytes → (q : KeyIndQuery S) → FgKeyInd1KeySimState S →
      OracleComp GdhSignSimSpec ((keyIndSpec S).Range q × FgKeyInd1KeySimState S))
    (stepPure : Bytes → Bytes → Bytes → (q : KeyIndQuery S) → FgKeyInd1KeySimState S →
      ProbComp ((keyIndSpec S).Range q × FgKeyInd1KeySimState S))
    (extGdh : Bytes → Bytes → FgKeyInd1KeySimState S → OracleComp GdhSimSpec Bytes)
    (extPure : Bytes → Bytes → FgKeyInd1KeySimState S → Bytes)
    (adv : GapDhWithSignAdv)
    (hRun : ∀ U V, adv.run U V = do
      let secb ← unifGdhSign ($ᵗ Bool)
      let (_, finalSt) ← runWithGdhSignStep (stepGdh U V) A.run (FgKeyInd1KeySimState.empty S secb)
      liftGdhToSign (extGdh U V finalSt))
    (hStep : ∀ u U V q st, simulateQ (gapDhWithSignFullImpl P u ddh) (stepGdh U V q st) =
      stepPure u U V q st)
    (hExt : ∀ U V st, simulateQ (gapDhFullImpl P ddh) (extGdh U V st) = pure (extPure U V st)) :
    gapDhWithSignExp P ddh pow8 adv =
    (do
      let u ← sampleScalar32
      let v ← sampleScalar32
      let secb ← $ᵗ Bool
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (FgKeyInd1KeySimState S) ProbComp) +
        (fun q => StateT.mk (stepPure u (P.x25519Base u) (P.x25519Base v) q))
      let (_, finalSt) ← (simulateQ impl A.run).run (FgKeyInd1KeySimState.empty S secb)
      return (pow8 (extPure (P.x25519Base u) (P.x25519Base v) finalSt) ==
        pow8 (P.x25519 u (P.x25519Base v)))) := by
  unfold gapDhWithSignExp
  congr 1; funext u; congr 1; funext v
  change (simulateQ (gapDhWithSignFullImpl P u ddh)
      (adv.run (P.x25519Base u) (P.x25519Base v)) >>=
    fun Z => pure (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))) = _
  rw [hRun]
  simp only [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_unifGdhSign, bind_assoc]
  congr 1; funext secb
  rw [simulateQ_gapDhWithSignFullImpl_runWithGdhSignStep P u ddh _ _ (hStep u _ _)]
  congr 1; funext ⟨_, finalSt⟩
  rw [simulateQ_gapDhWithSignFullImpl_liftGdhToSign, hExt, pure_bind]

/-- One-key `FgSim` oracle implementation overriding `.initPrin` with single-scalar key generation. -/
@[expose] def pqxdhKeyIndFgImpl1Key (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp)
  | .initPrin u => liftFgBase (pqxdhKeyIndImpl1KeyReal S P (.initPrin u))
  | q => pqxdhKeyIndFgImpl S P q

@[expose] def runKeyIndFgSim1Key (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ProbComp (Bool × Bool × KeyIndFgCutoffState S) := do
  let secb ← $ᵗ Bool
  let initSt := KeyIndFgCutoffState.empty S secb
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndFgCutoffState S) ProbComp) + pqxdhKeyIndFgImpl1Key S P
  let (b', finalHst) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalHst)

/-- Pre-sampled one-key `.initPrin` handler using `optPrinSk` at `prinIdx` when `prinFlag` holds. -/
@[expose] def fgPreInitPrin1Key (prinFlag : Bool) (prinIdx : ℕ) (optPrinSk : Option Bytes)
    (S : Setup) (P : Primitives) (u : Fin S.N_id) :
    StateT (KeyIndState S) ProbComp KeyIndResponse := do
  let st ← get
  if st.principals.any (fun (idx, _) => idx == u.val) then
    return .noneResp
  let sk ← liftM (match optPrinSk with
    | some s => if prinFlag && (u.val == prinIdx) then pure s else sampleScalar32
    | none => sampleScalar32)
  let pk := P.x25519Base sk
  let entry : PrincipalEntry := {
    secIKA0 := sk, ikAPk := pk, secIKAsign := sk, ikSignPk := pk, corrupted := false }
  set { st with principals := (u.val, entry) :: st.principals }
  return .initPrinResp pk pk

theorem fgPreInitPrin1Key_false_eq (prinIdx : ℕ) (optPrinSk : Option Bytes)
    (S : Setup) (P : Primitives) (u : Fin S.N_id) :
    fgPreInitPrin1Key false prinIdx optPrinSk S P u =
      pqxdhKeyIndImpl1KeyReal S P (.initPrin u) := by
  cases optPrinSk <;> simp [fgPreInitPrin1Key, pqxdhKeyIndImpl1KeyReal]

/-- One-key pre-sampled `KeyInd` implementation for Cases A (`useDh1 = true`) and C (`false`). -/
@[expose] def pqxdhKeyIndFgPreImpl1Key (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (optUsk optVsk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp)
  | .initPrin u => liftFgBase (fgPreInitPrin1Key useDh1 targetIdx optUsk S P u)
  | q => pqxdhKeyIndFgPreImpl useDh1 targetIdx targetSpkIdx optUsk optVsk S P q

/-- One-key pre-sampled `KeyInd` implementation for Case B (`DH2`). -/
@[expose] def pqxdhKeyIndFgPreImpl1KeyIk (targetIdx targetPrinIdx : ℕ)
    (optIkSk optEkSk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp)
  | .initPrin u => liftFgBase (fgPreInitPrin1Key true targetPrinIdx optIkSk S P u)
  | q => pqxdhKeyIndFgPreImpl false targetIdx (FgGapDh.Ik.noSpkIdx S) optEkSk none S P q

/-- One-key pre-sampled `KeyInd` implementation for Case D (`DH4`). -/
@[expose] def pqxdhKeyIndFgPreImpl1KeyOpk (targetIdx targetOpkIdx : ℕ)
    (optUsk optVsk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp)
  | .initPrin u => liftFgBase (fgPreInitPrin1Key false S.N_id none S P u)
  | q => pqxdhKeyIndFgPreImplOpk targetIdx targetOpkIdx optUsk optVsk S P q

theorem pqxdhKeyIndFgPreImpl1Key_none_none_eq {S : Setup} (useDh1 : Bool)
    (targetIdx targetSpkIdx : ℕ) (P : Primitives) :
    pqxdhKeyIndFgPreImpl1Key useDh1 targetIdx targetSpkIdx none none S P =
      pqxdhKeyIndFgImpl1Key S P := by
  funext q; cases q
  case initPrin u => rfl
  all_goals simpa [pqxdhKeyIndFgPreImpl1Key, pqxdhKeyIndFgImpl1Key] using
    congrFun (pqxdhKeyIndFgPreImpl_none_none_eq (S := S) useDh1 targetIdx targetSpkIdx P) _

theorem pqxdhKeyIndFgPreImpl1KeyIk_none_eq {S : Setup} (targetIdx targetPrinIdx : ℕ)
    (optEkSk : Option Bytes) (P : Primitives) :
    pqxdhKeyIndFgPreImpl1KeyIk targetIdx targetPrinIdx none optEkSk S P =
      pqxdhKeyIndFgPreImpl1Key false targetIdx (FgGapDh.Ik.noSpkIdx S) optEkSk none S P := by
  funext q; cases q
  case initPrin u =>
    simp [pqxdhKeyIndFgPreImpl1KeyIk, pqxdhKeyIndFgPreImpl1Key, fgPreInitPrin1Key_false_eq]; rfl
  all_goals rfl

theorem pqxdhKeyIndFgPreImpl1KeyOpk_none_eq {S : Setup} (targetIdx targetOpkIdx : ℕ)
    (optUsk : Option Bytes) (P : Primitives) :
    pqxdhKeyIndFgPreImpl1KeyOpk targetIdx targetOpkIdx optUsk none S P =
      pqxdhKeyIndFgPreImpl1Key false targetIdx (FgGapDh.Opk.noSpkIdx S) optUsk none S P := by
  funext q; cases q
  case initPrin u =>
    simp [pqxdhKeyIndFgPreImpl1KeyOpk, pqxdhKeyIndFgPreImpl1Key, fgPreInitPrin1Key_false_eq]
  all_goals simpa [pqxdhKeyIndFgPreImpl1KeyOpk, pqxdhKeyIndFgPreImpl1Key] using
    congrFun (pqxdhKeyIndFgPreImplOpk_none_eq (S := S) targetIdx targetOpkIdx optUsk P) _

theorem fgPreInitPrin1Key_preserves {S : Setup} (prinFlag : Bool) (prinIdx : ℕ)
    (optPrinSk : Option Bytes) (P : Primitives) (u : Fin S.N_id) (hst : KeyIndFgCutoffState S)
    {x : KeyIndResponse × KeyIndFgCutoffState S}
    (hx : x ∈ support ((liftFgBase (fgPreInitPrin1Key prinFlag prinIdx optPrinSk S P u)).run hst)) :
    (∀ bIdx, hasFiredSpk S bIdx hst → hasFiredSpk S bIdx x.2) ∧
    (∀ uIdx, hasFiredPrin S uIdx hst → hasFiredPrin S uIdx x.2) ∧
    (∀ sIdx, hasFiredSess S sIdx hst → hasFiredSess S sIdx x.2) ∧
    OpkKeysMono hst.base x.2.base := by
  have hB : x.2.base = hst.base ∨ ∃ e : PrincipalEntry,
      x.2.base = { hst.base with principals := (u.val, e) :: hst.base.principals } := by
    unfold fgPreInitPrin1Key at hx
    have hb := (mem_support_liftFgBase _ hst x hx).1
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb; revert hb
    cases hst.base.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
      rintro ⟨_, _, hEq⟩; exact Or.inr ⟨_, (Prod.mk.inj hEq).2⟩
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro hEq; exact Or.inl (Prod.mk.inj hEq).2
  rcases hB with hB | ⟨_, hB⟩ <;>
    exact ⟨fun _ ⟨u₀, j₀, h1, h2⟩ => ⟨u₀, j₀, h1, by rw [hB]; exact h2⟩,
      fun _ h => by unfold hasFiredPrin at h ⊢; rw [hB]; simp [h],
      fun _ h => by unfold hasFiredSess at h ⊢; rw [hB]; exact h,
      fun _ h => by rw [hB]; exact h⟩

theorem pqxdhKeyIndFgPreImpl1Key_preserves_hasFired {S : Setup} (useDh1 : Bool)
    (targetIdx targetSpkIdx : ℕ) (optUsk optVsk : Option Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) {x : KeyIndResponse × KeyIndFgCutoffState S}
    (hx : x ∈ support
      ((pqxdhKeyIndFgPreImpl1Key useDh1 targetIdx targetSpkIdx optUsk optVsk S P q).run hst)) :
    (∀ bIdx, hasFiredSpk S bIdx hst → hasFiredSpk S bIdx x.2) ∧
    (∀ uIdx, hasFiredPrin S uIdx hst → hasFiredPrin S uIdx x.2) ∧
    (∀ sIdx, hasFiredSess S sIdx hst → hasFiredSess S sIdx x.2) := by
  cases q
  case initPrin u =>
    have h := fgPreInitPrin1Key_preserves useDh1 targetIdx optUsk P u hst hx
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  all_goals exact pqxdhKeyIndFgPreImpl_preserves_hasFired useDh1 targetIdx targetSpkIdx optUsk optVsk P _ hst x hx

theorem evalDist_preSample_V_1Key {S : Setup} {α : Type}
    (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (optUsk : Option Bytes) (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let uL := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp)
    𝒟[sampleScalar32 >>= fun vSk =>
        (simulateQ (uL + pqxdhKeyIndFgPreImpl1Key useDh1 targetIdx targetSpkIdx optUsk (some vSk) S P) oa).run hst >>= obs] =
    𝒟[(simulateQ (uL + pqxdhKeyIndFgPreImpl1Key useDh1 targetIdx targetSpkIdx optUsk none S P) oa).run hst >>= obs] :=
  evalDist_preSample_V_gen targetSpkIdx P
    (fun opt => pqxdhKeyIndFgPreImpl1Key useDh1 targetIdx targetSpkIdx optUsk opt S P)
    (fun _ _ _ => rfl) (fun q hq _ => by cases q with | genSPK u j => exact absurd rfl (hq u j) | _ => rfl)
    (fun q s _ hx hF => (pqxdhKeyIndFgPreImpl1Key_preserves_hasFired useDh1 targetIdx targetSpkIdx optUsk none P q s hx).1 targetSpkIdx hF)
    oa hst obs

theorem evalDist_preSample_initPrin_1Key {S : Setup} {α : Type}
    (targetIdx : ℕ) (P : Primitives)
    (impl : Option Bytes → QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (hInit : ∀ opt u, impl opt (.initPrin u) = liftFgBase (fgPreInitPrin1Key true targetIdx opt S P u))
    (hOther : ∀ q, (∀ u, q ≠ .initPrin u) → ∀ sk, impl (some sk) q = impl none q)
    (hPres : ∀ q s x, x ∈ support ((impl none q).run s) →
      hasFiredPrin S targetIdx s → hasFiredPrin S targetIdx x.2)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let uL := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp)
    𝒟[sampleScalar32 >>= fun sk => (simulateQ (uL + impl (some sk)) oa).run hst >>= obs] =
    𝒟[(simulateQ (uL + impl none) oa).run hst >>= obs] := by
  refine evalDist_preSample_guarded_slot (hasFiredPrin S targetIdx) impl hPres (fun q s => ?_) oa hst obs
  cases q with
  | initPrin u =>
    simp only [hInit]; unfold fgPreInitPrin1Key liftFgBase
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, Bool.true_and]
    cases hAny : s.base.principals.any (fun (idx, _) => idx == u.val)
    swap; · exact Or.inl fun _ => rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hSlot : (u.val == targetIdx)
    · exact Or.inl fun _ => by simp
    · refine Or.inr ⟨fun hF => (by unfold hasFiredPrin at hF; rw [← beq_iff_eq.mp hSlot] at hF; rw [hF] at hAny; cases hAny),
        fun _ => by simp only [↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind, bind_assoc],
        fun _ _ hx => ?_⟩
      simp only [↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, StateT.run_set, pure_bind, support_pure, Set.mem_singleton_iff] at hx
      unfold hasFiredPrin; rw [(Prod.mk.inj hx).2]; simp [hSlot]
  | _ => exact Or.inl fun sk => by rw [hOther _ (fun _ h => by cases h)]

theorem evalDist_preSample_U_dh3_1Key {S : Setup} {α : Type}
    (targetIdx targetSpkIdx : ℕ) (optVsk : Option Bytes) (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let uL := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp)
    𝒟[sampleScalar32 >>= fun uSk =>
        (simulateQ (uL + pqxdhKeyIndFgPreImpl1Key false targetIdx targetSpkIdx (some uSk) optVsk S P) oa).run hst >>= obs] =
    𝒟[(simulateQ (uL + pqxdhKeyIndFgPreImpl1Key false targetIdx targetSpkIdx none optVsk S P) oa).run hst >>= obs] :=
  evalDist_preSample_U_dh3_gen targetIdx P
    (fun opt => pqxdhKeyIndFgPreImpl1Key false targetIdx targetSpkIdx opt optVsk S P)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun q h1 h2 _ => by
      cases q with
      | initPrin _ => simp [pqxdhKeyIndFgPreImpl1Key, fgPreInitPrin1Key_false_eq]
      | initiateOPK u i bd => exact absurd rfl (h1 u i bd)
      | initiateNoOPK u i bd => exact absurd rfl (h2 u i bd)
      | _ => rfl)
    (fun q s _ hx hF => (pqxdhKeyIndFgPreImpl1Key_preserves_hasFired false targetIdx targetSpkIdx none optVsk P q s hx).2.2 targetIdx hF)
    oa hst obs

theorem evalDist_preSample_V_opk_1Key {S : Setup} {α : Type}
    (targetIdx targetOpkIdx : ℕ) (optUsk : Option Bytes) (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let uL := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp)
    𝒟[sampleScalar32 >>= fun vSk =>
        (simulateQ (uL + pqxdhKeyIndFgPreImpl1KeyOpk targetIdx targetOpkIdx optUsk (some vSk) S P) oa).run hst >>= obs] =
    𝒟[(simulateQ (uL + pqxdhKeyIndFgPreImpl1KeyOpk targetIdx targetOpkIdx optUsk none S P) oa).run hst >>= obs] := by
  refine evalDist_preSample_guarded_slot (hasFiredOpk S targetOpkIdx)
    (fun opt => pqxdhKeyIndFgPreImpl1KeyOpk targetIdx targetOpkIdx optUsk opt S P)
    (fun q s x hx hF => hasFiredOpk_of_mono targetOpkIdx s x.2 (by
      cases q
      case initPrin u => exact (fgPreInitPrin1Key_preserves false S.N_id none P u s hx).2.2.2
      all_goals exact (pqxdhKeyIndFgPreImplOpk_preserves targetIdx targetOpkIdx optUsk none P _ s x hx).1) hF)
    (fun q s => ?_) oa hst obs
  cases q
  case genOPK u j o =>
    unfold pqxdhKeyIndFgPreImpl1KeyOpk pqxdhKeyIndFgPreImplOpk fgPreGenOPK liftFgBase
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases hAny : s.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    swap; · exact Or.inl fun _ => rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hSlot : (opkFlatIdx S u j o == targetOpkIdx)
    · exact Or.inl fun _ => by simp
    · refine Or.inr ⟨fun hF => (by rw [opkEntries_any_of_hasFiredOpk S targetOpkIdx s hF u j o hSlot] at hAny; cases hAny),
        fun _ => by simp only [↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind, bind_assoc],
        fun _ _ hx => ?_⟩
      simp only [↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, StateT.run_set, pure_bind, support_pure, Set.mem_singleton_iff] at hx
      exact ⟨u, j, o, beq_iff_eq.mp hSlot, by rw [(Prod.mk.inj hx).2]; simp⟩
  all_goals exact Or.inl fun _ => rfl

theorem evalDist_runKeyIndFgSim1Key_eq_preSample_gen {S : Setup}
    (P : Primitives) (A : KeyIndAdversary S)
    (obs : Bool × Bool × KeyIndFgCutoffState S → ProbComp Bool)
    (preImpl : Bytes → Bytes → QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (midImpl : Bytes → QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (hInner : ∀ secb uSk,
      let uL := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp)
      𝒟[sampleScalar32 >>= fun vSk =>
        (simulateQ (uL + preImpl uSk vSk) A.run).run (KeyIndFgCutoffState.empty S secb) >>=
          fun x => obs (secb, x.1, x.2)] =
      𝒟[(simulateQ (uL + midImpl uSk) A.run).run (KeyIndFgCutoffState.empty S secb) >>=
        fun x => obs (secb, x.1, x.2)])
    (hOuter : ∀ secb,
      let uL := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp)
      𝒟[sampleScalar32 >>= fun uSk =>
        (simulateQ (uL + midImpl uSk) A.run).run (KeyIndFgCutoffState.empty S secb) >>=
          fun x => obs (secb, x.1, x.2)] =
      𝒟[(simulateQ (uL + pqxdhKeyIndFgImpl1Key S P) A.run).run (KeyIndFgCutoffState.empty S secb) >>=
        fun x => obs (secb, x.1, x.2)]) :
    let uL := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp)
    𝒟[do
        let uSk ← sampleScalar32
        let vSk ← sampleScalar32
        let secb ← $ᵗ Bool
        let (b', finalHst) ← (simulateQ (uL + preImpl uSk vSk) A.run).run (KeyIndFgCutoffState.empty S secb)
        obs (secb, b', finalHst)] =
    𝒟[runKeyIndFgSim1Key S P A >>= obs] := by
  intro uL; unfold runKeyIndFgSim1Key; simp only [bind_assoc]
  rw [OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun _ _ =>
    OracleComp.evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _),
    OracleComp.evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  rw [OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun uSk _ => hInner secb uSk),
    hOuter secb]
  simp only [pure_bind]

@[expose] def clearTargetPrinSecSign (tIdx idx : ℕ) (e : PrincipalEntry) : PrincipalEntry :=
  if idx == tIdx then { e with secIKAsign := [] } else e

@[expose] def clearTargetSecIKAsignBase {S : Setup} (tIdx : ℕ) (st : KeyIndState S) : KeyIndState S :=
  { st with principals := st.principals.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e)) }

/-- Clear `secIKAsign` at principal `tIdx` in `FgKeyIndSimState S`, preserving public keys and `secIKA0`. -/
@[expose] def clearTargetSecIKAsign {S : Setup} (tIdx : ℕ) (st : FgKeyIndSimState S) : FgKeyIndSimState S :=
  { st with base := clearTargetSecIKAsignBase tIdx st.base }

@[simp] theorem clearTargetPrinSecSign_secIKA0 (tIdx idx : ℕ) (e : PrincipalEntry) :
    (clearTargetPrinSecSign tIdx idx e).secIKA0 = e.secIKA0 := by unfold clearTargetPrinSecSign; split_ifs <;> rfl
@[simp] theorem clearTargetPrinSecSign_ikAPk (tIdx idx : ℕ) (e : PrincipalEntry) :
    (clearTargetPrinSecSign tIdx idx e).ikAPk = e.ikAPk := by unfold clearTargetPrinSecSign; split_ifs <;> rfl
@[simp] theorem clearTargetPrinSecSign_ikSignPk (tIdx idx : ℕ) (e : PrincipalEntry) :
    (clearTargetPrinSecSign tIdx idx e).ikSignPk = e.ikSignPk := by unfold clearTargetPrinSecSign; split_ifs <;> rfl
@[simp] theorem clearTargetPrinSecSign_corrupted (tIdx idx : ℕ) (e : PrincipalEntry) :
    (clearTargetPrinSecSign tIdx idx e).corrupted = e.corrupted := by unfold clearTargetPrinSecSign; split_ifs <;> rfl

theorem find?_idx_map_clearTargetPrinSecSign (tIdx uVal : ℕ) (L : List (Nat × PrincipalEntry)) :
    (L.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e))).find? (fun (idx, _) => idx == uVal) =
      (L.find? (fun (idx, _) => idx == uVal)).map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e)) := by
  induction L with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨idx, e⟩; simp only [List.map_cons, List.find?_cons]; cases idx == uVal <;> [exact ih; rfl]

private theorem findHonestPrincipal_map_clearTargetPrinSecSign (P : Primitives) (tIdx : ℕ)
    (L : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    findHonestPrincipal P (L.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e))) ikB =
      (findHonestPrincipal P L ikB).map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e)) := by
  unfold findHonestPrincipal
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨idx, e⟩; simp only [List.map_cons, List.find?_cons, clearTargetPrinSecSign_ikAPk]
    cases P.pow8 ikB == P.pow8 e.ikAPk <;> [exact ih; rfl]

@[simp] theorem findHonestPrincipal_take_map_clearTargetPrinSecSign (P : Primitives) (tIdx n : ℕ)
    (L : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    findHonestPrincipal P ((L.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e))).take n) ikB =
      (findHonestPrincipal P (L.take n) ikB).map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e)) := by
  rw [← List.map_take]; exact findHonestPrincipal_map_clearTargetPrinSecSign P tIdx (L.take n) ikB

@[simp] theorem resolveSigPk_take_map_clearTargetPrinSecSign (P : Primitives) (tIdx n : ℕ)
    (L : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    resolveSigPk P ((L.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e))).take n) ikB =
      resolveSigPk P (L.take n) ikB := by
  unfold resolveSigPk; rw [findHonestPrincipal_take_map_clearTargetPrinSecSign]
  cases findHonestPrincipal P (L.take n) ikB with | none => rfl | some p => rcases p with ⟨_, _⟩; simp

@[simp] theorem isHonestUncorruptedPeer_take_map_clearTargetPrinSecSign (P : Primitives) (tIdx n : ℕ)
    (L : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    isHonestUncorruptedPeer P ((L.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e))).take n) ikB =
      isHonestUncorruptedPeer P (L.take n) ikB := by
  unfold isHonestUncorruptedPeer; rw [findHonestPrincipal_take_map_clearTargetPrinSecSign]
  cases findHonestPrincipal P (L.take n) ikB with | none => rfl | some p => rcases p with ⟨_, _⟩; simp

@[simp] theorem checkBundleProvenanceTake_map_clearTargetPrinSecSign (S : Setup) (P : Primitives) (tIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (bundle : PreKeyBundleInput) :
    checkBundleProvenanceTake S P (principals.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e)))
      spkBundles opkEntries bundle = checkBundleProvenanceTake S P principals spkBundles opkEntries bundle := by
  unfold checkBundleProvenanceTake; rw [findHonestPrincipal_take_map_clearTargetPrinSecSign]
  cases findHonestPrincipal P (principals.take S.N_dh) bundle.ikB <;> rfl

@[simp] theorem koskSenderOkTake_map_clearTargetPrinSecSign (S : Setup) (P : Primitives) (tIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (advKeyPows : List (Bytes × Bytes)) (ikAPk : Bytes) :
    koskSenderOkTake S P (principals.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e)))
      advKeyPows ikAPk = koskSenderOkTake S P principals advKeyPows ikAPk := by
  unfold koskSenderOkTake; rw [findHonestPrincipal_take_map_clearTargetPrinSecSign]
  cases findHonestPrincipal P (principals.take S.N_dh) ikAPk <;> rfl

@[simp] theorem koskBundleOkTake_map_clearTargetPrinSecSign (S : Setup) (P : Primitives) (tIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (advKeyPows : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) :
    koskBundleOkTake S P (principals.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e)))
      spkBundles opkEntries advKeyPows bundle =
      koskBundleOkTake S P principals spkBundles opkEntries advKeyPows bundle := by
  unfold koskBundleOkTake; rw [findHonestPrincipal_take_map_clearTargetPrinSecSign]
  cases findHonestPrincipal P (principals.take S.N_dh) bundle.ikB <;> rfl

@[simp] theorem clearTargetSecIKAsign_base_principals {S : Setup} (tIdx : ℕ) (st : FgKeyIndSimState S) :
    (clearTargetSecIKAsign tIdx st).base.principals =
      st.base.principals.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e)) := rfl
@[simp] theorem clearTargetSecIKAsign_base_spkBundles {S : Setup} (tIdx : ℕ) (st : FgKeyIndSimState S) :
    (clearTargetSecIKAsign tIdx st).base.spkBundles = st.base.spkBundles := rfl
@[simp] theorem clearTargetSecIKAsign_base_sessions {S : Setup} (tIdx : ℕ) (st : FgKeyIndSimState S) :
    (clearTargetSecIKAsign tIdx st).base.sessions = st.base.sessions := rfl

private theorem fgRunInitiatePure_clearTargetSecIKAsign (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (targetIdx tIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U : Bytes) (sid : SessionId S)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (st : FgKeyIndSimState S) :
    fgRunInitiatePure P ddh useDh1 targetIdx S maxLen U sid u bundle (clearTargetSecIKAsign tIdx st) =
      (fgRunInitiatePure P ddh useDh1 targetIdx S maxLen U sid u bundle st >>=
        fun p => pure (p.1, clearTargetSecIKAsign tIdx p.2)) := by
  unfold fgRunInitiatePure
  simp only [clearTargetSecIKAsign, clearTargetSecIKAsignBase, find?_idx_map_clearTargetPrinSecSign]
  split; · simp only [pure_bind]
  cases st.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp only [Option.map_none, pure_bind]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [Option.map_some, koskBundleOkTake_map_clearTargetPrinSecSign,
      resolveSigPk_take_map_clearTargetPrinSecSign, isHonestUncorruptedPeer_take_map_clearTargetPrinSecSign,
      checkBundleProvenanceTake_map_clearTargetPrinSecSign, findHonestPrincipal_take_map_clearTargetPrinSecSign,
      clearTargetPrinSecSign_secIKA0, clearTargetPrinSecSign_ikAPk]
    split; · simp only [pure_bind]
    simp only [bind_assoc]; congr 1; funext _; congr 1; funext kemCoins
    split; · simp only [pure_bind]
    cases P.kemEncaps bundle.pqspkB kemCoins with
    | none => simp only [pure_bind]
    | some _ =>
      simp only [bind_assoc]; congr 1; funext ⟨_, _⟩; congr 1; funext _
      cases findHonestPrincipal P (st.base.principals.take S.N_dh) bundle.ikB <;> simp

private theorem fgRunAcceptOPKPure_clearTargetSecIKAsign (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (tIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : HandshakeHdr) (st : FgKeyIndSimState S) :
    fgRunAcceptOPKPure P ddh S maxLen k j o hdr (clearTargetSecIKAsign tIdx st) =
      (fgRunAcceptOPKPure P ddh S maxLen k j o hdr st >>=
        fun p => pure (p.1, clearTargetSecIKAsign tIdx p.2)) := by
  unfold fgRunAcceptOPKPure
  simp only [clearTargetSecIKAsign, clearTargetSecIKAsignBase,
    koskSenderOkTake_map_clearTargetPrinSecSign, find?_idx_map_clearTargetPrinSecSign]
  iterate 3 (split; · simp only [pure_bind])
  cases st.base.principals.find? (fun (idx, _) => idx == k.val); · simp
  simp only [Option.map_some, clearTargetPrinSecSign_secIKA0, clearTargetPrinSecSign_ikAPk,
    findHonestPrincipal_take_map_clearTargetPrinSecSign]
  cases st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)); · simp
  cases st.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)); · simp
  dsimp only; split; · simp
  split; · simp
  cases P.kemDecaps _ hdr.kemCt; · simp
  simp only [bind_assoc]; congr 1; funext ⟨_, _⟩; congr 1; funext _
  cases findHonestPrincipal P (st.base.principals.take S.N_dh) hdr.ikAPk <;> simp

private theorem fgRunAcceptNoOPKPure_clearTargetSecIKAsign (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (tIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (hdr : HandshakeHdr) (st : FgKeyIndSimState S) :
    fgRunAcceptNoOPKPure P ddh S maxLen k j l hdr (clearTargetSecIKAsign tIdx st) =
      (fgRunAcceptNoOPKPure P ddh S maxLen k j l hdr st >>=
        fun p => pure (p.1, clearTargetSecIKAsign tIdx p.2)) := by
  unfold fgRunAcceptNoOPKPure
  simp only [clearTargetSecIKAsign, clearTargetSecIKAsignBase,
    koskSenderOkTake_map_clearTargetPrinSecSign, find?_idx_map_clearTargetPrinSecSign]
  iterate 3 (split; · simp only [pure_bind])
  cases st.base.principals.find? (fun (idx, _) => idx == k.val); · simp
  simp only [Option.map_some, clearTargetPrinSecSign_secIKA0, clearTargetPrinSecSign_ikAPk,
    findHonestPrincipal_take_map_clearTargetPrinSecSign]
  cases st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)); · simp
  dsimp only; split; · simp
  cases P.kemDecaps _ hdr.kemCt; · simp
  simp only [bind_assoc]; congr 1; funext ⟨_, _⟩; congr 1; funext _
  cases findHonestPrincipal P (st.base.principals.take S.N_dh) hdr.ikAPk <;> simp

@[expose] def isDelegatedQuery1Key {S : Setup} (tIdx : ℕ) : KeyIndQuery S → Bool
  | .initPrin _ => false
  | .corruptIK u => !(u.val == tIdx)
  | .genSPK u _ => !(u.val == tIdx)
  | _ => true

theorem fgKeyIndStepPure_clearTargetSecIKAsign (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (targetIdx targetSpkIdx tIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) (q : KeyIndQuery S)
    (hq : isDelegatedQuery1Key tIdx q = true) (st : FgKeyIndSimState S) :
    fgKeyIndStepPure P ddh useDh1 targetIdx targetSpkIdx S maxLen U V q
      (clearTargetSecIKAsign tIdx st) =
      (fgKeyIndStepPure P ddh useDh1 targetIdx targetSpkIdx S maxLen U V q st >>=
        fun p => pure (p.1, clearTargetSecIKAsign tIdx p.2)) := by
  have hFindNe : ∀ (u : Fin S.N_id) u0 e, (u.val == tIdx) = false →
      st.base.principals.find? (fun (idx, _) => idx == u.val) = some (u0, e) →
      clearTargetPrinSecSign tIdx u0 e = e := fun u u0 e hNe hF => by
    have hu0 := beq_iff_eq.mp (List.find?_some (p := fun x : Nat × PrincipalEntry => x.1 == u.val) hF)
    subst hu0; simp [clearTargetPrinSecSign, hNe]
  cases q with
  | initPrin _ => cases hq
  | corruptIK u =>
    have hNe : (u.val == tIdx) = false := by simpa [isDelegatedQuery1Key] using hq
    dsimp only [fgKeyIndStepPure]; simp only [clearTargetSecIKAsign, clearTargetSecIKAsignBase, find?_idx_map_clearTargetPrinSecSign]
    cases hF : st.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp
    | some p =>
      rcases p with ⟨u0, entry⟩; simp only [Option.map_some, hFindNe u u0 entry hNe hF, pure_bind]
      congr 4; rw [List.map_map, List.map_map]
      exact List.map_congr_left fun ⟨_, _⟩ _ => by dsimp [Function.comp_def, clearTargetPrinSecSign]; cond_solve!
  | genSPK u j =>
    have hNe : (u.val == tIdx) = false := by simpa [isDelegatedQuery1Key] using hq
    dsimp only [fgKeyIndStepPure]; simp only [clearTargetSecIKAsign, clearTargetSecIKAsignBase, find?_idx_map_clearTargetPrinSecSign]
    split; · simp only [pure_bind]
    cases hF : st.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp
    | some p =>
      rcases p with ⟨u0, uEntry⟩; simp only [Option.map_some, hFindNe u u0 uEntry hNe hF, bind_assoc, pure_bind]
  | genOPK u j o =>
    dsimp only [fgKeyIndStepPure]; simp only [clearTargetSecIKAsign, clearTargetSecIKAsignBase]
    split_ifs with h <;> simp only [h, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  | initiateOPK u i bundle =>
    dsimp only [fgKeyIndStepPure]; split; · simp only [pure_bind]
    exact fgRunInitiatePure_clearTargetSecIKAsign P ddh useDh1 targetIdx tIdx S maxLen U (.sendOPK u i) u bundle st
  | initiateNoOPK u i bundle =>
    dsimp only [fgKeyIndStepPure]; split; · simp only [pure_bind]
    exact fgRunInitiatePure_clearTargetSecIKAsign P ddh useDh1 targetIdx tIdx S maxLen U (.sendNoOPK u i) u bundle st
  | acceptOPK k j o hdr => exact fgRunAcceptOPKPure_clearTargetSecIKAsign P ddh tIdx S maxLen k j o hdr st
  | acceptNoOPK k j l hdr => exact fgRunAcceptNoOPKPure_clearTargetSecIKAsign P ddh tIdx S maxLen k j l hdr st
  | testSession sid =>
    dsimp only [fgKeyIndStepPure]; change _ = _; simp only [clearTargetSecIKAsign, clearTargetSecIKAsignBase]
    change (if !isKeyIndSessionTestable st.base sid then _ else _) = _
    split; · simp only [pure_bind]
    cases st.base.sessions.find? (fun e => e.sid == sid)
    · cases st.base.respSessions.find? (fun r => r.sid == sid) <;> (simp only [pure_bind]; try rfl)
    · simp only [pure_bind]; rfl
  | revealSessionKey sid =>
    dsimp only [fgKeyIndStepPure]; simp only [clearTargetSecIKAsign, clearTargetSecIKAsignBase]
    cases st.base.sessions.find? (fun e => e.sid == sid) with
    | none =>
      cases st.base.respSessions.find? (fun r => r.sid == sid) with
      | none => simp only [pure_bind]
      | some r => by_cases h : r.tested = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte, pure_bind]
    | some s => by_cases h : s.tested = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte, pure_bind]
  | roQuery secrets =>
    dsimp only [fgKeyIndStepPure]; unfold fgRoQueryPure; simp only [clearTargetSecIKAsign, clearTargetSecIKAsignBase]
    cases parseRoSecrets secrets
    · cases st.rawRoCache.find? (fun (s, _) => s == secrets) <;> simp only [bind_assoc, pure_bind]
    · simp only [bind_assoc, pure_bind]
  | revealDhSecrets => simp [fgKeyIndStepPure]
  | registerKey sk =>
    dsimp only [fgKeyIndStepPure]; simp only [clearTargetSecIKAsign, clearTargetSecIKAsignBase]
    split <;> simp
  | revealSpkSk u j =>
    dsimp only [fgKeyIndStepPure]; simp only [clearTargetSecIKAsign, clearTargetSecIKAsignBase]
    cases st.base.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) <;> simp

end Proofs.SignalPqxdh.Security.FgGapDh1Key
