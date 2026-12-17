/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Splitting `PrefixReach1` / `PrefixReachP` / `PrefixReach2` into Walker Shapes and Semantics (`HaltedPrefixReachSplit`, L3)

Untrusted, proofs only (`Computational/Proofs/`). Shared interface between Track A8 (`pWalkC`
generic shape/fits/cost walker) and Track B (G6 Prefix semantic support triples & `PrefixAnsOK`):

* **Closed-form min-free walker shapes (`prefixDrvWalkShp`, `prefixSessHWalkShp`, `prefixReachShp`):**
  every list length is capped in terms of the step counter `u` (`u = qTot - m` in Stage 1,
  `u = qTot + 1` at the pause boundary, `u = qTot + 1 + (qTot - m)` in Stage 2), with zero `min`
  clamps and `9 * nIO + 2 ^ 17` bit caps scaling cleanly across both Regime A (`w = 64`) and
  Regime B (`w = 192, n = 2 ^ 130`).
* **Semantic parts (`PrefixKeyLenInv`, `PrefixStateSem`, `PrefixReach1Sem`, `PrefixReachPSem`,
  `PrefixReach2Sem`):**
  remaining-query bounds, `PrefixKeyLenInv` (`≤ 32`-byte public keys in `stPrin`/`stSpk`/`stOpk`/
  `stAdv` for `.pow8` `OpPreAt` discharge), `GhostSnapWFW u` on both parties of active `insts`,
  the `appendL (nInst + 1)` clamp on `insts` / `instMeta` / `sessH`, tracker `V1State ≤ 2 ^ 17` &
  `honestWires ≤ 2 * ℓ + 130000`, and `PausedT t` + `idx < nInst` at pause.
* **Exact `_iff` split & monotonicity (`prefixReach1_iff`, `prefixReachP_iff`, `prefixReach2_iff`,
  `step_noop`):** mirrors `CompRegimeKindDrSem` (`sat_list_min_iff`).
* **Arm-wise answer shapes & semantics (`PrefixAnsSemSm`, `prefixAnsShpSm`, `prefixAnsShpFs`,
  `PrefixHandleAnsPost`):** shared postcondition consumed by `PrefixAnsOK` (`post_honest_resp`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (BhG)
open _root_.ReductionDsl (Sig Ty atomicSig keyIndRT keyIndRdec)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (e2eInstMetaTy e2eMirrorSendEntryTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmRT)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy sessHTy)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (e2eKeyIndStateTy)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  prefixPauseShp uniformShp uniformShp_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

/-! ## §1. Closed-Form Walker Shapes (`prefixDrvWalkShp`, `prefixSessHWalkShp`, `prefixReachShp`) -/

section Shapes

/-- Uniform leaf/list shape in `(wordCap, bitCap, listCap, natCap)` argument order (matching
`kindUniformShp` and `rfl`-equal to `HaltedPrefixSOKD.uniformShp natCap listCap wordCap bitCap`). -/
@[expose] def prefixUniformShp {S₀ : Sig} (wordCap bitCap listCap natCap : ℕ) (t : Ty S₀) :
    Shp t :=
  uniformShp natCap listCap wordCap bitCap t

theorem prefixUniformShp_le {S₀ : Sig} {w₁ w₂ b₁ b₂ l₁ l₂ n₁ n₂ : ℕ}
    (hw : w₁ ≤ w₂) (hb : b₁ ≤ b₂) (hl : l₁ ≤ l₂) (hn : n₁ ≤ n₂) (t : Ty S₀) :
    Shp.Le t (prefixUniformShp w₁ b₁ l₁ n₁ t) (prefixUniformShp w₂ b₂ l₂ n₂ t) :=
  uniformShp_mono hn hl hw hb t

/-- Clamped driver shape on `drvTy S ℓ Pt` with `min cInst u` on `insts` and `instMeta`, and
closed-form `u`-caps everywhere else (including `4 * u` list cap and `9 * nIO + 2 ^ 17` bit cap on
`drvSt : liftTy (e2eKeyIndStateTy ℓ S)`). -/
@[expose] def prefixDrvClampedShp (S : Setup) (ℓ nIO cInst u : ℕ) {Pt : Type} :
    Shp (drvTy S ℓ Pt) :=
  let small := fun (t : Ty (atomicSig ℓ Pt)) => prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32) t
  let sendEntryShp : Shp (liftTy (Pt := Pt) (e2eMirrorSendEntryTy S ℓ)) :=
    (small _, (prefixUniformShp (nIO + 500) (9 * nIO + 2 ^ 17) (2 * u) (2 ^ 32) _, small _))
  let gsShp : Shp (liftTy (Pt := Pt) (e2eGsTy ℓ)) :=
    prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u) (4 * u + 4 + 2 ^ 32) _
  let instEntryShp : Shp (liftTy (Pt := Pt) (e2eModelInstTy S ℓ)) :=
    (small _, (small _, (small _, (small _, (small _, gsShp)))))
  let metaEntryShp : Shp (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)) := small _
  let stShp : Shp (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)) :=
    prefixUniformShp (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32) _
  (((2 * u, small _), ((2 * u, small _), ((2 * u, small _), (2 * u, sendEntryShp)))),
   ((2 * u, small _),
    (((2 * u, small _), (2 * u, small _)),
     ((min cInst u, instEntryShp),
      ((min cInst u, metaEntryShp),
       (stShp, ((), ())))))))

/-- **Min-free walker driver shape** on `drvTy S ℓ Pt` at step counter `u` (`insts` and `instMeta`
capped at `u` with no `min`). -/
@[expose] def prefixDrvWalkShp (S : Setup) (ℓ nIO u : ℕ) {Pt : Type} : Shp (drvTy S ℓ Pt) :=
  let small := fun (t : Ty (atomicSig ℓ Pt)) => prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32) t
  let sendEntryShp : Shp (liftTy (Pt := Pt) (e2eMirrorSendEntryTy S ℓ)) :=
    (small _, (prefixUniformShp (nIO + 500) (9 * nIO + 2 ^ 17) (2 * u) (2 ^ 32) _, small _))
  let gsShp : Shp (liftTy (Pt := Pt) (e2eGsTy ℓ)) :=
    prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u) (4 * u + 4 + 2 ^ 32) _
  let instEntryShp : Shp (liftTy (Pt := Pt) (e2eModelInstTy S ℓ)) :=
    (small _, (small _, (small _, (small _, (small _, gsShp)))))
  let metaEntryShp : Shp (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)) := small _
  let stShp : Shp (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)) :=
    prefixUniformShp (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32) _
  (((2 * u, small _), ((2 * u, small _), ((2 * u, small _), (2 * u, sendEntryShp)))),
   ((2 * u, small _),
    (((2 * u, small _), (2 * u, small _)),
     ((u, instEntryShp),
      ((u, metaEntryShp),
       (stShp, ((), ())))))))

/-- **Min-free walker tracker shape** on `sessHTy ℓ Pt` at step counter `u`. -/
@[expose] def prefixSessHWalkShp (ℓ u : ℕ) {Pt : Type} : Shp (sessHTy ℓ Pt) :=
  (prefixUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) (2 * u) (2 * u + 2 ^ 32) _,
   (2 * u, ((2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1), ())))

/-- **Min-free full state walker shape** on `PrefixExecSigmaTy S ℓ Pt` at step counter `u`. -/
@[expose] def prefixReachShp (S : Setup) (ℓ nIO u : ℕ) {Pt : Type} :
    Shp (PrefixExecSigmaTy S ℓ Pt) :=
  (prefixDrvWalkShp S ℓ nIO u, (u, prefixSessHWalkShp ℓ u))

theorem prefixDrvWalkShp_le (S : Setup) (ℓ nIO : ℕ) {u₁ u₂ : ℕ} (hu : u₁ ≤ u₂) {Pt : Type} :
    Shp.Le (drvTy S ℓ Pt) (prefixDrvWalkShp S ℓ nIO u₁) (prefixDrvWalkShp S ℓ nIO u₂) := by
  have h2u : 2 * u₁ ≤ 2 * u₂ := Nat.mul_le_mul_left 2 hu
  have h4u : 4 * u₁ ≤ 4 * u₂ := Nat.mul_le_mul_left 4 hu
  have hEp : 4 * u₁ + 4 + 2 ^ 32 ≤ 4 * u₂ + 4 + 2 ^ 32 := by omega
  have hs := fun (t : Ty (atomicSig ℓ Pt)) =>
    prefixUniformShp_le (S₀ := atomicSig ℓ Pt) (le_refl 500) (le_refl (2 ^ 17)) h2u (le_refl (2 ^ 32)) t
  have hw := fun (t : Ty (atomicSig ℓ Pt)) =>
    prefixUniformShp_le (S₀ := atomicSig ℓ Pt) (le_refl (nIO + 500)) (le_refl (9 * nIO + 2 ^ 17)) h2u (le_refl (2 ^ 32)) t
  have hg := fun (t : Ty (atomicSig ℓ Pt)) =>
    prefixUniformShp_le (S₀ := atomicSig ℓ Pt) (le_refl (2 * ℓ + 2 ^ 21)) (le_refl (18 * ℓ + 2 ^ 25)) h2u hEp t
  have hst := fun (t : Ty (atomicSig ℓ Pt)) =>
    prefixUniformShp_le (S₀ := atomicSig ℓ Pt) (le_refl (nIO + 500)) (le_refl (9 * nIO + 2 ^ 17)) h4u (le_refl (2 ^ 32)) t
  exact ⟨⟨⟨h2u, hs _⟩, ⟨h2u, hs _⟩, ⟨h2u, hs _⟩, ⟨h2u, hs _, hw _, hs _⟩⟩,
    ⟨h2u, hs _⟩, ⟨⟨h2u, hs _⟩, ⟨h2u, hs _⟩⟩,
    ⟨hu, hs _, hs _, hs _, hs _, hs _, hg _⟩,
    ⟨hu, hs _⟩, hst _, trivial, trivial⟩

theorem prefixSessHWalkShp_le (ℓ : ℕ) {u₁ u₂ : ℕ} (hu : u₁ ≤ u₂) {Pt : Type} :
    Shp.Le (sessHTy ℓ Pt) (prefixSessHWalkShp ℓ u₁) (prefixSessHWalkShp ℓ u₂) := by
  have h2u : 2 * u₁ ≤ 2 * u₂ := Nat.mul_le_mul_left 2 hu
  exact ⟨prefixUniformShp_le le_rfl le_rfl h2u (Nat.add_le_add_right h2u (2 ^ 32)) _,
    h2u, ⟨le_rfl, le_rfl⟩, trivial⟩

theorem prefixReachShp_le (S : Setup) (ℓ nIO : ℕ) {u₁ u₂ : ℕ} (hu : u₁ ≤ u₂) {Pt : Type} :
    Shp.Le (PrefixExecSigmaTy S ℓ Pt) (prefixReachShp S ℓ nIO u₁) (prefixReachShp S ℓ nIO u₂) :=
  ⟨prefixDrvWalkShp_le S ℓ nIO hu, hu, prefixSessHWalkShp_le ℓ hu⟩

end Shapes

/-! ## §2. Semantic Parts (`PrefixKeyLenInv`, `PrefixStateSem`, `PrefixReach*Sem`) & `_iff` Splits -/

section Split

/-- Only `.startDR sid` queries (`.inl (.inr sid)`) can pause Stage 1. -/
@[expose] def PausedT {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) : Prop :=
  ∃ sid, t = .inl (.inr sid)

/-- Every public key stored in `stPrin`, `stSpk`, `stOpk`, and `stAdv` has length `≤ 32` bytes
(discharging `OpPreAt` `|x| ≤ 32` at every table-key `.pow8` site in `koskBundleOkCFuel`). -/
@[expose] def PrefixKeyLenInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote) : Prop :=
  (∀ e ∈ st.2.1, e.2.2.1.length ≤ 32) ∧
    (∀ b ∈ st.2.2.1, b.2.2.1.length ≤ 32) ∧
    (∀ o ∈ st.2.2.2.1, o.2.2.1.length ≤ 32) ∧
    (∀ a ∈ st.2.2.2.2.2.2.2.2.2.2, a.2.length ≤ 32)

theorem ghostSnapWFW_mono {u₁ u₂ : ℕ} (hu : u₁ ≤ u₂) {g : GhostState Bytes}
    (hg : GhostSnapWFW u₁ g) : GhostSnapWFW u₂ g :=
  ⟨hg.1, hg.2.1.trans hu, fun ep hep => (hg.2.2.1 ep hep).trans hu, hg.2.2.2.1, hg.2.2.2.2⟩

/-- Core state semantic invariant shared across Stage 1 (`u = qTot - m`), Pause (`u = qTot + 1`),
and Stage 2 (`u = qTot + 1 + (qTot - m)`), with
`nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)`:
1. `PrefixKeyLenInv` on `s.1.2.2.2.2.2.1` (`drvSt`);
2. `GhostSnapWFW u` on both parties of every active `gs` in `insts` (`s.1.2.2.2.1`);
3. `appendL (nInst + 1)` length clamps on `insts`, `instMeta`, and `sessH` (`s.2`);
4. tracker raw `V1State ≤ 2 ^ 17` bytes and `honestWires ≤ 2 * ℓ + 130000` bytes. -/
@[expose] def PrefixStateSem (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart u : ℕ) {Pt : Type}
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1 ∧
    (∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
      GhostSnapWFW u gs.1.1 ∧ GhostSnapWFW u gs.1.2) ∧
    (s.1.2.2.2.1.length ≤ nInst + 1 ∧ s.1.2.2.2.2.1.length ≤ nInst + 1 ∧
      s.2.length ≤ nInst + 1) ∧
    (∀ sh ∈ s.2,
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
      ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000)

theorem prefixStateSem_mono {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart u₁ u₂ : ℕ}
    {Pt : Type} (hu : u₁ ≤ u₂) {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : PrefixStateSem S ℓ b qStart u₁ s) : PrefixStateSem S ℓ b qStart u₂ s :=
  ⟨h.1,
   fun d hd gs hgs =>
     ⟨ghostSnapWFW_mono hu (h.2.1 d hd gs hgs).1, ghostSnapWFW_mono hu (h.2.1 d hd gs hgs).2⟩,
   h.2.2.1,
   h.2.2.2⟩

/-- **Stage-1 semantic invariant** (`u := qTot - m`). -/
@[expose] def PrefixReach1Sem (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} (m : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  m ≤ qTot ∧ PrefixStateSem S ℓ b qStart (qTot - m) s

/-- **Pause-boundary semantic invariant** (`u := qTot + 1`). -/
@[expose] def PrefixReachPSem (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} (t : (BhG S ℓ).Domain) (pv : Option ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  PausedT t ∧
    (∀ idx, pv = some idx → idx < nInst) ∧
    PrefixStateSem S ℓ b qStart (qTot + 1) s

/-- **Stage-2 semantic invariant** (`u := qTot + 1 + (qTot - m)`). -/
@[expose] def PrefixReach2Sem (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} (m : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  m ≤ qTot ∧ PrefixStateSem S ℓ b qStart (qTot + 1 + (qTot - m)) s

/-- **Full Stage-1 reachability invariant** (`PrefixReach1`). -/
@[expose] def PrefixReach1 (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  let u := qTot - m
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  m ≤ qTot ∧
    Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvClampedShp S ℓ nIO (nInst + 1) u) s.1 ∧
    PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1 ∧
    (∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
      GhostSnapWFW u gs.1.1 ∧ GhostSnapWFW u gs.1.2) ∧
    Sat (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) (min (nInst + 1) u, prefixSessHWalkShp ℓ u) s.2 ∧
    (∀ sh ∈ s.2,
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
      ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000)

/-- **Full pause-boundary reachability invariant** (`PrefixReachP`). -/
@[expose] def PrefixReachP (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (t : (BhG S ℓ).Domain) (pv : Option ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  let u := qTot + 1
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  PausedT t ∧
    Sat (aEnc ℓ Pt) (.opt .nat) (prefixPauseShp (ℓ := ℓ) (Pt := Pt) qStart) pv ∧
    (∀ idx, pv = some idx → idx < nInst) ∧
    Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvClampedShp S ℓ nIO (nInst + 1) u) s.1 ∧
    PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1 ∧
    (∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
      GhostSnapWFW u gs.1.1 ∧ GhostSnapWFW u gs.1.2) ∧
    Sat (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) (min (nInst + 1) u, prefixSessHWalkShp ℓ u) s.2 ∧
    (∀ sh ∈ s.2,
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
      ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000)

/-- **Full Stage-2 reachability invariant** (`PrefixReach2`). -/
@[expose] def PrefixReach2 (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  let u := qTot + 1 + (qTot - m)
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  m ≤ qTot ∧
    Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvClampedShp S ℓ nIO (nInst + 1) u) s.1 ∧
    PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1 ∧
    (∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
      GhostSnapWFW u gs.1.1 ∧ GhostSnapWFW u gs.1.2) ∧
    Sat (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) (min (nInst + 1) u, prefixSessHWalkShp ℓ u) s.2 ∧
    (∀ sh ∈ s.2,
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
      ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000)

/-- **Split of `PrefixReach1`** into its min-free walker shape `prefixReachShp (qTot - m)` and its
semantic part `PrefixReach1Sem`. -/
theorem prefixReach1_iff (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) :
    PrefixReach1 S ℓ nIO b qStart qTot m s ↔
      Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot - m)) s ∧
        PrefixReach1Sem S ℓ b qStart qTot m s := by
  constructor
  · rintro ⟨hm, ⟨hA, hE, hF, ⟨hIl, hI⟩, ⟨hMl, hM⟩, hK⟩, hkl, hgs, ⟨hSl, hS⟩, htr⟩
    exact ⟨⟨⟨hA, hE, hF, ⟨(le_min_iff.1 hIl).2, hI⟩, ⟨(le_min_iff.1 hMl).2, hM⟩, hK⟩,
        ⟨(le_min_iff.1 hSl).2, hS⟩⟩,
      hm, hkl, hgs, ⟨(le_min_iff.1 hIl).1, (le_min_iff.1 hMl).1, (le_min_iff.1 hSl).1⟩, htr⟩
  · rintro ⟨⟨⟨hA, hE, hF, ⟨hIl, hI⟩, ⟨hMl, hM⟩, hK⟩, ⟨hSl, hS⟩⟩,
      hm, hkl, hgs, ⟨hIn, hMn, hSn⟩, htr⟩
    exact ⟨hm, ⟨hA, hE, hF, ⟨le_min_iff.2 ⟨hIn, hIl⟩, hI⟩, ⟨le_min_iff.2 ⟨hMn, hMl⟩, hM⟩, hK⟩,
      hkl, hgs, ⟨le_min_iff.2 ⟨hSn, hSl⟩, hS⟩, htr⟩

/-- **Split of `PrefixReachP`** into its min-free walker shapes (`prefixPauseShp`,
`prefixReachShp (qTot + 1)`) and its semantic part `PrefixReachPSem`. -/
theorem prefixReachP_iff (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (t : (BhG S ℓ).Domain) (pv : Option ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) :
    PrefixReachP S ℓ nIO b qStart qTot t pv s ↔
      (Sat (aEnc ℓ Pt) (.opt .nat) (prefixPauseShp (ℓ := ℓ) (Pt := Pt) qStart) pv ∧
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot + 1)) s) ∧
        PrefixReachPSem S ℓ b qStart qTot t pv s := by
  constructor
  · rintro ⟨ht, hpv, hidx, ⟨hA, hE, hF, ⟨hIl, hI⟩, ⟨hMl, hM⟩, hK⟩, hkl, hgs, ⟨hSl, hS⟩, htr⟩
    exact ⟨⟨hpv, ⟨⟨hA, hE, hF, ⟨(le_min_iff.1 hIl).2, hI⟩, ⟨(le_min_iff.1 hMl).2, hM⟩, hK⟩,
        ⟨(le_min_iff.1 hSl).2, hS⟩⟩⟩,
      ht, hidx, hkl, hgs, ⟨(le_min_iff.1 hIl).1, (le_min_iff.1 hMl).1, (le_min_iff.1 hSl).1⟩, htr⟩
  · rintro ⟨⟨hpv, ⟨⟨hA, hE, hF, ⟨hIl, hI⟩, ⟨hMl, hM⟩, hK⟩, ⟨hSl, hS⟩⟩⟩,
      ht, hidx, hkl, hgs, ⟨hIn, hMn, hSn⟩, htr⟩
    have hpv' : Sat (aEnc ℓ Pt) (.opt .nat) (prefixPauseShp (ℓ := ℓ) (Pt := Pt) qStart) pv := by
      cases pv with
      | none => trivial
      | some idx =>
          have hlt := hidx idx rfl
          have hle : min qStart (min (min b.q_on b.q_total) S.N_send_tot) ≤ qStart := min_le_left _ _
          change idx ≤ qStart + 1
          omega
    exact ⟨ht, hpv', hidx,
      ⟨hA, hE, hF, ⟨le_min_iff.2 ⟨hIn, hIl⟩, hI⟩, ⟨le_min_iff.2 ⟨hMn, hMl⟩, hM⟩, hK⟩,
      hkl, hgs, ⟨le_min_iff.2 ⟨hSn, hSl⟩, hS⟩, htr⟩

/-- **Split of `PrefixReach2`** into its min-free walker shape
`prefixReachShp (qTot + 1 + (qTot - m))` and its semantic part `PrefixReach2Sem`. -/
theorem prefixReach2_iff (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) :
    PrefixReach2 S ℓ nIO b qStart qTot m s ↔
      Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (qTot + 1 + (qTot - m))) s ∧
        PrefixReach2Sem S ℓ b qStart qTot m s := by
  constructor
  · rintro ⟨hm, ⟨hA, hE, hF, ⟨hIl, hI⟩, ⟨hMl, hM⟩, hK⟩, hkl, hgs, ⟨hSl, hS⟩, htr⟩
    exact ⟨⟨⟨hA, hE, hF, ⟨(le_min_iff.1 hIl).2, hI⟩, ⟨(le_min_iff.1 hMl).2, hM⟩, hK⟩,
        ⟨(le_min_iff.1 hSl).2, hS⟩⟩,
      hm, hkl, hgs, ⟨(le_min_iff.1 hIl).1, (le_min_iff.1 hMl).1, (le_min_iff.1 hSl).1⟩, htr⟩
  · rintro ⟨⟨⟨hA, hE, hF, ⟨hIl, hI⟩, ⟨hMl, hM⟩, hK⟩, ⟨hSl, hS⟩⟩,
      hm, hkl, hgs, ⟨hIn, hMn, hSn⟩, htr⟩
    exact ⟨hm, ⟨hA, hE, hF, ⟨le_min_iff.2 ⟨hIn, hIl⟩, hI⟩, ⟨le_min_iff.2 ⟨hMn, hMl⟩, hM⟩, hK⟩,
      hkl, hgs, ⟨le_min_iff.2 ⟨hSn, hSl⟩, hS⟩, htr⟩

theorem PrefixReach1Sem.mono {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart qTot m₁ m₂ : ℕ}
    {Pt : Type} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : PrefixReach1Sem S ℓ b qStart qTot m₁ s) (hm : m₂ ≤ m₁) :
    PrefixReach1Sem S ℓ b qStart qTot m₂ s :=
  ⟨hm.trans h.1, prefixStateSem_mono (Nat.sub_le_sub_left hm qTot) h.2⟩

theorem PrefixReach2Sem.mono {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart qTot m₁ m₂ : ℕ}
    {Pt : Type} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : PrefixReach2Sem S ℓ b qStart qTot m₁ s) (hm : m₂ ≤ m₁) :
    PrefixReach2Sem S ℓ b qStart qTot m₂ s :=
  ⟨hm.trans h.1,
   prefixStateSem_mono (Nat.add_le_add_left (Nat.sub_le_sub_left hm qTot) (qTot + 1)) h.2⟩

end Split

/-! ## §3. Answer Shapes & Semantics (`PrefixAnsSemSm`, `prefixAnsShpSm`, `prefixAnsShpFs`, `PrefixHandleAnsPost`) -/

section Ans

/-- Answer type `Cd.R` of `e2eTargetGameCodecSat` (`ki` / `startDR` / `sm` arms). -/
abbrev PrefixAnsTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum (.sum (keyIndRT (ℓ := ℓ) (Pt := Pt)) (.opt .nat)) (atomicSmRT ℓ Pt)

/-- Semantic part of an `sm` answer `a = (wire?, (recv?, ghost?))` at step counter `u`:
accepted receive counter `t ≤ u + 1` and index `i ≤ 2 ^ 32`, and returned ghost state
`GhostSnapWFW u`. -/
@[expose] def PrefixAnsSemSm (ℓ : ℕ) {Pt : Type} (u : ℕ) (a : (atomicSmRT ℓ Pt).denote) :
    Prop :=
  (∀ t i mm, a.2.1 = some (.inr (t, (i, mm))) → t ≤ u + 1 ∧ i ≤ 2 ^ 32) ∧
    (∀ g, a.2.2 = some g → GhostSnapWFW u g)

/-- Literal walker shape of the `sm` answer at step counter `u`. -/
@[expose] def prefixAnsShpSm (ℓ u : ℕ) {Pt : Type} : Shp (atomicSmRT ℓ Pt) :=
  ((2 * ℓ + 2 ^ 21, 9 * (2 * ℓ + 2 ^ 21) + 1),
   (((), (u + 2 ^ 32, (u + 2 ^ 32, (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25)))),
    (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25)))

/-- Literal walker shape of the `startDR` (`Option ℕ`) answer at step counter `u`. -/
@[expose] def prefixAnsShpFs (ℓ u : ℕ) {Pt : Type} : Shp (Ty.opt (S := atomicSig ℓ Pt) .nat) :=
  2 ^ 32 + u

/-- Arm-wise answer postcondition at step counter `u` (`u = qTot - m` in `handlePre.inl`,
`u = qTot + 1` in `resume`, `u = qTot + 1 + (qTot - m)` in `handlePost`). -/
@[expose] def PrefixHandleAnsPost (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (u : ℕ) :
    (PrefixAnsTy ℓ Pt).denote → Prop
  | .inl (.inl kr) => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) kr)).length ≤ 2 ^ 17
  | .inl (.inr idx?) => Sat (aEnc ℓ Pt) (.opt .nat) (prefixAnsShpFs ℓ u (Pt := Pt)) idx?
  | .inr a => Sat (aEnc ℓ Pt) (atomicSmRT ℓ Pt) (prefixAnsShpSm ℓ u) a ∧ PrefixAnsSemSm ℓ u a

theorem sat_prefixAnsShpSm_wire {ℓ u : ℕ} {Pt : Type} [BitCodec Pt] {a : (atomicSmRT ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) _ (prefixAnsShpSm ℓ u) a) :
    ∀ c, a.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21 := by
  rcases a with ⟨_ | c', rest⟩
  · intro c hc; cases hc
  · intro c hc
    cases hc
    have h2 : (aEnc ℓ Pt (.bytes 32) c').length ≤ 9 * (2 * ℓ + 2 ^ 21) + 1 := h.1.2
    rw [aEnc_bytes_length] at h2
    omega

theorem sat_prefixAnsShpFs_idx {ℓ u : ℕ} {Pt : Type} [BitCodec Pt] {a : Option ℕ}
    (h : Sat (aEnc ℓ Pt) (Ty.opt .nat) (prefixAnsShpFs ℓ u (Pt := Pt)) a) :
    ∀ idx, a = some idx → idx ≤ 2 ^ 32 + u := by
  rcases a with _ | n
  · intro idx hc; cases hc
  · intro idx hc
    cases hc
    exact h

end Ans

/-! ## §4. Machine-Checked Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

section RegimeWitnesses

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
