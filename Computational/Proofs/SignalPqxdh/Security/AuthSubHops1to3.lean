/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthHopInterface -- proof-setup: allow-public-import
public import Computational.Proofs.GameHop.Swap -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.StateSim
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import VCVio.CryptoFoundations.SecExp.Measure
import VCVio.EvalDist.Monad.Basic

public section

open scoped ENNReal
open MeasureTheory
open OracleComp OracleSpec
open SignalPqxdh Proofs.SignalPqxdh.Security

namespace SignalPqxdh.Security

namespace AuthSubHops1to3

export Computational.Proofs.GameHop.Swap (SlotM)

namespace SlotM

export Computational.Proofs.GameHop.Swap.SlotM
  (fill1 fill1_some fill1_none bind_fill1_of_keep getSlot getSlot_run_some getSlot_run_none
   SlotComp)

namespace SlotComp
export Computational.Proofs.GameHop.Swap.SlotM.SlotComp
  (of_eq pure liftComp getSlot bind map)

theorem run_some_eq_map_run' {κ : Type} {samp : ProbComp κ} {α : Type} {mx : SlotM κ α}
    (hx : SlotComp samp mx) (k : κ) :
    mx.run (some k) = ((fun a => (a, some k)) <$> mx.run' (some k)) := by
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  conv_lhs => rw [← bind_pure (mx.run (some k))]
  exact MonadAttach.bind_congr_of_forall_mem_support (mx.run (some k)) fun ⟨a, o⟩ hy => by
    have ho : o = some k := hx.keep k (a, o) hy
    rw [ho]

end SlotComp

variable {κ : Type}

@[simp] theorem run'_liftComp {α : Type} (c : ProbComp α) (o : Option κ) :
    (liftM c : SlotM κ α).run' o = c := by
  simp [StateT.run'_eq, StateT.run_monadLift, monadLift_self]

@[simp] theorem run'_pure {α : Type} (x : α) (o : Option κ) :
    (pure x : SlotM κ α).run' o = pure x := by
  simp [StateT.run'_eq]

theorem run'_bind_of_slotComp_some {samp : ProbComp κ} {α β : Type}
    {mx : SlotM κ α} {mf : α → SlotM κ β}
    (hx : SlotComp samp mx) (k : κ) :
    (mx >>= mf).run' (some k) = (mx.run' (some k) >>= fun a => (mf a).run' (some k)) := by
  rw [StateT.run'_eq, StateT.run_bind, SlotComp.run_some_eq_map_run' hx k]
  simp [StateT.run'_eq, map_eq_bind_pure_comp, bind_assoc]

end SlotM

end AuthSubHops1to3

open AuthSubHops1to3

/-! ## `PrfChainKey` (`G3.6 → G3.7`) cutoff hybrid -/

@[expose] def sendSlotIndex? {S : Setup} : SessionId S → Option Nat
  | .sendOPK u i     => some (sessionSlotIndex (S := S) (.sendOPK u i))
  | .sendNoOPK u i   => some (sessionSlotIndex (S := S) (.sendNoOPK u i))
  | .recvOPK _ _ _   => none
  | .recvNoOPK _ _ _ => none

/-- Whether slot `idx` (`< S.N_send_tot` initiator, `≥ S.N_send_tot` receiver) has fired in `hst`. -/
@[expose] def authSlotFired (S : Setup) (idx : Nat) (hst : AuthHybridStateFixed S) : Bool :=
  if idx < S.N_send_tot then
    hst.toAuthHybridState.base.usedSendSessions.any (fun sid => sendSlotIndex? sid == some idx)
  else
    decide (idx < S.N_send_tot + hst.recvCount)

/-! ## `SlotM` step equivalences -/

theorem AuthSubHops1to3.SlotM.SlotComp.liftComp_bind {κ α β : Type} (samp : ProbComp κ)
    (c : ProbComp α) {f : α → SlotM κ β}
    (hf : ∀ a, SlotM.SlotComp samp (f a)) :
    SlotM.SlotComp samp ((liftM c : SlotM κ α) >>= f) :=
  (SlotM.SlotComp.liftComp samp c).bind hf

@[expose] def SlotFireAtAuth (S : Setup) {κ : Type} (idx : Nat)
    (mx : SlotM κ (AuthResponse × AuthHybridStateFixed S)) : Prop :=
  ∀ y ∈ support (mx.run none), y.2.isSome = true → authSlotFired S idx y.1.2 = true

theorem SlotFireAtAuth.pure {S : Setup} {κ : Type} (idx : Nat)
    (x : AuthResponse × AuthHybridStateFixed S) :
    SlotFireAtAuth S (κ := κ) idx (pure x) := by
  intro y hy hSome
  simp [StateT.run_pure] at hy
  subst hy
  cases hSome

theorem SlotFireAtAuth.liftComp {S : Setup} {κ : Type} (idx : Nat)
    (c : ProbComp (AuthResponse × AuthHybridStateFixed S)) :
    SlotFireAtAuth S (κ := κ) idx (liftM c) := by
  intro y hy hSome
  simp only [StateT.run_monadLift, monadLift_self, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hy
  rcases hy with ⟨_, _, rfl⟩
  cases hSome

theorem SlotFireAtAuth.liftComp_bind {S : Setup} {κ α : Type} (idx : Nat)
    (c : ProbComp α) {f : α → SlotM κ (AuthResponse × AuthHybridStateFixed S)}
    (hf : ∀ a, SlotFireAtAuth S idx (f a)) :
    SlotFireAtAuth S idx ((liftM c : SlotM κ α) >>= f) := by
  intro y hy hSome
  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
    MonadAttach.mem_support_bind] at hy
  rcases hy with ⟨a, _, hy'⟩
  exact hf a y hy' hSome

@[expose] def AuthSlotFiredAt (S : Setup) (idx : Nat)
    (mx : ProbComp (AuthResponse × AuthHybridStateFixed S)) : Prop :=
  ∀ y ∈ support mx, authSlotFired S idx y.2 = true

theorem AuthSlotFiredAt.pure {S : Setup} {idx : Nat} {x : AuthResponse × AuthHybridStateFixed S}
    (h : authSlotFired S idx x.2 = true) :
    AuthSlotFiredAt S idx (pure x) := by
  intro y hy
  simp only [support_pure, Set.mem_singleton_iff] at hy
  subst hy
  exact h

theorem AuthSlotFiredAt.bind {S : Setup} {α : Type} {idx : Nat}
    (mx : ProbComp α) {f : α → ProbComp (AuthResponse × AuthHybridStateFixed S)}
    (hf : ∀ a, AuthSlotFiredAt S idx (f a)) :
    AuthSlotFiredAt S idx (mx >>= f) := by
  intro y hy
  simp only [MonadAttach.mem_support_bind] at hy
  rcases hy with ⟨a, _, hy'⟩
  exact hf a y hy'

@[expose] def finalizeAuthFixed {S : Setup} (P : Primitives) (secb b' : Bool)
    (finalSt : AuthHybridState S) : ProbComp Bool := do
  let allChallengedClean := finalSt.base.sessions.all (fun s =>
    !s.challenged || authInitCorruptionClause P true finalSt.base.principals s)
  if hasEcPkCollisionAuth P finalSt ||
     hasBadSigAuth finalSt ||
     hasKemPkCollisionAuth finalSt ||
     hasBadKemShCrAuth P finalSt then
    $ᵗ Bool
  else if finalSt.base.hasWonAuth then
    return true
  else if !allChallengedClean then
    $ᵗ Bool
  else
    return (b' == secb)

/-! ## Cutoff boundary helpers -/

@[expose] def eraseIdealCk1_0 {S : Setup} (s : IdealAuthSession S) : IdealAuthSession S :=
  { s with ck1_0 := [] }

@[expose] def eraseAuthCk1_0 {S : Setup} (hst : AuthHybridState S) : AuthHybridState S :=
  { hst with idealSessions := hst.idealSessions.map eraseIdealCk1_0 }

@[expose] def eraseAuthFixedCk1_0 {S : Setup} (hst : AuthHybridStateFixed S) : AuthHybridStateFixed S :=
  { toAuthHybridState := eraseAuthCk1_0 hst.toAuthHybridState
    recvCount := hst.recvCount }

@[simp] theorem eraseAuthCk1_0_base {S : Setup} (hst : AuthHybridState S) :
    (eraseAuthCk1_0 hst).base = hst.base := rfl

@[simp] theorem eraseAuthCk1_0_initKemRecs {S : Setup} (hst : AuthHybridState S) :
    (eraseAuthCk1_0 hst).initKemRecs = hst.initKemRecs := rfl

@[simp] theorem eraseAuthCk1_0_recvKemRecs {S : Setup} (hst : AuthHybridState S) :
    (eraseAuthCk1_0 hst).recvKemRecs = hst.recvKemRecs := rfl

@[simp] theorem eraseAuthCk1_0_empty (S : Setup) (secb : Bool) :
    eraseAuthCk1_0 (AuthHybridState.empty S secb) = AuthHybridState.empty S secb := rfl

@[simp] theorem eraseAuthFixedCk1_0_empty (S : Setup) (secb : Bool) :
    eraseAuthFixedCk1_0 (AuthHybridStateFixed.empty S secb) =
      AuthHybridStateFixed.empty S secb := rfl

@[simp] theorem finalizeAuthFixed_eraseAuthCk1_0 {S : Setup} (P : Primitives) (secb b' : Bool)
    (hst : AuthHybridState S) :
    finalizeAuthFixed P secb b' (eraseAuthCk1_0 hst) = finalizeAuthFixed P secb b' hst := rfl

@[simp] theorem matchIdealAuthHandshake_eraseIdealCk1_0 {S : Setup} (P : Primitives)
    (ikBPk spkBPk : Bytes) (opkPk? : Option Bytes) (pqspkBPk : Bytes)
    (hdr : HandshakeHdr) (s : IdealAuthSession S) :
    matchIdealAuthHandshake P ikBPk spkBPk opkPk? pqspkBPk hdr (eraseIdealCk1_0 s) =
      matchIdealAuthHandshake P ikBPk spkBPk opkPk? pqspkBPk hdr s := rfl

end SignalPqxdh.Security
