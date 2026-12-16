/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.FSAEAD.HybridWith
public import Computational.Proofs.CryptoGames.FSAEAD.Lazy
public import Computational.Proofs.CryptoGames.FSAEAD.HybridWithProofDefs
public import Computational.Proofs.CryptoGames.FSAEAD.HybridProofDefs
import ProofLib.Solvers

/-!
# Lazy Sampling of the Hybrid Slot

**Checked by Lean.**

Defines the slot-filling kernels `matFill` (resolving an unknown slot to a PRG challenge) and
`seedFill` (resolving an unknown slot at or past the frontier to a uniform chain key), and proves
that all hybrid game oracles commute with them.
-/

public section

open OracleComp OracleSpec CryptoGames.Lazy

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CryptoGames.FSAEAD.Thm5

variable {CK MK AD M C : Type}

local notation "St" => HSt CK MK AD M C
local notation "HS" => HState CK MK AD M C
local notation "SP" => StateT (HSt CK MK AD M C) ProbComp
local notation "NoSp" => (none : Option (SpecialOps AD M C ProbComp))

local syntax "fill_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| fill_simp) =>
      `(tactic| simp only [fillSt, fillOut, map_eq_bind_pure_comp, bind_assoc,
        Function.comp_apply, pure_bind])
  | `(tactic| fill_simp [$xs,*]) =>
      `(tactic| simp only [fillSt, fillOut, map_eq_bind_pure_comp, bind_assoc,
        Function.comp_apply, pure_bind, $xs,*])

/-- Resolves an `.unknown` slot to a PRG challenge at `max pos h.keys.length`. -/
@[expose] def matFill (pos : ℕ) (D : ℕ → ProbComp (CK × MK)) (h : HState CK MK AD M C) :
    Slot CK MK → ProbComp (Slot CK MK)
  | .unknown => Slot.mat (max pos h.keys.length) <$> D (max pos h.keys.length)
  | sl => pure sl

/-- Resolves an `.unknown` slot to a uniform chain key once `j ≤ h.keys.length`. -/
@[expose] def seedFill [SampleableType CK] (j : ℕ) (h : HState CK MK AD M C) :
    Slot CK MK → ProbComp (Slot CK MK)
  | .unknown => if j ≤ h.keys.length then Slot.seed <$> ($ᵗ CK) else pure .unknown
  | sl => pure sl

section Prims

variable {fill : HState CK MK AD M C → Slot CK MK → ProbComp (Slot CK MK)}

private theorem idem_bind (hI : Idem fill) {β : Type} (h : HS) (sl : Slot CK MK)
    (k : Slot CK MK → ProbComp β) :
    DEq (fill h sl >>= fun x => fill h x >>= k) (fill h sl >>= k) := by
  simpa only [bind_assoc] using DEq.bind_left (hI h sl) k

@[simp] theorem getH_run : (getH : SP HS).run = fun s => pure (s.1, s) :=
  funext fun _ => by simp [getH, onH]

@[simp] theorem modifyH_run (f : HS → HS) :
    (modifyH f : SP Unit).run = fun s => pure ((), (f s.1, s.2)) :=
  funext fun _ => by simp [modifyH, onH]

@[simp] theorem sampleH_run {α : Type} (p : ProbComp α) :
    (sampleH p : SP α).run = fun s => (fun a => (a, s)) <$> p :=
  funext fun _ => by simp [sampleH]

private theorem comm_pure {α : Type} (x : SP α) (h : HS) (sl : Slot CK MK)
    (hf : fill h sl = pure sl) :
    DEq (fillSt fill (h, sl) >>= x.run >>= fillOut fill) (x.run (h, sl) >>= fillOut fill) := by
  simp only [fillSt, hf, map_pure, pure_bind]; exact DEq.refl _

private theorem comm_of_unknown {α : Type} {x : SP α}
    (hs : ∀ h w, fill h (.seed w) = pure (.seed w))
    (hm : ∀ h p mt, fill h (.mat p mt) = pure (.mat p mt))
    (hu : ∀ h, DEq (fillSt fill (h, .unknown) >>= x.run >>= fillOut fill)
      (x.run (h, .unknown) >>= fillOut fill)) : Comm fill x := fun ⟨h, sl⟩ => by
  cases sl with
  | seed w => exact comm_pure x h _ (hs h w)
  | mat p mt => exact comm_pure x h _ (hm h p mt)
  | unknown => exact hu h

private theorem rc_self_of_comm {α : Type} {x : SP α}
    (hc : Comm fill x) (hr : ∀ s, DEq (fillSt fill s >>= x.run) (x.run s >>= fillOut fill)) :
    RC fill x x :=
  ⟨fun s => (hr s).trans (hc s).symm, hc⟩

theorem rc_getH (hI : Idem fill) : RC fill (getH : SP HS) getH :=
  rc_self_of_comm
    (fun ⟨h, sl⟩ => by fill_simp [getH_run]; exact idem_bind hI h sl _)
    (fun ⟨h, sl⟩ => by fill_simp [getH_run]; exact DEq.refl _)

theorem rc_modifyH (hI : Idem fill)
    (hK : ∀ h h' : HState CK MK AD M C, h.keys.length = h'.keys.length → fill h = fill h')
    (f : HState CK MK AD M C → HState CK MK AD M C)
    (hf : ∀ h, (f h).keys.length = h.keys.length) :
    RC fill (modifyH f : SP Unit) (modifyH f) :=
  rc_self_of_comm
    (fun ⟨h, sl⟩ => by fill_simp [modifyH_run, hK (f h) h (hf h)]; exact idem_bind hI h sl _)
    (fun ⟨h, sl⟩ => by fill_simp [modifyH_run, hK (f h) h (hf h)]; exact DEq.refl _)

theorem rc_sampleH (hI : Idem fill) {α : Type} (p : ProbComp α) :
    RC fill (sampleH p : SP α) (sampleH p) := by
  refine ⟨fun ⟨h, sl⟩ => ?_, fun ⟨h, sl⟩ => ?_⟩
  · fill_simp [sampleH_run]
    exact ((DEq.bind_right _ fun _ => DEq.swap _ _ _).trans (idem_bind hI h sl _)).symm
  · fill_simp [sampleH_run]
    exact (DEq.swap _ _ _).trans (DEq.bind_right _ fun _ => idem_bind hI h sl _)

private theorem comm_getH (hI : Idem fill) : Comm fill (getH : SP HS) := (rc_getH hI).2

private theorem comm_modifyH (hI : Idem fill)
    (hK : ∀ h h' : HS, h.keys.length = h'.keys.length → fill h = fill h')
    (f : HS → HS) (hf : ∀ h, (f h).keys.length = h.keys.length) :
    Comm fill (modifyH f : SP Unit) := (rc_modifyH hI hK f hf).2

private theorem comm_sampleH (hI : Idem fill) {α : Type} (p : ProbComp α) :
    Comm fill (sampleH p : SP α) := (rc_sampleH hI p).2

end Prims

/-! ## Slot fills -/

section Fills

variable (G : ℕ → PRGScheme CK (CK × MK))

theorem matFill_idem (pos : ℕ) (D : ℕ → ProbComp (CK × MK)) :
    Idem (matFill (AD := AD) (M := M) (C := C) pos D) := fun _ sl => by
  cases sl <;> fill_simp [matFill] <;> exact DEq.refl _

theorem matFill_keys (pos : ℕ) (D : ℕ → ProbComp (CK × MK)) (h h' : HState CK MK AD M C)
    (e : h.keys.length = h'.keys.length) : matFill pos D h = matFill pos D h' :=
  funext fun sl => by cases sl <;> simp only [matFill, e]

theorem seedFill_idem [SampleableType CK] (j : ℕ) :
    Idem (seedFill (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) j) := fun h sl => by
  cases sl with
  | unknown =>
    by_cases hj : j ≤ h.keys.length <;>
      fill_simp [seedFill, hj, ite_true, ite_false] <;> exact DEq.refl _
  | _ => simp only [seedFill, pure_bind]; exact DEq.refl _

section GenStep

variable [SampleableType MK] (P : Params) (D : ℕ → ProbComp (CK × MK)) (h : HState CK MK AD M C)

theorem genStep_run_seed (w : CK) :
    (genStep G P D : SP Unit).run (h, .seed w) =
      pure ((), ({ h with keys := h.keys ++ [((G h.keys.length).gen w).2] },
        .seed ((G h.keys.length).gen w).1)) := rfl

theorem genStep_run_mat_lt (pos : ℕ) (mt : CK × MK) (hlt : h.keys.length < pos) :
    (genStep G P D : SP Unit).run (h, .mat pos mt) =
      ($ᵗ MK) >>= fun K => pure ((), ({ h with keys := h.keys ++ [K] }, .mat pos mt)) := by
  simp only [genStep, StateT.run_mk, hlt, ite_true]; rfl

theorem genStep_run_mat_ge (pos : ℕ) (mt : CK × MK) (hge : ¬ h.keys.length < pos) :
    (genStep G P D : SP Unit).run (h, .mat pos mt) =
      pure ((), ({ h with keys := h.keys ++ [mt.2] }, .seed mt.1)) := by
  simp only [genStep, StateT.run_mk, hge, ite_false]

theorem genStep_run_unknown_lt (hlt : h.keys.length < P.j) :
    (genStep G P D : SP Unit).run (h, .unknown) =
      ($ᵗ MK) >>= fun K => pure ((), ({ h with keys := h.keys ++ [K] }, .unknown)) := by
  simp only [genStep, StateT.run_mk, hlt, ite_true]; rfl

theorem genStep_run_unknown_ge (hge : ¬ h.keys.length < P.j) :
    (genStep G P D : SP Unit).run (h, .unknown) =
      D h.keys.length >>= fun mt => pure ((), ({ h with keys := h.keys ++ [mt.2] }, .seed mt.1)) := by
  simp only [genStep, StateT.run_mk, hge, ite_false]; rfl

end GenStep

section Reveal

variable [SampleableType CK] (h : HState CK MK AD M C)

theorem reveal_run_seed (w : CK) : (reveal : SP CK).run (h, .seed w) = pure (w, (h, .seed w)) := rfl

theorem reveal_run_mat (pos : ℕ) (mt : CK × MK) :
    (reveal : SP CK).run (h, .mat pos mt) = ($ᵗ CK) >>= fun u => pure (u, (h, .seed u)) := rfl

private theorem reveal_run_unknown :
    (reveal : SP CK).run (h, .unknown) = ($ᵗ CK) >>= fun u => pure (u, (h, .seed u)) := rfl

end Reveal

section CommSlot

variable [SampleableType MK] [SampleableType CK] (G : ℕ → PRGScheme CK (CK × MK))

theorem comm_genStep_mat (P : Params) (D : ℕ → ProbComp (CK × MK)) :
    Comm (matFill (AD := AD) (M := M) (C := C) P.j D) (genStep G P D : SP Unit) :=
  comm_of_unknown (fun _ _ => rfl) (fun _ _ _ => rfl) fun h => by
    by_cases hlt : h.keys.length < P.j
    · have h1 : max P.j h.keys.length = P.j := max_eq_left hlt.le
      have h2 : ∀ K : MK, max P.j (h.keys ++ [K]).length = P.j := fun _ =>
        max_eq_left (by simp only [List.length_append, List.length_singleton]; bound_solve)
      fill_simp [matFill, h1, h2, genStep_run_unknown_lt _ _ _ _ hlt,
        genStep_run_mat_lt _ _ _ _ _ _ hlt]
      exact DEq.swap _ _ _
    · have h1 : max P.j h.keys.length = h.keys.length := max_eq_right (by bound_solve)
      fill_simp [matFill, h1, genStep_run_unknown_ge _ _ _ _ hlt,
        genStep_run_mat_ge _ _ _ _ _ _ (lt_irrefl _)]
      exact DEq.refl _

theorem comm_reveal_mat (pos : ℕ) (D : ℕ → ProbComp (CK × MK)) :
    Comm (matFill (AD := AD) (M := M) (C := C) pos D) (reveal : SP CK) :=
  comm_of_unknown (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => by
    fill_simp [matFill, reveal_run_unknown, reveal_run_mat]
    exact DEq.bind_const _ _

theorem comm_genStep_seed (P : Params) (j : ℕ) (hj : P.j ≤ j) :
    Comm (seedFill (MK := MK) (AD := AD) (M := M) (C := C) j) (genStep G P (DG G) : SP Unit) :=
  comm_of_unknown (fun _ _ => rfl) (fun _ _ _ => rfl) fun h => by
    by_cases hg : j ≤ h.keys.length
    · have hlt : ¬ h.keys.length < P.j := by bound_solve
      fill_simp [seedFill, hg, ite_true, genStep_run_unknown_ge _ _ _ _ hlt, genStep_run_seed, DG]
      exact DEq.refl _
    · exact comm_pure _ _ _ (by simp [seedFill, hg])

theorem comm_reveal_seed (j : ℕ) :
    Comm (seedFill (MK := MK) (AD := AD) (M := M) (C := C) j) (reveal : SP CK) :=
  comm_of_unknown (fun _ _ => rfl) (fun _ _ _ => rfl) fun h => by
    by_cases hg : j ≤ h.keys.length
    · fill_simp [seedFill, hg, ite_true, reveal_run_unknown, reveal_run_seed]
      exact DEq.refl _
    · exact comm_pure _ _ _ (by simp [seedFill, hg])

end CommSlot

end Fills

/-! ## Oracle commutativity & hybrid run equivalence -/

local macro "comm_auto" hI:term "," hK:term "," e1:term "," e2:term : tactic =>
  `(tactic| repeat' (first
    | (with_reducible refine Comm.bind ?_ fun _ => ?_)
    | (with_reducible exact Comm.pure $hI _)
    | (with_reducible exact comm_getH $hI)
    | (with_reducible exact comm_modifyH $hI $hK _ (fun _ => rfl))
    | (with_reducible exact comm_sampleH $hI _)
    | (with_reducible exact $e1)
    | (with_reducible exact $e2)
    | contradiction
    | split))

section OracleAndRun

variable [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  (ideal : ℕ × AD → ProbComp C)
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)

section CommOracles

variable (P : Params) (D : ℕ → ProbComp (CK × MK))
  {fill : HState CK MK AD M C → Slot CK MK → ProbComp (Slot CK MK)} (hI : Idem fill)
  (hK : ∀ h h' : HState CK MK AD M C, h.keys.length = h'.keys.length → fill h = fill h')
  (hGen : Comm fill (genStep G P D : StateT (HSt CK MK AD M C) ProbComp Unit))
  (hRev : Comm fill (reveal : StateT (HSt CK MK AD M C) ProbComp CK))
include hI hK hGen hRev

private theorem comm_genUpTo (i : ℕ) : Comm fill (genUpTo G P D i : SP Unit) := by
  refine Comm.bind (comm_getH hI) fun st => ?_
  generalize i - st.keys.length = n
  induction n with
  | zero => exact Comm.pure hI _
  | succ _ ih => exact Comm.bind hGen fun _ => ih

private theorem comm_receiveH (hint : Option M) (a : AD) (c : ℕ × C) :
    Comm fill (receiveH ae G maxSkip P D NoSp hint a c) := by
  have hDec : ∀ h i a e, Comm fill (decIdx ae P NoSp h i a e) := fun _ _ _ _ => by
    unfold decIdx; comm_auto hI, hK, hGen, hRev
  obtain ⟨_, _⟩ := c; unfold receiveH
  comm_auto hI, hK, (comm_genUpTo G P D hI hK hGen hRev _), (hDec _ _ _ _)

/-- Every hybrid oracle query (without special operations) commutes with `fill`. -/
theorem comm_impl (t : (unifSpec + spec (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M
    (ℕ × C)).Domain) :
    Comm fill (implWith ideal ae G maxSkip P D NoSp t) := by
  have hUp := comm_genUpTo G P D hI hK hGen hRev
  have hEnc : ∀ i a m, Comm fill (encIdxWith ideal ae P NoSp i a m) := fun _ _ _ => by
    unfold encIdxWith; comm_auto hI, hK, hGen, hRev
  have hSk : Comm fill (senderKey G : SP CK) := by
    unfold senderKey; comm_auto hI, hK, hGen, hRev
  have hRv := comm_receiveH ae G maxSkip P D hI hK hGen hRev
  rcases t with n | (((((q | q) | u) | u) | q) | q)
  · exact comm_sampleH hI _
  all_goals
    dsimp only [implWith, oraclesWith, HAdd.hAdd, Add.add, QueryImpl.add,
      transmitHWith, challengeHWith, corruptSenderH, corruptReceiverH, deliverH, injectH]
    comm_auto hI, hK, (hUp _), (hEnc _ _ _)
  all_goals first | exact hSk | exact hRv _ _ _

end CommOracles

/-- Filling the initial slot preserves the hybrid output distribution. -/
theorem hOut_fill (A : RatchetAdversary CK MK AD M C) (P : Params) (D : ℕ → ProbComp (CK × MK))
    {fill : HState CK MK AD M C → Slot CK MK → ProbComp (Slot CK MK)} (hI : Idem fill)
    (hK : ∀ h h' : HState CK MK AD M C, h.keys.length = h'.keys.length → fill h = fill h')
    (hGen : Comm fill (genStep G P D : StateT (HSt CK MK AD M C) ProbComp Unit))
    (hRev : Comm fill (reveal : StateT (HSt CK MK AD M C) ProbComp CK)) (s : HSt CK MK AD M C) :
    DEq (hOut P.la <$> (fillSt fill s >>=
        (simulateQ (implWith ideal ae G maxSkip P D NoSp) A).run))
      (hOut P.la <$> (simulateQ (implWith ideal ae G maxSkip P D none) A).run s) := by
  have hc := Comm.simulateQ hI (comm_impl ideal ae G maxSkip P D hI hK hGen hRev) A s
  let F := fun (a : Bool) (h : HS) => if P.la then h.lf else (h.b == a || h.win)
  exact (map_fillOut (fill := fill) F _).symm.trans
    ((DEq.map hc _).trans (map_fillOut (fill := fill) F _))

section L2

variable (k : ℕ) (la : Bool)

@[simp] theorem hp_la (a t : ℕ) : (hp a t la).la = la := rfl

theorem kind_hp (a b t : ℕ) (st : HState CK MK AD M C) (i : ℕ) :
    kind (hp a t la) NoSp st i = kind (hp b t la) NoSp st i := by
  simp [kind, hp]

variable (hI : Idem (seedFill (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) (k + 1)))
  (hK : ∀ h h' : HState CK MK AD M C, h.keys.length = h'.keys.length →
    seedFill (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) (k + 1) h =
      seedFill (k + 1) h')
include hI hK

theorem rc_senderKey_L2 : RC (seedFill (k + 1)) (senderKey G : SP CK) (senderKey G) := by
  have hRev : RC (seedFill (k + 1)) (reveal : SP CK) reveal := by
    refine ⟨fun ⟨h, sl⟩ => ?_, comm_reveal_seed (k + 1)⟩
    cases sl with
    | seed _ | mat _ _ =>
      fill_simp [seedFill, reveal_run_seed, reveal_run_mat, map_pure]; exact DEq.refl _
    | unknown =>
      by_cases hg : k + 1 ≤ h.keys.length <;>
        fill_simp [seedFill, hg, ite_true, ite_false, reveal_run_seed, reveal_run_unknown,
          map_pure] <;> exact DEq.refl _
  unfold senderKey
  refine RC.bind (rc_getH hI) fun _ => ?_
  split
  · exact RC.pure hI _
  · exact hRev

end L2

end OracleAndRun

end CryptoGames.FSAEAD.Thm5
