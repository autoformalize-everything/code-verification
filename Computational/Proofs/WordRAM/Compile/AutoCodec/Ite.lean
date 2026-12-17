/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Composable `iteCode` WP Combinators (`AutoCodec/Ite`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoCodec.Ite

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond)
open RamLib.Run (InR obind_pure_some)
open RamLib.Spec (CodeSpec BlockSpec BlockAt)
open RamLib.Instr (goto condHolds spec_branch)
open Interface (numRegs)
open CodeSizeCompile (SmallF SmallP smallP_append)
open MacroExtDet (DetB det_of)
open AutoCodec.Micro (iteCode DetAt)

section IteStruct
variable {p : RAMProgram numRegs}

theorem iteElseBlk {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o' : Nat}
    (hb : BlockAt p o (iteCode cnd e t o))
    (ho : o + 1 = o' := by first | rfl | (simp; try omega)) : BlockAt p o' e := by
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  simpa only [List.length_singleton, ho] using hb'.right.left

theorem iteThenBlk {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o' : Nat}
    (hb : BlockAt p o (iteCode cnd e t o))
    (ho : o + e.length + 2 = o' := by first | rfl | (simp; try omega)) : BlockAt p o' t := by
  have hb' : BlockAt p o ([RAMInstr.branch cnd (o + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o + (e.length + 2 + t.length))] ++ t))) := hb
  simpa only [List.length_singleton, show o + 1 + e.length + 1 = o' by bound_solve] using hb'.right.right.right

theorem smallP_iteCode {N : Nat} (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat)
    (he : SmallP N e) (ht : SmallP N t) (ho : o + (e.length + 2 + t.length) ≤ N) :
    SmallP N (iteCode cnd e t o) := by
  unfold iteCode; refine ⟨by simp only [SmallF]; bound_solve, smallP_append.mpr ⟨he, ?_, ht⟩⟩
  simp only [SmallF]; bound_solve
end IteStruct

section IteDet
variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem detAt_ite_true {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o o1 L T : Nat}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 (iteCode cnd e t o1)) (hc : condHolds c cnd = true)
    (hT : BlockAt p (o1 + e.length + 2) t →
      DetAt (spec := spec) w M p (o1 + e.length + 2) t.length (goto c (o1 + e.length + 2)) Post (T - 1))
    (ho : o1 = o := by omega) (hL : e.length + 2 + t.length = L := by first | rfl | (simp; try omega))
    (hT1 : 1 ≤ T := by omega) : DetAt (spec := spec) w M p o L c Post T := by
  subst ho; subst hL
  obtain ⟨gT, hgT⟩ := hT (iteThenBlk hb rfl)
  have hb' : BlockAt p o1 ([RAMInstr.branch cnd (o1 + e.length + 2)] ++
      (e ++ ([RAMInstr.jump (o1 + (e.length + 2 + t.length))] ++ t))) := hb
  have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o1) cnd (o1 + e.length + 2)
    hb'.left.singleton (by bound_solve)).mono (Pre' := fun s => s.pc = o1 ∧ s = c)
    (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
  have h1 : BlockSpec (spec := spec) w M p (o1 + e.length + 2) t.length (· = goto c (o1 + e.length + 2))
      (fun _ c' => Post c') (T - 1) (fun s => pure (some (gT s))) :=
    hgT.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
  unfold BlockSpec at h1
  have h2 : CodeSpec (spec := spec) w M p (o1 + e.length + 2) (o1 + (e.length + 2 + t.length))
      (fun s => s.pc = o1 + e.length + 2 ∧ s = goto c (o1 + e.length + 2))
      (fun _ c' => c'.pc = o1 + (e.length + 2 + t.length) ∧ Post c') (T - 1)
      (fun s => pure (some (gT s))) := by
    simpa only [show o1 + e.length + 2 + t.length = o1 + (e.length + 2 + t.length) by bound_solve] using h1
  have hB := CodeSpec.widen (lo := o1) (hi := o1 + (e.length + 2 + t.length)) ⟨by bound_solve, le_rfl⟩ h2
    (fun _ _ _ h => by simp only [InR]; bound_solve)
  have hC := CodeSpec.seq' (lo := o1) (hi := o1 + (e.length + 2 + t.length)) ⟨le_rfl, by bound_solve⟩ hA hB
    (fun s _ ⟨_, hsc⟩ h => by rw [h, hsc, hc]; exact ⟨by simp, rfl⟩)
  refine ⟨fun s => gT (goto s (o1 + e.length + 2)), det_of ?_⟩
  refine (hC.congr_f ?_).mono (fun _ h => h) (fun _ _ _ ⟨_, _, h⟩ => h) (by bound_solve)
  rintro s ⟨_, rfl⟩; simp [hc, obind_pure_some]
end IteDet

end Computational.Proofs.WordRAM.Compile.AutoCodec.Ite
