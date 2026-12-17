/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.SpecG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Loop  -- proof-setup: allow-public-import

/-!
# Generic counted loop with a value-carrying, effectful body (`JSpec` level)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompLoop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some obind_congr mem_support_obind
  runIn runIn_sub runIn_out InR)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_time condHolds
  spec_branch spec_jump)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec map_obind obind_map)

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

@[expose] def loopJ {σ : Type} (o lb : Nat) (cnd : RAMCond r)
    (FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))) :
    Nat → σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))
  | 0, s, c => pure (some (s, goto c (o + lb + 2)))
  | k + 1, s, c =>
    if condHolds c cnd then pure (some (s, goto c (o + lb + 2)))
    else obind (FB s (goto c (o + 1))) (fun sc => loopJ o lb cnd FB k sc.1 (goto sc.2 o))

@[expose] def loopT (tB : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => tB k + 2 + loopT tB k

@[expose] def LoopExit {σ : Type} (o lb : Nat) (cnd : RAMCond r)
    (Inv : Nat → σ → RAMCfg r → Prop) (s : σ) (c' : RAMCfg r) : Prop :=
  ∃ k c, Inv k s c ∧ (k = 0 ∨ condHolds c cnd = true) ∧ c' = goto c (o + lb + 2)

theorem condHolds_goto (c : RAMCfg r) (x : Nat) (cnd : RAMCond r) :
    condHolds (goto c x) cnd = condHolds c cnd := by
  cases cnd <;> rfl

private theorem loop_core {σ : Type} {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb : Nat}
    {cnd : RAMCond r} {Inv : Nat → σ → RAMCfg r → Prop} {tB : Nat → Nat}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hjmp : p[o + lb + 1]? = some (.jump o))
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hB : ∀ k s, JSpec (spec := spec) w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => Inv k s' c') (tB k) (FB s)) :
    ∀ K s c, c.pc = o → Inv K s c →
      (∀ T, c.time + loopT tB K ≤ T →
        runIn (spec := spec) w M p o (o + lb + 2) T c =
          Option.map Prod.snd <$> loopJ o lb cnd FB K s c) ∧
      (∀ v c', some (v, c') ∈ support (loopJ o lb cnd FB K s c) →
        c'.pc = o + lb + 2 ∧ c'.time ≤ c.time + loopT tB K ∧ LoopExit o lb cnd Inv v c') := by
  have hBr : ∀ (c : RAMCfg r) (T : Nat), c.pc = o → c.time + 1 ≤ T →
      runIn (spec := spec) w M p o (o + lb + 2) T c =
        runIn w M p o (o + lb + 2) T
          (goto c (if condHolds c cnd then o + lb + 2 else o + 1)) := fun c T hpc hT => by
    have hS := spec_branch (spec := spec) (w := w) (M := M) (p := p) cnd (o + lb + 2) hbr (by omega)
    rw [runIn_sub (spec := spec) w M p (a := o) (b := o + 1) T ⟨le_rfl, by omega⟩ c,
      hS.run c hpc T hT, obind_pure_some]
  have hExit : ∀ (c : RAMCfg r) (T : Nat), c.pc = o → condHolds c cnd = true → c.time + 1 ≤ T →
      runIn (spec := spec) w M p o (o + lb + 2) T c = pure (some (goto c (o + lb + 2))) :=
    fun c T hpc hc hT => by
      rw [hBr c T hpc hT]; simp only [hc, ↓reduceIte]
      rw [runIn_out w M p o (o + lb + 2) T _ (by simp only [InR, goto_pc]; omega)]
  intro K
  induction K with
  | zero =>
    intro s c hpc hI
    refine ⟨fun T hT => by rw [hExit c T hpc (h0 s c hI) hT]; simp [loopJ], fun v c' hv => ?_⟩
    simp only [loopJ, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨rfl, by simp [loopT], 0, c, hI, Or.inl rfl, rfl⟩
  | succ K ih =>
    intro s c hpc hI
    cases hc : condHolds c cnd with
    | true =>
      refine ⟨fun T hT => by
        simp only [loopT] at hT; rw [hExit c T hpc hc (by omega)]; simp [loopJ, hc],
        fun v c' hv => ?_⟩
      simp only [loopJ, hc, support_pure, Set.mem_singleton_iff, Option.some.injEq,
        Prod.mk.injEq, ↓reduceIte] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨rfl, by simp [loopT]; omega, K + 1, c, hI, Or.inr hc, rfl⟩
    | false =>
      have hpre : Inv (K + 1) s (goto c (o + 1)) ∧ condHolds (goto c (o + 1)) cnd = false :=
        ⟨hInvData _ _ c _ rfl hI, by rw [condHolds_goto]; exact hc⟩
      have hL : loopJ o lb cnd FB (K + 1) s c =
          obind (FB s (goto c (o + 1))) (fun sc => loopJ o lb cnd FB K sc.1 (goto sc.2 o)) := by
        simp [loopJ, hc]
      refine ⟨fun T hT => ?_, fun v c' hv => ?_⟩
      · simp only [loopT] at hT
        rw [hBr c T hpc (by omega)]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [hL, map_obind,
          runIn_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + lb) T ⟨by omega, by omega⟩,
          (hB K s).run _ rfl hpre T (by simp only [goto_time]; omega), obind_map]
        refine obind_congr _ (fun sc hsc => ?_)
        obtain ⟨h1, h2, h3⟩ := (hB K s).post _ rfl hpre sc.1 sc.2 hsc
        simp only [goto_time] at h2
        have hJ := spec_jump (spec := spec) (w := w) (M := M) (p := p) (o := o + lb + 1) o hjmp
          (by omega)
        rw [runIn_sub (spec := spec) w M p (a := o + lb + 1) (b := o + lb + 1 + 1) T
          ⟨by omega, by omega⟩ sc.2, hJ.run sc.2 (by omega) T (by omega), obind_pure_some]
        exact (ih sc.1 (goto sc.2 o) rfl (hInvData _ _ sc.2 _ rfl h3)).1 T
          (by simp only [goto_time]; omega)
      · rw [hL] at hv
        obtain ⟨sc, hsc, hv⟩ := mem_support_obind hv
        obtain ⟨_, h2, h3⟩ := (hB K s).post _ rfl hpre sc.1 sc.2 hsc
        obtain ⟨g1, g2, g3⟩ := (ih sc.1 (goto sc.2 o) rfl (hInvData _ _ sc.2 _ rfl h3)).2 v c' hv
        simp only [goto_time] at h2 g2
        exact ⟨g1, by simp only [loopT]; omega, g3⟩

theorem JSpec_loop {σ : Type} {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb K : Nat}
    {cnd : RAMCond r} {Inv : Nat → σ → RAMCfg r → Prop} {s0 : RAMCfg r → σ} {tB : Nat → Nat}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hjmp : p[o + lb + 1]? = some (.jump o))
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hB : ∀ k s, JSpec (spec := spec) w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => Inv k s' c') (tB k) (FB s)) :
    JSpec (spec := spec) w M p o (lb + 2) (fun c => Inv K (s0 c) c)
      (fun _ s' c' => LoopExit o lb cnd Inv s' c') (loopT tB K)
      (fun c => loopJ o lb cnd FB K (s0 c) c) where
  run c hpc hc T hT := (loop_core hbr hjmp hInvData h0 hB K (s0 c) c hpc hc).1 T hT
  post c hpc hc v c' hv := (loop_core hbr hjmp hInvData h0 hB K (s0 c) c hpc hc).2 v c' hv

end Computational.Proofs.WordRAM.Compile.CompLoop
