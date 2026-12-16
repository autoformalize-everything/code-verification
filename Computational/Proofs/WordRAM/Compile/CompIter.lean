/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompLoop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Comp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-!
# DSL → word-RAM compiler: the `iter` template (`CompOKG_iter`, `genC_iter`) and shared loop helpers
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompIter

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond RAMBinOp RAMData Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface iterM)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_congr)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline exprFitsW ValFitsW wireSpec wireEval AnsPred guardRun wireEvalA gsupp ansGuard)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append execs_append
  loadSlot storeSlot constR Repr_transfer)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid disc_repr
  straight_det seq_det FinPost FinPost.discipline)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits copyFin copyFin_spec
  copyFin_length r2 r3 r4 constFin)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKG CompOKGAt map_fst_obind guardRun_obind
  guardRun_pure obind_pure_comp)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (JSpec_pre)
open Computational.Proofs.WordRAM.Compile.CompLoop (loopJ loopT LoopExit JSpec_loop condHolds_goto)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC)

section Alg

theorem iterM_succ' {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (f : α → m α) :
    ∀ (j : Nat) (x : α), iterM f (j + 1) x = iterM f j x >>= f
  | 0, x => by simp [iterM]
  | j + 1, x => by rw [iterM, iterM, bind_assoc]; exact bind_congr fun y => iterM_succ' f j y

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem gsupp_bind' (A : AnsPred I) {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {f : α → OracleComp (unifSpec + wireSpec I) β} {x : α} {y : β} (hx : x ∈ gsupp I A oa)
    (hy : y ∈ gsupp I A (f x)) : y ∈ gsupp I A (oa >>= f) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM] at hx hy ⊢
  exact (mem_support_bind_iff _ _ _).2 ⟨some x, hx, hy⟩

theorem gsupp_iterM_succ (A : AnsPred I) {α : Type} (f : α → OracleComp (unifSpec + wireSpec I) α)
    {j : Nat} {x a b : α} (ha : a ∈ gsupp I A (iterM f j x)) (hb : b ∈ gsupp I A (f a)) :
    b ∈ gsupp I A (iterM f (j + 1) x) := by rw [iterM_succ']; exact gsupp_bind' A ha hb

private theorem guard_iterM_succ (A : AnsPred I) {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) α) (k : Nat) (s : α) :
    (simulateQ (ansGuard I A) (iterM f (k + 1) s)).run =
      obind (simulateQ (ansGuard I A) (f s)).run
        (fun a => (simulateQ (ansGuard I A) (iterM f k a)).run) := by
  simp only [iterM, simulateQ_bind, OptionT.run_bind, Option.elimM, obind]
  exact bind_congr fun o => by rcases o with _ | a <;> rfl

end Alg

section LoopN

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- Fuel-only loop model (`k` rounds of `FB` + back jump, then exit branch). -/
@[expose] def loopN {σ : Type} (o lb : Nat)
    (FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))) :
    Nat → σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))
  | 0, s, c => pure (some (s, goto c (o + lb + 2)))
  | k + 1, s, c => obind (FB s (goto c (o + 1))) (fun sc => loopN o lb FB k sc.1 (goto sc.2 o))

private theorem loopJ_eq_loopN {σ : Type} {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb : Nat}
    {cnd : RAMCond r} {Inv : Nat → σ → RAMCfg r → Prop} {tB : Nat → Nat}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (hcnd : ∀ k s c, Inv (k + 1) s c → condHolds c cnd = false)
    (hB : ∀ k s, JSpec (spec := spec) w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => Inv k s' c') (tB k) (FB s)) :
    ∀ K s c, Inv K s c → loopJ o lb cnd FB K s c = loopN o lb FB K s c
  | 0, _, _, _ => rfl
  | K + 1, s, c, hI => by
    have hc := hcnd K s c hI
    simp only [loopJ, loopN, hc, Bool.false_eq_true, ↓reduceIte]
    refine obind_congr _ fun sc hsc => ?_
    have hpre : Inv (K + 1) s (goto c (o + 1)) ∧ condHolds (goto c (o + 1)) cnd = false :=
      ⟨hInvData _ _ c _ rfl hI, by rw [condHolds_goto]; exact hc⟩
    exact loopJ_eq_loopN hInvData hcnd hB K sc.1 (goto sc.2 o)
      (hInvData _ _ sc.2 _ rfl ((hB K s).post _ rfl hpre sc.1 sc.2 hsc).2.2)

/-- `JSpec_loop` with the fuel-only model. -/
theorem JSpec_loopN {σ : Type} {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb K : Nat}
    {cnd : RAMCond r} {Inv : Nat → σ → RAMCfg r → Prop} {s0 : RAMCfg r → σ} {tB : Nat → Nat}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hjmp : p[o + lb + 1]? = some (.jump o))
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hcnd : ∀ k s c, Inv (k + 1) s c → condHolds c cnd = false)
    (hB : ∀ k s, JSpec (spec := spec) w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => Inv k s' c') (tB k) (FB s)) :
    JSpec (spec := spec) w M p o (lb + 2) (fun c => Inv K (s0 c) c)
      (fun _ s' c' => LoopExit o lb cnd Inv s' c') (loopT tB K)
      (fun c => loopN o lb FB K (s0 c) c) :=
  (JSpec_loop (s0 := s0) hbr hjmp hInvData h0 hB).congr_F
    (fun c _ hc => loopJ_eq_loopN hInvData hcnd hB K (s0 c) c hc)

theorem loopT_const (a : Nat) : ∀ K, loopT (fun _ => a) K = 1 + K * (a + 2)
  | 0 => by simp [loopT]
  | K + 1 => by rw [loopT, loopT_const a K, Nat.succ_mul]; omega

end LoopN

section SharedHelpers

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

/-- A window run is not disturbed by writes strictly inside `[fp + dst, fp + dst + room)`. -/
theorem mid_frame {dst room s : Nat} {c₀ c c' : RAMCfg numRegs} (h : Mid dst room s c₀ c)
    (hfp : c'.data.regs regFp = c.data.regs regFp) (hhp : c'.data.regs regHp = c.data.regs regHp)
    (hm : ∀ a, a < c.data.regs regFp + dst ∨ c.data.regs regFp + dst + room ≤ a →
      c'.data.mem a = c.data.mem a) : Mid dst room s c₀ c' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨hfp.trans h1, by omega, by omega, fun a ha hw => by rw [hm a (by rw [h1]; exact hw), h4 a ha hw]⟩

/-- A window run is not disturbed by a write to slot `j` inside the window. -/
theorem mid_upd {dst room s j v : Nat} {c₀ c c' : RAMCfg numRegs} (h : Mid dst room s c₀ c)
    (hj1 : dst ≤ j) (hj2 : j < dst + room)
    (hfp : c'.data.regs regFp = c.data.regs regFp) (hhp : c'.data.regs regHp = c.data.regs regHp)
    (hm : c'.data.mem = Function.update c.data.mem (c.data.regs regFp + j) v) :
    Mid dst room s c₀ c' :=
  mid_frame h hfp hhp fun a hw => by rw [hm, Function.update_of_ne (by omega)]

/-- `FinPost.mid` for a finisher writing a slot `dst'` inside the window. -/
theorem finPost_mid_in {t : Ty S} {hb dst room s k dst' : Nat} {c₀ c c' : RAMCfg numRegs}
    {v : t.denote} (h : Mid dst room s c₀ c) (h1 : dst ≤ dst') (h2 : dst' < dst + room)
    (hf : FinPost w enc t hb dst' k v c c') : Mid dst room (s + k) c₀ c' := by
  obtain ⟨g1, g2, g3, g4⟩ := h; obtain ⟨f1, f2, f3, f4, -⟩ := hf
  exact ⟨f1.trans g1, by omega, by omega,
    fun a ha hw => by rw [f4 a (by omega) (by rw [g1]; omega), g4 a ha hw]⟩

theorem mul_sub_succ (n k X : Nat) (hk : k + 1 ≤ n) : (n - (k + 1)) * X + X = (n - k) * X := by
  rw [show n - k = n - (k + 1) + 1 by omega, Nat.add_one_mul]

theorem mul_sub_le (n k X : Nat) : (n - k) * X ≤ n * X := Nat.mul_le_mul_right _ (by omega)

/-- Extend `FramePre` across a `Mid` run with one new variable slot `slot < dst'`. -/
theorem framePre_push1 {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} {offs : Slots}
    {hb dst room s dst' room' head T slot : Nat} {v : t.denote} {c₀ c : RAMCfg numRegs}
    (hP : FramePre w enc ρ offs hb dst room T c₀) (hm : Mid dst room s c₀ c)
    (hd : dst ≤ dst') (hrm : dst' + room' ≤ dst + room) (hT : s + head ≤ T)
    (hsl : slot < dst')
    (hr : Repr w enc hb (c.data.regs regHp) c.data.mem t v (c.data.mem (c.data.regs regFp + slot)))
    (hv : ValFitsW w enc t v) :
    FramePre w enc (.cons v ρ) (slot :: offs) hb dst' room' head c := by
  have hP' := FramePre.mono_head
    (pre_of_mid (dst' := dst') (room' := room') hP hm (by omega) hd hrm) (by omega : head ≤ T - s)
  obtain ⟨-, ho, -⟩ := hP; obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ := hP'
  exact ⟨⟨hr, hF1⟩, fun o' ho' => by
    rcases List.mem_cons.mp ho' with rfl | ho'; · exact hsl
    · have := ho o' ho'; omega, hb1, hw1, hbh1, hfit1, ⟨hv, henv1⟩⟩

/-- Extend `FramePre` across a `Mid` run with two new variable slots `s1, s2 < dst'`. -/
theorem framePre_push2 {Γ : List (Ty S)} {t u : Ty S} {ρ : Env Γ} {offs : Slots}
    {hb dst room s dst' room' head T s1 s2 : Nat} {x : t.denote} {y : u.denote}
    {c₀ c : RAMCfg numRegs} (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hm : Mid dst room s c₀ c) (hd : dst ≤ dst') (hrm : dst' + room' ≤ dst + room)
    (hT : s + head ≤ T) (hs1 : s1 < dst') (hs2 : s2 < dst')
    (hr1 : Repr w enc hb (c.data.regs regHp) c.data.mem t x (c.data.mem (c.data.regs regFp + s1)))
    (hr2 : Repr w enc hb (c.data.regs regHp) c.data.mem u y (c.data.mem (c.data.regs regFp + s2)))
    (hvx : ValFitsW w enc t x) (hvy : ValFitsW w enc u y) :
    FramePre w enc (.cons x (.cons y ρ)) (s1 :: s2 :: offs) hb dst' room' head c := by
  have hP' := FramePre.mono_head
    (pre_of_mid (dst' := dst') (room' := room') hP hm (by omega) hd hrm) (by omega : head ≤ T - s)
  obtain ⟨-, ho, -⟩ := hP; obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ := hP'
  exact ⟨⟨hr1, ⟨hr2, hF1⟩⟩, fun o' ho' => by
    rcases List.mem_cons.mp ho' with rfl | ho'; · exact hs1
    · rcases List.mem_cons.mp ho' with rfl | ho'; · exact hs2
      · have := ho o' ho'; omega, hb1, hw1, hbh1, hfit1, ⟨hvx, ⟨hvy, henv1⟩⟩⟩

/-- Shared `copyFin (dst + k) dst` exit closure from `Mid` + `Repr`. -/
theorem copyFin_exit {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} {offs : Slots}
    {hb dst room s T k : Nat} {v : t.denote} {c₀ c : RAMCfg numRegs}
    (hk : k < room) (hT : s + 6 ≤ T) (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hm : Mid dst room s c₀ c)
    (hr : Repr w enc hb (c.data.regs regHp) c.data.mem t v (c.data.mem (c.data.regs regFp + (dst + k)))) :
    SafeAll w (copyFin (dst + k) dst) c ∧
      FrameDiscipline w enc t hb dst room T c₀ v (execs (copyFin (dst + k) dst) c) := by
  obtain ⟨hf, -, -, hw1, -⟩ := pre_fits (pre_of_mid hP hm (by omega) le_rfl le_rfl)
  have hC := copyFin_spec (enc := enc) (dst + k) hb dst v c (hf k hk).1 (hf k hk).2
    (by simpa using (hf 0 (by omega)).1) (by simpa using (hf 0 (by omega)).2) (by omega) hr
  exact ⟨hC.1, FinPost.discipline hm (by omega) hC.2 (by rw [copyFin_length]; omega)⟩

end SharedHelpers

section Straight

/-- Counter setup: `mem[fp + dst + 2] := n` (via `r2`), `r3 := 0`. -/
@[expose] def iterInit (n dst : Nat) : List (RAMInstr numRegs) := constFin n (dst + 2) ++ constR r3 0

@[simp] theorem iterInit_length (n dst : Nat) : (iterInit n dst).length = 5 := by
  simp [iterInit, constFin]

/-- Counter step: `r2 := mem[fp + dst + 2] - 1`, store it back, `r3 := 0`. -/
@[expose] def iterDec (dst : Nat) : List (RAMInstr numRegs) :=
  loadSlot r2 r4 (dst + 2) ++ constR r3 1 ++ [.bin .sub r2 r2 r3] ++ storeSlot r2 r4 (dst + 2) ++
    constR r3 0

@[simp] theorem iterDec_length (dst : Nat) : (iterDec dst).length = 9 := by simp [iterDec]

theorem iterInit_facts (n dst : Nat) (c : RAMCfg numRegs) :
    (execs (iterInit n dst) c).data.mem =
      Function.update c.data.mem (c.data.regs regFp + (dst + 2)) n ∧
    (execs (iterInit n dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (iterInit n dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (iterInit n dst) c).data.regs r2 = n ∧ (execs (iterInit n dst) c).data.regs r3 = 0 := by
  simp [iterInit, constFin, storeSlot, constR, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4,
    regFp, regHp]

theorem iterInit_safe {w : Nat} (n dst : Nat) (c : RAMCfg numRegs) (hn : Fits w n)
    (hk : Fits w (dst + 2)) (ha : Fits w (c.data.regs regFp + (dst + 2))) (h0 : Fits w 0) :
    SafeAll w (iterInit n dst) c := by
  simp only [regFp] at ha
  simp [iterInit, constFin, storeSlot, constR, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
    r2, r3, r4, regFp, hn, hk, ha, h0]

theorem iterDec_facts (dst : Nat) (c : RAMCfg numRegs) :
    (execs (iterDec dst) c).data.mem =
      Function.update c.data.mem (c.data.regs regFp + (dst + 2))
        (c.data.mem (c.data.regs regFp + (dst + 2)) - 1) ∧
    (execs (iterDec dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (iterDec dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (iterDec dst) c).data.regs r2 = c.data.mem (c.data.regs regFp + (dst + 2)) - 1 ∧
    (execs (iterDec dst) c).data.regs r3 = 0 := by
  simp [iterDec, loadSlot, storeSlot, constR, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4,
    regFp, regHp]

theorem iterDec_safe {w : Nat} (dst : Nat) (c : RAMCfg numRegs) (hk : Fits w (dst + 2))
    (ha : Fits w (c.data.regs regFp + (dst + 2))) (h0 : Fits w 0) (h1 : Fits w 1)
    (hv : Fits w (c.data.mem (c.data.regs regFp + (dst + 2)))) :
    SafeAll w (iterDec dst) c := by
  simp only [regFp] at ha hv
  simp [iterDec, loadSlot, storeSlot, constR, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
    r2, r3, r4, regFp, hk, ha, h0, h1]; unfold Fits at hv ⊢; omega

end Straight

section Template

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

theorem fits_iter {Γ : List (Ty S)} {t : Ty S} {n : Nat} {e : Expr O Γ t}
    {body : Comp O I (t :: Γ) t} {ρ : Env Γ} :
    compFitsW w enc A (Comp.iter n e body) ρ ↔ Fits w n ∧ exprFitsW w enc e ρ ∧
      ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
        ValFitsW w enc _ a ∧ compFitsW w enc A body (.cons a ρ) := Iff.rfl

theorem wireEval_iter {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (ρ : Env Γ) :
    wireEval (Comp.iter n e body) ρ = iterM (fun a => wireEval body (.cons a ρ)) n (e.eval ρ) := rfl

theorem guard_loopN {σ α : Type} (o lb : Nat) (f : α → OracleComp (unifSpec + wireSpec I) α)
    (FB : α → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (α × σ)))
    (G : σ → RAMCfg numRegs)
    (hFB : ∀ s c, Option.map Prod.fst <$> guardRun I A (FB s c) =
      (simulateQ (ansGuard I A) (f s)).run) :
    ∀ k s c, Option.map Prod.fst <$> guardRun I A
        (loopN (spec := wireSpec I) o lb (fun s c => obind (FB s c)
          (fun sc => pure (some (sc.1, G sc.2)))) k s c) =
      (simulateQ (ansGuard I A) (iterM f k s)).run
  | 0, s, _ => by simp [loopN, iterM]
  | k + 1, s, c => by
    simp only [loopN]; rw [guardRun_obind, guard_iterM_succ]
    refine (map_fst_obind _ _ _ fun a c' => guard_loopN o lb f FB G hFB k a (goto c' o)).trans ?_
    congr 1; rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]; exact hFB s _

/-- Loop invariant of `iter` at counter `k` (`k` rounds left), accumulator `s`. -/
@[expose] def IterInv {t : Ty S} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote) (x0 : t.denote)
    (n hb dst room m X : Nat) (c₀ : RAMCfg numRegs) (k : Nat) (s : t.denote)
    (c : RAMCfg numRegs) : Prop :=
  k ≤ n ∧ s ∈ gsupp I A (iterM f (n - k) x0) ∧ c.data.regs r2 = k ∧ c.data.regs r3 = 0 ∧
    c.data.mem (c.data.regs regFp + (dst + 2)) = k ∧
    Repr w enc hb (c.data.regs regHp) c.data.mem t s (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
    Mid dst room (m + (n - k) * X) c₀ c

theorem IterInv.data {t : Ty S} {f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote}
    {x0 : t.denote} {n hb dst room m X : Nat} {c₀ : RAMCfg numRegs} {k : Nat} {s : t.denote}
    {c c' : RAMCfg numRegs} (hc : c.data = c'.data)
    (h : IterInv w enc A f x0 n hb dst room m X c₀ k s c) :
    IterInv w enc A f x0 n hb dst room m X c₀ k s c' := by
  unfold IterInv Mid at h ⊢; rw [← hc]; exact h

theorem iter_init {Γ : List (Ty S)} {t : Ty S}
    (f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote)
    {ρ : Env Γ} {offs : Slots} {x0 : t.denote} {n hb dst room tE T X : Nat}
    {c₀ c₁ : RAMCfg numRegs} (hroom : 3 ≤ room) (hT : tE + n * X ≤ T) (hn : Fits w n)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hd : FrameDiscipline w enc t hb (dst + 1) (room - 1) tE c₀ x0 c₁) :
    SafeAll w (iterInit n dst) c₁ ∧
      IterInv w enc A f x0 n hb dst room tE X c₀ n x0 (execs (iterInit n dst) c₁) := by
  have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
  obtain ⟨hf, -, -, hbw, -⟩ := pre_fits (pre_of_mid hP hm (by omega) le_rfl le_rfl)
  have h0 : Fits w 0 := by have := (hf 0 (by omega)).1; unfold Fits at this ⊢; omega
  obtain ⟨i1, i2, i3, i4, i5⟩ := iterInit_facts n dst c₁
  refine ⟨iterInit_safe n dst c₁ hn (hf 2 (by omega)).1 (hf 2 (by omega)).2 h0,
    le_rfl, by simp [gsupp, iterM], i4, i5, by rw [i1, i2]; simp, ?_, ?_⟩
  · rw [i1, i2, i3, Function.update_of_ne (by omega)]
    exact Repr_transfer w enc (fun a _ _ => Function.update_of_ne (by omega) _ _) le_rfl _ _ _
      (disc_repr hd)
  · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    exact mid_upd (j := dst + 2) hm (by omega) (by omega) i2 i3 (by rw [i1, hm.1])

theorem iter_bodyPre {Γ : List (Ty S)} {t : Ty S}
    {f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote} {ρ : Env Γ} {offs : Slots}
    {x0 s : t.denote} {n hb dst room m X T tb k : Nat} {c₀ c : RAMCfg numRegs}
    (hroom : 3 ≤ room) (hT : m + n * X ≤ T) (htb : tb ≤ X)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : IterInv w enc A f x0 n hb dst room m X c₀ (k + 1) s c) (hv : ValFitsW w enc t s) :
    FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3) tb c := by
  obtain ⟨hk, -, -, -, -, hr, hm⟩ := hI
  have := mul_sub_succ n k X hk; have := mul_sub_le n k X
  exact framePre_push1 hP hm (by omega) (by omega) (by omega) (by omega) hr hv

theorem iter_step {Γ : List (Ty S)} {t : Ty S}
    (f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote) {ρ : Env Γ} {offs : Slots}
    {x0 s s' : t.denote} {n hb dst room m X T tb k : Nat} {c₀ c c' : RAMCfg numRegs}
    (hroom : 3 ≤ room) (hT : m + n * X ≤ T) (htb : tb + 6 ≤ X) (hn : Fits w n)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : IterInv w enc A f x0 n hb dst room m X c₀ (k + 1) s c)
    (hPb : FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3) tb c)
    (hd : FrameDiscipline w enc t hb (dst + 3) (room - 3) tb c s' c')
    (hs' : s' ∈ gsupp I A (f s)) :
    SafeAll w (copyFin (dst + 3) (dst + 1) ++ iterDec dst) c' ∧
      IterInv w enc A f x0 n hb dst room m X c₀ k s'
        (execs (copyFin (dst + 3) (dst + 1) ++ iterDec dst) c') := by
  obtain ⟨hk, hsupp, -, -, hcnt, -, hm⟩ := hI
  have := mul_sub_succ n k X hk; have := mul_sub_le n k X
  have hmb := Mid.ofDisc hd; have hfp' : c'.data.regs regFp = c.data.regs regFp := hmb.1
  obtain ⟨-, -, -, hwb, hbhb, hfitb, -⟩ := hPb
  obtain ⟨-, -, -, hw1, hbh1⟩ := pre_fits (pre_of_mid hP hm (by omega) le_rfl le_rfl)
  have hfx : ∀ j, j ≤ dst + 3 → Fits w j ∧ Fits w (c'.data.regs regFp + j) := fun j hj => by
    rw [hfp']; unfold Fits at hfitb ⊢; constructor <;> omega
  obtain ⟨hsC, f1, f2, f3, f4, f5⟩ := copyFin_spec (enc := enc) (dst + 3) hb (dst + 1) s' c'
    (hfx _ le_rfl).1 (hfx _ le_rfl).2 (hfx _ (by omega)).1 (hfx _ (by omega)).2
    (by rw [hfp']; omega) (disc_repr hd)
  set c₂ := execs (copyFin (dst + 3) (dst + 1)) c'
  have hcnt2 : c₂.data.mem (c₂.data.regs regFp + (dst + 2)) = k + 1 := by
    rw [f1, f4 _ (by have := hmb.2.1; omega) (by omega), hfp',
      hmb.2.2.2 _ (by omega) (Or.inl (by omega)), hcnt]
  obtain ⟨d1, d2, d3, d4, d5⟩ := iterDec_facts dst c₂
  have hsD : SafeAll w (iterDec dst) c₂ := iterDec_safe dst c₂ (hfx (dst + 2) (by omega)).1
    (by rw [f1]; exact (hfx (dst + 2) (by omega)).2)
    (by have := (hfx 0 (by omega)).1; unfold Fits at this ⊢; omega)
    (by have := (hfx 1 (by omega)).1; unfold Fits at this ⊢; omega)
    (by rw [hcnt2]; unfold Fits at hn ⊢; omega)
  refine ⟨(safeAll_append w _ _ c').2 ⟨hsC, hsD⟩, ?_⟩; rw [execs_append]
  refine ⟨by omega, by rw [show n - k = n - (k + 1) + 1 by omega]; exact gsupp_iterM_succ A f hsupp hs',
    by rw [d4, hcnt2]; simp, d5, by rw [d1, d2, hcnt2]; simp, ?_, ?_⟩
  · rw [d1, d2, d3, Function.update_of_ne (by omega), f1]
    exact Repr_transfer w enc (fun a _ _ => Function.update_of_ne (by have := f1; omega) _ _) le_rfl _ _ _ f5
  · exact (mid_upd (j := dst + 2) (finPost_mid_in (hm.trans (hmb.widen (by omega) (by omega)))
      (dst' := dst + 1) (by omega) (by omega) ⟨f1, f2, f3, f4, f5⟩) (by omega) (by omega)
      d2 d3 (by rw [d1, hcnt2])).mono (by rw [copyFin_length]; omega)

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem JSpec_ofPointwise {o len t : Nat} {α : Type} {Pre : RAMCfg numRegs → Prop}
    {D : RAMCfg numRegs → α → RAMCfg numRegs → Prop}
    {F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (α × RAMCfg numRegs))}
    (h : ∀ c₀, JSpec (spec := wireSpec I) w M p o len (fun c => c = c₀ ∧ Pre c) D t F) :
    JSpec (spec := wireSpec I) w M p o len Pre D t F where
  run c hpc hc T hT := (h c).run c hpc ⟨rfl, hc⟩ T hT
  post c hpc hc v c' hv := (h c).post c hpc ⟨rfl, hc⟩ v c' hv

/-- Pointwise `JSpec` with vacuous branch eliminated automatically. -/
theorem JSpec_ofPointwise_guarded {o len t : Nat} {α : Type} {Pre : RAMCfg numRegs → Prop}
    {D : RAMCfg numRegs → α → RAMCfg numRegs → Prop}
    {F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (α × RAMCfg numRegs))}
    (h : ∀ c₀, Pre c₀ → JSpec (spec := wireSpec I) w M p o len (fun c => c = c₀ ∧ Pre c) D t F) :
    JSpec (spec := wireSpec I) w M p o len Pre D t F :=
  JSpec_ofPointwise fun c₀ => by
    by_cases hP : Pre c₀
    · exact h c₀ hP
    · exact JSpec.vacuous fun _ hc => hP (hc.1 ▸ hc.2)

/-- Restrict a deterministic `ExprOK` spec to a pointwise loop entry `c = c₀ ∧ FramePre ...`. -/
theorem exprOK_entry {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {offs : Slots}
    {o le dst room k Tb tE : Nat} {ρ : Env Γ} {hb : Nat} {c₀ : RAMCfg numRegs}
    {gE : RAMCfg numRegs → RAMCfg numRegs} {Pfit : Prop}
    (hk : k ≤ room) (htE : tE ≤ Tb) (hfe : exprFitsW w enc e ρ)
    (hgE : BlockSpec (spec := wireSpec I) w M p o le
      (fun c => FramePre w enc ρ offs hb (dst + k) (room - k) tE c ∧ exprFitsW w enc e ρ)
      (fun c c' => c' = gE c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc t hb (dst + k) (room - k) tE c (e.eval ρ) c')
      tE (fun c => pure (some (gE c)))) :
    BlockSpec (spec := wireSpec I) w M p o le
      (fun c => c = c₀ ∧ FramePre w enc ρ offs hb dst room Tb c ∧ Pfit)
      (fun c c' => c' = gE c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc t hb (dst + k) (room - k) tE c (e.eval ρ) c')
      tE (fun c => pure (some (gE c))) :=
  hgE.mono (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + k) (room' := room - k)
    h.2.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega), hfe⟩)
    (fun _ _ _ h => h) le_rfl

@[expose] def iterRound {t : Ty S} (dst : Nat)
    (Fb : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)))
    (s : t.denote) (c : RAMCfg numRegs) :
    OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)) :=
  obind (Fb s c)
    (fun vc => pure (some (vc.1, execs (copyFin (dst + 3) (dst + 1) ++ iterDec dst) vc.2)))

@[expose] def iterModel {t : Ty S} (n : Nat) (x0 : t.denote) (dst o le lb : Nat)
    (gE : RAMCfg numRegs → RAMCfg numRegs)
    (Fb : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)))
    (c : RAMCfg numRegs) :
    OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)) :=
  obind (loopN (spec := wireSpec I) (o + (le + 5)) (lb + 15) (iterRound dst Fb) n x0
      (execs (iterInit n dst) (gE c)))
    (fun ac => pure (some (ac.1, execs (copyFin (dst + 1) dst) ac.2)))

theorem iterRound_JSpec {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (offs : Slots) (dst room o le lb : Nat) (tE : Env Γ → Nat)
    (tb : Env (t :: Γ) → Nat) (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK ρ)
    (hstp : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst))
    (ρ : Env Γ) (hb : Nat) (c₀ : RAMCfg numRegs)
    (hP : FramePre w enc ρ offs hb dst room (tE ρ + n * (tK ρ + 17) + 12) c₀)
    (hfit : compFitsW w enc A (Comp.iter n e body) ρ)
    {Fb : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))}
    (hB : ∀ s, CompOKGAt w M enc A p (o + (le + 5) + 1) lb body ((dst + 1) :: offs) (dst + 3)
      (room - 3) tb (.cons s ρ) hb (Fb s))
    (k : Nat) (s : t.denote) :
    JSpec (spec := wireSpec I) w M p (o + (le + 5) + 1) (lb + 15)
      (fun c => IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst room
        (tE ρ) (tK ρ + 17) c₀ (k + 1) s c ∧ condHolds c (.eq r2 r3) = false)
      (fun _ s' c' => IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst
        room (tE ρ) (tK ρ + 17) c₀ k s' c')
      (tK ρ + 15) (iterRound dst Fb s) := by
  obtain ⟨hn, -, hfb⟩ := fits_iter.1 hfit
  let stp := copyFin (dst + 3) (dst + 1) ++ iterDec dst
  have hS := straight_det (spec := wireSpec I) (w := w) (M := M) stp hstp
  rw [show stp.length = 15 by simp [stp]] at hS
  have hsI : ∀ c, IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst
      room (tE ρ) (tK ρ + 17) c₀ (k + 1) s c →
      ValFitsW w enc t s ∧ compFitsW w enc A body (.cons s ρ) ∧ tb (.cons s ρ) ≤ tK ρ :=
    fun _ ⟨hk, hs, _⟩ => let h := hfb (n - (k + 1)) (by omega) s hs; ⟨h.1, h.2, htk ρ _ (by omega) s hs⟩
  have hpre : ∀ c, IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst
      room (tE ρ) (tK ρ + 17) c₀ (k + 1) s c ∧ condHolds c (.eq r2 r3) = false →
      FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3) (tb (.cons s ρ)) c ∧
      compFitsW w enc A body (.cons s ρ) := fun c h =>
    let ⟨hv, hc, ht⟩ := hsI c h.1
    ⟨iter_bodyPre (X := tK ρ + 17) hroom (by omega) (by omega) hP h.1 hv, hc⟩
  have hAll := JSpec.bind ((hB s).2.mono' hpre (fun _ _ _ _ h => h) (fun c h => (hsI c h.1).2.2))
    (fun v => JSpec.ofDet v (execs stp) hS) (fun c₁ _ _ _ h _ hd =>
      let ⟨_, _, ht⟩ := hsI c₁ h.1
      (iter_step (A := A) (fun a => wireEval body (.cons a ρ)) (X := tK ρ + 17) hroom
        (by omega) (by omega) hn hP h.1 (hpre c₁ h).1 hd.1 hd.2).1)
  refine hAll.mono (fun _ h => h) ?_ le_rfl
  rintro c v c' h ⟨a, c₁, -, ⟨hd, hg⟩, -, rfl, rfl, -⟩
  obtain ⟨-, -, ht⟩ := hsI c h.1
  exact (iter_step (A := A) (fun a => wireEval body (.cons a ρ)) (X := tK ρ + 17) hroom
    (by omega) (by omega) hn hP h.1 (hpre c h).1 hd hg).2

theorem CompOKG_iter_of {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (offs : Slots) (dst room o le lb : Nat) (tE : Env Γ → Nat)
    (tb : Env (t :: Γ) → Nat) (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK ρ)
    (ρ : Env Γ) (hb : Nat) {gE : RAMCfg numRegs → RAMCfg numRegs}
    (hgE : BlockSpec (spec := wireSpec I) w M p o le
      (fun c => FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c ∧ exprFitsW w enc e ρ)
      (fun c c' => c' = gE c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc t hb (dst + 1) (room - 1) (tE ρ) c (e.eval ρ) c')
      (tE ρ) (fun c => pure (some (gE c))))
    (hinit : BlockAt p (o + le) (iterInit n dst))
    (hbr : p[o + (le + 5)]? = some (.branch (.eq r2 r3) (o + (le + 5) + (lb + 15) + 2)))
    {Fb : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))}
    (hB : ∀ s, CompOKGAt w M enc A p (o + (le + 5) + 1) lb body ((dst + 1) :: offs) (dst + 3)
      (room - 3) tb (.cons s ρ) hb (Fb s))
    (hstp : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst))
    (hjmp : p[o + (le + 5) + (lb + 15) + 1]? = some (.jump (o + (le + 5))))
    (hfin : BlockAt p (o + (le + 5) + (lb + 15 + 2)) (copyFin (dst + 1) dst)) :
    CompOKGAt w M enc A p o (le + lb + 28) (Comp.iter n e body) offs dst room
      (fun ρ => tE ρ + n * (tK ρ + 17) + 12) ρ hb (iterModel n (e.eval ρ) dst o le lb gE Fb) ∧
    ∀ c₀, c₀.pc = o → FramePre w enc ρ offs hb dst room (tE ρ + n * (tK ρ + 17) + 12) c₀ →
      compFitsW w enc A (Comp.iter n e body) ρ →
      IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst room (tE ρ)
        (tK ρ + 17) c₀ n (e.eval ρ) (execs (iterInit n dst) (gE c₀)) := by
  unfold CompOKGAt iterModel; beta_reduce
  let stp := copyFin (dst + 3) (dst + 1) ++ iterDec dst
  refine ⟨⟨fun c => by
    rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    exact guard_loopN (o + (le + 5)) (lb + 15) (fun a => wireEval body (.cons a ρ)) Fb
      (execs stp) (fun s c => (hB s).1 c) n (e.eval ρ) _, ?_⟩, fun c₀ hpc hP hfit => ?_⟩
  · refine JSpec_ofPointwise_guarded fun c₀ ⟨hP, hfit⟩ => ?_
    obtain ⟨hn, hfe, -⟩ := fits_iter.1 hfit
    have hIn := straight_det (spec := wireSpec I) (w := w) (M := M) (iterInit n dst) hinit
    rw [iterInit_length] at hIn
    have hXI := seq_det (exprOK_entry (c₀ := c₀) (k := 1) (Tb := tE ρ + n * (tK ρ + 17) + 12)
        (Pfit := compFitsW w enc A (Comp.iter n e body) ρ) (by omega) (by omega) hfe hgE) hIn
      fun _ _ ⟨rfl, hP', _⟩ hq =>
        (iter_init (A := A) (fun a => wireEval body (.cons a ρ)) (X := tK ρ + 17) hroom
          (by omega) hn hP' hq.2).1
    have hLoop := JSpec_loopN (spec := wireSpec I) (w := w) (M := M) (p := p) (o := o + (le + 5))
      (lb := lb + 15) (K := n) (cnd := .eq r2 r3)
      (Inv := IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst room (tE ρ)
        (tK ρ + 17) c₀)
      (s0 := fun _ => e.eval ρ) (tB := fun _ => tK ρ + 15) (FB := iterRound dst Fb)
      hbr hjmp (fun _ _ _ _ hc h => IterInv.data hc h)
      (fun _ _ ⟨_, _, h2, h3, _⟩ => by simp [condHolds, h2, h3])
      (fun _ _ _ ⟨_, _, h2, h3, _⟩ => by simp [condHolds, h2, h3])
      (iterRound_JSpec n e body offs dst room o le lb tE tb tK hroom htk hstp ρ hb c₀ hP hfit hB)
    have hF := straight_det (spec := wireSpec I) (w := w) (M := M) (copyFin (dst + 1) dst) hfin
    rw [copyFin_length] at hF
    have hexit : ∀ {s c₁}, LoopExit (o + (le + 5)) (lb + 15) (.eq r2 r3)
        (IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst room (tE ρ)
          (tK ρ + 17) c₀) s c₁ →
        s ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) n (e.eval ρ)) ∧
        SafeAll w (copyFin (dst + 1) dst) c₁ ∧
        FrameDiscipline w enc t hb dst room (tE ρ + n * (tK ρ + 17) + 12) c₀ s
          (execs (copyFin (dst + 1) dst) c₁) := by
      rintro s _ ⟨k, c₂, hI, hk, rfl⟩
      obtain ⟨-, hsupp, h2, h3, -, hr, hm⟩ := IterInv.data (goto_data c₂ _).symm hI
      have hk0 : k = 0 := hk.elim id fun h => by
        simp only [condHolds, decide_eq_true_eq] at h
        simp only [goto_data] at h2 h3; rw [h2, h3] at h; exact h
      subst hk0; simp only [Nat.sub_zero] at hsupp hm
      exact ⟨hsupp, copyFin_exit (k := 1) (by omega) (by omega) hP hm hr⟩
    have hAll := JSpec_pre hXI (JSpec.bind hLoop
        (fun v => JSpec.ofDet v (execs (copyFin (dst + 1) dst)) hF) fun _ _ _ _ _ _ hx => (hexit hx).2.1)
      fun _ _ ⟨rfl, hP', _⟩ hq =>
        (iter_init (A := A) (fun a => wireEval body (.cons a ρ)) (X := tK ρ + 17) hroom
          (by omega) hn hP' hq.1.2).2
    rw [show le + 5 + (lb + 15 + 2 + 6) = le + lb + 28 by omega, loopT_const,
      show tK ρ + 15 + 2 = tK ρ + 17 by omega] at hAll
    refine hAll.mono (fun _ h => h) ?_ (by omega)
    rintro _ _ _ ⟨rfl, -, -⟩ ⟨-, _, _, -, hx, -, rfl, rfl, -⟩
    exact ⟨(hexit hx).2.2, (hexit hx).1⟩
  · obtain ⟨hn, hfe, -⟩ := fits_iter.1 hfit
    have hPe : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c₀ :=
      FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
    exact (iter_init (A := A) (fun a => wireEval body (.cons a ρ)) (X := tK ρ + 17) hroom
      (by omega) hn hP (hgE.post c₀ ⟨hpc, hPe, hfe⟩ (gE c₀) (by simp)).1.2.2.2).2

theorem CompOKG_iter {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (offs : Slots) (dst room o le lb : Nat) (tE : Env Γ → Nat)
    (tb : Env (t :: Γ) → Nat) (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK ρ)
    (hE : ExprOK w M enc p o le e offs (dst + 1) (room - 1) tE)
    (hinit : BlockAt p (o + le) (iterInit n dst))
    (hbr : p[o + (le + 5)]? = some (.branch (.eq r2 r3) (o + (le + 5) + (lb + 15) + 2)))
    (hB : CompOKG w M enc A p (o + (le + 5) + 1) lb body ((dst + 1) :: offs) (dst + 3) (room - 3)
      tb)
    (hstp : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst))
    (hjmp : p[o + (le + 5) + (lb + 15) + 1]? = some (.jump (o + (le + 5))))
    (hfin : BlockAt p (o + (le + 5) + (lb + 15 + 2)) (copyFin (dst + 1) dst)) :
    CompOKG w M enc A p o (le + lb + 28) (Comp.iter n e body) offs dst room
      (fun ρ => tE ρ + n * (tK ρ + 17) + 12) := fun ρ hb => by
  obtain ⟨gE, hgE⟩ := hE ρ hb (spec := wireSpec I)
  choose Fb hB' using fun s : t.denote => hB (.cons s ρ) hb
  exact ⟨_, (CompOKG_iter_of n e body offs dst room o le lb tE tb tK hroom htk ρ hb hgE hinit hbr
    hB' hstp hjmp hfin).1⟩

end Template

section Gen

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {B : Nat}

@[expose] def codeIter (n : Nat) (ge : Gen) (le : Nat) (gb : Gen) (lb : Nat) : Gen := fun offs dst o =>
  ge offs (dst + 1) o ++ iterInit n dst ++
    [.branch (.eq r2 r3) (o + (le + 5) + (lb + 15) + 2)] ++
    gb ((dst + 1) :: offs) (dst + 3) (o + (le + 5) + 1) ++
    (copyFin (dst + 3) (dst + 1) ++ iterDec dst) ++ [.jump (o + (le + 5))] ++
    copyFin (dst + 1) dst

theorem genC_iter {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) {ge gb : Gen} {le re lb rb : Nat} {Xe : Env Γ → Nat}
    {Xb : Env (t :: Γ) → Nat} (Y : Env Γ → Nat)
    (hE : GenOK w M enc B ge le re Xe e) (hB : GenOKC w M enc A B gb lb rb Xb body)
    (hY : ∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A
      (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), Xb (.cons a ρ) ≤ Y ρ)
    (hB17 : 17 ≤ B) :
    GenOKC w M enc A B (codeIter n ge le gb lb) (le + lb + 28) (max 3 (max (re + 1) (rb + 3)))
      (fun ρ => Xe ρ + n * Y ρ) (Comp.iter n e body) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlB, tb, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeIter, hlE, hlB, copyFin_length]; try omega,
    fun ρ => tE ρ + n * ((B * body.cost + Y ρ) + 17) + 12, fun ρ => ?_, ?_⟩
  · have := hbE ρ
    have hn : n * ((B * body.cost + Y ρ) + 17) ≤ n * (B * body.cost + B) + n * Y ρ := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left n (by omega)
    have key : B * (Comp.iter n e body).cost = B * e.cost + n * (B * body.cost + B) + B := by
      simp only [Comp.cost]; ring
    beta_reduce; omega
  intro p offs dst room o hr hblk; simp only [codeIter] at hblk
  exact CompOKG_iter n e body offs dst room o le lb tE tb (fun ρ => B * body.cost + Y ρ)
    (by omega) (fun ρ j hj a ha => by have := hbB (.cons a ρ); have := hY ρ j hj a ha; omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (by blk_get hblk) (by blk_get hblk [iterInit_length])
    (okB p ((dst + 1) :: offs) (dst + 3) (room - 3) (o + (le + 5) + 1) (by omega)
      (by blk_get hblk [iterInit_length]))
    (by blk_get hblk [iterInit_length])
    (by blk_get hblk [iterInit_length, copyFin_length, iterDec_length])
    (by blk_get hblk [iterInit_length, copyFin_length, iterDec_length])

end Gen

end Computational.Proofs.WordRAM.Compile.CompIter
