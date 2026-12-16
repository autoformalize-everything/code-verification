/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompIter  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-!
# DSL → word-RAM compiler: `findM` and `anyM` loop templates
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompLoops

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond RAMBinOp RAMData Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface findML anyML bits)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF wideSum_of_smallP
  wideSum_lit wideSum_branch wideSum_jump GenW offs_cons)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_congr)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr cellPtr
  FrameDiscipline exprFitsW ValFitsW wireSpec wireEval AnsPred guardRun gsupp ansGuard)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append execs_append
  Repr_transfer AgreeOn)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid disc_repr
  straight_det seq_det)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKG CompOKGAt map_fst_obind
  guardRun_obind guardRun_pure obind_pure_comp map_obind obind_map)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (JSpec_pre)
open Computational.Proofs.WordRAM.Compile.CompLoop (loopJ loopT LoopExit JSpec_loop condHolds_goto)
open Computational.Proofs.WordRAM.Compile.CompIter (mid_frame framePre_push1
  JSpec_ofPointwise_guarded exprOK_entry)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK loopX)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC)

section Alg

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem guard_findML_cons (A : AnsPred I) {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) Bool) (x : α) (xs : List α) :
    (simulateQ (ansGuard I A) (findML f (x :: xs))).run =
      obind (simulateQ (ansGuard I A) (f x)).run
        (fun b => if b then pure (some (some x)) else (simulateQ (ansGuard I A) (findML f xs)).run) := by
  simp only [findML, simulateQ_bind, OptionT.run_bind, Option.elimM, obind]
  exact bind_congr fun | none => rfl | some b => by cases b <;> simp

private theorem gsupp_findML_true (A : AnsPred I) {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) Bool) {x : α} {xs : List α}
    (hx : true ∈ gsupp I A (f x)) : some x ∈ gsupp I A (findML f (x :: xs)) := by
  change some (some x) ∈ support (simulateQ (ansGuard I A) (findML f (x :: xs))).run
  rw [guard_findML_cons]; exact (mem_support_bind_iff _ _ _).2 ⟨some true, hx, by simp⟩

private theorem gsupp_findML_false (A : AnsPred I) {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) Bool) {x : α} {xs : List α} {v : Option α}
    (hx : false ∈ gsupp I A (f x)) (hv : v ∈ gsupp I A (findML f xs)) :
    v ∈ gsupp I A (findML f (x :: xs)) := by
  change some v ∈ support (simulateQ (ansGuard I A) (findML f (x :: xs))).run
  rw [guard_findML_cons]; exact (mem_support_bind_iff _ _ _).2 ⟨some false, hx, hv⟩

private theorem anyML_eq_map_findML {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (f : α → m Bool) : ∀ xs : List α, anyML f xs = Option.isSome <$> findML f xs
  | [] => by simp [anyML, findML]
  | x :: xs => by
    simp only [anyML, findML, map_bind]
    exact bind_congr fun b => by cases b <;> simp [anyML_eq_map_findML f xs]

private theorem guard_anyML (A : AnsPred I) {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) Bool) (xs : List α) :
    (simulateQ (ansGuard I A) (anyML f xs)).run =
      Option.map Option.isSome <$> (simulateQ (ansGuard I A) (findML f xs)).run := by
  rw [anyML_eq_map_findML, map_eq_bind_pure_comp, simulateQ_bind, OptionT.run_bind,
    map_eq_bind_pure_comp]
  exact bind_congr fun o => by rcases o with _ | a <;> simp

private theorem gsupp_anyML (A : AnsPred I) {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) Bool) {xs : List α} {r : Option α}
    (hr : r ∈ gsupp I A (findML f xs)) : r.isSome ∈ gsupp I A (anyML f xs) := by
  change some r.isSome ∈ support (simulateQ (ansGuard I A) (anyML f xs)).run
  rw [guard_anyML, support_map]; exact ⟨some r, hr, rfl⟩

private theorem guardRun_map_fst (A : AnsPred I) {α β γ : Type} (g : α → β)
    (m : OracleComp (unifSpec + wireSpec I) (Option (α × γ))) :
    Option.map Prod.fst <$> guardRun I A (Option.map (fun ac => (g ac.1, ac.2)) <$> m) =
      Option.map g <$> (Option.map Prod.fst <$> guardRun I A m) := by
  rw [← obind_pure_comp (fun ac : α × γ => (g ac.1, ac.2)) m, guardRun_obind]
  simp only [guardRun_pure, obind_pure_comp, Functor.map_map]; congr 1; funext o; cases o <;> rfl

theorem getElem?_middle {α : Type} :
    ∀ (pre : List α) (x : α) (xs : List α), (pre ++ x :: xs)[pre.length]? = some x
  | [], _, _ => rfl
  | _ :: pre, x, xs => getElem?_middle pre x xs

theorem sum_map_le_add {α : Type} (f : α → Nat) (c : Nat) :
    ∀ xs : List α, (xs.map f).sum ≤ (xs.map (fun x => f x + c)).sum
  | [] => le_rfl
  | _ :: xs => by have := sum_map_le_add f c xs; simp only [List.map_cons, List.sum_cons]; omega

theorem sum_map_le_linear {α : Type} {f g : α → Nat} {c : Nat} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ c + g x) →
      (xs.map f).sum ≤ xs.length * c + (xs.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
    have := h x (List.mem_cons_self ..)
    have := sum_map_le_linear (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]; omega

end Alg

section Chain

variable {S : Sig}

/-- A chain of cons cells `[head, next]` in `[hb, hp)` starting at `q` representing `xs`. -/
@[expose] def Chain (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb hp : Nat)
    (mem : Nat → Nat) {t : Ty S} : Nat → List t.denote → Prop
  | _, [] => True
  | q, x :: xs =>
      hb ≤ q ∧ q + 2 ≤ hp ∧ Repr w enc hb hp mem t x (mem q) ∧
        Chain w enc hb hp mem (mem (q + 1)) xs

theorem Chain.transfer {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp hp' : Nat} {mem mem' : Nat → Nat} {t : Ty S} (hm : AgreeOn hb hp mem mem')
    (hhp : hp ≤ hp') :
    ∀ {q : Nat} {xs : List t.denote}, Chain w enc hb hp mem q xs → Chain w enc hb hp' mem' q xs
  | _, [], _ => trivial
  | q, x :: xs, ⟨hq1, hq2, hr, hc⟩ =>
    ⟨hq1, by omega,
      by rw [hm q hq1 (by omega)]; exact Repr_transfer w enc hm hhp t x (mem q) hr,
      by rw [hm (q + 1) (by omega) (by omega)]; exact Chain.transfer hm hhp hc⟩

theorem Chain.take {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {t : Ty S} :
    ∀ {q : Nat} {xs : List t.denote} (n : Nat), Chain w enc hb hp mem q xs →
      Chain w enc hb hp mem q (xs.take n)
  | _, _, 0, _ | _, [], _ + 1, _ => trivial
  | _, _ :: _, n + 1, ⟨hq1, hq2, hr, hc⟩ => ⟨hq1, hq2, hr, Chain.take n hc⟩

private theorem Chain.of_cells {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {t : Ty S} :
    ∀ (xs : List t.denote) (q : Nat),
      (∀ k (hk : k < xs.length),
        hb ≤ cellPtr mem q k ∧ cellPtr mem q k + 2 ≤ hp ∧
        Repr w enc hb hp mem t (xs.get ⟨k, hk⟩) (mem (cellPtr mem q k))) →
      Chain w enc hb hp mem q xs
  | [], _, _ => trivial
  | _ :: xs, q, hc =>
    let ⟨h1, h2, h3⟩ := hc 0 (by simp)
    ⟨h1, h2, h3, Chain.of_cells xs (mem (q + 1)) (fun k hk => hc (k + 1) (Nat.succ_lt_succ hk))⟩

theorem Chain.of_repr_list {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp hdr : Nat} {mem : Nat → Nat} {t : Ty S} {xs : List t.denote}
    (hr : Repr w enc hb hp mem (.list t) xs hdr) :
    Chain w enc hb hp mem (mem (hdr + 1)) xs :=
  Chain.of_cells xs (mem (hdr + 1)) hr.2.2.2.2.2

/-- Result representation parameterized by `isFind`: `.opt t` (`r`) vs `.bool` (`r.isSome`). -/
@[expose] def ResRepr (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (isFind : Bool)
    (hb hp : Nat) (mem : Nat → Nat) {t : Ty S} (r : Option t.denote) (word : Nat) : Prop :=
  if isFind then Repr w enc hb hp mem (.opt t) r word
  else Repr w enc hb hp mem .bool r.isSome word

theorem ResRepr.none {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (isFind : Bool)
    {hb hp : Nat} {mem : Nat → Nat} {t : Ty S} :
    ResRepr w enc isFind hb hp mem (none : Option t.denote) 0 := by cases isFind <;> rfl

theorem ResRepr.some_box {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (isFind : Bool)
    {hb hp cur : Nat} {mem : Nat → Nat} {t : Ty S} {x : t.denote}
    (hb0 : 0 < hb) (hc1 : hb ≤ cur) (hc2 : cur + 2 ≤ hp) (hr : Repr w enc hb hp mem t x (mem cur)) :
    ResRepr w enc isFind hb hp mem (some x) (if isFind then cur else 1) := by
  cases isFind
  · rfl
  · simp only [ResRepr, ↓reduceIte]; exact ⟨by omega, hc1, by omega, hr⟩

theorem ResRepr.transfer {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {isFind : Bool}
    {hb hp hp' word : Nat} {mem mem' : Nat → Nat} {t : Ty S} {r : Option t.denote}
    (hm : AgreeOn hb hp mem mem') (hhp : hp ≤ hp') (h : ResRepr w enc isFind hb hp mem r word) :
    ResRepr w enc isFind hb hp' mem' r word := by
  cases isFind <;> simp only [ResRepr, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
    exact Repr_transfer w enc hm hhp _ _ _ h

end Chain

section Straight

@[expose] def rA   : Fin numRegs := ⟨2, by decide⟩
@[expose] def rOne : Fin numRegs := ⟨3, by decide⟩
@[expose] def rBf  : Fin numRegs := ⟨4, by decide⟩
@[expose] def rC   : Fin numRegs := ⟨5, by decide⟩
@[expose] def rN   : Fin numRegs := ⟨6, by decide⟩
@[expose] def rT   : Fin numRegs := ⟨7, by decide⟩
@[expose] def rX   : Fin numRegs := ⟨8, by decide⟩
@[expose] def rRs  : Fin numRegs := ⟨9, by decide⟩
@[expose] def rKr  : Fin numRegs := ⟨10, by decide⟩
@[expose] def rH   : Fin numRegs := ⟨11, by decide⟩
@[expose] def rS3  : Fin numRegs := ⟨12, by decide⟩
@[expose] def rS4  : Fin numRegs := ⟨13, by decide⟩

private theorem div_self_le_one (n : Nat) : n / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.div_self hn]

private theorem mask_mul_lt {w n p : Nat} (hw : 0 < 2 ^ w) (hp : 0 < n → p < 2 ^ w) :
    (n / n) * p < 2 ^ w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hw]
  · rw [Nat.div_self hn, Nat.one_mul]; exact hp hn

@[expose] def loopPreA (K dst : Nat) : List (RAMInstr numRegs) :=
  [.const rOne 1, .const rS3 dst, .bin .add rS3 regFp rS3, .bin .add rA rS3 rOne, .load rH rA,
   .load rT rH, .const rKr K, .bin .sub rN rKr rT, .bin .sub rN rKr rN,
   .bin .add rT rH rOne, .load rC rT, .bin .div rRs rN rN]

@[expose] def loopPreB : List (RAMInstr numRegs) :=
  [.bin .mul rX rRs rC, .load rX rX, .bin .add rA rA rOne, .store rA rN,
   .bin .add rA rA rOne, .store rA rC, .bin .add rA rA rOne, .store rA rX, .store rS3 rN]

@[expose] def loopPre (K dst : Nat) : List (RAMInstr numRegs) := loopPreA K dst ++ loopPreB

@[simp] theorem loopPre_length (K dst : Nat) : (loopPre K dst).length = 21 := rfl

@[expose] def loopPostA1 (dst : Nat) : List (RAMInstr numRegs) :=
  [.const rOne 1, .const rA (dst + 2), .bin .add rH regFp rA, .load rN rH,
   .bin .add rS3 rH rOne, .load rC rS3, .bin .add rS4 rS3 rOne, .bin .add rA rS4 rOne, .load rBf rA]

@[expose] def loopPostA2 (isFind : Bool) : List (RAMInstr numRegs) :=
  [.bin .sub rT rOne rBf, .bin .sub rN rN rOne, .bin .mul rN rN rT,
   .bin .mul rRs rBf (if isFind then rC else rOne), .bin .add rT rC rOne, .load rC rT,
   .bin .div rX rN rN, .bin .mul rX rX rC, .load rX rX]

@[expose] def loopPostB (dst : Nat) : List (RAMInstr numRegs) :=
  [.store rH rN, .store rS3 rC, .store rS4 rX, .const rA dst, .bin .add rA regFp rA, .store rA rRs]

@[expose] def loopPost (isFind : Bool) (dst : Nat) : List (RAMInstr numRegs) :=
  loopPostA1 dst ++ loopPostA2 isFind ++ loopPostB dst

@[simp] theorem loopPost_length (isFind : Bool) (dst : Nat) : (loopPost isFind dst).length = 24 := rfl

private theorem upd4_slots (m : Nat → Nat) (fp dst v₂ v₃ v₄ v₀ : Nat) :
    let m' := Function.update (Function.update (Function.update
      (Function.update m (fp + (dst + 2)) v₂) (fp + (dst + 3)) v₃) (fp + (dst + 4)) v₄) (fp + dst) v₀
    m' (fp + dst) = v₀ ∧ m' (fp + (dst + 2)) = v₂ ∧ m' (fp + (dst + 3)) = v₃ ∧
    m' (fp + (dst + 4)) = v₄ ∧ (∀ a, (a < fp + dst ∨ fp + dst + 5 ≤ a) → m' a = m a) :=
  ⟨Function.update_self ..,
   by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
     Function.update_of_ne (by omega), Function.update_self],
   by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
   by rw [Function.update_of_ne (by omega), Function.update_self],
   fun a ha => by
     rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
       Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩

private theorem loopPreA_facts (K dst : Nat) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp; let hdr := c.data.mem (fp + dst + 1)
    let n0 := K - (K - c.data.mem hdr); let c₁ := execs (loopPreA K dst) c
    c₁.data.mem = c.data.mem ∧ c₁.data.regs regFp = fp ∧ c₁.data.regs regHp = c.data.regs regHp ∧
    c₁.data.regs rOne = 1 ∧ c₁.data.regs rS3 = fp + dst ∧ c₁.data.regs rA = fp + dst + 1 ∧
    c₁.data.regs rN = n0 ∧ c₁.data.regs rC = c.data.mem (hdr + 1) ∧
    c₁.data.regs rRs = n0 / n0 := by
  simp [loopPreA, exec, RAMData.set, RAMBinOp.eval, rA, rOne, rC, rN, rT, rRs, rKr, rH, rS3, regFp, regHp]

private theorem loopPre_facts (K dst : Nat) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp; let hdr := c.data.mem (fp + (dst + 1))
    let n0 := K - (K - c.data.mem hdr); let c0 := c.data.mem (hdr + 1)
    let c' := execs (loopPre K dst) c
    (c'.data.mem (fp + dst) = n0 ∧ c'.data.mem (fp + (dst + 2)) = n0 ∧
     c'.data.mem (fp + (dst + 3)) = c0 ∧ c'.data.mem (fp + (dst + 4)) = c.data.mem ((n0 / n0) * c0) ∧
     ∀ a, (a < fp + dst ∨ fp + dst + 5 ≤ a) → c'.data.mem a = c.data.mem a) ∧
    c'.data.regs regFp = fp ∧ c'.data.regs regHp = c.data.regs regHp ∧
    c'.data.regs rOne = 1 ∧ c'.data.regs rN = n0 := by
  dsimp only; rw [loopPre, execs_append]
  obtain ⟨m1, fp1, hp1, o1, s3_1, a1, n1, c1, rs1⟩ := loopPreA_facts K dst c
  have hB : ∀ c₁ : RAMCfg numRegs,
      (execs loopPreB c₁).data.mem = Function.update (Function.update (Function.update
        (Function.update c₁.data.mem (c₁.data.regs rA + c₁.data.regs rOne) (c₁.data.regs rN))
        (c₁.data.regs rA + c₁.data.regs rOne + c₁.data.regs rOne) (c₁.data.regs rC))
        (c₁.data.regs rA + c₁.data.regs rOne + c₁.data.regs rOne + c₁.data.regs rOne)
        (c₁.data.mem (c₁.data.regs rRs * c₁.data.regs rC))) (c₁.data.regs rS3) (c₁.data.regs rN) ∧
      (execs loopPreB c₁).data.regs regFp = c₁.data.regs regFp ∧
      (execs loopPreB c₁).data.regs regHp = c₁.data.regs regHp ∧
      (execs loopPreB c₁).data.regs rOne = c₁.data.regs rOne ∧
      (execs loopPreB c₁).data.regs rN = c₁.data.regs rN := fun _ => by
    simp [loopPreB, exec, RAMData.set, RAMBinOp.eval, rA, rOne, rC, rN, rX, rRs, rS3, regFp, regHp]
  obtain ⟨m2, fp2, hp2, o2, n2⟩ := hB (execs (loopPreA K dst) c)
  have hfp1 : c.data.regs regFp + dst + 1 = c.data.regs regFp + (dst + 1) := by omega
  rw [m2, m1, s3_1, a1, o1, n1, c1, rs1, hfp1,
    show c.data.regs regFp + (dst + 1) + 1 + 1 + 1 = c.data.regs regFp + (dst + 4) by omega,
    show c.data.regs regFp + (dst + 1) + 1 + 1 = c.data.regs regFp + (dst + 3) by omega,
    show c.data.regs regFp + (dst + 1) + 1 = c.data.regs regFp + (dst + 2) by omega]
  exact ⟨upd4_slots c.data.mem _ dst _ _ _ _, fp2.trans fp1, hp2.trans hp1, o2.trans o1, n2.trans n1⟩

private theorem loopPre_safe {w : Nat} (K dst : Nat) (c : RAMCfg numRegs)
    (hK : Fits w K) (hd : Fits w (dst + 4)) (ha : Fits w (c.data.regs regFp + (dst + 4)))
    (hh : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))
    (hc0 : 0 < K - (K - c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))) →
      Fits w (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1)))
    (h1 : Fits w 1) : SafeAll w (loopPre K dst) c := by
  have hw0 : w ≠ 0 := by rintro rfl; simp [Fits] at h1
  rw [loopPre, safeAll_append]
  obtain ⟨-, -, -, o1, -, a1, -, c1, rs1⟩ := loopPreA_facts K dst c
  have hfp1 : c.data.regs regFp + dst + 1 = c.data.regs regFp + (dst + 1) := by omega
  constructor
  · have hdiv := div_self_le_one (K - (K - c.data.mem (c.data.mem (c.data.regs regFp + dst + 1))))
    simp only [Fits, regFp] at hK hd ha hh h1 hfp1 hdiv
    simp [loopPreA, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
      rA, rOne, rC, rN, rT, rRs, rKr, rH, rS3, regFp, Fits, hw0]
    (repeat' apply And.intro) <;> omega
  · have hmul : Fits w ((execs (loopPreA K dst) c).data.regs rRs * (execs (loopPreA K dst) c).data.regs rC) := by
      rw [rs1, c1, hfp1]; unfold Fits at h1 hc0 ⊢; exact mask_mul_lt (by omega) hc0
    have ha' : Fits w ((execs (loopPreA K dst) c).data.regs rA + 3) := by rw [a1]; unfold Fits at ha ⊢; omega
    simp only [Fits, rA, rOne, rRs, rC] at hmul ha' o1
    simp [loopPreB, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
      rA, rOne, rC, rN, rX, rRs, rS3, Fits, o1]
    exact ⟨hmul, by omega, by omega, by omega⟩

private theorem loopPostA1_facts (dst : Nat) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp; let c₁ := execs (loopPostA1 dst) c
    c₁.data.mem = c.data.mem ∧ c₁.data.regs regFp = fp ∧ c₁.data.regs regHp = c.data.regs regHp ∧
    c₁.data.regs rOne = 1 ∧ c₁.data.regs rH = fp + (dst + 2) ∧
    c₁.data.regs rS3 = fp + (dst + 2) + 1 ∧ c₁.data.regs rS4 = fp + (dst + 2) + 1 + 1 ∧
    c₁.data.regs rN = c.data.mem (fp + (dst + 2)) ∧
    c₁.data.regs rC = c.data.mem (fp + (dst + 2) + 1) ∧
    c₁.data.regs rBf = c.data.mem (fp + (dst + 2) + 1 + 1 + 1) := by
  simp [loopPostA1, exec, RAMData.set, RAMBinOp.eval, rA, rOne, rBf, rC, rN, rH, rS3, rS4, regFp, regHp]

private theorem loopPostA2_facts (isFind : Bool) (c : RAMCfg numRegs) :
    let one := c.data.regs rOne; let n := c.data.regs rN; let cur := c.data.regs rC
    let bf := c.data.regs rBf; let n' := (n - one) * (one - bf); let nxt := c.data.mem (cur + one)
    let c₂ := execs (loopPostA2 isFind) c
    c₂.data.mem = c.data.mem ∧ c₂.data.regs regFp = c.data.regs regFp ∧
    c₂.data.regs regHp = c.data.regs regHp ∧ c₂.data.regs rOne = one ∧
    c₂.data.regs rH = c.data.regs rH ∧ c₂.data.regs rS3 = c.data.regs rS3 ∧
    c₂.data.regs rS4 = c.data.regs rS4 ∧ c₂.data.regs rN = n' ∧ c₂.data.regs rC = nxt ∧
    c₂.data.regs rX = c.data.mem ((n' / n') * nxt) ∧
    c₂.data.regs rRs = bf * (if isFind then cur else one) := by
  cases isFind <;>
    simp [loopPostA2, exec, RAMData.set, RAMBinOp.eval, rOne, rBf, rC, rN, rT, rX, rRs, rH, rS3, rS4, regFp, regHp]

private theorem loopPost_facts (isFind : Bool) (dst : Nat) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp; let n := c.data.mem (fp + (dst + 2))
    let cur := c.data.mem (fp + (dst + 3)); let bf := c.data.mem (fp + (dst + 5))
    let n' := (n - 1) * (1 - bf); let nxt := c.data.mem (cur + 1)
    let c' := execs (loopPost isFind dst) c
    (c'.data.mem (fp + dst) = bf * (if isFind then cur else 1) ∧ c'.data.mem (fp + (dst + 2)) = n' ∧
     c'.data.mem (fp + (dst + 3)) = nxt ∧ c'.data.mem (fp + (dst + 4)) = c.data.mem ((n' / n') * nxt) ∧
     ∀ a, (a < fp + dst ∨ fp + dst + 5 ≤ a) → c'.data.mem a = c.data.mem a) ∧
    c'.data.regs regFp = fp ∧ c'.data.regs regHp = c.data.regs regHp ∧
    c'.data.regs rOne = 1 ∧ c'.data.regs rN = n' := by
  dsimp only; rw [loopPost, execs_append, execs_append]
  obtain ⟨m1, fp1, hp1, o1, h1, s3_1, s4_1, n1, c1, bf1⟩ := loopPostA1_facts dst c
  obtain ⟨m2, fp2, hp2, o2, h2, s3_2, s4_2, n2, c2, x2, rs2⟩ := loopPostA2_facts isFind (execs (loopPostA1 dst) c)
  have hB : ∀ c₂ : RAMCfg numRegs,
      (execs (loopPostB dst) c₂).data.mem = Function.update (Function.update (Function.update
        (Function.update c₂.data.mem (c₂.data.regs rH) (c₂.data.regs rN))
        (c₂.data.regs rS3) (c₂.data.regs rC)) (c₂.data.regs rS4) (c₂.data.regs rX))
        (c₂.data.regs regFp + dst) (c₂.data.regs rRs) ∧
      (execs (loopPostB dst) c₂).data.regs regFp = c₂.data.regs regFp ∧
      (execs (loopPostB dst) c₂).data.regs regHp = c₂.data.regs regHp ∧
      (execs (loopPostB dst) c₂).data.regs rOne = c₂.data.regs rOne ∧
      (execs (loopPostB dst) c₂).data.regs rN = c₂.data.regs rN := fun _ => by
    simp [loopPostB, exec, RAMData.set, RAMBinOp.eval, rA, rOne, rC, rN, rX, rRs, rH, rS3, rS4, regFp, regHp]
  obtain ⟨m3, fp3, hp3, o3, n3⟩ := hB (execs (loopPostA2 isFind) (execs (loopPostA1 dst) c))
  rw [n1, o1, bf1] at n2; rw [c1, o1] at c2; rw [m1, n1, o1, bf1, c1] at x2; rw [bf1, c1, o1] at rs2
  rw [m3, m2, m1, fp2, fp1, h2, h1, s3_2, s3_1, s4_2, s4_1, n2, c2, x2, rs2,
    show c.data.regs regFp + (dst + 2) + 1 + 1 + 1 = c.data.regs regFp + (dst + 5) by omega,
    show c.data.regs regFp + (dst + 2) + 1 + 1 = c.data.regs regFp + (dst + 4) by omega,
    show c.data.regs regFp + (dst + 2) + 1 = c.data.regs regFp + (dst + 3) by omega]
  exact ⟨upd4_slots c.data.mem _ dst _ _ _ _, fp3.trans (fp2.trans fp1), hp3.trans (hp2.trans hp1),
    o3.trans (o2.trans o1), by rw [n3, n2, show c.data.regs regFp + (dst + 2) + 1 + 1 + 1 = c.data.regs regFp + (dst + 5) by omega]⟩

private theorem loopPost_safe {w : Nat} (isFind : Bool) (dst : Nat) (c : RAMCfg numRegs)
    (hd : Fits w (dst + 5)) (ha : Fits w (c.data.regs regFp + (dst + 5)))
    (hn : Fits w (c.data.mem (c.data.regs regFp + (dst + 2))))
    (hcur : Fits w (c.data.mem (c.data.regs regFp + (dst + 3)) + 1))
    (hbf : c.data.mem (c.data.regs regFp + (dst + 5)) = 0 ∨ c.data.mem (c.data.regs regFp + (dst + 5)) = 1)
    (hnxt : 0 < (c.data.mem (c.data.regs regFp + (dst + 2)) - 1) * (1 - c.data.mem (c.data.regs regFp + (dst + 5))) →
      Fits w (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 3)) + 1)))
    (h1 : Fits w 1) : SafeAll w (loopPost isFind dst) c := by
  rw [loopPost, List.append_assoc, safeAll_append, safeAll_append]
  obtain ⟨m1, fp1, -, o1, -, -, -, n1, c1, bf1⟩ := loopPostA1_facts dst c
  obtain ⟨-, fp2, -⟩ := loopPostA2_facts isFind (execs (loopPostA1 dst) c)
  have h3e : c.data.regs regFp + (dst + 2) + 1 = c.data.regs regFp + (dst + 3) := by omega
  have h5e : c.data.regs regFp + (dst + 2) + 1 + 1 + 1 = c.data.regs regFp + (dst + 5) := by omega
  rw [h3e] at c1; rw [h5e] at bf1
  refine ⟨?_, ?_, ?_⟩
  · have hw0 : w ≠ 0 := by rintro rfl; simp [Fits] at h1
    simp only [Fits, regFp] at hd ha h1
    simp [loopPostA1, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
      rA, rOne, rBf, rC, rN, rH, rS3, rS4, regFp, Fits, hw0]
    (repeat' apply And.intro) <;> omega
  · set c₁ := execs (loopPostA1 dst) c
    have hdiv := div_self_le_one ((c₁.data.regs rN - 1) * (1 - c₁.data.regs rBf))
    have hmul : ((c₁.data.regs rN - 1) * (1 - c₁.data.regs rBf) /
        ((c₁.data.regs rN - 1) * (1 - c₁.data.regs rBf))) * c₁.data.mem (c₁.data.regs rC + 1) < 2 ^ w := by
      unfold Fits at h1 hnxt; exact mask_mul_lt (by omega) (by rw [m1, n1, bf1, c1]; exact hnxt)
    have hn' : Fits w (c₁.data.regs rN) := by rw [n1]; exact hn
    have hc' : Fits w (c₁.data.regs rC + 1) := by rw [c1]; exact hcur
    have hbf' : c₁.data.regs rBf = 0 ∨ c₁.data.regs rBf = 1 := by rw [bf1]; exact hbf
    simp only [Fits, rOne, rN, rC, rBf] at o1 hn' hc' hbf' h1 hdiv hmul
    cases isFind <;>
      · simp [loopPostA2, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
          rOne, rBf, rC, rN, rT, rX, rRs, Fits, o1]
        rcases hbf' with hb0 | hb0 <;> rw [hb0] at hdiv hmul ⊢ <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hmul⟩
  · have hd' : Fits w dst := by unfold Fits at hd ⊢; omega
    have hf' : Fits w ((execs (loopPostA2 isFind) (execs (loopPostA1 dst) c)).data.regs regFp + dst) := by
      rw [fp2, fp1]; unfold Fits at ha ⊢; omega
    simp only [Fits, regFp] at hd' hf'
    simp [loopPostB, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
      rA, rC, rN, rX, rRs, rH, rS3, rS4, regFp, Fits]; omega

end Straight

section LoopGlue

private theorem JSpec_map {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o len t : Nat} {α β : Type} {Pre : RAMCfg r → Prop}
    {D : RAMCfg r → α → RAMCfg r → Prop}
    {F : RAMCfg r → OracleComp (unifSpec + spec) (Option (α × RAMCfg r))}
    (g : α → β) (h : JSpec (spec := spec) w M p o len Pre D t F) :
    JSpec (spec := spec) w M p o len Pre (fun c b c' => ∃ a, g a = b ∧ D c a c') t
      (fun c => Option.map (fun ac => (g ac.1, ac.2)) <$> F c) where
  run c hpc hc Td hTd := by rw [h.run c hpc hc Td hTd, Functor.map_map]; congr 1; funext o'; cases o' <;> rfl
  post c hpc hc b c' hb := by
    rw [support_map] at hb; obtain ⟨_ | ⟨a, c''⟩, ho', he⟩ := hb
    · cases he
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he; obtain ⟨h1, h2, h3⟩ := h.post c hpc hc a c'' ho'; exact ⟨h1, h2, a, rfl, h3⟩

private theorem loopT_congr {t₁ t₂ : Nat → Nat} :
    ∀ {K : Nat}, (∀ k < K, t₁ k = t₂ k) → loopT t₁ K = loopT t₂ K
  | 0, _ => rfl
  | K + 1, h => by simp only [loopT]; rw [h K (Nat.lt_succ_self K), loopT_congr (fun k hk => h k (Nat.lt_succ_of_lt hk))]

@[expose] def bodyT {α : Type} (h : α → Nat) (L : List α) (k : Nat) : Nat :=
  match L[L.length - (k + 1)]? with | some x => h x + 24 | none => 24

theorem loopT_bodyT {α : Type} (h : α → Nat) :
    ∀ L : List α, loopT (bodyT h L) L.length = 1 + (L.map (fun x => h x + 26)).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.length_cons, loopT, List.map_cons, List.sum_cons]
    have htl : loopT (bodyT h (x :: xs)) xs.length = loopT (bodyT h xs) xs.length :=
      loopT_congr fun k hk => by
        simp only [bodyT, List.length_cons]
        rw [show xs.length + 1 - (k + 1) = (xs.length - (k + 1)) + 1 by omega]; rfl
    rw [show bodyT h (x :: xs) xs.length = h x + 24 by simp [bodyT], htl, loopT_bodyT h xs]; omega

@[expose] def stepFB {ι : Type} {spec : OracleSpec ι} {r : Nat} {α : Type}
    (Fp : α → RAMCfg r → OracleComp (unifSpec + spec) (Option (Bool × RAMCfg r)))
    (post : RAMCfg r → RAMCfg r) :
    List α × Option α → RAMCfg r → OracleComp (unifSpec + spec) (Option ((List α × Option α) × RAMCfg r))
  | (x :: xs, _), c => obind (Fp x c) (fun bc => pure (some ((xs, if bc.1 then some x else none), post bc.2)))
  | ([], r0), c => pure (some (([], r0), post c))

@[expose] def loopMdl {ι : Type} {spec : OracleSpec ι} {r : Nat} {α : Type} (o lb : Nat)
    (Fp : α → RAMCfg r → OracleComp (unifSpec + spec) (Option (Bool × RAMCfg r)))
    (post : RAMCfg r → RAMCfg r) :
    List α → RAMCfg r → OracleComp (unifSpec + spec) (Option (Option α × RAMCfg r))
  | [], c => pure (some (none, goto c (o + lb + 2)))
  | x :: xs, c =>
      obind (Fp x (goto c (o + 1))) (fun bc =>
        if bc.1 then pure (some (some x, goto (goto (post bc.2) o) (o + lb + 2)))
        else loopMdl o lb Fp post xs (goto (post bc.2) o))

private theorem loopJ_eq_loopMdl {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o lb : Nat} {cnd : RAMCond r} {α : Type}
    {Inv : Nat → List α × Option α → RAMCfg r → Prop} {tB : Nat → Nat}
    {Fp : α → RAMCfg r → OracleComp (unifSpec + spec) (Option (Bool × RAMCfg r))}
    {post : RAMCfg r → RAMCfg r}
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (hcndF : ∀ k x xs c, Inv (k + 1) (x :: xs, none) c → condHolds c cnd = false)
    (hcndT : ∀ k xs a c, Inv k (xs, some a) c → condHolds c cnd = true)
    (hB : ∀ k s, JSpec (spec := spec) w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => Inv k s' c') (tB k) (stepFB Fp post s)) :
    ∀ (xs : List α) (c : RAMCfg r), Inv xs.length (xs, none) c →
      Option.map (fun sc => (sc.1.2, sc.2)) <$>
        loopJ o lb cnd (stepFB Fp post) xs.length (xs, none) c = loopMdl o lb Fp post xs c
  | [], _, _ => by simp [loopJ, loopMdl]
  | x :: xs, c, hI => by
    have hc := hcndF xs.length x xs c hI
    simp only [List.length_cons, loopJ, hc, Bool.false_eq_true, ↓reduceIte, stepFB, loopMdl]
    rw [map_obind, obind_pure_comp, obind_map]
    refine obind_congr _ fun bc hbc => ?_
    have hpre : Inv (xs.length + 1) (x :: xs, none) (goto c (o + 1)) ∧
        condHolds (goto c (o + 1)) cnd = false :=
      ⟨hInvData _ _ c _ rfl hI, by rw [condHolds_goto]; exact hc⟩
    have hs' : some ((xs, if bc.1 then some x else none), post bc.2) ∈
        support (stepFB Fp post (x :: xs, none) (goto c (o + 1))) :=
      (mem_support_bind_iff _ _ _).2 ⟨some bc, hbc, by simp⟩
    have hIg := hInvData _ _ (post bc.2) (goto (post bc.2) o) rfl
      ((hB xs.length (x :: xs, none)).post _ rfl hpre _ _ hs').2.2
    cases hb : bc.1
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hIg ⊢
      exact loopJ_eq_loopMdl hInvData hcndF hcndT hB xs (goto (post bc.2) o) hIg
    · simp only [hb, ↓reduceIte] at hIg ⊢
      have hxt : loopJ o lb cnd (stepFB Fp post) xs.length (xs, some x) (goto (post bc.2) o) =
          pure (some ((xs, some x), goto (goto (post bc.2) o) (o + lb + 2))) := by
        cases hlen : xs.length <;> simp [loopJ, hcndT _ _ _ _ hIg]
      rw [hxt]; simp

private theorem guard_loopMdl {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {α : Type} (o lb : Nat)
    (f : α → OracleComp (unifSpec + wireSpec I) Bool)
    (Fp : α → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)))
    (post : RAMCfg numRegs → RAMCfg numRegs)
    (hFp : ∀ x c, Option.map Prod.fst <$> guardRun I A (Fp x c) = (simulateQ (ansGuard I A) (f x)).run) :
    ∀ (xs : List α) (c : RAMCfg numRegs),
      Option.map Prod.fst <$> guardRun I A (loopMdl o lb Fp post xs c) =
        (simulateQ (ansGuard I A) (findML f xs)).run
  | [], _ => by simp [loopMdl, findML]
  | x :: xs, c => by
    simp only [loopMdl]; rw [guardRun_obind, guard_findML_cons]
    refine (map_fst_obind _
      (fun (b : Bool) c₂ => guardRun I A
        (if b then pure (some (some x, goto (goto (post c₂) o) (o + lb + 2)))
         else loopMdl o lb Fp post xs (goto (post c₂) o)))
      (fun (b : Bool) => if b then pure (some (some x)) else (simulateQ (ansGuard I A) (findML f xs)).run)
      fun b c₂ => by
        cases b
        · exact guard_loopMdl A o lb f Fp post hFp xs (goto (post c₂) o)
        · simp [guardRun_pure]).trans ?_
    rw [hFp x (goto c (o + 1))]

export CompIter (mid_frame)

end LoopGlue

section Template

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

@[expose] def LoopMInv {t : Ty S} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (isFind : Bool)
    (f : t.denote → OracleComp (unifSpec + wireSpec I) Bool)
    (Lt : List t.denote) (tp0 : t.denote → Nat) (hb dst room tl : Nat) (c₀ : RAMCfg numRegs)
    (k : Nat) (s : List t.denote × Option t.denote) (c : RAMCfg numRegs) : Prop :=
  let fp := c.data.regs regFp; let hp := c.data.regs regHp; let mem := c.data.mem
  s.1.length = k ∧ (∃ pre, Lt = pre ++ s.1 ∧ Mid dst room (tl + (pre.map tp0).sum) c₀ c) ∧
  c.data.regs rOne = 1 ∧
  match s.2 with
  | none =>
      c.data.regs rN = k ∧ (k = 0 → mem (fp + dst) = 0) ∧ mem (fp + (dst + 2)) = k ∧
      Chain w enc hb hp mem (mem (fp + (dst + 3))) s.1 ∧
      (s.1 ≠ [] → mem (fp + (dst + 4)) = mem (mem (fp + (dst + 3)))) ∧
      (∀ v ∈ gsupp I A (findML f s.1), v ∈ gsupp I A (findML f Lt))
  | some a =>
      c.data.regs rN = 0 ∧ ResRepr w enc isFind hb hp mem (some a) (mem (fp + dst)) ∧
      some a ∈ gsupp I A (findML f Lt)

theorem LoopMInv.data {t : Ty S} {isFind : Bool}
    {f : t.denote → OracleComp (unifSpec + wireSpec I) Bool}
    {Lt : List t.denote} {tp0 : t.denote → Nat} {hb dst room tl k : Nat} {c₀ c c' : RAMCfg numRegs}
    {s : List t.denote × Option t.denote} (hc : c.data = c'.data)
    (h : LoopMInv w enc A isFind f Lt tp0 hb dst room tl c₀ k s c) :
    LoopMInv w enc A isFind f Lt tp0 hb dst room tl c₀ k s c' := by
  unfold LoopMInv Mid at h ⊢; rw [← hc]; exact h

theorem loopM_init {Γ : List (Ty S)} {t : Ty S} (isFind : Bool)
    (f : t.denote → OracleComp (unifSpec + wireSpec I) Bool) (tp0 : t.denote → Nat)
    {ρ : Env Γ} {offs : Slots} {L0 : List t.denote} {K hb dst room tl Td : Nat}
    {c₀ c₁ : RAMCfg numRegs} (hroom : 6 ≤ room) (htl : tl ≤ Td) (hK : Fits w K)
    (hP : FramePre w enc ρ offs hb dst room Td c₀)
    (hd : FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) tl c₀ L0 c₁) :
    SafeAll w (loopPre K dst) c₁ ∧
      LoopMInv w enc A isFind f (L0.take K) tp0 hb dst room tl c₀ (L0.take K).length
        (L0.take K, none) (execs (loopPre K dst) c₁) := by
  have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
  obtain ⟨hf, hh, hb0, hw, hbh⟩ := pre_fits (pre_of_mid hP hm htl le_rfl le_rfl)
  have hhpF := hh 0 (Nat.zero_le _); have h1 : Fits w 1 := by unfold Fits at hhpF ⊢; omega
  have hrL := disc_repr hd
  have hn0' : K - (K - c₁.data.mem (c₁.data.mem (c₁.data.regs regFp + (dst + 1)))) = (L0.take K).length := by
    rw [hrL.2.2.2.1, List.length_take]; omega
  have hch0 := Chain.take K (Chain.of_repr_list hrL)
  obtain ⟨⟨m0, m2, m3, m4, mout⟩, fp2, hp2, o2, n2⟩ := loopPre_facts K dst c₁
  have hAg : AgreeOn hb (c₁.data.regs regHp) c₁.data.mem (execs (loopPre K dst) c₁).data.mem :=
    fun a _ _ => mout a (Or.inr (by omega))
  refine ⟨loopPre_safe K dst c₁ hK (hf 4 (by omega)).1 (hf 4 (by omega)).2
    (by have := hrL.2.2.1; unfold Fits at hhpF ⊢; omega) (fun hp => by
      rcases hLk : L0.take K with _ | ⟨x, xs⟩
      · rw [hn0', hLk] at hp; simp at hp
      · rw [hLk] at hch0; have := hch0.2.1; unfold Fits at hhpF ⊢; omega) h1,
    rfl, ⟨[], rfl, by simpa using mid_frame hm fp2 hp2 (fun a ha => mout a (by omega))⟩, o2,
    by rw [n2, hn0'], fun hk0 => by rw [fp2, m0, hn0', hk0], by rw [fp2, m2, hn0'],
    by rw [fp2, m3]; exact Chain.transfer hAg (by rw [hp2]) hch0, fun hne => by
      rw [fp2, m4, m3]; rcases hLk : L0.take K with _ | ⟨x, xs⟩
      · exact absurd hLk hne
      · have hp : 0 < K - (K - c₁.data.mem (c₁.data.mem (c₁.data.regs regFp + (dst + 1)))) := by
          rw [hn0', hLk]; simp
        rw [Nat.div_self hp, Nat.one_mul]; rw [hLk] at hch0
        exact (mout _ (Or.inr (by have := hch0.1; omega))).symm, fun _ hv => hv⟩

theorem loopM_bodyPre {Γ : List (Ty S)} {t : Ty S} {isFind : Bool}
    {f : t.denote → OracleComp (unifSpec + wireSpec I) Bool}
    {Lt : List t.denote} {tp0 : t.denote → Nat} {ρ : Env Γ} {offs : Slots}
    {x : t.denote} {xs : List t.denote} {hb dst room tl Td k : Nat} {c₀ c : RAMCfg numRegs}
    (hroom : 6 ≤ room) (hTd : tl + (Lt.map tp0).sum ≤ Td)
    (hP : FramePre w enc ρ offs hb dst room Td c₀)
    (hI : LoopMInv w enc A isFind f Lt tp0 hb dst room tl c₀ (k + 1) (x :: xs, none) c)
    (hv : ValFitsW w enc t x) :
    FramePre w enc (.cons x ρ) ((dst + 4) :: offs) hb (dst + 5) (room - 5) (tp0 x) c := by
  obtain ⟨-, ⟨pre, hLt, hm⟩, -, -, -, -, hch, hhd, -⟩ := hI
  have : (pre.map tp0).sum + tp0 x ≤ (Lt.map tp0).sum := by rw [hLt]; simp [List.map_append, List.sum_append]
  exact framePre_push1 hP hm (by omega) (by omega) (by omega) (by omega)
    (by rw [hhd (List.cons_ne_nil x xs)]; exact hch.2.2.1) hv

theorem loopM_step {Γ : List (Ty S)} {t : Ty S} (isFind : Bool)
    (f : t.denote → OracleComp (unifSpec + wireSpec I) Bool) (tp0 : t.denote → Nat)
    {Lt : List t.denote} {ρ : Env Γ} {offs : Slots} {x : t.denote} {xs : List t.denote} {b : Bool}
    {K hb dst room tl Td k : Nat} {c₀ c c' : RAMCfg numRegs}
    (hroom : 6 ≤ room) (hTd : tl + (Lt.map tp0).sum ≤ Td) (hK : Fits w K) (hKLt : Lt.length ≤ K)
    (hP : FramePre w enc ρ offs hb dst room Td c₀)
    (hI : LoopMInv w enc A isFind f Lt tp0 hb dst room tl c₀ (k + 1) (x :: xs, none) c)
    (hd : FrameDiscipline w enc .bool hb (dst + 5) (room - 5) (tp0 x) c b c')
    (hbs : b ∈ gsupp I A (f x)) :
    SafeAll w (loopPost isFind dst) c' ∧
      LoopMInv w enc A isFind f Lt tp0 hb dst room tl c₀ k
        (xs, if b then some x else none) (execs (loopPost isFind dst) c') := by
  obtain ⟨hlen, ⟨pre, hLt, hm⟩, -, -, -, hcnt, hch, -, hgs⟩ := hI
  have hxs : xs.length = k := by simp at hlen; exact hlen
  have hsum : (pre.map tp0).sum + tp0 x ≤ (Lt.map tp0).sum := by rw [hLt]; simp [List.map_append, List.sum_append]
  have hkK : k + 1 ≤ K := by
    have : xs.length + 1 ≤ Lt.length := by rw [hLt]; simp
    omega
  have hmb := Mid.ofDisc hd
  have hm1 := hm.trans (hmb.widen (dst := dst) (room := room) (by omega) (by omega))
  obtain ⟨-, -, -, hw_c, hbh_c⟩ := pre_fits (pre_of_mid hP hm (by omega) le_rfl le_rfl)
  obtain ⟨hf', hh', hb0', hw', hbh'⟩ := pre_fits (pre_of_mid hP hm1 (by omega) le_rfl le_rfl)
  have hhpF' := hh' 0 (Nat.zero_le _); have h1 : Fits w 1 := by unfold Fits at hhpF' ⊢; omega
  have hcnt' : c'.data.mem (c'.data.regs regFp + (dst + 2)) = k + 1 := by
    rw [hmb.1, hmb.2.2.2 _ (by omega) (Or.inl (by omega)), hcnt]
  let cur := c.data.mem (c.data.regs regFp + (dst + 3))
  have hcur' : c'.data.mem (c'.data.regs regFp + (dst + 3)) = cur := by
    rw [hmb.1, hmb.2.2.2 _ (by omega) (Or.inl (by omega))]
  obtain ⟨hc1, hc2, hrx', hch_xs'⟩ := Chain.transfer (fun a _ ha2 => hmb.2.2.2 a ha2 (Or.inr (by omega))) hmb.2.1 hch
  have hbf' : c'.data.mem (c'.data.regs regFp + (dst + 5)) = if b then 1 else 0 := disc_repr hd
  have hsafe : SafeAll w (loopPost isFind dst) c' :=
    loopPost_safe isFind dst c' (hf' 5 (by omega)).1 (hf' 5 (by omega)).2
      (by rw [hcnt']; unfold Fits at hK ⊢; omega) (by rw [hcur']; unfold Fits at hhpF' ⊢; omega)
      (by rw [hbf']; cases b <;> simp) (fun hp => by
        rw [hcnt', hbf'] at hp; rw [hcur']; cases b
        · rcases hxs_eq : xs with _ | ⟨y, ys⟩
          · simp [hxs_eq] at hxs; rw [← hxs] at hp; simp at hp
          · rw [hxs_eq] at hch_xs'; have := hch_xs'.2.1; unfold Fits at hhpF' ⊢; dsimp only [cur]; omega
        · simp at hp) h1
  obtain ⟨⟨m0, m2, m3, m4, mout⟩, fp2, hp2, o2, n2⟩ := loopPost_facts isFind dst c'
  have hAg2 : AgreeOn hb (c'.data.regs regHp) c'.data.mem (execs (loopPost isFind dst) c').data.mem :=
    fun a _ _ => mout a (Or.inr (by omega))
  refine ⟨hsafe, hxs, ⟨pre ++ [x], by simp [hLt], mid_frame (by simpa [List.map_append, Nat.add_assoc] using hm1)
    fp2 hp2 (fun a ha => mout a (by omega))⟩, o2, ?_⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbf' hbs ⊢
    refine ⟨by rw [n2, hcnt', hbf']; omega, fun _ => by rw [fp2, m0, hbf']; simp,
      by rw [fp2, m2, hcnt', hbf']; omega, by rw [fp2, m3, hcur']; exact Chain.transfer hAg2 (by rw [hp2]) hch_xs',
      fun hne => by
        rw [fp2, m4, m3, hcur', hcnt', hbf']; rcases hxs_eq : xs with _ | ⟨y, ys⟩
        · exact absurd hxs_eq hne
        · have hp : 0 < (k + 1 - 1) * (1 - 0) := by simp [hxs_eq] at hxs; omega
          rw [Nat.div_self hp, Nat.one_mul]; rw [hxs_eq] at hch_xs'
          exact (mout _ (Or.inr (by have := hch_xs'.1; dsimp only [cur]; omega))).symm,
      fun v hv => hgs v (gsupp_findML_false A f hbs hv)⟩
  · simp only [↓reduceIte] at hbf' hbs ⊢
    exact ⟨by rw [n2, hcnt', hbf']; simp,
      by rw [fp2, m0, hbf', hcur', Nat.one_mul]
         exact ResRepr.transfer hAg2 (by rw [hp2]) (ResRepr.some_box isFind hb0' hc1 hc2 hrx'),
      hgs (some x) (gsupp_findML_true A f hbs)⟩

private theorem loopM_exit {t : Ty S} {isFind : Bool}
    {f : t.denote → OracleComp (unifSpec + wireSpec I) Bool}
    {Lt : List t.denote} {tp0 : t.denote → Nat} {hb dst room tl Td k : Nat}
    {c₀ c : RAMCfg numRegs} {s : List t.denote × Option t.denote}
    (hTd : tl + (Lt.map tp0).sum ≤ Td)
    (hI : LoopMInv w enc A isFind f Lt tp0 hb dst room tl c₀ k s c)
    (hex : k = 0 ∨ condHolds c (.lt rN rOne) = true) :
    Mid dst room Td c₀ c ∧ ResRepr w enc isFind hb (c.data.regs regHp) c.data.mem s.2
      (c.data.mem (c₀.data.regs regFp + dst)) ∧ s.2 ∈ gsupp I A (findML f Lt) := by
  rcases s with ⟨xs, _ | a⟩ <;> obtain ⟨hlen, ⟨pre, hLt, hm⟩, ho1, hr⟩ := hI
  · have : (pre.map tp0).sum ≤ (Lt.map tp0).sum := by rw [hLt]; simp [List.map_append, List.sum_append]
    obtain ⟨hrN, hm0, -, -, -, hgs⟩ := hr
    have hk0 : k = 0 := hex.elim id fun hcnd => by simp only [condHolds, decide_eq_true_eq, hrN, ho1] at hcnd; omega
    have hxs0 := List.eq_nil_of_length_eq_zero (hlen.trans hk0); subst hxs0
    exact ⟨hm.mono (by omega), by rw [← hm.1, hm0 hk0]; exact ResRepr.none isFind, hgs none (by simp [gsupp, findML])⟩
  · have : (pre.map tp0).sum ≤ (Lt.map tp0).sum := by rw [hLt]; simp [List.map_append, List.sum_append]
    obtain ⟨-, hres, hgs⟩ := hr; rw [hm.1] at hres; exact ⟨hm.mono (by omega), hres, hgs⟩

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

@[expose] def loopMModel {t : Ty S} (isFind : Bool) (K dst o ll lp : Nat) (Lt : List t.denote)
    (gL : RAMCfg numRegs → RAMCfg numRegs)
    (Fq : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)))
    (c : RAMCfg numRegs) :
    OracleComp (unifSpec + wireSpec I) (Option (Option t.denote × RAMCfg numRegs)) :=
  loopMdl (o + (ll + 21)) (lp + 24) Fq (execs (loopPost isFind dst)) Lt (execs (loopPre K dst) (gL c))

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem loopM_bodyIn {t : Ty S} {isFind : Bool}
    {f : t.denote → OracleComp (unifSpec + wireSpec I) Bool}
    {Lt : List t.denote} {tp0 : t.denote → Nat} {hb dst room tl k : Nat}
    {c₀ c : RAMCfg numRegs} {s : List t.denote × Option t.denote}
    (hI : LoopMInv w enc A isFind f Lt tp0 hb dst room tl c₀ (k + 1) s c)
    (hcnd : condHolds c (.lt rN rOne) = false) :
    ∃ x xs, s = (x :: xs, none) ∧ x ∈ Lt ∧ bodyT tp0 Lt k = tp0 x + 24 := by
  rcases s with ⟨xs, _ | a⟩
  · rcases xs with _ | ⟨x, xs'⟩
    · have := hI.1; simp at this
    · obtain ⟨hlen, ⟨pre, hLt, -⟩, -⟩ := hI
      have hidx : Lt.length - (k + 1) = pre.length := by rw [hLt, List.length_append, hlen]; omega
      refine ⟨x, xs', rfl, by rw [hLt]; simp, ?_⟩
      unfold bodyT; rw [hidx, hLt]; dsimp only; rw [getElem?_middle]
  · obtain ⟨-, -, ho1, hrN, -⟩ := hI; simp [condHolds, hrN, ho1] at hcnd

theorem loopM_body {Γ : List (Ty S)} {t : Ty S} (isFind : Bool) (K : Nat)
    (q : Comp O I (t :: Γ) .bool) (ρ : Env Γ) (offs : Slots) (Lt : List t.denote)
    (tp0 : t.denote → Nat) {hb dst room tl Td oL lp : Nat} {c₀ : RAMCfg numRegs}
    {Fq : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs))}
    (hroom : 6 ≤ room) (hTd : tl + (Lt.map tp0).sum ≤ Td) (hK : Fits w K)
    (hKLt : Lt.length ≤ K) (hP : FramePre w enc ρ offs hb dst room Td c₀)
    (hvLt : ∀ x ∈ Lt, ValFitsW w enc t x) (hfq : ∀ x ∈ Lt, compFitsW w enc A q (.cons x ρ))
    (hJq : ∀ x, JSpec (spec := wireSpec I) w M p (oL + 1) lp
      (fun c => FramePre w enc (.cons x ρ) ((dst + 4) :: offs) hb (dst + 5) (room - 5) (tp0 x) c ∧
        compFitsW w enc A q (.cons x ρ))
      (fun c v c' => FrameDiscipline w enc .bool hb (dst + 5) (room - 5) (tp0 x) c v c' ∧
        v ∈ gsupp I A (wireEval q (.cons x ρ)))
      (tp0 x) (Fq x))
    (hpost : BlockAt p (oL + 1 + lp) (loopPost isFind dst)) :
    ∀ k s, JSpec (spec := wireSpec I) w M p (oL + 1) (lp + 24)
      (fun c => LoopMInv w enc A isFind (fun x => wireEval q (.cons x ρ)) Lt tp0 hb dst room tl
          c₀ (k + 1) s c ∧ condHolds c (.lt rN rOne) = false)
      (fun _ s' c' => LoopMInv w enc A isFind (fun x => wireEval q (.cons x ρ)) Lt tp0 hb dst
          room tl c₀ k s' c')
      (bodyT tp0 Lt k) (stepFB Fq (execs (loopPost isFind dst)) s) := by
  intro k ⟨xs, r⟩
  let f := fun x : t.denote => wireEval q (.cons x ρ)
  have hPostB := straight_det (spec := wireSpec I) (w := w) (M := M) (loopPost isFind dst) hpost
  rw [loopPost_length] at hPostB
  rcases r with _ | a
  · rcases xs with _ | ⟨x, xs'⟩
    · exact JSpec.vacuous fun _ h => by have := h.1.1; simp at this
    · have hxLt : ∀ c, LoopMInv w enc A isFind f Lt tp0 hb dst room tl c₀ (k + 1) (x :: xs', none) c →
          condHolds c (.lt rN rOne) = false → x ∈ Lt ∧ bodyT tp0 Lt k = tp0 x + 24 := fun c hI hc => by
        obtain ⟨_, _, he, hx, hbt⟩ := loopM_bodyIn hI hc
        simp only [Prod.mk.injEq, List.cons.injEq] at he; obtain ⟨⟨rfl, rfl⟩, -⟩ := he; exact ⟨hx, hbt⟩
      have hpreQ : ∀ c, LoopMInv w enc A isFind f Lt tp0 hb dst room tl c₀ (k + 1) (x :: xs', none) c ∧
            condHolds c (.lt rN rOne) = false →
          FramePre w enc (.cons x ρ) ((dst + 4) :: offs) hb (dst + 5) (room - 5) (tp0 x) c ∧
          compFitsW w enc A q (.cons x ρ) := fun c h =>
        let hx := (hxLt c h.1 h.2).1; ⟨loopM_bodyPre hroom hTd hP h.1 (hvLt x hx), hfq x hx⟩
      have hStep := JSpec.bind ((hJq x).mono hpreQ (fun _ _ _ _ h => h) le_rfl)
        (fun b => JSpec.ofDet (xs', if b then some x else none) (execs (loopPost isFind dst)) hPostB)
        (fun _ _ _ _ h _ hd => (loopM_step isFind f tp0 hroom hTd hK hKLt hP h.1 hd.1 hd.2).1)
      refine hStep.mono' (fun _ h => h) ?_ (fun c h => by rw [(hxLt c h.1 h.2).2])
      rintro c _ c' h ⟨b, c₁, -, ⟨hd, hg⟩, -, rfl, rfl, -⟩
      exact (loopM_step isFind f tp0 hroom hTd hK hKLt hP h.1 hd hg).2
  · exact JSpec.vacuous fun _ h => by obtain ⟨⟨-, -, ho1, hrN, -⟩, hcnd⟩ := h; simp [condHolds, hrN, ho1] at hcnd

private theorem loopM_core_of {Γ : List (Ty S)} {t : Ty S} (isFind : Bool)
    (K : Nat) (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool)
    (offs : Slots) (dst room o ll lp : Nat) (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat)
    (hroom : 6 ≤ room) (ρ : Env Γ) (hb : Nat) {gL : RAMCfg numRegs → RAMCfg numRegs}
    {Fq : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs))}
    (hgL : BlockSpec (spec := wireSpec I) w M p o ll
      (fun c => FramePre w enc ρ offs hb (dst + 1) (room - 1) (tl ρ) c ∧ exprFitsW w enc l ρ)
      (fun c c' => c' = gL c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) (tl ρ) c (l.eval ρ) c')
      (tl ρ) (fun c => pure (some (gL c))))
    (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : ∀ x, CompOKGAt w M enc A p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5)
      (room - 5) tq (.cons x ρ) hb (Fq x))
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost isFind dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21)))) :
    let Td := tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)
    let Lt := (l.eval ρ).take K
    let f := fun x : t.denote => wireEval q (.cons x ρ)
    (∀ c, Option.map Prod.fst <$> guardRun I A (loopMModel isFind K dst o ll lp Lt gL Fq c) =
        (simulateQ (ansGuard I A) (findML f Lt)).run) ∧
      JSpec (spec := wireSpec I) w M p o (ll + lp + 47)
        (fun c => FramePre w enc ρ offs hb dst room Td c ∧
          (Fits w K ∧ exprFitsW w enc l ρ ∧ ∀ x ∈ Lt, compFitsW w enc A q (.cons x ρ)))
        (fun c r c' => Mid dst room Td c c' ∧
          ResRepr w enc isFind hb (c'.data.regs regHp) c'.data.mem r
            (c'.data.mem (c.data.regs regFp + dst)) ∧
          r ∈ gsupp I A (findML f Lt))
        Td (loopMModel isFind K dst o ll lp Lt gL Fq) := by
  dsimp only
  let Td := tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)
  let Lt := (l.eval ρ).take K; let tp0 := fun x : t.denote => tq (.cons x ρ)
  let f := fun x : t.denote => wireEval q (.cons x ρ)
  let oL := o + (ll + 21); let lb := lp + 24; let post := execs (loopPost isFind dst)
  refine ⟨fun c => guard_loopMdl A oL lb f Fq post (fun x c' => (hQ x).1 c') Lt _,
    JSpec_ofPointwise_guarded fun c₀ ⟨hP, hK, hfl, hfq⟩ => ?_⟩
  have hTd_sum : tl ρ + (Lt.map tp0).sum ≤ Td := by
    have := sum_map_le_add tp0 26 Lt; dsimp only [Td, Lt, loopX, tp0, Ty.denote] at this ⊢; omega
  have hPreB := straight_det (spec := wireSpec I) (w := w) (M := M) (loopPre K dst) hpre
  rw [loopPre_length] at hPreB
  have hPrefix := seq_det (exprOK_entry (c₀ := c₀) (k := 1) (Tb := Td)
      (Pfit := Fits w K ∧ exprFitsW w enc l ρ ∧ ∀ x ∈ Lt, compFitsW w enc A q (.cons x ρ))
      (by omega) (by dsimp only [Td]; omega) hfl hgL) hPreB
    fun _ _ ⟨rfl, hP', _⟩ hq => (loopM_init (A := A) isFind f tp0 hroom (by dsimp only [Td]; omega) hK hP' hq.2).1
  let Inv := LoopMInv w enc A isFind f Lt tp0 hb dst room (tl ρ) c₀
  have hBody := loopM_body isFind K q ρ offs Lt tp0 hroom hTd_sum hK (by simp [Lt]) hP
    (fun x hx => (exprFitsW_val w enc l ρ hP.2.2.2.2.2.2 hfl).2 x (List.mem_of_mem_take hx))
    hfq (fun x => (hQ x).2) hpost
  have hLoop0 := JSpec_loop (spec := wireSpec I) (w := w) (M := M) (p := p) (o := oL) (lb := lb)
    (K := Lt.length) (cnd := .lt rN rOne) (Inv := Inv) (s0 := fun _ => (Lt, none))
    (tB := bodyT tp0 Lt) (FB := stepFB Fq post) hbr hjmp (fun _ _ _ _ hc h => LoopMInv.data hc h)
    (fun s _ h => by rcases s with ⟨_, _ | _⟩ <;> (obtain ⟨-, -, ho1, hrN, -⟩ := h; simp [condHolds, hrN, ho1]))
    hBody
  have hLoop1 := (JSpec_map Prod.snd hLoop0).congr_F fun c _ hc =>
    loopJ_eq_loopMdl (Inv := Inv) (tB := bodyT tp0 Lt) (fun _ _ _ _ hc' h => LoopMInv.data hc' h)
      (fun _ _ _ _ h => by obtain ⟨-, -, ho1, hrN, -⟩ := h; simp [condHolds, hrN, ho1])
      (fun _ _ _ _ h => by obtain ⟨-, -, ho1, hrN, -⟩ := h; simp [condHolds, hrN, ho1]) hBody Lt c hc
  have hAll := JSpec_pre hPrefix hLoop1 fun _ _ h hq => by
    obtain ⟨rfl, hP', -⟩ := h
    exact (loopM_init (A := A) isFind f tp0 hroom (by dsimp only [Td]; omega) hK hP' hq.1.2).2
  rw [show ll + 21 + (lb + 2) = ll + lp + 47 by dsimp only [lb]; omega, loopT_bodyT] at hAll
  refine hAll.mono (fun _ h => h) ?_ (by dsimp only [Td, Lt, loopX, tp0, Ty.denote]; omega)
  rintro _ _ _ ⟨rfl, -, -⟩ ⟨-, _, rfl, _, c₂, hI, hex, rfl⟩
  exact loopM_exit hTd_sum (LoopMInv.data (goto_data c₂ (oL + lb + 2)).symm hI) hex

@[expose] def findMModel {t : Ty S} (K dst o ll lp : Nat) (Lt : List t.denote)
    (gL : RAMCfg numRegs → RAMCfg numRegs)
    (Fq : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)))
    (c : RAMCfg numRegs) :
    OracleComp (unifSpec + wireSpec I) (Option (Option t.denote × RAMCfg numRegs)) :=
  loopMModel true K dst o ll lp Lt gL Fq c

@[expose] def anyMModel {t : Ty S} (K dst o ll lp : Nat) (Lt : List t.denote)
    (gL : RAMCfg numRegs → RAMCfg numRegs)
    (Fq : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)))
    (c : RAMCfg numRegs) : OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)) :=
  Option.map (fun rc => (rc.1.isSome, rc.2)) <$> loopMModel false K dst o ll lp Lt gL Fq c

theorem CompOKG_findM_of {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Comp O I (t :: Γ) .bool) (offs : Slots) (dst room o ll lp : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 6 ≤ room) (ρ : Env Γ) (hb : Nat)
    {gL : RAMCfg numRegs → RAMCfg numRegs}
    {Fq : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs))}
    (hgL : BlockSpec (spec := wireSpec I) w M p o ll
      (fun c => FramePre w enc ρ offs hb (dst + 1) (room - 1) (tl ρ) c ∧ exprFitsW w enc l ρ)
      (fun c c' => c' = gL c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) (tl ρ) c (l.eval ρ) c')
      (tl ρ) (fun c => pure (some (gL c))))
    (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : ∀ x, CompOKGAt w M enc A p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5)
      (room - 5) tq (.cons x ρ) hb (Fq x))
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost true dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21)))) :
    CompOKGAt w M enc A p o (ll + lp + 47) (Comp.findM K l q) offs dst room
      (fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)) ρ hb
      (findMModel K dst o ll lp ((l.eval ρ).take K) gL Fq) := by
  obtain ⟨hF, hJ⟩ := loopM_core_of true K l q offs dst room o ll lp tl tq hroom ρ hb hgL hpre hbr hQ hpost hjmp
  exact ⟨fun c => by unfold findMModel; rw [hF c]; rfl,
    hJ.mono (fun _ hc => hc) (fun _ _ _ _ ⟨hm, hres, hgs⟩ => ⟨hm.discipline le_rfl hres, hgs⟩) le_rfl⟩

theorem CompOKG_anyM_of {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Comp O I (t :: Γ) .bool) (offs : Slots) (dst room o ll lp : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 6 ≤ room) (ρ : Env Γ) (hb : Nat)
    {gL : RAMCfg numRegs → RAMCfg numRegs}
    {Fq : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs))}
    (hgL : BlockSpec (spec := wireSpec I) w M p o ll
      (fun c => FramePre w enc ρ offs hb (dst + 1) (room - 1) (tl ρ) c ∧ exprFitsW w enc l ρ)
      (fun c c' => c' = gL c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) (tl ρ) c (l.eval ρ) c')
      (tl ρ) (fun c => pure (some (gL c))))
    (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : ∀ x, CompOKGAt w M enc A p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5)
      (room - 5) tq (.cons x ρ) hb (Fq x))
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost false dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21)))) :
    CompOKGAt w M enc A p o (ll + lp + 47) (Comp.anyM K l q) offs dst room
      (fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)) ρ hb
      (anyMModel K dst o ll lp ((l.eval ρ).take K) gL Fq) := by
  obtain ⟨hF, hJ⟩ := loopM_core_of false K l q offs dst room o ll lp tl tq hroom ρ hb hgL hpre hbr hQ hpost hjmp
  exact ⟨fun c => by unfold anyMModel; rw [guardRun_map_fst, hF c]; exact (guard_anyML A _ _).symm,
    (JSpec_map Option.isSome hJ).mono (fun _ hc => hc)
      (by rintro _ _ _ _ ⟨_, rfl, hm, hres, hgs⟩; exact ⟨hm.discipline le_rfl hres, gsupp_anyML A _ hgs⟩) le_rfl⟩

theorem CompOKG_findM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Comp O I (t :: Γ) .bool) (offs : Slots) (dst room o ll lp : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 6 ≤ room)
    (hL : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : CompOKG w M enc A p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5) (room - 5) tq)
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost true dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21)))) :
    CompOKG w M enc A p o (ll + lp + 47) (Comp.findM K l q) offs dst room
      (fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)) := fun ρ hb => by
  obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I); choose Fq hQ' using fun x => hQ (.cons x ρ) hb
  exact ⟨_, CompOKG_findM_of K l q offs dst room o ll lp tl tq hroom ρ hb hgL hpre hbr hQ' hpost hjmp⟩

theorem CompOKG_anyM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Comp O I (t :: Γ) .bool) (offs : Slots) (dst room o ll lp : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 6 ≤ room)
    (hL : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : CompOKG w M enc A p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5) (room - 5) tq)
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost false dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21)))) :
    CompOKG w M enc A p o (ll + lp + 47) (Comp.anyM K l q) offs dst room
      (fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)) := fun ρ hb => by
  obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I); choose Fq hQ' using fun x => hQ (.cons x ρ) hb
  exact ⟨_, CompOKG_anyM_of K l q offs dst room o ll lp tl tq hroom ρ hb hgL hpre hbr hQ' hpost hjmp⟩

end Template

section Gen

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {B : Nat}

@[expose] def codeLoopM (isFind : Bool) (K : Nat) (gl : Gen) (ll : Nat) (gp : Gen) (lp : Nat) : Gen :=
  fun offs dst o =>
    gl offs (dst + 1) o ++ loopPre K dst ++
      [.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)] ++
      gp ((dst + 4) :: offs) (dst + 5) (o + (ll + 21) + 1) ++
      loopPost isFind dst ++ [.jump (o + (ll + 21))]

@[expose] def codeFindM (K : Nat) (gl : Gen) (ll : Nat) (gp : Gen) (lp : Nat) : Gen :=
  codeLoopM true K gl ll gp lp

@[expose] def codeAnyM (K : Nat) (gl : Gen) (ll : Nat) (gp : Gen) (lp : Nat) : Gen :=
  codeLoopM false K gl ll gp lp

theorem codeLoopM_blocks {isFind : Bool} {K ll lp o dst : Nat} {gl gp : Gen} {offs : Slots}
    {p : RAMProgram numRegs} (hlL : ∀ offs dst o, (gl offs dst o).length = ll)
    (hlP : ∀ offs dst o, (gp offs dst o).length = lp)
    (hblk : BlockAt p o (codeLoopM isFind K gl ll gp lp offs dst o)) :
    BlockAt p o (gl offs (dst + 1) o) ∧ BlockAt p (o + ll) (loopPre K dst) ∧
    p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)) ∧
    BlockAt p (o + (ll + 21) + 1) (gp ((dst + 4) :: offs) (dst + 5) (o + (ll + 21) + 1)) ∧
    BlockAt p (o + (ll + 21) + 1 + lp) (loopPost isFind dst) ∧
    p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21))) := by
  simp only [codeLoopM] at hblk
  exact ⟨by blk_get hblk, by blk_get hblk, by blk_get hblk [loopPre_length],
    by blk_get hblk [loopPre_length], by blk_get hblk [loopPre_length],
    by blk_get hblk [loopPre_length, loopPost_length]⟩

theorem loopM_time_le {Γ : List (Ty S)} {t : Ty S} {K cL cP : Nat}
    {tl Xl : Env Γ → Nat} {tq Xp : Env (t :: Γ) → Nat} (L0 : List t.denote) (ρ : Env Γ)
    (hbL : tl ρ ≤ B * cL + Xl ρ) (hbP : ∀ x, tq (.cons x ρ) ≤ B * cP + Xp (.cons x ρ))
    (hB26 : 26 ≤ B) :
    tl ρ + 22 + loopX K L0 (fun x => tq (.cons x ρ) + 26) ≤
      B * (cL + K * (cP + 1) + 1) + (Xl ρ + loopX K L0 (fun x => Xp (.cons x ρ))) := by
  have hlin := sum_map_le_linear (xs := L0.take K) (c := B * cP + B) (f := fun x => tq (.cons x ρ) + 26)
    (g := fun x => Xp (.cons x ρ)) (fun x _ => by have := hbP x; omega)
  have hmul : (L0.take K).length * (B * cP + B) ≤ K * (B * cP + B) := Nat.mul_le_mul_right _ (by simp)
  have hcost : B * (cL + K * (cP + 1) + 1) = B * cL + K * (B * cP + B) + B := by ring
  dsimp only [loopX] at *; omega

theorem genC_findM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Comp O I (t :: Γ) .bool) {gl gp : Gen} {ll rl lp rp : Nat}
    {Xl : Env Γ → Nat} {Xp : Env (t :: Γ) → Nat}
    (hL : GenOK w M enc B gl ll rl Xl l) (hQ : GenOKC w M enc A B gp lp rp Xp q) (hB26 : 26 ≤ B) :
    GenOKC w M enc A B (codeFindM K gl ll gp lp) (ll + lp + 47) (max 6 (max (rl + 1) (rp + 5)))
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.findM K l q) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL; obtain ⟨hlP, tq, hbQ, okQ⟩ := hQ
  refine ⟨fun offs dst o => by simp [codeFindM, codeLoopM, hlL, hlP]; try omega,
    fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26),
    fun ρ => loopM_time_le (l.eval ρ) ρ (hbL ρ) (fun x => hbQ (.cons x ρ)) hB26, fun p offs dst room o hr hblk => ?_⟩
  obtain ⟨bL, bPre, bBr, bQ, bPost, bJmp⟩ := codeLoopM_blocks hlL hlP hblk
  exact CompOKG_findM K l q offs dst room o ll lp tl tq (by omega)
    (okL p offs (dst + 1) (room - 1) o (by omega) bL) bPre bBr
    (okQ p ((dst + 4) :: offs) (dst + 5) (room - 5) (o + (ll + 21) + 1) (by omega) bQ) bPost bJmp

theorem genC_anyM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Comp O I (t :: Γ) .bool) {gl gp : Gen} {ll rl lp rp : Nat}
    {Xl : Env Γ → Nat} {Xp : Env (t :: Γ) → Nat}
    (hL : GenOK w M enc B gl ll rl Xl l) (hQ : GenOKC w M enc A B gp lp rp Xp q) (hB26 : 26 ≤ B) :
    GenOKC w M enc A B (codeAnyM K gl ll gp lp) (ll + lp + 47) (max 6 (max (rl + 1) (rp + 5)))
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.anyM K l q) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL; obtain ⟨hlP, tq, hbQ, okQ⟩ := hQ
  refine ⟨fun offs dst o => by simp [codeAnyM, codeLoopM, hlL, hlP]; try omega,
    fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26),
    fun ρ => loopM_time_le (l.eval ρ) ρ (hbL ρ) (fun x => hbQ (.cons x ρ)) hB26, fun p offs dst room o hr hblk => ?_⟩
  obtain ⟨bL, bPre, bBr, bQ, bPost, bJmp⟩ := codeLoopM_blocks hlL hlP hblk
  exact CompOKG_anyM K l q offs dst room o ll lp tl tq (by omega)
    (okL p offs (dst + 1) (room - 1) o (by omega) bL) bPre bBr
    (okQ p ((dst + 4) :: offs) (dst + 5) (room - 5) (o + (ll + 21) + 1) (by omega) bQ) bPost bJmp

end Gen

section Size

private theorem genW_loopM {N : Nat} (isFind : Bool) (hN : 15 ≤ N) (K : Nat)
    (gl : Gen) (ll rl Ll : Nat) (gp : Gen) (lp rp Lp : Nat)
    (hL : GenW N gl ll rl Ll) (hP : GenW N gp lp rp Lp) :
    GenW N (codeLoopM isFind K gl ll gp lp) (ll + lp + 47) (max 6 (max (rl + 1) (rp + 5)))
      (2 * bits K + 2 + Ll + Lp) := by
  intro offs dst o ho hd hlen
  obtain ⟨l1, w1⟩ := hL offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨l2, w2⟩ := hP ((dst + 4) :: offs) (dst + 5) (o + (ll + 21) + 1) (offs_cons (by omega) ho) (by omega) (by omega)
  have wPre : wideSum N (loopPre K dst) ≤ 2 * bits K + 2 := by
    have heq : loopPre K dst = ([.const rOne 1, .const rS3 dst, .bin .add rS3 regFp rS3,
        .bin .add rA rS3 rOne, .load rH rA, .load rT rH] ++ [.const rKr K, .bin .sub rN rKr rT] ++
        ([.bin .sub rN rKr rN, .bin .add rT rH rOne, .load rC rT, .bin .div rRs rN rN] ++ loopPreB)) := by
      simp [loopPre, loopPreA]
    rw [heq]; refine wideSum_lit hN rKr K ?_ trivial ?_
    · simp only [SmallP, SmallF, and_true]; exact ⟨by omega, by omega⟩
    · simp only [loopPreB, List.cons_append, List.nil_append, SmallP, SmallF, and_true]
  have wPost : wideSum N (loopPost isFind dst) = 0 := wideSum_of_smallP hN <| by
    cases isFind <;> (simp only [loopPost, loopPostA1, loopPostA2, loopPostB, List.cons_append,
      List.nil_append, SmallP, SmallF, true_and, and_true]; exact ⟨by omega, by omega, by omega⟩)
  refine ⟨by simp [codeLoopM, l1, l2]; omega, ?_⟩
  simp only [codeLoopM, wideSum_append, wPost,
    wideSum_branch hN (.lt rN rOne) (t := o + (ll + 21) + (lp + 24) + 2) (by omega),
    wideSum_jump hN (t := o + (ll + 21)) (by omega)]
  omega

theorem genW_findM {N : Nat} (hN : 15 ≤ N) (K : Nat)
    (gl : Gen) (ll rl Ll : Nat) (gp : Gen) (lp rp Lp : Nat)
    (hL : GenW N gl ll rl Ll) (hP : GenW N gp lp rp Lp) :
    GenW N (codeFindM K gl ll gp lp) (ll + lp + 47) (max 6 (max (rl + 1) (rp + 5)))
      (2 * bits K + 2 + Ll + Lp) := genW_loopM true hN K gl ll rl Ll gp lp rp Lp hL hP

theorem genW_anyM {N : Nat} (hN : 15 ≤ N) (K : Nat)
    (gl : Gen) (ll rl Ll : Nat) (gp : Gen) (lp rp Lp : Nat)
    (hL : GenW N gl ll rl Ll) (hP : GenW N gp lp rp Lp) :
    GenW N (codeAnyM K gl ll gp lp) (ll + lp + 47) (max 6 (max (rl + 1) (rp + 5)))
      (2 * bits K + 2 + Ll + Lp) := genW_loopM false hN K gl ll rl Ll gp lp rp Lp hL hP

end Size

end Computational.Proofs.WordRAM.Compile.CompLoops
