/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompIter  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import

/-!
# Shared scaffolding for monadic list loops (`foldM`, `mapM`, `consumeFirstM`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompListLoop

open _root_.MainSecurity (RAMCfg RAMInstr RAMBinOp RAMData Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr bits)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr cellPtr
  EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_transfer
  cellPtr_congr)
open Computational.Proofs.WordRAM.Compile.Compose (Mid pre_of_mid)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits r2 r3 r4 r5 fits_one)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompLoop (loopT)
open Computational.Proofs.WordRAM.Compile.ExprCompile (loopX)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF wideSum_lit)

section Chain

variable {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)

@[expose] def ChainAt (hb hp : Nat) (mem : Nat → Nat) (t : Ty S) (xs : List t.denote)
    (q : Nat) : Prop :=
  ∀ j (hj : j < xs.length),
    hb ≤ cellPtr mem q j ∧ cellPtr mem q j + 2 ≤ hp ∧
    Repr w enc hb hp mem t (xs.get ⟨j, hj⟩) (mem (cellPtr mem q j))

theorem ChainAt.nil {t : Ty S} {hb hp q : Nat} {mem : Nat → Nat} :
    ChainAt w enc hb hp mem t [] q := fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem ChainAt.of_repr_take {t : Ty S} {hb hp xl K : Nat} {mem : Nat → Nat} {l : List t.denote}
    (hr : Repr w enc hb hp mem (.list t) l xl) :
    ChainAt w enc hb hp mem t (l.take K) (mem (xl + 1)) := by
  intro j hj
  have hj' : j < l.length := by rw [List.length_take] at hj; omega
  obtain ⟨h1, h2, h3⟩ := hr.2.2.2.2.2 j hj'
  exact ⟨h1, h2, by simpa [List.getElem_take] using h3⟩

theorem repr_of_chain {t : Ty S} {hb hp xl : Nat} {mem : Nat → Nat} {xs : List t.denote}
    (h0 : 0 < xl) (hbxl : hb ≤ xl) (hxlp : xl + 2 ≤ hp) (hlen : mem xl = xs.length)
    (hfit : Fits w xs.length) (hc : ChainAt w enc hb hp mem t xs (mem (xl + 1))) :
    Repr w enc hb hp mem (.list t) xs xl :=
  ⟨h0, hbxl, hxlp, hlen, hfit, hc⟩

theorem ChainAt.uncons {t : Ty S} {hb hp q : Nat} {mem : Nat → Nat} {x : t.denote}
    {xs : List t.denote} (h : ChainAt w enc hb hp mem t (x :: xs) q) :
    hb ≤ q ∧ q + 2 ≤ hp ∧ Repr w enc hb hp mem t x (mem q) ∧
      ChainAt w enc hb hp mem t xs (mem (q + 1)) := by
  obtain ⟨h1, h2, h3⟩ := h 0 (Nat.zero_lt_succ _)
  exact ⟨by simpa [cellPtr] using h1, by simpa [cellPtr] using h2, by simpa [cellPtr] using h3,
    fun j hj => h (j + 1) (Nat.succ_lt_succ hj)⟩

theorem ChainAt.transfer {t : Ty S} {mem mem' : Nat → Nat} {hb hp hp' q : Nat}
    {xs : List t.denote} (hm : AgreeOn hb hp mem mem') (hhp : hp ≤ hp')
    (hc : ChainAt w enc hb hp mem t xs q) : ChainAt w enc hb hp' mem' t xs q := by
  intro j hj
  have hcp := cellPtr_congr hm q j (fun i hi => ⟨(hc i (by omega)).1, (hc i (by omega)).2.1⟩)
  obtain ⟨h1, h2, h3⟩ := hc j hj
  rw [hcp, hm _ h1 (by omega)]
  exact ⟨h1, by omega, Repr_transfer w enc hm hhp t _ _ h3⟩

theorem ChainAt.mono {t : Ty S} (mem : Nat → Nat) {hb hp hp' q : Nat} {xs : List t.denote}
    (hhp : hp ≤ hp') (hc : ChainAt w enc hb hp mem t xs q) :
    ChainAt w enc hb hp' mem t xs q :=
  ChainAt.transfer w enc (fun _ _ _ => rfl) hhp hc

theorem ChainAt.stable {t : Ty S} {mem mem' : Nat → Nat} {hb hp q : Nat} {xs : List t.denote}
    (hm : AgreeOn hb hp mem mem') (hc : ChainAt w enc hb hp mem t xs q) :
    ChainAt w enc hb hp mem' t xs q :=
  ChainAt.transfer w enc hm le_rfl hc

theorem ChainAt.update {t : Ty S} {mem : Nat → Nat} {hb hp a v q : Nat} {xs : List t.denote}
    (ha : a < hb ∨ hp ≤ a) (hc : ChainAt w enc hb hp mem t xs q) :
    ChainAt w enc hb hp (Function.update mem a v) t xs q :=
  ChainAt.stable w enc (AgreeOn.update ha) hc

theorem chain_keep {t : Ty S} {hb curSlot dst' room' s : Nat} {c₁ c₂ : RAMCfg numRegs}
    {xs : List t.denote} (hcur : curSlot < dst')
    (hbj : c₁.data.regs regFp + dst' + room' ≤ hb) (hbh : hb ≤ c₁.data.regs regHp)
    (hm : Mid dst' room' s c₁ c₂)
    (hc : ChainAt w enc hb (c₁.data.regs regHp) c₁.data.mem t xs
      (c₁.data.mem (c₁.data.regs regFp + curSlot))) :
    ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t xs
      (c₂.data.mem (c₂.data.regs regFp + curSlot)) := by
  obtain ⟨h1, h2, -, h4⟩ := hm
  rw [h1, h4 _ (by omega) (Or.inl (by omega))]
  exact ChainAt.transfer w enc (fun a _ ha2 => h4 a ha2 (Or.inr (by omega))) h2 hc

end Chain

section ListLoopAlg

theorem drop_sub_succ {α : Type} (L : List α) {k : Nat} (hk : k + 1 ≤ L.length) :
    L.drop (L.length - (k + 1)) =
      L[L.length - (k + 1)]'(by omega) :: L.drop (L.length - k) := by
  rw [List.drop_eq_getElem_cons (by omega)]; congr 1; congr 1; omega

theorem take_sub_succ {α : Type} (L : List α) {k : Nat} (hk : k + 1 ≤ L.length) :
    L.take (L.length - k) =
      L.take (L.length - (k + 1)) ++ [L[L.length - (k + 1)]'(by omega)] := by
  rw [show L.length - k = (L.length - (k + 1)) + 1 by omega, List.take_add_one,
    List.getElem?_eq_getElem (by omega)]
  simp

theorem take_K_elem {α : Type} (l : List α) (K j : Nat) (hj : j < (l.take K).length) :
    j < K ∧ l[j]? = some ((l.take K)[j]'hj) ∧ ((l.take K)[j]'hj) ∈ l.take K ∧
      (l.take K).take j = l.take j := by
  have hlen : (l.take K).length = min K l.length := List.length_take
  exact ⟨by omega, by rw [List.getElem?_eq_getElem (by omega), List.getElem_take],
    List.getElem_mem hj, by rw [List.take_take, Nat.min_eq_left (by omega)]⟩

theorem valFitsW_of_mem_take {S : Sig} {O : Ops S} (w : Nat)
    (enc : (b : S.Base) → S.den b → List Bool) {Γ : List (Ty S)} {t : Ty S}
    {l : Expr O Γ (.list t)} {ρ : Env Γ} {K : Nat} {x : t.denote}
    (hρ : EnvFitsW w enc ρ) (hl : exprFitsW w enc l ρ) (hx : x ∈ (l.eval ρ).take K) :
    ValFitsW w enc t x :=
  (exprFitsW_val w enc l ρ hρ hl).2 x (List.mem_of_mem_take hx)

@[expose] def roundTime {α : Type} (L : List α) (f : α → Nat) (ovh k : Nat) : Nat :=
  match L.drop (L.length - (k + 1)) with
  | x :: _ => f x + ovh
  | [] => ovh

private theorem loopT_roundTime_aux {α : Type} (L : List α) (f : α → Nat) (ovh : Nat) :
    ∀ m, m ≤ L.length →
      loopT (roundTime L f ovh) m =
        1 + m * (ovh + 2) + ((L.drop (L.length - m)).map f).sum
  | 0, _ => by simp [loopT]
  | m + 1, hm => by
    rw [loopT, loopT_roundTime_aux L f ovh m (by omega)]
    simp only [roundTime, drop_sub_succ L hm, List.map_cons, List.sum_cons, Nat.succ_mul]
    omega

theorem loopT_loopX {α : Type} (K : Nat) (l : List α) (f : α → Nat) (ovh : Nat) :
    loopT (roundTime (l.take K) f ovh) (l.take K).length =
      1 + (l.take K).length * (ovh + 2) + loopX K l f := by
  simpa [loopX] using loopT_roundTime_aux (l.take K) f ovh (l.take K).length le_rfl

end ListLoopAlg

section Straight

@[expose] def listLoopInit (K curSlot cntSlot : Nat) : List (RAMInstr numRegs) :=
  [.const r4 curSlot, .bin .add r4 regFp r4, .load r5 r4,
   .load r2 r5, .const r3 1, .bin .add r5 r5 r3, .load r5 r5, .store r4 r5,
   .const r5 K, .bin .sub r3 r2 r5, .bin .sub r2 r2 r3,
   .const r4 cntSlot, .bin .add r4 regFp r4, .store r4 r2, .const r3 0]

@[simp] theorem listLoopInit_length (K curSlot cntSlot : Nat) :
    (listLoopInit K curSlot cntSlot).length = 15 := rfl

@[expose] def stepCursor (curSlot elemSlot : Nat) : List (RAMInstr numRegs) :=
  [.const r4 curSlot, .bin .add r4 regFp r4, .load r2 r4,
   .load r3 r2, .const r5 1, .bin .add r2 r2 r5, .load r2 r2, .store r4 r2,
   .const r4 elemSlot, .bin .add r4 regFp r4, .store r4 r3]

@[simp] theorem stepCursor_length (curSlot elemSlot : Nat) :
    (stepCursor curSlot elemSlot).length = 11 := rfl

@[expose] def cntDec (cntSlot : Nat) : List (RAMInstr numRegs) :=
  [.const r4 cntSlot, .bin .add r4 regFp r4, .load r2 r4,
   .const r3 1, .bin .sub r2 r2 r3, .store r4 r2, .const r3 0]

@[simp] theorem cntDec_length (cntSlot : Nat) : (cntDec cntSlot).length = 7 := rfl

theorem cntDec_facts (cntSlot : Nat) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp
    let k := c.data.mem (fp + cntSlot)
    (execs (cntDec cntSlot) c).data.mem = Function.update c.data.mem (fp + cntSlot) (k - 1) ∧
    (execs (cntDec cntSlot) c).data.regs regFp = fp ∧
    (execs (cntDec cntSlot) c).data.regs regHp = c.data.regs regHp ∧
    (execs (cntDec cntSlot) c).data.regs r2 = k - 1 ∧
    (execs (cntDec cntSlot) c).data.regs r3 = 0 := by
  simp [cntDec, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4, regFp, regHp]

theorem cntDec_safe {w : Nat} (cntSlot : Nat) (c : RAMCfg numRegs)
    (hc : Fits w cntSlot) (ha : Fits w (c.data.regs regFp + cntSlot))
    (h1 : Fits w 1) (hv : Fits w (c.data.mem (c.data.regs regFp + cntSlot))) :
    SafeAll w (cntDec cntSlot) c := by
  have h0 : Fits w 0 := by unfold Fits at h1 ⊢; omega
  have hs : Fits w (c.data.mem (c.data.regs regFp + cntSlot) - 1) := by unfold Fits at hv ⊢; omega
  simp only [regFp] at ha hs
  simp [cntDec, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4, regFp,
    hc, ha, h1, h0, hs]

theorem wideSum_listLoopInit {N K curSlot cntSlot : Nat} (hN : 15 ≤ N)
    (hcur : curSlot ≤ N) (hcnt : cntSlot ≤ N) :
    wideSum N (listLoopInit K curSlot cntSlot) ≤ 2 * bits K + 2 := by
  have e : listLoopInit K curSlot cntSlot =
      [.const r4 curSlot, .bin .add r4 regFp r4, .load r5 r4,
       .load r2 r5, .const r3 1, .bin .add r5 r5 r3, .load r5 r5, .store r4 r5] ++
      [RAMInstr.const r5 K, .bin .sub r3 r2 r5] ++
      [.bin .sub r2 r2 r3,
       .const r4 cntSlot, .bin .add r4 regFp r4, .store r4 r2, .const r3 0] := rfl
  rw [e]
  refine wideSum_lit hN r5 K ?_ trivial ?_ <;>
    (simp only [SmallP, SmallF, true_and, and_true]; omega)

theorem sp_stepCursor {N curSlot elemSlot : Nat} (h1 : 1 ≤ N) (hcur : curSlot ≤ N)
    (helem : elemSlot ≤ N) : SmallP N (stepCursor curSlot elemSlot) := by
  simp only [stepCursor, SmallP, SmallF, true_and, and_true]; omega

theorem sp_cntDec {N cntSlot : Nat} (h1 : 1 ≤ N) (hcnt : cntSlot ≤ N) :
    SmallP N (cntDec cntSlot) := by
  simp only [cntDec, SmallP, SmallF, true_and, and_true]; omega

end Straight

section Transitions

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

private theorem twoSlot_mem {s1 s2 dst room s hb v1 v2 : Nat} {c₀ c c' : RAMCfg numRegs}
    (hs1 : dst ≤ s1 ∧ s1 < dst + room) (hs2 : dst ≤ s2 ∧ s2 < dst + room)
    (hwb : c.data.regs regFp + dst + room ≤ hb) (hm : Mid dst room s c₀ c)
    (hmem : c'.data.mem =
      Function.update (Function.update c.data.mem (c.data.regs regFp + s1) v1)
        (c.data.regs regFp + s2) v2)
    (hfp : c'.data.regs regFp = c.data.regs regFp)
    (hhp : c'.data.regs regHp = c.data.regs regHp) :
    Mid dst room s c₀ c' ∧ AgreeOn hb (c.data.regs regHp) c.data.mem c'.data.mem ∧
    ∀ a, a ≠ c.data.regs regFp + s1 → a ≠ c.data.regs regFp + s2 →
      c'.data.mem a = c.data.mem a := by
  have hoth : ∀ a, a ≠ c.data.regs regFp + s1 → a ≠ c.data.regs regFp + s2 →
      c'.data.mem a = c.data.mem a := fun a h1 h2 => by
    rw [hmem, Function.update_of_ne h2, Function.update_of_ne h1]
  obtain ⟨m1, m2, m3, m4⟩ := hm
  exact ⟨⟨hfp.trans m1, by omega, by omega, fun a ha hwin => by
      rw [hoth a (by omega) (by omega), m4 a ha hwin]⟩,
    fun a ha1 _ => hoth a (by omega) (by omega), hoth⟩

theorem listLoopInit_chain {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} {offs : Slots}
    {l : List t.denote} {K curSlot cntSlot hb dst room s T : Nat} {c₀ c : RAMCfg numRegs}
    (hK : Fits w K) (hs : s ≤ T)
    (hcur1 : dst ≤ curSlot) (hcur2 : curSlot < dst + room)
    (hcnt1 : dst ≤ cntSlot) (hcnt2 : cntSlot < dst + room) (hne : curSlot ≠ cntSlot)
    (hP : FramePre w enc ρ offs hb dst room T c₀) (hm : Mid dst room s c₀ c)
    (hr : Repr w enc hb (c.data.regs regHp) c.data.mem (.list t) l
      (c.data.mem (c.data.regs regFp + curSlot))) :
    let c' := execs (listLoopInit K curSlot cntSlot) c
    SafeAll w (listLoopInit K curSlot cntSlot) c ∧ Mid dst room s c₀ c' ∧
    ChainAt w enc hb (c'.data.regs regHp) c'.data.mem t (l.take K)
      (c'.data.mem (c'.data.regs regFp + curSlot)) ∧
    c'.data.mem (c'.data.regs regFp + cntSlot) = (l.take K).length ∧
    c'.data.regs r2 = (l.take K).length ∧ c'.data.regs r3 = 0 ∧
    c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
    AgreeOn hb (c.data.regs regHp) c.data.mem c'.data.mem ∧
    ∀ a, a ≠ c.data.regs regFp + curSlot → a ≠ c.data.regs regFp + cntSlot →
      c'.data.mem a = c.data.mem a := by
  have hP1 := pre_of_mid hP hm hs le_rfl le_rfl
  obtain ⟨hf, hh, _, hw, _⟩ := pre_fits hP1
  have h1 := fits_one hP1
  have h0 : Fits w 0 := by unfold Fits at h1 ⊢; omega
  have hf_cur := hf (curSlot - dst) (by omega)
  have hf_cnt := hf (cntSlot - dst) (by omega)
  rw [show dst + (curSlot - dst) = curSlot by omega] at hf_cur
  rw [show dst + (cntSlot - dst) = cntSlot by omega] at hf_cnt
  have ⟨_, _, hxlp, hlen, hfitl, _⟩ := hr
  have hhp_fit := hh 0 (Nat.zero_le _)
  have hxl1 : Fits w (c.data.mem (c.data.regs regFp + curSlot) + 1) := by
    unfold Fits at hhp_fit ⊢; omega
  have hs1 : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + curSlot)) - K) := by
    rw [hlen]; unfold Fits at hfitl ⊢; omega
  have hs2 : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + curSlot)) -
      (c.data.mem (c.data.mem (c.data.regs regFp + curSlot)) - K)) := by
    rw [hlen]; unfold Fits at hfitl ⊢; omega
  have hsafe : SafeAll w (listLoopInit K curSlot cntSlot) c := by
    have ⟨hc1, ha1⟩ := hf_cur; have ⟨hc2, ha2⟩ := hf_cnt
    simp only [regFp] at ha1 ha2 hxl1 hs1 hs2
    simp [listLoopInit, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4, r5, regFp,
      hK, hc1, ha1, hc2, ha2, h1, h0, hxl1, hs1, hs2]
  have hfacts : let fp := c.data.regs regFp; let xl := c.data.mem (fp + curSlot)
      let n := c.data.mem xl - (c.data.mem xl - K)
      (execs (listLoopInit K curSlot cntSlot) c).data.mem =
        Function.update (Function.update c.data.mem (fp + curSlot) (c.data.mem (xl + 1)))
          (fp + cntSlot) n ∧
      (execs (listLoopInit K curSlot cntSlot) c).data.regs regFp = fp ∧
      (execs (listLoopInit K curSlot cntSlot) c).data.regs regHp = c.data.regs regHp ∧
      (execs (listLoopInit K curSlot cntSlot) c).data.regs r2 = n ∧
      (execs (listLoopInit K curSlot cntSlot) c).data.regs r3 = 0 := by
    simp [listLoopInit, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4, r5, regFp, regHp]
  obtain ⟨i1, i2, i3, i4, i5⟩ := hfacts
  have hn_eq : c.data.mem (c.data.mem (c.data.regs regFp + curSlot)) -
      (c.data.mem (c.data.mem (c.data.regs regFp + curSlot)) - K) = (l.take K).length := by
    rw [hlen, List.length_take]; omega
  obtain ⟨hmid, hag, hoth⟩ := twoSlot_mem ⟨hcur1, hcur2⟩ ⟨hcnt1, hcnt2⟩ hw hm i1 i2 i3
  refine ⟨hsafe, hmid, ?_, by rw [i1, i2, Function.update_self, hn_eq], by rw [i4, hn_eq],
    i5, i2, i3, hag, hoth⟩
  rw [i1, i2, i3, Function.update_of_ne (by omega), Function.update_self]
  exact ChainAt.stable w enc hag (ChainAt.of_repr_take w enc hr)

theorem stepCursor_chain {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} {offs : Slots}
    {x : t.denote} {xs : List t.denote} {curSlot elemSlot hb dst room s T : Nat}
    {c₀ c : RAMCfg numRegs}
    (hs : s ≤ T) (hcur1 : dst ≤ curSlot) (hcur2 : curSlot < dst + room)
    (hel1 : dst ≤ elemSlot) (hel2 : elemSlot < dst + room) (hne : curSlot ≠ elemSlot)
    (hP : FramePre w enc ρ offs hb dst room T c₀) (hm : Mid dst room s c₀ c)
    (hc : ChainAt w enc hb (c.data.regs regHp) c.data.mem t (x :: xs)
      (c.data.mem (c.data.regs regFp + curSlot))) :
    let c' := execs (stepCursor curSlot elemSlot) c
    SafeAll w (stepCursor curSlot elemSlot) c ∧ Mid dst room s c₀ c' ∧
    Repr w enc hb (c'.data.regs regHp) c'.data.mem t x
      (c'.data.mem (c'.data.regs regFp + elemSlot)) ∧
    ChainAt w enc hb (c'.data.regs regHp) c'.data.mem t xs
      (c'.data.mem (c'.data.regs regFp + curSlot)) ∧
    c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
    AgreeOn hb (c.data.regs regHp) c.data.mem c'.data.mem ∧
    ∀ a, a ≠ c.data.regs regFp + curSlot → a ≠ c.data.regs regFp + elemSlot →
      c'.data.mem a = c.data.mem a := by
  have hP1 := pre_of_mid hP hm hs le_rfl le_rfl
  obtain ⟨hf, hh, _, hw, _⟩ := pre_fits hP1
  have h1 := fits_one hP1
  have hf_cur := hf (curSlot - dst) (by omega)
  have hf_el := hf (elemSlot - dst) (by omega)
  rw [show dst + (curSlot - dst) = curSlot by omega] at hf_cur
  rw [show dst + (elemSlot - dst) = elemSlot by omega] at hf_el
  obtain ⟨_, hqhp, hrx, hc_xs⟩ := ChainAt.uncons w enc hc
  have hhp_fit := hh 0 (Nat.zero_le _)
  have hq1 : Fits w (c.data.mem (c.data.regs regFp + curSlot) + 1) := by
    unfold Fits at hhp_fit ⊢; omega
  have hsafe : SafeAll w (stepCursor curSlot elemSlot) c := by
    have ⟨hc1, ha1⟩ := hf_cur; have ⟨hc2, ha2⟩ := hf_el
    simp only [regFp] at ha1 ha2 hq1
    simp [stepCursor, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4, r5, regFp,
      hc1, ha1, hc2, ha2, h1, hq1]
  have hfacts : let fp := c.data.regs regFp; let q := c.data.mem (fp + curSlot)
      (execs (stepCursor curSlot elemSlot) c).data.mem =
        Function.update (Function.update c.data.mem (fp + curSlot) (c.data.mem (q + 1)))
          (fp + elemSlot) (c.data.mem q) ∧
      (execs (stepCursor curSlot elemSlot) c).data.regs regFp = fp ∧
      (execs (stepCursor curSlot elemSlot) c).data.regs regHp = c.data.regs regHp := by
    simp [stepCursor, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4, r5, regFp, regHp]
  obtain ⟨s1, s2, s3⟩ := hfacts
  obtain ⟨hmid, hag, hoth⟩ := twoSlot_mem ⟨hcur1, hcur2⟩ ⟨hel1, hel2⟩ hw hm s1 s2 s3
  refine ⟨hsafe, hmid, ?_, ?_, s2, s3, hag, hoth⟩
  · rw [s1, s2, s3, Function.update_self]; exact Repr_transfer w enc hag le_rfl t x _ hrx
  · rw [s1, s2, s3, Function.update_of_ne (by omega), Function.update_self]
    exact ChainAt.stable w enc hag hc_xs

end Transitions

end Computational.Proofs.WordRAM.Compile.CompListLoop
