/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Compose  -- proof-setup: allow-public-import

/-! # Operand serializer / result deserializer interface (`MacroExtIface`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroExtIface

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits writeWords wordsFor
  unpackWords wordBits packBits packBitsAux)
open _root_.ReductionDsl (Sig Ty)
open RamLib.Spec (BlockAt)
open Interface (numRegs regHp regFp ValFitsW Repr)
open MacroExtDet (DetB det_vac QFree)
open OracleComp OracleSpec

abbrev rR : Fin numRegs := ⟨2, by decide⟩
abbrev rX : Fin numRegs := ⟨3, by decide⟩
abbrev rC : Fin numRegs := ⟨4, by decide⟩
abbrev rT : Fin numRegs := ⟨5, by decide⟩
abbrev rI : Fin numRegs := ⟨6, by decide⟩
abbrev rONE : Fin numRegs := ⟨7, by decide⟩
abbrev rZ : Fin numRegs := ⟨8, by decide⟩
abbrev rWR : Fin numRegs := ⟨9, by decide⟩
abbrev rN : Fin numRegs := ⟨10, by decide⟩
abbrev rSB : Fin numRegs := ⟨11, by decide⟩
abbrev rD : Fin numRegs := ⟨12, by decide⟩
abbrev rBuf : Fin numRegs := ⟨13, by decide⟩
abbrev rBits : Fin numRegs := ⟨14, by decide⟩
abbrev rOutL : Fin numRegs := ⟨15, by decide⟩

@[expose] def Scratch (i : Fin numRegs) : Prop := i.val ∈ [2, 3, 4, 5, 6, 10, 11, 12]
instance (i : Fin numRegs) : Decidable (Scratch i) := by unfold Scratch; infer_instance

@[expose] def SerScratch (i : Fin numRegs) : Prop := i.val ∈ [2, 3, 4, 5, 6, 10, 12]
instance (i : Fin numRegs) : Decidable (SerScratch i) := by unfold SerScratch; infer_instance

variable {S : Sig}

@[expose] def SerIPre (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb : Nat) (t : Ty S)
    (v : t.denote) (stk n : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
  c.data.regs regHp ≤ c.data.regs rSB ∧ c.data.regs rSB + stk ≤ c.data.regs rC ∧
  Repr w enc hb (c.data.regs regHp) c.data.mem t v (c.data.regs rR) ∧ Fits w (c.data.regs rC + n)

@[expose] def SerIPost {t : Ty S} (Img : t.denote → List Nat → Prop) (v : t.denote) (stk n : Nat)
    (c c' : RAMCfg numRegs) : Prop :=
  ∃ ws, Img v ws ∧ ws.length = n ∧
    (∀ a, ¬ (c.data.regs rSB ≤ a ∧ a < c.data.regs rSB + stk) →
      c'.data.mem a = writeWords c.data.mem (c.data.regs rC) ws a) ∧
    c'.data.regs rC = c.data.regs rC + n ∧ c'.data.regs rSB = c.data.regs rSB ∧
    ∀ i, ¬ SerScratch i → c'.data.regs i = c.data.regs i

@[expose] def DesIPre (w : Nat) (ws : List Nat) (n : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
  c.data.regs rR < c.data.regs regHp ∧ c.data.regs rSB + ws.length ≤ c.data.regs regHp ∧
  (c.data.regs rR + 1 ≤ c.data.regs rSB ∨ c.data.regs rSB + ws.length ≤ c.data.regs rR) ∧
  (∀ i (hi : i < ws.length), c.data.mem (c.data.regs rSB + i) = ws[i]) ∧ Fits w (c.data.regs regHp + n + 2)

@[expose] def DesIPost (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S) (v : t.denote)
    (ws : List Nat) (n : Nat) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regHp = c.data.regs regHp + n ∧ c'.data.regs rR = c.data.regs rR ∧
  c'.data.regs rSB = c.data.regs rSB + ws.length ∧
  (∀ hb', hb' ≤ c.data.regs regHp →
    Repr w enc hb' (c.data.regs regHp + n) c'.data.mem t v (c'.data.mem (c.data.regs rR))) ∧
  (∀ a, a ≠ c.data.regs rR → (a < c.data.regs regHp ∨ c.data.regs regHp + n ≤ a) → c'.data.mem a = c.data.mem a) ∧
  ∀ i, ¬ Scratch i → i ≠ regHp → c'.data.regs i = c.data.regs i

structure SerI (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S)
    (Img : t.denote → List Nat → Prop) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  stk : Nat
  words : t.denote → Nat
  time : t.denote → Nat
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (v : t.denote), BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len (SerIPre w enc hb t v stk (words v)) g
      (SerIPost Img v stk (words v)) (time v)

structure DesI (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S)
    (Img : t.denote → List Nat → Prop) where
  code : Nat → List (RAMInstr numRegs)
  len : Nat
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  alloc : t.denote → Nat
  time : t.denote → Nat
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote) (ws : List Nat), ValFitsW w enc t v → Img v ws → BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len (DesIPre w ws (alloc v)) g
      (DesIPost w enc t v ws (alloc v)) (time v)

section Generic
variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w : Nat}
    {M : RAMMacros} {p : RAMProgram r}

theorem det_param {A : Type} {o len t : Nat} (Pre : RAMCfg r → Prop) (φ : RAMCfg r → A)
    (Pa : A → RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop) (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a, ∃ g, DetB (spec := spec) w M p o len (Pa a) g (fun c c' => φ c = a → Q c c') t) :
    ∃ g, DetB (spec := spec) w M p o len Pre g Q t := by
  classical
  choose G hG using h
  exact ⟨fun c => G (φ c) c, fun c hc T hT => (hG (φ c)).run c ⟨hc.1, hPa c hc.2⟩ T hT,
    fun c hc c' hc' => let ⟨⟨h1, h2, h3⟩, h4⟩ := (hG (φ c)).post c ⟨hc.1, hPa c hc.2⟩ c' hc'
      ⟨⟨h1, h2, h3 rfl⟩, h4⟩⟩

theorem DetB.len_eq {o len len' t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} (h : DetB (spec := spec) w M p o len Pre g Q t)
    (e : len = len') : DetB (spec := spec) w M p o len' Pre g Q t := e ▸ h

theorem det_point {o len t : Nat} (Pre : RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop)
    (h : ∀ c0, c0.pc = o → Pre c0 → ∃ g, DetB (spec := spec) w M p o len (fun c => c = c0) g
      (fun c c' => c = c0 → Q c c') t) : ∃ g, DetB (spec := spec) w M p o len Pre g Q t := by
  refine det_param (spec := spec) Pre id (fun a c => c = a ∧ Pre c) Q (fun _ h => ⟨rfl, h⟩) fun a => ?_
  by_cases ha : a.pc = o ∧ Pre a
  · obtain ⟨g, hg⟩ := h a ha.1 ha.2
    exact ⟨g, hg.mono' (fun _ h => h.1) (fun _ _ h hq _ => hq h.1) le_rfl⟩
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o len t id
      (fun c c' => id c = a → Q c c')).mono (fun _ ⟨hpc, rfl, hP⟩ => ⟨hpc, ha ⟨hpc, hP⟩⟩)
      (fun _ _ _ h => h) le_rfl⟩
end Generic

theorem blockAt_app {r : Nat} {p : RAMProgram r} {o n : Nat} {b₁ b₂ : List (RAMInstr r)}
    (h : BlockAt p o (b₁ ++ b₂)) (hn : b₁.length = n) : BlockAt p o b₁ ∧ BlockAt p (o + n) b₂ :=
  ⟨h.left, hn ▸ h.right⟩

theorem fits_mono {w a b : Nat} (h : Fits w b) (hab : a ≤ b) : Fits w a := by unfold Fits at *; omega

theorem fits_pos {w n : Nat} (h : Fits w n) (hn : 0 < n) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw <;> [simp [Fits] at h; exact hw]; omega

theorem flatMap_wordBits_length (W : Nat) (ws : List Nat) :
    (ws.flatMap (wordBits W)).length = ws.length * W := by
  induction ws with
  | nil => simp
  | cons _ _ ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]; simp only [wordBits, List.length_ofFn]; omega

theorem range_flatMap_eq {W : Nat} (mem : Nat → Nat) (a : Nat) :
    ∀ (ws : List Nat), (∀ i (hi : i < ws.length), mem (a + i) = ws[i]) →
      (List.range ws.length).flatMap (fun i => wordBits W (mem (a + i))) = ws.flatMap (wordBits W)
  | [], _ => rfl
  | _ :: ws, h => by
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_map, Nat.add_zero, show mem a = _ from h 0 (Nat.zero_lt_succ _)]
      congr 1
      have ih := range_flatMap_eq (W := W) mem (a + 1) ws fun i hi => by
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) (Nat.succ_lt_succ hi)
      rw [← ih]; congr 1; funext i; rw [Nat.add_assoc, Nat.add_comm 1 i]

theorem unpackWords_list {W : Nat} (hW : 0 < W) (mem : Nat → Nat) (a : Nat) (ws : List Nat)
    (h : ∀ i (hi : i < ws.length), mem (a + i) = ws[i]) :
    unpackWords W mem a (W * ws.length) = ws.flatMap (wordBits W) := by
  unfold unpackWords
  have hm : wordsFor W (W * ws.length) = ws.length := by
    unfold wordsFor; simp only [show ¬(W = 0) by omega, ite_false]
    rw [show W * ws.length + W - 1 = (W - 1) + W * ws.length by cases ws.length <;> [simp; (rw [Nat.mul_succ]; omega)],
      Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [hm, range_flatMap_eq mem a ws h, List.take_of_length_le (by rw [flatMap_wordBits_length, Nat.mul_comm])]

theorem writeWords_in (mem : Nat → Nat) (a : Nat) (ws : List Nat) (i : Nat) (hi : i < ws.length) :
    writeWords mem a ws (a + i) = ws[i] := by simp [writeWords, hi, List.getD_eq_getElem?_getD]

theorem writeWords_out (mem : Nat → Nat) (a : Nat) (ws : List Nat) (x : Nat)
    (hx : x < a ∨ a + ws.length ≤ x) : writeWords mem a ws x = mem x := by unfold writeWords; split <;> [omega; rfl]

theorem wordsFor_succ {w L : Nat} (hw : 0 < w) (hL : 0 < L) : wordsFor w L = wordsFor w (L - w) + 1 := by
  unfold wordsFor; simp only [show ¬(w = 0) by omega, ite_false]
  by_cases hLw : w ≤ L
  · rw [show L + w - 1 = (L - w + w - 1) + w by omega, Nat.add_div_right _ hw]
  · rw [show L - w + w - 1 = w - 1 by omega, Nat.div_eq_of_lt (by omega : w - 1 < w)]
    exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)

theorem packBitsAux_length {w : Nat} (hw : 0 < w) :
    ∀ (k : Nat) (bs : List Bool), (packBitsAux w k bs).length = min k (wordsFor w bs.length)
  | 0, _ => by simp [packBitsAux]
  | _ + 1, [] => by simp only [packBitsAux, List.length_nil, wordsFor, show ¬(w = 0) by omega, ite_false]; rw [Nat.div_eq_of_lt (by omega)]; simp
  | k + 1, b :: bs => by
      have e : packBitsAux w (k + 1) (b :: bs) = _root_.MainSecurity.bitsToNat ((b :: bs).take w) :: packBitsAux w k ((b :: bs).drop w) := rfl
      rw [e, List.length_cons, packBitsAux_length hw k, List.length_drop, wordsFor_succ hw (by simp : 0 < (b :: bs).length)]; omega

theorem packBits_length {w : Nat} (hw : 0 < w) (bs : List Bool) : (packBits w bs).length = wordsFor w bs.length := by
  unfold packBits; rw [packBitsAux_length hw]; exact Nat.min_self _

theorem wordsFor_mul_ge {w : Nat} (hw : 0 < w) (L : Nat) : L ≤ wordsFor w L * w := by
  unfold wordsFor; simp only [show ¬(w = 0) by omega, ite_false]
  have := Nat.div_add_mod (L + w - 1) w; have := Nat.mod_lt (L + w - 1) hw; rw [Nat.mul_comm]; omega

theorem repr_valFitsW {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {hb hp : Nat} {mem : Nat → Nat} :
    ∀ (t : Ty S) (v : t.denote) (x : Nat), Repr w enc hb hp mem t v x → ValFitsW w enc t v
  | .base _, _, _, hr => hr.2.1
  | .unit, _, _, _ | .bool, _, _, _ | .opt _, none, _, _ => trivial
  | .nat, _, _, hr => hr.2
  | .opt t, some a, _, hr => repr_valFitsW t a _ hr.2.2.2
  | .prod t u, v, _, hr => ⟨repr_valFitsW t v.1 _ hr.2.2.2.1, repr_valFitsW u v.2 _ hr.2.2.2.2⟩
  | .sum t _, .inl a, _, hr => repr_valFitsW t a _ hr.2.2.2.2
  | .sum _ u, .inr b, _, hr => repr_valFitsW u b _ hr.2.2.2.2
  | .list t, _, _, ⟨_, _, _, _, h4, h5⟩ =>
      ⟨h4, fun _ hy => let ⟨k, hk, he⟩ := List.getElem_of_mem hy; he ▸ repr_valFitsW t _ _ (h5 k hk).2.2⟩
  | .tbl t, m, _, hr => fun i hi => repr_valFitsW t (m i) _ (hr.2.2.2 i hi).2

end Computational.Proofs.WordRAM.Compile.MacroExtIface
