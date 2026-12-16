/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.Des  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

/-! # Result deserializer: composite cases and bounds (H7). **Not trusted.** -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroWord.DesComp

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits)
open _root_.ReductionDsl (Sig Ty SigCodec)
open MacroWord.Nav (NavIn fits_mono fne_of navCode navCode_data navCode_length_le navCode_safe
  navFrom navFrom_append rC rD rI rN rONE rR rSB rT rWR rX rZ set_mem set_regs)
open MacroWord.Des (DesPost DesPre NavInc Repr_lower_all ValFlat desAlloc desCode desPre_safe_dst
  desTime des_base des_bool des_nat des_unit dst dstCode dstCode_data dstCode_length dst_append
  navInc_append navInc_mono navInc_stable valFlat_of_tyFlat)
open RamLib.Spec (BlockSpec BlockAt)
open RamLib.Instr (goto condHolds goto_data)
open Interface (numRegs regHp regFp Repr ValFitsW)
open Prims (exec execs SafeAll Safe safeAll_append execs_append execs_cons execs_nil Repr_stable
  Repr_mono AgreeOn)
open MacroExtDet (DetB det_straight det_seq det_ite_true det_ite_false)
open MacroWord.Ser (sEnc iteC iteC_parts)
open RamSymExec.SymExec (execs_onlyWrites)
open DslBitCodecProofs (tyFlat tyNodes)
open OracleComp OracleSpec

variable {S : Sig}

local notation "fne" => fne_of rfl

local macro "ev_ram" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [execs_append, execs_cons, execs_nil, exec, SafeAll, Safe, RAMBinOp.eval,
    set_mem, set_regs, Function.update_apply, Fin.ext_iff, show regHp.val = 0 from rfl,
    Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, Nat.add_zero, $xs,*])

section Generic

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

/-- A straight prefix `P`, then a block that only knows that its entry came out of `P`. -/
theorem det_prefix {P : List (RAMInstr numRegs)} {o o2 L T : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    (hP : BlockAt p o P) (ho : o + P.length = o2) (hsafe : ∀ c, Pre c → SafeAll w P c)
    (hB : DetB (spec := spec) w M p o2 L (fun c1 => ∃ c0, Pre c0 ∧ c1.data = (execs P c0).data) g
      (fun c1 c' => ∀ c0, Pre c0 → c1.data = (execs P c0).data → Q c0 c') T) :
    DetB (spec := spec) w M p o (P.length + L) Pre (fun c => g (execs P c)) Q (P.length + T) := by
  subst ho
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) P o hP).mono'
    (Pre' := Pre) (Q' := fun _ _ => True) hsafe (fun _ _ _ h => h) le_rfl
  exact (det_seq hA hB fun c _ h _ => ⟨c, h, rfl⟩).mono' (fun _ h => h)
    (fun c _ h hq => hq.2 c h rfl) le_rfl

end Generic

section Frame

variable [SigCodec S] {w : Nat}

theorem desPost_data {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool}
    {ws : List Nat} {c d c' d' : RAMCfg numRegs} (h : c.data = d.data) (h' : c'.data = d'.data)
    (hp : DesPost w R t v ρ b ws d d') : DesPost w R t v ρ b ws c c' := by
  simp only [DesPost, h, h'] at hp ⊢; exact hp

private theorem dst_child {mem mem' : Nat → Nat} {hp R : Nat} {ρ : List Bool} {b b' : Bool}
    (hnav : NavInc mem hp R ρ) (hD : dst mem R ρ b < hp)
    (hag : ∀ a, a ≠ dst mem R ρ b → a < hp → mem' a = mem a) (h : Nat)
    (hmD : mem' (dst mem R ρ b) = h) :
    navFrom mem' R ρ = navFrom mem R ρ ∧ NavInc mem' hp R ρ ∧
      dst mem' R ρ b = dst mem R ρ b ∧ dst mem' R (ρ ++ [b]) b' = h + if b' then 1 else 0 := by
  have hge : navFrom mem R ρ ≤ dst mem R ρ b := by simp only [dst]; omega
  obtain ⟨e1, e2⟩ := navInc_stable (mem' := mem') R ρ hnav fun a ha => hag a (by omega) (by omega)
  have e3 : dst mem' R ρ b = dst mem R ρ b := by simp only [dst, e1]
  exact ⟨e1, e2, e3, by rw [dst_append, e3, hmD]⟩

/-- **Child entry**: after linking the node `h` at `D`, the child `t'` meets `DesPre`. -/
theorem child_pre {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool} {ws : List Nat}
    {c0 c1 : RAMCfg numRegs} (h0 : DesPre w R t v ρ b ws c0)
    (t' : Ty S) (v' : t'.denote) (b' : Bool) (k : Nat) (ws' : List Nat)
    (hk : k + ws'.length ≤ ws.length)
    (hsub : ∀ i (hi : i < ws'.length), ws'[i] = ws[k + i]'(by omega))
    (hm : ∀ a, a ≠ dst c0.data.mem R ρ b → a < c0.data.regs regHp → c1.data.mem a = c0.data.mem a)
    (hmD : c1.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp)
    (hR : c1.data.regs rR = R) (h1 : c1.data.regs rONE = 1) (hz : c1.data.regs rZ = 0)
    (hw : c1.data.regs rWR = w)
    (hh : c0.data.regs regHp + (if b' then 1 else 0) < c1.data.regs regHp)
    (hsb : c1.data.regs rSB = c0.data.regs rSB + k)
    (hfit : Fits w (c1.data.regs regHp + desAlloc w t' v' + 2)) :
    DesPre w R t' v' (ρ ++ [b]) b' ws' c1 := by
  obtain ⟨_, e2, e3, e4⟩ := dst_child (b' := b') h0.nav h0.dlt hm _ hmD
  have hDh := h0.dlt; have hsb0 := h0.sb; have hdsb := h0.dsb
  have e3' : navFrom c1.data.mem R ρ + (if b then 1 else 0) = dst c0.data.mem R ρ b := e3
  refine ⟨hR, h1, hz, hw,
    navInc_append _ _ R ρ b (navInc_mono (by omega) _ _ e2) (by rw [e3']; omega)
      (by rw [e3', hmD]; omega),
    by rw [e4]; omega, by rw [hsb]; omega, Or.inr (by rw [e4, hsb]; omega),
    fun i hi => by
      rw [hsb, hsub i hi, Nat.add_assoc, ← h0.buf (k + i) (by omega)]
      exact hm _ (by rcases hdsb with h | h <;> omega) (by omega), hfit⟩

/-- **Child exit**: the child's `DesPost`, read relative to the parent's entry `c0`. -/
theorem post_one {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool} {ws : List Nat}
    {c0 c1 c' : RAMCfg numRegs} (h0 : DesPre w R t v ρ b ws c0)
    (t' : Ty S) (v' : t'.denote) (b' : Bool) (ws' : List Nat) (n : Nat)
    (hm : ∀ a, a ≠ dst c0.data.mem R ρ b →
      (a < c0.data.regs regHp ∨ c0.data.regs regHp + n ≤ a) → c1.data.mem a = c0.data.mem a)
    (hmD : c1.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp)
    (hh1 : c1.data.regs regHp = c0.data.regs regHp + n) (hb' : (if b' then 1 else 0) < n)
    (hpost : DesPost w R t' v' (ρ ++ [b]) b' ws' c1 c') :
    c'.data.regs regHp = c0.data.regs regHp + n + desAlloc w t' v' ∧
    c'.data.regs rSB = c1.data.regs rSB + ws'.length ∧
    c'.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧
    Repr w sEnc (c0.data.regs regHp + n) (c0.data.regs regHp + n + desAlloc w t' v') c'.data.mem
      t' v' (c'.data.mem (c0.data.regs regHp + if b' then 1 else 0)) ∧
    (∀ a, a ≠ c0.data.regs regHp + (if b' then 1 else 0) →
      (a < c0.data.regs regHp + n ∨ c0.data.regs regHp + n + desAlloc w t' v' ≤ a) →
      c'.data.mem a = c1.data.mem a) ∧
    (∀ a, a ≠ dst c0.data.mem R ρ b →
      (a < c0.data.regs regHp ∨ c0.data.regs regHp + n + desAlloc w t' v' ≤ a) →
      c'.data.mem a = c0.data.mem a) ∧
    (∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ regHp →
      c'.data.regs i = c1.data.regs i) := by
  obtain ⟨-, -, -, e4⟩ := dst_child (b' := b') h0.nav h0.dlt (fun a ha hlt => hm a ha (Or.inl hlt)) _ hmD
  have hDh := h0.dlt; obtain ⟨q1, q2, q3, q4, q5⟩ := hpost; simp only [e4, hh1] at q1 q3 q4
  exact ⟨q1, q2, by rw [q4 _ (by omega) (Or.inl (by omega)), hmD], q3, q4,
    fun a ha hout => by rw [q4 a (by omega) (by omega), hm a ha (by omega)], q5⟩

end Frame

section Prefixes

variable [SigCodec S] {w : Nat}

/-- The `opt` prefix: destination, then the tag into `rT`. -/
@[expose] def optP (ρ : List Bool) (b : Bool) : List (RAMInstr numRegs) :=
  dstCode ρ b ++ [.load rT rSB, .bin .add rSB rSB rONE]

theorem optP_data (ρ : List Bool) (b : Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs (optP ρ b) c).data.mem = c.data.mem ∧
    (execs (optP ρ b) c).data.regs rD = dst c.data.mem (c.data.regs rR) ρ b ∧
    (execs (optP ρ b) c).data.regs rT = c.data.mem (c.data.regs rSB) ∧
    (execs (optP ρ b) c).data.regs rSB = c.data.regs rSB + 1 ∧
    ∀ i, i ≠ rX → i ≠ rD → i ≠ rT → i ≠ rSB → (execs (optP ρ b) c).data.regs i = c.data.regs i := by
  obtain ⟨m1, d1, r1⟩ := dstCode_data ρ b c h1
  exact ⟨by ev_ram [optP, m1], by ev_ram [optP, d1], by ev_ram [optP, m1, r1 rSB fne fne],
    by ev_ram [optP, r1 rSB fne fne, r1 rONE fne fne, h1],
    fun i a d t s => by rw [optP, execs_append, execs_onlyWrites [rT, rSB] _ _ rfl i (by simp [t, s]), r1 i a d]⟩

theorem optP_safe {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool}
    {ws : List Nat} {c : RAMCfg numRegs} (h : DesPre w R t v ρ b ws c) (hne : 0 < ws.length) :
    SafeAll w (optP ρ b) c := by
  rw [optP, safeAll_append]; refine ⟨desPre_safe_dst h, ?_⟩
  obtain ⟨-, -, r1⟩ := dstCode_data ρ b c h.one; have hsb := h.sb
  ev_ram [r1 rSB fne fne, r1 rONE fne fne, h.one]; exact fits_mono h.fit (by omega)

/-- The link pair `mem[rD] := hp; hp += 1`. -/
theorem link_data (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs [.store rD regHp, .bin .add regHp regHp rONE] c).data.mem =
      Function.update c.data.mem (c.data.regs rD) (c.data.regs regHp) ∧
    (execs [.store rD regHp, .bin .add regHp regHp rONE] c).data.regs regHp = c.data.regs regHp + 1 ∧
    ∀ i, i ≠ regHp → (execs [.store rD regHp, .bin .add regHp regHp rONE] c).data.regs i = c.data.regs i :=
  ⟨rfl, by ev_ram [h1], fun i hi => by simp only [execs_cons, execs_nil, exec, set_regs, Function.update_of_ne hi]⟩

/-- The `sum` prefix: destination, link the node, allocate it, copy the tag into it and `rT`. -/
@[expose] def sumP (ρ : List Bool) (b : Bool) : List (RAMInstr numRegs) :=
  dstCode ρ b ++ [.store rD regHp, .copy rN regHp, .bin .add regHp regHp rONE,
    .bin .add regHp regHp rONE, .load rT rSB, .store rN rT, .bin .add rSB rSB rONE]

theorem sumP_data (ρ : List Bool) (b : Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    let D := dst c.data.mem (c.data.regs rR) ρ b; let h := c.data.regs regHp
    let m1 := Function.update c.data.mem D h
    (execs (sumP ρ b) c).data.mem = Function.update m1 h (m1 (c.data.regs rSB)) ∧
    (execs (sumP ρ b) c).data.regs rT = m1 (c.data.regs rSB) ∧
    (execs (sumP ρ b) c).data.regs regHp = h + 2 ∧
    (execs (sumP ρ b) c).data.regs rSB = c.data.regs rSB + 1 ∧
    ∀ i, i ≠ rX → i ≠ rD → i ≠ rT → i ≠ rN → i ≠ rSB → i ≠ regHp →
      (execs (sumP ρ b) c).data.regs i = c.data.regs i := by
  intro D h m1; obtain ⟨m0, d0, r0⟩ := dstCode_data ρ b c h1
  exact ⟨by ev_ram [sumP, m0, d0, r0 regHp fne fne, r0 rSB fne fne, m1, D, h],
    by ev_ram [sumP, m0, d0, r0 regHp fne fne, r0 rSB fne fne, m1, D, h],
    by ev_ram [sumP, r0 regHp fne fne, r0 rONE fne fne, h1, h],
    by ev_ram [sumP, r0 rSB fne fne, r0 rONE fne fne, h1],
    fun i i1 i2 i3 i4 i5 i6 => by
      rw [sumP, execs_append, execs_onlyWrites [rN, regHp, rT, rSB] _ _ rfl i (by simp [i3, i4, i5, i6]),
        r0 i i1 i2]⟩

theorem sumP_safe {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool}
    {ws : List Nat} {c : RAMCfg numRegs} (h : DesPre w R t v ρ b ws c) (hne : 0 < ws.length)
    (h2 : 2 ≤ desAlloc w t v) : SafeAll w (sumP ρ b) c := by
  rw [sumP, safeAll_append]; refine ⟨desPre_safe_dst h, ?_⟩
  obtain ⟨-, -, r0⟩ := dstCode_data ρ b c h.one; have hsb := h.sb; have hf := h.fit
  ev_ram [r0 rSB fne fne, r0 regHp fne fne, r0 rONE fne fne, h.one]
  exact ⟨fits_mono hf (by omega), fits_mono hf (by omega), fits_mono hf (by omega)⟩

theorem sumP_tag (ρ : List Bool) (b : Bool) {R : Nat} {t : Ty S} {v : t.denote} {tag : Nat}
    {ws' : List Nat} (c0 : RAMCfg numRegs) (h0 : DesPre w R t v ρ b (tag :: ws') c0) :
    (execs (sumP ρ b) c0).data.regs rT = tag ∧ (execs (sumP ρ b) c0).data.regs rZ = 0 := by
  obtain ⟨-, ht, -, -, hr⟩ := sumP_data ρ b c0 h0.one; have hsb := h0.sb; have hdsb := h0.dsb
  have hb0 : c0.data.mem (c0.data.regs rSB) = tag := by
    simpa only [Nat.add_zero, List.getElem_cons_zero] using h0.buf 0 (Nat.zero_lt_succ _)
  have hsD : c0.data.regs rSB ≠ dst c0.data.mem (c0.data.regs rR) ρ b := by
    rw [h0.hR]; simp only [List.length_cons] at hdsb hsb; omega
  exact ⟨by rw [ht, Function.update_of_ne hsD, hb0], by rw [hr rZ fne fne fne fne fne fne, h0.zero]⟩

/-- The `prod` prefix: destination, link the node, allocate both slots. -/
@[expose] def prodP (ρ : List Bool) (b : Bool) : List (RAMInstr numRegs) :=
  dstCode ρ b ++ [.store rD regHp, .bin .add regHp regHp rONE, .bin .add regHp regHp rONE]

theorem prodP_data (ρ : List Bool) (b : Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs (prodP ρ b) c).data.mem =
      Function.update c.data.mem (dst c.data.mem (c.data.regs rR) ρ b) (c.data.regs regHp) ∧
    (execs (prodP ρ b) c).data.regs regHp = c.data.regs regHp + 2 ∧
    ∀ i, i ≠ rX → i ≠ rD → i ≠ regHp → (execs (prodP ρ b) c).data.regs i = c.data.regs i := by
  obtain ⟨m0, d0, r0⟩ := dstCode_data ρ b c h1
  exact ⟨by ev_ram [prodP, m0, d0, r0 regHp fne fne],
    by ev_ram [prodP, r0 regHp fne fne, r0 rONE fne fne, h1],
    fun i i1 i2 i3 => by rw [prodP, execs_append, execs_onlyWrites [regHp] _ _ rfl i (by simp [i3]), r0 i i1 i2]⟩

theorem prodP_safe {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool}
    {ws : List Nat} {c : RAMCfg numRegs} (h : DesPre w R t v ρ b ws c)
    (h2 : 2 ≤ desAlloc w t v) : SafeAll w (prodP ρ b) c := by
  rw [prodP, safeAll_append]; refine ⟨desPre_safe_dst h, ?_⟩
  obtain ⟨-, -, r0⟩ := dstCode_data ρ b c h.one; have hf := h.fit
  ev_ram [r0 regHp fne fne, r0 rONE fne fne, h.one]
  exact ⟨fits_mono hf (by omega), fits_mono hf (by omega)⟩

end Prefixes

section Main

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S]

private theorem child_arm {o : Nat} {ρ : List Bool} {b b' : Bool} {R n : Nat} {t t' : Ty S}
    {v : t.denote} {a : t'.denote} {tag : Nat} {ws' : List Nat} {P : List (RAMInstr numRegs)}
    (hb' : (if b' then 1 else 0) < n)
    (halloc : desAlloc w t v = n + desAlloc w t' a)
    (hmid : ∀ c0 c1 : RAMCfg numRegs, DesPre w R t v ρ b (tag :: ws') c0 →
      c1.data = (execs P c0).data →
      (∀ x, x ≠ dst c0.data.mem R ρ b →
        (x < c0.data.regs regHp ∨ c0.data.regs regHp + n ≤ x) → c1.data.mem x = c0.data.mem x) ∧
      c1.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧
      c1.data.regs regHp = c0.data.regs regHp + n ∧ c1.data.regs rSB = c0.data.regs rSB + 1 ∧
      (∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ regHp →
        c1.data.regs i = c0.data.regs i))
    (hrepr : ∀ c0 c1 c' : RAMCfg numRegs, DesPre w R t v ρ b (tag :: ws') c0 →
      c1.data = (execs P c0).data →
      (∀ x, x ≠ c0.data.regs regHp + (if b' then 1 else 0) →
        (x < c0.data.regs regHp + n ∨ c0.data.regs regHp + n + desAlloc w t' a ≤ x) →
        c'.data.mem x = c1.data.mem x) →
      Repr w sEnc (c0.data.regs regHp) (c0.data.regs regHp + n + desAlloc w t' a) c'.data.mem
        t' a (c'.data.mem (c0.data.regs regHp + if b' then 1 else 0)) →
      Repr w sEnc (c0.data.regs regHp) (c0.data.regs regHp + n + desAlloc w t' a) c'.data.mem
        t v (c0.data.regs regHp))
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (dC : DetB (spec := spec) w M p o (desCode t' o (ρ ++ [b]) b').length
      (DesPre w R t' a (ρ ++ [b]) b' ws') g (DesPost w R t' a (ρ ++ [b]) b' ws')
      (desTime w t' a (ρ ++ [b]) b')) :
    DetB (spec := spec) w M p o (desCode t' o (ρ ++ [b]) b').length
      (fun c1 => ∃ c0, DesPre w R t v ρ b (tag :: ws') c0 ∧ c1.data = (execs P c0).data) g
      (fun c1 c' => ∀ c0, DesPre w R t v ρ b (tag :: ws') c0 →
        c1.data = (execs P c0).data → DesPost w R t v ρ b (tag :: ws') c0 c')
      (desTime w t' a (ρ ++ [b]) b') := by
  refine dC.mono' (fun c1 ⟨c0, h0, e⟩ => ?_) (fun c1 _ _ hq c0 h0 e => ?_) le_rfl
  · obtain ⟨hm, hmD, hh, hsb, hr⟩ := hmid c0 c1 h0 e; have hf := h0.fit; rw [halloc] at hf
    exact child_pre h0 t' a b' 1 ws' (by simp only [List.length_cons]; omega)
      (fun i _ => by simp only [Nat.add_comm 1 i, List.getElem_cons_succ])
      (fun x hx hlt => hm x hx (Or.inl hlt)) hmD
      (by rw [hr rR fne fne fne fne fne fne fne fne, h0.hR])
      (by rw [hr rONE fne fne fne fne fne fne fne fne, h0.one])
      (by rw [hr rZ fne fne fne fne fne fne fne fne, h0.zero])
      (by rw [hr rWR fne fne fne fne fne fne fne fne, h0.wr])
      (by rw [hh]; omega) hsb (by rw [hh]; exact fits_mono hf (by omega))
  · obtain ⟨hm, hmD, hh, hsb, hr⟩ := hmid c0 c1 h0 e
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := post_one h0 t' a b' ws' n hm hmD hh hb' hq
    have e2 : c0.data.regs regHp + desAlloc w t v = c0.data.regs regHp + n + desAlloc w t' a := by
      rw [halloc]; omega
    exact ⟨by rw [q1, e2], by rw [q2, hsb, List.length_cons]; omega,
      by rw [q3, e2]; exact hrepr c0 c1 _ h0 e q5 (Repr_lower_all (by omega) t' _ _ q4),
      fun x hx hout => q6 x hx (e2 ▸ hout),
      fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
        rw [q7 i i1 i2 i3 i4 i5 i6 i7 i8, hr i i1 i2 i3 i4 i5 i6 i7 i8]⟩

private theorem wrap_pref {o o2 L T : Nat} {ρ : List Bool} {b : Bool} {R : Nat} {t : Ty S}
    {v : t.denote} {ws : List Nat} {P : List (RAMInstr numRegs)} {g : RAMCfg numRegs → RAMCfg numRegs}
    (hP : BlockAt p o P) (ho : o + P.length = o2) (hsafe : ∀ c, DesPre w R t v ρ b ws c → SafeAll w P c)
    (hl : P.length + L = (desCode t o ρ b).length) (ht : P.length + T ≤ desTime w t v ρ b)
    (hB : DetB (spec := spec) w M p o2 L
      (fun c1 => ∃ c0, DesPre w R t v ρ b ws c0 ∧ c1.data = (execs P c0).data) g
      (fun c1 c' => ∀ c0, DesPre w R t v ρ b ws c0 → c1.data = (execs P c0).data →
        DesPost w R t v ρ b ws c0 c') T) :
    ∃ g', DetB (spec := spec) w M p o (desCode t o ρ b).length (DesPre w R t v ρ b ws) g'
      (DesPost w R t v ρ b ws) (desTime w t v ρ b) :=
  ⟨_, Ser.DetB.len_eq ((det_prefix (spec := spec) hP ho hsafe hB).mono'
    (fun _ h => h) (fun _ _ _ h => h) ht) hl⟩

/-- **The result deserializer** (value-relative flatness `ValFlat t v`). -/
theorem des_det_valFlat (hw : 0 < w) :
    ∀ (t : Ty S) (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (v : t.denote) (ws : List Nat),
      ValFlat t v → ValFitsW w sEnc t v → t.LooseWordEnc w v ws → BlockAt p o (desCode t o ρ b) →
      ∃ g, DetB (spec := spec) w M p o (desCode t o ρ b).length (DesPre w R t v ρ b ws) g
        (DesPost w R t v ρ b ws) (desTime w t v ρ b)
  | .unit, o, ρ, b, R, v, ws, _, _, he, hc => des_unit o ρ b R v ws he hc
  | .bool, o, ρ, b, R, v, ws, _, _, he, hc => des_bool o ρ b R v ws he hc
  | .nat, o, ρ, b, R, v, ws, _, hv, he, hc => des_nat hw o ρ b R v ws he hv hc
  | .base bs, o, ρ, b, R, v, ws, _, hv, he, hc => des_base hw o ρ b R bs v ws he hv hc
  | .opt t, o, ρ, b, R, v, ws, ht, hv, henc, hcode => by
      have hc' : BlockAt p o (optP ρ b ++ iteC (.eq rT rZ) (o + (dstCode ρ b).length + 2)
          (fun o' => [.store rD regHp, .bin .add regHp regHp rONE] ++ desCode t (o' + 2) (ρ ++ [b]) false)
          (fun _ => [.store rD rZ])) := by simp only [desCode] at hcode; rwa [optP, List.append_assoc]
      have ho : o + (optP ρ b).length = o + (dstCode ρ b).length + 2 := by
        simp only [optP, List.length_append, List.length_cons, List.length_nil]; omega
      have hI := hc'.right; rw [ho] at hI; obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hI
      cases v with
      | none =>
        subst henc
        have dT := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hT).mono'
          (Pre' := fun c1 => ∃ c0, DesPre w R (.opt t) none ρ b [0] c0 ∧ c1.data = (execs (optP ρ b) c0).data)
          (Q' := fun c1 c' => ∀ c0, DesPre w R (.opt t) none ρ b [0] c0 → c1.data = (execs (optP ρ b) c0).data →
            DesPost w R (.opt t) none ρ b [0] c0 c')
          (fun _ _ => ⟨trivial, trivial⟩) (fun c1 _ _ _ c0 h0 e => by
            obtain ⟨m1, d1, -, s1, r1⟩ := optP_data ρ b c0 h0.one; rw [h0.hR] at d1
            have em : (execs [.store rD rZ] c1).data.mem = Function.update c0.data.mem (dst c0.data.mem R ρ b) 0 := by
              ev_ram [e, m1, d1, r1 rZ fne fne fne fne, h0.zero]
            exact ⟨by ev_ram [e, r1 regHp fne fne fne fne, desAlloc], by ev_ram [e, s1, List.length_singleton],
              by rw [em]; simp only [Interface.Repr, Function.update_self],
              fun a ha _ => by rw [em, Function.update_of_ne ha],
              fun i i1 _ i3 _ i5 _ i7 _ => by ev_ram [e, r1 i i1 i5 i3 i7]⟩) le_rfl
        refine wrap_pref hc'.left ho (fun _ h => optP_safe h (by simp))
          (by simp only [desCode, optP, iteC, List.length_append, List.length_cons, List.length_nil]; omega)
          (by simp only [desTime, optP, dstCode_length, List.length_append, List.length_cons, List.length_nil]; omega)
          (det_ite_true (.eq rT rZ) (Pre := fun c1 => ∃ c0, DesPre w R (.opt t) none ρ b [0] c0 ∧ c1.data = (execs (optP ρ b) c0).data)
            hbr hj dT (fun _ _ ⟨c0, h0, e⟩ => by
            obtain ⟨-, -, t1, -, r1⟩ := optP_data ρ b c0 h0.one; have hb0 := h0.buf 0 Nat.zero_lt_one
            simp only [condHolds, decide_eq_true_eq]
            rw [e, t1, r1 rZ fne fne fne fne, h0.zero]; simpa only [Nat.add_zero, List.getElem_cons_zero] using hb0)
            (fun _ _ h => h))
      | some a =>
        obtain ⟨ws', rfl, henc'⟩ := henc
        have hE' : BlockAt p (o + (dstCode ρ b).length + 2 + 1)
            ([.store rD regHp, .bin .add regHp regHp rONE] ++
              desCode t (o + (dstCode ρ b).length + 2 + 1 + 2) (ρ ++ [b]) false) := hE
        obtain ⟨_, dC⟩ := des_det_valFlat hw t _ (ρ ++ [b]) false R a ws' ht hv henc' hE'.right
        let P2 := optP ρ b ++ [.store rD regHp, .bin .add regHp regHp rONE]
        have hP2 : ∀ c0, DesPre w R (.opt t) (some a) ρ b (1 :: ws') c0 →
            (execs P2 c0).data = (execs [.store rD regHp, .bin .add regHp regHp rONE] (execs (optP ρ b) c0)).data :=
          fun c0 _ => by rw [execs_append]
        have dA := child_arm (P := P2) (t := .opt t) (t' := t) (v := some a) (a := a) (b' := false) (n := 1)
          (by simp) rfl (fun c0 c2 h0 e => by
            rw [hP2 c0 h0] at e
            obtain ⟨m1, d1, -, s1, r1⟩ := optP_data ρ b c0 h0.one; rw [h0.hR] at d1
            obtain ⟨lm, lh, lr⟩ := link_data (execs (optP ρ b) c0) (by rw [r1 rONE fne fne fne fne, h0.one])
            exact ⟨fun x hx _ => by rw [e, lm, d1, m1, Function.update_of_ne hx],
              by rw [e, lm, d1, Function.update_self, r1 regHp fne fne fne fne],
              by rw [e, lh, r1 regHp fne fne fne fne], by rw [e, lr rSB fne, s1],
              fun i i1 _ i3 _ i5 _ i7 i8 => by rw [e, lr i i8, r1 i i1 i5 i3 i7]⟩)
          (fun c0 _ _ h0 _ _ hr =>
            ⟨by have := h0.dlt; omega, le_rfl, by omega, by simpa only [Bool.false_eq_true, ite_false, Nat.add_zero] using hr⟩) dC
        have dL := det_prefix (spec := spec) (Pre := fun c1 => ∃ c0, DesPre w R (.opt t) (some a) ρ b (1 :: ws') c0 ∧
            c1.data = (execs (optP ρ b) c0).data)
          (Q := fun c1 c' => ∀ c0, DesPre w R (.opt t) (some a) ρ b (1 :: ws') c0 →
            c1.data = (execs (optP ρ b) c0).data → DesPost w R (.opt t) (some a) ρ b (1 :: ws') c0 c')
          hE'.left rfl (fun _ ⟨c0, h0, e1⟩ => by
            obtain ⟨-, -, -, -, r1⟩ := optP_data ρ b c0 h0.one; have hf := h0.fit; simp only [desAlloc] at hf
            ev_ram [e1, r1 regHp fne fne fne fne, r1 rONE fne fne fne fne, h0.one]; exact fits_mono hf (by omega))
          (dA.mono' (fun _ ⟨c1, ⟨c0, h0, e1⟩, e2⟩ => ⟨c0, h0, by rw [e2, hP2 c0 h0]; simp only [execs, exec, e1]⟩)
            (fun _ _ _ hq _ _ e2 c0 h0 e1 => hq c0 h0 (by rw [e2, hP2 c0 h0]; simp only [execs, exec, e1])) le_rfl)
        refine wrap_pref hc'.left ho (fun _ h => optP_safe h (Nat.zero_lt_succ _))
          (by simp only [desCode, optP, iteC, List.length_append, List.length_cons, List.length_nil]; omega)
          (by simp only [desTime, optP, dstCode_length, List.length_append, List.length_cons, List.length_nil]; omega)
          ((det_ite_false (.eq rT rZ) (Pre := fun c1 => ∃ c0, DesPre w R (.opt t) (some a) ρ b (1 :: ws') c0 ∧ c1.data = (execs (optP ρ b) c0).data)
            hbr hj (Ser.DetB.len_eq dL (by simp only [List.length_append, List.length_cons, List.length_nil]))
            (fun _ _ ⟨c0, h0, e⟩ => by
              obtain ⟨-, -, t1, -, r1⟩ := optP_data ρ b c0 h0.one; have hb0 := h0.buf 0 (Nat.zero_lt_succ _)
              simp only [condHolds, decide_eq_false_iff_not]
              rw [e, t1, r1 rZ fne fne fne fne, h0.zero]; simp only [Nat.add_zero, List.getElem_cons_zero] at hb0; omega)
            (fun _ _ h => h)).mono' (fun _ h => h)
            (fun _ _ _ hq c0 h0 e => desPost_data rfl (goto_data _ _) (hq c0 h0 e)) le_rfl)
  | .sum t u, o, ρ, b, R, v, ws, ht, hv, henc, hcode => by
      have hc' : BlockAt p o (sumP ρ b ++ iteC (.eq rT rZ) (o + (dstCode ρ b).length + 7)
          (fun o' => desCode u o' (ρ ++ [b]) true) (fun o' => desCode t o' (ρ ++ [b]) true)) := by
        simp only [desCode] at hcode; rwa [sumP, List.append_assoc]
      have ho : o + (sumP ρ b).length = o + (dstCode ρ b).length + 7 := by
        simp only [sumP, List.length_append, List.length_cons, List.length_nil]; omega
      have hI := hc'.right; rw [ho] at hI; obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hI
      have hmidS : ∀ (tag : Nat) (ws' : List Nat) (c0 c1 : RAMCfg numRegs),
          DesPre w R (.sum t u) v ρ b (tag :: ws') c0 → c1.data = (execs (sumP ρ b) c0).data →
          (∀ x, x ≠ dst c0.data.mem R ρ b →
            (x < c0.data.regs regHp ∨ c0.data.regs regHp + 2 ≤ x) → c1.data.mem x = c0.data.mem x) ∧
          c1.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧
          c1.data.regs regHp = c0.data.regs regHp + 2 ∧ c1.data.regs rSB = c0.data.regs rSB + 1 ∧
          (∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ regHp →
            c1.data.regs i = c0.data.regs i) := fun tag ws' c0 c1 h0 e => by
        obtain ⟨m, -, hh, hs, hr⟩ := sumP_data ρ b c0 h0.one; rw [h0.hR] at m; have hDh := h0.dlt
        exact ⟨fun x hx ho' => by rw [e, m, Function.update_of_ne (by omega), Function.update_of_ne hx],
          by rw [e, m, Function.update_of_ne (by omega), Function.update_self], by rw [e, hh], by rw [e, hs],
          fun i i1 _ i3 _ i5 i6 i7 i8 => by rw [e, hr i i1 i5 i3 i6 i7 i8]⟩
      have htagS : ∀ (tag : Nat) (ws' : List Nat) (c0 c1 : RAMCfg numRegs),
          DesPre w R (.sum t u) v ρ b (tag :: ws') c0 → c1.data = (execs (sumP ρ b) c0).data →
          c1.data.mem (c0.data.regs regHp) = tag := fun tag ws' c0 c1 h0 e => by
        obtain ⟨m, -, -, -, -⟩ := sumP_data ρ b c0 h0.one; rw [h0.hR] at m
        have hsb := h0.sb; have hdsb := h0.dsb
        have hb0 : c0.data.mem (c0.data.regs rSB) = tag := by
          simpa only [Nat.add_zero, List.getElem_cons_zero] using h0.buf 0 (Nat.zero_lt_succ _)
        rw [e, m, Function.update_self, Function.update_of_ne (by simp only [List.length_cons] at hdsb hsb; omega), hb0]
      cases v with
      | inl a =>
        obtain ⟨ws', rfl, henc'⟩ := henc
        obtain ⟨_, dC⟩ := des_det_valFlat hw t _ (ρ ++ [b]) true R a ws' ht hv henc' hT
        have dA := child_arm (P := sumP ρ b) (t := .sum t u) (t' := t) (v := .inl a) (a := a) (b' := true) (n := 2) (by simp) rfl
          (hmidS 0 ws') (fun c0 c1 _ h0 e q5 hr =>
            ⟨by have := h0.dlt; omega, le_rfl, by omega,
              by rw [q5 _ (by simp) (Or.inl (by omega)), htagS 0 ws' c0 c1 h0 e], hr⟩) dC
        exact wrap_pref hc'.left ho (fun _ h => sumP_safe h (Nat.zero_lt_succ _) (by simp only [desAlloc]; omega))
          (by simp only [desCode, sumP, iteC, List.length_append, List.length_cons, List.length_nil]; omega)
          (by simp only [desTime, sumP, dstCode_length, List.length_append, List.length_cons, List.length_nil]; omega)
          (det_ite_true (.eq rT rZ) (Pre := fun c1 => ∃ c0, DesPre w R (.sum t u) (.inl a) ρ b (0 :: ws') c0 ∧ c1.data = (execs (sumP ρ b) c0).data)
            hbr hj dA (fun _ _ ⟨c0, h0, e⟩ => by
              obtain ⟨t1, z1⟩ := sumP_tag ρ b c0 h0; simp only [condHolds, decide_eq_true_eq]; rw [e, t1, z1])
            (fun _ _ h => h))
      | inr a =>
        obtain ⟨ws', rfl, henc'⟩ := henc
        obtain ⟨_, dC⟩ := des_det_valFlat hw u _ (ρ ++ [b]) true R a ws' ht hv henc' hE
        have dA := child_arm (P := sumP ρ b) (t := .sum t u) (t' := u) (v := .inr a) (a := a) (b' := true) (n := 2) (by simp) rfl
          (hmidS 1 ws') (fun c0 c1 _ h0 e q5 hr =>
            ⟨by have := h0.dlt; omega, le_rfl, by omega,
              by rw [q5 _ (by simp) (Or.inl (by omega)), htagS 1 ws' c0 c1 h0 e], hr⟩) dC
        exact wrap_pref hc'.left ho (fun _ h => sumP_safe h (Nat.zero_lt_succ _) (by simp only [desAlloc]; omega))
          (by simp only [desCode, sumP, iteC, List.length_append, List.length_cons, List.length_nil]; omega)
          (by simp only [desTime, sumP, dstCode_length, List.length_append, List.length_cons, List.length_nil]; omega)
          ((det_ite_false (.eq rT rZ) (Pre := fun c1 => ∃ c0, DesPre w R (.sum t u) (.inr a) ρ b (1 :: ws') c0 ∧ c1.data = (execs (sumP ρ b) c0).data)
            hbr hj dA (fun _ _ ⟨c0, h0, e⟩ => by
              obtain ⟨t1, z1⟩ := sumP_tag ρ b c0 h0; simp only [condHolds, decide_eq_false_iff_not]; rw [e, t1, z1]; omega)
            (fun _ _ h => h)).mono' (fun _ h => h)
            (fun _ _ _ hq c0 h0 e => desPost_data rfl (goto_data _ _) (hq c0 h0 e)) le_rfl)
  | .prod t u, o, ρ, b, R, v, ws, ht, hv, henc, hcode => by
      obtain ⟨w1, w2, rfl, he1, he2⟩ := henc
      set o1 := o + (dstCode ρ b).length + 3
      have hc' : BlockAt p o (prodP ρ b ++ (desCode t o1 (ρ ++ [b]) false ++
          desCode u (o1 + (desCode t o1 (ρ ++ [b]) false).length) (ρ ++ [b]) true)) := by
        simp only [desCode] at hcode; rwa [prodP, List.append_assoc]
      have ho : o + (prodP ρ b).length = o1 := by
        simp only [prodP, o1, List.length_append, List.length_cons, List.length_nil]; omega
      have hI := hc'.right; rw [ho] at hI
      obtain ⟨g1, d1⟩ := des_det_valFlat hw t o1 (ρ ++ [b]) false R v.1 w1 ht.1 hv.1 he1 hI.left
      obtain ⟨_, d2⟩ := des_det_valFlat hw u _ (ρ ++ [b]) true R v.2 w2 ht.2 hv.2 he2 hI.right
      let Pre0 : RAMCfg numRegs → Prop := DesPre w R (.prod t u) v ρ b (w1 ++ w2)
      let PreA : RAMCfg numRegs → Prop := fun c1 => ∃ c0, Pre0 c0 ∧ c1.data = (execs (prodP ρ b) c0).data
      have mid : ∀ c0 c1 : RAMCfg numRegs, Pre0 c0 → c1.data = (execs (prodP ρ b) c0).data →
          (∀ x, x ≠ dst c0.data.mem R ρ b → c1.data.mem x = c0.data.mem x) ∧
          c1.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧ c1.data.regs regHp = c0.data.regs regHp + 2 ∧
          (∀ i, i ≠ rX → i ≠ rD → i ≠ regHp → c1.data.regs i = c0.data.regs i) := fun c0 c1 h0 e => by
        obtain ⟨m, hh, hr⟩ := prodP_data ρ b c0 h0.one; rw [h0.hR] at m
        exact ⟨fun x hx => by rw [e, m, Function.update_of_ne hx], by rw [e, m, Function.update_self],
          by rw [e, hh], fun i i1 i2 i3 => by rw [e, hr i i1 i2 i3]⟩
      have hfa : ∀ c0 : RAMCfg numRegs, Pre0 c0 → Fits w (c0.data.regs regHp + 2 + desAlloc w t v.1 + desAlloc w u v.2 + 2) :=
        fun _ h0 => by have hf := h0.fit; simp only [desAlloc] at hf; exact fits_mono hf (by omega)
      have after1 : ∀ c0 c1 c2 : RAMCfg numRegs, Pre0 c0 → c1.data = (execs (prodP ρ b) c0).data →
          DesPost w R t v.1 (ρ ++ [b]) false w1 c1 c2 →
          (∀ x, x ≠ dst c0.data.mem R ρ b → (x < c0.data.regs regHp ∨ c0.data.regs regHp + 2 + desAlloc w t v.1 ≤ x) → c2.data.mem x = c0.data.mem x) ∧
          c2.data.mem (dst c0.data.mem R ρ b) = c0.data.regs regHp ∧ c2.data.regs regHp = c0.data.regs regHp + (2 + desAlloc w t v.1) ∧
          c2.data.regs rSB = c0.data.regs rSB + w1.length ∧
          Repr w sEnc (c0.data.regs regHp + 2) (c0.data.regs regHp + 2 + desAlloc w t v.1) c2.data.mem t v.1 (c2.data.mem (c0.data.regs regHp)) ∧
          (∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ regHp → c2.data.regs i = c0.data.regs i) := fun c0 c1 c2 h0 e hq => by
        obtain ⟨hm, hmD, hh, hr⟩ := mid c0 c1 h0 e
        obtain ⟨q1, q2, q3, q4, -, q6, q7⟩ := post_one h0 t v.1 false w1 2 (fun x hx _ => hm x hx) hmD hh (by simp) hq
        exact ⟨q6, q3, by rw [q1]; omega, by rw [q2, hr rSB fne fne fne],
          by simpa only [Bool.false_eq_true, ite_false, Nat.add_zero] using q4,
          fun i i1 i2 i3 i4 i5 i6 i7 i8 => by rw [q7 i i1 i2 i3 i4 i5 i6 i7 i8, hr i i1 i5 i8]⟩
      have d1' := d1.mono' (Pre' := PreA) (Q' := fun c1 c2 => PreA c1 ∧ DesPost w R t v.1 (ρ ++ [b]) false w1 c1 c2)
        (fun c1 ⟨c0, h0, e⟩ => by
          obtain ⟨hm, hmD, hh, hr⟩ := mid c0 c1 h0 e
          exact child_pre h0 t v.1 false 0 w1 (by simp only [List.length_append]; omega)
            (fun i hi => by simp only [Nat.zero_add]; rw [List.getElem_append_left hi])
            (fun x hx _ => hm x hx) hmD (by rw [hr rR fne fne fne, h0.hR]) (by rw [hr rONE fne fne fne, h0.one])
            (by rw [hr rZ fne fne fne, h0.zero]) (by rw [hr rWR fne fne fne, h0.wr])
            (by rw [hh]; simp) (by rw [hr rSB fne fne fne, Nat.add_zero])
            (by rw [hh]; exact fits_mono (hfa c0 h0) (by omega)))
        (fun _ _ h hq => ⟨h, hq⟩) le_rfl
      have d12 := det_seq d1' d2 fun c1 _ _ ⟨⟨c0, h0, e⟩, hq⟩ => by
        obtain ⟨hm, hmD, hh, hsb, -, hr⟩ := after1 c0 c1 _ h0 e hq
        exact child_pre h0 u v.2 true w1.length w2 (by simp only [List.length_append, le_refl])
          (fun i _ => by rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp only [Nat.add_sub_cancel_left])
          (fun x hx hlt => hm x hx (Or.inl hlt)) hmD
          (by rw [hr rR fne fne fne fne fne fne fne fne, h0.hR])
          (by rw [hr rONE fne fne fne fne fne fne fne fne, h0.one])
          (by rw [hr rZ fne fne fne fne fne fne fne fne, h0.zero])
          (by rw [hr rWR fne fne fne fne fne fne fne fne, h0.wr])
          (by rw [hh]; simp; omega) hsb (by rw [hh]; exact fits_mono (hfa c0 h0) (by omega))
      exact wrap_pref hc'.left ho (fun _ h => prodP_safe h (by simp only [desAlloc]; omega))
        (by simp only [desCode, prodP, o1, List.length_append, List.length_cons, List.length_nil]; omega)
        (by simp only [desTime, prodP, dstCode_length, List.length_append, List.length_cons, List.length_nil]; omega)
        (d12.mono' (fun _ h => h) (fun c1 _ _ ⟨⟨_, hq1⟩, hq2⟩ c0 h0 e => by
          obtain ⟨hm, hmD, hh, hsb, hr1, hr⟩ := after1 c0 c1 (g1 c1) h0 e hq1; have hDh := h0.dlt
          obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := post_one (c1 := g1 c1) h0 u v.2 true w2 (2 + desAlloc w t v.1)
            (fun x hx hout => hm x hx (by omega)) hmD hh (by simp; omega) hq2
          simp only [ite_true] at q4 q5; set h := c0.data.regs regHp
          have e2 : h + desAlloc w (.prod t u) v = h + (2 + desAlloc w t v.1) + desAlloc w u v.2 := by
            simp only [desAlloc]; omega
          refine ⟨by rw [q1, e2], by rw [q2, hsb, List.length_append]; omega, ?_,
            fun x hx hout => q6 x hx (e2 ▸ hout),
            fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
              rw [q7 i i1 i2 i3 i4 i5 i6 i7 i8, hr i i1 i2 i3 i4 i5 i6 i7 i8]⟩
          rw [q3, e2]
          refine ⟨by omega, le_rfl, by omega, ?_, Repr_lower_all (hb' := h) (by omega) u _ _ q4⟩
          rw [q5 h (by omega) (Or.inl (by omega))]
          exact Repr_lower_all (hb' := h) (Nat.le_add_right h 2) t _ _
            (Repr_mono w sEnc _ (by omega) t v.1 _
              (Repr_stable w sEnc (fun x _ _ => q5 x (by omega) (Or.inl (by omega))) t v.1 _ hr1))) le_rfl)
  | .list _, _, _, _, _, _, _, ht, _, _, _ | .tbl _, _, _, _, _, _, _, ht, _, _, _ => ht.elim

/-- **The result deserializer** for statically flat types (`tyFlat t`). -/
theorem des_det (hw : 0 < w) (t : Ty S) (ht : tyFlat t) (o : Nat) (ρ : List Bool) (b : Bool)
    (R : Nat) (v : t.denote) (ws : List Nat) (hv : ValFitsW w sEnc t v)
    (henc : t.LooseWordEnc w v ws) (hcode : BlockAt p o (desCode t o ρ b)) :
    ∃ g, DetB (spec := spec) w M p o (desCode t o ρ b).length (DesPre w R t v ρ b ws) g
      (DesPost w R t v ρ b ws) (desTime w t v ρ b) :=
  des_det_valFlat hw t o ρ b R v ws (valFlat_of_tyFlat t ht v) hv henc hcode

end Main

section Bounds

/-- Code size of the deserializer (independent of the offset, `desCode_length`). -/
@[expose] def desSz (t : Ty S) (ρ : List Bool) (b : Bool) : Nat := (desCode t 0 ρ b).length

theorem desCode_length (t : Ty S) (o : Nat) (ρ : List Bool) (b : Bool) :
    (desCode t o ρ b).length = desSz t ρ b := by
  unfold desSz
  induction t generalizing o ρ b with
  | opt t ih => simp only [desCode, iteC, List.length_append, List.length_cons, ih _ (ρ ++ [b])]
  | sum t u iht ihu => simp only [desCode, iteC, List.length_append, List.length_cons, iht _ (ρ ++ [b]), ihu _ (ρ ++ [b])]
  | prod t u iht ihu => simp only [desCode, List.length_append, iht _ (ρ ++ [b]), ihu _ (ρ ++ [b])]
  | _ => simp only [desCode, List.length_append, Nav.copyLoop_length]

/-- Closed code-size bound of the deserializer: quadratic in `tyNodes t`. -/
theorem desSz_le : ∀ (t : Ty S) (o : Nat) (ρ : List Bool) (b : Bool),
    (desCode t o ρ b).length ≤ tyNodes t * (2 * ρ.length + 2 * tyNodes t + 20)
  | .list _, _, _, _ | .tbl _, _, _, _ => Nat.zero_le _
  | .unit, _, ρ, _ | .bool, _, ρ, _ | .nat, _, ρ, _ | .base _, _, ρ, _ => by
      have := navCode_length_le ρ
      simp only [desCode, dstCode_length, tyNodes, Ser.basePre, Nav.copyLoop_length,
        List.length_append, List.length_cons, List.length_nil]; omega
  | .opt t, o, ρ, b => by
      have := navCode_length_le ρ; have ih := desSz_le t 0 (ρ ++ [b]) false
      simp only [desCode, iteC, dstCode_length, tyNodes, desCode_length, List.length_append, List.length_cons, List.length_nil] at ih ⊢; nlinarith
  | .sum t u, o, ρ, b => by
      have := navCode_length_le ρ
      have ih1 := desSz_le u 0 (ρ ++ [b]) true; have ih2 := desSz_le t 0 (ρ ++ [b]) true
      simp only [desCode, iteC, dstCode_length, tyNodes, desCode_length, List.length_append, List.length_cons, List.length_nil] at ih1 ih2 ⊢; nlinarith
  | .prod t u, o, ρ, b => by
      have := navCode_length_le ρ
      have ih1 := desSz_le t 0 (ρ ++ [b]) false; have ih2 := desSz_le u 0 (ρ ++ [b]) true
      simp only [desCode, dstCode_length, tyNodes, desCode_length, List.length_append, List.length_cons, List.length_nil] at ih1 ih2 ⊢; nlinarith

/-- Closed code-size bound of the serializer: quadratic in `tyNodes t`. -/
theorem serSz_le : ∀ (t : Ty S) (o : Nat) (π : List Bool),
    (Ser.serCode t o π).length ≤ tyNodes t * (2 * π.length + 2 * tyNodes t + 20)
  | .unit, _, _ | .list _, _, _ | .tbl _, _, _ => Nat.zero_le _
  | .bool, _, π | .nat, _, π | .base _, _, π => by
      have := navCode_length_le π
      simp only [Ser.serCode, tyNodes, Ser.basePre, Nav.copyLoop_length,
        List.length_append, List.length_cons, List.length_nil]; omega
  | .opt t, o, π => by
      have := navCode_length_le π; have ih := serSz_le t 0 (π ++ [false])
      simp only [Ser.serCode, iteC, tyNodes, Ser.serCode_length, List.length_append, List.length_cons, List.length_nil] at ih ⊢; nlinarith
  | .sum t u, o, π => by
      have := navCode_length_le π
      have ih1 := serSz_le u 0 (π ++ [true]); have ih2 := serSz_le t 0 (π ++ [true])
      simp only [Ser.serCode, iteC, tyNodes, Ser.serCode_length, List.length_append, List.length_cons, List.length_nil] at ih1 ih2 ⊢; nlinarith
  | .prod t u, o, π => by
      have ih1 := serSz_le t 0 (π ++ [false]); have ih2 := serSz_le u 0 (π ++ [true])
      simp only [Ser.serCode, tyNodes, Ser.serCode_length, List.length_append, List.length_singleton] at ih1 ih2 ⊢; nlinarith

/-- `desTime` is linear in the words allocated, plus a `nodes × (depth + nodes)` overhead. -/
theorem desTime_le [SigCodec S] (w : Nat) : ∀ (t : Ty S) (v : t.denote) (ρ : List Bool) (b : Bool),
    desTime w t v ρ b ≤ tyNodes t * (2 * ρ.length + 2 * tyNodes t + 14) + 7 * desAlloc w t v
  | .list _, _, _, _ | .tbl _, _, _, _ => Nat.zero_le _
  | .unit, _, ρ, _ | .bool, _, ρ, _ | .nat, _, ρ, _ | .base _, _, ρ, _ => by
      have := navCode_length_le ρ; simp only [desTime, tyNodes, desAlloc]; omega
  | .opt t, none, ρ, _ => by have := navCode_length_le ρ; simp only [desTime, tyNodes, desAlloc]; nlinarith
  | .opt t, some a, ρ, b => by
      have := navCode_length_le ρ; have ih := desTime_le w t a (ρ ++ [b]) false
      simp only [desTime, tyNodes, desAlloc, List.length_append, List.length_singleton] at ih ⊢; nlinarith
  | .sum t u, .inl a, ρ, b => by
      have := navCode_length_le ρ; have ih := desTime_le w t a (ρ ++ [b]) true
      simp only [desTime, tyNodes, desAlloc, List.length_append, List.length_singleton] at ih ⊢; nlinarith
  | .sum t u, .inr a, ρ, b => by
      have := navCode_length_le ρ; have ih := desTime_le w u a (ρ ++ [b]) true
      simp only [desTime, tyNodes, desAlloc, List.length_append, List.length_singleton] at ih ⊢; nlinarith
  | .prod t u, v, ρ, b => by
      have := navCode_length_le ρ
      have ih1 := desTime_le w t v.1 (ρ ++ [b]) false
      have ih2 := desTime_le w u v.2 (ρ ++ [b]) true
      simp only [desTime, tyNodes, desAlloc, List.length_append, List.length_singleton] at ih1 ih2 ⊢; nlinarith

end Bounds

end Computational.Proofs.WordRAM.Compile.MacroWord.DesComp
