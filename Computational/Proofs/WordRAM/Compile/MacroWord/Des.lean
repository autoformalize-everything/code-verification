/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

/-! # Result deserializer: primitives, composite cases, and bounds (H7). **Not trusted.** -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroWord.Des

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond Fits
  wordsFor writeWords unpackWords wordBits packBits natToBits)
open _root_.ReductionDsl (Sig Ty SigCodec)
open MacroWord.Nav (CopyInv NavIn copyLoop fits_mono fne_of navCode navCode_data navCode_length_le
  navCode_safe navFrom navFrom_append rC rD rI rN rONE rR rSB rT rWR rX rZ set_mem set_regs
  writeWords_nil)
open RamLib.Spec (BlockSpec BlockAt)
open RamLib.Instr (goto condHolds goto_data)
open Interface (numRegs regHp regFp Repr BlobAt)
open Prims (exec execs SafeAll Safe safeAll_append execs_append execs_cons execs_nil Repr_update
  AgreeOn Repr_stable Repr_mono)
open MacroExtDet (DetB det_straight det_seq)
open MacroWord.Words (writeWords_out writeWords_in range_flatMap_eq)
open MacroWord.Ser (sEnc iteC iteC_parts iteC_length copyLoop_det basePre wordsFor_split
  writeWords_cons writeWords_append writeWords_single)
open RamSymExec.SymExec (execs_onlyWrites execs_noStore)
open DslBitCodecProofs (tyFlat tyNodes)
open OracleComp OracleSpec

variable {S : Sig}

local notation "fne" => fne_of rfl

local macro "ev_ram" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [execs_append, execs_cons, execs_nil, exec, SafeAll, Safe, RAMBinOp.eval,
    set_mem, set_regs, Function.update_apply, Fin.ext_iff, show regHp.val = 0 from rfl,
    Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, Nat.add_zero, List.length_nil, $xs,*])

/-- `rD := navFrom mem rR ρ + b` (the destination cell). -/
@[expose] def dstCode (ρ : List Bool) (b : Bool) : List (RAMInstr numRegs) :=
  navCode ρ ++ (if b then [.bin .add rD rX rONE] else [.copy rD rX])

/-- The destination cell of path `ρ ++ [b]`. -/
@[expose] def dst (mem : Nat → Nat) (R : Nat) (ρ : List Bool) (b : Bool) : Nat :=
  navFrom mem R ρ + if b then 1 else 0

/-- The deserializer of a flat type at offset `o`, with destination `dst mem rR ρ b`. -/
@[expose] def desCode : Ty S → Nat → List Bool → Bool → List (RAMInstr numRegs)
  | .unit, _, ρ, b => dstCode ρ b ++ [.store rD rZ]
  | .bool, _, ρ, b => dstCode ρ b ++ [.load rT rSB, .store rD rT, .bin .add rSB rSB rONE]
  | .nat, _, ρ, b => dstCode ρ b ++
      [.load rN rSB, .bin .add rSB rSB rONE, .load rT rSB, .bin .mul rT rT rN, .store rD rT,
        .bin .add rSB rSB rN]
  | .base _, o, ρ, b => dstCode ρ b ++
      ([.store rD regHp, .copy rC regHp, .copy rX rSB] ++ basePre ++
        copyLoop (o + (dstCode ρ b).length + 3 + basePre.length) ++
        [.copy rSB rX, .copy regHp rC])
  | .opt t, o, ρ, b => dstCode ρ b ++ ([.load rT rSB, .bin .add rSB rSB rONE] ++
      iteC (.eq rT rZ) (o + (dstCode ρ b).length + 2)
        (fun o' => [.store rD regHp, .bin .add regHp regHp rONE] ++ desCode t (o' + 2) (ρ ++ [b]) false)
        (fun _ => [.store rD rZ]))
  | .sum t u, o, ρ, b => dstCode ρ b ++ ([.store rD regHp, .copy rN regHp,
      .bin .add regHp regHp rONE, .bin .add regHp regHp rONE, .load rT rSB, .store rN rT,
      .bin .add rSB rSB rONE] ++
      iteC (.eq rT rZ) (o + (dstCode ρ b).length + 7)
        (fun o' => desCode u o' (ρ ++ [b]) true) (fun o' => desCode t o' (ρ ++ [b]) true))
  | .prod t u, o, ρ, b => dstCode ρ b ++ ([.store rD regHp, .bin .add regHp regHp rONE,
      .bin .add regHp regHp rONE] ++
      (desCode t (o + (dstCode ρ b).length + 3) (ρ ++ [b]) false ++
        desCode u (o + (dstCode ρ b).length + 3 +
          (desCode t (o + (dstCode ρ b).length + 3) (ρ ++ [b]) false).length) (ρ ++ [b]) true))
  | .list _, _, _, _ | .tbl _, _, _, _ => []

/-- Heap words allocated for `v : t`. -/
@[expose] def desAlloc [SigCodec S] (w : Nat) : (t : Ty S) → t.denote → Nat
  | .base b, v => 1 + wordsFor w (sEnc b v).length
  | .unit, _ | .bool, _ | .nat, _ | .opt _, none | .list _, _ | .tbl _, _ => 0
  | .opt t, some a => 1 + desAlloc w t a
  | .prod t u, v => 2 + desAlloc w t v.1 + desAlloc w u v.2
  | .sum t _, .inl a => 2 + desAlloc w t a
  | .sum _ u, .inr b => 2 + desAlloc w u b

/-- Time of `desCode t _ ρ b` on `v`. -/
@[expose] def desTime [SigCodec S] (w : Nat) : (t : Ty S) → t.denote → List Bool → Bool → Nat
  | .unit, _, ρ, _ => (navCode ρ).length + 2
  | .bool, _, ρ, _ => (navCode ρ).length + 4
  | .nat, _, ρ, _ => (navCode ρ).length + 7
  | .base b, v, ρ, _ =>
      (navCode ρ).length + 1 + 3 + 6 + (1 + wordsFor w (sEnc b v).length) * 7 + 1 + 2
  | .opt _, none, ρ, _ => (navCode ρ).length + 1 + 2 + 3
  | .opt t, some a, ρ, b => (navCode ρ).length + 1 + 2 + 4 + desTime w t a (ρ ++ [b]) false
  | .sum t _, .inl a, ρ, b => (navCode ρ).length + 1 + 7 + 2 + desTime w t a (ρ ++ [b]) true
  | .sum _ u, .inr c, ρ, b => (navCode ρ).length + 1 + 7 + 2 + desTime w u c (ρ ++ [b]) true
  | .prod t u, v, ρ, b => (navCode ρ).length + 1 + 3 + desTime w t v.1 (ρ ++ [b]) false +
      desTime w u v.2 (ρ ++ [b]) true
  | .list _, _, _, _ | .tbl _, _, _, _ => 0

section Basic

/-- Value-relative flatness (`ValFlat`): value contains no `list` or `tbl` payload. -/
@[expose] def ValFlat : (t : Ty S) → t.denote → Prop
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ | .opt _, none => True
  | .opt t, some a => ValFlat t a
  | .prod t u, v => ValFlat t v.1 ∧ ValFlat u v.2
  | .sum t _, .inl a => ValFlat t a
  | .sum _ u, .inr b => ValFlat u b
  | .list _, _ | .tbl _, _ => False

theorem valFlat_of_tyFlat : ∀ (t : Ty S), tyFlat t → ∀ v : t.denote, ValFlat t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ | .opt _, _, none => trivial
  | .opt t, ht, some a => valFlat_of_tyFlat t ht a
  | .prod t u, ht, v => ⟨valFlat_of_tyFlat t ht.1 v.1, valFlat_of_tyFlat u ht.2 v.2⟩
  | .sum t _, ht, .inl a => valFlat_of_tyFlat t ht.1 a
  | .sum _ u, ht, .inr b => valFlat_of_tyFlat u ht.2 b
  | .list _, ht, _ | .tbl _, ht, _ => ht.elim

private theorem triePathBelow_lower {mem : Nat → Nat} {hb hb' hp : Nat} (h : hb' ≤ hb) :
    ∀ d p i, Interface.triePathBelow mem hb hp d p i → Interface.triePathBelow mem hb' hp d p i
  | 0, _, _, ht => fun hp0 => ⟨h.trans (ht hp0).1, (ht hp0).2⟩
  | d + 1, _, i, ht => fun hp0 =>
      ⟨h.trans (ht hp0).1, (ht hp0).2.1, triePathBelow_lower h d _ i (ht hp0).2.2⟩

/-- Lowering `hb` keeps any representation (no `tyFlat` restriction). -/
theorem Repr_lower_all {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {mem : Nat → Nat} {hb hb' hp : Nat} (h : hb' ≤ hb) :
    ∀ (t : Ty S) (v : t.denote) (x : Nat),
      Repr w enc hb hp mem t v x → Repr w enc hb' hp mem t v x
  | .base _, _, _, hr => ⟨hr.1, hr.2.1, hr.2.2.1, h.trans hr.2.2.2.1, hr.2.2.2.2⟩
  | .unit, _, _, hr | .bool, _, _, hr | .nat, _, _, hr | .opt _, none, _, hr => hr
  | .opt t, some a, _, hr => ⟨hr.1, h.trans hr.2.1, hr.2.2.1, Repr_lower_all h t a _ hr.2.2.2⟩
  | .prod t u, _, _, hr =>
      ⟨hr.1, h.trans hr.2.1, hr.2.2.1,
        Repr_lower_all h t _ _ hr.2.2.2.1, Repr_lower_all h u _ _ hr.2.2.2.2⟩
  | .sum t _, .inl a, _, hr =>
      ⟨hr.1, h.trans hr.2.1, hr.2.2.1, hr.2.2.2.1, Repr_lower_all h t a _ hr.2.2.2.2⟩
  | .sum _ u, .inr a, _, hr =>
      ⟨hr.1, h.trans hr.2.1, hr.2.2.1, hr.2.2.2.1, Repr_lower_all h u a _ hr.2.2.2.2⟩
  | .list t, _, _, hr =>
      ⟨hr.1, h.trans hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, fun k hk =>
        ⟨h.trans (hr.2.2.2.2.2 k hk).1, (hr.2.2.2.2.2 k hk).2.1,
          Repr_lower_all h t _ _ (hr.2.2.2.2.2 k hk).2.2⟩⟩
  | .tbl t, m, _, hr =>
      ⟨hr.1, h.trans hr.2.1, hr.2.2.1, fun i hi =>
        ⟨triePathBelow_lower h w _ i (hr.2.2.2 i hi).1,
          Repr_lower_all h t (m i) _ (hr.2.2.2 i hi).2⟩⟩

/-- Lowering `hb` keeps a flat representation. -/
theorem Repr_lower [SigCodec S] {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {mem : Nat → Nat} {hb hb' hp : Nat} (h : hb' ≤ hb) :
    ∀ (t : Ty S), tyFlat t → ∀ (v : t.denote) (x : Nat),
      Repr w enc hb hp mem t v x → Repr w enc hb' hp mem t v x :=
  fun t _ v x hr => Repr_lower_all h t v x hr

/-- `NavIn` with strictly increasing cells: every read cell lies below the next node. -/
@[expose] def NavInc (mem : Nat → Nat) (hp : Nat) : Nat → List Bool → Prop
  | _, [] => True
  | x, b :: π => x + (if b then 1 else 0) < hp ∧
      x + (if b then 1 else 0) < mem (x + if b then 1 else 0) ∧
      NavInc mem hp (mem (x + if b then 1 else 0)) π

theorem NavInc.navIn {mem : Nat → Nat} {hp : Nat} :
    ∀ (x : Nat) (π : List Bool), NavInc mem hp x π → NavIn mem hp x π
  | _, [], _ => trivial
  | _, _ :: π, h => ⟨h.1, NavInc.navIn _ π h.2.2⟩

private theorem navFrom_ge {mem : Nat → Nat} {hp : Nat} :
    ∀ (x : Nat) (π : List Bool), NavInc mem hp x π → x ≤ navFrom mem x π
  | _, [], _ => le_rfl
  | _, b :: π, h => by
      have := navFrom_ge _ π h.2.2
      have := h.2.1
      simp only [navFrom]
      cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at * <;> omega

/-- Navigation of an increasing path only reads cells below its end. -/
theorem navInc_stable {mem mem' : Nat → Nat} {hp : Nat} :
    ∀ (x : Nat) (π : List Bool), NavInc mem hp x π →
      (∀ a, a < navFrom mem x π → mem' a = mem a) →
      navFrom mem' x π = navFrom mem x π ∧ NavInc mem' hp x π
  | _, [], _, _ => ⟨rfl, trivial⟩
  | x, b :: π, h, hm => by
      have hge := navFrom_ge _ π h.2.2
      have e : mem' (x + if b then 1 else 0) = mem (x + if b then 1 else 0) :=
        hm _ (by simp only [navFrom] at hge ⊢; have := h.2.1; omega)
      have ih := navInc_stable _ π h.2.2 hm
      simp only [navFrom, NavInc, e]
      exact ⟨ih.1, h.1, h.2.1, ih.2⟩

theorem navInc_mono {mem : Nat → Nat} {hp hp' : Nat} (h : hp ≤ hp') :
    ∀ (x : Nat) (π : List Bool), NavInc mem hp x π → NavInc mem hp' x π
  | _, [], _ => trivial
  | _, _ :: π, hn => ⟨Nat.lt_of_lt_of_le hn.1 h, hn.2.1, navInc_mono h _ π hn.2.2⟩

theorem navInc_append (mem : Nat → Nat) (hp : Nat) : ∀ (x : Nat) (π : List Bool) (b : Bool),
    NavInc mem hp x π → navFrom mem x π + (if b then 1 else 0) < hp →
    navFrom mem x π + (if b then 1 else 0) < mem (navFrom mem x π + if b then 1 else 0) →
    NavInc mem hp x (π ++ [b])
  | _, [], _, _, h, h' => ⟨h, h', trivial⟩
  | _, _ :: π, b, h, h', h'' => ⟨h.1, h.2.1, navInc_append mem hp _ π b h.2.2 h' h''⟩

theorem dst_append (mem : Nat → Nat) (R : Nat) (ρ : List Bool) (b b' : Bool) :
    dst mem R (ρ ++ [b]) b' = mem (dst mem R ρ b) + if b' then 1 else 0 := by
  simp only [dst, navFrom_append]

/-- Entry of `desCode t o ρ b` reading the words `ws` at `rSB`; `D = dst mem R ρ b`. -/
structure DesPre [SigCodec S] (w R : Nat) (t : Ty S) (v : t.denote) (ρ : List Bool) (b : Bool)
    (ws : List Nat) (c : RAMCfg numRegs) : Prop where
  hR : c.data.regs rR = R
  one : c.data.regs rONE = 1
  zero : c.data.regs rZ = 0
  wr : c.data.regs rWR = w
  nav : NavInc c.data.mem (c.data.regs regHp) R ρ
  dlt : dst c.data.mem R ρ b < c.data.regs regHp
  sb : c.data.regs rSB + ws.length ≤ c.data.regs regHp
  dsb : dst c.data.mem R ρ b + 1 ≤ c.data.regs rSB ∨
    c.data.regs rSB + ws.length ≤ dst c.data.mem R ρ b
  buf : ∀ i (hi : i < ws.length), c.data.mem (c.data.regs rSB + i) = ws[i]
  fit : Fits w (c.data.regs regHp + desAlloc w t v + 2)

/-- Exit: `v` is represented at `D` in the fresh window `[hp, hp + desAlloc)`. -/
@[expose] def DesPost [SigCodec S] (w R : Nat) (t : Ty S) (v : t.denote) (ρ : List Bool) (b : Bool)
    (ws : List Nat) (c c' : RAMCfg numRegs) : Prop :=
  let D := dst c.data.mem R ρ b; let h := c.data.regs regHp
  c'.data.regs regHp = h + desAlloc w t v ∧ c'.data.regs rSB = c.data.regs rSB + ws.length ∧
  Repr w sEnc h (h + desAlloc w t v) c'.data.mem t v (c'.data.mem D) ∧
  (∀ a, a ≠ D → (a < h ∨ h + desAlloc w t v ≤ a) → c'.data.mem a = c.data.mem a) ∧
  ∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ regHp →
    c'.data.regs i = c.data.regs i

theorem dstCode_data (ρ : List Bool) (b : Bool) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs (dstCode ρ b) c).data.mem = c.data.mem ∧
    (execs (dstCode ρ b) c).data.regs rD = dst c.data.mem (c.data.regs rR) ρ b ∧
    ∀ i, i ≠ rX → i ≠ rD → (execs (dstCode ρ b) c).data.regs i = c.data.regs i := by
  have hd := navCode_data ρ c h1
  cases b <;> refine ⟨by ev_ram [dstCode, hd, Bool.false_eq_true],
    by ev_ram [dstCode, dst, hd, h1, Bool.false_eq_true],
    fun i a d => by
      rw [dstCode, execs_append, execs_onlyWrites [rD] _ _ rfl i (by simp [d]), hd, set_regs,
        Function.update_of_ne a]⟩

theorem dstCode_length (ρ : List Bool) (b : Bool) :
    (dstCode ρ b).length = (navCode ρ).length + 1 := by
  cases b <;> simp only [dstCode, Bool.false_eq_true, ite_false, ite_true, List.length_append,
    List.length_singleton]

end Basic

section LeavesAndBlob

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} [SigCodec S]

theorem desPre_safe_dst {R : Nat} {t : Ty S} {v : t.denote} {ρ : List Bool} {b : Bool}
    {ws : List Nat} {c : RAMCfg numRegs} (h : DesPre w R t v ρ b ws c) :
    SafeAll w (dstCode ρ b) c := by
  have hf : Fits w (c.data.regs regHp) := fits_mono h.fit (by omega)
  rw [dstCode, safeAll_append]
  refine ⟨navCode_safe w _ hf ρ c h.one (h.hR ▸ h.nav.navIn _ _), ?_⟩
  cases b with
  | false => exact ⟨trivial, trivial⟩
  | true =>
    have hd := h.dlt
    simp only [dst, ite_true] at hd
    ev_ram [navCode_data ρ c h.one, h.one, h.hR]
    exact fits_mono hf hd.le

private theorem des_leaf_straight {o : Nat} {ρ : List Bool} {b : Bool} {R : Nat} {t : Ty S}
    {v : t.denote} {ws : List Nat} {tail : List (RAMInstr numRegs)}
    (hcode : BlockAt p o (dstCode ρ b ++ tail))
    (hsafe : ∀ c, DesPre w R t v ρ b ws c → SafeAll w tail (execs (dstCode ρ b) c))
    (hpost : ∀ c, DesPre w R t v ρ b ws c →
      DesPost w R t v ρ b ws c (execs (dstCode ρ b ++ tail) c))
    (ht : (dstCode ρ b ++ tail).length ≤ desTime w t v ρ b) :
    ∃ g, DetB (spec := spec) w M p o (dstCode ρ b ++ tail).length
      (DesPre w R t v ρ b ws) g (DesPost w R t v ρ b ws) (desTime w t v ρ b) :=
  ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode).mono'
    (fun c hc => (safeAll_append ..).2 ⟨desPre_safe_dst hc, hsafe c hc⟩)
    (fun c _ hc _ => hpost c hc) ht⟩

theorem des_unit (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (v : Unit) (ws : List Nat)
    (henc : (Ty.unit (S := S)).LooseWordEnc w v ws)
    (hcode : BlockAt p o (desCode (S := S) .unit o ρ b)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (S := S) .unit o ρ b).length
      (DesPre w R (Ty.unit (S := S)) v ρ b ws) g (DesPost w R (Ty.unit (S := S)) v ρ b ws)
      (desTime w (Ty.unit (S := S)) v ρ b) := by
  subst henc
  refine des_leaf_straight hcode (fun _ _ => ⟨trivial, trivial⟩) (fun c hc => ?_)
    (by simp only [desTime, dstCode_length, List.length_append, List.length_singleton]; omega)
  obtain ⟨m1, d1, r1⟩ := dstCode_data ρ b c hc.one
  exact ⟨by ev_ram [r1 regHp fne fne, desAlloc], by ev_ram [r1 rSB fne fne],
    by ev_ram [Interface.Repr, m1, d1, hc.hR, r1 rZ fne fne, hc.zero],
    fun a ha _ => by ev_ram [m1, d1, hc.hR, ha],
    fun i a _ _ _ d _ _ _ => by ev_ram [r1 i a d]⟩

theorem des_bool (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (v : Bool) (ws : List Nat)
    (henc : (Ty.bool (S := S)).LooseWordEnc w v ws)
    (hcode : BlockAt p o (desCode (S := S) .bool o ρ b)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (S := S) .bool o ρ b).length
      (DesPre w R (Ty.bool (S := S)) v ρ b ws) g (DesPost w R (Ty.bool (S := S)) v ρ b ws)
      (desTime w (Ty.bool (S := S)) v ρ b) := by
  subst henc
  refine des_leaf_straight hcode (fun c hc => ?_) (fun c hc => ?_)
    (by simp only [desTime, dstCode_length, List.length_append, List.length_cons,
      List.length_nil]; omega)
  · obtain ⟨_, _, r1⟩ := dstCode_data ρ b c hc.one
    have hsb := hc.sb
    ev_ram [r1 rSB fne fne, r1 rONE fne fne, hc.one]
    exact fits_mono hc.fit (by simp only [List.length_singleton] at hsb; omega)
  · obtain ⟨m1, d1, r1⟩ := dstCode_data ρ b c hc.one
    have hb0 : c.data.mem (c.data.regs rSB) = if v then 1 else 0 := by
      simpa only [Nat.add_zero, List.getElem_cons_zero] using hc.buf 0 Nat.zero_lt_one
    exact ⟨by ev_ram [r1 regHp fne fne, desAlloc],
      by ev_ram [r1 rSB fne fne, r1 rONE fne fne, hc.one, List.length_singleton],
      by ev_ram [Interface.Repr, m1, d1, hc.hR, r1 rSB fne fne, hb0],
      fun a ha _ => by ev_ram [m1, d1, hc.hR, ha],
      fun i a _ t _ d _ s _ => by
        rw [execs_append, execs_onlyWrites [rT, rSB] _ _ rfl i (by simp [t, s]), r1 i a d]⟩

private theorem nat_ws {n : Nat} {ws : List Nat} (hw : 0 < w) (hn : Fits w n)
    (henc : (Ty.nat (S := S)).LooseWordEnc w n ws) : (n = 0 ∧ ws = [0]) ∨ ws = [1, n] := by
  rcases henc with h | ⟨-, h⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · left; refine ⟨rfl, ?_⟩
      have h0 : packBits w (natToBits 0) = [] := by
        simp only [natToBits, packBits, List.length_nil, wordsFor]
        rw [ite_eq_right_iff.2 fun h => absurd h (by omega), Nat.div_eq_of_lt (by omega)]; rfl
      simpa only [h0, List.length_nil] using h
    · right
      have hl := DslWordCodecProofs.natToBits_length_le_of_lt w n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hne : natToBits (k + 1) ≠ [] := by simp [natToBits]
      have hl0 : 0 < (natToBits (k + 1)).length := List.length_pos_of_ne_nil hne
      have hwf : wordsFor w (natToBits (k + 1)).length = 1 := by
        unfold wordsFor; rw [ite_eq_right_iff.2 fun h => absurd h (by omega)]
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      have hpk : packBits w (natToBits (k + 1)) = [k + 1] := by
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
        unfold packBits; rw [hwf, hx]; simp only [MainSecurity.packBitsAux]
        rw [← hx, List.take_of_length_le hl,
          Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_natToBits]
      simpa only [hpk, List.length_singleton] using h
  · exact Or.inr h

theorem des_nat (hw : 0 < w) (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (v : Nat)
    (ws : List Nat) (henc : (Ty.nat (S := S)).LooseWordEnc w v ws) (hv : Fits w v)
    (hcode : BlockAt p o (desCode (S := S) .nat o ρ b)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (S := S) .nat o ρ b).length
      (DesPre w R (Ty.nat (S := S)) v ρ b ws) g (DesPost w R (Ty.nat (S := S)) v ρ b ws)
      (desTime w (Ty.nat (S := S)) v ρ b) := by
  have hws := nat_ws hw hv henc
  refine des_leaf_straight hcode (fun c hc => ?_) (fun c hc => ?_)
    (by simp only [desTime, dstCode_length, List.length_append, List.length_cons,
      List.length_nil]; omega)
  · obtain ⟨m1, _, r1⟩ := dstCode_data ρ b c hc.one
    have hsb := hc.sb; have hf := hc.fit
    have hb0 := hc.buf 0 (by rcases hws with ⟨-, h⟩ | h <;> simp [h])
    ev_ram [r1 rSB fne fne, r1 rONE fne fne, hc.one, m1]
    rcases hws with ⟨rfl, rfl⟩ | rfl
    · simp only [Nat.add_zero, List.getElem_cons_zero] at hb0
      simp only [List.length_singleton] at hsb; rw [hb0, Nat.mul_zero, Nat.add_zero]
      exact ⟨fits_mono hf (by omega), fits_mono hf (by omega), fits_mono hf (by omega)⟩
    · have hb1 := hc.buf 1 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
      simp only [List.length_cons, List.length_nil] at hsb; rw [hb0, hb1, Nat.mul_one]
      exact ⟨fits_mono hf (by omega), hv, fits_mono hf (by omega)⟩
  · obtain ⟨m1, d1, r1⟩ := dstCode_data ρ b c hc.one
    have hb0 : c.data.mem (c.data.regs rSB) = ws[0]'(by rcases hws with ⟨-, h⟩ | h <;> simp [h]) :=
      by simpa only [Nat.add_zero] using hc.buf 0 (by rcases hws with ⟨-, h⟩ | h <;> simp [h])
    have hsb_len : c.data.regs rSB + 1 + c.data.mem (c.data.regs rSB) = c.data.regs rSB + ws.length ∧
        c.data.mem (c.data.regs rSB + 1) * c.data.mem (c.data.regs rSB) = v := by
      rcases hws with ⟨rfl, rfl⟩ | rfl
      · simp only [List.getElem_cons_zero] at hb0; rw [hb0]
        simp only [List.length_singleton, Nat.mul_zero, Nat.add_zero, and_self]
      · have hb1 : c.data.mem (c.data.regs rSB + 1) = v := hc.buf 1 (by simp)
        simp only [List.getElem_cons_zero] at hb0; rw [hb0, hb1, Nat.mul_one]
        exact ⟨by simp only [List.length_cons, List.length_nil], rfl⟩
    exact ⟨by ev_ram [r1 regHp fne fne, desAlloc],
      by ev_ram [r1 rSB fne fne, r1 rONE fne fne, hc.one, m1]; exact hsb_len.1,
      by ev_ram [Interface.Repr, m1, d1, hc.hR, r1 rSB fne fne, r1 rONE fne fne, hc.one]
         exact ⟨hsb_len.2, hv⟩,
      fun a ha _ => by ev_ram [m1, d1, hc.hR, ha],
      fun i a _ t _ d n s _ => by
        rw [execs_append, execs_onlyWrites [rN, rSB, rT] _ _ rfl i (by simp [n, s, t]), r1 i a d]⟩

private def baseA (ρ : List Bool) (b : Bool) : List (RAMInstr numRegs) :=
  dstCode ρ b ++ ([.store rD regHp, .copy rC regHp, .copy rX rSB] ++ basePre)

private theorem baseA_data (ρ : List Bool) (b : Bool) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) :
    let D := dst c.data.mem (c.data.regs rR) ρ b
    let m1 := Function.update c.data.mem D (c.data.regs regHp)
    let n := m1 (c.data.regs rSB)
    (execs (baseA ρ b) c).data.mem = m1 ∧ (execs (baseA ρ b) c).data.regs rC = c.data.regs regHp ∧
    (execs (baseA ρ b) c).data.regs rX = c.data.regs rSB ∧
    (execs (baseA ρ b) c).data.regs rI = n / c.data.regs rWR + n % c.data.regs rWR / (n % c.data.regs rWR) + 1 ∧
    (execs (baseA ρ b) c).data.regs rD = D ∧
    ∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → i ≠ rD →
      (execs (baseA ρ b) c).data.regs i = c.data.regs i := by
  intro D m1 n; obtain ⟨m0, d0, r0⟩ := dstCode_data ρ b c h1
  refine ⟨by ev_ram [baseA, basePre, m0, d0, r0 regHp fne fne, m1, D],
    by ev_ram [baseA, basePre, r0 regHp fne fne], by ev_ram [baseA, basePre, r0 rSB fne fne],
    by ev_ram [baseA, basePre, m0, d0, r0 regHp fne fne, r0 rSB fne fne, r0 rONE fne fne,
      r0 rWR fne fne, h1, m1, D, n], by ev_ram [baseA, basePre, d0, D],
    fun i a b' t ii d => by
      rw [baseA, execs_append, execs_onlyWrites [rC, rX, rT, rI] _ _ rfl i (by simp [a, b', t, ii]),
        r0 i a d]⟩

theorem des_base (hwpos : 0 < w) (o : Nat) (ρ : List Bool) (b : Bool) (R : Nat) (bs : S.Base)
    (v : S.den bs) (ws : List Nat) (henc : (Ty.base bs).LooseWordEnc w v ws)
    (hv : Fits w (sEnc bs v).length) (hcode : BlockAt p o (desCode (S := S) (.base bs) o ρ b)) :
    ∃ g, DetB (spec := spec) w M p o (desCode (S := S) (.base bs) o ρ b).length
      (DesPre w R (Ty.base bs) v ρ b ws) g (DesPost w R (Ty.base bs) v ρ b ws)
      (desTime w (Ty.base bs) v ρ b) := by
  obtain ⟨pw, hws, hpl, hpb⟩ := henc
  set n := (sEnc bs v).length with hn_def; set K := 1 + wordsFor w n with hK_def
  have hwl : ws.length = K := by rw [hws]; simp only [List.length_cons, hpl, K, n, sEnc]; omega
  have hsplit : desCode (S := S) (.base bs) o ρ b =
      baseA ρ b ++ copyLoop (o + (baseA ρ b).length) ++ [.copy rSB rX, .copy regHp rC] := by
    simp only [desCode, baseA, List.append_assoc, List.length_append]; congr 3
  rw [hsplit] at hcode
  have entry : ∀ c, DesPre w R (Ty.base bs) v ρ b ws c →
      let D := dst c.data.mem R ρ b; let m1 := Function.update c.data.mem D (c.data.regs regHp)
      (∀ i (hi : i < ws.length), m1 (c.data.regs rSB + i) = ws[i]) ∧ m1 (c.data.regs rSB) = n ∧
      c.data.regs rSB + K ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + K + 1) ∧
      0 < c.data.regs regHp := by
    intro c hc D m1
    have hb' : ∀ i (hi : i < ws.length), m1 (c.data.regs rSB + i) = ws[i] := fun i hi => by
      simp only [m1, Function.update_of_ne (by have := hc.dsb; omega : c.data.regs rSB + i ≠ D)]
      exact hc.buf i hi
    refine ⟨hb', by have := hb' 0 (by omega); simp only [Nat.add_zero] at this
                    rw [this]; simp only [hws, List.getElem_cons_zero, n, sEnc],
      by have := hc.sb; omega,
      by have := hc.fit; simp only [desAlloc] at this; exact fits_mono this (by rw [← hn_def]; omega),
      by have := hc.dlt; omega⟩
  obtain ⟨gB, dB⟩ := copyLoop_det (spec := spec) (w := w) (M := M) (K := K) hcode.left.right
  have dA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode.left.left).mono'
    (Pre' := DesPre w R (Ty.base bs) v ρ b ws) (Q' := fun _ _ => True)
    (fun c hc => by
      obtain ⟨-, hm, -, hf, -⟩ := entry c hc; obtain ⟨m0, d0, r0⟩ := dstCode_data ρ b c hc.one
      rw [baseA, safeAll_append, safeAll_append]
      refine ⟨desPre_safe_dst hc, ⟨trivial, trivial, trivial, trivial⟩, ?_⟩
      have hK : Fits w (wordsFor w n + 1) := fits_mono hf (by omega); rw [wordsFor_split hwpos] at hK
      simp only [Function.update_apply] at hm
      ev_ram [basePre, m0, d0, hc.hR, r0 regHp fne fne, r0 rSB fne fne, r0 rONE fne fne,
        r0 rWR fne fne, hc.one, hc.wr, hm]
      exact ⟨fits_mono hv (Nat.div_le_self _ _), fits_mono hv (Nat.mod_le _ _),
        fits_mono hv ((Nat.div_le_self _ _).trans (Nat.mod_le _ _)), fits_mono hK (by omega), hK⟩)
    (fun _ _ _ h => h) le_rfl
  have dC := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _
    (by simpa only [List.length_append, Nat.add_assoc, Nav.copyLoop_length] using hcode.right :
      BlockAt p (o + (baseA ρ b).length + 7) [.copy rSB rX, .copy regHp rC])).mono'
    (Pre' := fun _ => True) (Q' := fun _ _ => True)
    (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ _ _ h => h) le_rfl
  have dABC := det_seq (det_seq dA dB fun c _ hc _ => by
    obtain ⟨-, hm, hsK, hf, -⟩ := entry c hc; obtain ⟨a1, a2, a3, a4, _, a6⟩ := baseA_data ρ b c hc.one
    rw [hc.hR] at a1 a4
    exact ⟨by rw [a6 _ fne fne fne fne fne, hc.one], by rw [a6 _ fne fne fne fne fne, hc.zero],
      by rw [a2, a3]; omega, by rw [a2]; exact fits_mono hf (by omega),
      by rw [a4, hm, hc.wr, ← wordsFor_split hwpos]; omega⟩) dC fun _ _ _ _ => trivial
  refine ⟨_, Ser.DetB.len_eq (dABC.mono' (fun _ h => h) (fun c _ hc ⟨⟨_, _, _, q2, q3, q4, q5⟩, _⟩ => ?_)
    (le_of_eq (by simp only [desTime, baseA, dstCode_length, basePre, K, n, List.length_append,
      List.length_cons, List.length_nil]; omega)))
    (by rw [hsplit]; simp only [baseA, dstCode_length, basePre, Nav.copyLoop_length,
      List.length_append, List.length_cons, List.length_nil])⟩
  obtain ⟨hb', -, _, -, hpos⟩ := entry c hc; obtain ⟨a1, a2, a3, -, _, a6⟩ := baseA_data ρ b c hc.one
  rw [hc.hR] at a1; simp only [Nat.sub_zero] at q2 q3 q5
  rw [a1, a2, a3] at q5; rw [a3] at q2; rw [a2] at q3
  set D := dst c.data.mem R ρ b; set hp := c.data.regs regHp
  set m1 := Function.update c.data.mem D hp
  have hL : (List.range K).map (fun j => m1 (c.data.regs rSB + j)) = ws :=
    List.ext_getElem (by simp only [List.length_map, List.length_range, hwl]) fun i _ h2 => by
      simp only [List.getElem_map, List.getElem_range]; exact hb' i h2
  rw [hL] at q5; have hDhp : D < hp := hc.dlt; have hK' : desAlloc w (Ty.base bs) v = K := rfl
  refine ⟨by ev_ram [q3, hK', hp], by ev_ram [q2, hwl], ?_,
    fun a ha hout => by
      ev_ram [q5]; rw [writeWords_out _ _ _ _ (by rw [hwl, ← hK']; exact hout)]
      exact Function.update_of_ne ha _ _,
    fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
      rw [execs_onlyWrites [rSB, regHp] _ _ rfl i (by simp [i7, i8]),
        q4 i i1 i2 i3 i4, a6 i i1 i2 i3 i4 i5]⟩
  simp only [execs_cons, execs_nil, exec, set_mem, hK']
  rw [q5, writeWords_out _ _ _ _ (Or.inl hDhp), show m1 D = hp from Function.update_self D hp c.data.mem]
  refine ⟨hpos, hv,
    by have := writeWords_in m1 hp ws 0 (by omega); simp only [Nat.add_zero] at this
       rw [this]; simp only [hws, List.getElem_cons_zero, sEnc],
    le_rfl, le_of_eq (by simp only [K, n]; omega), ?_⟩
  unfold unpackWords sEnc
  rw [← hpl, range_flatMap_eq (W := w) _ (hp + 1) pw fun i hi => by
    rw [show hp + 1 + i = hp + (i + 1) by omega,
      writeWords_in _ _ _ _ (by rw [hws]; simp only [List.length_cons]; omega)]
    simp only [hws, List.getElem_cons_succ]]
  exact hpb

end LeavesAndBlob

end Computational.Proofs.WordRAM.Compile.MacroWord.Des
