/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodecSchema.Leaves  -- proof-setup: allow-public-import TouchedBelow, BlockExitsTouched, DetBT appear in public signatures
import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.MacroWord.SerList
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.BitsWrAux

/-!
# Unified Serializer Soundness Engine for `CodecSchema` (`CodecSchema/SerSound`)

**Not trusted.** Strictly layered above `CodecSchema/{Schema,Leaves}`, `RamLib/`, `Native/*`, and
`Compile/MacroWord/` — zero upward imports of `Templates/*`, `Touched/*`, `Session/*`, or `Form1/*`.
Discharges serializer verification across all 11 `WireSchema` constructors (`compileSerCode_detBT`,
`compileSerCode_blockTouched`, `compileSer_toNSerI`, `compileSer_nserIT`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodecSchema.SerSound

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor packBits writeWords)
open _root_.ReductionDsl (Sig Ty)
open RamLib.Spec (BlockAt)
open RamLib.Instr (goto goto_data condHolds)
open Interface (numRegs Repr BlobAt cellPtr)
open Prims (exec execs Safe SafeAll AgreeOn Repr_stable)
open QueryG (writeWords_below)
open MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD fits_mono set_regs navFrom NavIn
  navFrom_append navIn_append nav_stable navCode navCode_data navCode_safe)
open MacroWord.Ser (iteC_parts)
open MacroWord.SerComb (blockAt_app)
open MacroWord.SerList (cellPtr_succ)
open MacroWord.LoopV (loopT)
open Native.Layout (encList fixBits fixBits_length)
open Native.Code (loopC putBit_length wrConst wrConst_length wrBlob loopC_length)
open Native.LeafSpec (WrPre WrPost)
open Native.BitsRdBase (wordsFor_mono)
open Native.BitsWrAux (wordsAt_writeWords)
open Native.BitsWr (lenR_ne loopC_parts packBits_length_mono WrInv wrInv_init wrPost_of_inv)
open Native.SerI (wrConstSeq wrConstSeq_length wrPre_mono wrPre_goto wrPre_after_post wrPost_nil
  NSerPre NSerI)
open Touched.Basic (BlockTouched BlockExitsTouched InstrTouchedBelow InstrsTouchedBelow)
open Schema (WireSchema TagSchema serListPre serListB1 serListB2 serListPostR compileSerCode
  compileTagSerCode compileSerCode_length compileTagSerCode_length qfree_compileSerCode)
open Leaves (DetBT DetBT.toDetB DetBT.toBlockExitsTouched DetBT.toBlockTouched DetBT.mono
  DetBT.monoPreB DetBT.len_eq detBT_vac_of detBT_point detBT_param detBT_straight detBT_noMem
  detBT_seq detBT_seqC detBT_ite_true detBT_ite_false detBT_loopK blockAt_cons navCode_touched
  wrBit_detBT wrConst_detBT wrConstSeq_detBT wrFix_detBT wrNat_detBT wrBlob_detBT)

/-! ## §1. Unified Serializer Soundness (ALL 11 Constructors, Stack-Buffered & Zero-Stack) -/

section SerSound

variable {S : Sig}

/-- Stack-buffered stream-writer postcondition: preserves memory `< rC - stk` and matches
`writeWords` at all addresses `≥ rC`. At `stk = 0`, equivalent to `WrPost`. -/
@[expose] def WrPostS (w : Nat) (lenR : Fin numRegs) (stk : Nat) (acc new : List Bool)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs lenR = (acc ++ new).length ∧
  (∀ a, a < c.data.regs rC - stk → c'.data.mem a = c.data.mem a) ∧
  (∀ a, c.data.regs rC ≤ a →
    c'.data.mem a = writeWords c.data.mem (c.data.regs rC) (packBits w (acc ++ new)) a) ∧
  (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ lenR →
    c'.data.regs i = c.data.regs i)

/-- Stack-buffered entry precondition of a schema serializer node at path `π` from root `R` in heap
window `[hb, H)`, with `stk`-word scratch buffer `[H, rC)` below the output stream at `rC`. -/
structure NSerPreS (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (lenR : Fin numRegs) (stk hb H R : Nat)
    (t : Ty S) (v : t.denote) (π acc : List Bool) (m : Nat) (c : RAMCfg numRegs) : Prop where
  wrPre : WrPre w lenR acc m c
  root : c.data.regs rR = R
  hpLeC : H + stk ≤ c.data.regs rC
  navIn : NavIn c.data.mem H R π
  repr : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π)

section SerSHelpers

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

private theorem wr7 {f g : Fin numRegs → Nat} (h13 : 13 ≤ lenR.val)
    (hR : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ lenR → f i = g i)
    (r : Fin numRegs)
    (h : r ≠ rX ∧ r ≠ rT ∧ r ≠ rI ∧ r ≠ rD ∧ r ≠ rN ∧ r ≠ rSB ∧ r.val < 13 := by decide) :
    f r = g r :=
  hR r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 (lenR_ne h13 h.2.2.2.2.2.2).symm

private theorem wr8 {f g : Fin numRegs → Nat} (h13 : 13 ≤ lenR.val)
    (hR : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ lenR →
      f i = g i) (r : Fin numRegs)
    (h : r ≠ rX ∧ r ≠ rT ∧ r ≠ rI ∧ r ≠ rD ∧ r ≠ rN ∧ r ≠ rSB ∧ r ≠ rR ∧ r.val < 13 := by decide) :
    f r = g r :=
  hR r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    (lenR_ne h13 h.2.2.2.2.2.2.2).symm

private theorem writeWords_over {m m' : Nat → Nat} {base a : Nat} {xs ys : List Nat}
    (hlen : xs.length ≤ ys.length) (h : m' a = writeWords m base xs a) :
    writeWords m' base ys a = writeWords m base ys a := by
  simp only [writeWords]; split_ifs with h1
  · rfl
  · rw [h]; simp only [writeWords]; split_ifs with h2
    · omega
    · rfl

theorem wrPost_toWrPostS {acc new : List Bool} {c c' : RAMCfg numRegs} (stk : Nat)
    (h : WrPost w lenR acc new c c') : WrPostS w lenR stk acc new c c' :=
  ⟨h.1, fun _ _ => by rw [h.2.1]; exact writeWords_below _ _ _ (by omega),
   fun _ _ => by rw [h.2.1], h.2.2⟩

theorem WrPostS.mono_stk {stk stk' : Nat} {acc new : List Bool} {c c' : RAMCfg numRegs}
    (hle : stk ≤ stk') (h : WrPostS w lenR stk acc new c c') :
    WrPostS w lenR stk' acc new c c' :=
  ⟨h.1, fun a ha => h.2.1 a (by omega), h.2.2.1, h.2.2.2⟩

theorem WrPostS.toWrPost_zero {acc new : List Bool} {c c' : RAMCfg numRegs}
    (h : WrPostS w lenR 0 acc new c c') : WrPost w lenR acc new c c' := by
  refine ⟨h.1, funext fun a => ?_, h.2.2.2⟩
  by_cases ha : a < c.data.regs rC
  · rw [h.2.1 a (by omega), writeWords_below _ _ _ ha]
  · exact h.2.2.1 a (by omega)

theorem wrPostS_data {stk : Nat} {acc new : List Bool} {c d c' d' : RAMCfg numRegs}
    (hc : c.data = d.data) (hc' : c'.data = d'.data)
    (h : WrPostS w lenR stk acc new d d') : WrPostS w lenR stk acc new c c' := by
  simp only [WrPostS, hc, hc']; exact h

theorem wrPostS_after_nav {stk : Nat} {π acc new : List Bool} {c c' : RAMCfg numRegs}
    (h1 : c.data.regs rONE = 1) (hp : WrPostS w lenR stk acc new (execs (navCode π) c) c') :
    WrPostS w lenR stk acc new c c' := by
  have hd := navCode_data π c h1; obtain ⟨hl, hlo, hhi, hr⟩ := hp
  exact ⟨hl, fun a ha => by simpa [hd] using hlo a (by simpa [hd] using ha),
    fun a ha => by simpa [hd] using hhi a (by simpa [hd] using ha),
    fun i i1 i2 i3 i4 i5 i6 i7 => by rw [hr i i1 i2 i3 i4 i5 i6 i7]; simp [hd, i1]⟩

theorem wrPre_after_postS (h13 : 13 ≤ lenR.val) {stk : Nat} {acc bs₁ : List Bool} {m₂ : Nat}
    {c c₁ : RAMCfg numRegs} (hpre : WrPre w lenR acc (bs₁.length + m₂) c)
    (hp₁ : WrPostS w lenR stk acc bs₁ c c₁) :
    WrPre w lenR (acc ++ bs₁) m₂ c₁ := by
  obtain ⟨hlen, _, hhi, hregs⟩ := hp₁
  have hrC := wr7 h13 hregs rC
  refine ⟨hpre.wpos, (wr7 h13 hregs rONE).trans hpre.one, (wr7 h13 hregs rZ).trans hpre.zero,
    (wr7 h13 hregs rWR).trans hpre.wr, ?_, hlen, by rw [hrC, List.length_append]; exact fits_mono hpre.fit (by omega)⟩
  intro k hk; rw [hrC, hhi (c.data.regs rC + k) (by omega)]; exact wordsAt_writeWords _ _ _ k hk

theorem wrPostS_trans (h13 : 13 ≤ lenR.val) {stk : Nat} {acc bs₁ bs₂ : List Bool}
    {c c₁ c₂ : RAMCfg numRegs} (hw : 0 < w) (hp₁ : WrPostS w lenR stk acc bs₁ c c₁)
    (hp₂ : WrPostS w lenR stk (acc ++ bs₁) bs₂ c₁ c₂) :
    WrPostS w lenR stk acc (bs₁ ++ bs₂) c c₂ := by
  obtain ⟨_, hlo₁, hhi₁, hr₁⟩ := hp₁; obtain ⟨hlen₂, hlo₂, hhi₂, hr₂⟩ := hp₂
  have hrC := wr7 h13 hr₁ rC
  refine ⟨by rw [hlen₂, List.append_assoc], fun a ha => (hlo₂ a (by rw [hrC]; exact ha)).trans (hlo₁ a ha),
    fun a ha => ?_, fun i i1 i2 i3 i4 i5 i6 i7 => (hr₂ i i1 i2 i3 i4 i5 i6 i7).trans (hr₁ i i1 i2 i3 i4 i5 i6 i7)⟩
  rw [hhi₂ a (by rw [hrC]; exact ha), hrC, List.append_assoc]
  exact writeWords_over (packBits_length_mono (w := w) hw (by simp)) (hhi₁ a ha)

theorem NSerPreS.fitsH {stk hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : Nat}
    {c : RAMCfg numRegs} (h : NSerPreS w enc lenR stk hb H R t v π acc m c) : Fits w H :=
  fits_mono h.wrPre.fit (have := h.hpLeC; by omega)

theorem NSerPreS.mono {stk hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m m' : Nat}
    {c : RAMCfg numRegs} (h : NSerPreS w enc lenR stk hb H R t v π acc m c) (hm : m' ≤ m) :
    NSerPreS w enc lenR stk hb H R t v π acc m' c :=
  { h with wrPre := wrPre_mono h.wrPre hm }

theorem NSerPreS.mono_stk {stk stk' hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool}
    {m : Nat} {c : RAMCfg numRegs} (h : NSerPreS w enc lenR stk hb H R t v π acc m c)
    (hle : stk' ≤ stk) : NSerPreS w enc lenR stk' hb H R t v π acc m c :=
  { h with hpLeC := by have := h.hpLeC; omega }

theorem NSerPreS.goto_pc {stk hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : Nat}
    {c : RAMCfg numRegs} (pc : Nat) (h : NSerPreS w enc lenR stk hb H R t v π acc m c) :
    NSerPreS w enc lenR stk hb H R t v π acc m (goto c pc) :=
  ⟨wrPre_goto pc h.wrPre, h.root, h.hpLeC, h.navIn, h.repr⟩

theorem NSerPreS.ofNSerPre {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : Nat}
    {c : RAMCfg numRegs} (h : NSerPre w enc lenR hb H R t v π acc m c) :
    NSerPreS w enc lenR 0 hb H R t v π acc m c :=
  ⟨h.wrPre, h.root, by simpa using h.hpLeC, h.navIn, h.repr⟩

theorem nserPreS_after_postS (h13 : 13 ≤ lenR.val) {stk hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc bs₁ : List Bool} {m₂ : Nat} {c c₁ : RAMCfg numRegs}
    (hpre : WrPre w lenR acc (bs₁.length + m₂) c) (hR : c.data.regs rR = R)
    (hHC : H + stk ≤ c.data.regs rC) (hnav : NavIn c.data.mem H R π)
    (hrep : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π))
    (hp₁ : WrPostS w lenR stk acc bs₁ c c₁) :
    NSerPreS w enc lenR stk hb H R t v π (acc ++ bs₁) m₂ c₁ := by
  have hm : ∀ a, a < H → c₁.data.mem a = c.data.mem a := fun a ha => hp₁.2.1 a (by omega)
  obtain ⟨eNav, hnav'⟩ := nav_stable hm R π hnav
  refine ⟨wrPre_after_postS h13 hpre hp₁, (wr7 h13 hp₁.2.2.2 rR).trans hR,
    (wr7 h13 hp₁.2.2.2 rC) ▸ hHC, hnav', eNav ▸ Repr_stable (w := w) (enc := enc) (fun a _ ha => hm a ha) t v _ hrep⟩

theorem nserPreS_after_nav (h13 : 13 ≤ lenR.val) {stk hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc : List Bool} {m : Nat} {c : RAMCfg numRegs}
    (h : NSerPreS w enc lenR stk hb H R t v π acc m c) :
    NSerPreS w enc lenR stk hb H R t v π acc m (execs (navCode π) c) ∧
      (execs (navCode π) c).data.regs rX = navFrom (execs (navCode π) c).data.mem R π := by
  have hd := navCode_data π c h.wrPre.one; have hneL : lenR ≠ rX := lenR_ne h13 (by decide)
  exact ⟨⟨⟨h.wrPre.wpos, by simp [hd, h.wrPre.one], by simp [hd, h.wrPre.zero], by simp [hd, h.wrPre.wr],
    by simpa [hd] using h.wrPre.words, by simp [hd, hneL, h.wrPre.len], by simpa [hd] using h.wrPre.fit⟩,
    by simp [hd, h.root], by simpa [hd] using h.hpLeC, by simpa [hd] using h.navIn, by simpa [hd] using h.repr⟩,
    by simp [hd, h.root]⟩

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}

local macro "dbt_st" : term => `(detBT_straight (spec := spec) (w := w) (M := M) (p := p))
local macro "dbt_nm" : term => `(detBT_noMem (spec := spec) (w := w) (M := M) (p := p))

private abbrev SerDet {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (stk hb H R o len t : Nat) {ty : Ty S}
    (v : ty.denote) (π acc out : List Bool) (g : RAMCfg numRegs → RAMCfg numRegs) : Prop :=
  DetBT (spec := spec) w M p o len (NSerPreS w enc lenR stk hb H R ty v π acc out.length) g
    (WrPostS w lenR stk acc out) t (fun c => c.data.regs rC + wordsFor w (acc.length + out.length))

private abbrev SerSpec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (stk hb H R o len t : Nat) {ty : Ty S}
    (v : ty.denote) (π acc out : List Bool) : Prop :=
  ∃ g, SerDet (spec := spec) (w := w) (enc := enc) (M := M) (p := p) lenR stk hb H R o len t v π acc out g

local macro "SerD" : term => `(SerDet (spec := spec) (w := w) (enc := enc) (M := M) (p := p))
local macro "SerS" : term => `(SerSpec (spec := spec) (w := w) (enc := enc) (M := M) (p := p))

theorem detBT_after_navSerS (h13 : 13 ≤ lenR.val) {stk hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc new : List Bool} {m o L T : Nat} (hnav : BlockAt p o (navCode π))
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetBT (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPreS w enc lenR stk hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π) g (WrPostS w lenR stk acc new) T
      (fun c => c.data.regs rC + wordsFor w (acc.length + new.length))) :
    DetBT (spec := spec) w M p o ((navCode π).length + L)
      (NSerPreS w enc lenR stk hb H R t v π acc m) (fun c => g (execs (navCode π) c))
      (WrPostS w lenR stk acc new) ((navCode π).length + T)
      (fun c => c.data.regs rC + wordsFor w (acc.length + new.length)) := by
  have hA := dbt_st (navCode π) o hnav (NSerPreS w enc lenR stk hb H R t v π acc m)
    (fun c => c.data.regs rC + wordsFor w (acc.length + new.length))
    (fun c hc => navCode_safe w H hc.fitsH π c hc.wrPre.one (hc.root ▸ hc.navIn))
    (fun _ _ hc => navCode_touched π hc.wrPre.one (hc.root ▸ hc.navIn) (by have := hc.hpLeC; omega))
  exact (detBT_seq hA hrest (fun _ _ hc _ => nserPreS_after_nav h13 hc) (fun _ _ _ => le_rfl)
    (fun c _ hc _ => by simp [navCode_data π c hc.wrPre.one])).mono
    (fun _ h => h) (fun _ _ hc hq => wrPostS_after_nav hc.wrPre.one hq.2) (fun _ _ _ => le_rfl) le_rfl

private theorem wrPre_copy_rN_S (h13 : 13 ≤ lenR.val) {k : Nat} {acc : List Bool}
    {c : RAMCfg numRegs} (h : WrPre w lenR acc k c) :
    WrPre w lenR acc k (execs [RAMInstr.copy rN rX] c) :=
  ⟨h.wpos, by simp [exec, h.one], by simp [exec, h.zero], by simp [exec, h.wr],
   by simpa [exec] using h.words, by simp [exec, lenR_ne (i := rN) h13 (by decide), h.len],
   by simpa [exec] using h.fit⟩

private theorem nserS_copyN_detBT (h13 : 13 ≤ lenR.val) {t : Ty S} (π : List Bool)
    {o hb H R lB tB : Nat} {v : t.denote} {acc outB : List Bool}
    {PreB : RAMCfg numRegs → Prop} {gB : RAMCfg numRegs → RAMCfg numRegs}
    (hnav : BlockAt p o (navCode π)) (hc1 : BlockAt p (o + (navCode π).length) [RAMInstr.copy rN rX])
    (hB : DetBT (spec := spec) w M p (o + (navCode π).length + 1) lB PreB gB
      (WrPost w lenR acc outB) tB (fun c => c.data.regs rC + wordsFor w (acc.length + outB.length)))
    (hPreB : ∀ c, NSerPreS w enc lenR 0 hb H R t v π acc outB.length c →
      c.data.regs rX = navFrom c.data.mem R π → PreB (execs [RAMInstr.copy rN rX] c)) :
    SerS
      lenR 0 hb H R o ((navCode π).length + (1 + lB)) ((navCode π).length + 1 + tB) v π acc outB := by
  have hA := dbt_nm [RAMInstr.copy rN rX] (o + (navCode π).length) hc1 rfl
    (fun c => NSerPreS w enc lenR 0 hb H R t v π acc outB.length c ∧ c.data.regs rX = navFrom c.data.mem R π)
    (fun c => c.data.regs rC + wordsFor w (acc.length + outB.length)) (fun _ _ => by simp [SafeAll, Safe])
  have hAB := (detBT_seq hA hB (fun c _ ⟨hc', hX⟩ _ => hPreB c hc' hX) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => by simp [exec])).mono (Q' := WrPostS w lenR 0 acc outB) (t' := 1 + tB)
    (fun _ h => h) (fun _ _ _ hq => wrPost_toWrPostS 0 ⟨hq.2.1, by simpa [exec] using hq.2.2.1,
      fun i i1 i2 i3 i4 i5 i6 i7 => by rw [hq.2.2.2 i i1 i2 i3 i4 i5 i6 i7]; simp [exec, i5]⟩)
    (fun _ _ _ => le_rfl) le_rfl
  exact ⟨_, (detBT_after_navSerS h13 hnav hAB).mono (fun _ h => h) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) (by omega)⟩

private theorem wrConst_detBT_acc (h13 : 13 ≤ lenR.val) (b : Bool) (acc : List Bool) (o : Nat)
    (hb : BlockAt p o (wrConst lenR b o)) :
    ∃ g, DetBT (spec := spec) w M p o 12 (WrPre w lenR acc [b].length) g
      (WrPost w lenR acc [b]) 16 (fun c => c.data.regs rC + wordsFor w (acc.length + [b].length)) := by
  obtain ⟨g, hg⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hb
  exact ⟨g, hg.mono (fun _ h => ⟨acc, h⟩) (fun _ _ h hq => hq acc h) (fun _ _ h => by rw [h.len]; rfl) le_rfl⟩

private theorem serPrefix_detBT (h13 : 13 ≤ lenR.val) {tA tB : Ty S} {stk stkB hb H R o l1 l2 t1 t2 : Nat}
    {vA : tA.denote} {vB : tB.denote} {πA πB acc pre outB : List Bool}
    {g1 g2 : RAMCfg numRegs → RAMCfg numRegs} (hstk : stkB ≤ stk)
    (h1 : DetBT (spec := spec) w M p o l1 (WrPre w lenR acc pre.length) g1
      (WrPost w lenR acc pre) t1 (fun c => c.data.regs rC + wordsFor w (acc.length + pre.length)))
    (h2 : SerD
      lenR stkB hb H R (o + l1) l2 t2 vB πB (acc ++ pre) outB g2)
    (hstep : ∀ c, NSerPreS w enc lenR stk hb H R tA vA πA acc (pre ++ outB).length c →
      NavIn c.data.mem H R πB ∧ Repr w enc hb H c.data.mem tB vB (navFrom c.data.mem R πB)) :
    SerS
      lenR stk hb H R o (l1 + l2) (t1 + t2) vA πA acc (pre ++ outB) := by
  have h1' := h1.mono (Pre' := NSerPreS w enc lenR stk hb H R tA vA πA acc (pre ++ outB).length)
    (Q' := WrPostS w lenR stk acc pre)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ outB).length))
    (fun _ hc' => wrPre_mono hc'.wrPre (by simp)) (fun _ _ _ hq => wrPost_toWrPostS stk hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  have h2' := h2.mono (Pre' := NSerPreS w enc lenR stk hb H R tB vB πB (acc ++ pre) outB.length)
    (Q' := WrPostS w lenR stk (acc ++ pre) outB)
    (B' := fun c => c.data.regs rC + wordsFor w ((acc ++ pre).length + outB.length))
    (fun _ hc' => hc'.mono_stk hstk) (fun _ _ _ hq => hq.mono_stk hstk) (fun _ _ _ => le_rfl) le_rfl
  exact ⟨_, (detBT_seq h1' h2'
    (fun c _ hc' hq1 => let ⟨hnavB, hrepB⟩ := hstep c hc'
      nserPreS_after_postS h13 (List.length_append ▸ hc'.wrPre) hc'.root hc'.hpLeC hnavB hrepB hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by rw [wr7 h13 hq1.2.2.2 rC]; simp only [List.length_append, Nat.add_assoc]; exact le_rfl)).mono
    (fun _ h => h) (fun _ _ hc' ⟨hq1, hq2⟩ => wrPostS_trans h13 hc'.wrPre.wpos hq1 hq2) (fun _ _ _ => le_rfl) le_rfl⟩

private theorem serIteT {o le lt tT stk hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc out : List Bool} {Extra : RAMCfg numRegs → Prop} (cnd : RAMCond numRegs)
    {gT : RAMCfg numRegs → RAMCfg numRegs}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : DetBT (spec := spec) w M p (o + le + 2) lt (NSerPreS w enc lenR stk hb H R t v π acc out.length)
      gT (WrPostS w lenR stk acc out) tT (fun c => c.data.regs rC + wordsFor w (acc.length + out.length)))
    (hc : ∀ c, c.pc = o → NSerPreS w enc lenR stk hb H R t v π acc out.length c → Extra c → condHolds c cnd = true) :
    DetBT (spec := spec) w M p o (le + 2 + lt)
      (fun c => NSerPreS w enc lenR stk hb H R t v π acc out.length c ∧ Extra c)
      (fun c => gT (goto c (o + le + 2))) (WrPostS w lenR stk acc out) (tT + 2)
      (fun c => c.data.regs rC + wordsFor w (acc.length + out.length)) :=
  (detBT_ite_true cnd hbr hj hT (fun c hpc ⟨h1, h2⟩ => hc c hpc h1 h2)
    (fun _ _ ⟨h1, _⟩ => h1.goto_pc _) (fun _ _ _ => le_rfl)).mono (fun _ h => h)
    (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm rfl hq) (fun _ _ _ => le_rfl) le_rfl

private theorem serIteF {o le lt tE stk hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc out : List Bool} {Extra : RAMCfg numRegs → Prop} (cnd : RAMCond numRegs)
    {gE : RAMCfg numRegs → RAMCfg numRegs}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hE : DetBT (spec := spec) w M p (o + 1) le (NSerPreS w enc lenR stk hb H R t v π acc out.length)
      gE (WrPostS w lenR stk acc out) tE (fun c => c.data.regs rC + wordsFor w (acc.length + out.length)))
    (hc : ∀ c, c.pc = o → NSerPreS w enc lenR stk hb H R t v π acc out.length c → Extra c → condHolds c cnd = false) :
    DetBT (spec := spec) w M p o (le + 2 + lt)
      (fun c => NSerPreS w enc lenR stk hb H R t v π acc out.length c ∧ Extra c)
      (fun c => goto (gE (goto c (o + 1))) (o + (le + 2 + lt))) (WrPostS w lenR stk acc out) (tE + 2)
      (fun c => c.data.regs rC + wordsFor w (acc.length + out.length)) :=
  (detBT_ite_false cnd hbr hj hE (fun c hpc ⟨h1, h2⟩ => hc c hpc h1 h2)
    (fun _ _ ⟨h1, _⟩ => h1.goto_pc _) (fun _ _ _ => le_rfl)).mono (fun _ h => h)
    (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm (goto_data _ _) hq) (fun _ _ _ => le_rfl) le_rfl

private theorem serLoadTag_detBT (h13 : 13 ≤ lenR.val) {tA tB : Ty S} {stk hb H R o L tI : Nat}
    {v : (Ty.sum tA tB).denote} {π acc new : List Bool} {gI : RAMCfg numRegs → RAMCfg numRegs}
    (hnav : BlockAt p o (navCode π)) (hc1 : BlockAt p (o + (navCode π).length) [RAMInstr.load rT rX])
    (hI : DetBT (spec := spec) w M p (o + (navCode π).length + 1) L
      (fun c => NSerPreS w enc lenR stk hb H R (.sum tA tB) v π acc new.length c ∧
        c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) gI (WrPostS w lenR stk acc new) tI
      (fun c => c.data.regs rC + wordsFor w (acc.length + new.length))) :
    ∃ g, DetBT (spec := spec) w M p o ((navCode π).length + (1 + L))
      (NSerPreS w enc lenR stk hb H R (.sum tA tB) v π acc new.length) g
      (WrPostS w lenR stk acc new) ((navCode π).length + (1 + tI))
      (fun c => c.data.regs rC + wordsFor w (acc.length + new.length)) := by
  have hLd := dbt_st [RAMInstr.load rT rX] (o + (navCode π).length) hc1
    (fun c => NSerPreS w enc lenR stk hb H R (.sum tA tB) v π acc new.length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (fun c => c.data.regs rC + wordsFor w (acc.length + new.length))
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c _ ⟨hc', hX⟩ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by cases v <;> exact hc'.repr.2.2.1
      have := hc'.hpLeC; exact ⟨by simp [InstrTouchedBelow, hX]; omega, trivial⟩)
  have hLdI := (detBT_seq hLd hI
    (fun _ _ ⟨hc', hX⟩ _ =>
      ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one], by simp [exec, hc'.wrPre.zero],
        by simp [exec, hc'.wrPre.wr], by simpa [exec] using hc'.wrPre.words,
        by simp [exec, lenR_ne (i := rT) h13 (by decide), hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC, by simpa [exec] using hc'.navIn,
        by simpa [exec] using hc'.repr⟩, by simp [exec, hX]⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec])).mono (Q' := WrPostS w lenR stk acc new)
    (fun _ h => h) (fun _ _ _ ⟨_, hq2⟩ => ⟨hq2.1, by simpa [exec] using hq2.2.1,
      by simpa [exec] using hq2.2.2.1,
      fun i i1 i2 i3 i4 i5 i6 i7 => by rw [hq2.2.2.2 i i1 i2 i3 i4 i5 i6 i7]; simp [exec, i2]⟩)
    (fun _ _ _ => le_rfl) le_rfl
  exact ⟨_, detBT_after_navSerS h13 hnav hLdI⟩

/-! ### 1.1 List serializer helpers (`serListPre`, `serListB1`, `serListB2`, `serListPostR`) -/

private def serEncPre {α : Type} (f : α → List Bool) (xs : List α) : List Bool :=
  (xs.map fun a => true :: f a).flatten

private theorem serEncPre_take_succ {α : Type} (f : α → List Bool) (l : List α) (j : Nat) (hj : j < l.length) :
    serEncPre f (l.take (j + 1)) = serEncPre f (l.take j) ++ (true :: f l[j]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  simp only [serEncPre, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]

private theorem serEncPre_full {α : Type} (f : α → List Bool) : ∀ l : List α, serEncPre f l ++ [false] = encList f l
  | [] => rfl
  | a :: tl => by
      have ih := serEncPre_full f tl
      simp only [serEncPre, List.map_cons, List.flatten_cons, encList, List.cons_append, List.append_assoc] at ih ⊢
      rw [ih]

private theorem serEncPre_le_encList {α : Type} (f : α → List Bool) (l : List α) (m : Nat) :
    (serEncPre f (l.take m)).length + 1 ≤ (encList f l).length := by
  have h1 : ∀ xs ys : List α, serEncPre f (xs ++ ys) = serEncPre f xs ++ serEncPre f ys := fun _ _ => by simp [serEncPre]
  have h2 := congrArg List.length (serEncPre_full f l)
  conv_lhs at h2 => rw [← List.take_append_drop m l, h1]
  simp only [List.length_append, List.length_singleton] at h2; omega

private theorem serEncPre_step_le {α : Type} (f : α → List Bool) (l : List α) (j : Nat) (hj : j < l.length) :
    (serEncPre f (l.take j)).length + 1 + (f l[j]).length + 1 ≤ (encList f l).length := by
  have h2 := serEncPre_le_encList f l (j + 1)
  rw [serEncPre_take_succ f l j hj, List.length_append, List.length_cons] at h2; omega

private def serListT {α : Type} (tA : α → Nat) (l : List α) (k : Nat) : Nat :=
  7 + (16 + ((l.reverse[k]?.map tA).getD 0 + 7))

private theorem loopT_serListT {α : Type} (tA : α → Nat) (l : List α) :
    loopT (serListT tA l) l.length = (l.map fun a => tA a + 32).sum + 1 := by
  unfold loopT serListT; congr 1; rw [← List.sum_reverse (l.map _), ← List.map_reverse]; congr 1
  apply List.ext_getElem (by simp); intro i h1 _; simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem (by simpa using h1 : i < l.reverse.length)]; omega

private theorem serListPre_facts (stkA : Nat) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hX1 : c.data.regs rX + 1 < c.data.regs rC - (stkA + 3)) :
    (execs (serListPre stkA) c).data.mem = Function.update c.data.mem (c.data.regs rC - (stkA + 3)) (c.data.regs rR) ∧
    (execs (serListPre stkA) c).data.regs rN = c.data.mem (c.data.regs rX) ∧
    (execs (serListPre stkA) c).data.regs rT = c.data.mem (c.data.regs rX + 1) ∧
    (∀ i, i ≠ rD → i ≠ rN → i ≠ rT → (execs (serListPre stkA) c).data.regs i = c.data.regs i) := by
  have hne0 : c.data.regs rX ≠ c.data.regs rC - (stkA + 3) := by omega
  have hne1 : c.data.regs rX + 1 ≠ c.data.regs rC - (stkA + 3) := by omega
  refine ⟨?_, ?_, ?_, fun i h2 h3 h4 => ?_⟩ <;>
    simp +decide [serListPre, exec, set_regs, RAMBinOp.eval, Function.update_of_ne, *]

private theorem serListB1_facts (stkA : Nat) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hC : stkA + 3 ≤ c.data.regs rC) (hT : c.data.regs rT < c.data.regs rC - (stkA + 3)) :
    (execs (serListB1 stkA) c).data.mem = Function.update
      (Function.update c.data.mem (c.data.regs rC - (stkA + 2)) (c.data.regs rT))
      (c.data.regs rC - (stkA + 1)) (c.data.regs rN - 1) ∧
    (execs (serListB1 stkA) c).data.regs rR = c.data.mem (c.data.regs rT) ∧
    (∀ i, i ≠ rD → i ≠ rN → i ≠ rR → (execs (serListB1 stkA) c).data.regs i = c.data.regs i) := by
  have hsub : c.data.regs rC - (stkA + 2) + 1 = c.data.regs rC - (stkA + 1) := by omega
  have hne1 : c.data.regs rT ≠ c.data.regs rC - (stkA + 2) := by omega
  have hne2 : c.data.regs rT ≠ c.data.regs rC - (stkA + 1) := by omega
  refine ⟨?_, ?_, fun i h2 h3 h4 => ?_⟩ <;>
    simp +decide [serListB1, exec, set_regs, RAMBinOp.eval, Function.update_of_ne, *]

private theorem serListB2_facts (stkA : Nat) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hC : stkA + 3 ≤ c.data.regs rC) :
    (execs (serListB2 stkA) c).data.mem = c.data.mem ∧
    (execs (serListB2 stkA) c).data.regs rT = c.data.mem (c.data.mem (c.data.regs rC - (stkA + 2)) + 1) ∧
    (execs (serListB2 stkA) c).data.regs rN = c.data.mem (c.data.regs rC - (stkA + 1)) ∧
    (∀ i, i ≠ rD → i ≠ rT → i ≠ rN → (execs (serListB2 stkA) c).data.regs i = c.data.regs i) := by
  have hsub : c.data.regs rC - (stkA + 2) + 1 = c.data.regs rC - (stkA + 1) := by omega
  refine ⟨?_, ?_, ?_, fun i h2 h3 h4 => ?_⟩ <;> simp +decide [serListB2, exec, set_regs, RAMBinOp.eval, *]

private theorem serListPostR_facts (stkA : Nat) (c : RAMCfg numRegs) :
    (execs (serListPostR stkA) c).data.mem = c.data.mem ∧
    (execs (serListPostR stkA) c).data.regs rR = c.data.mem (c.data.regs rC - (stkA + 3)) ∧
    (∀ i, i ≠ rD → i ≠ rR → (execs (serListPostR stkA) c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, fun i h2 h3 => ?_⟩ <;> simp +decide [serListPostR, exec, set_regs, RAMBinOp.eval, *]

/-! ### 1.2 Standalone Serializer Combinator Soundness Theorems -/

private theorem serBase_detBT (h13 : 13 ≤ lenR.val) (b : S.Base) (π : List Bool)
    (o hb H R : Nat) (v : S.den b) (acc : List Bool)
    (hc : BlockAt p o (navCode π ++ RAMInstr.copy rN rX :: wrBlob lenR (o + (navCode π).length + 1))) :
    SerS lenR 0 hb H R o
      ((navCode π).length + 28) ((navCode π).length + 1 + (24 * (enc b v).length + 16)) (ty := .base b) v π acc (enc b v) := by
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hc2⟩ := blockAt_app (b₁ := [RAMInstr.copy rN rX]) hrest rfl
  rw [List.length_singleton] at hc2
  obtain ⟨_, hB⟩ := detBT_param (spec := spec) (w := w) (M := M) (p := p)
    (o := o + (navCode π).length + 1) (len := 27) (t := 24 * (enc b v).length + 16)
    (fun d => ∃ x, WrPre w lenR acc (enc b v).length d ∧ d.data.regs rN = x ∧
      BlobAt w d.data.mem hb H x (enc b v) ∧ H ≤ d.data.regs rC ∧ Fits w (x + 1 + (enc b v).length))
    (fun d => d.data.regs rN)
    (fun x d => WrPre w lenR acc (enc b v).length d ∧ d.data.regs rN = x ∧
      BlobAt w d.data.mem hb H x (enc b v) ∧ H ≤ d.data.regs rC ∧ Fits w (x + 1 + (enc b v).length))
    (WrPost w lenR acc (enc b v)) (fun c => c.data.regs rC + wordsFor w (acc.length + (enc b v).length))
    (fun _ ⟨_, h1, h2, h3, h4, h5⟩ => by subst h2; exact ⟨h1, rfl, h3, h4, h5⟩) fun x =>
      wrBlob_detBT (spec := spec) (w := w) (M := M) (p := p) lenR hb H x (enc b v) acc _ h13 hc2
  exact nserS_copyN_detBT h13 π hnav hc1 hB fun c hc' hX => by
    obtain ⟨_, _, hBl⟩ := hc'.repr; have := hBl.2.2.1; have := hc'.hpLeC
    exact ⟨navFrom c.data.mem R π, wrPre_copy_rN_S h13 hc'.wrPre, by simp [exec, hX],
      by simpa [exec] using hBl, by simpa [exec] using hc'.hpLeC, fits_mono hc'.wrPre.fit (by omega)⟩

private theorem serProd_detBT (h13 : 13 ≤ lenR.val) {tA tB : Ty S}
    (A : WireSchema S tA) (B : WireSchema S tB) (π : List Bool) (o hb H R : Nat)
    (v : tA.denote × tB.denote) (acc : List Bool) {gA gB : RAMCfg numRegs → RAMCfg numRegs}
    (hA : SerD lenR A.serStk hb H R o
      (A.serLen (π ++ [false])) (A.serTime enc (π ++ [false]) v.1) v.1 (π ++ [false]) acc (A.encode enc v.1) gA)
    (hB : SerD lenR B.serStk hb H R
      (o + A.serLen (π ++ [false])) (B.serLen (π ++ [true])) (B.serTime enc (π ++ [true]) v.2)
      v.2 (π ++ [true]) (acc ++ A.encode enc v.1) (B.encode enc v.2) gB) :
    SerS lenR (max A.serStk B.serStk) hb H R o
      (A.serLen (π ++ [false]) + B.serLen (π ++ [true]))
      (A.serTime enc (π ++ [false]) v.1 + B.serTime enc (π ++ [true]) v.2)
      (ty := .prod tA tB) v π acc (A.encode enc v.1 ++ B.encode enc v.2) := by
  have hA' := hA.mono
    (Pre' := NSerPreS w enc lenR (max A.serStk B.serStk) hb H R (.prod tA tB) v π acc
      (A.encode enc v.1 ++ B.encode enc v.2).length)
    (Q' := WrPostS w lenR (max A.serStk B.serStk) acc (A.encode enc v.1))
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.encode enc v.1 ++ B.encode enc v.2).length))
    (fun _ hc' => let ⟨_, _, hxH, hr1, _⟩ := hc'.repr
      ⟨wrPre_mono hc'.wrPre (by simp), hc'.root, by have := hc'.hpLeC; omega,
       navIn_append _ _ _ _ false hc'.navIn (by simp; omega), by simpa [navFrom_append, navFrom] using hr1⟩)
    (fun _ _ _ hq => hq.mono_stk (le_max_left _ _))
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  have hB' := hB.mono
    (Pre' := NSerPreS w enc lenR (max A.serStk B.serStk) hb H R tB v.2 (π ++ [true])
      (acc ++ A.encode enc v.1) (B.encode enc v.2).length)
    (Q' := WrPostS w lenR (max A.serStk B.serStk) (acc ++ A.encode enc v.1) (B.encode enc v.2))
    (B' := fun c => c.data.regs rC + wordsFor w ((acc ++ A.encode enc v.1).length + (B.encode enc v.2).length))
    (fun _ hc' => hc'.mono_stk (le_max_right _ _)) (fun _ _ _ hq => hq.mono_stk (le_max_right _ _))
    (fun _ _ _ => le_rfl) le_rfl
  exact ⟨_, (detBT_seq hA' hB'
    (fun _ _ hc' hq1 => let ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      nserPreS_after_postS h13 (List.length_append ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega)) (by simpa [navFrom_append, navFrom] using hr2) hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by rw [wr7 h13 hq1.2.2.2 rC]; simp only [List.length_append, Nat.add_assoc]; exact le_rfl)).mono
    (fun _ h => h) (fun _ _ hc' ⟨hq1, hq2⟩ => wrPostS_trans h13 hc'.wrPre.wpos hq1 hq2) (fun _ _ _ => le_rfl) le_rfl⟩

private theorem serOpt_detBT (h13 : 13 ≤ lenR.val) {tA : Ty S}
    (A : WireSchema S tA) (π : List Bool) (o hb H R : Nat) (v : Option tA.denote) (acc : List Bool)
    (hc : BlockAt p o (compileSerCode lenR (.opt A) π o))
    (hIH : ∀ a, v = some a →
      BlockAt p (o + (navCode π).length + 1 + 12) (compileSerCode lenR A (π ++ [false]) (o + (navCode π).length + 1 + 12)) →
      SerS lenR A.serStk hb H R
        (o + (navCode π).length + 1 + 12) (A.serLen (π ++ [false])) (A.serTime enc (π ++ [false]) a)
        a (π ++ [false]) (acc ++ [true]) (A.encode enc a)) :
    SerS lenR A.serStk hb H R o
      ((WireSchema.opt A).serLen π) ((WireSchema.opt A).serTime enc π v)
      (ty := .opt tA) v π acc ((WireSchema.opt A).encode enc v) := by
  obtain ⟨hnav, hite⟩ := blockAt_app hc rfl; obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hEl : (wrConst lenR true (o + (navCode π).length + 1) ++
      compileSerCode lenR A (π ++ [false]) (o + (navCode π).length + 1 + 12)).length = 12 + A.serLen (π ++ [false]) := by
    simp [wrConst_length, compileSerCode_length]
  have hTl : (wrConst lenR false (o + (navCode π).length + (12 + A.serLen (π ++ [false])) + 2)).length = 12 :=
    wrConst_length _ _ _
  simp only [hEl, hTl] at hbr hj hT
  cases v with
  | none =>
      obtain ⟨_, hF⟩ := wrConst_detBT_acc (spec := spec) (w := w) (M := M) (p := p) h13 false acc _ hT
      have hF' := hF.mono (Pre' := NSerPreS w enc lenR A.serStk hb H R (.opt tA) none π acc 1)
        (Q' := WrPostS w lenR A.serStk acc [false]) (B' := fun c => c.data.regs rC + wordsFor w (acc.length + 1))
        (fun _ hc' => hc'.wrPre) (fun _ _ _ hq => wrPost_toWrPostS A.serStk hq) (fun _ _ _ => le_rfl) le_rfl
      exact ⟨_, detBT_after_navSerS h13 hnav (serIteT (.eq rX rZ) hbr hj hF'
        (fun _ _ hc' hX => by have hz : navFrom _ R π = 0 := hc'.repr; simp [condHolds, hX, hz, hc'.wrPre.zero]))⟩
  | some a =>
      obtain ⟨hb1, hb2⟩ := blockAt_app hE (wrConst_length lenR true _)
      obtain ⟨_, h1⟩ := wrConst_detBT_acc (spec := spec) (w := w) (M := M) (p := p) h13 true acc _ hb1
      obtain ⟨_, hA⟩ := hIH a rfl hb2
      obtain ⟨_, h12⟩ := serPrefix_detBT h13 (tA := .opt tA) (vA := some a) (πA := π) le_rfl h1 hA
        (fun _ hc' => let ⟨_, _, hxH, hr⟩ := hc'.repr
          ⟨navIn_append _ _ _ _ false hc'.navIn (by simp; omega), by simpa [navFrom_append, navFrom] using hr⟩)
      have hI := serIteF (Extra := fun c => c.data.regs rX = navFrom c.data.mem R π) (.eq rX rZ) hbr hj h12
        (fun c _ hc' hX => by have hpos : 0 < navFrom c.data.mem R π := hc'.repr.1
                              simp [condHolds, hX, show navFrom c.data.mem R π ≠ 0 by omega, hc'.wrPre.zero])
      exact ⟨_, (detBT_after_navSerS h13 hnav hI).mono (fun _ h => h) (fun _ _ _ hq => hq)
        (fun _ _ _ => le_rfl) (by simp only [WireSchema.serTime]; omega)⟩

private theorem serSum_detBT (h13 : 13 ≤ lenR.val) {tA tB : Ty S}
    (A : WireSchema S tA) (B : WireSchema S tB) (π : List Bool) (o hb H R : Nat)
    (v : tA.denote ⊕ tB.denote) (acc : List Bool) (hc : BlockAt p o (compileSerCode lenR (.sum A B) π o))
    (hIHA : ∀ a, v = .inl a →
      BlockAt p (o + (navCode π).length + 1 + (12 + B.serLen (π ++ [true])) + 2 + 12)
        (compileSerCode lenR A (π ++ [true]) (o + (navCode π).length + 1 + (12 + B.serLen (π ++ [true])) + 2 + 12)) →
      SerS lenR A.serStk hb H R
        (o + (navCode π).length + 1 + (12 + B.serLen (π ++ [true])) + 2 + 12) (A.serLen (π ++ [true]))
        (A.serTime enc (π ++ [true]) a) a (π ++ [true]) (acc ++ [false]) (A.encode enc a))
    (hIHB : ∀ b, v = .inr b →
      BlockAt p (o + (navCode π).length + 1 + 1 + 12) (compileSerCode lenR B (π ++ [true]) (o + (navCode π).length + 1 + 1 + 12)) →
      SerS lenR B.serStk hb H R
        (o + (navCode π).length + 1 + 1 + 12) (B.serLen (π ++ [true]))
        (B.serTime enc (π ++ [true]) b) b (π ++ [true]) (acc ++ [true]) (B.encode enc b)) :
    SerS lenR (max A.serStk B.serStk) hb H R o
      ((WireSchema.sum A B).serLen π) ((WireSchema.sum A B).serTime enc π v)
      (ty := .sum tA tB) v π acc ((WireSchema.sum A B).encode enc v) := by
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl; obtain ⟨hc1, hite⟩ := blockAt_cons hrest
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hEl : (wrConst lenR true (o + (navCode π).length + 1 + 1) ++
      compileSerCode lenR B (π ++ [true]) (o + (navCode π).length + 1 + 1 + 12)).length = 12 + B.serLen (π ++ [true]) := by
    simp [wrConst_length, compileSerCode_length]
  have hTl : (wrConst lenR false (o + (navCode π).length + 1 + (12 + B.serLen (π ++ [true])) + 2) ++
      compileSerCode lenR A (π ++ [true]) (o + (navCode π).length + 1 + (12 + B.serLen (π ++ [true])) + 2 + 12)).length =
      12 + A.serLen (π ++ [true]) := by simp [wrConst_length, compileSerCode_length]
  simp only [hEl, hTl] at hbr hj hT
  cases v with
  | inl a =>
      obtain ⟨hb1, hb2⟩ := blockAt_app hT (wrConst_length lenR false _)
      obtain ⟨_, h1⟩ := wrConst_detBT_acc (spec := spec) (w := w) (M := M) (p := p) h13 false acc _ hb1
      obtain ⟨_, hA⟩ := hIHA a rfl hb2
      obtain ⟨_, h12⟩ := serPrefix_detBT h13 (tA := .sum tA tB) (vA := .inl a) (πA := π) (le_max_left A.serStk B.serStk) h1 hA
        (fun _ hc' => let ⟨_, _, hxH, _, hr⟩ := hc'.repr
          ⟨navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by simpa [navFrom_append, navFrom] using hr⟩)
      obtain ⟨g, hg⟩ := serLoadTag_detBT h13 hnav hc1 (serIteT
        (Extra := fun c => c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) (.eq rT rZ) hbr hj h12
        (fun _ _ hc' hT0 => by have htag : _ = 0 := hc'.repr.2.2.2.1; simp [condHolds, hT0, htag, hc'.wrPre.zero]))
      exact ⟨g, hg.mono (fun _ h => h) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) (by simp only [WireSchema.serTime]; omega)⟩
  | inr b =>
      obtain ⟨hb1, hb2⟩ := blockAt_app hE (wrConst_length lenR true _)
      obtain ⟨_, h1⟩ := wrConst_detBT_acc (spec := spec) (w := w) (M := M) (p := p) h13 true acc _ hb1
      obtain ⟨_, hB⟩ := hIHB b rfl hb2
      obtain ⟨_, h12⟩ := serPrefix_detBT h13 (tA := .sum tA tB) (vA := .inr b) (πA := π) (le_max_right A.serStk B.serStk) h1 hB
        (fun _ hc' => let ⟨_, _, hxH, _, hr⟩ := hc'.repr
          ⟨navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by simpa [navFrom_append, navFrom] using hr⟩)
      obtain ⟨g, hg⟩ := serLoadTag_detBT h13 hnav hc1 (serIteF
        (Extra := fun c => c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) (.eq rT rZ) hbr hj h12
        (fun _ _ hc' hT0 => by have htag : _ = 1 := hc'.repr.2.2.2.1; simp [condHolds, hT0, htag, hc'.wrPre.zero]))
      exact ⟨g, hg.mono (fun _ h => h) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) (by simp only [WireSchema.serTime]; omega)⟩

private theorem serList_detBT (h13 : 13 ≤ lenR.val) {tA : Ty S}
    (A : WireSchema S tA) (π : List Bool) (o hb H R : Nat) (l : List tA.denote) (acc : List Bool)
    (hV : ∀ x ∈ l, A.Valid enc x) (hc : BlockAt p o (compileSerCode lenR (.list A) π o))
    (hIH : ∀ (elem : tA.denote) (o' R' : Nat) (acc' : List Bool),
      A.Valid enc elem → BlockAt p o' (compileSerCode lenR A [] o') →
      SerS lenR A.serStk hb H R' o'
        (A.serLen []) (A.serTime enc [] elem) elem [] acc' (A.encode enc elem)) :
    SerS lenR (A.serStk + 3) hb H R o
      ((WireSchema.list A).serLen π) ((WireSchema.list A).serTime enc π l)
      (ty := .list tA) l π acc (encList (A.encode enc) l) := by
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  set o1 := o + (navCode π).length; set oL := o1 + 6; set oP := oL + (A.serLen [] + 26 + 2)
  obtain ⟨hPreB, hrest2⟩ := blockAt_app hrest (by rfl : (serListPre A.serStk).length = 6)
  have hLoopLen : (loopC (.eq rN rZ) oL (fun o' => serListB1 A.serStk ++
      (wrConst lenR true (o' + 7) ++ (compileSerCode lenR A [] (o' + 19) ++ serListB2 A.serStk)))).length =
      A.serLen [] + 26 + 2 := by simp [loopC_length, serListB1, wrConst_length, compileSerCode_length, serListB2]; omega
  obtain ⟨hLoopB, hPostB⟩ := blockAt_app hrest2 hLoopLen
  obtain ⟨hbr, hj, hBodyB⟩ := loopC_parts hLoopB
  have hBLen : (serListB1 A.serStk ++ (wrConst lenR true (oL + 1 + 7) ++
      (compileSerCode lenR A [] (oL + 1 + 19) ++ serListB2 A.serStk))).length = A.serLen [] + 26 := by
    simp [serListB1, wrConst_length, compileSerCode_length, serListB2]; omega
  rw [hBLen] at hbr hj
  obtain ⟨hPRB, hFB⟩ := blockAt_app hPostB (by rfl : (serListPostR A.serStk).length = 3)
  have hCore : ∃ g, DetBT (spec := spec) w M p o1 (6 + ((A.serLen [] + 26 + 2) + (3 + 12)))
      (fun c => NSerPreS w enc lenR (A.serStk + 3) hb H R (.list tA) l π acc (encList (A.encode enc) l).length c ∧
        c.data.regs rX = navFrom c.data.mem R π) g
      (WrPostS w lenR (A.serStk + 3) acc (encList (A.encode enc) l)) (26 + (l.map fun a => A.serTime enc [] a + 32).sum)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (encList (A.encode enc) l).length)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨hc0, hX0⟩ => ?_)
    set B₀ := c0.data.regs rC + wordsFor w (acc.length + (encList (A.encode enc) l).length)
    set x0 := navFrom c0.data.mem R π
    obtain ⟨hx0Pos, hx0Lo, hx0Hi, hlen0, hfitL, hcells0⟩ := hc0.repr
    have hCstk : H + (A.serStk + 3) ≤ c0.data.regs rC := hc0.hpLeC
    have hstkFit : Fits w (A.serStk + 3) := fits_mono hc0.wrPre.fit (by omega)
    have hPreD := dbt_st (serListPre A.serStk) o1 hPreB (fun c => c = c0) (fun _ => B₀)
      (fun _ h => h ▸ by
        simp +decide [serListPre, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, hc0.wrPre.one, hX0]
        exact ⟨hstkFit, fits_mono hc0.wrPre.fit (by omega), fits_mono hc0.wrPre.fit (by omega)⟩)
      (fun _ _ h => h ▸ by
        simp +decide [serListPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hc0.wrPre.one, hX0]
        exact ⟨by omega, by omega, by omega⟩)
    let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
      k ≤ l.length ∧ c.data.regs rN = k ∧
      (0 < k → c.data.regs rT = cellPtr c0.data.mem (c0.data.mem (x0 + 1)) (l.length - k)) ∧
      c.data.mem (c0.data.regs rC - (A.serStk + 3)) = R ∧
      c.data.regs lenR = (acc ++ serEncPre (A.encode enc) (l.take (l.length - k))).length ∧
      (∀ a, a < c0.data.regs rC - (A.serStk + 3) → c.data.mem a = c0.data.mem a) ∧
      (∀ a, c0.data.regs rC ≤ a → c.data.mem a =
        writeWords c0.data.mem (c0.data.regs rC) (packBits w (acc ++ serEncPre (A.encode enc) (l.take (l.length - k)))) a) ∧
      (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ lenR → c.data.regs i = c0.data.regs i)
    have hB : ∀ k, ∃ gB, DetBT (spec := spec) w M p (oL + 1) (A.serLen [] + 26) (Inv (k + 1)) gB
        (fun _ => Inv k) (serListT (A.serTime enc []) l k) (fun _ => B₀) := by
      intro k; by_cases hk : k + 1 ≤ l.length; swap
      · exact detBT_vac_of (fun _ h => hk h.1)
      · set idx := l.length - (k + 1); have hidx : idx < l.length := by omega
        have hrev : (l.reverse[k]?.map (A.serTime enc [])).getD 0 = A.serTime enc [] l[idx] := by
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
          simp only [Option.map_some, Option.getD_some]; congr 2; omega
        obtain ⟨hB1, hBrest⟩ := blockAt_app hBodyB (by rfl : (serListB1 A.serStk).length = 7)
        obtain ⟨hWrT, hBrest2⟩ := blockAt_app hBrest (wrConst_length lenR true _)
        obtain ⟨hAE, hB2⟩ := blockAt_app hBrest2 (compileSerCode_length lenR A [] _)
        obtain ⟨hcellLo, hcellHi, hcellRep⟩ := hcells0 idx hidx
        set cur := cellPtr c0.data.mem (c0.data.mem (x0 + 1)) idx
        have hB1D := dbt_st (serListB1 A.serStk) (oL + 1) hB1 (Inv (k + 1)) (fun _ => B₀)
          (fun _ ⟨_, hN, _, _, _, _, _, hr⟩ => by
            simp +decide [serListB1, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
              (wr8 h13 hr rONE).trans hc0.wrPre.one, wr8 h13 hr rC, hN]
            exact ⟨fits_mono hstkFit (by omega), fits_mono hc0.wrPre.fit (by omega),
              fits_mono hc0.wrPre.fit (by omega), fits_mono hfitL (by omega)⟩)
          (fun c _ ⟨_, _, hT, _, _, _, _, hr⟩ => by
            have hTv : c.data.regs rT = cur := hT (Nat.succ_pos k)
            simp +decide [serListB1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
              (wr8 h13 hr rONE).trans hc0.wrPre.one, wr8 h13 hr rC, hTv]
            exact ⟨by omega, by omega, by omega⟩)
        obtain ⟨gWr, hWrTD⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 true (oL + 1 + 7) hWrT
        obtain ⟨gA, hAD⟩ := hIH l[idx] (oL + 1 + 19) (c0.data.mem cur)
          (acc ++ serEncPre (A.encode enc) (l.take idx) ++ [true]) (hV l[idx] (List.getElem_mem hidx))
          (by rw [show oL + 1 + 19 = oL + 1 + 7 + 12 by omega]; exact hAE)
        have hB2D := dbt_st (serListB2 A.serStk) (oL + 1 + 19 + A.serLen [])
          (by rw [show oL + 1 + 19 + A.serLen [] = oL + 1 + 7 + 12 + A.serLen [] by omega]; exact hB2)
          (fun c => c.data.regs rONE = 1 ∧ c.data.regs rC = c0.data.regs rC ∧
            c.data.mem (c0.data.regs rC - (A.serStk + 2)) = cur ∧ c.data.mem (c0.data.regs rC - (A.serStk + 1)) = k)
          (fun _ => B₀)
          (fun _ ⟨h1, hC, hcur, _⟩ => by
            simp +decide [serListB2, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1, hC, hcur]
            exact ⟨fits_mono hstkFit (by omega), fits_mono hc0.wrPre.fit (by omega),
              fits_mono hc0.wrPre.fit (by omega), fits_mono hc0.wrPre.fit (by omega)⟩)
          (fun _ _ ⟨h1, hC, hcur, _⟩ => by
            simp +decide [serListB2, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1, hC, hcur]
            exact ⟨by omega, by omega, by omega⟩)
        have hPreC : ∀ c, Inv (k + 1) c → let c1 := execs (serListB1 A.serStk) c
            WrPre w lenR (acc ++ serEncPre (A.encode enc) (l.take idx)) (1 + (A.encode enc l[idx]).length) c1 ∧
            c1.data.regs rC = c0.data.regs rC ∧ c1.data.regs rR = c0.data.mem cur ∧
            c1.data.mem (c0.data.regs rC - (A.serStk + 3)) = R ∧
            c1.data.mem (c0.data.regs rC - (A.serStk + 2)) = cur ∧ c1.data.mem (c0.data.regs rC - (A.serStk + 1)) = k ∧
            (∀ a, a < c0.data.regs rC - (A.serStk + 3) → c1.data.mem a = c0.data.mem a) ∧
            (∀ a, c0.data.regs rC ≤ a → c1.data.mem a =
              writeWords c0.data.mem (c0.data.regs rC) (packBits w (acc ++ serEncPre (A.encode enc) (l.take idx))) a) ∧
            (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ lenR →
              c1.data.regs i = c0.data.regs i) := by
          intro c ⟨_, hN, hT, hSavR, hLen, hLo, hHi, hReg⟩
          have h1 := (wr8 h13 hReg rONE).trans hc0.wrPre.one; have hC := wr8 h13 hReg rC
          have hTv : c.data.regs rT = cur := hT (Nat.succ_pos k)
          have hstepLe := serEncPre_step_le (A.encode enc) l idx hidx
          obtain ⟨hm1, hrR1, hro1⟩ := serListB1_facts A.serStk c h1 (by omega) (by omega)
          refine ⟨⟨hc0.wrPre.wpos, (hro1 rONE (by decide) (by decide) (by decide)).trans h1,
            (hro1 rZ (by decide) (by decide) (by decide)).trans ((wr8 h13 hReg rZ).trans hc0.wrPre.zero),
            (hro1 rWR (by decide) (by decide) (by decide)).trans ((wr8 h13 hReg rWR).trans hc0.wrPre.wr), ?_,
            (hro1 lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide))).trans hLen,
            by rw [(hro1 rC (by decide) (by decide) (by decide)).trans hC, List.length_append]
               exact fits_mono hc0.wrPre.fit (by omega)⟩,
            (hro1 rC (by decide) (by decide) (by decide)).trans hC, by rw [hrR1, hTv, hLo cur (by omega)],
            by rw [hm1, hC, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hSavR],
            by rw [hm1, hC, Function.update_of_ne (by omega), Function.update_self, hTv],
            by rw [hm1, hC, Function.update_self, hN]; rfl,
            fun a ha => by rw [hm1, hC, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hLo a ha],
            fun a ha => by rw [hm1, hC, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hHi a ha],
            fun i i1 i2 i3 i4 i5 i6 i7 i8 => (hro1 i i4 i5 i7).trans (hReg i i1 i2 i3 i4 i5 i6 i7 i8)⟩
          intro j hj'; rw [(hro1 rC (by decide) (by decide) (by decide)).trans hC, hm1, hC,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), hHi (c0.data.regs rC + j) (by omega)]
          exact wordsAt_writeWords _ _ _ j hj'
        have hstepLe := serEncPre_step_le (A.encode enc) l idx hidx
        have h12 := detBT_seq hB1D hWrTD (fun c _ hc _ => ⟨_, wrPre_mono (hPreC c hc).1 (by omega)⟩) (fun _ _ _ => le_rfl)
          (fun c _ hc _ => by have hp := hPreC c hc; rw [hp.2.1, hp.1.len, List.length_append]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
        have h123 := detBT_seq h12 (show DetBT (spec := spec) w M p (oL + 1 + (7 + 12)) _ _ _ _ _ _ from
          by rw [show oL + 1 + (7 + 12) = oL + 1 + 19 by omega]; exact hAD)
          (fun c _ hc ⟨_, hqT⟩ => by
            have hp := hPreC c hc; have hwp := hqT _ (wrPre_mono hp.1 (by omega))
            have hwr2 := wrPre_after_post h13 (show WrPre w lenR (acc ++ serEncPre (A.encode enc) (l.take idx))
              ([true].length + (A.encode enc l[idx]).length) _ from by simpa using hp.1) hwp
            have hag : AgreeOn hb H c0.data.mem (gWr (execs (serListB1 A.serStk) c)).data.mem := fun a _ ha => by
              rw [hwp.2.1, writeWords_below _ _ _ (by rw [hp.2.1]; omega), hp.2.2.2.2.2.2.1 a (by omega)]
            exact ⟨hwr2, (wr7 h13 hwp.2.2 rR).trans hp.2.2.1, by rw [(wr7 h13 hwp.2.2 rC).trans hp.2.1]; omega,
              trivial, Repr_stable (w := w) (enc := enc) hag _ l[idx] (c0.data.mem cur) hcellRep⟩)
          (fun _ _ _ => le_rfl)
          (fun c _ hc ⟨_, hqT⟩ => by
            have hp := hPreC c hc; have hwp := hqT _ (wrPre_mono hp.1 (by omega))
            rw [(wr7 h13 hwp.2.2 rC).trans hp.2.1]; simp only [List.length_append, List.length_singleton]
            exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
        have hL1 : (serListB1 A.serStk).length = 7 := rfl; have hL2 : (serListB2 A.serStk).length = 7 := rfl
        have hAllB := (detBT_seqC h123
          (show DetBT (spec := spec) w M p (oL + 1 + (7 + 12 + A.serLen [])) _ _ _ _ _ _ from
            by rw [show oL + 1 + (7 + 12 + A.serLen []) = oL + 1 + 19 + A.serLen [] by omega]; exact hB2D)
          (fun c _ hc ⟨⟨_, hqT⟩, hqA⟩ => by
            have hp := hPreC c hc; have hwp := hqT _ (wrPre_mono hp.1 (by omega))
            have hC2 := (wr7 h13 hwp.2.2 rC).trans hp.2.1; have h1_2 := (wr7 h13 hwp.2.2 rONE).trans hp.1.one
            exact ⟨(wr7 h13 hqA.2.2.2 rONE).trans h1_2, (wr7 h13 hqA.2.2.2 rC).trans hC2,
              by rw [hqA.2.1 _ (by rw [hC2]; omega), hwp.2.1, writeWords_below _ _ _ (by rw [hp.2.1]; omega), hp.2.2.2.2.1],
              by rw [hqA.2.1 _ (by rw [hC2]; omega), hwp.2.1, writeWords_below _ _ _ (by rw [hp.2.1]; omega), hp.2.2.2.2.2.1]⟩)).len_eq
          (l' := A.serLen [] + 26) (by rw [hL1, hL2]; omega)
        refine ⟨_, hAllB.mono (fun _ h => h) (fun c _ hc ⟨⟨⟨_, hqT⟩, hqA⟩, _⟩ => ?_)
          (fun _ _ _ => le_rfl) (by simp only [serListT, hL1, hL2, hrev]; omega)⟩
        have hp := hPreC c hc; have hwp := hqT _ (wrPre_mono hp.1 (by omega))
        set c2 := gWr (execs (serListB1 A.serStk) c); set c3 := gA c2
        have hC2 : c2.data.regs rC = c0.data.regs rC := (wr7 h13 hwp.2.2 rC).trans hp.2.1
        have hC3 : c3.data.regs rC = c0.data.regs rC := (wr7 h13 hqA.2.2.2 rC).trans hC2
        have h1_3 : c3.data.regs rONE = 1 := (wr7 h13 hqA.2.2.2 rONE).trans ((wr7 h13 hwp.2.2 rONE).trans hp.1.one)
        obtain ⟨hm4, hrT4, hrN4, hro4⟩ := serListB2_facts A.serStk c3 h1_3 (by rw [hC3]; omega)
        have hMem3 : ∀ a, a < c0.data.regs rC - A.serStk → c3.data.mem a = (execs (serListB1 A.serStk) c).data.mem a :=
          fun a ha => by rw [hqA.2.1 a (by rw [hC2]; omega), hwp.2.1, writeWords_below _ _ _ (by rw [hp.2.1]; omega)]
        have hMemLo3 : ∀ a, a < c0.data.regs rC - (A.serStk + 3) → c3.data.mem a = c0.data.mem a :=
          fun a ha => (hMem3 a (by omega)).trans (hp.2.2.2.2.2.2.1 a ha)
        have htake : l.length - k = idx + 1 := by omega
        have hencEq : acc ++ serEncPre (A.encode enc) (l.take idx) ++ [true] ++ A.encode enc l[idx] =
            acc ++ serEncPre (A.encode enc) (l.take (l.length - k)) := by
          rw [htake, serEncPre_take_succ (A.encode enc) l idx hidx]; simp [List.append_assoc]
        have hMemHi3 : ∀ a, c0.data.regs rC ≤ a → c3.data.mem a =
            writeWords c0.data.mem (c0.data.regs rC) (packBits w (acc ++ serEncPre (A.encode enc) (l.take (l.length - k)))) a := by
          intro a ha; rw [hqA.2.2.1 a (by rw [hC2]; exact ha), hC2, hencEq]
          exact writeWords_over (packBits_length_mono (a := acc ++ serEncPre (A.encode enc) (l.take idx) ++ [true]) hc0.wrPre.wpos (by rw [← hencEq]; simp))
            (by rw [hwp.2.1, hp.2.1]
                exact writeWords_over (packBits_length_mono (a := acc ++ serEncPre (A.encode enc) (l.take idx)) hc0.wrPre.wpos (by simp))
                  (hp.2.2.2.2.2.2.2.1 a ha))
        have hSavT3 : c3.data.mem (c0.data.regs rC - (A.serStk + 2)) = cur := (hMem3 _ (by omega)).trans hp.2.2.2.2.1
        exact ⟨by omega, by rw [hrN4, hC3, hMem3 _ (by omega), hp.2.2.2.2.2.1],
          fun _ => by rw [hrT4, hC3, hSavT3, hMemLo3 (cur + 1) (by omega), htake, cellPtr_succ],
          by rw [hm4, hMem3 _ (by omega), hp.2.2.2.1],
          by rw [hro4 lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)), hqA.1, hencEq],
          fun a ha => by rw [hm4, hMemLo3 a ha], fun a ha => by rw [hm4, hMemHi3 a ha],
          fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
            rw [hro4 i i4 i2 i5, hqA.2.2.2 i i1 i2 i3 i4 i5 i6 i8, hwp.2.2 i i1 i2 i3 i4 i5 i6 i8,
              hp.2.2.2.2.2.2.2.2 i i1 i2 i3 i4 i5 i6 i7 i8]⟩
    obtain ⟨gLoop, hLoopD⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p)
      (serListT (A.serTime enc []) l) (.eq rN rZ) Inv (fun c => c.data.regs rN) hbr hj (fun _ _ _ h => h)
      (fun _ _ ⟨_, hN, _, _, _, _, _, hr⟩ => by simp [condHolds, hN, (wr8 h13 hr rZ).trans hc0.wrPre.zero])
      (fun _ _ _ ⟨_, hN, _, _, _, _, _, hr⟩ => by simp [condHolds, hN, (wr8 h13 hr rZ).trans hc0.wrPre.zero])
      (fun _ _ h => h.2.1) hB l.length
    have hPostRD := dbt_st (serListPostR A.serStk) oP hPRB (Inv 0) (fun _ => B₀)
      (fun _ hc => by
        simp +decide [serListPostR, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, wr8 h13 hc.2.2.2.2.2.2.2 rC]
        exact ⟨hstkFit, fits_mono hc0.wrPre.fit (by omega)⟩)
      (fun _ _ hc => by
        simp +decide [serListPostR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
          wr8 h13 hc.2.2.2.2.2.2.2 rC]; omega)
    obtain ⟨_, hFD⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false (oP + 3) hFB
    have hfull := congrArg List.length (serEncPre_full (A.encode enc) l)
    simp only [List.length_append, List.length_singleton] at hfull
    have hPostPre : ∀ c, Inv 0 c → WrPre w lenR (acc ++ serEncPre (A.encode enc) l) 1 (execs (serListPostR A.serStk) c) := by
      intro c ⟨_, _, _, _, hLen, _, hHi, hReg⟩; obtain ⟨hm, _, hro⟩ := serListPostR_facts A.serStk c
      have hC := wr8 h13 hReg rC
      refine ⟨hc0.wrPre.wpos, (hro rONE (by decide) (by decide)).trans ((wr8 h13 hReg rONE).trans hc0.wrPre.one),
        (hro rZ (by decide) (by decide)).trans ((wr8 h13 hReg rZ).trans hc0.wrPre.zero),
        (hro rWR (by decide) (by decide)).trans ((wr8 h13 hReg rWR).trans hc0.wrPre.wr), ?_,
        by rw [hro lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)), hLen]; simp,
        by rw [(hro rC (by decide) (by decide)).trans hC, List.length_append]; exact fits_mono hc0.wrPre.fit (by omega)⟩
      intro j hj'; rw [(hro rC (by decide) (by decide)).trans hC, hm, hHi (c0.data.regs rC + j) (by omega)]
      simpa using wordsAt_writeWords c0.data.mem (c0.data.regs rC) (packBits w (acc ++ serEncPre (A.encode enc) l)) j hj'
    have hPost12 := detBT_seq hPostRD hFD (fun c _ hc _ => ⟨_, hPostPre c hc⟩) (fun _ _ _ => le_rfl)
      (fun c _ hc _ => by
        obtain ⟨_, _, _, _, hLen, _, _, hReg⟩ := hc; obtain ⟨_, _, hro⟩ := serListPostR_facts A.serStk c
        rw [(hro rC (by decide) (by decide)).trans (wr8 h13 hReg rC),
          hro lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)), hLen]
        simp only [Nat.sub_zero, List.take_length, List.length_append]
        exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
    have hAll := detBT_seqC hPreD (detBT_seqC hLoopD hPost12 (fun _ _ _ h => h)) (fun c _ hc _ => by
      subst hc; obtain ⟨hm1, hrN1, hrT1, hro1⟩ := serListPre_facts A.serStk c hc0.wrPre.one (by rw [hX0]; omega)
      refine ⟨le_rfl, by rw [hrN1, hX0, hlen0], fun _ => by rw [hrT1, hX0, Nat.sub_self]; rfl,
        by rw [hm1, Function.update_self, hc0.root],
        by rw [hro1 lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)), hc0.wrPre.len]; simp [serEncPre],
        fun a ha => by rw [hm1, Function.update_of_ne (by omega)],
        fun a ha => by
          rw [hm1, Function.update_of_ne (by omega)]
          simp only [Nat.sub_self, List.take_zero, serEncPre, List.map_nil, List.flatten_nil, List.append_nil, writeWords]
          split_ifs with hlt
          · have hw := hc0.wrPre.words (a - c.data.regs rC) (by omega)
            rw [show c.data.regs rC + (a - c.data.regs rC) = a by omega] at hw
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hw
          · rfl,
        fun i _ i2 _ i4 i5 _ _ _ => hro1 i i4 i5 i2⟩)
    refine ⟨_, hAll.mono (fun _ h => h) (fun c _ hc ⟨_, hInv0, _, hqF⟩ => ?_)
      (fun _ _ hc => hc ▸ le_rfl) (le_of_eq (by simp only [serListPre, serListPostR, List.length_cons, List.length_nil, loopT_serListT]; omega))⟩
    subst hc; have hInv0' := hInv0; obtain ⟨_, _, _, hSavR, _, hLo, hHi, hReg⟩ := hInv0'
    set cL := gLoop (execs (serListPre A.serStk) c); obtain ⟨hm, hrR, hro⟩ := serListPostR_facts A.serStk cL
    have hC := wr8 h13 hReg rC; have hwp := hqF _ (hPostPre cL hInv0)
    have hCF : _ = c.data.regs rC := (hro rC (by decide) (by decide)).trans hC
    have hfullEq : acc ++ serEncPre (A.encode enc) l ++ [false] = acc ++ encList (A.encode enc) l := by
      rw [List.append_assoc, serEncPre_full]
    refine ⟨by rw [hwp.1, hfullEq],
      fun a ha => by rw [hwp.2.1, writeWords_below _ _ _ (by rw [hCF]; omega), hm, hLo a ha],
      fun a ha => by
        rw [hwp.2.1, hCF, hfullEq]
        exact writeWords_over (packBits_length_mono (a := acc ++ serEncPre (A.encode enc) l) hc0.wrPre.wpos (by rw [← hfullEq]; simp))
          (by rw [hm, hHi a ha]; simp only [Nat.sub_zero, List.take_length]),
      fun i i1 i2 i3 i4 i5 i6 i7 => ?_⟩
    by_cases hRi : i = rR
    · subst hRi; rw [wr7 h13 hwp.2.2 rR, hrR, hC, hSavR, hc0.root]
    · rw [hwp.2.2 i i1 i2 i3 i4 i5 i6 i7, hro i i4 hRi, hReg i i1 i2 i3 i4 i5 i6 hRi i7]
  obtain ⟨_, hC⟩ := hCore
  exact ⟨_, (detBT_after_navSerS h13 hnav hC).mono (fun _ h => h) (fun _ _ _ hq => hq)
    (fun _ _ _ => le_rfl) (by simp only [WireSchema.serTime]; omega)⟩

private theorem serTagCons_detBT (h13 : 13 ≤ lenR.val) {tA tT : Ty S}
    (A : WireSchema S tA) (T : TagSchema S tT) (idx : Nat) (π : List Bool) (o hb H R : Nat)
    (v : tA.denote ⊕ tT.denote) (acc : List Bool)
    (hc : BlockAt p o (compileTagSerCode lenR (.cons A T) idx π o))
    (hIHA : ∀ a, v = .inl a →
      BlockAt p (o + (navCode π).length + 1 + T.serLen (idx + 1) (π ++ [true]) + 2 + 12 * (BitCodec.encode idx).length)
        (compileSerCode lenR A (π ++ [true])
          (o + (navCode π).length + 1 + T.serLen (idx + 1) (π ++ [true]) + 2 + 12 * (BitCodec.encode idx).length)) →
      SerS lenR A.serStk hb H R
        (o + (navCode π).length + 1 + T.serLen (idx + 1) (π ++ [true]) + 2 + 12 * (BitCodec.encode idx).length)
        (A.serLen (π ++ [true])) (A.serTime enc (π ++ [true]) a) a (π ++ [true]) (acc ++ BitCodec.encode idx) (A.encode enc a))
    (hIHT : ∀ b, v = .inr b →
      BlockAt p (o + (navCode π).length + 1 + 1)
        (compileTagSerCode lenR T (idx + 1) (π ++ [true]) (o + (navCode π).length + 1 + 1)) →
      SerS lenR T.serStk hb H R
        (o + (navCode π).length + 1 + 1) (T.serLen (idx + 1) (π ++ [true])) (T.serTime enc (idx + 1) (π ++ [true]) b)
        b (π ++ [true]) acc (BitCodec.encode (idx + 1 + T.idx b) ++ T.encodePay enc b)) :
    SerS lenR (max A.serStk T.serStk) hb H R o
      ((TagSchema.cons A T).serLen idx π) ((TagSchema.cons A T).serTime enc idx π v)
      (ty := .sum tA tT) v π acc
      (BitCodec.encode (idx + (TagSchema.cons A T).idx v) ++ (TagSchema.cons A T).encodePay enc v) := by
  set pre := (BitCodec.encode idx : List Bool)
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl; obtain ⟨hc1, hite⟩ := blockAt_cons hrest
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hEl : (compileTagSerCode lenR T (idx + 1) (π ++ [true]) (o + (navCode π).length + 1 + 1)).length =
      T.serLen (idx + 1) (π ++ [true]) := compileTagSerCode_length lenR T (idx + 1) (π ++ [true]) _
  have hTl : (wrConstSeq lenR (BitCodec.encode idx) (o + (navCode π).length + 1 + T.serLen (idx + 1) (π ++ [true]) + 2) ++
      compileSerCode lenR A (π ++ [true]) (o + (navCode π).length + 1 + T.serLen (idx + 1) (π ++ [true]) + 2 +
        12 * (BitCodec.encode idx).length)).length = 12 * (BitCodec.encode idx).length + A.serLen (π ++ [true]) := by
    simp [wrConstSeq_length, compileSerCode_length]
  simp only [hEl, hTl] at hbr hj hT
  cases v with
  | inl a =>
      obtain ⟨hb1, hb2⟩ := blockAt_app hT (wrConstSeq_length lenR pre _)
      obtain ⟨_, h1⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc _ hb1
      obtain ⟨_, hA⟩ := hIHA a rfl hb2
      obtain ⟨_, h12⟩ := serPrefix_detBT h13 (tA := .sum tA tT) (vA := .inl a) (πA := π) (le_max_left A.serStk T.serStk) h1 hA
        (fun _ hc' => let ⟨_, _, hxH, _, hr⟩ := hc'.repr
          ⟨navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by simpa [navFrom_append, navFrom] using hr⟩)
      obtain ⟨g, hg⟩ := serLoadTag_detBT h13 hnav hc1 (serIteT
        (Extra := fun c => c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) (.eq rT rZ) hbr hj h12
        (fun _ _ hc' hT0 => by have htag : _ = 0 := hc'.repr.2.2.2.1; simp [condHolds, hT0, htag, hc'.wrPre.zero]))
      have hg' := hg.mono (t' := (TagSchema.cons A T).serTime enc idx π (.inl a)) (fun _ h => h)
        (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) (by simp [TagSchema.serTime, pre]; omega)
      exact ⟨g, by simpa only [TagSchema.idx, TagSchema.encodePay, TagSchema.serLen, Nat.add_zero] using hg'⟩
  | inr b =>
      obtain ⟨_, hB⟩ := hIHT b rfl hE
      have hidx : idx + (T.idx b + 1) = idx + 1 + T.idx b := by omega
      have hB' := hB.mono
        (Pre' := NSerPreS w enc lenR (max A.serStk T.serStk) hb H R (.sum tA tT) (.inr b) π acc
          (BitCodec.encode (idx + 1 + T.idx b) ++ T.encodePay enc b).length)
        (Q' := WrPostS w lenR (max A.serStk T.serStk) acc (BitCodec.encode (idx + 1 + T.idx b) ++ T.encodePay enc b))
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode (idx + 1 + T.idx b) ++ T.encodePay enc b).length))
        (fun _ hc' => let ⟨_, _, hxH, _, hr⟩ := hc'.repr
          ⟨hc'.wrPre, hc'.root, by have := hc'.hpLeC; omega,
           navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by simpa [navFrom_append, navFrom] using hr⟩)
        (fun _ _ _ hq => hq.mono_stk (le_max_right _ _)) (fun _ _ _ => le_rfl) le_rfl
      obtain ⟨g, hg⟩ := serLoadTag_detBT h13 hnav hc1 (serIteF (.eq rT rZ) hbr hj hB'
        (fun _ _ hc' hT0 => by have htag : _ = 1 := hc'.repr.2.2.2.1; simp [condHolds, hT0, htag, hc'.wrPre.zero]))
      have hg' := hg.mono (t' := (TagSchema.cons A T).serTime enc idx π (.inr b)) (fun _ h => h)
        (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) (by simp [TagSchema.serTime]; omega)
      exact ⟨g, by simpa only [TagSchema.idx, TagSchema.encodePay, TagSchema.serLen, hidx] using hg'⟩

/-! ### 1.3 ONE Mutual Structural Soundness Theorem for ALL 11 Serializer Constructors -/

mutual

/-- **Unified structural serializer soundness (ALL 11 constructors of `WireSchema`)**. -/
theorem compileSerCode_detBT (h13 : 13 ≤ lenR.val) :
    ∀ {t : Ty S} (s : WireSchema S t) (π : List Bool) (o hb H R : Nat) (v : t.denote) (acc : List Bool),
      s.WF w → s.Valid enc v → BlockAt p o (compileSerCode lenR s π o) →
      ∃ g, DetBT (spec := spec) w M p o (s.serLen π)
        (NSerPreS w enc lenR s.serStk hb H R t v π acc (s.encode enc v).length) g
        (WrPostS w lenR s.serStk acc (s.encode enc v)) (s.serTime enc π v)
        (fun c => c.data.regs rC + wordsFor w (acc.length + (s.encode enc v).length))
  | _, .unit, π, o, hb, H, R, _, acc, _, _, _ => by
      have h0 := dbt_st [] o (fun _ hi => by simp at hi) (NSerPreS w enc lenR 0 hb H R .unit () π acc 0)
        (fun c => c.data.regs rC + wordsFor w (acc.length + 0)) (fun _ _ => trivial) (fun _ _ _ => trivial)
      exact ⟨_, h0.mono (fun _ h => h) (fun c _ hc _ => wrPost_toWrPostS 0 (wrPost_nil c hc.wrPre)) (fun _ _ _ => le_rfl) le_rfl⟩
  | _, .bool, π, o, hb, H, R, v, acc, _, _, hc => by
      obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
      obtain ⟨hc1, hc2⟩ := blockAt_app (b₁ := [RAMInstr.copy rT rX]) hrest rfl
      rw [List.length_singleton] at hc2
      have hA := dbt_nm [RAMInstr.copy rT rX] (o + (navCode π).length) hc1 rfl
        (fun c => NSerPreS w enc lenR 0 hb H R .bool v π acc 1 c ∧ c.data.regs rX = navFrom c.data.mem R π)
        (fun c => c.data.regs rC + wordsFor w (acc.length + 1)) (fun _ _ => by simp [SafeAll, Safe])
      obtain ⟨_, hB⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 _ hc2
      have hset : ∀ c, NSerPreS w enc lenR 0 hb H R .bool v π acc 1 c → c.data.regs rX = navFrom c.data.mem R π →
          WrInv w lenR c.data.mem c.data.regs acc [] 1 (execs [RAMInstr.copy rT rX] c) ∧
          (execs [RAMInstr.copy rT rX] c).data.regs rT = if v then 1 else 0 := fun _ hc' hX =>
        ⟨(wrInv_init hc'.wrPre).set h13 rT (Or.inr (Or.inl rfl)) _ rfl,
         by have hrep : navFrom _ R π = if v then 1 else 0 := hc'.repr; simp [exec, hX, hrep]⟩
      have hAB := (detBT_seq hA (hB.len_eq (l' := 11) (by simp [putBit_length]))
        (fun c _ ⟨hc', hX⟩ _ => ⟨c.data.mem, c.data.regs, acc, [], 0, v, hset c hc' hX⟩) (fun _ _ _ => le_rfl)
        (fun _ _ ⟨hc', _⟩ _ => by simp [exec, lenR_ne h13 (by decide : rT.val < 13), hc'.wrPre.len])).len_eq (l' := 12) (by decide)
      exact ⟨_, detBT_after_navSerS h13 hnav (hAB.mono (t' := 12) (fun _ h => h)
        (fun c _ ⟨hc', hX⟩ ⟨_, hq2⟩ => wrPost_toWrPostS 0 (wrPost_of_inv (hq2 _ _ acc [] 0 v (hset c hc' hX).1 (hset c hc' hX).2).1))
        (fun _ _ _ => le_rfl) (by decide))⟩
  | _, .nat, π, o, hb, H, R, v, acc, _, _, hc => by
      obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
      obtain ⟨hc1, hc2⟩ := blockAt_app (b₁ := [RAMInstr.copy rN rX]) hrest rfl
      rw [List.length_singleton] at hc2
      obtain ⟨_, hB⟩ := detBT_param (spec := spec) (w := w) (M := M) (p := p)
        (o := o + (navCode π).length + 1) (len := 51) (t := 32 * (BitCodec.encode (v : Nat)).length + 40)
        (fun d => Fits w (v : Nat) ∧ WrPre w lenR acc (BitCodec.encode (v : Nat)).length d ∧ d.data.regs rN = v)
        (fun _ => ()) (fun _ d => Fits w (v : Nat) ∧ WrPre w lenR acc (BitCodec.encode (v : Nat)).length d ∧ d.data.regs rN = v)
        (WrPost w lenR acc (BitCodec.encode (v : Nat)))
        (fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode (v : Nat)).length)) (fun _ h => h) fun _ => by
          by_cases hfv : Fits w (v : Nat)
          · obtain ⟨g, hg⟩ := wrNat_detBT (spec := spec) (w := w) (M := M) (p := p) lenR v acc _ h13 hfv hc2
            exact ⟨g, hg.mono (fun _ h => h.2) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl⟩
          · exact detBT_vac_of (fun _ h => hfv h.1)
      exact nserS_copyN_detBT h13 π hnav hc1 hB fun _ hc' hX =>
        ⟨hc'.repr.2, wrPre_copy_rN_S h13 hc'.wrPre, by simp [exec, hX, hc'.repr.1]⟩
  | _, .fixed k, π, o, hb, H, R, v, acc, hW, hV, hc => by
      obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
      obtain ⟨hc1, hc2⟩ := blockAt_app (b₁ := [RAMInstr.copy rN rX]) hrest rfl
      rw [List.length_singleton] at hc2
      obtain ⟨gB, hB⟩ := wrFix_detBT (spec := spec) (w := w) (M := M) (p := p) lenR k v acc _ h13 hW hV hc2
      have hB' : DetBT (spec := spec) w M p (o + (navCode π).length + 1) 17
          (fun d => WrPre w lenR acc (fixBits k v).length d ∧ d.data.regs rN = v) gB
          (WrPost w lenR acc (fixBits k v)) (24 * k + 8)
          (fun c => c.data.regs rC + wordsFor w (acc.length + (fixBits k v).length)) := by simpa [fixBits_length] using hB
      exact nserS_copyN_detBT h13 π hnav hc1 hB' fun _ hc' hX =>
        ⟨wrPre_copy_rN_S h13 hc'.wrPre, by simp [exec, hX, hc'.repr.1]⟩
  | _, .bytes b, π, o, hb, H, R, v, acc, _, _, hc | _, .blob b _, π, o, hb, H, R, v, acc, _, _, hc =>
      serBase_detBT h13 b π o hb H R v acc hc
  | _, .prod A B, π, o, hb, H, R, v, acc, hW, hV, hc => by
      obtain ⟨hb1, hb2⟩ := blockAt_app hc (compileSerCode_length lenR A (π ++ [false]) o)
      obtain ⟨_, hA⟩ := compileSerCode_detBT h13 A (π ++ [false]) o hb H R v.1 acc hW.1 hV.1 hb1
      obtain ⟨_, hB⟩ := compileSerCode_detBT h13 B (π ++ [true]) (o + A.serLen (π ++ [false]))
        hb H R v.2 (acc ++ A.encode enc v.1) hW.2 hV.2 hb2
      exact serProd_detBT h13 A B π o hb H R v acc hA hB
  | _, .opt A, π, o, hb, H, R, v, acc, hW, hV, hc =>
      serOpt_detBT h13 A π o hb H R v acc hc fun a hv hb2 =>
        compileSerCode_detBT h13 A (π ++ [false]) _ hb H R a (acc ++ [true]) hW (by subst hv; exact hV) hb2
  | _, .sum A B, π, o, hb, H, R, v, acc, hW, hV, hc =>
      serSum_detBT h13 A B π o hb H R v acc hc
        (fun a hv hb2 => compileSerCode_detBT h13 A (π ++ [true]) _ hb H R a (acc ++ [false]) hW.1 (by subst hv; exact hV) hb2)
        (fun b hv hb2 => compileSerCode_detBT h13 B (π ++ [true]) _ hb H R b (acc ++ [true]) hW.2 (by subst hv; exact hV) hb2)
  | _, .list A, π, o, hb, H, R, l, acc, hW, hV, hc =>
      serList_detBT h13 A π o hb H R l acc hV hc fun elem o' R' acc' hElemV hbE =>
        compileSerCode_detBT h13 A [] o' hb H R' elem acc' hW hElemV hbE
  | _, .tagged T, π, o, hb, H, R, v, acc, hW, hV, hc => by
      obtain ⟨g, hg⟩ := compileTagSerCode_detBT h13 T 0 π o hb H R v acc hW.2 hV hc
      rw [Nat.zero_add] at hg; exact ⟨g, hg⟩

/-- Unified structural serializer soundness for `TagSchema`. -/
theorem compileTagSerCode_detBT (h13 : 13 ≤ lenR.val) :
    ∀ {t : Ty S} (T : TagSchema S t) (idx : Nat) (π : List Bool) (o hb H R : Nat) (v : t.denote) (acc : List Bool),
      T.WF w → T.Valid enc v → BlockAt p o (compileTagSerCode lenR T idx π o) →
      ∃ g, DetBT (spec := spec) w M p o (T.serLen idx π)
        (NSerPreS w enc lenR T.serStk hb H R t v π acc (BitCodec.encode (idx + T.idx v) ++ T.encodePay enc v).length) g
        (WrPostS w lenR T.serStk acc (BitCodec.encode (idx + T.idx v) ++ T.encodePay enc v)) (T.serTime enc idx π v)
        (fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode (idx + T.idx v) ++ T.encodePay enc v).length))
  | _, .one A, idx, π, o, hb, H, R, v, acc, hW, hV, hc => by
      set pre := (BitCodec.encode idx : List Bool)
      obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
      obtain ⟨_, h1⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o hb1
      obtain ⟨_, hA⟩ := compileSerCode_detBT h13 A π (o + 12 * pre.length) hb H R v (acc ++ pre) hW hV hb2
      obtain ⟨g, hg⟩ := serPrefix_detBT h13 (tA := _) (vA := v) (πA := π) le_rfl h1 hA (fun _ hc' => ⟨hc'.navIn, hc'.repr⟩)
      exact ⟨g, by simpa only [TagSchema.idx, TagSchema.encodePay, TagSchema.serLen, TagSchema.serStk,
        TagSchema.serTime, Nat.add_zero] using hg⟩
  | _, .cons A T, idx, π, o, hb, H, R, v, acc, hW, hV, hc =>
      serTagCons_detBT h13 A T idx π o hb H R v acc hc
        (fun a hv hb2 => compileSerCode_detBT h13 A (π ++ [true]) _ hb H R a (acc ++ BitCodec.encode idx) hW.1 (by subst hv; exact hV) hb2)
        (fun b hv hE => compileTagSerCode_detBT h13 T (idx + 1) (π ++ [true]) _ hb H R b acc hW.2 (by subst hv; exact hV) hE)

end

/-- Direct canonical `Touched.Basic.BlockTouched` theorem for `compileSerCode` across all 11 constructors. -/
theorem compileSerCode_blockTouched (h13 : 13 ≤ lenR.val) {t : Ty S} (s : WireSchema S t)
    (π : List Bool) (o hb H R : Nat) (v : t.denote) (acc : List Bool)
    (hW : s.WF w) (hV : s.Valid enc v) (hc : BlockAt p o (compileSerCode lenR s π o)) :
    BlockTouched (spec := spec) w M p o (s.serLen π)
      (NSerPreS w enc lenR s.serStk hb H R t v π acc (s.encode enc v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (s.encode enc v).length)) :=
  (compileSerCode_detBT (spec := spec) h13 s π o hb H R v acc hW hV hc).choose_spec.toBlockTouched

/-! ### 1.4 Zero-Stack `NSerIT` Serializer Contract -/

/-- Touched-aware zero-stack serializer node (bridges directly to `Touched.Native.NSerIT`). -/
structure NSerIT (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (lenR : Fin numRegs) (t : Ty S) (π : List Bool) where
  base : NSerI w enc lenR t π
  touched : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool), BlockAt p o (base.code o) →
    BlockExitsTouched (spec := spec) w M p o base.len
      (NSerPre w enc lenR hb H R t v π acc (base.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (base.bits v).length))

theorem NSerIT.blockTouched {t : Ty S} {π : List Bool} (S0 : NSerIT w enc lenR t π)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb H R : Nat) (v : t.denote) (acc : List Bool)
    (hc : BlockAt p o (S0.base.code o)) :
    BlockTouched (spec := spec) w M p o S0.base.len
      (NSerPre w enc lenR hb H R t v π acc (S0.base.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.base.bits v).length)) :=
  (S0.touched (spec := spec) M p o hb H R v acc hc).toBlockTouched

/-- Zero-stack specialization: produces `Native.SerI.NSerI` for `compileSerCode lenR s π`. -/
@[expose] def compileSer_toNSerI (h13 : 13 ≤ lenR.val) {t : Ty S} (s : WireSchema S t)
    (hW : s.WF w) (hNL : s.noList = true) (hV : ∀ v, s.Valid enc v) (π : List Bool) :
    NSerI w enc lenR t π where
  code := compileSerCode lenR s π
  len := s.serLen π
  code_length := compileSerCode_length lenR s π
  qfree := qfree_compileSerCode lenR s π
  bits := s.encode enc
  time := s.serTime enc π
  bits_le_time := s.encode_length_le_serTime enc π
  ok {ι spec _ _} M p o hb H R v acc hc := by
    have hstk := s.serStk_eq_zero_of_noList hNL
    obtain ⟨g, hg⟩ := compileSerCode_detBT (spec := spec) (w := w) (M := M) (p := p)
      (enc := enc) h13 s π o hb H R v acc hW (hV v) hc
    rw [hstk] at hg
    exact ⟨g, hg.toDetB.mono' (fun _ h => NSerPreS.ofNSerPre h) (fun _ _ _ hq => hq.toWrPost_zero) le_rfl⟩

/-- Zero-stack specialization: produces `NSerIT` (`NSerI` + canonical `BlockExitsTouched`). -/
@[expose] def compileSer_nserIT (h13 : 13 ≤ lenR.val) {t : Ty S} (s : WireSchema S t)
    (hW : s.WF w) (hNL : s.noList = true) (hV : ∀ v, s.Valid enc v) (π : List Bool) :
    NSerIT w enc lenR t π where
  base := compileSer_toNSerI h13 s hW hNL hV π
  touched {ι spec _ _} M p o hb H R v acc hc := by
    have hstk := s.serStk_eq_zero_of_noList hNL
    obtain ⟨_, hg⟩ := compileSerCode_detBT (spec := spec) (w := w) (M := M) (p := p)
      (enc := enc) h13 s π o hb H R v acc hW (hV v) hc
    rw [hstk] at hg
    exact (hg.mono (fun _ h => NSerPreS.ofNSerPre h) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl).toBlockExitsTouched

end SerSHelpers
end SerSound

end Computational.Proofs.WordRAM.Compile.CodecSchema.SerSound
