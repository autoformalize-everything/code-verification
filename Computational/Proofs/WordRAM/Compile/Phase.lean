/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Transducer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Common  -- proof-setup: allow-public-import

/-! # Phase prefix / suffix: from codec block specs to `PhaseOK` (untrusted). -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Phase

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot RAMInstr RAMBinOp Fits
  wordsFor wordBits unpackWords writeWords ramLoad packBits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction)
open RamLib.Run (obind obind_pure_some)
open RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Interface (numRegs regHp regFp Slots FrameRepr Repr FrameDiscipline EnvFitsW ValFitsW
  wireSpec AnsPred cellPtr triePathBelow tblWord BlobAt)
open Spec (FramePre compFitsW CompOK)
open Prims (exec execs SafeAll Safe straight_spec AgreeOn Repr_transfer Repr_update Repr_mono
  Repr_stable)
open Templates.Common (det_eq det_seq block_mono)
open PhaseSim (haltOut haltSnap)
open OracleComp OracleSpec

theorem wordsFor_mul {w : Nat} (hw : 0 < w) (n : Nat) : wordsFor w (n * w) = n := by
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
  rw [show n * w + w - 1 = n * w + (w - 1) by omega,
    Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ hw,
    Nat.div_eq_of_lt (by omega)]; rfl

theorem unpackWords_writeWords {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a : Nat) (ws : List Nat) :
    unpackWords w (writeWords mem a ws) a (ws.length * w) = ws.flatMap (wordBits w) := by
  unfold unpackWords; rw [wordsFor_mul hw]
  have hmap : (List.range ws.length).map (fun i => writeWords mem a ws (a + i)) = ws := by
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp only [List.getElem_map, List.getElem_range, writeWords]
    have hi : i < ws.length := by simpa using h1
    simp only [show a ≤ a + i ∧ a + i < a + ws.length from ⟨by omega, by omega⟩]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rw [← List.flatMap_map, hmap]
  apply List.take_of_length_le; rw [List.length_flatMap]; simp [wordBits, Nat.mul_comm]

section ReprFits

variable {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)

theorem Repr_valFitsW (hb hp : Nat) (mem : Nat → Nat) :
    ∀ (t : Ty S) (v : t.denote) (x : Nat), Repr w enc hb hp mem t v x → ValFitsW w enc t v
  | .base _, _, _, hr => hr.2.1
  | .unit, _, _, _ | .bool, _, _, _ | .opt _, none, _, _ => trivial
  | .nat, _, _, hr => hr.2
  | .opt t, some a, _, hr => Repr_valFitsW hb hp mem t a _ hr.2.2.2
  | .prod t u, v, _, hr =>
      ⟨Repr_valFitsW hb hp mem t v.1 _ hr.2.2.2.1, Repr_valFitsW hb hp mem u v.2 _ hr.2.2.2.2⟩
  | .sum t _, .inl a, _, hr => Repr_valFitsW hb hp mem t a _ hr.2.2.2.2
  | .sum _ u, .inr b, _, hr => Repr_valFitsW hb hp mem u b _ hr.2.2.2.2
  | .list t, l, _, hr => by
      obtain ⟨-, -, -, -, h4, h5⟩ := hr
      refine ⟨h4, fun y hy => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact Repr_valFitsW hb hp mem t _ _ (h5 k hk).2.2
  | .tbl t, m, _, hr => fun i hi => Repr_valFitsW hb hp mem t (m i) _ (hr.2.2.2 i hi).2

end ReprFits

section Choose

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}
  {w : Nat} {M : RAMMacros} {p : RAMProgram r}

theorem blockSpec_choose {V : Type} {o len t : Nat} {Pre : V → RAMCfg r → Prop}
    {Post : V → RAMCfg r → RAMCfg r → Prop}
    (h : ∀ v, ∃ g : RAMCfg r → RAMCfg r,
      BlockSpec (spec := spec) w M p o len (Pre v) (Post v) t (fun c => pure (some (g c)))) :
    ∃ g : RAMCfg r → RAMCfg r,
      BlockSpec (spec := spec) w M p o len (fun c => ∃ v, Pre v c)
        (fun c c' => ∀ v, Pre v c → Post v c c') t (fun c => pure (some (g c))) := by
  classical
  choose G hG using h
  let g : RAMCfg r → RAMCfg r := fun c => if hc : ∃ v, c.pc = o ∧ Pre v c then G hc.choose c else c
  have hagree : ∀ v v' c, c.pc = o → Pre v c → Pre v' c → G v c = G v' c := fun v v' c hpc hv hv' => by
    simpa using ((hG v).run c ⟨hpc, hv⟩ (c.time + t) le_rfl).symm.trans
      ((hG v').run c ⟨hpc, hv'⟩ (c.time + t) le_rfl)
  have hg : ∀ v c, c.pc = o → Pre v c → g c = G v c := fun v c hpc hv => by
    have hc : ∃ v, c.pc = o ∧ Pre v c := ⟨v, hpc, hv⟩
    simp only [g, hc, ↓reduceDIte]; exact hagree _ _ c hc.choose_spec.1 hc.choose_spec.2 hv
  refine ⟨g, fun c ⟨hpc, v, hv⟩ T hT => by rw [hg v c hpc hv]; exact (hG v).run c ⟨hpc, hv⟩ T hT,
    fun c ⟨hpc, v, hv⟩ c' hc' => ?_⟩
  rw [hg v c hpc hv] at hc'
  obtain ⟨⟨h1, -⟩, h3⟩ := (hG v).post c ⟨hpc, hv⟩ c' hc'
  refine ⟨⟨h1, fun v' hv' => ?_⟩, h3⟩
  rw [hagree v v' c hpc hv hv'] at hc'; exact ((hG v').post c ⟨hpc, hv'⟩ c' hc').1.2

end Choose

@[expose] def regX : Fin numRegs := ⟨3, by decide⟩
@[expose] def regC : Fin numRegs := ⟨4, by decide⟩
@[expose] def regT : Fin numRegs := ⟨5, by decide⟩
@[expose] def regOut : Fin numRegs := ⟨13, by decide⟩
@[expose] def regLen : Fin numRegs := ⟨14, by decide⟩
@[expose] def regSt : Fin numRegs := ⟨15, by decide⟩

section Ser

variable {S : Sig} {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

@[expose] def SerPre (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (HB Hmax tS : Nat)
    (t : Ty S) (v : t.denote) (c : RAMCfg numRegs) : Prop :=
  Repr w enc HB (c.data.regs regHp) c.data.mem t v (c.data.regs regX) ∧
  c.data.regs regC = c.data.regs regHp ∧ HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hmax ∧
  Fits w (Hmax + tS)

@[expose] def SerPost (w : Nat) (tS : Nat) {t : Ty S} (Out : List Bool → t.denote → Prop)
    (v : t.denote) (c c' : RAMCfg numRegs) : Prop :=
  ∃ ws : List Nat, Out (ws.flatMap (wordBits w)) v ∧ ws.length ≤ tS ∧
    c'.data.mem = writeWords c.data.mem (c.data.regs regC) ws ∧
    c'.data.regs regC = c.data.regs regC + ws.length ∧
    c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs regFp = c.data.regs regFp ∧
    c'.data.regs regOut = c.data.regs regOut ∧ c'.data.regs regSt = c.data.regs regSt

@[expose] def SerOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len : Nat) (HB Hmax tS : Nat) (t : Ty S)
    (Out : List Bool → t.denote → Prop) : Prop :=
  ∃ tS' hw : Nat, tS' + hw ≤ tS ∧
    ∀ v : t.denote, ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o len (SerPre w enc HB Hmax tS t v) (SerPost w hw Out v) tS'
        (fun c => pure (some (g c)))

@[expose] def serPreCode : List (RAMInstr numRegs) := [.copy regOut regHp, .copy regC regHp]

@[expose] def serPostCode (w : Nat) : List (RAMInstr numRegs) :=
  [.bin .sub regLen regC regOut, .const regT w, .bin .mul regLen regLen regT]

theorem serPreCode_exec (c : RAMCfg numRegs) :
    (execs serPreCode c).data.regs regOut = c.data.regs regHp ∧
    (execs serPreCode c).data.regs regC = c.data.regs regHp ∧
    (execs serPreCode c).data.regs regHp = c.data.regs regHp ∧
    (execs serPreCode c).data.regs regFp = c.data.regs regFp ∧
    (execs serPreCode c).data.regs regSt = c.data.regs regSt ∧
    (execs serPreCode c).data.regs regX = c.data.regs regX ∧
    (execs serPreCode c).data.mem = c.data.mem := by
  simp [serPreCode, exec, MainSecurity.RAMData.set, Function.update, regOut, regC, regHp, regFp,
    regSt, regX]

theorem serPreCode_safe (w : Nat) (c : RAMCfg numRegs) : SafeAll w serPreCode c := by
  simp [serPreCode, SafeAll, Safe]

theorem serPostCode_exec (w : Nat) (c : RAMCfg numRegs) :
    (execs (serPostCode w) c).data.regs regLen = (c.data.regs regC - c.data.regs regOut) * w ∧
    (execs (serPostCode w) c).data.regs regOut = c.data.regs regOut ∧
    (execs (serPostCode w) c).data.regs regHp = c.data.regs regHp ∧
    (execs (serPostCode w) c).data.regs regFp = c.data.regs regFp ∧
    (execs (serPostCode w) c).data.regs regSt = c.data.regs regSt ∧
    (execs (serPostCode w) c).data.mem = c.data.mem := by
  simp [serPostCode, exec, MainSecurity.RAMData.set, Function.update, RAMBinOp.eval, regOut, regC,
    regHp, regFp, regSt, regLen, regT]

theorem serPostCode_safe (w : Nat) (c : RAMCfg numRegs)
    (h1 : Fits w (c.data.regs regC - c.data.regs regOut)) (h2 : Fits w w)
    (h3 : Fits w ((c.data.regs regC - c.data.regs regOut) * w)) : SafeAll w (serPostCode w) c := by
  simp only [serPostCode, SafeAll, Safe, exec, MainSecurity.RAMData.set, RAMBinOp.eval]
  exact ⟨h1, h2, by simpa [Function.update, regOut, regC, regLen, regT] using h3, trivial⟩

@[expose] def SerHaltPre (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (HB Hmax tS : Nat)
    (t : Ty S) (v : t.denote) (c : RAMCfg numRegs) : Prop :=
  Repr w enc HB (c.data.regs regHp) c.data.mem t v (c.data.regs regX) ∧
  HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hmax ∧ Fits w (Hmax + tS) ∧ Fits w (tS * w)

@[expose] def SerHaltPost (w tS : Nat) {t : Ty S} (Out : List Bool → t.denote → Prop)
    (v : t.denote) (c c' : RAMCfg numRegs) : Prop :=
  Out (haltOut w regOut regLen c') v ∧
  Fits w (c'.data.regs regOut + wordsFor w (c'.data.regs regLen)) ∧
  c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs regFp = c.data.regs regFp ∧
  c'.data.regs regSt = c.data.regs regSt ∧
  (∀ a, a < c.data.regs regHp → c'.data.mem a = c.data.mem a) ∧
  wordsFor w (c'.data.regs regLen) ≤ tS

theorem serHalt_spec (w : Nat) (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (p : RAMProgram numRegs) (o lS HB Hmax tS : Nat)
    (t : Ty S) (Out : List Bool → t.denote → Prop) (hpre : BlockAt p o serPreCode)
    (hser : SerOK (spec := spec) w M enc p (o + 2) lS HB Hmax tS t Out)
    (hpost : BlockAt p (o + (2 + lS)) (serPostCode w)) :
    ∃ (tSH hw' : Nat) (g : RAMCfg numRegs → RAMCfg numRegs),
      tSH + hw' ≤ tS + 5 ∧
      BlockSpec (spec := spec) w M p o (2 + lS + 3) (fun c => ∃ v, SerHaltPre w enc HB Hmax tS t v c)
        (fun c c' => ∀ v, SerHaltPre w enc HB Hmax tS t v c → SerHaltPost w hw' Out v c c') tSH
        (fun c => pure (some (g c))) := by
  have hw2 : Fits w w := Nat.lt_two_pow_self
  obtain ⟨tS', hw', hsum, hser⟩ := hser
  obtain ⟨g, hg⟩ : ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (2 + lS + 3) (fun c => ∃ v, SerHaltPre w enc HB Hmax tS t v c)
        (fun c c' => ∀ v, SerHaltPre w enc HB Hmax tS t v c → SerHaltPost w hw' Out v c c') (tS' + 5)
        (fun c => pure (some (g c))) := by
    refine blockSpec_choose fun v => ?_
    obtain ⟨gS, hS⟩ := hser v
    have h1' : BlockSpec (spec := spec) w M p o 2 (SerHaltPre w enc HB Hmax tS t v)
        (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) :=
      block_mono (straight_spec (spec := spec) w M p serPreCode o hpre)
        (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
    have h12 := det_seq h1' hS (by
      rintro c - ⟨hr, hb, hH, hF, -⟩ - -
      obtain ⟨e1, e2, e3, -, -, e6, e7⟩ := serPreCode_exec c
      exact ⟨by rw [e3, e6, e7]; exact hr, by rw [e2, e3], by rw [e3]; exact hb,
        by rw [e3]; exact hH, hF⟩)
    have h123 := det_seq h12 (straight_spec (spec := spec) w M p (serPostCode w) (o + (2 + lS)) hpost) (by
      rintro c - ⟨-, -, -, hF, hF2⟩ - ⟨-, -, ws, -, hl, -, hC, -, -, hO, -⟩
      obtain ⟨e1, e2, -⟩ := serPreCode_exec c
      have hd : (gS (execs serPreCode c)).data.regs regC -
          (gS (execs serPreCode c)).data.regs regOut = ws.length := by rw [hC, hO, e1, e2]; omega
      refine serPostCode_safe w _ (by rw [hd]; simp only [Fits] at hF ⊢; omega) hw2 ?_
      rw [hd]; simp only [Fits] at hF2 ⊢; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hF2)
    refine ⟨_, block_mono h123 (fun _ _ h => h) ?_ (by simp [serPostCode]; omega)⟩
    rintro c c'' - ⟨-, -, hH, hF, -⟩ - ⟨⟨-, -, ws, hOut, hl, hm, hC, hHp, hFp, hO, hSt⟩, rfl, -⟩
    obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := serPreCode_exec c
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := serPostCode_exec w (gS (execs serPreCode c))
    have hd : (gS (execs serPreCode c)).data.regs regC -
        (gS (execs serPreCode c)).data.regs regOut = ws.length := by rw [hC, hO, e1, e2]; omega
    rw [hd] at f1
    refine ⟨by simp only [haltOut]; rw [f1, f2, f6, hm, hO, e1, e2, unpackWords_writeWords hw]; exact hOut,
      by rw [f1, f2, hO, e1, wordsFor_mul hw]; simp only [Fits] at hF ⊢; omega,
      by rw [f3, hHp, e3], by rw [f4, hFp, e4], by rw [f5, hSt, e5],
      fun a ha => by rw [f6, hm, e2, e7]; simp only [writeWords]; split_ifs; omega; rfl,
      by rw [f1, wordsFor_mul hw]; exact hl⟩
  exact ⟨tS' + 5, hw', g, by omega, hg⟩

end Ser

section Des

variable {S : Sig} {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

@[expose] def DesPre (w HB tD : Nat) (bs : List Bool) (c : RAMCfg numRegs) : Prop :=
  (∀ i, i < (packBits w bs).length + 1 → c.data.mem i = (bs.length :: packBits w bs).getD i 0) ∧
  (packBits w bs).length + 1 ≤ HB ∧ 0 < HB ∧ HB ≤ c.data.regs regHp ∧
  Fits w (c.data.regs regHp + tD)

@[expose] def DesPost (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (HB tD : Nat) (t : Ty S)
    (v : t.denote) (c c' : RAMCfg numRegs) : Prop :=
  Repr w enc HB (c'.data.regs regHp) c'.data.mem t v (c'.data.regs regX) ∧
  c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + tD ∧
  (∀ a, a < c.data.regs regHp → c'.data.mem a = c.data.mem a) ∧
  c'.data.regs regSt = c.data.regs regSt

@[expose] def DesOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len : Nat) (HB tD : Nat) (t : Ty S)
    (In : List Bool → t.denote → Prop) : Prop :=
  ∀ bs v, In bs v → ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len (DesPre w HB tD bs) (DesPost w enc HB tD t v) tD
      (fun c => pure (some (g c)))

@[expose] def stStoreCode (FB : Nat) : List (RAMInstr numRegs) :=
  [.const regFp FB, .store regFp regSt, .const regT 1, .bin .add regT regFp regT, .store regT regX]

theorem stStoreCode_exec (FB : Nat) (c : RAMCfg numRegs) :
    (execs (stStoreCode FB) c).data.regs regFp = FB ∧
    (execs (stStoreCode FB) c).data.regs regHp = c.data.regs regHp ∧
    (execs (stStoreCode FB) c).data.regs regSt = c.data.regs regSt ∧
    (execs (stStoreCode FB) c).data.mem =
      Function.update (Function.update c.data.mem FB (c.data.regs regSt)) (FB + 1)
        (c.data.regs regX) := by
  simp [stStoreCode, exec, MainSecurity.RAMData.set, Function.update, RAMBinOp.eval, regFp, regHp,
    regSt, regX, regT]

theorem stStoreCode_safe (w FB : Nat) (c : RAMCfg numRegs) (h : Fits w (FB + 1)) :
    SafeAll w (stStoreCode FB) c := by
  have h0 : Fits w FB := lt_of_le_of_lt (Nat.le_succ _) h
  have h1 : Fits w 1 := lt_of_le_of_lt (by omega) h
  simp only [stStoreCode, SafeAll, Safe, exec, MainSecurity.RAMData.set, RAMBinOp.eval]
  exact ⟨h0, trivial, h1, by simpa [Function.update, regFp, regT] using h, trivial, trivial⟩

theorem det_post {r : Nat} {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o len t : Nat}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    (h : BlockSpec (spec := spec) w M p o len Pre Post t (fun c => pure (some (g c))))
    {c : RAMCfg r} (hpc : c.pc = o) (hc : Pre c) : (g c).pc = o + len ∧ Post c (g c) :=
  (h.post c ⟨hpc, hc⟩ (g c) (by simp)).1

theorem desStore_spec (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o lD FB HB tD : Nat) (t : Ty S) (bs : List Bool) (v : t.denote)
    {gD : RAMCfg numRegs → RAMCfg numRegs}
    (hD : BlockSpec (spec := spec) w M p o lD (DesPre w HB tD bs) (DesPost w enc HB tD t v) tD
      (fun c => pure (some (gD c))))
    (hst : BlockAt p (o + lD) (stStoreCode FB)) (hfit : Fits w (FB + 1)) :
    BlockSpec (spec := spec) w M p o (lD + 5) (DesPre w HB tD bs)
      (fun c c' => DesPost w enc HB tD t v c (gD c) ∧ c' = execs (stStoreCode FB) (gD c))
      (tD + 5) (fun c => pure (some (execs (stStoreCode FB) (gD c)))) :=
  block_mono (det_seq hD (straight_spec (spec := spec) w M p (stStoreCode FB) (o + lD) hst)
    (fun c _ _ _ _ => stStoreCode_safe w FB (gD c) hfit))
    (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl

theorem desStore_facts (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (FB HB tD : Nat)
    (t : Ty S) (v : t.denote) (c : RAMCfg numRegs) {cD : RAMCfg numRegs}
    (hpost : DesPost w enc HB tD t v c cD) (hFB : FB + 2 ≤ HB) :
    let c' := execs (stStoreCode FB) cD
    c'.data.regs regFp = FB ∧ c'.data.regs regHp = cD.data.regs regHp ∧
    c.data.regs regHp ≤ cD.data.regs regHp ∧ cD.data.regs regHp ≤ c.data.regs regHp + tD ∧
    c'.data.regs regSt = c.data.regs regSt ∧ c'.data.mem FB = c.data.regs regSt ∧
    Repr w enc HB (cD.data.regs regHp) c'.data.mem t v (c'.data.mem (FB + 1)) ∧
    (∀ a, a < c.data.regs regHp → a ≠ FB → a ≠ FB + 1 → c'.data.mem a = c.data.mem a) := by
  intro c'
  obtain ⟨hr, h1, h2, hm, hst⟩ := hpost
  obtain ⟨e1, e2, e3, e4⟩ := stStoreCode_exec FB cD
  refine ⟨e1, e2, h1, h2, e3.trans hst, by simp only [c', e4, Function.update]; simp [hst], ?_,
    fun a ha h1 h2 => by simp only [c', e4, Function.update_of_ne h2, Function.update_of_ne h1]; exact hm a ha⟩
  simp only [c', e4, Function.update_self]
  exact Repr_update w enc (Or.inl (by omega)) t v _ (Repr_update w enc (Or.inl (by omega)) t v _ hr)

end Des

section Layout

variable {S : Sig}

@[expose] def InvN (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (HB Δ qFuel : Nat) (σ : Ty S)
    (n : Nat) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  HB ≤ snap.data.regs regHp ∧ snap.data.regs regHp ≤ HB + (qFuel - n + 1) * Δ ∧
  Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt)

@[expose] def Hmax (HB Δ qFuel : Nat) : Nat := HB + (qFuel + 2) * Δ

@[expose] def WidthOK (w HB Δ qFuel tS : Nat) : Prop :=
  0 < w ∧ Fits w (Hmax HB Δ qFuel + tS) ∧ Fits w (tS * w)

@[expose] def LayoutOK (FB HB dst room : Nat) : Prop := 1 < dst ∧ 0 < HB ∧ FB + dst + room ≤ HB

@[expose] def InOK (w HB : Nat) (bs : List Bool) : Prop :=
  Fits w bs.length ∧ (packBits w bs).length + 1 ≤ HB

theorem fits_mono {w a b : Nat} (h : a ≤ b) (hb : Fits w b) : Fits w a := lt_of_le_of_lt h hb

@[expose] def loadCfg (w : Nat) (snap : RAMSnapshot numRegs) (bs : List Bool) : RAMCfg numRegs :=
  RAMCfg.mk 0 ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩ 0 0
    (snap.touched ∪ Finset.range ((packBits w bs).length + 1))

theorem ramLoad_eq (w HB : Nat) (snap : RAMSnapshot numRegs) (bs : List Bool) (hin : InOK w HB bs)
    (hHB : Fits w HB) : ramLoad w snap bs = some (loadCfg w snap bs) := by
  unfold ramLoad loadCfg; simp only
  have hc : Fits w bs.length ∧ Fits w ((packBits w bs).length + 1) := ⟨hin.1, fits_mono hin.2 hHB⟩
  split_ifs; rfl

theorem writeWords_input_ge (mem : Nat → Nat) (bs : List Bool) (w a : Nat)
    (ha : (packBits w bs).length + 1 ≤ a) :
    writeWords mem 0 (bs.length :: packBits w bs) a = mem a := by
  simp only [writeWords, List.length_cons]; split_ifs; omega; rfl

theorem writeWords_input_lt (mem : Nat → Nat) (bs : List Bool) (w i : Nat)
    (hi : i < (packBits w bs).length + 1) :
    writeWords mem 0 (bs.length :: packBits w bs) i = (bs.length :: packBits w bs).getD i 0 := by
  simp only [writeWords, List.length_cons]; split_ifs; simp; omega

end Layout

@[expose] def pairLoadCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const regC dst, .bin .add regC regFp regC, .load regC regC, .load regX regC,
    .const regT 1, .bin .add regC regC regT, .load regSt regC]

theorem pairLoadCode_exec (dst : Nat) (c : RAMCfg numRegs) :
    let x := c.data.mem (c.data.regs regFp + dst)
    (execs (pairLoadCode dst) c).data.regs regX = c.data.mem x ∧
    (execs (pairLoadCode dst) c).data.regs regSt = c.data.mem (x + 1) ∧
    (execs (pairLoadCode dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (pairLoadCode dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (pairLoadCode dst) c).data.mem = c.data.mem := by
  simp [pairLoadCode, exec, MainSecurity.RAMData.set, Function.update, RAMBinOp.eval, regFp, regHp,
    regSt, regX, regT, regC]

theorem pairLoadCode_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w dst)
    (h2 : Fits w (c.data.regs regFp + dst))
    (h3 : Fits w (c.data.mem (c.data.regs regFp + dst) + 1)) : SafeAll w (pairLoadCode dst) c := by
  have h1' : Fits w 1 := fits_mono (by omega) h3
  simp only [pairLoadCode, SafeAll, Safe, exec, MainSecurity.RAMData.set, RAMBinOp.eval]
  exact ⟨h1, by simpa [Function.update, regFp, regC] using h2, trivial, trivial, h1',
    by simpa [Function.update, regFp, regC, regT, regX] using h3, trivial, trivial⟩

@[expose] def finLoadCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const regC dst, .bin .add regC regFp regC, .load regX regC]

theorem finLoadCode_exec (dst : Nat) (c : RAMCfg numRegs) :
    (execs (finLoadCode dst) c).data.regs regX = c.data.mem (c.data.regs regFp + dst) ∧
    (execs (finLoadCode dst) c).data.regs regSt = c.data.regs regSt ∧
    (execs (finLoadCode dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (finLoadCode dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (finLoadCode dst) c).data.mem = c.data.mem := by
  simp [finLoadCode, exec, MainSecurity.RAMData.set, Function.update, RAMBinOp.eval, regFp, regHp,
    regSt, regX, regC]

theorem finLoadCode_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w dst)
    (h2 : Fits w (c.data.regs regFp + dst)) : SafeAll w (finLoadCode dst) c := by
  simp only [finLoadCode, SafeAll, Safe, exec, MainSecurity.RAMData.set, RAMBinOp.eval]
  exact ⟨h1, by simpa [Function.update, regFp, regC] using h2, trivial, trivial⟩

end Computational.Proofs.WordRAM.Compile.Phase
