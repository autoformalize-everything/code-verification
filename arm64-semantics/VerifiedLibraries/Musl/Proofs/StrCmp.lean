/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.StrCmp
public import VerifiedLibraries.Musl.Proofs.StrCmpAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
import ProofLib.ABI.FrameAuto
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Generated.StrcmpV4
import VerifiedLibraries.Musl.Generated.StrncmpV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# ProofLib V4 Shallow String-Comparison Proofs (`VerifiedLibraries.Musl.Proofs.StrCmp`)

Canonical zero-relocation `ProofLib.V4.Shallow` (`Origins` + `RegionLiftTerm`) proofs for stock
Zig 0.17.1 / musl `strcmp` and `strncmp` (`stackNeed = 16`, `0` relocations) backed by out-of-source
generated `NoTpidr` V4 certificates (`Generated/{StrcmpV4,StrncmpV4}`):
1. `strcmp` (`strcmpPaddedSpec`, `strcmpSpec`, `strcmpSameBufSpec`, `strcmpSelfSpec`)
2. `strncmp` (`strncmpPaddedSpec`, `strncmpSpec`, `strncmpBufSpec`, `strncmpSameBufSpec`,
   `strncmpBufSameBufSpec`, `strncmpSelfSpec`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Proofs
open VerifiedLibraries.Musl.Generated.StrcmpV4 VerifiedLibraries.Musl.Generated.StrncmpV4

/-! ## 1. Shared Shallow-Origin, Pointer-Agreement & Bitvector Helpers -/

local macro "v4_br" : tactic =>
  `(tactic| (rw [← arm64_logic_entails]; refine ProofLib.V4.Tactics.wpTerm_br_erased ?_;
             rw [arm64_logic_entails];
             simp only [ProofLib.V4.L2.Fact.resolveAlias_nil,
               ProofLib.V4.envGetList, ProofLib.V4.envGet, List.reverse, List.reverseAux,
               List.map, List.getD_cons_zero, List.getD_cons_succ]))

local macro "v4_step_all" : tactic =>
  `(tactic| (repeat (first
    | wp_erased_steps
    | v4_br
    | (rw [← arm64_logic_entails]; refine ProofLib.V4.Tactics.wpTerm_ret_erased ?_;
       rw [arm64_logic_entails];
       simp only [ProofLib.V4.L2.Fact.resolveAlias_nil, ProofLib.V4.L2.cmpPredInvert,
         ProofLib.V4.W.bits, ProofLib.V4.envGetList, ProofLib.V4.envGet, ProofLib.V4.Val.ty,
         ProofLib.V4.Val.asBool, ProofLib.V4.Val.asInt, ProofLib.V4.evalCorePureOp,
         ProofLib.V4.evalCmpPred, ProofLib.V4.argAt, List.reverse, List.reverseAux, List.map,
         List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte, beq_self_eq_true, ↓reduceIte]))))

local macro "v4_condBr" : tactic =>
  `(tactic| (rw [← arm64_logic_entails]; refine ProofLib.V4.Tactics.wpTerm_condBr_erased ?_;
             rw [arm64_logic_entails];
             simp only [ProofLib.V4.L2.Fact.resolveAlias_nil,
               ProofLib.V4.envGetList, ProofLib.V4.envGet, ProofLib.V4.Val.asBool,
               ProofLib.V4.L2.cmpPredInvert, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred,
               ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.reverse, List.reverseAux, List.map,
               List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte]))

private theorem ret_unit_world {w : WorldState Unit} {st : MemState} {F Q : SepProp}
    (hwm : w.mem = st) (h : interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ⊢ Q) :
    (interpWorld (L := arm64V4Arch.logic)
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢ Q := by
  refine Entails.trans (sepConj_elim_left _ F) ?_
  rw [show interpWorld (L := arm64V4Arch.logic)
        (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w =
        interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem from
      interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep) w, hwm]
  exact h

private theorem ret_val_world {w : WorldState Unit} {st : MemState} {F : SepProp}
    {post : List Val → SepProp} {a b : BitVec 64}
    (hwm : w.mem = st)
    (h : interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ⊢ post [.int .w64 b])
    (hab : a = b) :
    (interpWorld (L := arm64V4Arch.logic)
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢ post [.int .w64 a] := by
  rw [hab]; exact ret_unit_world hwm h

private theorem wpOps_load_byte_world {S : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {spec : ShallowState S SepProp} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {w : WorldState S} {st : MemState} {oid off : Nat} {o : Origin}
    {F : SepProp}
    (hwm : w.mem = st) (hws : st.WellSized)
    (ho : st.origins[oid]? = some (some o)) (hnw : o.ext.NoWrap) (hlt : off < o.ext.len)
    (hAddr : (envGet env addrVar).as64 = o.ext.base + BitVec.ofNat 64 off)
    (hCont : (interpWorld spec w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w8 ((st.bytes oid)[off]'(by rw [hws oid o ho]; exact hlt)) :: env) k) :
    (interpWorld spec w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  refine wpOps_load_world_erased (s := ⟨oid, off, 1⟩)
    (by rw [hwm]; exact ho) (by rw [hwm, hAddr]; exact ⟨rfl, o, ho, hnw, Nat.succ_le_of_lt hlt, rfl⟩)
    (by rw [hwm]; exact hws) ?_
  have hblt : off < (st.bytes oid).length := by rw [hws oid o ho]; exact hlt
  rw [show w.mem.readSlice ⟨oid, off, 1⟩ = [(st.bytes oid)[off]'hblt] by
        rw [hwm]; exact readSlice_one_eq_singleton hblt,
      val_decodeLE_w8]
  exact hCont

private theorem readSlice_len {st : MemState} {oid off len : Nat}
    (hbnd : off + len ≤ (st.bytes oid).length) :
    (st.readSlice ⟨oid, off, len⟩).length = len := by
  unfold MemState.readSlice; simp only [List.length_take, List.length_drop]; omega

private theorem readSlice_getElem {st : MemState} {oid off len idx : Nat}
    (hidx : idx < len) (hbnd : off + len ≤ (st.bytes oid).length) :
    (st.readSlice ⟨oid, off, len⟩)[idx]'(by rw [readSlice_len hbnd]; exact hidx) =
      (st.bytes oid)[off + idx]'(by omega) := by
  simp [MemState.readSlice]

private theorem ptsTo_agree_prefix_if_eq {p1 p2 : BitVec 64} {dq1 dq2 : Dfrac}
    {bs1 bs2 : List (BitVec 8)}
    (h1 : bs1.length ≤ 2 ^ 64) (h2 : bs2.length ≤ 2 ^ 64) :
    (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
      ⌜p1 = p2 → bs1.take (min bs1.length bs2.length) = bs2.take (min bs1.length bs2.length)⌝ ∗
        (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) := by
  by_cases hp : p1 = p2
  · subst hp
    refine assert_pure_left ?_
    let k := min bs1.length bs2.length
    have hsp1 : ptsTo p1 dq1 bs1 =
        (ptsTo p1 dq1 (bs1.take k) ∗ ptsTo (p1 + BitVec.ofNat 64 (bs1.take k).length) dq1 (bs1.drop k)) := by
      conv => lhs; rw [← List.take_append_drop k bs1]
      exact ptsTo_append (by simp; omega)
    have hsp2 : ptsTo p1 dq2 bs2 =
        (ptsTo p1 dq2 (bs2.take k) ∗ ptsTo (p1 + BitVec.ofNat 64 (bs2.take k).length) dq2 (bs2.drop k)) := by
      conv => lhs; rw [← List.take_append_drop k bs2]
      exact ptsTo_append (by simp; omega)
    rw [hsp1, hsp2]
    have hlen : (bs1.take k).length = (bs2.take k).length := by simp [k]
    refine Entails.trans (Q := (ptsTo p1 dq1 (bs1.take k) ∗ ptsTo p1 dq2 (bs2.take k)) ∗
        (ptsTo (p1 + BitVec.ofNat 64 (bs1.take k).length) dq1 (bs1.drop k) ∗
         ptsTo (p1 + BitVec.ofNat 64 (bs2.take k).length) dq2 (bs2.drop k))) (by sep_perm) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact Entails.trans (ptsTo_agree hlen) (pure_elim fun h => pure_intro fun _ => h)
  · exact pure_sepConj_intro_left (fun h => absurd h hp) (Entails.refl _)

private theorem trunc32_zext64_bv8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.isLt
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]

private theorem zext32_bv8_eq_zero_iff (b : BitVec 8) :
    (b.zeroExtend 32 == 0#32) = (b == 0#8) := by
  by_cases h : b = 0#8
  · subst h; decide
  · have h32 : b.zeroExtend 32 ≠ 0#32 := fun heq => h ((zext32_eq_iff b 0#8).mp heq)
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h32]

private theorem ult_zext32_bv8 (a b : BitVec 8) :
    BitVec.ult (a.zeroExtend 32) (b.zeroExtend 32) = decide (a.toNat < b.toNat) := by
  have ha : a.toNat < 256 := a.isLt
  have hb : b.toNat < 256 := b.isLt
  simp [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]

private theorem bv64_ne_zero_of_pos_lt {k : Nat} (hpos : 1 ≤ k) (hlt : k < 2 ^ 64) :
    (BitVec.ofNat 64 k == 0#64) = false := by
  refine beq_eq_false_iff_ne.mpr fun h => ?_
  have ht := congrArg BitVec.toNat h
  simp [Nat.mod_eq_of_lt hlt] at ht
  omega

private theorem bv64_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_ofNat_one_add (base : BitVec 64) (a k : Nat) :
    base + BitVec.ofNat 64 a + 1#64 + BitVec.ofNat 64 k =
      base + BitVec.ofNat 64 (a + (k + 1)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2; omega

private theorem bv64_ofNat_add_one (k : Nat) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  rw [← BitVec.ofNat_add]

private theorem bv64_ule_ofNat_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ule (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp [BitVec.ule, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem off_eq_of_base_add_eq {base : BitVec 64} {off1 off2 len : Nat}
    (h1 : off1 < len) (h2 : off2 < len) (hbnd : base.toNat + len ≤ 2 ^ 64)
    (heq : base + BitVec.ofNat 64 off1 = base + BitVec.ofNat 64 off2) :
    off1 = off2 := by
  have hbv : BitVec.ofNat 64 off1 = BitVec.ofNat 64 off2 := by
    have := congrArg (fun x => x - base) heq
    simpa [BitVec.add_comm] using this
  have htn := congrArg BitVec.toNat hbv
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off2 < 2 ^ 64)] at htn
  exact htn

private theorem take_extract_succ (buf : List (BitVec 8)) (off n : Nat) :
    (buf.extract off (off + (n + 1))).take n = buf.extract off (off + n) := by
  rw [extract_add_eq_readSlice, extract_add_eq_readSlice]
  unfold readSlice
  rw [List.take_take, Nat.min_eq_left (Nat.le_succ n)]

private theorem readSlice_nulTerm_prefix (s t : List (BitVec 8)) :
    (s ++ 0#8 :: t).take (s.length + 1) = s ++ [0#8] := by
  rw [List.take_append]
  simp [List.take_of_length_le]

private theorem nulTerm_idx_lt_of_ne_zero {s : List (BitVec 8)} {k : Nat}
    (hlt : k < (s ++ [0#8]).length) (hnz : (s ++ [0#8])[k]'hlt ≠ 0#8) : k < s.length := by
  have hle : k ≤ s.length := by simp at hlt; omega
  rcases Nat.lt_or_eq_of_le hle with h | rfl
  · exact h
  · exfalso; apply hnz
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp

private theorem matches_strcmpAtomOf (id : AtomId) :
    matchesNoRelocAtom strcmpCanonAtom (strcmpAtomOf id) = true := by
  simp [matchesNoRelocAtom, strcmpCanonAtom, strcmpAtomOf]

private theorem matches_strncmpAtomOf (id : AtomId) :
    matchesNoRelocAtom strncmpCanonAtom (strncmpAtomOf id) = true := by
  simp [matchesNoRelocAtom, strncmpCanonAtom, strncmpAtomOf]

/-! ## 2. `strcmp` (`stackNeed = 16`, `28` insns) -/

public section

/-- Disjoint/possibly-aliased `strcmp(p1, p2)` contract over NUL-terminated buffers with
    arbitrary trailing bytes `t1`, `t2` (`stackNeed := 16`, arbitrary fractions `dq1`, `dq2`). -/
@[expose] def strcmpPaddedSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      p1.toNat + (s1 ++ 0#8 :: t1).length ≤ 2 ^ 64 ∧
      p2.toNat + (s2 ++ 0#8 :: t2).length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ 0#8 :: t1) ∗ ptsTo p2 dq2 (s2 ++ 0#8 :: t2)
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrcmpVal s1 s2).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ 0#8 :: t1) ∗ ptsTo p2 dq2 (s2 ++ 0#8 :: t2)

#derive_abi_frames strcmpPaddedSpec

/-- Disjoint/possibly-aliased `strcmp(p1, p2)` contract over exact NUL-terminated C strings. -/
@[expose] def strcmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      p1.toNat + (s1 ++ [0#8]).length ≤ 2 ^ 64 ∧
      p2.toNat + (s2 ++ [0#8]).length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrcmpVal s1 s2).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])

#derive_abi_frames strcmpSpec

/-- Same-buffer `strcmp(base + off1, base + off2)` over a single `ptsTo base dq buf`
    (permits overlapping or identical substrings for any `dq : Dfrac`, including `.full`). -/
@[expose] def strcmpSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 off1 ∧ rb.x1 = base + BitVec.ofNat 64 off2 ∧
      0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      off1 + s1.length + 1 ≤ buf.length ∧ off2 + s2.length + 1 ≤ buf.length ∧
      buf.extract off1 (off1 + s1.length + 1) = s1 ++ [0#8] ∧
      buf.extract off2 (off2 + s2.length + 1) = s2 ++ [0#8] ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrcmpVal s1 s2).zeroExtend 64⌝ ∗
    ptsTo base dq buf

#derive_abi_frames strcmpSameBufSpec

/-- Zero-memory self-alias fast path `strcmp(p, p) = 0`. -/
@[expose] def strcmpSelfSpec (p : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = p ∧ rb.x1 = p⌝
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames strcmpSelfSpec

end

private def strcmpV4Spec (p1 p2 : BitVec 64) (extra : Prop)
    (mem : SepProp) (retVal : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => match args with
    | [.int .w64 x0, .int .w64 x1] => ⌜x0 = p1 ∧ x1 = p2 ∧ extra⌝ ∗ mem
    | _ => ⌜False⌝
  post := fun _ rets => match rets with
    | [.int .w64 ret] => ⌜ret = retVal⌝ ∗ mem
    | _ => ⌜False⌝

private def strcmpSelfV4Spec (p : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => match args with
    | [.int .w64 x0, .int .w64 x1] => ⌜x0 = p ∧ x1 = p⌝
    | _ => ⌜False⌝
  post := fun _ rets => match rets with
    | [.int .w64 ret] => ⌜ret = 0#64⌝
    | _ => ⌜False⌝

/-- Unified `Shallow.RegionLiftTerm` proof for `strcmp_l2` over any two NUL-terminated slices in
    `st : MemState` (covering both two-origin buffers and arbitrary overlapping same-origin slices). -/
private theorem strcmp_regionLift {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {st : MemState} {oid1 oid2 : OriginId} {o1 o2 : Origin} {off1 off2 : Nat}
    {s1 s2 : List (BitVec 8)}
    (hws : st.WellSized)
    (ho1 : st.origins[oid1]? = some (some o1)) (ho2 : st.origins[oid2]? = some (some o2))
    (hnw1 : o1.ext.NoWrap) (hnw2 : o2.ext.NoWrap)
    (hno1 : 0#8 ∉ s1) (hno2 : 0#8 ∉ s2)
    (hb1 : off1 + (s1.length + 1) ≤ o1.ext.len) (hb2 : off2 + (s2.length + 1) ≤ o2.ext.len)
    (hslice1 : st.readSlice ⟨oid1, off1, s1.length + 1⟩ = s1 ++ [0#8])
    (hslice2 : st.readSlice ⟨oid2, off2, s2.length + 1⟩ = s2 ++ [0#8])
    (hSelf : o1.ext.base + BitVec.ofNat 64 off1 = o2.ext.base + BitVec.ofNat 64 off2 →
      pureStrcmpVal s1 s2 = 0#32)
    (hPost : interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ⊢
      post [.int .w64 ((pureStrcmpVal s1 s2).zeroExtend 64)]) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg strcmp_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], exits := [] }
      (fun args w => w.mem = st ∧
        args = [.int .w64 (o1.ext.base + BitVec.ofNat 64 off1),
                .int .w64 (o2.ext.base + BitVec.ofNat 64 off2)])
      (fun _ _ _ => False) := by
  let p1 := o1.ext.base + BitVec.ofNat 64 off1
  let p2 := o2.ext.base + BitVec.ofNat 64 off2
  have hbl1 := hws oid1 o1 ho1; have hbl2 := hws oid2 o2 ho2
  have hlen1_eq : (s1 ++ [0#8]).length = s1.length + 1 := by simp
  have hlen2_eq : (s2 ++ [0#8]).length = s2.length + 1 := by simp
  have hget1 : ∀ j (hj : j < s1.length + 1),
      (st.bytes oid1)[off1 + j]'(by omega) = (s1 ++ [0#8])[j]'(by rw [hlen1_eq]; exact hj) := by
    intro j hj
    have hr := readSlice_getElem (st := st) (oid := oid1) (off := off1) (len := s1.length + 1)
      hj (by omega)
    rw [← hr]; simp only [hslice1]
  have hget2 : ∀ j (hj : j < s2.length + 1),
      (st.bytes oid2)[off2 + j]'(by omega) = (s2 ++ [0#8])[j]'(by rw [hlen2_eq]; exact hj) := by
    intro j hj
    have hr := readSlice_getElem (st := st) (oid := oid2) (off := off2) (len := s2.length + 1)
      hj (by omega)
    rw [← hr]; simp only [hslice2]
  let loopInv : List Val → WorldState Unit → Prop := fun largs w =>
    w.mem = st ∧ ∃ (idx : Nat) (_ : 1 ≤ idx) (_ : idx ≤ s1.length + 1) (_ : idx ≤ s2.length + 1),
      (∀ j (hj : j < idx),
        (s1 ++ [0#8])[j]'(by rw [hlen1_eq]; omega) = (s2 ++ [0#8])[j]'(by rw [hlen2_eq]; omega)) ∧
      (∀ j (hj : j < idx - 1),
        (s1 ++ [0#8])[j]'(by rw [hlen1_eq]; omega) ≠ 0#8) ∧
      largs = [.int .w64 p1, .int .w64 p2,
               .int .w64 (((s1 ++ [0#8])[idx - 1]'(by rw [hlen1_eq]; omega)).zeroExtend 64),
               .int .w64 (BitVec.ofNat 64 idx)]
  let loopMeas : List Val → WorldState Unit → Nat := fun largs _ =>
    match largs with
    | [_, _, .int .w64 bp, .int .w64 iv] =>
        if bp.truncate 32 == 0#32 then 0 else (s1.length + 1) - iv.toNat
    | _ => 0
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx cfg strcmp_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 3, bodyBlocks := [3, 4, 5, 6, 7, 8, 9], exits := [] }
      loopInv (fun _ _ _ => False) := by
    refine regionLiftTerm_loop loopInv loopMeas (fun _ _ _ => False) fun m args w F
      ⟨⟨hwm, idx, hidx_pos, hidx1, hidx2, hpreEq, hpreNz, hargs⟩, hmeas⟩ hExit => ?_
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    have hprev1 : idx - 1 < (s1 ++ [0#8]).length := by rw [hlen1_eq]; omega
    have hprev2 : idx - 1 < (s2 ++ [0#8]).length := by rw [hlen2_eq]; omega
    let bp := (s1 ++ [0#8])[idx - 1]'hprev1
    wp_erased_enter; wp_erased_steps; v4_condBr
    rw [trunc32_zext64_bv8, zext32_bv8_eq_zero_iff]
    by_cases hbp0 : bp = 0#8
    · rw [ite_eq_left (by simp [bp, hbp0])]; v4_step_all
      have hZero : pureStrcmpVal s1 s2 = 0#32 :=
        pureStrcmpVal_of_prefix_eq_nul s1 s2 [] [] (idx - 1) hprev1 hprev2 hno1 hno2
          (fun j hj => ⟨hpreEq j (by omega), hpreNz j hj⟩)
          hbp0 (by rw [← hpreEq (idx - 1) (by omega)]; exact hbp0)
      exact ret_val_world hwm hPost (by rw [hZero]; decide)
    · have hbp0_false : (bp == 0#8) = false := beq_eq_false_iff_ne.mpr hbp0
      rw [ite_eq_right (by simp [bp, hbp0_false])]
      have hidx_lt1 : idx - 1 < s1.length := nulTerm_idx_lt_of_ne_zero hprev1 hbp0
      have hbp2_nz : (s2 ++ [0#8])[idx - 1]'hprev2 ≠ 0#8 := by
        rw [← hpreEq (idx - 1) (by omega)]; exact hbp0
      have hidx_lt2 : idx - 1 < s2.length := nulTerm_idx_lt_of_ne_zero hprev2 hbp2_nz
      have hidx_lt64 : idx < 2 ^ 64 := by
        have : o1.ext.len ≤ 2 ^ 64 := by unfold Extent.NoWrap at hnw1; omega
        omega
      have hmEq : (s1.length + 1) - idx = m := by
        simp only [loopMeas, trunc32_zext64_bv8, zext32_bv8_eq_zero_iff, bp, hbp0_false,
          Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt64] at hmeas
        exact hmeas
      wp_erased_enter; wp_erased_steps; v4_condBr
      rw [ite_eq_right (by simp [bv64_ne_zero_of_pos_lt hidx_pos hidx_lt64])]
      wp_erased_enter; wp_erased_steps
      have hlt1 : off1 + idx < o1.ext.len := by omega
      have hlt2 : off2 + idx < o2.ext.len := by omega
      refine wpOps_load_byte_world hwm hws ho1 hnw1 hlt1
        (by
          simp only [ProofLib.V4.L2.Fact.resolveAlias_nil, ProofLib.V4.envGet, ProofLib.V4.Val.as64,
            List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte, p1]
          exact bv64_add_ofNat_add _ _ _) ?_
      wp_erased_steps
      refine wpOps_load_byte_world hwm hws ho2 hnw2 hlt2
        (by
          simp only [ProofLib.V4.L2.Fact.resolveAlias_nil, ProofLib.V4.envGet, ProofLib.V4.Val.as64,
            List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte, p2]
          exact bv64_add_ofNat_add _ _ _) ?_
      wp_erased_steps; v4_condBr
      have hb1_eq : (st.bytes oid1)[off1 + idx]'(by omega) = (s1 ++ [0#8])[idx]'(by rw [hlen1_eq]; omega) :=
        hget1 idx (by omega)
      have hb2_eq : (st.bytes oid2)[off2 + idx]'(by omega) = (s2 ++ [0#8])[idx]'(by rw [hlen2_eq]; omega) :=
        hget2 idx (by omega)
      by_cases hEqB : (st.bytes oid1)[off1 + idx]'(by omega) = (st.bytes oid2)[off2 + idx]'(by omega)
      · have hcond : (((st.bytes oid1)[off1 + idx]'(by omega)).zeroExtend 32 ==
            ((st.bytes oid2)[off2 + idx]'(by omega)).zeroExtend 32) = true := by
          rw [hEqB]; exact beq_self_eq_true _
        rw [ite_eq_left hcond, bv64_ofNat_add_one]
        have hpreEq' : ∀ j (hj : j < idx + 1),
            (s1 ++ [0#8])[j]'(by rw [hlen1_eq]; omega) = (s2 ++ [0#8])[j]'(by rw [hlen2_eq]; omega) := by
          intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · exact hpreEq j hlt
          · rw [← hb1_eq, ← hb2_eq]; exact hEqB
        have hpreNz' : ∀ j (hj : j < idx + 1 - 1),
            (s1 ++ [0#8])[j]'(by rw [hlen1_eq]; omega) ≠ 0#8 := by
          intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j < (idx - 1) + 1)) with hlt | rfl
          · exact hpreNz j hlt
          · exact hbp0
        refine hExit 3 _ w (by simp) (Or.inl ⟨rfl, ⟨hwm, idx + 1, by omega, by omega, by omega,
          hpreEq', hpreNz', by simp [hb1_eq]⟩, ?_⟩)
        simp only [loopMeas, trunc32_zext64_bv8, zext32_bv8_eq_zero_iff]
        by_cases hnb0 : (st.bytes oid1)[off1 + idx]'(by omega) = 0#8
        · simp [hnb0]; omega
        · have hnb_false : ((st.bytes oid1)[off1 + idx]'(by omega) == 0#8) = false :=
            beq_eq_false_iff_ne.mpr hnb0
          have hidx_s1 : idx < s1.length :=
            nulTerm_idx_lt_of_ne_zero (by rw [hlen1_eq]; omega) (by rw [← hb1_eq]; exact hnb0)
          have hidx1_lt64 : idx + 1 < 2 ^ 64 := by
            have : o1.ext.len ≤ 2 ^ 64 := by unfold Extent.NoWrap at hnw1; omega
            omega
          simp only [hnb_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hidx1_lt64]
          omega
      · have hcond : (((st.bytes oid1)[off1 + idx]'(by omega)).zeroExtend 32 ==
            ((st.bytes oid2)[off2 + idx]'(by omega)).zeroExtend 32) = false :=
          beq_eq_false_iff_ne.mpr fun h => hEqB ((zext32_eq_iff _ _).mp h)
        rw [ite_eq_right (by simp [hcond]), bv64_ofNat_add_one]
        have hidx1_lt64 : idx + 1 < 2 ^ 64 := by
          by_cases hb1z : (st.bytes oid1)[off1 + idx]'(by omega) = 0#8
          · have hb2nz : (st.bytes oid2)[off2 + idx]'(by omega) ≠ 0#8 :=
              fun h => hEqB (hb1z.trans h.symm)
            have hlt_s2 := nulTerm_idx_lt_of_ne_zero (k := idx) (by rw [hlen2_eq]; omega)
              (by rw [← hb2_eq]; exact hb2nz)
            have : o2.ext.len ≤ 2 ^ 64 := by unfold Extent.NoWrap at hnw2; omega
            omega
          · have hlt_s1 := nulTerm_idx_lt_of_ne_zero (k := idx) (by rw [hlen1_eq]; omega)
              (by rw [← hb1_eq]; exact hb1z)
            have : o1.ext.len ≤ 2 ^ 64 := by unfold Extent.NoWrap at hnw1; omega
            omega
        wp_erased_enter; wp_erased_steps; v4_condBr
        rw [ite_eq_right (by simp [bv64_ne_zero_of_pos_lt (by omega) hidx1_lt64])]
        v4_step_all
        have hVal : pureStrcmpVal s1 s2 =
            byteCmpSign32 ((st.bytes oid1)[off1 + idx]'(by omega))
              ((st.bytes oid2)[off2 + idx]'(by omega)) := by
          rw [hb1_eq, hb2_eq]
          exact pureStrcmpVal_of_prefix_diff s1 s2 [] [] idx
            (by rw [hlen1_eq]; omega) (by rw [hlen2_eq]; omega) hno1 hno2
            (fun j hj => ⟨hpreEq j hj, by
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j < (idx - 1) + 1)) with hlt | rfl
              · exact hpreNz j hlt
              · exact hbp0⟩)
            (by rw [← hb1_eq, ← hb2_eq]; exact hEqB)
        exact ret_val_world hwm hPost (by
          rw [hVal, trunc32_zext64_bv8, trunc32_zext64_bv8, ult_zext32_bv8]
          by_cases hlt : ((st.bytes oid1)[off1 + idx]'(by omega)).toNat <
              ((st.bytes oid2)[off2 + idx]'(by omega)).toNat
          · simp [hlt, byteCmpSign32]
          · simp [hlt, byteCmpSign32])
  refine regionLiftTerm_seq
    (rv₁ := { entry := 0, bodyBlocks := [0, 1, 2, 7, 8, 9], exits := [3] })
    (midPost := fun b largs w => b = 3 ∧ loopInv largs w) rfl ?_ ?_
  · intro args w F ⟨hwm, hargs⟩ hExit
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    wp_erased_steps; v4_condBr
    by_cases hp : p1 = p2
    · rw [ite_eq_left (by dsimp only [p1, p2] at hp; simp [hp])]; v4_step_all
      have hZero : pureStrcmpVal s1 s2 = 0#32 := hSelf hp
      exact ret_val_world hwm hPost (by rw [hZero]; decide)
    · rw [ite_eq_right (by dsimp only [p1, p2] at hp; simp [beq_eq_false_iff_ne.mpr hp])]
      wp_erased_enter
      have hlt1 : off1 < o1.ext.len := by omega
      have hlt2 : off2 < o2.ext.len := by omega
      refine wpOps_load_byte_world hwm hws ho1 hnw1 hlt1 rfl ?_
      wp_erased_steps
      refine wpOps_load_byte_world hwm hws ho2 hnw2 hlt2 rfl ?_
      wp_erased_steps; v4_condBr
      have hb1_eq : (st.bytes oid1)[off1]'(by omega) = (s1 ++ [0#8])[0]'(by rw [hlen1_eq]; omega) :=
        by simpa using hget1 0 (by omega)
      have hb2_eq : (st.bytes oid2)[off2]'(by omega) = (s2 ++ [0#8])[0]'(by rw [hlen2_eq]; omega) :=
        by simpa using hget2 0 (by omega)
      by_cases hEq0 : (st.bytes oid1)[off1]'(by omega) = (st.bytes oid2)[off2]'(by omega)
      · have hcond : (((st.bytes oid1)[off1]'(by omega)).zeroExtend 32 !=
            ((st.bytes oid2)[off2]'(by omega)).zeroExtend 32) = false := by
          rw [hEq0]; exact bne_self_eq_false _
        rw [ite_eq_right (by simp [hcond])]
        wp_erased_enter; wp_erased_steps; v4_br
        refine hExit 3 _ w (by simp) ⟨rfl, hwm, 1, Nat.le_refl 1, by omega, by omega,
          fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0; rw [← hb1_eq, ← hb2_eq]; exact hEq0,
          fun j hj => by omega,
          by simp [ProofLib.V4.W.bits, p1, p2, hb1_eq]⟩
      · have hcond : (((st.bytes oid1)[off1]'(by omega)).zeroExtend 32 !=
            ((st.bytes oid2)[off2]'(by omega)).zeroExtend 32) = true :=
          bne_iff_ne.mpr fun h => hEq0 ((zext32_eq_iff _ _).mp h)
        rw [ite_eq_left hcond]; v4_step_all
        have hVal : pureStrcmpVal s1 s2 =
            byteCmpSign32 ((st.bytes oid1)[off1]'(by omega))
              ((st.bytes oid2)[off2]'(by omega)) := by
          rw [hb1_eq, hb2_eq]
          exact pureStrcmpVal_of_prefix_diff s1 s2 [] [] 0
            (by rw [hlen1_eq]; omega) (by rw [hlen2_eq]; omega) hno1 hno2
            (fun j hj => by omega) (by rw [← hb1_eq, ← hb2_eq]; exact hEq0)
        exact ret_val_world hwm hPost (by
          rw [hVal, trunc32_zext64_bv8, trunc32_zext64_bv8, ult_zext32_bv8]
          by_cases hlt : ((st.bytes oid1)[off1]'(by omega)).toNat <
              ((st.bytes oid2)[off2]'(by omega)).toNat
          · simp [hlt, byteCmpSign32]
          · simp [hlt, byteCmpSign32])
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    exact regionLiftTerm_weaken hLoop (fun _ _ h => h.2) (fun _ _ _ h => nomatch h)

public section

/-- Arbitrary-`CodeAtom` V4 Shallow proof for `strcmp` over NUL-terminated buffers with trailing bytes
    (`0` relocations, `NoTpidr`; handles `p1 = p2` without requiring disjointness). -/
theorem strcmp_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strcmp_ccTable
  let bs1 := s1 ++ 0#8 :: t1
  let bs2 := s2 ++ 0#8 :: t2
  let st := MemState.ofTwoImmut p1 dq1 bs1 p2 dq2 bs2
  let mem := ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], exits := [] })
    (callSpec := strcmpV4Spec p1 p2
      (0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧ p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64)
      mem ((pureStrcmpVal s1 s2).zeroExtend 64))
    (pre := fun args w => w.mem = st ∧
      (0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧ p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64) ∧
      (p1 = p2 → pureStrcmpVal s1 s2 = 0#32) ∧
      args = [.int .w64 p1, .int .w64 p2])
    (exitPost := fun _ _ _ => False)
    rfl rfl rfl
    (strcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun args => by
      dsimp only [strcmpV4Spec]
      split
      · rename_i x0 x1
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hno1, hno2, hb1, hb2⟩ => ?_
        subst x0; subst x1
        refine Entails.trans (ptsTo_agree_prefix_if_eq (by omega) (by omega)) ?_
        refine pure_sepConj_elim_left fun hAgree => ?_
        have hSelf : p1 = p2 → pureStrcmpVal s1 s2 = 0#32 := fun hp => by
          rw [eq_of_nulTerm_prefix_agree hno1 hno2 (hAgree hp), pureStrcmpVal_self]
        refine Entails.trans ?_ (sepExists_intro _ (⟨st, ()⟩ : WorldState Unit))
        refine pure_sepConj_intro_left ⟨rfl, ⟨hno1, hno2, hb1, hb2⟩, hSelf, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofTwoImmut]
        exact Entails.refl _
      · exact pure_elim False.elim)
    (fun args0 ab args w F ⟨hwm, ⟨hno1, hno2, hb1, hb2⟩, hSelf, hargs⟩ hExit => by
      have hLift := strcmp_regionLift (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        (post := fun rets => (strcmpV4Spec p1 p2
          (0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧ p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64)
          mem ((pureStrcmpVal s1 s2).zeroExtend 64)).post args0 rets)
        (onExit := fun out _ => onExit out)
        (st := st) (oid1 := 0) (oid2 := 1)
        (o1 := ⟨.immut dq1, ⟨p1, bs1.length⟩⟩) (o2 := ⟨.immut dq2, ⟨p2, bs2.length⟩⟩)
        (off1 := 0) (off2 := 0) (s1 := s1) (s2 := s2)
        (MemState.wellSized_ofTwoImmut p1 dq1 bs1 p2 dq2 bs2)
        rfl rfl hb1 hb2 hno1 hno2
        (by simp [bs1]) (by simp [bs2])
        (by simp [st, bs1, MemState.ofTwoImmut, MemState.readSlice, readSlice_nulTerm_prefix])
        (by simp [st, bs2, MemState.ofTwoImmut, MemState.readSlice, readSlice_nulTerm_prefix])
        (by simpa [BitVec.add_zero] using hSelf)
        (by
          dsimp only [strcmpV4Spec]
          rw [interp_ofTwoImmut]
          exact pure_sepConj_intro_left rfl (Entails.refl _))
      exact hLift args w F ⟨hwm, by simpa [BitVec.add_zero] using hargs⟩ hExit)

/-- `AtomId`-parametric V4 proof for `strcmp` (padded) over `strcmpAtomOf id`. -/
theorem strcmp_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcmpAtomOf id) pl) (strcmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2) :=
  strcmp_padded_codeAtom_ok onExit (strcmpAtomOf id) pl p1 p2 dq1 dq2 s1 s2 t1 t2
    (matches_strcmpAtomOf id)

/-- Symbol-address V4 proof for `strcmp` (padded) over any matching `CodeAtom`. -/
theorem strcmp_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcmp") ctx (strcmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strcmp_padded_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 t1 t2 hMatch)

/-- Symbol-address V4 proof for `strcmp` (padded) over `strcmpAtomOf id`. -/
theorem strcmp_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strcmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcmp") ctx (strcmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2) :=
  strcmp_padded_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 s1 s2 t1 t2 (matches_strcmpAtomOf id)

/-- Arbitrary-`CodeAtom` V4 proof for `strcmp` over exact NUL-terminated C strings. -/
theorem strcmp_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcmpSpec p1 p2 dq1 dq2 s1 s2) :=
  strcmp_padded_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 [] [] hMatch

/-- `AtomId`-parametric V4 proof for `strcmp` over `strcmpAtomOf id`. -/
theorem strcmp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcmpAtomOf id) pl) (strcmpSpec p1 p2 dq1 dq2 s1 s2) :=
  strcmp_codeAtom_ok onExit (strcmpAtomOf id) pl p1 p2 dq1 dq2 s1 s2 (matches_strcmpAtomOf id)

/-- Symbol-address V4 proof for `strcmp` over any matching `CodeAtom`. -/
theorem strcmp_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcmp") ctx (strcmpSpec p1 p2 dq1 dq2 s1 s2) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strcmp_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 hMatch)

/-- Symbol-address V4 proof for `strcmp` over `strcmpAtomOf id`. -/
theorem strcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strcmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcmp") ctx (strcmpSpec p1 p2 dq1 dq2 s1 s2) :=
  strcmp_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 s1 s2 (matches_strcmpAtomOf id)

/-- Same-buffer `strcmp` proof over any matching `CodeAtom` via single-origin
    `MemState.ofSingleImmut` (handles arbitrary overlap without manual fraction splitting). -/
theorem strcmp_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcmpSameBufSpec base dq buf off1 off2 s1 s2) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strcmp_ccTable
  let st := MemState.ofSingleImmut base dq buf
  let p1 := base + BitVec.ofNat 64 off1
  let p2 := base + BitVec.ofNat 64 off2
  let extra := 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
    off1 + s1.length + 1 ≤ buf.length ∧ off2 + s2.length + 1 ≤ buf.length ∧
    buf.extract off1 (off1 + s1.length + 1) = s1 ++ [0#8] ∧
    buf.extract off2 (off2 + s2.length + 1) = s2 ++ [0#8] ∧
    base.toNat + buf.length ≤ 2 ^ 64
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], exits := [] })
    (callSpec := strcmpV4Spec p1 p2 extra (ptsTo base dq buf) ((pureStrcmpVal s1 s2).zeroExtend 64))
    (pre := fun args w => w.mem = st ∧ extra ∧ args = [.int .w64 p1, .int .w64 p2])
    (exitPost := fun _ _ _ => False)
    rfl rfl rfl
    (strcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun args => by
      dsimp only [strcmpV4Spec]
      split
      · rename_i x0 x1
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hex⟩ => ?_
        subst x0; subst x1
        refine Entails.trans ?_ (sepExists_intro _ (⟨st, ()⟩ : WorldState Unit))
        refine pure_sepConj_intro_left ⟨rfl, hex, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofSingleImmut]
        exact Entails.refl _
      · exact pure_elim False.elim)
    (fun args0 ab args w F ⟨hwm, ⟨hno1, hno2, hb1, hb2, hex1, hex2, hnw⟩, hargs⟩ hExit => by
      have hSelf : p1 = p2 → pureStrcmpVal s1 s2 = 0#32 := fun hp => by
        have hoff : off1 = off2 := off_eq_of_base_add_eq (by omega) (by omega) hnw hp
        subst hoff
        have hAgree : (s1 ++ [0#8]).take (min (s1 ++ [0#8]).length (s2 ++ [0#8]).length) =
            (s2 ++ [0#8]).take (min (s1 ++ [0#8]).length (s2 ++ [0#8]).length) := by
          have hl1 : (s1 ++ [0#8]).length = s1.length + 1 := by simp
          have hl2 : (s2 ++ [0#8]).length = s2.length + 1 := by simp
          rw [hl1, hl2, ← hex1, ← hex2, Nat.add_assoc, extract_add_eq_readSlice,
              Nat.add_assoc, extract_add_eq_readSlice]
          simp only [readSlice, List.take_take]
          congr 1; omega
        rw [eq_of_nulTerm_prefix_agree hno1 hno2 hAgree, pureStrcmpVal_self]
      have hLift := strcmp_regionLift (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        (post := fun rets => (strcmpV4Spec p1 p2 extra (ptsTo base dq buf)
          ((pureStrcmpVal s1 s2).zeroExtend 64)).post args0 rets)
        (onExit := fun out _ => onExit out)
        (st := st) (oid1 := 0) (oid2 := 0)
        (o1 := ⟨.immut dq, ⟨base, buf.length⟩⟩) (o2 := ⟨.immut dq, ⟨base, buf.length⟩⟩)
        (off1 := off1) (off2 := off2) (s1 := s1) (s2 := s2)
        (MemState.wellSized_ofSingleImmut base dq buf)
        rfl rfl hnw hnw hno1 hno2 (by omega) (by omega)
        (by rw [← hex1, Nat.add_assoc, extract_add_eq_readSlice]; rfl)
        (by rw [← hex2, Nat.add_assoc, extract_add_eq_readSlice]; rfl)
        hSelf
        (by
          dsimp only [strcmpV4Spec]
          rw [interp_ofSingleImmut]
          exact pure_sepConj_intro_left rfl (Entails.refl _))
      exact hLift args w F ⟨hwm, hargs⟩ hExit)

/-- Same-buffer `strcmp` proof over `strcmpAtomOf id`. -/
theorem strcmp_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcmpAtomOf id) pl) (strcmpSameBufSpec base dq buf off1 off2 s1 s2) :=
  strcmp_same_buf_codeAtom_ok onExit (strcmpAtomOf id) pl base dq buf off1 off2 s1 s2
    (matches_strcmpAtomOf id)

/-- Zero-memory self-alias fast path `strcmp(p, p) = 0` over any matching `CodeAtom`. -/
theorem strcmp_self_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p : BitVec 64)
    (hMatch : matchesNoRelocAtom strcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcmpSelfSpec p) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strcmp_ccTable
  let st : MemState := { origins := [], bytes := fun _ => [] }
  have hInterp : interp (L := AtomSep.IPM.instIpmLogicAtomSep) st = emp := rfl
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 9], exits := [] })
    (callSpec := strcmpSelfV4Spec p)
    (pre := fun args w => w.mem = st ∧ args = [.int .w64 p, .int .w64 p])
    (exitPost := fun _ _ _ => False)
    rfl rfl rfl
    (strcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun args => by
      dsimp only [strcmpSelfV4Spec]
      split
      · rename_i x0 x1
        refine pure_elim fun ⟨hx0, hx1⟩ => ?_
        subst x0; subst x1
        refine Entails.trans ?_ (sepExists_intro _ (⟨st, ()⟩ : WorldState Unit))
        refine pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), hInterp]
        exact Entails.refl _
      · exact pure_elim False.elim)
    (fun _ _ args w F ⟨hwm, hargs⟩ _ => by
      simp only [arm64_logic_entails, arm64_logic_sepConj]
      subst hargs
      wp_erased_steps; v4_condBr
      rw [ite_eq_left (by simp)]
      v4_step_all
      exact ret_val_world hwm (b := 0#64)
        (by dsimp only [strcmpSelfV4Spec]; exact pure_intro rfl) (by decide))

/-- Zero-memory self-alias fast path `strcmp(p, p) = 0` over `strcmpAtomOf id`. -/
theorem strcmp_self_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcmpAtomOf id) pl) (strcmpSelfSpec p) :=
  strcmp_self_codeAtom_ok onExit (strcmpAtomOf id) pl p (matches_strcmpAtomOf id)

end

/-! ## 3. `strncmp` (`stackNeed = 16`, `33` insns) -/

public section

/-- Disjoint/possibly-aliased `strncmp(p1, p2, n)` contract over NUL-terminated buffers with
    arbitrary trailing bytes `t1`, `t2` (`stackNeed := 16`, arbitrary fractions `dq1`, `dq2`). -/
@[expose] def strncmpPaddedSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = n ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      p1.toNat + (s1 ++ 0#8 :: t1).length ≤ 2 ^ 64 ∧
      p2.toNat + (s2 ++ 0#8 :: t2).length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ 0#8 :: t1) ∗ ptsTo p2 dq2 (s2 ++ 0#8 :: t2)
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ 0#8 :: t1) ∗ ptsTo p2 dq2 (s2 ++ 0#8 :: t2)

#derive_abi_frames strncmpPaddedSpec

/-- Disjoint/possibly-aliased `strncmp(p1, p2, n)` contract over exact NUL-terminated C strings. -/
@[expose] def strncmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = n ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      p1.toNat + (s1 ++ [0#8]).length ≤ 2 ^ 64 ∧
      p2.toNat + (s2 ++ [0#8]).length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])

#derive_abi_frames strncmpSpec

/-- Raw-buffer `strncmp(p1, p2, n)` contract without NUL termination (requires `n + 1` readable
    bytes in both buffers due to Zig 0.17.1 `strncmp`'s 1-byte read-ahead). -/
@[expose] def strncmpBufSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = n ∧
      n + 1 ≤ bs1.length ∧ n + 1 ≤ bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrncmpVal n bs1 bs2).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2

#derive_abi_frames strncmpBufSpec

/-- Same-buffer `strncmp(base + off1, base + off2, n)` for NUL-terminated substrings inside
    a single `ptsTo base dq buf`. -/
@[expose] def strncmpSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 off1 ∧ rb.x1 = base + BitVec.ofNat 64 off2 ∧
      rb.x2.toNat = n ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      off1 + s1.length + 1 ≤ buf.length ∧ off2 + s2.length + 1 ≤ buf.length ∧
      buf.extract off1 (off1 + s1.length + 1) = s1 ++ [0#8] ∧
      buf.extract off2 (off2 + s2.length + 1) = s2 ++ [0#8] ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64⌝ ∗
    ptsTo base dq buf

#derive_abi_frames strncmpSameBufSpec

/-- Same-buffer raw-slice `strncmp(base + off1, base + off2, n)` inside a single
    `ptsTo base dq buf` (requires `n + 1` readable bytes from each offset). -/
@[expose] def strncmpBufSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 off1 ∧ rb.x1 = base + BitVec.ofNat 64 off2 ∧
      rb.x2.toNat = n ∧
      off1 + n + 1 ≤ buf.length ∧ off2 + n + 1 ≤ buf.length ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrncmpVal n (buf.extract off1 (off1 + n)) (buf.extract off2 (off2 + n))).zeroExtend 64⌝ ∗
    ptsTo base dq buf

#derive_abi_frames strncmpBufSameBufSpec

/-- Zero-memory self-alias fast path `strncmp(p, p, n) = 0`. -/
@[expose] def strncmpSelfSpec (p : BitVec 64) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = p ∧ rb.x1 = p ∧ rb.x2.toNat = n⌝
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames strncmpSelfSpec

end

private def strncmpV4Spec (p1 p2 : BitVec 64) (n : Nat) (extra : Prop)
    (mem : SepProp) (retVal : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ x2.toNat = n ∧ extra⌝ ∗ mem
    | _ => ⌜False⌝
  post := fun _ rets => match rets with
    | [.int .w64 ret] => ⌜ret = retVal⌝ ∗ mem
    | _ => ⌜False⌝

private def strncmpSelfV4Spec (p : BitVec 64) (n : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
        ⌜x0 = p ∧ x1 = p ∧ x2.toNat = n⌝
    | _ => ⌜False⌝
  post := fun _ rets => match rets with
    | [.int .w64 ret] => ⌜ret = 0#64⌝
    | _ => ⌜False⌝

/-- Unified `Shallow.RegionLiftTerm` proof for `strncmp_l2` over any two slices in `st : MemState`
    satisfying Zig 0.17.1 `strncmp`'s 1-byte read-ahead invariant (covering NUL-terminated strings,
    raw `n + 1`-byte buffers, and overlapping same-buffer slices). -/
private theorem strncmp_regionLift {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {st : MemState} {oid1 oid2 : OriginId} {o1 o2 : Origin}
    {off1 off2 len1 len2 n : Nat}
    (hws : st.WellSized)
    (ho1 : st.origins[oid1]? = some (some o1)) (ho2 : st.origins[oid2]? = some (some o2))
    (hnw1 : o1.ext.NoWrap) (hnw2 : o2.ext.NoWrap)
    (hb1 : off1 + len1 ≤ o1.ext.len) (hb2 : off2 + len2 ≤ o2.ext.len)
    (hlen1 : 0 < len1) (hlen2 : 0 < len2)
    (hStep1 : ∀ k (hk : k < len1), k < n →
      (st.readSlice ⟨oid1, off1, len1⟩)[k]'(by
        rw [readSlice_len (by rw [hws oid1 o1 ho1]; exact hb1)]; exact hk) ≠ 0#8 →
      k + 1 < len1)
    (hStep2 : ∀ k (hk : k < len2), k < n →
      (st.readSlice ⟨oid2, off2, len2⟩)[k]'(by
        rw [readSlice_len (by rw [hws oid2 o2 ho2]; exact hb2)]; exact hk) ≠ 0#8 →
      k + 1 < len2)
    (hSelf : o1.ext.base + BitVec.ofNat 64 off1 = o2.ext.base + BitVec.ofNat 64 off2 →
      pureStrncmpVal n (st.readSlice ⟨oid1, off1, len1⟩) (st.readSlice ⟨oid2, off2, len2⟩) = 0#32)
    (hPost : interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ⊢
      post [.int .w64 ((pureStrncmpVal n (st.readSlice ⟨oid1, off1, len1⟩)
        (st.readSlice ⟨oid2, off2, len2⟩)).zeroExtend 64)]) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg strncmp_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], exits := [] }
      (fun args w => w.mem = st ∧ ∃ x2 : BitVec 64, x2.toNat = n ∧
        args = [.int .w64 (o1.ext.base + BitVec.ofNat 64 off1),
                .int .w64 (o2.ext.base + BitVec.ofNat 64 off2), .int .w64 x2])
      (fun _ _ _ => False) := by
  let p1 := o1.ext.base + BitVec.ofNat 64 off1
  let p2 := o2.ext.base + BitVec.ofNat 64 off2
  let sl1 := st.readSlice ⟨oid1, off1, len1⟩
  let sl2 := st.readSlice ⟨oid2, off2, len2⟩
  have hbl1 := hws oid1 o1 ho1; have hbl2 := hws oid2 o2 ho2
  have hsl1 : sl1.length = len1 := readSlice_len (by omega)
  have hsl2 : sl2.length = len2 := readSlice_len (by omega)
  let loopInv : List Val → WorldState Unit → Prop := fun largs w =>
    w.mem = st ∧ n < 2 ^ 64 ∧ ∃ (k : Nat) (_ : k < len1) (_ : k < len2) (_ : k ≤ n),
      (∀ j (hj : j ≤ k), sl1[j]'(by rw [hsl1]; omega) = sl2[j]'(by rw [hsl2]; omega)) ∧
      (∀ j (hj : j < k), sl1[j]'(by rw [hsl1]; omega) ≠ 0#8) ∧
      largs = [.int .w64 (BitVec.ofNat 64 n),
               .int .w64 ((sl1[k]'(by rw [hsl1]; omega)).zeroExtend 64),
               .int .w64 (p2 + 1#64),
               .int .w64 (p1 + 1#64),
               .int .w64 (BitVec.ofNat 64 k)]
  let loopMeas : List Val → WorldState Unit → Nat := fun largs _ =>
    match largs with
    | [_, _, _, _, .int .w64 kv] => n - kv.toNat
    | _ => 0
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx cfg strncmp_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 3, bodyBlocks := [3, 4, 5, 6, 9, 10], exits := [] }
      loopInv (fun _ _ _ => False) := by
    refine regionLiftTerm_loop loopInv loopMeas (fun _ _ _ => False) fun m args w F
      ⟨⟨hwm, hn_lt, k, hk1, hk2, hkn, hpreEq, hpreNz, hargs⟩, hmeas⟩ hExit => ?_
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    have hk_lt64 : k < 2 ^ 64 := by omega
    have hmEq : n - k = m := by
      simp only [loopMeas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt64] at hmeas
      exact hmeas
    wp_erased_enter; wp_erased_steps; v4_condBr
    rw [trunc32_zext64_bv8, zext32_bv8_eq_zero_iff]
    by_cases hbk0 : sl1[k]'(by rw [hsl1]; exact hk1) = 0#8
    · rw [ite_eq_left (by simp [hbk0])]; v4_step_all
      have hZero : pureStrncmpVal n sl1 sl2 = 0#32 :=
        pureStrncmpVal_of_prefix_eq_nul n sl1 sl2 k (by rw [hsl1]; exact hk1) (by rw [hsl2]; exact hk2)
          (fun j hj => ⟨hpreEq j (by omega), hpreNz j hj⟩)
          hbk0 (by rw [← hpreEq k (Nat.le_refl k)]; exact hbk0)
      exact ret_val_world hwm hPost (by
        rw [show st.readSlice ⟨oid1, off1, len1⟩ = sl1 from rfl,
            show st.readSlice ⟨oid2, off2, len2⟩ = sl2 from rfl, hZero]; decide)
    · have hbk0_false : (sl1[k]'(by rw [hsl1]; exact hk1) == 0#8) = false :=
        beq_eq_false_iff_ne.mpr hbk0
      rw [ite_eq_right (by simp [hbk0_false])]
      wp_erased_enter; wp_erased_steps; v4_condBr
      rw [bv64_ule_ofNat_of_lt hn_lt hk_lt64]
      by_cases hge : n ≤ k
      · rw [ite_eq_left (by simp [hge])]; v4_step_all
        have hZero : pureStrncmpVal n sl1 sl2 = 0#32 :=
          pureStrncmpVal_of_prefix_eq_bound n sl1 sl2 n (by rw [hsl1]; omega) (by rw [hsl2]; omega)
            (Nat.le_refl n) (fun j hj => hpreEq j (by omega))
        exact ret_val_world hwm hPost (by
          rw [show st.readSlice ⟨oid1, off1, len1⟩ = sl1 from rfl,
              show st.readSlice ⟨oid2, off2, len2⟩ = sl2 from rfl, hZero]; decide)
      · rw [ite_eq_right (by simp [hge])]
        have hkn_lt : k < n := by omega
        have hk1' : k + 1 < len1 := hStep1 k hk1 hkn_lt hbk0
        have hk2' : k + 1 < len2 := hStep2 k hk2 hkn_lt (by rw [← hpreEq k (Nat.le_refl k)]; exact hbk0)
        have hlt1 : off1 + (k + 1) < o1.ext.len := by omega
        have hlt2 : off2 + (k + 1) < o2.ext.len := by omega
        have hg1 : sl1[k + 1]'(by rw [hsl1]; exact hk1') = (st.bytes oid1)[off1 + (k + 1)]'(by omega) :=
          readSlice_getElem hk1' (by omega)
        have hg2 : sl2[k + 1]'(by rw [hsl2]; exact hk2') = (st.bytes oid2)[off2 + (k + 1)]'(by omega) :=
          readSlice_getElem hk2' (by omega)
        wp_erased_enter; wp_erased_steps
        refine wpOps_load_byte_world hwm hws ho1 hnw1 hlt1
          (by
            simp only [ProofLib.V4.L2.Fact.resolveAlias_nil, ProofLib.V4.envGet, ProofLib.V4.Val.as64,
              List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte, p1]
            exact bv64_add_ofNat_one_add _ _ _) ?_
        wp_erased_steps
        refine wpOps_load_byte_world hwm hws ho2 hnw2 hlt2
          (by
            simp only [ProofLib.V4.L2.Fact.resolveAlias_nil, ProofLib.V4.envGet, ProofLib.V4.Val.as64,
              List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte, p2]
            exact bv64_add_ofNat_one_add _ _ _) ?_
        wp_erased_steps; v4_condBr
        by_cases hEqB : (st.bytes oid1)[off1 + (k + 1)]'(by omega) =
            (st.bytes oid2)[off2 + (k + 1)]'(by omega)
        · have hcond : (((st.bytes oid1)[off1 + (k + 1)]'(by omega)).zeroExtend 32 ==
              ((st.bytes oid2)[off2 + (k + 1)]'(by omega)).zeroExtend 32) = true := by
            rw [hEqB]; exact beq_self_eq_true _
          rw [ite_eq_left hcond, bv64_ofNat_add_one]
          have hpreEq' : ∀ j (hj : j ≤ k + 1),
              sl1[j]'(by rw [hsl1]; omega) = sl2[j]'(by rw [hsl2]; omega) := by
            intro j hj
            rcases Nat.lt_or_eq_of_le hj with hlt | rfl
            · exact hpreEq j (Nat.le_of_lt_succ hlt)
            · rw [hg1, hg2]; exact hEqB
          have hpreNz' : ∀ j (hj : j < k + 1), sl1[j]'(by rw [hsl1]; omega) ≠ 0#8 := by
            intro j hj
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
            · exact hpreNz j hlt
            · exact hbk0
          refine hExit 3 _ w (by simp) (Or.inl ⟨rfl, ⟨hwm, hn_lt, k + 1, hk1', hk2', by omega,
            hpreEq', hpreNz', by simp [hg1]⟩, ?_⟩)
          simp only [loopMeas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)]
          omega
        · have hcond : (((st.bytes oid1)[off1 + (k + 1)]'(by omega)).zeroExtend 32 ==
              ((st.bytes oid2)[off2 + (k + 1)]'(by omega)).zeroExtend 32) = false :=
            beq_eq_false_iff_ne.mpr fun h => hEqB ((zext32_eq_iff _ _).mp h)
          rw [ite_eq_right (by simp [hcond]), bv64_ofNat_add_one]
          v4_step_all
          exact ret_val_world hwm hPost (by
            rw [bv64_ule_ofNat_of_lt hn_lt (by omega : k + 1 < 2 ^ 64),
                show st.readSlice ⟨oid1, off1, len1⟩ = sl1 from rfl,
                show st.readSlice ⟨oid2, off2, len2⟩ = sl2 from rfl]
            by_cases hEnd : n ≤ k + 1
            · have hZero : pureStrncmpVal n sl1 sl2 = 0#32 :=
                pureStrncmpVal_of_prefix_eq_bound n sl1 sl2 n
                  (by rw [hsl1]; omega) (by rw [hsl2]; omega) (Nat.le_refl n)
                  (fun j hj => hpreEq j (by omega))
              simp [hEnd, hZero]
            · have hVal : pureStrncmpVal n sl1 sl2 =
                  byteCmpSign32 ((st.bytes oid1)[off1 + (k + 1)]'(by omega))
                    ((st.bytes oid2)[off2 + (k + 1)]'(by omega)) := by
                rw [← hg1, ← hg2]
                exact pureStrncmpVal_of_prefix_diff n sl1 sl2 (k + 1)
                  (by rw [hsl1]; exact hk1') (by rw [hsl2]; exact hk2') (by omega)
                  (fun j hj => ⟨hpreEq j (Nat.le_of_lt_succ hj), by
                    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
                    · exact hpreNz j hlt
                    · exact hbk0⟩)
                  (by rw [hg1, hg2]; exact hEqB)
              rw [hVal, trunc32_zext64_bv8, trunc32_zext64_bv8, ult_zext32_bv8]
              by_cases hlt : ((st.bytes oid1)[off1 + (k + 1)]'(by omega)).toNat <
                  ((st.bytes oid2)[off2 + (k + 1)]'(by omega)).toNat
              · simp [hEnd, hlt, byteCmpSign32]
              · simp [hEnd, hlt, byteCmpSign32])
  refine regionLiftTerm_seq
    (rv₁ := { entry := 0, bodyBlocks := [0, 1, 2, 7, 8, 9, 10], exits := [3] })
    (midPost := fun b largs w => b = 3 ∧ loopInv largs w) rfl ?_ ?_
  · intro args w F ⟨hwm, x2, hn, hargs⟩ hExit
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    have hn_lt : n < 2 ^ 64 := by rw [← hn]; exact x2.isLt
    have hx2_eq : x2 = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq; simp [hn, Nat.mod_eq_of_lt hn_lt]
    subst hx2_eq
    wp_erased_steps; v4_condBr
    by_cases hp : p1 = p2
    · rw [ite_eq_left (by dsimp only [p1, p2] at hp; simp [hp])]; v4_step_all
      have hZero : pureStrncmpVal n sl1 sl2 = 0#32 := hSelf hp
      exact ret_val_world hwm hPost (by
        rw [show st.readSlice ⟨oid1, off1, len1⟩ = sl1 from rfl,
            show st.readSlice ⟨oid2, off2, len2⟩ = sl2 from rfl, hZero]; decide)
    · rw [ite_eq_right (by dsimp only [p1, p2] at hp; simp [beq_eq_false_iff_ne.mpr hp])]
      wp_erased_enter
      have hlt1 : off1 < o1.ext.len := by omega
      have hlt2 : off2 < o2.ext.len := by omega
      have hg1 : sl1[0]'(by rw [hsl1]; exact hlen1) = (st.bytes oid1)[off1]'(by omega) :=
        by simpa using readSlice_getElem hlen1 (by omega : off1 + len1 ≤ (st.bytes oid1).length)
      have hg2 : sl2[0]'(by rw [hsl2]; exact hlen2) = (st.bytes oid2)[off2]'(by omega) :=
        by simpa using readSlice_getElem hlen2 (by omega : off2 + len2 ≤ (st.bytes oid2).length)
      refine wpOps_load_byte_world hwm hws ho1 hnw1 hlt1 rfl ?_
      wp_erased_steps
      refine wpOps_load_byte_world hwm hws ho2 hnw2 hlt2 rfl ?_
      wp_erased_steps; v4_condBr
      by_cases hEq0 : (st.bytes oid1)[off1]'(by omega) = (st.bytes oid2)[off2]'(by omega)
      · have hcond : (((st.bytes oid1)[off1]'(by omega)).zeroExtend 32 !=
            ((st.bytes oid2)[off2]'(by omega)).zeroExtend 32) = false := by
          rw [hEq0]; exact bne_self_eq_false _
        rw [ite_eq_right (by simp [hcond])]
        wp_erased_enter; wp_erased_steps; v4_br
        refine hExit 3 _ w (by simp) ⟨rfl, hwm, hn_lt, 0, hlen1, hlen2, Nat.zero_le n,
          fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0; rw [hg1, hg2]; exact hEq0,
          fun j hj => by omega,
          by simp [ProofLib.V4.W.bits, p1, p2, hg1]⟩
      · have hcond : (((st.bytes oid1)[off1]'(by omega)).zeroExtend 32 !=
            ((st.bytes oid2)[off2]'(by omega)).zeroExtend 32) = true :=
          bne_iff_ne.mpr fun h => hEq0 ((zext32_eq_iff _ _).mp h)
        rw [ite_eq_left hcond]; v4_step_all
        exact ret_val_world hwm hPost (by
          rw [show (0#64 ||| 0#64 : BitVec 64) = BitVec.ofNat 64 0 by decide,
              bv64_ule_ofNat_of_lt hn_lt (by omega : 0 < 2 ^ 64),
              show st.readSlice ⟨oid1, off1, len1⟩ = sl1 from rfl,
              show st.readSlice ⟨oid2, off2, len2⟩ = sl2 from rfl]
          by_cases hn0 : n ≤ 0
          · have h0 : n = 0 := by omega
            subst h0; simp [pureStrncmpVal_zero]
          · have hVal : pureStrncmpVal n sl1 sl2 =
                byteCmpSign32 ((st.bytes oid1)[off1]'(by omega))
                  ((st.bytes oid2)[off2]'(by omega)) := by
              rw [← hg1, ← hg2]
              exact pureStrncmpVal_of_prefix_diff n sl1 sl2 0
                (by rw [hsl1]; exact hlen1) (by rw [hsl2]; exact hlen2) (by omega)
                (fun j hj => by omega) (by rw [hg1, hg2]; exact hEq0)
            rw [hVal, trunc32_zext64_bv8, trunc32_zext64_bv8, ult_zext32_bv8]
            by_cases hlt : ((st.bytes oid1)[off1]'(by omega)).toNat <
                ((st.bytes oid2)[off2]'(by omega)).toNat
            · simp [hn0, hlt, byteCmpSign32]
            · simp [hn0, hlt, byteCmpSign32])
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    exact regionLiftTerm_weaken hLoop (fun _ _ h => h.2) (fun _ _ _ h => nomatch h)

public section

/-- Arbitrary-`CodeAtom` V4 Shallow proof for `strncmp` over NUL-terminated buffers with trailing
    bytes (`0` relocations, `NoTpidr`; handles `p1 = p2` without requiring disjointness). -/
theorem strncmp_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncmp_ccTable
  let bs1 := s1 ++ 0#8 :: t1
  let bs2 := s2 ++ 0#8 :: t2
  let st := MemState.ofTwoImmut p1 dq1 bs1 p2 dq2 bs2
  let mem := ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], exits := [] })
    (callSpec := strncmpV4Spec p1 p2 n
      (0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧ p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64)
      mem ((pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64))
    (pre := fun args w => w.mem = st ∧
      (0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧ p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64) ∧
      (p1 = p2 → pureStrcmpVal (s1.take n) (s2.take n) = 0#32) ∧
      ∃ x2 : BitVec 64, x2.toNat = n ∧ args = [.int .w64 p1, .int .w64 p2, .int .w64 x2])
    (exitPost := fun _ _ _ => False)
    rfl rfl rfl
    (strncmp_lowerSound onExit (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun args => by
      dsimp only [strncmpV4Spec]
      split
      · rename_i x0 x1 x2
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, hno1, hno2, hb1, hb2⟩ => ?_
        subst x0; subst x1
        refine Entails.trans (ptsTo_agree_prefix_if_eq (by omega) (by omega)) ?_
        refine pure_sepConj_elim_left fun hAgree => ?_
        have hSelf : p1 = p2 → pureStrcmpVal (s1.take n) (s2.take n) = 0#32 := fun hp => by
          rw [eq_of_nulTerm_prefix_agree hno1 hno2 (hAgree hp), pureStrcmpVal_self]
        refine Entails.trans ?_ (sepExists_intro _ (⟨st, ()⟩ : WorldState Unit))
        refine pure_sepConj_intro_left ⟨rfl, ⟨hno1, hno2, hb1, hb2⟩, hSelf, x2, hn, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofTwoImmut]
        exact Entails.refl _
      · exact pure_elim False.elim)
    (fun args0 ab args w F ⟨hwm, ⟨hno1, hno2, hb1, hb2⟩, hSelf, x2, hn, hargs⟩ hExit => by
      have hs1 : st.readSlice ⟨0, 0, s1.length + 1⟩ = s1 ++ [0#8] := by
        simp [st, bs1, MemState.ofTwoImmut, MemState.readSlice, readSlice_nulTerm_prefix]
      have hs2 : st.readSlice ⟨1, 0, s2.length + 1⟩ = s2 ++ [0#8] := by
        simp [st, bs2, MemState.ofTwoImmut, MemState.readSlice, readSlice_nulTerm_prefix]
      have hEqVal : pureStrncmpVal n (st.readSlice ⟨0, 0, s1.length + 1⟩)
          (st.readSlice ⟨1, 0, s2.length + 1⟩) = pureStrcmpVal (s1.take n) (s2.take n) := by
        rw [hs1, hs2]; exact pureStrncmpVal_nulTerm_eq n s1 s2 [] [] hno1 hno2
      have hLift := strncmp_regionLift (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        (post := fun rets => (strncmpV4Spec p1 p2 n
          (0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧ p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64)
          mem ((pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64)).post args0 rets)
        (onExit := fun out _ => onExit out)
        (st := st) (oid1 := 0) (oid2 := 1)
        (o1 := ⟨.immut dq1, ⟨p1, bs1.length⟩⟩) (o2 := ⟨.immut dq2, ⟨p2, bs2.length⟩⟩)
        (off1 := 0) (off2 := 0) (len1 := s1.length + 1) (len2 := s2.length + 1) (n := n)
        (MemState.wellSized_ofTwoImmut p1 dq1 bs1 p2 dq2 bs2)
        rfl rfl hb1 hb2 (by simp [bs1]) (by simp [bs2]) (by omega) (by omega)
        (fun k hk _ hnz => by
          have := nulTerm_idx_lt_of_ne_zero (by simp; omega) (by simpa [hs1] using hnz)
          omega)
        (fun k hk _ hnz => by
          have := nulTerm_idx_lt_of_ne_zero (by simp; omega) (by simpa [hs2] using hnz)
          omega)
        (fun hp => by rw [hEqVal]; exact hSelf (by simpa [BitVec.add_zero] using hp))
        (by
          dsimp only [strncmpV4Spec]; rw [hEqVal, interp_ofTwoImmut]
          exact pure_sepConj_intro_left rfl (Entails.refl _))
      exact hLift args w F ⟨hwm, x2, hn, by simpa [BitVec.add_zero] using hargs⟩ hExit)

/-- `AtomId`-parametric V4 proof for `strncmp` (padded) over `strncmpAtomOf id`. -/
theorem strncmp_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncmpAtomOf id) pl) (strncmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n) :=
  strncmp_padded_codeAtom_ok onExit (strncmpAtomOf id) pl p1 p2 dq1 dq2 s1 s2 t1 t2 n
    (matches_strncmpAtomOf id)

/-- Symbol-address V4 proof for `strncmp` (padded) over any matching `CodeAtom`. -/
theorem strncmp_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx
      (strncmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strncmp_padded_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 t1 t2 n hMatch)

/-- Symbol-address V4 proof for `strncmp` (padded) over `strncmpAtomOf id`. -/
theorem strncmp_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strncmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx
      (strncmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n) :=
  strncmp_padded_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 s1 s2 t1 t2 n (matches_strncmpAtomOf id)

/-- Arbitrary-`CodeAtom` V4 proof for `strncmp` over exact NUL-terminated C strings. -/
theorem strncmp_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncmpSpec p1 p2 dq1 dq2 s1 s2 n) :=
  strncmp_padded_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 [] [] n hMatch

/-- `AtomId`-parametric V4 proof for `strncmp` over `strncmpAtomOf id`. -/
theorem strncmp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncmpAtomOf id) pl) (strncmpSpec p1 p2 dq1 dq2 s1 s2 n) :=
  strncmp_codeAtom_ok onExit (strncmpAtomOf id) pl p1 p2 dq1 dq2 s1 s2 n (matches_strncmpAtomOf id)

/-- Symbol-address V4 proof for `strncmp` over any matching `CodeAtom`. -/
theorem strncmp_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx (strncmpSpec p1 p2 dq1 dq2 s1 s2 n) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strncmp_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 n hMatch)

/-- Symbol-address V4 proof for `strncmp` over `strncmpAtomOf id`. -/
theorem strncmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strncmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx (strncmpSpec p1 p2 dq1 dq2 s1 s2 n) :=
  strncmp_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 s1 s2 n (matches_strncmpAtomOf id)

/-- Arbitrary-`CodeAtom` V4 Shallow proof for raw-buffer `strncmp` (`n + 1` readable bytes each). -/
theorem strncmp_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncmpBufSpec p1 p2 dq1 dq2 bs1 bs2 n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncmp_ccTable
  let st := MemState.ofTwoImmut p1 dq1 bs1 p2 dq2 bs2
  let mem := ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], exits := [] })
    (callSpec := strncmpV4Spec p1 p2 n
      (n + 1 ≤ bs1.length ∧ n + 1 ≤ bs2.length ∧
        p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64)
      mem ((pureStrncmpVal n bs1 bs2).zeroExtend 64))
    (pre := fun args w => w.mem = st ∧
      (n + 1 ≤ bs1.length ∧ n + 1 ≤ bs2.length ∧
        p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64) ∧
      (p1 = p2 → pureStrncmpVal n bs1 bs2 = 0#32) ∧
      ∃ x2 : BitVec 64, x2.toNat = n ∧ args = [.int .w64 p1, .int .w64 p2, .int .w64 x2])
    (exitPost := fun _ _ _ => False)
    rfl rfl rfl
    (strncmp_lowerSound onExit (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun args => by
      dsimp only [strncmpV4Spec]
      split
      · rename_i x0 x1 x2
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, hlen1, hlen2, hb1, hb2⟩ => ?_
        subst x0; subst x1
        refine Entails.trans (ptsTo_agree_prefix_if_eq (by omega) (by omega)) ?_
        refine pure_sepConj_elim_left fun hAgree => ?_
        have hSelf : p1 = p2 → pureStrncmpVal n bs1 bs2 = 0#32 := fun hp => by
          have htk := congrArg (List.take n) (hAgree hp)
          rw [List.take_take, List.take_take,
              Nat.min_eq_left (by omega : n ≤ min bs1.length bs2.length)] at htk
          exact pureStrncmpVal_of_prefix_eq n bs1 bs2 htk
        refine Entails.trans ?_ (sepExists_intro _ (⟨st, ()⟩ : WorldState Unit))
        refine pure_sepConj_intro_left ⟨rfl, ⟨hlen1, hlen2, hb1, hb2⟩, hSelf, x2, hn, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofTwoImmut]
        exact Entails.refl _
      · exact pure_elim False.elim)
    (fun args0 ab args w F ⟨hwm, ⟨hlen1, hlen2, hb1, hb2⟩, hSelf, x2, hn, hargs⟩ hExit => by
      have hs1 : st.readSlice ⟨0, 0, bs1.length⟩ = bs1 := by
        simp [st, MemState.ofTwoImmut, MemState.readSlice]
      have hs2 : st.readSlice ⟨1, 0, bs2.length⟩ = bs2 := by
        simp [st, MemState.ofTwoImmut, MemState.readSlice]
      have hLift := strncmp_regionLift (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        (post := fun rets => (strncmpV4Spec p1 p2 n
          (n + 1 ≤ bs1.length ∧ n + 1 ≤ bs2.length ∧
            p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64)
          mem ((pureStrncmpVal n bs1 bs2).zeroExtend 64)).post args0 rets)
        (onExit := fun out _ => onExit out)
        (st := st) (oid1 := 0) (oid2 := 1)
        (o1 := ⟨.immut dq1, ⟨p1, bs1.length⟩⟩) (o2 := ⟨.immut dq2, ⟨p2, bs2.length⟩⟩)
        (off1 := 0) (off2 := 0) (len1 := bs1.length) (len2 := bs2.length) (n := n)
        (MemState.wellSized_ofTwoImmut p1 dq1 bs1 p2 dq2 bs2)
        rfl rfl hb1 hb2 (Nat.zero_add _ ▸ Nat.le_refl _) (Nat.zero_add _ ▸ Nat.le_refl _)
        (by omega) (by omega)
        (fun _ _ hkn _ => by omega) (fun _ _ hkn _ => by omega)
        (fun hp => by rw [hs1, hs2]; exact hSelf (by simpa [BitVec.add_zero] using hp))
        (by
          dsimp only [strncmpV4Spec]; rw [hs1, hs2, interp_ofTwoImmut]
          exact pure_sepConj_intro_left rfl (Entails.refl _))
      exact hLift args w F ⟨hwm, x2, hn, by simpa [BitVec.add_zero] using hargs⟩ hExit)

/-- `AtomId`-parametric V4 proof for raw-buffer `strncmp` over `strncmpAtomOf id`. -/
theorem strncmp_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncmpAtomOf id) pl) (strncmpBufSpec p1 p2 dq1 dq2 bs1 bs2 n) :=
  strncmp_buf_codeAtom_ok onExit (strncmpAtomOf id) pl p1 p2 dq1 dq2 bs1 bs2 n
    (matches_strncmpAtomOf id)

/-- Symbol-address V4 proof for raw-buffer `strncmp` over any matching `CodeAtom`. -/
theorem strncmp_buf_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx (strncmpBufSpec p1 p2 dq1 dq2 bs1 bs2 n) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strncmp_buf_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 bs1 bs2 n hMatch)

/-- Symbol-address V4 proof for raw-buffer `strncmp` over `strncmpAtomOf id`. -/
theorem strncmp_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strncmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx (strncmpBufSpec p1 p2 dq1 dq2 bs1 bs2 n) :=
  strncmp_buf_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 bs1 bs2 n (matches_strncmpAtomOf id)

/-- Same-buffer NUL-terminated `strncmp` proof over any matching `CodeAtom`. -/
theorem strncmp_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncmpSameBufSpec base dq buf off1 off2 s1 s2 n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncmp_ccTable
  let st := MemState.ofSingleImmut base dq buf
  let p1 := base + BitVec.ofNat 64 off1
  let p2 := base + BitVec.ofNat 64 off2
  let extra := 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
    off1 + s1.length + 1 ≤ buf.length ∧ off2 + s2.length + 1 ≤ buf.length ∧
    buf.extract off1 (off1 + s1.length + 1) = s1 ++ [0#8] ∧
    buf.extract off2 (off2 + s2.length + 1) = s2 ++ [0#8] ∧
    base.toNat + buf.length ≤ 2 ^ 64
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], exits := [] })
    (callSpec := strncmpV4Spec p1 p2 n extra (ptsTo base dq buf)
      ((pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64))
    (pre := fun args w => w.mem = st ∧ extra ∧
      ∃ x2 : BitVec 64, x2.toNat = n ∧ args = [.int .w64 p1, .int .w64 p2, .int .w64 x2])
    (exitPost := fun _ _ _ => False)
    rfl rfl rfl
    (strncmp_lowerSound onExit (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun args => by
      dsimp only [strncmpV4Spec]
      split
      · rename_i x0 x1 x2
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, hex⟩ => ?_
        subst x0; subst x1
        refine Entails.trans ?_ (sepExists_intro _ (⟨st, ()⟩ : WorldState Unit))
        refine pure_sepConj_intro_left ⟨rfl, hex, x2, hn, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofSingleImmut]
        exact Entails.refl _
      · exact pure_elim False.elim)
    (fun args0 ab args w F ⟨hwm, ⟨hno1, hno2, hb1, hb2, hex1, hex2, hnw⟩, x2, hn, hargs⟩ hExit => by
      have hs1 : st.readSlice ⟨0, off1, s1.length + 1⟩ = s1 ++ [0#8] := by
        rw [← hex1, Nat.add_assoc, extract_add_eq_readSlice]; rfl
      have hs2 : st.readSlice ⟨0, off2, s2.length + 1⟩ = s2 ++ [0#8] := by
        rw [← hex2, Nat.add_assoc, extract_add_eq_readSlice]; rfl
      have hEqVal : pureStrncmpVal n (st.readSlice ⟨0, off1, s1.length + 1⟩)
          (st.readSlice ⟨0, off2, s2.length + 1⟩) = pureStrcmpVal (s1.take n) (s2.take n) := by
        rw [hs1, hs2]; exact pureStrncmpVal_nulTerm_eq n s1 s2 [] [] hno1 hno2
      have hSelf : p1 = p2 → pureStrncmpVal n (st.readSlice ⟨0, off1, s1.length + 1⟩)
          (st.readSlice ⟨0, off2, s2.length + 1⟩) = 0#32 := fun hp => by
        rw [hEqVal]
        have hoff : off1 = off2 := off_eq_of_base_add_eq (by omega) (by omega) hnw hp
        subst hoff
        have hAgree : (s1 ++ [0#8]).take (min (s1 ++ [0#8]).length (s2 ++ [0#8]).length) =
            (s2 ++ [0#8]).take (min (s1 ++ [0#8]).length (s2 ++ [0#8]).length) := by
          have hl1 : (s1 ++ [0#8]).length = s1.length + 1 := by simp
          have hl2 : (s2 ++ [0#8]).length = s2.length + 1 := by simp
          rw [hl1, hl2, ← hex1, ← hex2, Nat.add_assoc, extract_add_eq_readSlice,
              Nat.add_assoc, extract_add_eq_readSlice]
          simp only [readSlice, List.take_take]
          congr 1; omega
        rw [eq_of_nulTerm_prefix_agree hno1 hno2 hAgree, pureStrcmpVal_self]
      have hLift := strncmp_regionLift (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        (post := fun rets => (strncmpV4Spec p1 p2 n extra (ptsTo base dq buf)
          ((pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64)).post args0 rets)
        (onExit := fun out _ => onExit out)
        (st := st) (oid1 := 0) (oid2 := 0)
        (o1 := ⟨.immut dq, ⟨base, buf.length⟩⟩) (o2 := ⟨.immut dq, ⟨base, buf.length⟩⟩)
        (off1 := off1) (off2 := off2) (len1 := s1.length + 1) (len2 := s2.length + 1) (n := n)
        (MemState.wellSized_ofSingleImmut base dq buf)
        rfl rfl hnw hnw (by omega) (by omega) (by omega) (by omega)
        (fun k hk _ hnz => by
          have := nulTerm_idx_lt_of_ne_zero (by simp; omega) (by simpa [hs1] using hnz)
          omega)
        (fun k hk _ hnz => by
          have := nulTerm_idx_lt_of_ne_zero (by simp; omega) (by simpa [hs2] using hnz)
          omega)
        hSelf
        (by
          dsimp only [strncmpV4Spec]; rw [hEqVal, interp_ofSingleImmut]
          exact pure_sepConj_intro_left rfl (Entails.refl _))
      exact hLift args w F ⟨hwm, x2, hn, hargs⟩ hExit)

/-- Same-buffer NUL-terminated `strncmp` proof over `strncmpAtomOf id`. -/
theorem strncmp_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncmpAtomOf id) pl) (strncmpSameBufSpec base dq buf off1 off2 s1 s2 n) :=
  strncmp_same_buf_codeAtom_ok onExit (strncmpAtomOf id) pl base dq buf off1 off2 s1 s2 n
    (matches_strncmpAtomOf id)

/-- Same-buffer raw-slice `strncmp` proof over any matching `CodeAtom`. -/
theorem strncmp_buf_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncmpBufSameBufSpec base dq buf off1 off2 n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncmp_ccTable
  let st := MemState.ofSingleImmut base dq buf
  let p1 := base + BitVec.ofNat 64 off1
  let p2 := base + BitVec.ofNat 64 off2
  let extra := off1 + n + 1 ≤ buf.length ∧ off2 + n + 1 ≤ buf.length ∧ base.toNat + buf.length ≤ 2 ^ 64
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], exits := [] })
    (callSpec := strncmpV4Spec p1 p2 n extra (ptsTo base dq buf)
      ((pureStrncmpVal n (buf.extract off1 (off1 + n)) (buf.extract off2 (off2 + n))).zeroExtend 64))
    (pre := fun args w => w.mem = st ∧ extra ∧
      ∃ x2 : BitVec 64, x2.toNat = n ∧ args = [.int .w64 p1, .int .w64 p2, .int .w64 x2])
    (exitPost := fun _ _ _ => False)
    rfl rfl rfl
    (strncmp_lowerSound onExit (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun args => by
      dsimp only [strncmpV4Spec]
      split
      · rename_i x0 x1 x2
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, hex⟩ => ?_
        subst x0; subst x1
        refine Entails.trans ?_ (sepExists_intro _ (⟨st, ()⟩ : WorldState Unit))
        refine pure_sepConj_intro_left ⟨rfl, hex, x2, hn, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofSingleImmut]
        exact Entails.refl _
      · exact pure_elim False.elim)
    (fun args0 ab args w F ⟨hwm, ⟨hb1, hb2, hnw⟩, x2, hn, hargs⟩ hExit => by
      have hs1 : st.readSlice ⟨0, off1, n + 1⟩ = buf.extract off1 (off1 + (n + 1)) := by
        rw [extract_add_eq_readSlice]; rfl
      have hs2 : st.readSlice ⟨0, off2, n + 1⟩ = buf.extract off2 (off2 + (n + 1)) := by
        rw [extract_add_eq_readSlice]; rfl
      have hEqVal : pureStrncmpVal n (st.readSlice ⟨0, off1, n + 1⟩)
          (st.readSlice ⟨0, off2, n + 1⟩) =
          pureStrncmpVal n (buf.extract off1 (off1 + n)) (buf.extract off2 (off2 + n)) := by
        rw [hs1, hs2, pureStrncmpVal_eq_take, take_extract_succ, take_extract_succ]
      have hSelf : p1 = p2 → pureStrncmpVal n (st.readSlice ⟨0, off1, n + 1⟩)
          (st.readSlice ⟨0, off2, n + 1⟩) = 0#32 := fun hp => by
        have hoff : off1 = off2 := off_eq_of_base_add_eq (by omega) (by omega) hnw hp
        subst hoff; exact pureStrncmpVal_self n _
      have hLift := strncmp_regionLift (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        (post := fun rets => (strncmpV4Spec p1 p2 n extra (ptsTo base dq buf)
          ((pureStrncmpVal n (buf.extract off1 (off1 + n))
            (buf.extract off2 (off2 + n))).zeroExtend 64)).post args0 rets)
        (onExit := fun out _ => onExit out)
        (st := st) (oid1 := 0) (oid2 := 0)
        (o1 := ⟨.immut dq, ⟨base, buf.length⟩⟩) (o2 := ⟨.immut dq, ⟨base, buf.length⟩⟩)
        (off1 := off1) (off2 := off2) (len1 := n + 1) (len2 := n + 1) (n := n)
        (MemState.wellSized_ofSingleImmut base dq buf)
        rfl rfl hnw hnw (by omega) (by omega) (by omega) (by omega)
        (fun _ _ hkn _ => by omega) (fun _ _ hkn _ => by omega)
        hSelf
        (by
          dsimp only [strncmpV4Spec]; rw [hEqVal, interp_ofSingleImmut]
          exact pure_sepConj_intro_left rfl (Entails.refl _))
      exact hLift args w F ⟨hwm, x2, hn, hargs⟩ hExit)

/-- Same-buffer raw-slice `strncmp` proof over `strncmpAtomOf id`. -/
theorem strncmp_buf_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncmpAtomOf id) pl) (strncmpBufSameBufSpec base dq buf off1 off2 n) :=
  strncmp_buf_same_buf_codeAtom_ok onExit (strncmpAtomOf id) pl base dq buf off1 off2 n
    (matches_strncmpAtomOf id)

/-- Zero-memory self-alias fast path `strncmp(p, p, n) = 0` over any matching `CodeAtom`. -/
theorem strncmp_self_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p : BitVec 64) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncmpSelfSpec p n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncmp_ccTable
  let st : MemState := { origins := [], bytes := fun _ => [] }
  have hInterp : interp (L := AtomSep.IPM.instIpmLogicAtomSep) st = emp := rfl
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 7], exits := [] })
    (callSpec := strncmpSelfV4Spec p n)
    (pre := fun args w => w.mem = st ∧ ∃ x2 : BitVec 64, x2.toNat = n ∧
      args = [.int .w64 p, .int .w64 p, .int .w64 x2])
    (exitPost := fun _ _ _ => False)
    rfl rfl rfl
    (strncmp_lowerSound onExit (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (fun args => by
      dsimp only [strncmpSelfV4Spec]
      split
      · rename_i x0 x1 x2
        refine pure_elim fun ⟨hx0, hx1, hn⟩ => ?_
        subst x0; subst x1
        refine Entails.trans ?_ (sepExists_intro _ (⟨st, ()⟩ : WorldState Unit))
        refine pure_sepConj_intro_left ⟨rfl, x2, hn, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), hInterp]
        exact Entails.refl _
      · exact pure_elim False.elim)
    (fun _ _ args w F ⟨hwm, x2, _, hargs⟩ _ => by
      simp only [arm64_logic_entails, arm64_logic_sepConj]
      subst hargs
      wp_erased_steps; v4_condBr
      rw [ite_eq_left (by simp)]
      v4_step_all
      exact ret_val_world hwm (b := 0#64)
        (by dsimp only [strncmpSelfV4Spec]; exact pure_intro rfl) (by decide))

/-- Zero-memory self-alias fast path `strncmp(p, p, n) = 0` over `strncmpAtomOf id`. -/
theorem strncmp_self_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p : BitVec 64) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncmpAtomOf id) pl) (strncmpSelfSpec p n) :=
  strncmp_self_codeAtom_ok onExit (strncmpAtomOf id) pl p n (matches_strncmpAtomOf id)

end

end VerifiedLibraries.Musl
