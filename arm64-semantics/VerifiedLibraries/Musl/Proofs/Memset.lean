/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.Musl.Generated.MemsetV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# Musl `memset` Proof (`VerifiedLibraries.Musl.Proofs.Memset`)

Verifies `memsetAtom` (size-tiered 1/2/4/8/16-byte overlapping stores for `n ≤ 32` and aligned
16-byte `stp` loop for `n > 32`) against `memsetSpec` and `memsetUninitSpec` using ProofLib V4's
shallow layer (`Origins` / `MemState.ofSingleMut`, `wpOps_store_world_erased`,
`Shallow.RegionLiftTerm` `regionLiftTerm_loop`, and `wp_erased_*`) over the out-of-source
generated `NoTpidr` certificate (`Generated/MemsetV4`), and registers `@[fn_spec "memset"]`
contracts.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Generated.MemsetV4
open VerifiedLibraries.Musl.Proofs

/-! ## 1. Pure Byte, BitVec, & Shallow Helpers -/

private def rep8 (b : BitVec 8) : BitVec 64 :=
  b.zeroExtend 64 * 0x0101010101010101#64

private theorem replicate_append_eq {α : Type} (m k : Nat) (x : α) :
    List.replicate m x ++ List.replicate k x = List.replicate (m + k) x := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, Nat.succ_add, ih]

private theorem spliceBytes_take_replicate {bs : Bytes} {covered off k : Nat} {b : BitVec 8}
    (hpref : bs.take covered = List.replicate covered b)
    (hoff : off ≤ covered) (hbnd : off + k ≤ bs.length) :
    (spliceBytes bs off k (List.replicate k b)).take (off + k) = List.replicate (off + k) b := by
  have htake : bs.take off = List.replicate off b := by
    have h := congrArg (List.take off) hpref
    simpa [List.take_take, Nat.min_eq_left hoff, List.take_replicate] using h
  simp only [spliceBytes]
  have hlen1 : (bs.take off).length = off := by simp [Nat.le_trans (Nat.le_add_right off k) hbnd]
  have hlen2 : (bs.take off ++ List.replicate k b).length = off + k := by simp [hlen1]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      htake, replicate_append_eq]

private theorem bv64_add_ofNat_add (dst : BitVec 64) (a b : Nat) :
    dst + BitVec.ofNat 64 a + BitVec.ofNat 64 b = dst + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_ofNat_succ_sub_one (k : Nat) :
    BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem bv64_ofNat_add2_ne_one {k : Nat} (hlt : k + 2 < 2 ^ 64) :
    (BitVec.ofNat 64 (k + 2) != 1#64) = true := by
  apply bne_iff_ne.mpr
  intro heq
  have htn := congrArg BitVec.toNat heq
  simp [Nat.mod_eq_of_lt hlt] at htn

private theorem bv64_add_neg_ofNat (dst n : BitVec 64) {k : Nat} (hk : k ≤ n.toNat) :
    dst + n + (0#64 - BitVec.ofNat 64 k) = dst + BitVec.ofNat 64 (n.toNat - k) := by
  have hsub : n + (0#64 - BitVec.ofNat 64 k) = BitVec.ofNat 64 (n.toNat - k) := by
    apply BitVec.eq_of_toNat_eq
    have hn : n.toNat < 2 ^ 64 := n.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [BitVec.add_assoc, hsub]

private theorem bv64_and_ff (c : BitVec 64) :
    c &&& 0xff#64 = (c.truncate 8).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hMask : ∀ j : Fin 64, (0xff#64).getLsbD j.val = decide (j.val < 8) := by decide
  rw [BitVec.getLsbD_and, hMask ⟨i, hi⟩]
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8 <;> simp [h8]

private theorem bv32_and_ff (c : BitVec 64) :
    c.truncate 32 &&& 0xff#32 = (c.truncate 8).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hMask : ∀ j : Fin 32, (0xff#32).getLsbD j.val = decide (j.val < 8) := by decide
  rw [BitVec.getLsbD_and, hMask ⟨i, hi⟩]
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8 <;> simp [h8]

private theorem bv64_zext32_trunc32_and_ff (c : BitVec 64) :
    (c.truncate 32).zeroExtend 64 &&& 0xff#64 = (c.truncate 8).zeroExtend 64 := by
  rw [bv64_and_ff]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth]
  have h32 : i < 32 := by omega
  have h64 : i < 64 := by omega
  simp [hi, h32, h64]

private theorem val_encodeLE_w8_trunc (c : BitVec 64) :
    Val.encodeLE .w8 (.int .w8 (c.truncate 8)) = List.replicate 1 (c.truncate 8) := rfl

private theorem val_encodeLE_w16_bfi (c : BitVec 64) :
    Val.encodeLE .w16 (.int .w16 ((bvInsertBits 8 8 (c.truncate 32) (c.truncate 32)).truncate 16)) =
      List.replicate 2 (c.truncate 8) := by
  rw [val_encodeLE_w16]
  simp only [AsmCore.leBytes16, List.replicate_succ, List.replicate_zero, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and, Nat.zero_add, BitVec.truncate, BitVec.getLsbD_setWidth,
      show i < 16 by omega]
    rw [bvInsertBits_getLsbD (hi := by omega)]
    simp only [show ¬ (8 ≤ i ∧ i < 8 + 8) by omega, ↓reduceIte, BitVec.getLsbD_setWidth,
      show i < 32 by omega, decide_true, Bool.true_and]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and, BitVec.truncate, BitVec.getLsbD_setWidth,
      show 8 + i < 16 by omega]
    rw [bvInsertBits_getLsbD (hi := by omega)]
    simp only [show 8 ≤ 8 + i ∧ 8 + i < 8 + 8 by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
      BitVec.getLsbD_setWidth, show i < 32 by omega, decide_true, Bool.true_and]

private theorem leBytes32_rep4 : ∀ b : BitVec 8,
    AsmCore.leBytes32 (b.zeroExtend 32 * 0x01010101#32) = List.replicate 4 b := by
  decide

private theorem leBytes64_rep8 : ∀ b : BitVec 8,
    AsmCore.leBytes64 (rep8 b) = List.replicate 8 b := by
  decide

private theorem val_encodeLE_w32_rep4 (c : BitVec 64) :
    Val.encodeLE .w32 (.int .w32 ((c.truncate 32 &&& 0xff#32) * 0x01010101#32)) =
      List.replicate 4 (c.truncate 8) := by
  rw [bv32_and_ff, val_encodeLE_w32, leBytes32_rep4]

private theorem val_encodeLE_w64_rep8 (b : BitVec 8) :
    Val.encodeLE .w64 (.int .w64 (rep8 b)) = List.replicate 8 b := by
  rw [val_encodeLE_w64, leBytes64_rep8]

private theorem bv64_align16 (dst : BitVec 64) :
    dst &&& 0xfffffffffffffff0#64 = dst - BitVec.ofNat 64 (dst.toNat % 16) := by
  have hshift : dst &&& 0xfffffffffffffff0#64 = (dst >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hMask : ∀ j : Fin 64, (0xfffffffffffffff0#64).getLsbD j.val = decide (4 ≤ j.val) := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      hMask ⟨i, hi⟩, hi, decide_true, Bool.true_and]
    by_cases h4 : 4 ≤ i
    · simp [h4]
    · simp [h4]
  rw [hshift]
  apply BitVec.eq_of_toNat_eq
  have hdst : dst.toNat < 2 ^ 64 := dst.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv64_align16_add16 (dst : BitVec 64) :
    (dst &&& 0xfffffffffffffff0#64) + 0x10#64 = dst + BitVec.ofNat 64 (16 - dst.toNat % 16) := by
  rw [bv64_align16]
  apply BitVec.eq_of_toNat_eq
  have hdst : dst.toNat < 2 ^ 64 := dst.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv64_loop_count (dst n : BitVec 64) (hgt : 32 < n.toNat) :
    ((dst + n - (dst &&& 0xfffffffffffffff0#64)) - 0x11#64) >>> 4 =
      BitVec.ofNat 64 ((n.toNat + dst.toNat % 16 - 17) / 16) := by
  rw [bv64_align16]
  have hdst : dst.toNat < 2 ^ 64 := dst.isLt
  have hn : n.toNat < 2 ^ 64 := n.isLt
  have hdiff : dst + n - (dst - BitVec.ofNat 64 (dst.toNat % 16)) =
      n + BitVec.ofNat 64 (dst.toNat % 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hdiff]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem interp_singleMut_eq {st : MemState} {dst : BitVec 64} {len : Nat}
    (horig : st.origins = [some ⟨.mut, ⟨dst, len⟩⟩]) :
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) st = ptsTo dst .full (st.readOrigin 0) := by
  simp only [interp, horig, interpFrom, Kind.dq, MemState.readOrigin,
    ipm_atomsep_sepConj, ipm_atomsep_emp, ipm_atomsep_ptsTo, sepConj_emp]

/-- Single-origin replicated-byte store stepper over `WorldState Unit`. -/
private theorem wpOps_store_rep_world
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {mw : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {w : WorldState Unit} {F : SepProp}
    {dst n : BitVec 64} {b : BitVec 8} {covered off : Nat}
    (hNoWrap : dst.toNat + n.toNat ≤ 2 ^ 64)
    (horig : w.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩])
    (hws : w.mem.WellSized)
    (hpref : (w.mem.readOrigin 0).take covered = List.replicate covered b)
    (hoff : off ≤ covered)
    (hbnd : off + mw.bytes ≤ n.toNat)
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 off)
    (hVal : Val.encodeLE mw (envGet env valVar) = List.replicate mw.bytes b)
    (hCont : ∀ w' : WorldState Unit,
      w'.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩] →
      w'.mem.WellSized →
      (w'.mem.readOrigin 0).take (off + mw.bytes) = List.replicate (off + mw.bytes) b →
      (interpWorld (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w' ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest env k) :
    (interpWorld (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit
        (.store mw addrVar valVar :: rest) env k := by
  let s : Slice := ⟨0, off, mw.bytes⟩
  have hWr : Writable w.mem.origins s :=
    ⟨⟨.mut, ⟨dst, n.toNat⟩⟩, by simp [horig, s], rfl, hNoWrap, by dsimp [s]; omega⟩
  have hRes : Resolves w.mem.origins (envGet env addrVar).as64 mw.bytes s :=
    ⟨rfl, ⟨.mut, ⟨dst, n.toNat⟩⟩, by simp [horig, s], hNoWrap, by dsimp [s]; omega, hAddr⟩
  refine wpOps_store_world_erased hWr hRes hws ?_
  let w' := w.withMem (w.mem.writeSlice s (Val.encodeLE mw (envGet env valVar)))
  have horig' : w'.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩] := horig
  have hws' : w'.mem.WellSized :=
    wellSized_writeSlice hws (by rw [hVal, List.length_replicate]) fun o ho => by
      simp [horig, s] at ho; subst ho; dsimp [s]; omega
  have hlen0 : (w.mem.bytes 0).length = n.toNat := hws 0 ⟨.mut, ⟨dst, n.toNat⟩⟩ (by simp [horig])
  have hpref' : (w'.mem.readOrigin 0).take (off + mw.bytes) = List.replicate (off + mw.bytes) b := by
    change (spliceBytes (w.mem.bytes 0) off mw.bytes (Val.encodeLE mw (envGet env valVar))).take
      (off + mw.bytes) = _
    rw [hVal]
    exact spliceBytes_take_replicate hpref hoff (by omega)
  exact hCont w' horig' hws' hpref'

/-- Reduce a projected `(L2.dceBlock ...).term` and step `wpTerm` (also stepping `wpOps []`). -/
local macro "step_l2_term" : tactic =>
  `(tactic| (
    rw [← arm64_logic_entails]
    try refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    first
    | refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := arm64V4Arch) ?_
    | refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
    | refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    simp only [envGetList, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      L2.cmpPredInvert, evalCorePureOp, evalCmpPred, argAt, Val.asInt_int, Val.asBool,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map,
      envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Val.encodeLE, W.bits, Nat.reduceAdd, arm64_logic_entails, arm64_logic_sepConj]))

/-! ## 2. V4 Specification & Modular Block Proofs of `memset_l2` -/

private def memsetV4Spec (oldBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 _, .int .w64 n] =>
        ⌜oldBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsTo dst .full oldBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 c, .int .w64 n], [.int .w64 ret] =>
        ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜ret = dst⌝
    | _, _ => ⌜False⌝

private abbrev memsetUnitSpec : ShallowState Unit SepProp :=
  ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)

private abbrev memsetPost (oldBs : List (BitVec 8)) (dst c n : BitVec 64) : List Val → SepProp :=
  fun rets => (memsetV4Spec oldBs).post [.int .w64 dst, .int .w64 c, .int .w64 n] rets

private theorem memset_finish_ret {oldBs : List (BitVec 8)} {dst c n : BitVec 64}
    {w : WorldState Unit} {F : SepProp}
    (horig : w.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩])
    (hws : w.mem.WellSized)
    (hfull : (w.mem.readOrigin 0).take n.toNat = List.replicate n.toNat (c.truncate 8)) :
    (interpWorld memsetUnitSpec w ∗ F) ⊢ memsetPost oldBs dst c n [.int .w64 dst] := by
  have hlen : (w.mem.readOrigin 0).length = n.toNat :=
    hws 0 ⟨.mut, ⟨dst, n.toNat⟩⟩ (by simp [horig])
  have hbytes : w.mem.readOrigin 0 = List.replicate n.toNat (c.truncate 8) := by
    rw [← List.take_of_length_le (Nat.le_of_eq hlen), hfull]
  simp only [memsetPost, memsetV4Spec, memsetUnitSpec, interpWorld, ShallowState.unit,
    ipm_atomsep_sepConj, ipm_atomsep_emp, sepConj_emp]
  change (interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ F) ⊢ _
  rw [interp_singleMut_eq horig, hbytes]
  exact Entails.trans (sepConj_elim_left _ F) (pure_sepConj_intro_right trivial (Entails.refl _))

-- Block 13: `ret [dst]`
private theorem memset_blk13
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {oldBs : List (BitVec 8)} {dst c n : BitVec 64} {w : WorldState Unit} {F : SepProp}
    (horig : w.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩])
    (hws : w.mem.WellSized)
    (hfull : (w.mem.readOrigin 0).take n.toNat = List.replicate n.toNat (c.truncate 8)) :
    (interpWorld memsetUnitSpec w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memset_l2 ab
        (memsetPost oldBs dst c n) (memsetPost oldBs dst c n) onExit 13 [.int .w64 dst] := by
  wp_erased_steps; step_l2_term
  exact memset_finish_ret horig hws hfull

-- Block 12: `1 ≤ n ≤ 2` (two 1-byte stores, then `br 13`)
private theorem memset_blk12
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {oldBs : List (BitVec 8)} {dst c n : BitVec 64} {w : WorldState Unit} {F : SepProp}
    (hNoWrap : dst.toNat + n.toNat ≤ 2 ^ 64)
    (hlo : 1 ≤ n.toNat) (hhi : n.toNat ≤ 2)
    (horig : w.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩]) (hws : w.mem.WellSized) :
    (interpWorld memsetUnitSpec w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memset_l2 ab
        (memsetPost oldBs dst c n) (memsetPost oldBs dst c n) onExit
        12 [.int .w64 dst, .int .w64 c, .int .w64 n] := by
  wp_erased_steps
  refine wpOps_store_rep_world hNoWrap horig hws (covered := 0) (off := 0) (b := c.truncate 8)
    (by simp) (by omega) (by dsimp [MemW.bytes]; omega) (by simp [envGet])
    (val_encodeLE_w8_trunc c) fun w1 horig1 hws1 hpref1 => ?_
  wp_erased_steps
  refine wpOps_store_rep_world hNoWrap horig1 hws1 (covered := 1) (off := n.toNat - 1) (b := c.truncate 8)
    hpref1 (by omega) (by dsimp [MemW.bytes]; omega)
    (by simpa [envGet, Val.as64, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux] using
          bv64_add_neg_ofNat dst n (k := 1) (by omega))
    (val_encodeLE_w8_trunc c) fun w2 horig2 hws2 hpref2 => ?_
  step_l2_term
  have hfull : (w2.mem.readOrigin 0).take n.toNat = List.replicate n.toNat (c.truncate 8) := by
    simpa [MemW.bytes, show n.toNat - 1 + 1 = n.toNat by omega] using hpref2
  exact memset_blk13 horig2 hws2 hfull

-- Block 10: `3 ≤ n ≤ 4` (two 2-byte stores via `bfi`, then `ret`)
private theorem memset_blk10
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {oldBs : List (BitVec 8)} {dst c n : BitVec 64} {w : WorldState Unit} {F : SepProp}
    (hNoWrap : dst.toNat + n.toNat ≤ 2 ^ 64)
    (hlo : 3 ≤ n.toNat) (hhi : n.toNat ≤ 4)
    (horig : w.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩]) (hws : w.mem.WellSized) :
    (interpWorld memsetUnitSpec w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memset_l2 ab
        (memsetPost oldBs dst c n) (memsetPost oldBs dst c n) onExit
        10 [.int .w64 dst, .int .w64 c, .int .w64 n] := by
  wp_erased_steps
  refine wpOps_store_rep_world hNoWrap horig hws (covered := 0) (off := 0) (b := c.truncate 8)
    (by simp) (by omega) (by dsimp [MemW.bytes]; omega) (by simp [envGet])
    (val_encodeLE_w16_bfi c) fun w1 horig1 hws1 hpref1 => ?_
  wp_erased_steps
  refine wpOps_store_rep_world hNoWrap horig1 hws1 (covered := 2) (off := n.toNat - 2) (b := c.truncate 8)
    hpref1 (by omega) (by dsimp [MemW.bytes]; omega)
    (by simpa [envGet, Val.as64] using bv64_add_neg_ofNat dst n (k := 2) (by omega))
    (val_encodeLE_w16_bfi c) fun w2 horig2 hws2 hpref2 => ?_
  step_l2_term
  have hfull : (w2.mem.readOrigin 0).take n.toNat = List.replicate n.toNat (c.truncate 8) := by
    simpa [MemW.bytes, show n.toNat - 2 + 2 = n.toNat by omega] using hpref2
  exact memset_finish_ret horig2 hws2 hfull

-- Block 11: `5 ≤ n ≤ 8` (two 4-byte stores, then `ret`)
private theorem memset_blk11
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {oldBs : List (BitVec 8)} {dst c n : BitVec 64} {w : WorldState Unit} {F : SepProp}
    (hNoWrap : dst.toNat + n.toNat ≤ 2 ^ 64)
    (hlo : 5 ≤ n.toNat) (hhi : n.toNat ≤ 8)
    (horig : w.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩]) (hws : w.mem.WellSized) :
    (interpWorld memsetUnitSpec w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memset_l2 ab
        (memsetPost oldBs dst c n) (memsetPost oldBs dst c n) onExit
        11 [.int .w64 dst, .int .w64 c, .int .w64 n] := by
  wp_erased_steps
  refine wpOps_store_rep_world hNoWrap horig hws (covered := 0) (off := 0) (b := c.truncate 8)
    (by simp) (by omega) (by dsimp [MemW.bytes]; omega) (by simp [envGet])
    (by simpa [envGet, BitVec.zero_or, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, W.bits,
          MemW.bytes] using val_encodeLE_w32_rep4 c) fun w1 horig1 hws1 hpref1 => ?_
  wp_erased_steps
  refine wpOps_store_rep_world hNoWrap horig1 hws1 (covered := 4) (off := n.toNat - 4) (b := c.truncate 8)
    hpref1 (by omega) (by dsimp [MemW.bytes]; omega)
    (by simpa [envGet, Val.as64] using bv64_add_neg_ofNat dst n (k := 4) (by omega))
    (by simpa [envGet, BitVec.zero_or, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, W.bits,
          MemW.bytes] using val_encodeLE_w32_rep4 c) fun w2 horig2 hws2 hpref2 => ?_
  step_l2_term
  have hfull : (w2.mem.readOrigin 0).take n.toNat = List.replicate n.toNat (c.truncate 8) := by
    simpa [MemW.bytes, show n.toNat - 4 + 4 = n.toNat by omega] using hpref2
  exact memset_finish_ret horig2 hws2 hfull

-- Block 14: `9 ≤ n ≤ 16` (two 8-byte stores, then `ret`)
private theorem memset_blk14
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {oldBs : List (BitVec 8)} {dst c n : BitVec 64} {w : WorldState Unit} {F : SepProp}
    (hNoWrap : dst.toNat + n.toNat ≤ 2 ^ 64)
    (hlo : 9 ≤ n.toNat) (hhi : n.toNat ≤ 16)
    (horig : w.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩]) (hws : w.mem.WellSized) :
    (interpWorld memsetUnitSpec w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memset_l2 ab
        (memsetPost oldBs dst c n) (memsetPost oldBs dst c n) onExit
        14 [.int .w64 dst, .int .w64 c, .int .w64 n] := by
  wp_erased_steps
  have hVal14 : Val.encodeLE .w64 (.int .w64 (((c.truncate 32).zeroExtend 64 &&& 0xff#64) * 0x0101010101010101#64)) =
      List.replicate 8 (c.truncate 8) := by
    rw [bv64_zext32_trunc32_and_ff]; exact val_encodeLE_w64_rep8 (c.truncate 8)
  refine wpOps_store_rep_world hNoWrap horig hws (covered := 0) (off := 0) (b := c.truncate 8)
    (by simp) (by omega) (by dsimp [MemW.bytes]; omega) (by simp [envGet])
    (by simpa [envGet, BitVec.zero_or, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, W.bits,
          MemW.bytes] using hVal14) fun w1 horig1 hws1 hpref1 => ?_
  wp_erased_steps
  refine wpOps_store_rep_world hNoWrap horig1 hws1 (covered := 8) (off := n.toNat - 8) (b := c.truncate 8)
    hpref1 (by omega) (by dsimp [MemW.bytes]; omega)
    (by simpa [envGet, Val.as64] using bv64_add_neg_ofNat dst n (k := 8) (by omega))
    (by simpa [envGet, BitVec.zero_or, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, W.bits,
          MemW.bytes] using hVal14) fun w2 horig2 hws2 hpref2 => ?_
  step_l2_term
  have hfull : (w2.mem.readOrigin 0).take n.toNat = List.replicate n.toNat (c.truncate 8) := by
    simpa [MemW.bytes, show n.toNat - 8 + 8 = n.toNat by omega] using hpref2
  exact memset_finish_ret horig2 hws2 hfull

-- Block 8: `17 ≤ n ≤ 32` (four 8-byte stores, then `ret`)
private theorem memset_blk8
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {oldBs : List (BitVec 8)} {dst c n : BitVec 64} {w : WorldState Unit} {F : SepProp}
    (hNoWrap : dst.toNat + n.toNat ≤ 2 ^ 64)
    (hlo : 17 ≤ n.toNat) (hhi : n.toNat ≤ 32)
    (horig : w.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩]) (hws : w.mem.WellSized) :
    (interpWorld memsetUnitSpec w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memset_l2 ab
        (memsetPost oldBs dst c n) (memsetPost oldBs dst c n) onExit
        8 [.int .w64 dst, .int .w64 c, .int .w64 n] := by
  wp_erased_steps
  have hVal8 : Val.encodeLE .w64 (.int .w64 ((c &&& 0xff#64) * 0x0101010101010101#64)) =
      List.replicate 8 (c.truncate 8) := by
    rw [bv64_and_ff]; exact val_encodeLE_w64_rep8 (c.truncate 8)
  refine wpOps_store_rep_world hNoWrap horig hws (covered := 0) (off := 0) (b := c.truncate 8)
    (by simp) (by omega) (by dsimp [MemW.bytes]; omega) (by simp [envGet])
    (by simpa [envGet, BitVec.zero_or, MemW.bytes] using hVal8) fun w1 horig1 hws1 hpref1 => ?_
  wp_erased_steps
  refine wpOps_store_rep_world hNoWrap horig1 hws1 (covered := 8) (off := 8) (b := c.truncate 8)
    hpref1 (by omega) (by dsimp [MemW.bytes]; omega) (by simp [envGet])
    (by simpa [envGet, BitVec.zero_or, MemW.bytes] using hVal8) fun w2 horig2 hws2 hpref2 => ?_
  wp_erased_steps
  have hAddrTail1 : dst + n + 0xfffffffffffffff0#64 = dst + BitVec.ofNat 64 (n.toNat - 16) :=
    bv64_add_neg_ofNat dst n (k := 16) (by omega)
  refine wpOps_store_rep_world hNoWrap horig2 hws2 (covered := 16) (off := n.toNat - 16) (b := c.truncate 8)
    hpref2 (by omega) (by dsimp [MemW.bytes]; omega) (by simpa [envGet, Val.as64] using hAddrTail1)
    (by simpa [envGet, BitVec.zero_or, MemW.bytes] using hVal8) fun w3 horig3 hws3 hpref3 => ?_
  wp_erased_steps
  have hAddrTail2 : dst + n + 0xfffffffffffffff0#64 + 8#64 = dst + BitVec.ofNat 64 (n.toNat - 8) := by
    rw [hAddrTail1, bv64_add_ofNat_add]; congr 2; omega
  refine wpOps_store_rep_world hNoWrap horig3 hws3 (covered := n.toNat - 8) (off := n.toNat - 8) (b := c.truncate 8)
    (by simpa [MemW.bytes, show n.toNat - 16 + 8 = n.toNat - 8 by omega] using hpref3)
    (by omega) (by dsimp [MemW.bytes]; omega) (by simpa [envGet, Val.as64] using hAddrTail2)
    (by simpa [envGet, BitVec.zero_or, MemW.bytes] using hVal8) fun w4 horig4 hws4 hpref4 => ?_
  step_l2_term
  have hfull : (w4.mem.readOrigin 0).take n.toNat = List.replicate n.toNat (c.truncate 8) := by
    simpa [MemW.bytes, show n.toNat - 8 + 8 = n.toNat by omega] using hpref4
  exact memset_finish_ret horig4 hws4 hfull

-- Block 3: `n > 32` tail epilogue (`covered ≥ n - 16` → two 8-byte stores at `n - 16`, `n - 8` → `ret`)
private theorem memset_blk3
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {oldBs : List (BitVec 8)} {dst c n : BitVec 64} {w : WorldState Unit} {F : SepProp}
    {covered : Nat}
    (hNoWrap : dst.toNat + n.toNat ≤ 2 ^ 64)
    (hgt : 32 < n.toNat) (hcov : n.toNat - 16 ≤ covered)
    (horig : w.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩]) (hws : w.mem.WellSized)
    (hpref : (w.mem.readOrigin 0).take covered = List.replicate covered (c.truncate 8)) :
    (interpWorld memsetUnitSpec w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memset_l2 ab
        (memsetPost oldBs dst c n) (memsetPost oldBs dst c n) onExit
        3 [.int .w64 dst, .int .w64 c, .int .w64 n] := by
  wp_erased_steps
  have hVal3 : Val.encodeLE .w64 (.int .w64 ((c &&& 0xff#64) * 0x0101010101010101#64)) =
      List.replicate 8 (c.truncate 8) := by
    rw [bv64_and_ff]; exact val_encodeLE_w64_rep8 (c.truncate 8)
  have hAddrTail1 : dst + n + 0xfffffffffffffff0#64 = dst + BitVec.ofNat 64 (n.toNat - 16) :=
    bv64_add_neg_ofNat dst n (k := 16) (by omega)
  refine wpOps_store_rep_world hNoWrap horig hws (covered := covered) (off := n.toNat - 16) (b := c.truncate 8)
    hpref (by omega) (by dsimp [MemW.bytes]; omega) (by simpa [envGet, Val.as64] using hAddrTail1)
    (by simpa [envGet, BitVec.zero_or, MemW.bytes] using hVal3) fun w1 horig1 hws1 hpref1 => ?_
  wp_erased_steps
  have hAddrTail2 : dst + n + 0xfffffffffffffff0#64 + 8#64 = dst + BitVec.ofNat 64 (n.toNat - 8) := by
    rw [hAddrTail1, bv64_add_ofNat_add]; congr 2; omega
  refine wpOps_store_rep_world hNoWrap horig1 hws1 (covered := n.toNat - 8) (off := n.toNat - 8) (b := c.truncate 8)
    (by simpa [MemW.bytes, show n.toNat - 16 + 8 = n.toNat - 8 by omega] using hpref1)
    (by omega) (by dsimp [MemW.bytes]; omega) (by simpa [envGet, Val.as64] using hAddrTail2)
    (by simpa [envGet, BitVec.zero_or, MemW.bytes] using hVal3) fun w2 horig2 hws2 hpref2 => ?_
  step_l2_term
  have hfull : (w2.mem.readOrigin 0).take n.toNat = List.replicate n.toNat (c.truncate 8) := by
    simpa [MemW.bytes, show n.toNat - 8 + 8 = n.toNat by omega] using hpref2
  exact memset_finish_ret horig2 hws2 hfull

-- Block 2: aligned 16-byte loop via `regionLiftTerm_loop`
private theorem memset_blk2_loop
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {oldBs : List (BitVec 8)} {dst c n : BitVec 64}
    (hNoWrap : dst.toNat + n.toNat ≤ 2 ^ 64)
    {off rem covered : Nat} {w : WorldState Unit} {F : SepProp}
    (hgt : 32 < n.toNat)
    (hhi : off + 16 * (rem + 1) ≤ n.toNat - 1)
    (hlo : n.toNat - 16 ≤ off + 16 * (rem + 1))
    (hcov : off ≤ covered)
    (horig : w.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩]) (hws : w.mem.WellSized)
    (hpref : (w.mem.readOrigin 0).take covered = List.replicate covered (c.truncate 8)) :
    (interpWorld memsetUnitSpec w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memset_l2 ab
        (memsetPost oldBs dst c n) (memsetPost oldBs dst c n) onExit
        2 [.int .w64 dst, .int .w64 c, .int .w64 n,
           .int .w64 (rep8 (c.truncate 8)),
           .int .w64 (BitVec.ofNat 64 (rem + 1)),
           .int .w64 (dst + BitVec.ofNat 64 off)] := by
  let b := c.truncate 8
  let post := memsetPost oldBs dst c n
  let loopInv : List Val → WorldState Unit → Prop := fun args w' =>
    32 < n.toNat ∧
    ∃ off' rem' cov' : Nat,
      args = [.int .w64 dst, .int .w64 c, .int .w64 n,
              .int .w64 (rep8 b),
              .int .w64 (BitVec.ofNat 64 (rem' + 1)),
              .int .w64 (dst + BitVec.ofNat 64 off')] ∧
      off' + 16 * (rem' + 1) ≤ n.toNat - 1 ∧
      n.toNat - 16 ≤ off' + 16 * (rem' + 1) ∧
      off' ≤ cov' ∧
      w'.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩] ∧
      w'.mem.WellSized ∧
      (w'.mem.readOrigin 0).take cov' = List.replicate cov' b
  let loopExit : RegionPost Unit := fun _ args w' =>
    32 < n.toNat ∧
    args = [.int .w64 dst, .int .w64 c, .int .w64 n] ∧
    w'.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩] ∧
    w'.mem.WellSized ∧
    ∃ cov', n.toNat - 16 ≤ cov' ∧
      (w'.mem.readOrigin 0).take cov' = List.replicate cov' b
  let loopMeas : List Val → WorldState Unit → Nat := fun args _ =>
    match args with | [_, _, _, _, remVal, _] => remVal.as64.toNat | _ => 0
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memset_l2 ab
      post post onExit memsetUnitSpec { entry := 2, bodyBlocks := [2], exits := [3] } loopInv loopExit := by
    refine regionLiftTerm_loop loopInv loopMeas loopExit fun m => ?_
    intro args w' F' ⟨hInv, hMeas⟩ hExit
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    rcases hInv with ⟨hgt', off', rem', cov', rfl, hhi', hlo', hcov', horig', hws', hpref'⟩
    have hnlt : n.toNat < 2 ^ 64 := n.isLt
    have hremLt : rem' + 1 < 2 ^ 64 := by omega
    have hm : m = rem' + 1 := by
      have h1 : (BitVec.ofNat 64 (rem' + 1)).toNat = rem' + 1 := by
        simp [Nat.mod_eq_of_lt hremLt]
      dsimp only [loopMeas, Val.as64] at hMeas; omega
    wp_erased_steps
    refine wpOps_store_rep_world hNoWrap horig' hws' (covered := cov') (off := off') (b := b)
      hpref' hcov' (by dsimp [MemW.bytes]; omega) (by simp [envGet])
      (val_encodeLE_w64_rep8 b) fun w1 horig1 hws1 hpref1 => ?_
    wp_erased_steps
    refine wpOps_store_rep_world hNoWrap horig1 hws1 (covered := off' + 8) (off := off' + 8) (b := b)
      hpref1 (by omega) (by dsimp [MemW.bytes]; omega)
      (by simp [envGet])
      (val_encodeLE_w64_rep8 b) fun w2 horig2 hws2 hpref2 => ?_
    wp_erased_steps; step_l2_term
    have hpref2' : (w2.mem.readOrigin 0).take (off' + 16) = List.replicate (off' + 16) b := by
      simpa [MemW.bytes, show off' + 8 + 8 = off' + 16 by omega] using hpref2
    cases rem' with
    | zero =>
      simp only [Nat.zero_add, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact hExit 3 [.int .w64 dst, .int .w64 c, .int .w64 n] w2 (by simp)
        (Or.inr ⟨by simp, hgt', rfl, horig2, hws2, off' + 16, by omega, hpref2'⟩)
    | succ rem'' =>
      simp only [bv64_ofNat_add2_ne_one (k := rem'') (by omega), ↓reduceIte,
        bv64_ofNat_succ_sub_one (rem'' + 1), bv64_add_ofNat_add dst off' 16]
      refine hExit 2 _ w2 (by simp)
        (Or.inl ⟨rfl, ⟨hgt', off' + 16, rem'', off' + 16, rfl, by omega, by omega, Nat.le_refl _,
          horig2, hws2, hpref2'⟩, ?_⟩)
      dsimp only [loopMeas, Val.as64]
      simp [Nat.mod_eq_of_lt (by omega : rem'' + 1 < 2 ^ 64)]; omega
  have hStep := hLoop _ w F
    ⟨hgt, off, rem, covered, rfl, hhi, hlo, hcov, horig, hws, hpref⟩
    (fun exitBlk exitArgs w' hb hPost => by
      simp only [List.mem_singleton] at hb; subst hb
      rcases hPost with ⟨hgt', rfl, horig', hws', cov', hcov', hpref'⟩
      exact memset_blk3 hNoWrap hgt' hcov' horig' hws' hpref')
  rw [← arm64_logic_entails, ← arm64_logic_sepConj]
  exact hStep

-- Block 1: `n > 32` preheader → initial 16B store at `dst`, then `br 2`
private theorem memset_blk1
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {oldBs : List (BitVec 8)} {dst c n : BitVec 64} {w : WorldState Unit} {F : SepProp}
    (hNoWrap : dst.toNat + n.toNat ≤ 2 ^ 64)
    (hgt : 32 < n.toNat)
    (horig : w.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩]) (hws : w.mem.WellSized) :
    (interpWorld memsetUnitSpec w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memset_l2 ab
        (memsetPost oldBs dst c n) (memsetPost oldBs dst c n) onExit
        1 [.int .w64 dst, .int .w64 c, .int .w64 n] := by
  wp_erased_steps
  have hVal1 : Val.encodeLE .w64 (.int .w64 ((c &&& 0xff#64) * 0x0101010101010101#64)) =
      List.replicate 8 (c.truncate 8) := by
    rw [bv64_and_ff]; exact val_encodeLE_w64_rep8 (c.truncate 8)
  refine wpOps_store_rep_world hNoWrap horig hws (covered := 0) (off := 0) (b := c.truncate 8)
    (by simp) (by omega) (by dsimp [MemW.bytes]; omega) (by simp [envGet])
    (by simpa [envGet, BitVec.zero_or, MemW.bytes] using hVal1) fun w1 horig1 hws1 hpref1 => ?_
  wp_erased_steps
  refine wpOps_store_rep_world hNoWrap horig1 hws1 (covered := 8) (off := 8) (b := c.truncate 8)
    hpref1 (by omega) (by dsimp [MemW.bytes]; omega) (by simp [envGet])
    (by simpa [envGet, BitVec.zero_or, MemW.bytes] using hVal1) fun w2 horig2 hws2 hpref2 => ?_
  step_l2_term
  let off0 := 16 - dst.toNat % 16
  let k0 := (n.toNat + dst.toNat % 16 - 17) / 16
  have hk0Pos : 1 ≤ k0 := by dsimp [k0]; omega
  have hRepEq : (c.truncate 32).zeroExtend 64 &&& 0xff#64 = (c.truncate 8).zeroExtend 64 :=
    bv64_zext32_trunc32_and_ff c
  have hPtrEq : (dst &&& 0xfffffffffffffff0#64) + 0x10#64 = dst + BitVec.ofNat 64 off0 :=
    bv64_align16_add16 dst
  have hCntEq : ((dst + n - (dst &&& 0xfffffffffffffff0#64)) - 0x11#64) >>> 4 =
      BitVec.ofNat 64 ((k0 - 1) + 1) := by
    rw [show (k0 - 1) + 1 = k0 by omega]
    exact bv64_loop_count dst n hgt
  rw [BitVec.zero_or, hRepEq, hPtrEq, hCntEq]
  exact memset_blk2_loop hNoWrap hgt (off := off0) (rem := k0 - 1) (covered := 16)
    (by dsimp [off0, k0]; omega) (by dsimp [off0, k0]; omega) (by dsimp [off0]; omega)
    horig2 hws2 (by simpa [MemW.bytes] using hpref2)

-- Block 0: entry size-dispatch tree (`0`, `1..2`, `3..4`, `5..8`, `9..16`, `17..32`, `>32`)
private theorem memset_wpBlock0
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (oldBs : List (BitVec 8)) (dst c n : BitVec 64)
    (hNoWrap : dst.toNat + n.toNat ≤ 2 ^ 64)
    (w0 : WorldState Unit) (F : SepProp)
    (horig0 : w0.mem.origins = [some ⟨.mut, ⟨dst, n.toNat⟩⟩])
    (hws0 : w0.mem.WellSized) :
    (interpWorld memsetUnitSpec w0 ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memset_l2 ab
        (memsetPost oldBs dst c n) (memsetPost oldBs dst c n) onExit
        0 [.int .w64 dst, .int .w64 c, .int .w64 n] := by
  wp_erased_steps; step_l2_term
  wp_erased_split hLe32
  · have hnLe32 : n.toNat ≤ 32 := by simpa [BitVec.ule] using hLe32
    -- Block 4: `n == 0` → 13 else 5
    wp_erased_steps; step_l2_term
    wp_erased_split hZero
    · have hn0 : n.toNat = 0 := by
        have := LawfulBEq.eq_of_beq hZero; simp [this]
      exact memset_blk13 horig0 hws0 (by simp [hn0])
    · have hnPos : 1 ≤ n.toNat := by
        have hne : n ≠ 0#64 := fun heq => by simp [heq] at hZero
        have : n.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq (by simpa using hz))
        omega
      -- Block 5: `n < 5` → 9 else 6
      wp_erased_steps; step_l2_term
      wp_erased_split hLt5
      · have hnLt5 : n.toNat < 5 := by simpa [BitVec.ult] using hLt5
        -- Block 9: `n < 3` → 12 else 10
        wp_erased_steps; step_l2_term
        wp_erased_split hLt3
        · have hnLt3 : n.toNat < 3 := by simpa [BitVec.ult] using hLt3
          exact memset_blk12 hNoWrap hnPos (by omega) horig0 hws0
        · have hnGe3 : 3 ≤ n.toNat := by
            have : ¬ n.toNat < 3 := by simpa [BitVec.ult] using hLt3
            omega
          exact memset_blk10 hNoWrap hnGe3 (by omega) horig0 hws0
      · have hnGe5 : 5 ≤ n.toNat := by
          have : ¬ n.toNat < 5 := by simpa [BitVec.ult] using hLt5
          omega
        -- Block 6: `n < 9` → 11 else 7
        wp_erased_steps; step_l2_term
        wp_erased_split hLt9
        · have hnLt9 : n.toNat < 9 := by simpa [BitVec.ult] using hLt9
          exact memset_blk11 hNoWrap hnGe5 (by omega) horig0 hws0
        · have hnGe9 : 9 ≤ n.toNat := by
            have : ¬ n.toNat < 9 := by simpa [BitVec.ult] using hLt9
            omega
          -- Block 7: `n < 17` → 14 else 8
          wp_erased_steps; step_l2_term
          wp_erased_split hLt17
          · have hnLt17 : n.toNat < 17 := by simpa [BitVec.ult] using hLt17
            exact memset_blk14 hNoWrap hnGe9 (by omega) horig0 hws0
          · have hnGe17 : 17 ≤ n.toNat := by
              have : ¬ n.toNat < 17 := by simpa [BitVec.ult] using hLt17
              omega
            exact memset_blk8 hNoWrap hnGe17 hnLe32 horig0 hws0
  · have hnGt32 : 32 < n.toNat := by
      have : ¬ n.toNat ≤ 32 := by simpa [BitVec.ule] using hLe32
      omega
    exact memset_blk1 hNoWrap hnGt32 horig0 hws0

/-! ## 3. Exported `AbiCallOk` & `@[fn_spec "memset"]` Contracts -/

public section

/-- `memsetAtom` satisfies `memsetSpec oldBs`. -/
theorem memset_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) memset_ccTable
  have hLower := memset_lowerSound onExit pl (CodeAtomLoaded memsetAtom pl) envCtx
    (Entails.refl _) (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl))
  have hAbi : AbiCallOk onExit (pl.atomAddr memsetAtom.id) (CodeAtomLoaded memsetAtom pl)
      (V4CallSpec.toAbiSpec memset_cc (memset_hints.frameSize + memset_hints.maxCalleeStack)
        (memsetV4Spec oldBs)) := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr_noAllocas rfl hLower fun args ab => ?_
    dsimp only [memsetV4Spec]
    split
    · rename_i dst c n
      refine pure_sepConj_elim_left fun ⟨hlen, hNoWrap⟩ => ?_
      let w0 : WorldState Unit := ⟨MemState.ofSingleMut dst oldBs, ()⟩
      have hWp := memset_wpBlock0 (envCtx := envCtx) (ab := ab) (onExit := fun out _ => onExit out)
        oldBs dst c n hNoWrap w0 emp
        (by simp [w0, MemState.ofSingleMut, hlen]) (MemState.wellSized_ofSingleMut dst oldBs)
      change (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) ShallowState.unit w0 ∗ emp) ⊢ _ at hWp
      rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofSingleMut, sepConj_emp] at hWp
      exact hWp
    · exact pure_elim False.elim
  exact AbiCallOk.conseq (by dsimp only [memsetSpec, memset_hints]; omega)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

/-- `memsetAtom` satisfies `memsetUninitSpec`. -/
theorem memset_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  intro rb cap hsp hcap
  dsimp only [memsetUninitSpec]
  refine Reaches.mono_pre
    (P' := ptsToUninit rb.x0 rb.x2.toNat ∗
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝)) (by sep_perm) ?_
  refine Reaches.materialize_uninit rb.x0 rb.x2.toNat fun oldBs hlen => ?_
  refine Reaches.mono_pre ?_ (memset_atom_ok onExit pl oldBs rb cap hsp hcap)
  dsimp only [memsetSpec]
  refine Entails.trans (Q := ⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo rb.x0 .full oldBs))
    (by sep_perm) (pure_sepConj_elim_left fun hbound =>
      Entails.trans (pure_sepConj_intro_left (And.intro hlen hbound) Entails.rfl) (by sep_perm))

@[fn_spec "memset"]
theorem memset_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  rw [hsym]; exact memset_uninit_atom_ok onExit pl

@[fn_spec "memset"]
theorem memset_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  rw [hsym]; exact memset_atom_ok onExit pl oldBs

end

end VerifiedLibraries.Musl
