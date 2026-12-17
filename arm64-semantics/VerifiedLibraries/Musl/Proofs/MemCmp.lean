/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.MemScan
public import VerifiedLibraries.Musl.Proofs.MemScanAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
import ProofLib.ABI.FrameAuto
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Generated.BcmpV4
import VerifiedLibraries.Musl.Generated.MemcmpV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# ProofLib V4 Shallow Byte-Comparison Proofs (`VerifiedLibraries.Musl.Proofs.MemCmp`)

Canonical zero-relocation `ProofLib.V4.Shallow` (`Origins` + `RegionLiftTerm`) proofs for stock
Zig/musl `bcmp` and `memcmp` (`stackNeed = 16`, `0` relocations) backed by out-of-source generated
`NoTpidr` V4 certificates (`Generated/{BcmpV4,MemcmpV4}`):
1. `bcmp` (`bcmpSpec`, `bcmpSameBufSpec`)
2. `memcmp` (`memcmpSpec`, `memcmpSelfSpec`, `memcmpSameBufSpec`)

Re-exported by `VerifiedLibraries.Musl.Proofs.MemScan` and `VerifiedLibraries.Musl`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Proofs
open VerifiedLibraries.Musl.Generated.BcmpV4 VerifiedLibraries.Musl.Generated.MemcmpV4

/-! ## 1. Shared Shallow-Origin & Bitvector Helpers -/

local macro "v4_br" : tactic =>
  `(tactic| (rw [← arm64_logic_entails]; refine ProofLib.V4.Tactics.wpTerm_br_erased ?_;
             rw [arm64_logic_entails];
             simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.reverse, List.reverseAux,
               List.map, List.getD_cons_zero, List.getD_cons_succ]))

local macro "v4_step_all" : tactic =>
  `(tactic| repeat (first
    | wp_erased_steps
    | v4_br
    | (rw [← arm64_logic_entails]; refine ProofLib.V4.Tactics.wpTerm_ret_erased ?_;
       rw [arm64_logic_entails];
       simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.reverse, List.reverseAux,
         List.map, List.getD_cons_zero, List.getD_cons_succ])))

local macro "v4_condBr" : tactic =>
  `(tactic| (rw [← arm64_logic_entails]; refine ProofLib.V4.Tactics.wpTerm_condBr_erased ?_;
             rw [arm64_logic_entails];
             simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, ProofLib.V4.Val.asBool,
               ProofLib.V4.L2.cmpPredInvert, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalCmpPred,
               ProofLib.V4.argAt, ProofLib.V4.Val.asInt, List.reverse, List.reverseAux, List.map,
               List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte]))

private theorem bv64_ne_one_of_ge2 {r : Nat} (hge : 2 ≤ r) (hlt : r < 2 ^ 64) :
    (BitVec.ofNat 64 r != 1#64) = true := by
  apply bne_iff_ne.mpr; intro h
  have ht := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt hlt] at ht; omega

private theorem bv64_sub_one_of_pos {r : Nat} (hpos : 1 ≤ r) :
    BitVec.ofNat 64 r - 1#64 = BitVec.ofNat 64 (r - 1) := by
  have hr : r = (r - 1) + 1 := by omega
  conv => lhs; lhs; rw [hr, BitVec.ofNat_add]
  rw [BitVec.add_sub_cancel]

private theorem bv64_add_ofNat_one (base : BitVec 64) (idx : Nat) :
    base + BitVec.ofNat 64 idx + 1#64 = base + BitVec.ofNat 64 (idx + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem take_succ_eq_of_getElem_eq {bs1 bs2 : List (BitVec 8)} {idx : Nat}
    (h1 : idx < bs1.length) (h2 : idx < bs2.length)
    (hpre : bs1.take idx = bs2.take idx) (heq : bs1[idx]'h1 = bs2[idx]'h2) :
    bs1.take (idx + 1) = bs2.take (idx + 1) := by
  rw [List.take_add_one, List.take_add_one, hpre,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, heq]

private theorem eq_of_take_eq_len {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length = bs2.length) (hpre : bs1.take bs1.length = bs2.take bs1.length) :
    bs1 = bs2 := by
  rw [List.take_length, hlen, List.take_length] at hpre; exact hpre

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

private def cmpV4Spec (p1 p2 : BitVec 64) (len : Nat) (extra : Prop)
    (mem : SepProp) (retPred : BitVec 64 → Prop) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ x2.toNat = len ∧ extra⌝ ∗ mem
    | _ => ⌜False⌝
  post := fun _ rets => match rets with
    | [.int .w64 ret] => ⌜retPred ret⌝ ∗ mem
    | _ => ⌜False⌝

private theorem cmp_abiCallOk_of_regionLift {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {fn : V4Fn}
    {st : MemState} {o1 o2 : Origin} {off1 off2 len : Nat}
    {extra : Prop} {mem : SepProp} {retPred : BitVec 64 → Prop}
    (hAlloc : fn.allocas = []) (hEntry : fn.entry = 0)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc 16 .sysv fn)
    (hMem : mem = interp (L := AtomSep.IPM.instIpmLogicAtomSep) st)
    (hLift : ∀ (ab : AllocaId → BitVec 64) (post : List Val → SepProp),
      extra →
      (∀ ret : BitVec 64, retPred ret →
        interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ⊢ post [.int .w64 ret]) →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab post post
        (fun out _ => onExit out) (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
        { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6], exits := [] }
        (fun args w => w.mem = st ∧ ∃ x2 : BitVec 64, x2.toNat = len ∧
          args = [.int .w64 (o1.ext.base + BitVec.ofNat 64 off1),
                  .int .w64 (o2.ext.base + BitVec.ofNat 64 off2), .int .w64 x2])
        (fun _ _ _ => False)) :
    AbiCallOk onExit entry ctx
      (V4CallSpec.toAbiSpec cc 16
        (cmpV4Spec (o1.ext.base + BitVec.ofNat 64 off1)
          (o2.ext.base + BitVec.ofNat 64 off2) len extra mem retPred)) :=
  abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6], exits := [] })
    (pre := fun args w => w.mem = st ∧ extra ∧ ∃ x2 : BitVec 64, x2.toNat = len ∧
      args = [.int .w64 (o1.ext.base + BitVec.ofNat 64 off1),
              .int .w64 (o2.ext.base + BitVec.ofNat 64 off2), .int .w64 x2])
    (exitPost := fun _ _ _ => False) hAlloc hEntry.symm rfl hLower
    (fun args => by
      dsimp only [cmpV4Spec]
      split
      · rename_i x0 x1 x2
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, hex⟩ => ?_
        subst x0; subst x1
        refine Entails.trans ?_ (sepExists_intro _ (⟨st, ()⟩ : WorldState Unit))
        refine pure_sepConj_intro_left ⟨rfl, hex, x2, hn, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), hMem]
        exact Entails.refl _
      · exact pure_elim False.elim)
    (fun _ ab args w F ⟨hwm, hex, x2, hn, hargs⟩ hExit =>
      hLift ab _ hex (fun ret hr => by
        dsimp only [cmpV4Spec]; rw [hMem]; exact pure_sepConj_intro_left hr (Entails.refl _))
        args w F ⟨hwm, x2, hn, hargs⟩ hExit)

private theorem matches_bcmpAtomOf (id : AtomId) :
    matchesNoRelocAtom bcmpCanonAtom (bcmpAtomOf id) = true := by
  simp [matchesNoRelocAtom, bcmpCanonAtom, bcmpAtomOf]

private theorem matches_memcmpAtomOf (id : AtomId) :
    matchesNoRelocAtom memcmpCanonAtom (memcmpAtomOf id) = true := by
  simp [matchesNoRelocAtom, memcmpCanonAtom, memcmpAtomOf]

/-! ## 2. `bcmp` (`stackNeed = 16`) -/

public section

/-- Disjoint `bcmp(p1, p2, n)` contract (`stackNeed := 16`, arbitrary fractions `dq1 dq2`). -/
@[expose] def bcmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧
      bs1.length = bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  post := fun _ rb' =>
    ⌜(rb'.x0.truncate 32 == 0#32) = decide (bs1 = bs2)⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2

#derive_abi_frames bcmpSpec

/-- Same-buffer `bcmp(base + off1, base + off2, len)` over a single `ptsTo base dq buf`
    (permits overlapping or identical subslices for any `dq : Dfrac`, including `.full`). -/
@[expose] def bcmpSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 len : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 off1 ∧
      rb.x1 = base + BitVec.ofNat 64 off2 ∧
      rb.x2.toNat = len ∧
      off1 + len ≤ buf.length ∧ off2 + len ≤ buf.length ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜(rb'.x0.truncate 32 == 0#32) =
      decide (buf.extract off1 (off1 + len) = buf.extract off2 (off2 + len))⌝ ∗
    ptsTo base dq buf

#derive_abi_frames bcmpSameBufSpec

end

/-- Unified `Shallow.RegionLiftTerm` proof for `bcmp_l2` over any two slices in `st : MemState`
    (covering both disjoint two-origin buffers and arbitrary overlapping same-origin subslices). -/
private theorem bcmp_regionLift {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {st : MemState} {oid1 oid2 : OriginId} {o1 o2 : Origin} {off1 off2 len : Nat}
    (hws : st.WellSized)
    (ho1 : st.origins[oid1]? = some (some o1)) (ho2 : st.origins[oid2]? = some (some o2))
    (hnw1 : o1.ext.NoWrap) (hnw2 : o2.ext.NoWrap)
    (hb1 : off1 + len ≤ o1.ext.len) (hb2 : off2 + len ≤ o2.ext.len)
    (hPost : ∀ ret : BitVec 64,
      (ret.truncate 32 == 0#32) =
        decide (st.readSlice ⟨oid1, off1, len⟩ = st.readSlice ⟨oid2, off2, len⟩) →
      interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ⊢ post [.int .w64 ret]) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg bcmp_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6], exits := [] }
      (fun args w => w.mem = st ∧ ∃ x2 : BitVec 64, x2.toNat = len ∧
        args = [.int .w64 (o1.ext.base + BitVec.ofNat 64 off1),
                .int .w64 (o2.ext.base + BitVec.ofNat 64 off2), .int .w64 x2])
      (fun _ _ _ => False) := by
  let sl1 := st.readSlice ⟨oid1, off1, len⟩
  let sl2 := st.readSlice ⟨oid2, off2, len⟩
  have hbl1 := hws oid1 o1 ho1; have hbl2 := hws oid2 o2 ho2
  have hsl1 : sl1.length = len := readSlice_len (by omega)
  have hsl2 : sl2.length = len := readSlice_len (by omega)
  let loopInv : List Val → WorldState Unit → Prop := fun largs w =>
    w.mem = st ∧ len < 2 ^ 64 ∧ ∃ idx r : Nat,
      1 ≤ r ∧ idx + r = len ∧ sl1.take idx = sl2.take idx ∧
      largs = [.int .w64 (o1.ext.base + BitVec.ofNat 64 (off1 + idx)),
               .int .w64 (o2.ext.base + BitVec.ofNat 64 (off2 + idx)),
               .int .w64 (BitVec.ofNat 64 r)]
  let loopMeas : List Val → WorldState Unit → Nat := fun largs _ =>
    match largs with | [_, _, .int .w64 rv] => rv.toNat | _ => 0
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx cfg bcmp_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 2, bodyBlocks := [2, 3, 4, 5, 6], exits := [] }
      loopInv (fun _ _ _ => False) := by
    refine regionLiftTerm_loop loopInv loopMeas (fun _ _ _ => False) fun m args w F
      ⟨⟨hwm, hlen_lt, idx, r, hr_pos, hsum, hpre, hargs⟩, hmeas⟩ hExit => ?_
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    have hmEq : r = m := by
      simp only [loopMeas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)] at hmeas
      exact hmeas
    have hlt1 : off1 + idx < o1.ext.len := by omega
    have hlt2 : off2 + idx < o2.ext.len := by omega
    have hslt1 : idx < sl1.length := by omega
    have hslt2 : idx < sl2.length := by omega
    have hg1 : sl1[idx]'hslt1 = (st.bytes oid1)[off1 + idx]'(by omega) :=
      readSlice_getElem (by omega) (by omega)
    have hg2 : sl2[idx]'hslt2 = (st.bytes oid2)[off2 + idx]'(by omega) :=
      readSlice_getElem (by omega) (by omega)
    wp_erased_enter
    refine wpOps_load_byte_world hwm hws ho1 hnw1 hlt1 rfl ?_
    wp_erased_steps
    refine wpOps_load_byte_world hwm hws ho2 hnw2 hlt2 rfl ?_
    wp_erased_steps; v4_condBr
    by_cases hne : (st.bytes oid1)[off1 + idx]'(by omega) = (st.bytes oid2)[off2 + idx]'(by omega)
    · have hcond : (((st.bytes oid1)[off1 + idx]'(by omega)).zeroExtend 32 !=
          ((st.bytes oid2)[off2 + idx]'(by omega)).zeroExtend 32) = false := by
        rw [hne]; exact bne_self_eq_false _
      rw [ite_eq_right (by simp [hcond])]
      wp_erased_steps; v4_condBr
      have htake' : sl1.take (idx + 1) = sl2.take (idx + 1) :=
        take_succ_eq_of_getElem_eq hslt1 hslt2 hpre (by rw [hg1, hg2, hne])
      by_cases h1 : r = 1
      · subst h1; rw [ite_eq_right (by decide)]; v4_step_all
        have hEq : sl1 = sl2 := eq_of_take_eq_len (by omega)
          (by simpa [hsl1, show idx + 1 = len by omega] using htake')
        exact ret_unit_world hwm (hPost 0#64 (by simp [sl1, sl2, hEq]))
      · rw [ite_eq_left (bv64_ne_one_of_ge2 (by omega) (by omega)),
            bv64_add_ofNat_one, bv64_add_ofNat_one, bv64_sub_one_of_pos hr_pos]
        refine hExit 2 _ w (by simp) (Or.inl ⟨rfl, ⟨hwm, hlen_lt, idx + 1, r - 1,
          by omega, by omega, htake', by simp [Nat.add_assoc]⟩, ?_⟩)
        simp only [loopMeas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r - 1 < 2 ^ 64)]
        omega
    · have hcond : (((st.bytes oid1)[off1 + idx]'(by omega)).zeroExtend 32 !=
          ((st.bytes oid2)[off2 + idx]'(by omega)).zeroExtend 32) = true :=
        bne_iff_ne.mpr (fun h => hne ((zext32_eq_iff _ _).mp h))
      rw [ite_eq_left hcond]; v4_step_all
      have hNeList : sl1 ≠ sl2 := fun h => hne (by
        have := congrArg (fun l => l[idx]?) h
        rw [List.getElem?_eq_getElem hslt1, List.getElem?_eq_getElem hslt2] at this
        injection this with hb; rw [hg1, hg2] at hb; exact hb)
      exact ret_unit_world hwm (hPost 1#64 (by simp [sl1, sl2, hNeList]))
  refine regionLiftTerm_seq
    (rv₁ := { entry := 0, bodyBlocks := [0, 1], exits := [2] })
    (midPost := fun b largs w => b = 2 ∧ loopInv largs w) rfl ?_ ?_
  · intro args w F ⟨hwm, x2, hn, hargs⟩ hExit
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    have hlen_lt : len < 2 ^ 64 := by rw [← hn]; exact x2.isLt
    wp_erased_steps; v4_condBr
    by_cases hz : x2 = 0#64
    · subst hz; rw [ite_eq_left (by decide)]; v4_step_all
      have hlen0 : len = 0 := by simpa using hn.symm
      have h1 : sl1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h2 : sl2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ret_unit_world hwm (hPost _ (by simp [sl1, sl2, h1, h2]))
    · have hcond : (x2 == 0#64) = false := beq_eq_false_iff_ne.mpr hz
      have hpos : 1 ≤ len := by
        rcases Nat.eq_zero_or_pos len with h0 | hp
        · exfalso; apply hz; apply BitVec.eq_of_toNat_eq; simp [hn, h0]
        · exact hp
      have hx2_eq : x2 = BitVec.ofNat 64 len := by
        apply BitVec.eq_of_toNat_eq; simp [hn, Nat.mod_eq_of_lt hlen_lt]
      rw [ite_eq_right (by simp [hcond])]
      wp_erased_enter; wp_erased_steps; v4_br
      exact hExit 2 _ w (by simp) ⟨rfl, hwm, hlen_lt, 0, len, hpos, Nat.zero_add _, rfl,
        by simp [hx2_eq]⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    exact regionLiftTerm_weaken hLoop (fun _ _ h => h.2) (fun _ _ _ h => nomatch h)

public section

/-- Arbitrary-`CodeAtom` V4 Shallow proof for `bcmp` (`0` relocations, `NoTpidr`). -/
theorem bcmp_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom bcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) bcmp_ccTable
  let st := MemState.ofTwoImmut p1 dq1 bs1 p2 dq2 bs2
  have hAbi := cmp_abiCallOk_of_regionLift (st := st)
    (o1 := ⟨.immut dq1, ⟨p1, bs1.length⟩⟩) (o2 := ⟨.immut dq2, ⟨p2, bs2.length⟩⟩)
    (off1 := 0) (off2 := 0) (len := bs1.length)
    (extra := bs1.length = bs2.length ∧ p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64)
    (mem := ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
    (retPred := fun ret => (ret.truncate 32 == 0#32) = decide (bs1 = bs2))
    rfl rfl
    (bcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (interp_ofTwoImmut p1 dq1 bs1 p2 dq2 bs2).symm
    (fun ab post ⟨hlen, hb1, hb2⟩ hPost =>
      bcmp_regionLift (MemState.wellSized_ofTwoImmut p1 dq1 bs1 p2 dq2 bs2)
        (oid1 := 0) (oid2 := 1) rfl rfl hb1 hb2 (Nat.zero_add _ ▸ Nat.le_refl _) (by simp [hlen])
        (fun ret hr => hPost ret (by
          have hs1 : st.readSlice ⟨0, 0, bs1.length⟩ = bs1 := by simp [st, MemState.ofTwoImmut, MemState.readSlice]
          have hs2 : st.readSlice ⟨1, 0, bs1.length⟩ = bs2 := by simp [st, MemState.ofTwoImmut, MemState.readSlice, hlen]
          rwa [hs1, hs2] at hr)))
  dsimp only at hAbi; rw [BitVec.add_zero, BitVec.add_zero] at hAbi; exact hAbi

/-- `AtomId`-parametric V4 proof for `bcmp` over `bcmpAtomOf id`. -/
theorem bcmp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (bcmpAtomOf id) pl) (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  bcmp_codeAtom_ok onExit (bcmpAtomOf id) pl p1 p2 dq1 dq2 bs1 bs2 (matches_bcmpAtomOf id)

/-- Symbol-address V4 proof for `bcmp` over any matching `CodeAtom`. -/
theorem bcmp_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "bcmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom bcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (bcmp_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 bs1 bs2 hMatch)

/-- Symbol-address V4 proof for `bcmp` over `bcmpAtomOf id`. -/
theorem bcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "bcmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (bcmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  bcmp_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 bs1 bs2 (matches_bcmpAtomOf id)

/-- Same-buffer `bcmp` proof over any matching `CodeAtom` via single-origin `MemState.ofSingleImmut`
    (handles arbitrary overlap without manual fraction splitting). -/
theorem bcmp_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 len : Nat)
    (hMatch : matchesNoRelocAtom bcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (bcmpSameBufSpec base dq buf off1 off2 len) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) bcmp_ccTable
  let st := MemState.ofSingleImmut base dq buf
  exact cmp_abiCallOk_of_regionLift (st := st)
    (o1 := ⟨.immut dq, ⟨base, buf.length⟩⟩) (o2 := ⟨.immut dq, ⟨base, buf.length⟩⟩)
    (off1 := off1) (off2 := off2) (len := len)
    (extra := off1 + len ≤ buf.length ∧ off2 + len ≤ buf.length ∧ base.toNat + buf.length ≤ 2 ^ 64)
    (mem := ptsTo base dq buf)
    (retPred := fun ret => (ret.truncate 32 == 0#32) =
      decide (buf.extract off1 (off1 + len) = buf.extract off2 (off2 + len)))
    rfl rfl
    (bcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (interp_ofSingleImmut base dq buf).symm
    (fun ab post ⟨ho1, ho2, hbnd⟩ hPost =>
      bcmp_regionLift (MemState.wellSized_ofSingleImmut base dq buf)
        (oid1 := 0) (oid2 := 0) rfl rfl hbnd hbnd ho1 ho2
        (fun ret hr => hPost ret (by rwa [extract_add_eq_readSlice, extract_add_eq_readSlice])))

/-- Same-buffer `bcmp` proof over `bcmpAtomOf id`. -/
theorem bcmp_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8)) (off1 off2 len : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (bcmpAtomOf id) pl) (bcmpSameBufSpec base dq buf off1 off2 len) :=
  bcmp_same_buf_codeAtom_ok onExit (bcmpAtomOf id) pl base dq buf off1 off2 len (matches_bcmpAtomOf id)

end

/-! ## 3. `memcmp` (`stackNeed = 16`) -/

public section

/-- Disjoint `memcmp(p1, p2, n)` contract returning exact signed `pureMemcmpVal bs1 bs2`. -/
@[expose] def memcmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧
      bs1.length = bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = pureMemcmpVal bs1 bs2⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2

#derive_abi_frames memcmpSpec

/-- Self-aliased `memcmp(p, p, bs.length)` contract (`p1 = p2`, single `ptsTo` ownership). -/
@[expose] def memcmpSelfSpec (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p ∧ rb.x1 = p ∧ rb.x2.toNat = bs.length ∧ p.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo p dq bs
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    ptsTo p dq bs

#derive_abi_frames memcmpSelfSpec

/-- Same-buffer `memcmp(base + off1, base + off2, len)` over a single `ptsTo base dq buf`
    (permits overlapping or identical subslices for any `dq : Dfrac`, including `.full`). -/
@[expose] def memcmpSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 len : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 off1 ∧
      rb.x1 = base + BitVec.ofNat 64 off2 ∧
      rb.x2.toNat = len ∧
      off1 + len ≤ buf.length ∧ off2 + len ≤ buf.length ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 =
      pureMemcmpVal (buf.extract off1 (off1 + len)) (buf.extract off2 (off2 + len))⌝ ∗
    ptsTo base dq buf

#derive_abi_frames memcmpSameBufSpec

end

/-- Unified `Shallow.RegionLiftTerm` proof for `memcmp_l2` over any two slices in `st : MemState`
    (covering disjoint buffers, same-buffer overlapping subslices, and self-aliased buffers). -/
private theorem memcmp_regionLift {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {st : MemState} {oid1 oid2 : OriginId} {o1 o2 : Origin} {off1 off2 len : Nat}
    (hws : st.WellSized)
    (ho1 : st.origins[oid1]? = some (some o1)) (ho2 : st.origins[oid2]? = some (some o2))
    (hnw1 : o1.ext.NoWrap) (hnw2 : o2.ext.NoWrap)
    (hb1 : off1 + len ≤ o1.ext.len) (hb2 : off2 + len ≤ o2.ext.len)
    (hPost : ∀ ret : BitVec 64,
      ret.truncate 32 =
        pureMemcmpVal (st.readSlice ⟨oid1, off1, len⟩) (st.readSlice ⟨oid2, off2, len⟩) →
      interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ⊢ post [.int .w64 ret]) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg memcmp_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6], exits := [] }
      (fun args w => w.mem = st ∧ ∃ x2 : BitVec 64, x2.toNat = len ∧
        args = [.int .w64 (o1.ext.base + BitVec.ofNat 64 off1),
                .int .w64 (o2.ext.base + BitVec.ofNat 64 off2), .int .w64 x2])
      (fun _ _ _ => False) := by
  let sl1 := st.readSlice ⟨oid1, off1, len⟩
  let sl2 := st.readSlice ⟨oid2, off2, len⟩
  have hbl1 := hws oid1 o1 ho1; have hbl2 := hws oid2 o2 ho2
  have hsl1 : sl1.length = len := readSlice_len (by omega)
  have hsl2 : sl2.length = len := readSlice_len (by omega)
  let loopInv : List Val → WorldState Unit → Prop := fun largs w =>
    w.mem = st ∧ len < 2 ^ 64 ∧ ∃ idx r : Nat,
      1 ≤ r ∧ idx + r = len ∧ sl1.take idx = sl2.take idx ∧
      largs = [.int .w64 (o1.ext.base + BitVec.ofNat 64 (off1 + idx)),
               .int .w64 (o2.ext.base + BitVec.ofNat 64 (off2 + idx)),
               .int .w64 (BitVec.ofNat 64 r)]
  let loopMeas : List Val → WorldState Unit → Nat := fun largs _ =>
    match largs with | [_, _, .int .w64 rv] => rv.toNat | _ => 0
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx cfg memcmp_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 2, bodyBlocks := [2, 3, 4, 5, 6], exits := [] }
      loopInv (fun _ _ _ => False) := by
    refine regionLiftTerm_loop loopInv loopMeas (fun _ _ _ => False) fun m args w F
      ⟨⟨hwm, hlen_lt, idx, r, hr_pos, hsum, hpre, hargs⟩, hmeas⟩ hExit => ?_
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    have hmEq : r = m := by
      simp only [loopMeas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)] at hmeas
      exact hmeas
    have hlt1 : off1 + idx < o1.ext.len := by omega
    have hlt2 : off2 + idx < o2.ext.len := by omega
    have hslt1 : idx < sl1.length := by omega
    have hslt2 : idx < sl2.length := by omega
    have hg1 : sl1[idx]'hslt1 = (st.bytes oid1)[off1 + idx]'(by omega) :=
      readSlice_getElem (by omega) (by omega)
    have hg2 : sl2[idx]'hslt2 = (st.bytes oid2)[off2 + idx]'(by omega) :=
      readSlice_getElem (by omega) (by omega)
    wp_erased_enter
    refine wpOps_load_byte_world hwm hws ho1 hnw1 hlt1 rfl ?_
    wp_erased_steps
    refine wpOps_load_byte_world hwm hws ho2 hnw2 hlt2 rfl ?_
    wp_erased_steps; v4_condBr
    by_cases hne : (st.bytes oid1)[off1 + idx]'(by omega) = (st.bytes oid2)[off2 + idx]'(by omega)
    · have hcond : (((st.bytes oid1)[off1 + idx]'(by omega)).zeroExtend 32 !=
          ((st.bytes oid2)[off2 + idx]'(by omega)).zeroExtend 32) = false := by
        rw [hne]; exact bne_self_eq_false _
      rw [ite_eq_right (by simp [hcond])]
      wp_erased_steps; v4_condBr
      have htake' : sl1.take (idx + 1) = sl2.take (idx + 1) :=
        take_succ_eq_of_getElem_eq hslt1 hslt2 hpre (by rw [hg1, hg2, hne])
      by_cases h1 : r = 1
      · subst h1; rw [ite_eq_right (by decide)]; v4_step_all
        have hEq : sl1 = sl2 := eq_of_take_eq_len (by omega)
          (by simpa [hsl1, show idx + 1 = len by omega] using htake')
        exact ret_unit_world hwm (hPost 0#64 (by simp [sl1, sl2, hEq, pureMemcmpVal_self]))
      · rw [ite_eq_left (bv64_ne_one_of_ge2 (by omega) (by omega)),
            bv64_add_ofNat_one, bv64_add_ofNat_one, bv64_sub_one_of_pos hr_pos]
        refine hExit 2 _ w (by simp) (Or.inl ⟨rfl, ⟨hwm, hlen_lt, idx + 1, r - 1,
          by omega, by omega, htake', by simp [Nat.add_assoc]⟩, ?_⟩)
        simp only [loopMeas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r - 1 < 2 ^ 64)]
        omega
    · have hcond : (((st.bytes oid1)[off1 + idx]'(by omega)).zeroExtend 32 !=
          ((st.bytes oid2)[off2 + idx]'(by omega)).zeroExtend 32) = true :=
        bne_iff_ne.mpr (fun h => hne ((zext32_eq_iff _ _).mp h))
      rw [ite_eq_left hcond]; v4_step_all
      have hVal := pureMemcmpVal_of_prefix_diff sl1 sl2 idx hslt1 hslt2 hpre
        (by rw [hg1, hg2]; exact hne)
      rw [hg1, hg2] at hVal
      exact ret_unit_world hwm (hPost _ (by
        rw [show st.readSlice ⟨oid1, off1, len⟩ = sl1 from rfl,
            show st.readSlice ⟨oid2, off2, len⟩ = sl2 from rfl, hVal]
        apply BitVec.eq_of_toNat_eq; simp))
  refine regionLiftTerm_seq
    (rv₁ := { entry := 0, bodyBlocks := [0, 1], exits := [2] })
    (midPost := fun b largs w => b = 2 ∧ loopInv largs w) rfl ?_ ?_
  · intro args w F ⟨hwm, x2, hn, hargs⟩ hExit
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    have hlen_lt : len < 2 ^ 64 := by rw [← hn]; exact x2.isLt
    wp_erased_steps; v4_condBr
    by_cases hz : x2 = 0#64
    · subst hz; rw [ite_eq_left (by decide)]; v4_step_all
      have hlen0 : len = 0 := by simpa using hn.symm
      have h1 : sl1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h2 : sl2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ret_unit_world hwm (hPost _ (by simp [sl1, sl2, h1, h2, pureMemcmpVal]))
    · have hcond : (x2 == 0#64) = false := beq_eq_false_iff_ne.mpr hz
      have hpos : 1 ≤ len := by
        rcases Nat.eq_zero_or_pos len with h0 | hp
        · exfalso; apply hz; apply BitVec.eq_of_toNat_eq; simp [hn, h0]
        · exact hp
      have hx2_eq : x2 = BitVec.ofNat 64 len := by
        apply BitVec.eq_of_toNat_eq; simp [hn, Nat.mod_eq_of_lt hlen_lt]
      rw [ite_eq_right (by simp [hcond])]
      wp_erased_enter; wp_erased_steps; v4_br
      exact hExit 2 _ w (by simp) ⟨rfl, hwm, hlen_lt, 0, len, hpos, Nat.zero_add _, rfl,
        by simp [hx2_eq]⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    exact regionLiftTerm_weaken hLoop (fun _ _ h => h.2) (fun _ _ _ h => nomatch h)

public section

/-- Arbitrary-`CodeAtom` V4 Shallow proof for `memcmp` (`0` relocations, `NoTpidr`). -/
theorem memcmp_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom memcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (memcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) memcmp_ccTable
  let st := MemState.ofTwoImmut p1 dq1 bs1 p2 dq2 bs2
  have hAbi := cmp_abiCallOk_of_regionLift (st := st)
    (o1 := ⟨.immut dq1, ⟨p1, bs1.length⟩⟩) (o2 := ⟨.immut dq2, ⟨p2, bs2.length⟩⟩)
    (off1 := 0) (off2 := 0) (len := bs1.length)
    (extra := bs1.length = bs2.length ∧ p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64)
    (mem := ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2)
    (retPred := fun ret => ret.truncate 32 = pureMemcmpVal bs1 bs2)
    rfl rfl
    (memcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (interp_ofTwoImmut p1 dq1 bs1 p2 dq2 bs2).symm
    (fun ab post ⟨hlen, hb1, hb2⟩ hPost =>
      memcmp_regionLift (MemState.wellSized_ofTwoImmut p1 dq1 bs1 p2 dq2 bs2)
        (oid1 := 0) (oid2 := 1) rfl rfl hb1 hb2 (Nat.zero_add _ ▸ Nat.le_refl _) (by simp [hlen])
        (fun ret hr => hPost ret (by
          have hs1 : st.readSlice ⟨0, 0, bs1.length⟩ = bs1 := by simp [st, MemState.ofTwoImmut, MemState.readSlice]
          have hs2 : st.readSlice ⟨1, 0, bs1.length⟩ = bs2 := by simp [st, MemState.ofTwoImmut, MemState.readSlice, hlen]
          rwa [hs1, hs2] at hr)))
  dsimp only at hAbi; rw [BitVec.add_zero, BitVec.add_zero] at hAbi; exact hAbi

/-- `AtomId`-parametric V4 proof for `memcmp` over `memcmpAtomOf id`. -/
theorem memcmp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (memcmpAtomOf id) pl) (memcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  memcmp_codeAtom_ok onExit (memcmpAtomOf id) pl p1 p2 dq1 dq2 bs1 bs2 (matches_memcmpAtomOf id)

/-- Symbol-address V4 proof for `memcmp` over any matching `CodeAtom`. -/
theorem memcmp_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "memcmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom memcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx (memcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (memcmp_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 bs1 bs2 hMatch)

/-- Symbol-address V4 proof for `memcmp` over `memcmpAtomOf id`. -/
theorem memcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "memcmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (memcmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcmp") ctx (memcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  memcmp_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 bs1 bs2 (matches_memcmpAtomOf id)

/-- Same-buffer `memcmp` proof over any matching `CodeAtom` via single-origin
    `MemState.ofSingleImmut` (handles arbitrary overlap without manual fraction splitting). -/
theorem memcmp_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 len : Nat)
    (hMatch : matchesNoRelocAtom memcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (memcmpSameBufSpec base dq buf off1 off2 len) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) memcmp_ccTable
  let st := MemState.ofSingleImmut base dq buf
  exact cmp_abiCallOk_of_regionLift (st := st)
    (o1 := ⟨.immut dq, ⟨base, buf.length⟩⟩) (o2 := ⟨.immut dq, ⟨base, buf.length⟩⟩)
    (off1 := off1) (off2 := off2) (len := len)
    (extra := off1 + len ≤ buf.length ∧ off2 + len ≤ buf.length ∧ base.toNat + buf.length ≤ 2 ^ 64)
    (mem := ptsTo base dq buf)
    (retPred := fun ret => ret.truncate 32 =
      pureMemcmpVal (buf.extract off1 (off1 + len)) (buf.extract off2 (off2 + len)))
    rfl rfl
    (memcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl) (CodeAtomLoaded atom pl) envCtx
      (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))
    (interp_ofSingleImmut base dq buf).symm
    (fun ab post ⟨ho1, ho2, hbnd⟩ hPost =>
      memcmp_regionLift (MemState.wellSized_ofSingleImmut base dq buf)
        (oid1 := 0) (oid2 := 0) rfl rfl hbnd hbnd ho1 ho2
        (fun ret hr => hPost ret (by rwa [extract_add_eq_readSlice, extract_add_eq_readSlice])))

/-- Same-buffer `memcmp` proof over `memcmpAtomOf id`. -/
theorem memcmp_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8)) (off1 off2 len : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (memcmpAtomOf id) pl) (memcmpSameBufSpec base dq buf off1 off2 len) :=
  memcmp_same_buf_codeAtom_ok onExit (memcmpAtomOf id) pl base dq buf off1 off2 len (matches_memcmpAtomOf id)

/-- Self-aliased `memcmp` proof over any matching `CodeAtom`. -/
theorem memcmp_self_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hMatch : matchesNoRelocAtom memcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (memcmpSelfSpec p dq bs) := by
  refine AbiCallOk.conseq (Nat.le_refl 16) (fun rb => ?_) (fun _ rb' => ?_)
    (memcmp_same_buf_codeAtom_ok onExit atom pl p dq bs 0 0 bs.length hMatch)
  · dsimp only [memcmpSelfSpec, memcmpSameBufSpec]
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨by simpa using h1, by simpa using h2, h3, Nat.zero_add _ ▸ Nat.le_refl _,
       Nat.zero_add _ ▸ Nat.le_refl _, h4⟩ (Entails.refl _)
  · dsimp only [memcmpSelfSpec, memcmpSameBufSpec]
    rw [pureMemcmpVal_self]; exact Entails.refl _

/-- Self-aliased `memcmp` proof over `memcmpAtomOf id`. -/
theorem memcmp_self_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (memcmpAtomOf id) pl) (memcmpSelfSpec p dq bs) :=
  memcmp_self_codeAtom_ok onExit (memcmpAtomOf id) pl p dq bs (matches_memcmpAtomOf id)

end

end VerifiedLibraries.Musl
