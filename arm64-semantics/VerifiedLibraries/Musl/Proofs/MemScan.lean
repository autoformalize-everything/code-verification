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
public import VerifiedLibraries.Musl.Proofs.MemCmp
import ProofLib.ABI.FrameAuto
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Generated.StrlenV4
import VerifiedLibraries.Musl.Generated.StrnlenV4
import VerifiedLibraries.Musl.Generated.MemchrV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# ProofLib V4 Shallow Byte-Comparison & Scan Proofs (`VerifiedLibraries.Musl.Proofs.MemScan`)

Canonical zero-relocation `ProofLib.V4.Shallow` (`Origins` + `RegionLiftTerm`) proofs for stock
Zig/musl linear-scan routines (`stackNeed = 16`, `0` relocations) backed by out-of-source generated
`NoTpidr` V4 certificates (`Generated/{StrlenV4,StrnlenV4,MemchrV4}`), together with `MemCmp`:
1. `strlen` (`strlenSpec`, `strlenPaddedSpec`)
2. `strnlen` (`strnlenSpec`)
3. `memchr` (`memchrSpec`)
4. Re-exported from `MemCmp`: `bcmp` (`bcmpSpec`, `bcmpSameBufSpec`) and `memcmp`
   (`memcmpSpec`, `memcmpSelfSpec`, `memcmpSameBufSpec`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Proofs
open VerifiedLibraries.Musl.Generated.StrlenV4
open VerifiedLibraries.Musl.Generated.StrnlenV4
open VerifiedLibraries.Musl.Generated.MemchrV4

/-! ## 1. Shared Shallow-Origin & Bitvector Helpers -/

local macro "v4_br" : tactic =>
  `(tactic| (rw [← arm64_logic_entails]; refine ProofLib.V4.Tactics.wpTerm_br_erased ?_;
             rw [arm64_logic_entails];
             simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, ProofLib.V4.L2.Fact.resolveAlias,
               List.reverse, List.reverseAux, List.map, List.getD_cons_zero, List.getD_cons_succ,
               BitVec.zero_or, BitVec.or_self]))

local macro "v4_step_all" : tactic =>
  `(tactic| repeat (first
    | wp_erased_steps
    | v4_br
    | (rw [← arm64_logic_entails]; refine ProofLib.V4.Tactics.wpTerm_ret_erased ?_;
       rw [arm64_logic_entails];
       simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, ProofLib.V4.L2.Fact.resolveAlias,
         List.reverse, List.reverseAux, List.map, List.getD_cons_zero, List.getD_cons_succ,
         BitVec.zero_or, BitVec.or_self])))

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

private theorem trunc32_and_255_zext64_trunc32 (c64 : BitVec 64) :
    ((c64.truncate 32 &&& 255#32).zeroExtend 64).truncate 32 = (c64.truncate 8).zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have h255 : (255#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 8 - 1) := by decide
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, h255]
  have hmod : (BitVec.ofNat 32 (2 ^ 8 - 1)).toNat = 2 ^ 8 - 1 := by decide
  rw [hmod, Nat.and_two_pow_sub_one_eq_mod]
  have h8 : (2 : Nat) ^ 8 = 256 := by decide
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  omega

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

private theorem wpOps_load_byte_single {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState Unit} {base : BitVec 64} {dq : Dfrac} {buf : Bytes} {off : Nat} {F : SepProp}
    (hwm : w.mem = MemState.ofSingleImmut base dq buf)
    (hbnd : base.toNat + buf.length ≤ 2 ^ 64) (hlt : off < buf.length)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hCont : (interpWorld (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 (buf[off]'hlt) :: env) k) :
    (interpWorld (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  refine wpOps_load_world_erased (s := ⟨0, off, 1⟩)
    (by rw [hwm]; rfl)
    (by rw [hwm, hAddr]; exact ⟨rfl, ⟨.immut dq, ⟨base, buf.length⟩⟩, rfl, hbnd,
          Nat.succ_le_of_lt hlt, rfl⟩)
    (by rw [hwm]; exact MemState.wellSized_ofSingleImmut base dq buf) ?_
  rw [show w.mem.readSlice ⟨0, off, 1⟩ = [buf[off]'hlt] by
        rw [hwm]; exact readSlice_one_eq_singleton hlt,
      val_decodeLE_w8]
  exact hCont

private theorem matches_strlenAtomOf (id : AtomId) :
    matchesNoRelocAtom strlenCanonAtom (strlenAtomOf id) = true := by
  simp [matchesNoRelocAtom, strlenCanonAtom, strlenAtomOf]

private theorem matches_strnlenAtomOf (id : AtomId) :
    matchesNoRelocAtom strnlenCanonAtom (strnlenAtomOf id) = true := by
  simp [matchesNoRelocAtom, strnlenCanonAtom, strnlenAtomOf]

private theorem matches_memchrAtomOf (id : AtomId) :
    matchesNoRelocAtom memchrCanonAtom (memchrAtomOf id) = true := by
  simp [matchesNoRelocAtom, memchrCanonAtom, memchrAtomOf]

/-! ## 2. `strlen` (`stackNeed = 16`) -/

public section

/-- Exact NUL-terminated `strlen(ptr)` contract (`stackNeed := 16`). -/
@[expose] def strlenSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ 0#8 ∉ bs ∧ ptr.toNat + bs.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq (bs ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗
    ptsTo ptr dq (bs ++ [0#8])

#derive_abi_frames strlenSpec

/-- Padded `strlen(ptr)` contract over `ptsTo ptr dq (bs ++ [0#8] ++ pad)`. -/
@[expose] def strlenPaddedSpec (ptr : BitVec 64) (dq : Dfrac)
    (bs pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ 0#8 ∉ bs ∧ ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq (bs ++ [0#8] ++ pad)
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗
    ptsTo ptr dq (bs ++ [0#8] ++ pad)

#derive_abi_frames strlenPaddedSpec

end

private def strlenFullV4Spec (ptr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (extra : Prop) (buf : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => match args with
    | [.int .w64 x0] => ⌜x0 = ptr ∧ 0#8 ∉ bs ∧ extra⌝ ∗ ptsTo ptr dq buf
    | _ => ⌜False⌝
  post := fun _ rets => match rets with
    | [.int .w64 ret] => ⌜ret = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo ptr dq buf
    | _ => ⌜False⌝

/-- Unified `Shallow.RegionLiftTerm` proof for `strlen_l2` over `MemState.ofSingleImmut ptr dq buf`
    where `buf = bs ++ [0#8] ++ pad` (covers both `strlenSpec` and `strlenPaddedSpec`). -/
private theorem strlen_regionLift {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {dq : Dfrac} {bs pad buf : List (BitVec 8)}
    (hbuf : buf = bs ++ [0#8] ++ pad) (hnn : 0#8 ∉ bs)
    (hbnd : ptr.toNat + buf.length ≤ 2 ^ 64)
    (hPost : interp (L := AtomSep.IPM.instIpmLogicAtomSep) (MemState.ofSingleImmut ptr dq buf) ⊢
      post [.int .w64 (BitVec.ofNat 64 bs.length)]) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg strlen_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 0, bodyBlocks := [0, 1, 2], exits := [] }
      (fun args w => w.mem = MemState.ofSingleImmut ptr dq buf ∧ args = [.int .w64 ptr])
      (fun _ _ _ => False) := by
  let st := MemState.ofSingleImmut ptr dq buf
  have hlenBuf : buf.length = bs.length + 1 + pad.length := by simp [hbuf]; omega
  let loopInv : List Val → WorldState Unit → Prop := fun largs w =>
    w.mem = st ∧ ∃ idx : Nat, idx ≤ bs.length ∧
      largs = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 idx)]
  let loopMeas : List Val → WorldState Unit → Nat := fun largs _ =>
    match largs with | [_, .int .w64 iv] => bs.length - iv.toNat | _ => 0
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx cfg strlen_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 1, bodyBlocks := [1, 2], exits := [] }
      loopInv (fun _ _ _ => False) := by
    refine regionLiftTerm_loop loopInv loopMeas (fun _ _ _ => False) fun m args w F
      ⟨⟨hwm, idx, hle, hargs⟩, hmeas⟩ hExit => ?_
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    have hidx_lt64 : idx < 2 ^ 64 := by omega
    have hmEq : bs.length - idx = m := by
      simp only [loopMeas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt64] at hmeas
      exact hmeas
    have hltBuf : idx < buf.length := by omega
    wp_erased_enter
    refine wpOps_load_byte_single hwm hbnd hltBuf rfl ?_
    wp_erased_steps; v4_condBr
    by_cases heq : idx = bs.length
    · subst heq
      have hget : buf[bs.length]'hltBuf = 0#8 := by
        simp only [hbuf, List.append_assoc]
        rw [List.getElem_append_right (Nat.le_refl _)]; simp
      rw [hget, ite_eq_right (by decide)]; v4_step_all
      rw [BitVec.add_sub_cancel]
      exact ret_unit_world hwm hPost
    · have hlt : idx < bs.length := by omega
      have hget : buf[idx]'hltBuf = bs[idx]'hlt := by
        simp only [hbuf, List.append_assoc]
        rw [List.getElem_append_left hlt]
      have hnz : bs[idx]'hlt ≠ 0#8 := fun h => hnn (h ▸ List.getElem_mem hlt)
      have hcond : ((buf[idx]'hltBuf).zeroExtend 32 != 0#32) = true := by
        rw [hget]; exact bne_iff_ne.mpr (fun h => hnz ((zext32_eq_iff _ 0#8).mp h))
      rw [ite_eq_left hcond, ofNat64_add idx 1]
      refine hExit 1 _ w (by simp) (Or.inl ⟨rfl, ⟨hwm, idx + 1, by omega, rfl⟩, ?_⟩)
      simp only [loopMeas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]
      omega
  refine regionLiftTerm_seq
    (rv₁ := { entry := 0, bodyBlocks := [0], exits := [1] })
    (midPost := fun b largs w => b = 1 ∧ loopInv largs w) rfl ?_ ?_
  · intro args w F ⟨hwm, hargs⟩ hExit
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    wp_erased_enter; wp_erased_steps; v4_br
    exact hExit 1 _ w (by simp) ⟨rfl, hwm, 0, Nat.zero_le _, rfl⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    exact regionLiftTerm_weaken hLoop (fun _ _ h => h.2) (fun _ _ _ h => nomatch h)

private theorem strlen_of_buf (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (ptr : BitVec 64) (dq : Dfrac) (bs pad buf : List (BitVec 8))
    (extra : Prop) (hbuf : buf = bs ++ [0#8] ++ pad)
    (hExtra : extra → ptr.toNat + buf.length ≤ 2 ^ 64)
    (hMatch : matchesNoRelocAtom strlenCanonAtom atom = true) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (V4CallSpec.toAbiSpec strlen_cc 16 (strlenFullV4Spec ptr dq bs extra buf)) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strlen_ccTable
  have hLower := strlen_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl))
  let st := MemState.ofSingleImmut ptr dq buf
  refine abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 1, 2], exits := [] })
    (pre := fun args w => w.mem = st ∧ 0#8 ∉ bs ∧ extra ∧ args = [.int .w64 ptr])
    (exitPost := fun _ _ _ => False) rfl rfl rfl hLower
    (fun args => by
      dsimp only [strlenFullV4Spec]
      split
      · rename_i x0
        refine pure_sepConj_elim_left fun ⟨hx0, hnn, hex⟩ => ?_
        subst x0
        refine Entails.trans ?_ (sepExists_intro _ (⟨st, ()⟩ : WorldState Unit))
        refine pure_sepConj_intro_left ⟨rfl, hnn, hex, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofSingleImmut]
        exact Entails.refl _
      · exact pure_elim False.elim)
    (fun _ ab args w F ⟨hwm, hnn, hex, hargs⟩ hExit =>
      strlen_regionLift (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        (onExit := fun out _ => onExit out) hbuf hnn (hExtra hex)
        (by dsimp only [strlenFullV4Spec]; rw [interp_ofSingleImmut]
            exact pure_sepConj_intro_left rfl (Entails.refl _))
        args w F ⟨hwm, hargs⟩ hExit)

public section

/-- Arbitrary-`CodeAtom` V4 Shallow proof for `strlen` (`0` relocations, `NoTpidr`). -/
theorem strlen_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strlenCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strlenSpec ptr dq bs) :=
  strlen_of_buf onExit atom pl ptr dq bs [] (bs ++ [0#8]) (ptr.toNat + bs.length + 1 ≤ 2 ^ 64)
    (by simp) (by simp; omega) hMatch

/-- `AtomId`-parametric V4 proof for `strlen` over `strlenAtomOf id`. -/
theorem strlen_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strlenAtomOf id) pl) (strlenSpec ptr dq bs) :=
  strlen_codeAtom_ok onExit (strlenAtomOf id) pl ptr dq bs (matches_strlenAtomOf id)

/-- Symbol-address V4 proof for `strlen` over any matching `CodeAtom`. -/
theorem strlen_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strlen" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strlenCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenSpec ptr dq bs) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strlen_codeAtom_ok onExit atom pl ptr dq bs hMatch)

/-- Symbol-address V4 proof for `strlen` over `strlenAtomOf id`. -/
theorem strlen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strlen" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strlenAtomOf id) pl)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenSpec ptr dq bs) :=
  strlen_codeAtom_sym_ok hsym hcode ptr dq bs (matches_strlenAtomOf id)

/-- Padded `strlen` proof over any matching `CodeAtom` via single-origin `MemState.ofSingleImmut`. -/
theorem strlen_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (ptr : BitVec 64) (dq : Dfrac) (bs pad : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strlenCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strlenPaddedSpec ptr dq bs pad) :=
  strlen_of_buf onExit atom pl ptr dq bs pad (bs ++ [0#8] ++ pad)
    (ptr.toNat + bs.length + 1 + pad.length ≤ 2 ^ 64) rfl (by simp; omega) hMatch

/-- Padded `strlen` proof over `strlenAtomOf id`. -/
theorem strlen_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (ptr : BitVec 64) (dq : Dfrac) (bs pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strlenAtomOf id) pl) (strlenPaddedSpec ptr dq bs pad) :=
  strlen_padded_codeAtom_ok onExit (strlenAtomOf id) pl ptr dq bs pad (matches_strlenAtomOf id)

end

/-! ## 3. `strnlen` (`stackNeed = 16`) -/

public section

/-- Bounded `strnlen(ptr, maxlen)` contract (`stackNeed := 16`). -/
@[expose] def strnlenSpec (ptr maxlen : BitVec 64) (dq : Dfrac)
    (xs rest : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = maxlen ∧ 0#8 ∉ xs ∧
      ptr.toNat + (xs ++ rest).length ≤ 2 ^ 64 ∧
      (maxlen.toNat = xs.length ∨ (xs.length < maxlen.toNat ∧ ∃ tail, rest = 0#8 :: tail))⌝ ∗
    ptsTo ptr dq (xs ++ rest)
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 xs.length⌝ ∗
    ptsTo ptr dq (xs ++ rest)

#derive_abi_frames strnlenSpec

end

private def strnlenV4Spec (ptr maxlen : BitVec 64) (dq : Dfrac)
    (xs rest : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => match args with
    | [.int .w64 x0, .int .w64 x1] =>
        ⌜x0 = ptr ∧ x1 = maxlen ∧ 0#8 ∉ xs ∧
          ptr.toNat + (xs ++ rest).length ≤ 2 ^ 64 ∧
          (maxlen.toNat = xs.length ∨ (xs.length < maxlen.toNat ∧ ∃ tail, rest = 0#8 :: tail))⌝ ∗
        ptsTo ptr dq (xs ++ rest)
    | _ => ⌜False⌝
  post := fun _ rets => match rets with
    | [.int .w64 ret] =>
        ⌜ret = BitVec.ofNat 64 xs.length⌝ ∗
        ptsTo ptr dq (xs ++ rest)
    | _ => ⌜False⌝

/-- `Shallow.RegionLiftTerm` proof for `strnlen_l2` over `MemState.ofSingleImmut ptr dq (xs ++ rest)`. -/
private theorem strnlen_regionLift {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr maxlen : BitVec 64} {dq : Dfrac} {xs rest : List (BitVec 8)}
    (hnn : 0#8 ∉ xs) (hbnd : ptr.toNat + (xs ++ rest).length ≤ 2 ^ 64)
    (hcases : maxlen.toNat = xs.length ∨ (xs.length < maxlen.toNat ∧ ∃ tail, rest = 0#8 :: tail))
    (hPost : interp (L := AtomSep.IPM.instIpmLogicAtomSep)
        (MemState.ofSingleImmut ptr dq (xs ++ rest)) ⊢
      post [.int .w64 (BitVec.ofNat 64 xs.length)]) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg strnlen_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5], exits := [] }
      (fun args w => w.mem = MemState.ofSingleImmut ptr dq (xs ++ rest) ∧
        args = [.int .w64 ptr, .int .w64 maxlen])
      (fun _ _ _ => False) := by
  let st := MemState.ofSingleImmut ptr dq (xs ++ rest)
  let loopInv : List Val → WorldState Unit → Prop := fun largs w =>
    w.mem = st ∧ ∃ idx : Nat, idx ≤ xs.length ∧ idx < maxlen.toNat ∧
      largs = [.int .w64 (BitVec.ofNat 64 idx), .int .w64 maxlen, .int .w64 ptr]
  let loopMeas : List Val → WorldState Unit → Nat := fun largs _ =>
    match largs with | [.int .w64 iv, _, _] => xs.length - iv.toNat | _ => 0
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx cfg strnlen_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 2, bodyBlocks := [2, 3, 4, 5], exits := [] }
      loopInv (fun _ _ _ => False) := by
    refine regionLiftTerm_loop loopInv loopMeas (fun _ _ _ => False) fun m args w F
      ⟨⟨hwm, idx, hle, hidx_lt, hargs⟩, hmeas⟩ hExit => ?_
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    have hidx_lt64 : idx < 2 ^ 64 := by have := maxlen.isLt; omega
    have hmEq : xs.length - idx = m := by
      simp only [loopMeas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt64] at hmeas
      exact hmeas
    wp_erased_enter
    by_cases heq : idx = xs.length
    · subst heq
      rcases hcases with hEq | ⟨_, tail, hrest⟩
      · omega
      · have hltBuf : xs.length < (xs ++ rest).length := by simp [hrest]
        have hget : (xs ++ rest)[xs.length]'hltBuf = 0#8 := by
          rw [List.getElem_append_right (Nat.le_refl _)]; simp [hrest]
        refine wpOps_load_byte_single hwm hbnd hltBuf rfl ?_
        wp_erased_steps; v4_condBr
        rw [hget, ite_eq_left (by decide)]; v4_step_all
        exact ret_unit_world hwm hPost
    · have hlt : idx < xs.length := by omega
      have hltBuf : idx < (xs ++ rest).length := by simp; omega
      have hnz : xs[idx]'hlt ≠ 0#8 := fun h => hnn (h ▸ List.getElem_mem hlt)
      refine wpOps_load_byte_single hwm hbnd hltBuf rfl ?_
      wp_erased_steps; v4_condBr
      have hcond : (((xs ++ rest)[idx]'hltBuf).zeroExtend 32 == 0#32) = false := by
        rw [List.getElem_append_left hlt]
        exact beq_eq_false_iff_ne.mpr (fun h => hnz ((zext32_eq_iff _ 0#8).mp h))
      rw [ite_eq_right (by simp [hcond])]
      wp_erased_steps; v4_condBr
      rw [ofNat64_add idx 1]
      have hlt64 : idx + 1 < 2 ^ 64 := by have := maxlen.isLt; omega
      by_cases hreach : maxlen.toNat = idx + 1
      · have hmEq' : maxlen = BitVec.ofNat 64 (idx + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [hreach, Nat.mod_eq_of_lt hlt64]
        have hcond2 : (maxlen != BitVec.ofNat 64 (idx + 1)) = false := by
          rw [hmEq']; exact bne_self_eq_false _
        rw [ite_eq_right (by simp [hcond2])]; v4_step_all
        have hlen_eq : xs.length = idx + 1 := by rcases hcases with h1 | ⟨h1, _⟩ <;> omega
        rw [hmEq', ← hlen_eq]
        exact ret_unit_world hwm hPost
      · have hcond2 : (maxlen != BitVec.ofNat 64 (idx + 1)) = true := by
          apply bne_iff_ne.mpr; intro h
          have ht := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt hlt64] at ht; omega
        rw [ite_eq_left hcond2]
        refine hExit 2 _ w (by simp) (Or.inl ⟨rfl, ⟨hwm, idx + 1, by omega, by omega, rfl⟩, ?_⟩)
        simp only [loopMeas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
        omega
  refine regionLiftTerm_seq
    (rv₁ := { entry := 0, bodyBlocks := [0, 1], exits := [2] })
    (midPost := fun b largs w => b = 2 ∧ loopInv largs w) rfl ?_ ?_
  · intro args w F ⟨hwm, hargs⟩ hExit
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    wp_erased_steps; v4_condBr
    by_cases hz : maxlen = 0#64
    · subst hz; rw [ite_eq_left (by decide)]; v4_step_all
      have hxs0 : xs.length = 0 := by rcases hcases with h1 | ⟨h1, _⟩ <;> simp at h1 <;> omega
      rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 xs.length by simp [hxs0]]
      exact ret_unit_world hwm hPost
    · have hcond : (maxlen == 0#64) = false := beq_eq_false_iff_ne.mpr hz
      have hm_pos : 0 < maxlen.toNat :=
        Nat.pos_of_ne_zero (fun h => hz (BitVec.eq_of_toNat_eq (y := 0#64) h))
      rw [ite_eq_right (by simp [hcond])]
      wp_erased_enter; wp_erased_steps; v4_br
      exact hExit 2 _ w (by simp) ⟨rfl, hwm, 0, Nat.zero_le _, hm_pos, rfl⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    exact regionLiftTerm_weaken hLoop (fun _ _ h => h.2) (fun _ _ _ h => nomatch h)

public section

/-- Arbitrary-`CodeAtom` V4 Shallow proof for `strnlen` (`0` relocations, `NoTpidr`). -/
theorem strnlen_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (ptr maxlen : BitVec 64) (dq : Dfrac)
    (xs rest : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strnlenCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strnlenSpec ptr maxlen dq xs rest) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strnlen_ccTable
  have hLower := strnlen_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl))
  let st := MemState.ofSingleImmut ptr dq (xs ++ rest)
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5], exits := [] })
    (pre := fun args w => w.mem = st ∧ 0#8 ∉ xs ∧
      ptr.toNat + (xs ++ rest).length ≤ 2 ^ 64 ∧
      (maxlen.toNat = xs.length ∨ (xs.length < maxlen.toNat ∧ ∃ tail, rest = 0#8 :: tail)) ∧
      args = [.int .w64 ptr, .int .w64 maxlen])
    (exitPost := fun _ _ _ => False) (callSpec := strnlenV4Spec ptr maxlen dq xs rest)
    rfl rfl rfl hLower
    (fun args => by
      dsimp only [strnlenV4Spec]
      split
      · rename_i x0 x1
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hnn, hbnd, hcases⟩ => ?_
        subst x0; subst x1
        refine Entails.trans ?_ (sepExists_intro _ (⟨st, ()⟩ : WorldState Unit))
        refine pure_sepConj_intro_left ⟨rfl, hnn, hbnd, hcases, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofSingleImmut]
        exact Entails.refl _
      · exact pure_elim False.elim)
    (fun _ ab args w F ⟨hwm, hnn, hbnd, hcases, hargs⟩ hExit =>
      strnlen_regionLift (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        (onExit := fun out _ => onExit out) hnn hbnd hcases
        (by dsimp only [strnlenV4Spec]; rw [interp_ofSingleImmut]
            exact pure_sepConj_intro_left rfl (Entails.refl _))
        args w F ⟨hwm, hargs⟩ hExit)

/-- `AtomId`-parametric V4 proof for `strnlen` over `strnlenAtomOf id`. -/
theorem strnlen_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (ptr maxlen : BitVec 64) (dq : Dfrac) (xs rest : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strnlenAtomOf id) pl) (strnlenSpec ptr maxlen dq xs rest) :=
  strnlen_codeAtom_ok onExit (strnlenAtomOf id) pl ptr maxlen dq xs rest (matches_strnlenAtomOf id)

/-- Symbol-address V4 proof for `strnlen` over any matching `CodeAtom`. -/
theorem strnlen_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strnlen" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (ptr maxlen : BitVec 64) (dq : Dfrac) (xs rest : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strnlenCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strnlen") ctx (strnlenSpec ptr maxlen dq xs rest) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strnlen_codeAtom_ok onExit atom pl ptr maxlen dq xs rest hMatch)

/-- Symbol-address V4 proof for `strnlen` over `strnlenAtomOf id`. -/
theorem strnlen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strnlen" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strnlenAtomOf id) pl)
    (ptr maxlen : BitVec 64) (dq : Dfrac) (xs rest : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strnlen") ctx (strnlenSpec ptr maxlen dq xs rest) :=
  strnlen_codeAtom_sym_ok hsym hcode ptr maxlen dq xs rest (matches_strnlenAtomOf id)

end

/-! ## 4. `memchr` (`stackNeed = 16`) -/

public section

/-- `memchr(ptr, c, n)` contract returning `memchrPtr ptr c bs` (`stackNeed := 16`). -/
@[expose] def memchrSpec (ptr : BitVec 64) (c : BitVec 8) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1.truncate 8 = c ∧ rb.x2.toNat = bs.length ∧
      ptr ≠ 0#64 ∧ ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq bs
  post := fun _ rb' =>
    ⌜rb'.x0 = memchrPtr ptr c bs⌝ ∗
    ptsTo ptr dq bs

#derive_abi_frames memchrSpec

end

private def memchrV4Spec (ptr : BitVec 64) (c : BitVec 8) (dq : Dfrac)
    (bs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args => match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
        ⌜x0 = ptr ∧ x1.truncate 8 = c ∧ x2.toNat = bs.length ∧
          ptr ≠ 0#64 ∧ ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo ptr dq bs
    | _ => ⌜False⌝
  post := fun _ rets => match rets with
    | [.int .w64 ret] =>
        ⌜ret = memchrPtr ptr c bs⌝ ∗
        ptsTo ptr dq bs
    | _ => ⌜False⌝

/-- `Shallow.RegionLiftTerm` proof for `memchr_l2` over `MemState.ofSingleImmut ptr dq bs`. -/
private theorem memchr_regionLift {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {c : BitVec 8} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64)
    (hPost : interp (L := AtomSep.IPM.instIpmLogicAtomSep) (MemState.ofSingleImmut ptr dq bs) ⊢
      post [.int .w64 (memchrPtr ptr c bs)]) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg memchr_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6], exits := [] }
      (fun args w => w.mem = MemState.ofSingleImmut ptr dq bs ∧
        ∃ x1 x2 : BitVec 64, x1.truncate 8 = c ∧ x2.toNat = bs.length ∧
          args = [.int .w64 ptr, .int .w64 x1, .int .w64 x2])
      (fun _ _ _ => False) := by
  let st := MemState.ofSingleImmut ptr dq bs
  let loopInv : List Val → WorldState Unit → Prop := fun largs w =>
    w.mem = st ∧ bs.length < 2 ^ 64 ∧ ∃ idx r : Nat, ∃ cMask : BitVec 64,
      1 ≤ r ∧ idx + r = bs.length ∧ cMask.truncate 32 = c.zeroExtend 32 ∧
      (∀ j (hj : j < bs.length), j < idx → bs[j]'hj ≠ c) ∧
      largs = [.int .w64 (ptr + BitVec.ofNat 64 idx),
               .int .w64 (BitVec.ofNat 64 r), .int .w64 cMask]
  let loopMeas : List Val → WorldState Unit → Nat := fun largs _ =>
    match largs with | [_, .int .w64 rv, _] => rv.toNat | _ => 0
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx cfg memchr_l2 ab post post onExit
      (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      { entry := 2, bodyBlocks := [2, 3, 4, 5, 6], exits := [] }
      loopInv (fun _ _ _ => False) := by
    refine regionLiftTerm_loop loopInv loopMeas (fun _ _ _ => False) fun m args w F
      ⟨⟨hwm, hlen_lt, idx, r, cMask, hr_pos, hsum, hcMask, hmiss, hargs⟩, hmeas⟩ hExit => ?_
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    have hmEq : r = m := by
      simp only [loopMeas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)] at hmeas
      exact hmeas
    have hlt : idx < bs.length := by omega
    wp_erased_enter
    refine wpOps_load_byte_single hwm hbnd hlt rfl ?_
    wp_erased_steps; v4_condBr
    by_cases hhit : bs[idx]'hlt = c
    · have hcond : ((bs[idx]'hlt).zeroExtend 32 == cMask.truncate 32) = true := by
        rw [hcMask, hhit]; exact beq_self_eq_true _
      rw [ite_eq_left hcond]; v4_step_all
      rw [← memchrPtr_of_hit hlt (fun j hj => hmiss j (by omega) hj) hhit]
      exact ret_unit_world hwm hPost
    · have hcond : ((bs[idx]'hlt).zeroExtend 32 == cMask.truncate 32) = false := by
        rw [hcMask]; exact beq_eq_false_iff_ne.mpr (fun h => hhit ((zext32_eq_iff _ _).mp h))
      rw [ite_eq_right (by simp [hcond])]
      wp_erased_steps; v4_condBr
      by_cases h1 : r = 1
      · subst h1; rw [ite_eq_right (by decide)]; v4_step_all
        have hall : ∀ j (hj : j < bs.length), bs[j]'hj ≠ c := fun j hj => by
          by_cases hjlt : j < idx
          · exact hmiss j hj hjlt
          · have hjeq : j = idx := by omega
            subst hjeq; exact hhit
        rw [← memchrPtr_of_miss (ptr := ptr) hall]
        exact ret_unit_world hwm hPost
      · rw [ite_eq_left (bv64_ne_one_of_ge2 (by omega) (by omega)),
            bv64_add_ofNat_one, bv64_sub_one_of_pos hr_pos]
        refine hExit 2 _ w (by simp) (Or.inl ⟨rfl, ⟨hwm, hlen_lt, idx + 1, r - 1, cMask,
          by omega, by omega, hcMask, ?_, rfl⟩, ?_⟩)
        · intro j hj hjlt'
          by_cases hjlt : j < idx
          · exact hmiss j hj hjlt
          · have hjeq : j = idx := by omega
            subst hjeq; exact hhit
        · simp only [loopMeas, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r - 1 < 2 ^ 64)]
          omega
  refine regionLiftTerm_seq
    (rv₁ := { entry := 0, bodyBlocks := [0, 1], exits := [2] })
    (midPost := fun b largs w => b = 2 ∧ loopInv largs w) rfl ?_ ?_
  · intro args w F ⟨hwm, x1, x2, hc, hn, hargs⟩ hExit
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    subst hargs
    have hlen_lt : bs.length < 2 ^ 64 := by rw [← hn]; exact x2.isLt
    wp_erased_steps; v4_condBr
    by_cases hz : x2 = 0#64
    · subst hz; rw [ite_eq_left (by decide)]; v4_step_all
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hn.symm)
      rw [show (0#64 : BitVec 64) = memchrPtr ptr c bs by simp [hnil, memchrPtr, memchrIdx]]
      exact ret_unit_world hwm hPost
    · have hcond : (x2 == 0#64) = false := beq_eq_false_iff_ne.mpr hz
      have hpos : 1 ≤ bs.length := by
        rcases Nat.eq_zero_or_pos bs.length with h0 | hp
        · exfalso; apply hz; apply BitVec.eq_of_toNat_eq; simp [hn, h0]
        · exact hp
      have hx2_eq : x2 = BitVec.ofNat 64 bs.length := by
        apply BitVec.eq_of_toNat_eq; simp [hn, Nat.mod_eq_of_lt hlen_lt]
      rw [ite_eq_right (by simp [hcond])]
      wp_erased_enter; wp_erased_steps; v4_br
      exact hExit 2 _ w (by simp) ⟨rfl, hwm, hlen_lt, 0, bs.length,
        (x1.truncate 32 &&& 255#32).zeroExtend 64, hpos, Nat.zero_add _,
        by rw [trunc32_and_255_zext64_trunc32, hc], (fun _ _ h => nomatch h),
        by rw [← hx2_eq, BitVec.add_zero]⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    exact regionLiftTerm_weaken hLoop (fun _ _ h => h.2) (fun _ _ _ h => nomatch h)

public section

/-- Arbitrary-`CodeAtom` V4 Shallow proof for `memchr` (`0` relocations, `NoTpidr`). -/
theorem memchr_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (ptr : BitVec 64) (c : BitVec 8) (dq : Dfrac)
    (bs : List (BitVec 8))
    (hMatch : matchesNoRelocAtom memchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (memchrSpec ptr c dq bs) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) memchr_ccTable
  have hLower := memchr_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl))
  let st := MemState.ofSingleImmut ptr dq bs
  exact abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
    (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6], exits := [] })
    (pre := fun args w => w.mem = st ∧ ptr.toNat + bs.length ≤ 2 ^ 64 ∧
      ∃ x1 x2 : BitVec 64, x1.truncate 8 = c ∧ x2.toNat = bs.length ∧
        args = [.int .w64 ptr, .int .w64 x1, .int .w64 x2])
    (exitPost := fun _ _ _ => False) (callSpec := memchrV4Spec ptr c dq bs)
    rfl rfl rfl hLower
    (fun args => by
      dsimp only [memchrV4Spec]
      split
      · rename_i x0 x1 x2
        refine pure_sepConj_elim_left fun ⟨hx0, hc, hn, _, hbnd⟩ => ?_
        subst x0
        refine Entails.trans ?_ (sepExists_intro _ (⟨st, ()⟩ : WorldState Unit))
        refine pure_sepConj_intro_left ⟨rfl, hbnd, x1, x2, hc, hn, rfl⟩ ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofSingleImmut]
        exact Entails.refl _
      · exact pure_elim False.elim)
    (fun _ ab args w F ⟨hwm, hbnd, x1, x2, hc, hn, hargs⟩ hExit =>
      memchr_regionLift (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab)
        (onExit := fun out _ => onExit out) hbnd
        (by dsimp only [memchrV4Spec]; rw [interp_ofSingleImmut]
            exact pure_sepConj_intro_left rfl (Entails.refl _))
        args w F ⟨hwm, x1, x2, hc, hn, hargs⟩ hExit)

/-- `AtomId`-parametric V4 proof for `memchr` over `memchrAtomOf id`. -/
theorem memchr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (ptr : BitVec 64) (c : BitVec 8) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (memchrAtomOf id) pl) (memchrSpec ptr c dq bs) :=
  memchr_codeAtom_ok onExit (memchrAtomOf id) pl ptr c dq bs (matches_memchrAtomOf id)

/-- Symbol-address V4 proof for `memchr` over any matching `CodeAtom`. -/
theorem memchr_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "memchr" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (ptr : BitVec 64) (c : BitVec 8) (dq : Dfrac) (bs : List (BitVec 8))
    (hMatch : matchesNoRelocAtom memchrCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr c dq bs) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (memchr_codeAtom_ok onExit atom pl ptr c dq bs hMatch)

/-- Symbol-address V4 proof for `memchr` over `memchrAtomOf id`. -/
theorem memchr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "memchr" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (memchrAtomOf id) pl)
    (ptr : BitVec 64) (c : BitVec 8) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr c dq bs) :=
  memchr_codeAtom_sym_ok hsym hcode ptr c dq bs (matches_memchrAtomOf id)

end

end VerifiedLibraries.Musl
