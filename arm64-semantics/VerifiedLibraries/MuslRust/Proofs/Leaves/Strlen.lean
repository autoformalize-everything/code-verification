/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Pure.Mycroft
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Generated.StrlenDecomp

/-!
# `strlen` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Strlen`)

Verifies `strlenAtom` (`88` B, `22` insns) in `MuslRustAtoms` against `strlenPaddedSpec` over
`cstrPaddedPtsTo` (`7 ≤ pad.length`), covering the unaligned byte prologue, 8-byte aligned
Mycroft word loop, and byte-by-byte tail loop, via ProofLib V4 `Shallow` (`NoTpidr`),
and registers `@[fn_spec "strlen"]`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.StrlenDecomp

private def strlenEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private def strlenV4Spec (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 a0] => ⌜a0 = ptr⌝ ∗ cstrPaddedPtsTo ptr dq s pad
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [.int .w64 rv] => ⌜rv = BitVec.ofNat 64 s.length⌝ ∗ cstrPaddedPtsTo ptr dq s pad
    | _ => ⌜False⌝

private theorem add_ofNat_add1 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 k) + 1#64 = base + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

private theorem add_ofNat_add8 (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 k) + 8#64 = base + BitVec.ofNat 64 (k + 8) := by
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]

private theorem mycroft_const_eq :
    bvInsertBits 0 16 (0#64 ||| 0xfefefefefefefefe#64) 0x000000000000feff#64 = 0xfefefefefefefeff#64 := by
  decide

private theorem alu_mycroft_eq (w : BitVec 64) :
    ((w + 0xfefefefefefefeff#64) &&& ~~~w) &&& 0x8080808080808080#64 = mycroftZeroMask w := by
  have hneg : (0xfefefefefefefeff#64 : BitVec 64) = -0x0101010101010101#64 := by decide
  rw [hneg, ← BitVec.sub_eq_add_neg]; rfl

private theorem loadVal_w8_singleImmut {dq : Dfrac} {ptr : BitVec 64} {bs : List (BitVec 8)}
    {k : Nat} (hk : k < bs.length) :
    (memStateSingleImmut dq ptr bs).loadVal .w8 ⟨0, k, 1⟩ = .int .w8 (bs[k]'hk) := by
  simp only [MemState.loadVal, MemState.readSlice, memStateSingleImmut, memStateOfEntries,
    List.getElem?_cons_zero]
  rw [List.drop_eq_getElem_cons hk]
  rfl

private theorem loadVal_w64_singleImmut {dq : Dfrac} {ptr : BitVec 64} {bs : List (BitVec 8)}
    {k : Nat} (hk8 : k + 8 ≤ bs.length) :
    (memStateSingleImmut dq ptr bs).loadVal .w64 ⟨0, k, 8⟩ =
      .int .w64 (Arm64.word64OfBytesLE bs k) := by
  simp only [MemState.loadVal, MemState.readSlice, memStateSingleImmut, memStateOfEntries,
    List.getElem?_cons_zero]
  rw [← AtomSep.Pure.leBytes64_word64OfBytesLE hk8]
  exact val_decodeLE_w64 _

private theorem full_byte_at_end (s pad : List (BitVec 8)) :
    (s ++ [0#8] ++ pad)[s.length]'(by simp) = 0#8 := by
  rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
  simp

private theorem full_byte_ne_zero {s pad : List (BitVec 8)} {k : Nat}
    (h0 : 0#8 ∉ s) (hk : k < s.length) :
    (s ++ [0#8] ++ pad)[k]'(by simp; omega) ≠ 0#8 := by
  have h1 : (s ++ [0#8] ++ pad)[k]'(by simp; omega) = s[k]'hk := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk]
  rw [h1]
  intro hz
  exact h0 (hz ▸ List.getElem_mem hk)

private theorem eq_zero_of_zext32_beq_zero {b : BitVec 8} (h : (b.zeroExtend 32 == 0#32) = true) :
    b = 0#8 := by
  have ht := congrArg (BitVec.truncate 8) (eq_of_beq h)
  simpa using ht

private theorem step8_le_of_mycroft_zero {s pad : List (BitVec 8)} {k : Nat}
    (hk : k ≤ s.length) (hpad : 7 ≤ pad.length)
    (hz : mycroftZeroMask (word64OfBytesLE (s ++ [0#8] ++ pad) k) = 0#64) :
    k + 8 ≤ s.length := by
  by_cases hle : k + 8 ≤ s.length
  · exact hle
  · exfalso
    have hj_lt : s.length - k < 8 := by omega
    have hne := (mycroftZeroMask_eq_zero_iff _).mp hz (s.length - k) hj_lt
    have hk8 : k + 8 ≤ (s ++ [0#8] ++ pad).length := by simp; omega
    rw [word64OfBytesLE_extract_byte hk8 hj_lt] at hne
    have hidx : k + (s.length - k) = s.length := by omega
    have hzero : (s ++ [0#8] ++ pad)[k + (s.length - k)]'(by omega) = 0#8 := by
      simp only [hidx]; exact full_byte_at_end s pad
    exact hne hzero

section V4Blocks

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {post tailPost : List Val → SepProp}

private theorem strlen_blk9_v4 (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    {F : SepProp}
    (hPost : (Shallow.interp (L := arm64V4Arch.logic)
        (memStateSingleImmut dq ptr (s ++ [0#8] ++ pad)) ∗ F) ⊢
        post [.int .w64 (BitVec.ofNat 64 s.length)]) :
    (Shallow.interp (L := arm64V4Arch.logic)
        (memStateSingleImmut dq ptr (s ++ [0#8] ++ pad)) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg strlen_l2 ab post tailPost onExit 9
        [.int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 s.length)] := by
  wp_erased_enter
  wp_erased_steps
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  change _ ⊢ post [.int .w64 ((ptr + BitVec.ofNat 64 s.length) - ptr)]
  rw [BitVec.add_comm ptr, BitVec.add_sub_cancel]
  exact hPost

private theorem strlen_tail_loop_v4 (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hNw : ptr.toNat + (s ++ [0#8] ++ pad).length ≤ 2 ^ 64) {F : SepProp}
    (hPost : (Shallow.interp (L := arm64V4Arch.logic)
        (memStateSingleImmut dq ptr (s ++ [0#8] ++ pad)) ∗ F) ⊢
        post [.int .w64 (BitVec.ofNat 64 s.length)]) :
    ∀ (rem k : Nat), k + rem = s.length →
      (Shallow.interp (L := arm64V4Arch.logic)
          (memStateSingleImmut dq ptr (s ++ [0#8] ++ pad)) ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg strlen_l2 ab post tailPost onExit 7
          [.int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 k)] := by
  let full := s ++ [0#8] ++ pad
  let st := memStateSingleImmut dq ptr full
  have hWs : st.WellSized := memStateSingleImmut_wellSized dq ptr full
  intro rem
  induction rem with
  | zero =>
    intro k hrem
    have hk : k = s.length := by omega
    subst hk
    wp_erased_enter
    refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := s.length) (w := .w8)
      (o := ⟨.immut dq, ⟨ptr, full.length⟩⟩) rfl hNw hWs rfl (by simp [full]) ?_
    rw [show st.loadVal .w8 ⟨0, s.length, 1⟩ = .int .w8 0#8 by
      rw [loadVal_w8_singleImmut (by simp [full]), full_byte_at_end]]
    wp_erased_steps
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun _ => ?_) (fun hF => by cases hF)
    exact strlen_blk9_v4 ptr dq s pad hPost
  | succ rem' ih =>
    intro k hrem
    have hk_lt : k < s.length := by omega
    have hk_full : k < full.length := by simp [full]; omega
    wp_erased_enter
    refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := k) (w := .w8)
      (o := ⟨.immut dq, ⟨ptr, full.length⟩⟩) rfl hNw hWs rfl (by exact hk_full) ?_
    rw [loadVal_w8_singleImmut hk_full]
    wp_erased_steps
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun hT => ?_) (fun _ => ?_)
    · exfalso
      exact full_byte_ne_zero (pad := pad) h0 hk_lt (eq_zero_of_zext32_beq_zero hT)
    · wp_erased_enter
      wp_erased_steps
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, List.map, envGet]
      rw [add_ofNat_add1]
      exact ih (k + 1) (by omega)

private theorem strlen_word_loop_v4 (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hpad : 7 ≤ pad.length)
    (hNw : ptr.toNat + (s ++ [0#8] ++ pad).length ≤ 2 ^ 64) {F : SepProp}
    (hPost : (Shallow.interp (L := arm64V4Arch.logic)
        (memStateSingleImmut dq ptr (s ++ [0#8] ++ pad)) ∗ F) ⊢
        post [.int .w64 (BitVec.ofNat 64 s.length)]) :
    ∀ (w k : Nat), k ≤ s.length → s.length < k + 8 * w →
      (Shallow.interp (L := arm64V4Arch.logic)
          (memStateSingleImmut dq ptr (s ++ [0#8] ++ pad)) ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg strlen_l2 ab post tailPost onExit 5
          [.int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 k), .int .w64 0xfefefefefefefeff#64] := by
  let full := s ++ [0#8] ++ pad
  let st := memStateSingleImmut dq ptr full
  have hWs : st.WellSized := memStateSingleImmut_wellSized dq ptr full
  intro w
  induction w with
  | zero => intro k _ hw; omega
  | succ w' ih =>
    intro k hk hw
    have hk8_full : k + 8 ≤ full.length := by simp [full]; omega
    wp_erased_enter
    refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := k) (w := .w64)
      (o := ⟨.immut dq, ⟨ptr, full.length⟩⟩) rfl hNw hWs rfl hk8_full ?_
    rw [loadVal_w64_singleImmut hk8_full]
    wp_erased_steps
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun _ => ?_) (fun hF => ?_)
    · exact strlen_tail_loop_v4 ptr dq s pad h0 hNw hPost (s.length - k) k (by omega)
    · have hCmp (x y : BitVec 64) :
          evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
            (CorePureOp.cmp (L2.cmpPredInvert CmpPred.eq) W.w64)
            [Val.int W.w64 x, Val.int W.w64 y] = Val.bool (x != y) := rfl
      have hmask_zero : mycroftZeroMask (word64OfBytesLE full k) = 0#64 := by
        rw [← alu_mycroft_eq]
        rw [envGet_zero, hCmp, Val.asBool_bool, bne_eq_false_iff_eq] at hF
        exact hF
      have hk8 : k + 8 ≤ s.length := step8_le_of_mycroft_zero hk hpad hmask_zero
      wp_erased_enter
      wp_erased_steps
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, List.map, envGet]
      rw [add_ofNat_add8]
      exact ih (k + 8) hk8 (by omega)

private theorem strlen_blk4_v4 (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hpad : 7 ≤ pad.length)
    (hNw : ptr.toNat + (s ++ [0#8] ++ pad).length ≤ 2 ^ 64) {F : SepProp}
    (hPost : (Shallow.interp (L := arm64V4Arch.logic)
        (memStateSingleImmut dq ptr (s ++ [0#8] ++ pad)) ∗ F) ⊢
        post [.int .w64 (BitVec.ofNat 64 s.length)])
    {k : Nat} (hk : k ≤ s.length) :
    (Shallow.interp (L := arm64V4Arch.logic)
        (memStateSingleImmut dq ptr (s ++ [0#8] ++ pad)) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg strlen_l2 ab post tailPost onExit 4
        [.int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 k)] := by
  wp_erased_enter
  wp_erased_steps
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  rw [mycroft_const_eq]
  exact strlen_word_loop_v4 ptr dq s pad h0 hpad hNw hPost (s.length + 1) k hk (by omega)

private theorem strlen_head_loop_v4 (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (h0 : 0#8 ∉ s) (hpad : 7 ≤ pad.length)
    (hNw : ptr.toNat + (s ++ [0#8] ++ pad).length ≤ 2 ^ 64) {F : SepProp}
    (hPost : (Shallow.interp (L := arm64V4Arch.logic)
        (memStateSingleImmut dq ptr (s ++ [0#8] ++ pad)) ∗ F) ⊢
        post [.int .w64 (BitVec.ofNat 64 s.length)]) :
    ∀ (rem k : Nat), k + rem = s.length →
      (Shallow.interp (L := arm64V4Arch.logic)
          (memStateSingleImmut dq ptr (s ++ [0#8] ++ pad)) ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg strlen_l2 ab post tailPost onExit 1
          [.int .w64 ptr, .int .w64 (ptr + BitVec.ofNat 64 k)] := by
  let full := s ++ [0#8] ++ pad
  let st := memStateSingleImmut dq ptr full
  have hWs : st.WellSized := memStateSingleImmut_wellSized dq ptr full
  intro rem
  induction rem with
  | zero =>
    intro k hrem
    have hk : k = s.length := by omega
    subst hk
    wp_erased_enter
    wp_erased_steps
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun _ => ?_) (fun _ => ?_)
    · exact strlen_blk4_v4 ptr dq s pad h0 hpad hNw hPost (Nat.le_refl _)
    · wp_erased_enter
      refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := s.length) (w := .w8)
        (o := ⟨.immut dq, ⟨ptr, full.length⟩⟩) rfl hNw hWs rfl (by simp [full]) ?_
      rw [show st.loadVal .w8 ⟨0, s.length, 1⟩ = .int .w8 0#8 by
        rw [loadVal_w8_singleImmut (by simp [full]), full_byte_at_end]]
      wp_erased_steps
      refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun _ => ?_) (fun hF => by cases hF)
      exact strlen_blk9_v4 ptr dq s pad hPost
  | succ rem' ih =>
    intro k hrem
    have hk_lt : k < s.length := by omega
    have hk_full : k < full.length := by simp [full]; omega
    wp_erased_enter
    wp_erased_steps
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun _ => ?_) (fun _ => ?_)
    · exact strlen_blk4_v4 ptr dq s pad h0 hpad hNw hPost (by omega)
    · wp_erased_enter
      refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := k) (w := .w8)
        (o := ⟨.immut dq, ⟨ptr, full.length⟩⟩) rfl hNw hWs rfl (by exact hk_full) ?_
      rw [loadVal_w8_singleImmut hk_full]
      wp_erased_steps
      refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun hT => ?_) (fun _ => ?_)
      · exfalso
        exact full_byte_ne_zero (pad := pad) h0 hk_lt (eq_zero_of_zext32_beq_zero hT)
      · wp_erased_enter
        wp_erased_steps
        refine wpTerm_br_erased (A := arm64V4Arch) ?_
        dsimp only [envGetList, List.map, envGet]
        rw [add_ofNat_add1]
        exact ih (k + 1) (by omega)

end V4Blocks

public section

/-- `strlenAtom` satisfies `strlenPaddedSpec ptr dq s pad`. -/
theorem strlen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strlenAtom.id) ctx
      (strlenPaddedSpec ptr dq s pad) := by
  refine abiCallOk_of_v4_noTpidr_noAllocas (cc := strlen_cc) (stackNeed := 0) (fn := strlen_l2)
    (v4Spec := strlenV4Spec ptr dq s pad) (envCtx := strlenEnvCtx)
    (by rw [strlen_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl)
    (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (strlen_lowerSound onExit pl ctx strlenEnvCtx hcode
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by cases hr))) ?_
  intro args ab
  dsimp only [strlenV4Spec]
  cases args with
  | nil => exact pure_elim False.elim
  | cons a0 rest =>
    cases a0 with
    | int w v =>
      cases w with
      | w64 =>
        cases rest with
        | cons _ _ => exact pure_elim False.elim
        | nil =>
          dsimp only [cstrPaddedPtsTo]
          refine pure_sepConj_elim_left fun hv => ?_
          subst v
          refine pure_sepConj_elim_left fun ⟨hptr_nz, h0, hpad, hbnd⟩ => ?_
          have hNw : ptr.toNat + (s ++ [0#8] ++ pad).length ≤ 2 ^ 64 := by
            simp only [List.length_append, List.length_singleton]; omega
          refine Entails.trans (Q := Shallow.interp (L := arm64V4Arch.logic)
              (memStateSingleImmut dq ptr (s ++ [0#8] ++ pad)) ∗ emp)
            (by rw [memStateSingleImmut_interp_eq]; sep_perm) ?_
          wp_erased_enter
          wp_erased_steps
          refine wpTerm_br_erased (A := arm64V4Arch) ?_
          dsimp only [envGetList, List.map, envGet]
          rw [show (0#64 ||| ptr) = ptr + BitVec.ofNat 64 0 by simp]
          refine strlen_head_loop_v4 ptr dq s pad h0 hpad hNw ?_ s.length 0 (Nat.zero_add _)
          dsimp only [cstrPaddedPtsTo]
          refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm :
            Shallow.interp (L := arm64V4Arch.logic)
              (memStateSingleImmut dq ptr (s ++ [0#8] ++ pad)) ∗ emp ⊢
              ptsTo ptr dq (s ++ [0#8] ++ pad)) ?_
          refine pure_sepConj_intro_left rfl ?_
          exact pure_sepConj_intro_left ⟨hptr_nz, h0, hpad, hbnd⟩ (Entails.refl _)
      | _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim

@[fn_spec "strlen"]
theorem strlen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "strlen" = pl.atomAddr strlenAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded strlenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strlenPaddedSpec ptr dq s pad) := by
  rw [hsym]
  exact strlen_atom_ok hcode ptr dq s pad

end -- public section

end VerifiedLibraries.MuslRust
