/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.ErrorV4

/-!
# `std::sys::io::error::unix` Proofs (`VerifiedLibraries.RustStd.Proofs.Io.Error`)

Verifies via ProofLib V4 (`Io.ErrorV4`):
1. `_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interrupted` (`is_interruptedAtom`):
   checks `w0 == 4` (`EINTR`).
2. `_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kind` (`decode_error_kindAtom`):
   maps any 32-bit `errno` (`w0`) to its `std::io::ErrorKind` discriminant (`Pure.decodeErrorKind`),
   in particular mapping `EINTR = 4` to `ErrorKind::Interrupted = 0x23`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.V4.Shallow
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Io.ErrorV4

/-! ## 1. `is_interrupted` -/

/-- Contract for `std::sys::io::error::unix::is_interrupted(errno : i32) -> bool`:
    returns `1#64` if `w0 == 4#32` (`EINTR`) and `0#64` otherwise. -/
@[expose] def isInterruptedSpec : AbiSpec where
  stackNeed := 0
  pre := fun _rb => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (if rb.x0.truncate 32 == Pure.EINTR then 1#64 else 0#64)⌝

#derive_abi_frames isInterruptedSpec

private theorem pure_entails_pure {φ ψ : Prop} (h : φ → ψ) : (⌜φ⌝ : SepProp) ⊢ ⌜ψ⌝ := by
  rw [← sepConj_emp ⌜φ⌝]
  exact pure_sepConj_elim_left fun hp => pure_intro (h hp)

/-- `rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom` satisfies `isInterruptedSpec`. -/
theorem is_interrupted_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom.id)
      (CodeAtomLoaded rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom pl)
      isInterruptedSpec := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        match args with
        | [.int .w64 _] => emp
        | _ => ⌜False⌝
      post := fun args rets =>
        match args with
        | [.int .w64 v0] =>
          ⌜rets = [.int .w64 (if v0.truncate 32 == Pure.EINTR then 1#64 else 0#64)]⌝
        | _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := by
    intro args
    dsimp only [v4Spec]
    match args with
    | [.int .w64 _] => infer_instance
    | [] | [_] | _ :: _ :: _ =>
      try infer_instance
      all_goals (split <;> infer_instance)
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := by
    intro args rets
    dsimp only [v4Spec]
    split <;> infer_instance
  have hLower := is_interrupted_lower_l2 onExit pl
    (CodeAtomLoaded rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom pl)
    envCtx (Entails.refl _)
  refine abiCallOk_of_v4_tpidr (v4Spec := v4Spec) (Nat.le_refl 0)
    (fun rb => by
      change emp ⊢ v4Spec.pre [.int .w64 rb.x0]
      exact Entails.refl _)
    (fun rb rb' => by
      change v4Spec.post [.int .w64 rb.x0] [.int .w64 rb'.x0] ⊢
        ⌜rb'.x0 = (if rb.x0.truncate 32 == Pure.EINTR then 1#64 else 0#64)⌝
      dsimp only [v4Spec]
      exact pure_entails_pure fun h => by
        simpa [Val.as64] using congrArg (fun l => (l.headD (.int .w64 0#64)).as64) h)
    hLower ?_
  intro tp args ab
  rcases args with _ | ⟨a, rest⟩
  · dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
  · rcases rest with _ | ⟨_, _⟩
    · rcases a with ⟨w, v⟩ | _ | _
      · rcases w with _ | _ | _ | _
        · dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
        · dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
        · dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
        · dsimp only [v4Spec, is_interrupted_l2, allocaRes, allocaResAux, wpFnTerm]
          rw [emp_sepConj]
          wp_erased_enter
          wp_erased_pure
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          refine wpTerm_ret_erased (A := arm64V4Arch) ?_
          refine Entails.trans ?_ (bupd_intro _)
          rw [emp_sepConj]
          refine pure_intro ?_
          dsimp only [envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          by_cases hv : v.truncate 32 = 4#32 <;> simp [Pure.EINTR, hv] <;> decide
      · dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
      · dsimp only [v4Spec]; exact pure_sepConj_elim_left False.elim
    · rcases a with ⟨_ | _ | _ | _, _⟩ | _ | _ <;>
        exact pure_sepConj_elim_left False.elim

@[fn_spec "_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interrupted"]
theorem is_interrupted_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interrupted" =
      pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom.id) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interrupted")
      (CodeAtomLoaded rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom pl)
      isInterruptedSpec := by
  rw [hsym]
  exact is_interrupted_atom_ok onExit pl

/-! ## 2. `decode_error_kind` -/

/-- Persistent code and `.rodata` jump-table context for `decode_error_kind`. -/
@[expose] def decodeErrorKindCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl ∗
  RODataAtomLoaded std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl

instance instSepPersistentDecodeErrorKindCtx (pl : LinkPlacement) :
    SepPersistent (decodeErrorKindCtx pl) := by
  unfold decodeErrorKindCtx
  infer_instance

/-- Contract for `std::sys::io::error::unix::decode_error_kind(errno : i32) -> io::ErrorKind`:
    returns `(Pure.decodeErrorKind (rb.x0.truncate 32)).zeroExtend 64` in `x0`
    (in particular `0x23#64` = `Interrupted` when `w0 = 4#32` = `EINTR`). -/
@[expose] def decodeErrorKindSpec : AbiSpec where
  stackNeed := 0
  pre := fun _rb => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = (Pure.decodeErrorKind (rb.x0.truncate 32)).zeroExtend 64⌝

#derive_abi_frames decodeErrorKindSpec

private theorem decodeErrorKind_rodata_bytes :
    std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.bytes =
      Pure.decodeErrorKindTable := by
  decide

private theorem drop_take1_table_fin (i : Fin 122) :
    (Pure.decodeErrorKindTable.drop i.val).take 1 =
      [Pure.decodeErrorKindTable.getD i.val 0#8] := by
  revert i; decide

private theorem intro_rodata_byte (pl : LinkPlacement) {idx : Nat} (hidx : idx < 122) :
    RODataAtomLoaded std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl ⊢
      RODataAtomLoaded std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl ∗
        ptsTo
          (pl.atomAddr std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtomId +
            BitVec.ofNat 64 idx)
          .discarded [Pure.decodeErrorKindTable.getD idx 0#8] := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) ?_
  refine sepConj_mono_right _ ?_
  have hsub : idx + 1 ≤ std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.size := by
    change idx + 1 ≤ 122; omega
  have hlen :
      std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.bytes.length =
        std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.size := by
    rw [decodeErrorKind_rodata_bytes]
    rfl
  have hread := roDataAtomLoaded_extract_slice
    (atom := std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom)
    (pl := pl) (off := idx) (len := 1) hsub (hlen := hlen)
  rw [decodeErrorKind_rodata_bytes, drop_take1_table_fin ⟨idx, hidx⟩] at hread
  exact hread

private theorem zeroExtend32_eq_ofNat (v : BitVec 32) :
    v.zeroExtend 64 = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

private def dkSwitchArms : List (BlockId × List VarId) :=
  match decode_error_kind_l2.blocks[1]? with
  | some blk =>
    match blk.term with
    | .switch _ arms _ => arms
    | _ => []
  | none => []

private theorem dk_arm1_ok :
    dkSwitchArms[1]? = some (3, [12]) ∧
    decode_error_kind_l2.blocks[3]? = some { params := [.int .w64], ops := [], term := .ret [0] } ∧
    (Pure.decodeErrorKindFromSlot 1#8).zeroExtend 64 = 0x22#64 :=
  ⟨rfl, rfl, rfl⟩

private theorem dk_even_arm_ok (k : Fin 37) :
    let b := BitVec.ofNat 8 (2 * k.val)
    let retVal := (Pure.decodeErrorKindFromSlot b).zeroExtend 64
    dkSwitchArms[2 * k.val]? = some (2 + 2 * k.val, []) ∧
    decode_error_kind_l2.blocks[2 + 2 * k.val]? = some {
      params := [],
      ops := [.pure (.const .w64 retVal) []],
      term := .br (3 + 2 * k.val) [0] } ∧
    decode_error_kind_l2.blocks[3 + 2 * k.val]? = some {
      params := [.int .w64],
      ops := [],
      term := .ret [0] } := by
  have hk :
      k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 ∨
      k.val = 7 ∨ k.val = 8 ∨ k.val = 9 ∨ k.val = 10 ∨ k.val = 11 ∨ k.val = 12 ∨ k.val = 13 ∨
      k.val = 14 ∨ k.val = 15 ∨ k.val = 16 ∨ k.val = 17 ∨ k.val = 18 ∨ k.val = 19 ∨ k.val = 20 ∨
      k.val = 21 ∨ k.val = 22 ∨ k.val = 23 ∨ k.val = 24 ∨ k.val = 25 ∨ k.val = 26 ∨ k.val = 27 ∨
      k.val = 28 ∨ k.val = 29 ∨ k.val = 30 ∨ k.val = 31 ∨ k.val = 32 ∨ k.val = 33 ∨ k.val = 34 ∨
      k.val = 35 ∨ k.val = 36 := by have := k.isLt; omega
  rcases hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (simp only [h]; exact ⟨rfl, rfl, rfl⟩)

private theorem dk_arm74_ok :
    dkSwitchArms[74]? = some (76, []) ∧
    (Pure.decodeErrorKindFromSlot (BitVec.ofNat 8 74)).zeroExtend 64 =
      Pure.ERROR_KIND_UNCATEGORIZED.zeroExtend 64 :=
  ⟨rfl, rfl⟩

private theorem dk_out_of_range_blk :
    decode_error_kind_l2.blocks[76]? = some {
      params := [],
      ops := [.pure (.const .w64 (Pure.ERROR_KIND_UNCATEGORIZED.zeroExtend 64)) []],
      term := .ret [0] } :=
  rfl

private theorem dk_wp_body (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (envCtx : Arm64EnvCtx) (tp : BitVec 64) (ab : AllocaId → BitVec 64) (v0 : BitVec 64)
    (hSym0 : envCtx.symAddr 0 =
      pl.atomAddr std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtomId) :
    (if (v0.truncate 32 - 1#32).toNat < 122 then
       ptsTo
         (pl.atomAddr std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtomId +
           BitVec.ofNat 64 (v0.truncate 32 - 1#32).toNat)
         .discarded
         [Pure.decodeErrorKindTable.getD (v0.truncate 32 - 1#32).toNat 0#8]
     else emp) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } decode_error_kind_l2 ab
        (fun rets => |==> (allocaRes decode_error_kind_l2.allocas ab ∗
          ⌜rets = [.int .w64 ((Pure.decodeErrorKind (v0.truncate 32)).zeroExtend 64)]⌝))
        (fun rets => |==> (allocaRes decode_error_kind_l2.allocas ab ∗
          ⌜rets = [.int .w64 ((Pure.decodeErrorKind (v0.truncate 32)).zeroExtend 64)]⌝))
        (fun out _ => onExit out) [.int .w64 v0] := by
  dsimp only [wpFnTerm]
  wp_erased_enter
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
  dsimp only [Val.asBool, envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  by_cases hlt : (v0.truncate 32 - 1#32).toNat < 122
  · have hnotgt : BitVec.ult 0x79#32 (v0.truncate 32 - 1#32) = false := by
      rw [BitVec.ult, decide_eq_false_iff_not]; change ¬ (121 < (v0.truncate 32 - 1#32).toNat); omega
    have hle : (v0.truncate 32 - 1#32).toNat ≤ 121 := by omega
    simp only [hlt, hnotgt, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter
    wp_erased_pure
    let roAddr : BitVec 64 :=
      pl.atomAddr std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtomId +
        BitVec.ofNat 64 (v0.truncate 32 - 1#32).toNat
    let roByte : BitVec 8 := Pure.decodeErrorKindTable.getD (v0.truncate 32 - 1#32).toNat 0#8
    let stRo : MemState := memStateSingleImmut .discarded roAddr [roByte]
    have hNw : (Extent.mk roAddr 1).NoWrap := by
      change roAddr.toNat + 1 ≤ 2 ^ 64; have := roAddr.isLt; omega
    have hPreEq : ptsTo roAddr .discarded [roByte] =
        Shallow.interp (L := arm64V4Arch.logic) stRo ∗ emp := by
      rw [memStateSingleImmut_interp_eq, sepConj_emp]
    refine Entails.trans (Entails.of_eq hPreEq)
      (wpOps_cons_load_shallow_off_erased (st := stRo) (oid := 0)
        (o := ⟨.immut .discarded, ⟨roAddr, 1⟩⟩) (off := 0)
        rfl hNw (memStateSingleImmut_wellSized .discarded roAddr [roByte]) ?_ (by change 0 + 1 ≤ 1; omega) ?_)
    · dsimp only [Val.as64, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, roAddr]
      change envCtx.symAddr 0 + (v0.truncate 32 - 1#32).zeroExtend 64 = _
      rw [hSym0, BitVec.add_zero, zeroExtend32_eq_ofNat]
    have hLoadVal : stRo.loadVal .w8 ⟨0, 0, 1⟩ = .int .w8 roByte :=
      loadVal_w8_eq (st := stRo) (s := ⟨0, 0, 1⟩) (b := roByte) rfl
    rw [hLoadVal]
    wp_erased_pure
    refine wpOps_assert_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hkind_eq :
        Pure.decodeErrorKind (v0.truncate 32) =
          Pure.decodeErrorKindFromSlot roByte := by
      dsimp only [Pure.decodeErrorKind, roByte]
      simp only [hle, ↓reduceIte]
    have hslot_val := Pure.decodeErrorKindTable_slot_valid hlt
    change roByte = 1#8 ∨ ∃ k : Fin 38, roByte = BitVec.ofNat 8 (2 * k.val) at hslot_val
    generalize hslot_def : roByte = slot at hkind_eq hslot_val ⊢
    rcases hslot_val with hb1 | ⟨k, hbk⟩
    · obtain ⟨hArm1, hBlk3, hVal1⟩ := dk_arm1_ok
      refine wpTerm_switch_arm_erased (A := arm64V4Arch) (tgt := 3) (armArgs := [12]) ?_ ?_
      · dsimp only [stepPurePrefix, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt,
          Val.asNat, envGetList, envGet, List.map, List.reverse, List.reverseAux, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        rw [hb1]
        exact hArm1
      · dsimp only [stepPurePrefix, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt,
          envGetList, envGet, List.map, List.reverse, List.reverseAux, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        refine wpBlockTerm_enter_erased (A := arm64V4Arch) hBlk3 ?_
        refine wpOps_nil_erased (A := arm64V4Arch) ?_
        refine wpTerm_ret_erased (A := arm64V4Arch) ?_
        refine Entails.trans ?_ (bupd_intro _)
        dsimp only [decode_error_kind_l2, allocaRes, allocaResAux, envGetList, envGet, List.map,
          List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero, Option.getD_some]
        rw [hkind_eq, hb1, hVal1]
        exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (pure_intro rfl) (Entails.of_eq (emp_sepConj _).symm))
    · by_cases hk37 : k.val < 37
      · obtain ⟨hArmK, hBlkEven, hBlkOdd⟩ := dk_even_arm_ok ⟨k.val, hk37⟩
        have hk2lt : 2 * k.val < 256 := by omega
        have hScrut : (BitVec.zeroExtend 64 (BitVec.ofNat 8 (2 * k.val))).toNat = 2 * k.val := by
          simp [Nat.mod_eq_of_lt hk2lt, Nat.mod_eq_of_lt (show 2 * k.val < 2 ^ 64 by omega)]
        refine wpTerm_switch_arm_erased (A := arm64V4Arch) (tgt := 2 + 2 * k.val) (armArgs := []) ?_ ?_
        · dsimp only [stepPurePrefix, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt,
            Val.asNat, envGetList, envGet, List.map, List.reverse, List.reverseAux, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          rw [hbk]
          change dkSwitchArms[(BitVec.zeroExtend 64 (BitVec.ofNat 8 (2 * k.val))).toNat]? = _
          rw [hScrut]
          exact hArmK
        · dsimp only [envGetList, List.map]
          refine wpBlockTerm_enter_erased (A := arm64V4Arch) hBlkEven ?_
          refine wpOps_pure_erased_step_val (A := arm64V4Arch) rfl ?_
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          refine wpTerm_br_erased (A := arm64V4Arch) ?_
          dsimp only [evalCorePureOp, envGetList, envGet, List.map, List.reverse, List.reverseAux,
            List.getD, List.getElem?_cons_zero, Option.getD_some]
          refine wpBlockTerm_enter_erased (A := arm64V4Arch) hBlkOdd ?_
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          refine wpTerm_ret_erased (A := arm64V4Arch) ?_
          refine Entails.trans ?_ (bupd_intro _)
          dsimp only [decode_error_kind_l2, allocaRes, allocaResAux, envGetList, envGet, List.map,
            List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hkind_eq, hbk]
          exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (pure_intro rfl) (Entails.of_eq (emp_sepConj _).symm))
      · have hk_eq : k.val = 37 := by have := k.isLt; omega
        obtain ⟨hArm74, hVal74⟩ := dk_arm74_ok
        refine wpTerm_switch_arm_erased (A := arm64V4Arch) (tgt := 76) (armArgs := []) ?_ ?_
        · dsimp only [stepPurePrefix, evalCorePureOp, evalCmpPred, evalBinOp, argAt, Val.asInt,
            Val.asNat, envGetList, envGet, List.map, List.reverse, List.reverseAux, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          rw [hbk, hk_eq]
          exact hArm74
        · dsimp only [envGetList, List.map]
          refine wpBlockTerm_enter_erased (A := arm64V4Arch) dk_out_of_range_blk ?_
          refine wpOps_pure_erased_step_val (A := arm64V4Arch) rfl ?_
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          refine wpTerm_ret_erased (A := arm64V4Arch) ?_
          refine Entails.trans ?_ (bupd_intro _)
          dsimp only [decode_error_kind_l2, allocaRes, allocaResAux, evalCorePureOp, envGetList,
            envGet, List.map, List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero,
            Option.getD_some]
          rw [hkind_eq, hbk, hk_eq, hVal74]
          exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (pure_intro rfl) (Entails.of_eq (emp_sepConj _).symm))
  · have hgt : BitVec.ult 0x79#32 (v0.truncate 32 - 1#32) = true := by
      rw [BitVec.ult, decide_eq_true_eq]; change 121 < (v0.truncate 32 - 1#32).toNat; omega
    have hnle : ¬ ((v0.truncate 32 - 1#32).toNat ≤ 121) := by omega
    have hkind_out : Pure.decodeErrorKind (v0.truncate 32) = Pure.ERROR_KIND_UNCATEGORIZED := by
      dsimp only [Pure.decodeErrorKind]
      simp only [hnle, ↓reduceIte]
    simp only [hlt, hgt, ↓reduceIte]
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) dk_out_of_range_blk ?_
    refine wpOps_pure_erased_step_val (A := arm64V4Arch) rfl ?_
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_ret_erased (A := arm64V4Arch) ?_
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [decode_error_kind_l2, allocaRes, allocaResAux, evalCorePureOp, envGetList, envGet,
      List.map, List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero,
      Option.getD_some]
    rw [emp_sepConj, hkind_out]
    exact pure_intro rfl

/-- `rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom` satisfies `decodeErrorKindSpec`. -/
theorem decode_error_kind_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.id)
      (decodeErrorKindCtx pl)
      decodeErrorKindSpec := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s == 0 then pl.atomAddr std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtomId
        else pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.id
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let dkV4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        match args with
        | [.int .w64 v0] =>
          if (v0.truncate 32 - 1#32).toNat < 122 then
            ptsTo
              (pl.atomAddr std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtomId +
                BitVec.ofNat 64 (v0.truncate 32 - 1#32).toNat)
              .discarded
              [Pure.decodeErrorKindTable.getD (v0.truncate 32 - 1#32).toNat 0#8]
          else emp
        | _ => ⌜False⌝
      post := fun args rets =>
        match args with
        | [.int .w64 v0] =>
          ⌜rets = [.int .w64 ((Pure.decodeErrorKind (v0.truncate 32)).zeroExtend 64)]⌝
        | _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (dkV4Spec.pre args) := by
    intro args
    dsimp only [dkV4Spec]
    split
    · split <;> infer_instance
    · infer_instance
  haveI : ∀ args rets, SepNoTpidr (dkV4Spec.post args rets) := by
    intro args rets
    dsimp only [dkV4Spec]
    split <;> infer_instance
  have hLower := decode_error_kind_lower_l2 onExit pl (decodeErrorKindCtx pl) envCtx
    (sepConj_elim_left _ _) rfl rfl
  have hV4 : AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.id)
      (decodeErrorKindCtx pl) (V4CallSpec.toAbiSpec cc1_1 0 dkV4Spec) := by
    refine abiCallOk_of_abiLowerSoundTermTpidr hLower ?_
    intro tp args ab
    rcases args with _ | ⟨a, rest⟩
    · dsimp only [dkV4Spec]; exact pure_sepConj_elim_left False.elim
    · rcases rest with _ | ⟨_, _⟩
      · rcases a with ⟨w, v0⟩ | _ | _
        · rcases w with _ | _ | _ | _
          · dsimp only [dkV4Spec]; exact pure_sepConj_elim_left False.elim
          · dsimp only [dkV4Spec]; exact pure_sepConj_elim_left False.elim
          · dsimp only [dkV4Spec]; exact pure_sepConj_elim_left False.elim
          · dsimp only [dkV4Spec, decode_error_kind_l2, allocaRes, allocaResAux]
            rw [sepConj_emp]
            exact dk_wp_body onExit pl envCtx tp ab v0 rfl
        · dsimp only [dkV4Spec]; exact pure_sepConj_elim_left False.elim
        · dsimp only [dkV4Spec]; exact pure_sepConj_elim_left False.elim
      · rcases a with ⟨_ | _ | _ | _, _⟩ | _ | _ <;>
          exact pure_sepConj_elim_left False.elim
  rw [AbiCallOk.def_iff] at hV4 ⊢
  intro rb cap hsp hcap
  specialize hV4 rb cap hsp hcap
  refine Reaches.conseq ?_ ?_ hV4
  · change (decodeErrorKindCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ emp) ⊢
      (decodeErrorKindCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ dkV4Spec.pre [.int .w64 rb.x0])
    dsimp only [dkV4Spec]
    by_cases hlt : (rb.x0.truncate 32 - 1#32).toNat < 122
    · simp only [hlt, ↓reduceIte]
      have hro : decodeErrorKindCtx pl ⊢
          decodeErrorKindCtx pl ∗
            ptsTo
              (pl.atomAddr std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtomId +
                BitVec.ofNat 64 (rb.x0.truncate 32 - 1#32).toNat)
              .discarded
              [Pure.decodeErrorKindTable.getD (rb.x0.truncate 32 - 1#32).toNat 0#8] := by
        dsimp only [decodeErrorKindCtx]
        refine Entails.trans (sepConj_mono_right _ (intro_rodata_byte pl hlt)) ?_
        sep_perm
      refine Entails.trans (sepConj_mono_left _ hro) ?_
      rw [sepConj_emp]
      sep_perm
    · simp only [hlt, ↓reduceIte]
      exact Entails.refl _
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    change dkV4Spec.post [.int .w64 rb.x0] [.int .w64 rb'.x0] ⊢
      ⌜rb'.x0 = (Pure.decodeErrorKind (rb.x0.truncate 32)).zeroExtend 64⌝
    dsimp only [dkV4Spec]
    exact pure_entails_pure fun h => by
      simpa [Val.as64] using congrArg (fun l => (l.headD (.int .w64 0#64)).as64) h

@[fn_spec "_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kind"]
theorem decode_error_kind_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kind" =
      pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.id) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kind")
      (decodeErrorKindCtx pl)
      decodeErrorKindSpec := by
  rw [hsym]
  exact decode_error_kind_atom_ok onExit pl

end VerifiedLibraries.RustStd
end
