/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.GetauxvalDecomp

/-!
# MuslRust `getauxval` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Getauxval`)

Verifies `getauxvalAtom` (`100` B, `32`-byte stack frame) against
`getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs` via ProofLib V4
(`NoTpidr` + `Shallow` 3-origin `MemState` + `regionLiftTerm_loop_erased`):
- Rejects `AT_SECURE = 23` branch via `rb.x0 ≠ 23#64`.
- Loads `auxvPtr` from origin `0` (`[__libc + 8]`).
- Scans `(tag, val)` pairs directly over origin `1` (`encodeAuxvPairs pairs`) without splitting:
  - Returns `val` on first matching `tag` (all 3 origins untouched).
  - Calls `___errno_location` and writes `ENOENT = 2#32` into origin `2` (`ErrnoOwn`),
    returning `0#64`, upon hitting the `(0, 0)` terminator.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.Shallow
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.GetauxvalDecomp

private theorem encodeAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64)) :
    (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => simp [encodeAuxvPairs]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [encodeAuxvPairs, List.length_append, length_leBytes64, List.length_cons, ih]
    omega

private theorem encodeAuxvPairs_drop_16 (pairs : List (BitVec 64 × BitVec 64)) (i : Nat)
    (hi : i ≤ pairs.length) :
    (encodeAuxvPairs pairs).drop (16 * i) = encodeAuxvPairs (pairs.drop i) := by
  induction pairs generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    cases i with
    | zero => simp
    | succ j =>
      have hj : j ≤ rest.length := by simpa using hi
      have hlen : (leBytes64 k ++ leBytes64 v).length = 16 := by simp
      have h16 : 16 * (j + 1) = 16 + 16 * j := by omega
      change ((leBytes64 k ++ leBytes64 v) ++ encodeAuxvPairs rest).drop (16 * (j + 1)) =
        encodeAuxvPairs (rest.drop j)
      rw [h16, List.drop_append, List.drop_eq_nil_of_le (by rw [hlen]; omega),
        List.nil_append, hlen, Nat.add_sub_cancel_left]
      exact ih j hj

private theorem encodeAuxvPairs_slice_tag (pairs : List (BitVec 64 × BitVec 64)) (i : Nat)
    (hi : i < pairs.length) :
    ((encodeAuxvPairs pairs).drop (16 * i)).take 8 = leBytes64 (pairs[i]'hi).1 := by
  rw [encodeAuxvPairs_drop_16 pairs i (Nat.le_of_lt hi), List.drop_eq_getElem_cons hi]
  rcases hEq : pairs[i] with ⟨k, v⟩
  change ((leBytes64 k ++ leBytes64 v) ++ encodeAuxvPairs (pairs.drop (i + 1))).take 8 = leBytes64 k
  rw [List.append_assoc]
  exact List.take_left' (AtomSep.Pure.leBytes64_length k)

private theorem encodeAuxvPairs_slice_val (pairs : List (BitVec 64 × BitVec 64)) (i : Nat)
    (hi : i < pairs.length) :
    ((encodeAuxvPairs pairs).drop (16 * i + 8)).take 8 = leBytes64 (pairs[i]'hi).2 := by
  rw [← List.drop_drop,
    encodeAuxvPairs_drop_16 pairs i (Nat.le_of_lt hi), List.drop_eq_getElem_cons hi]
  rcases hEq : pairs[i] with ⟨k, v⟩
  change (((leBytes64 k ++ leBytes64 v) ++ encodeAuxvPairs (pairs.drop (i + 1))).drop 8).take 8 =
    leBytes64 v
  rw [List.append_assoc, List.drop_append_of_le_length (by simp),
    List.drop_eq_nil_of_le (by simp), List.nil_append]
  exact List.take_left' (AtomSep.Pure.leBytes64_length v)

private theorem encodeAuxvPairs_slice_end (pairs : List (BitVec 64 × BitVec 64)) :
    ((encodeAuxvPairs pairs).drop (16 * pairs.length)).take 8 = leBytes64 0#64 := by
  rw [encodeAuxvPairs_drop_16 pairs pairs.length (Nat.le_refl _), List.drop_length]
  change (leBytes64 0#64 ++ leBytes64 0#64).take 8 = leBytes64 0#64
  exact List.take_left' (AtomSep.Pure.leBytes64_length 0#64)

private theorem lookupAuxvFirst_drop_step (pairs : List (BitVec 64 × BitVec 64)) (i : Nat)
    (hi : i < pairs.length) (tag : BitVec 64) :
    lookupAuxvFirst (pairs.drop i) tag =
      if (pairs[i]'hi).1 == tag then (pairs[i]'hi).2 else lookupAuxvFirst (pairs.drop (i + 1)) tag := by
  rw [List.drop_eq_getElem_cons hi]
  rfl

private theorem lookupAuxvFirst_drop_end (pairs : List (BitVec 64 × BitVec 64)) (tag : BitVec 64) :
    lookupAuxvFirst (pairs.drop pairs.length) tag = 0#64 := by
  rw [List.drop_length]
  rfl

private theorem errnoOwn_intro (tp : BitVec 64) (val : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full val) ⊢ ErrnoOwn := by
  unfold ErrnoOwn
  exact Entails.trans
    (sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) val)
    (sepExists_intro (fun tp' => ∃ₛ v, tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full v) tp)

private theorem page_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a :=
  AtomSep.Pure.pageOf_add_lo12Of a

private def errnoCallV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre := fun _ => tpidrOwn .discarded tp
  post := fun _ rets => tpidrOwn .discarded tp ∗ ⌜rets = [.int .w64 (tp - 0xa4#64)]⌝

private def getauxvalEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s => if s = 0 then pl.symAddr "__libc" else 0#64
  calls := fun sym ccId spec =>
    sym = 1 ∧ ccId = 1 ∧ ∃ tp : BitVec 64, spec = errnoCallV4Spec tp
  callsInd := fun _ _ _ => False

private def getauxvalV4Spec (pl : LinkPlacement) (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 tag] =>
      ⌜tag ≠ 23#64 ∧ tag ≠ 0#64 ∧ (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
        auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
      ErrnoOwn
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 tag] =>
      ⌜rets = [.int .w64 (lookupAuxvFirst pairs tag)]⌝ ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
      ErrnoOwn
    | _ => ⌜False⌝

/-- 3-origin shallow memory state for `getauxval`:
    - Origin `0`: `[__libc + 8]` (`dqLibc`, `8` B holding `auxvPtr`)
    - Origin `1`: `auxvPtr` (`dqAuxv`, `(pairs.length + 1) * 16` B holding `encodeAuxvPairs pairs`)
    - Origin `2`: `tp - 0xa4` (`.mut`, `4` B holding `errnoVal`) -/
private def getauxvalMem (pl : LinkPlacement) (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (tp : BitVec 64) (errnoVal : BitVec 32) : MemState :=
  memState3
    ⟨.immut dqLibc, ⟨pl.symAddr "__libc" + 8#64, 8⟩⟩ (leBytes64 auxvPtr)
    ⟨.immut dqAuxv, ⟨auxvPtr, (encodeAuxvPairs pairs).length⟩⟩ (encodeAuxvPairs pairs)
    ⟨.mut, ⟨tp - 0xa4#64, 4⟩⟩ (leBytes32 errnoVal)

private theorem getauxvalMem_wellSized (pl : LinkPlacement) (auxvPtr : BitVec 64)
    (dqLibc dqAuxv : Dfrac) (pairs : List (BitVec 64 × BitVec 64))
    (tp : BitVec 64) (errnoVal : BitVec 32) :
    (getauxvalMem pl auxvPtr dqLibc dqAuxv pairs tp errnoVal).WellSized := by
  refine memStateOfEntries_wellSized _ fun i o bs h => ?_
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact AtomSep.Pure.leBytes64_length auxvPtr
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | 2 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact AtomSep.Pure.leBytes32_length errnoVal
  | _ + 3 =>
    simp only [List.getElem?_cons_succ, List.getElem?_nil] at h
    cases h

private theorem getauxvalMem_interp (pl : LinkPlacement) (auxvPtr : BitVec 64)
    (dqLibc dqAuxv : Dfrac) (pairs : List (BitVec 64 × BitVec 64))
    (tp : BitVec 64) (errnoVal : BitVec 32) :
    Shallow.interp (L := arm64V4Arch.logic) (getauxvalMem pl auxvPtr dqLibc dqAuxv pairs tp errnoVal) =
      (ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
        ptsToU32 (tp - 0xa4#64) .full errnoVal) := by
  change (ptsTo (pl.symAddr "__libc" + 8#64) dqLibc (leBytes64 auxvPtr) ∗
    (ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
      (ptsTo (tp - 0xa4#64) .full (leBytes32 errnoVal) ∗ emp))) = _
  rw [sepConj_emp]
  rfl

private theorem getauxvalMem_storeErrno_eq (pl : LinkPlacement) (auxvPtr : BitVec 64)
    (dqLibc dqAuxv : Dfrac) (pairs : List (BitVec 64 × BitVec 64))
    (tp : BitVec 64) (errnoVal newVal : BitVec 32) :
    Shallow.interp (L := arm64V4Arch.logic)
      ((getauxvalMem pl auxvPtr dqLibc dqAuxv pairs tp errnoVal).storeVal .w32 ⟨2, 0, 4⟩
        (.int .w32 newVal)) =
      (ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
        ptsToU32 (tp - 0xa4#64) .full newVal) := by
  have hLen : (leBytes32 errnoVal).length = 4 := AtomSep.Pure.leBytes32_length errnoVal
  have h0 :
      ((getauxvalMem pl auxvPtr dqLibc dqAuxv pairs tp errnoVal).storeVal .w32 ⟨2, 0, 4⟩
        (.int .w32 newVal)).bytes 0 = leBytes64 auxvPtr := rfl
  have h1 :
      ((getauxvalMem pl auxvPtr dqLibc dqAuxv pairs tp errnoVal).storeVal .w32 ⟨2, 0, 4⟩
        (.int .w32 newVal)).bytes 1 = encodeAuxvPairs pairs := rfl
  have h2 :
      ((getauxvalMem pl auxvPtr dqLibc dqAuxv pairs tp errnoVal).storeVal .w32 ⟨2, 0, 4⟩
        (.int .w32 newVal)).bytes 2 = leBytes32 newVal := by
    simp only [MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, spliceBytes,
      getauxvalMem, memState3, memStateOfEntries, beq_self_eq_true, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Val.encodeLE, Val.asInt,
      List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (by rw [hLen]; exact Nat.le_refl 4), List.append_nil]
    rfl
  change (ptsTo (pl.symAddr "__libc" + 8#64) dqLibc _ ∗
    (ptsTo auxvPtr dqAuxv _ ∗ (ptsTo (tp - 0xa4#64) .full _ ∗ emp))) = _
  rw [h0, h1, h2, sepConj_emp]
  rfl

private theorem wp_getauxval_ret (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rv : BitVec 64) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp) (P : SepProp)
    (hRet : P ⊢ post [.int .w64 rv]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased (getauxvalEnvCtx pl) { tlsBase := 0#64 } getauxval_l2 ab
          post tailPost (fun out _ => onExit out) 8 [.int .w64 rv] := by
  wp_erased_enter_l2
  wp_erased_steps
  simpa [BitVec.zero_or] using hRet

private theorem wp_getauxval_region (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac) (pairs : List (BitVec 64 × BitVec 64))
    (tag tp' : BitVec 64) (errnoVal : BitVec 32) (ab : AllocaId → BitVec 64)
    (hne23 : tag ≠ 23#64) (hnz : ∀ p ∈ pairs, p.1 ≠ 0#64)
    (hNwLibc : (pl.symAddr "__libc" + 8#64).toNat + 8 ≤ 2 ^ 64)
    (hbnd : auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64)
    (hNwErrno : (tp' - 0xa4#64).toNat + 4 ≤ 2 ^ 64) :
    let w0 : WorldState SepProp :=
      { mem := getauxvalMem pl auxvPtr dqLibc dqAuxv pairs tp' errnoVal
        user := tpidrOwn .discarded tp' }
    RegionLiftTerm arm64V4Arch .erased (getauxvalEnvCtx pl) { tlsBase := 0#64 } getauxval_l2 ab
      ((getauxvalV4Spec pl auxvPtr dqLibc dqAuxv pairs).post [.int .w64 tag])
      ((getauxvalV4Spec pl auxvPtr dqLibc dqAuxv pairs).post [.int .w64 tag])
      (fun out _ => onExit out)
      shallowStateOfSep
      { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8], exits := [] }
      (fun entryArgs w => entryArgs = [.int .w64 tag] ∧ w = w0)
      (fun _ _ _ => False) := by
  intro w0
  have hWs0 : w0.mem.WellSized :=
    getauxvalMem_wellSized pl auxvPtr dqLibc dqAuxv pairs tp' errnoVal
  have hLenAuxv : (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 :=
    encodeAuxvPairs_length pairs
  have hNwAuxv : (Extent.mk auxvPtr (encodeAuxvPairs pairs).length).NoWrap := by
    rw [Extent.NoWrap, hLenAuxv]; exact hbnd
  have hLoopBlk :
      getauxval_l2.blocks[2]? = some (getauxval_l2.blocks[2]'(by decide)) := rfl
  let loopInv : List Val → WorldState SepProp → Prop := fun bArgs w =>
    w = w0 ∧ ∃ idx : Nat, idx ≤ pairs.length ∧
      bArgs = [.int .w64 tag, .int .w64 (auxvPtr + BitVec.ofNat 64 (16 * idx))] ∧
      lookupAuxvFirst pairs tag = lookupAuxvFirst (pairs.drop idx) tag
  let loopMeas : List Val → WorldState SepProp → Nat := fun bArgs _ =>
    match bArgs with
    | [_, .int .w64 cur] => pairs.length - ((cur - auxvPtr).toNat / 16)
    | _ => 0
  have hLoop : RegionLiftTerm arm64V4Arch .erased (getauxvalEnvCtx pl) { tlsBase := 0#64 }
      getauxval_l2 ab
      ((getauxvalV4Spec pl auxvPtr dqLibc dqAuxv pairs).post [.int .w64 tag])
      ((getauxvalV4Spec pl auxvPtr dqLibc dqAuxv pairs).post [.int .w64 tag])
      (fun out _ => onExit out)
      shallowStateOfSep
      { entry := 2, bodyBlocks := [2, 3, 4, 5, 6, 7, 8], exits := [] }
      loopInv (fun _ _ _ => False) := by
    refine regionLiftTerm_loop_erased (rv := { entry := 2, bodyBlocks := [2, 3, 4, 5, 6, 7, 8], exits := [] })
      loopInv loopMeas (fun _ _ _ => False) rfl fun m bArgs w F hInv hMeas hExit => ?_
    rcases hInv with ⟨rfl, idx, hIdxLe, rfl, hLookEq⟩
    have hMeasEq : pairs.length - idx = m := by
      dsimp only [loopMeas] at hMeas
      have hSub : ((auxvPtr + BitVec.ofNat 64 (16 * idx)) - auxvPtr).toNat = 16 * idx := by
        have hEq : (auxvPtr + BitVec.ofNat 64 (16 * idx)) - auxvPtr = BitVec.ofNat 64 (16 * idx) := by
          bv_omega
        rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hSub, Nat.mul_div_right idx (by decide)] at hMeas
      exact hMeas
    by_cases hEnd : idx = pairs.length
    · subst hEnd
      have hLoadEnd : w0.mem.loadVal .w64 ⟨1, 16 * pairs.length, 8⟩ = .int .w64 0#64 := by
        change Val.decodeLE .w64 (((encodeAuxvPairs pairs).drop (16 * pairs.length)).take 8) = _
        rw [encodeAuxvPairs_slice_end, val_decodeLE_w64]
      refine wpOps_cons_load_world_off_erased
        (oid := 1) (o := ⟨.immut dqAuxv, ⟨auxvPtr, (encodeAuxvPairs pairs).length⟩⟩)
        (off := 16 * pairs.length)
        rfl hNwAuxv hWs0 rfl (by dsimp only [MemW.bytes]; rw [hLenAuxv]; omega) ?_
      rw [hLoadEnd]
      wp_erased_steps
      wp_erased_split hZero
      · -- Block 7: call `___errno_location`, store `2#32`, branch to Block 8 returning `0#64`
        wp_erased_enter_l2
        refine wpOps_cons_call_world_sep_erased (spec := errnoCallV4Spec tp')
          (F' := Shallow.interp (L := arm64V4Arch.logic) w0.mem ∗ F)
          ⟨rfl, rfl, tp', rfl⟩
          (by
            rw [shallow_interpWorld_sep]
            dsimp only [w0, errnoCallV4Spec]
            sep_perm)
          fun rets => ?_
        dsimp only [errnoCallV4Spec]
        refine Entails.trans (Q := ⌜rets = [.int .w64 (tp' - 0xa4#64)]⌝ ∗
            (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ F))
          (by rw [shallow_interpWorld_sep]; dsimp only [w0]; sep_perm) ?_
        refine pure_sepConj_elim_left fun hrets => ?_
        subst hrets
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        wp_erased_pure
        refine wpOps_cons_store_world_off_erased
          (oid := 2) (o := ⟨.mut, ⟨tp' - 0xa4#64, 4⟩⟩) (off := 0)
          rfl rfl (by simpa [Extent.NoWrap] using hNwErrno) hWs0
          (by simp [envGet, Val.as64, BitVec.add_zero])
          (by dsimp only [MemW.bytes]; omega) ?_
        wp_erased_term
        refine wp_getauxval_ret onExit pl 0#64 ab _ _ _ ?_
        dsimp only [getauxvalV4Spec, Shallow.interpWorld, shallowStateOfSep, WorldState.withMem, w0]
        rw [hLookEq, lookupAuxvFirst_drop_end]
        change ((Shallow.interp (L := arm64V4Arch.logic)
          ((getauxvalMem pl auxvPtr dqLibc dqAuxv pairs tp' errnoVal).storeVal .w32 ⟨2, 0, 4⟩ (.int .w32 2#32)) ∗
            tpidrOwn .discarded tp') ∗ F) ⊢ _
        rw [getauxvalMem_storeErrno_eq]
        refine Entails.trans (sepConj_elim_left _ _) ?_
        refine Entails.trans (Q := ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
            ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
            (tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full 2#32))
          (by sep_perm) ?_
        refine pure_sepConj_intro_left rfl ?_
        exact sepConj_mono_right _ (sepConj_mono_right _ (errnoOwn_intro tp' 2#32))
      · cases hZero
    · have hIdxLt : idx < pairs.length := Nat.lt_of_le_of_ne hIdxLe hEnd
      have hkNz : (pairs[idx]'hIdxLt).1 ≠ 0#64 := hnz _ (List.getElem_mem hIdxLt)
      have hLoadKey :
          w0.mem.loadVal .w64 ⟨1, 16 * idx, 8⟩ = .int .w64 (pairs[idx]'hIdxLt).1 := by
        change Val.decodeLE .w64 (((encodeAuxvPairs pairs).drop (16 * idx)).take 8) = _
        rw [encodeAuxvPairs_slice_tag pairs idx hIdxLt, val_decodeLE_w64]
      refine wpOps_cons_load_world_off_erased
        (oid := 1) (o := ⟨.immut dqAuxv, ⟨auxvPtr, (encodeAuxvPairs pairs).length⟩⟩)
        (off := 16 * idx)
        rfl hNwAuxv hWs0 rfl (by dsimp only [MemW.bytes]; rw [hLenAuxv]; omega) ?_
      rw [hLoadKey]
      wp_erased_steps
      wp_erased_split hk0
      · exact False.elim (hkNz (LawfulBEq.eq_of_beq hk0))
      · wp_erased_enter_l2
        wp_erased_steps
        wp_erased_split hMatch
        · -- Match: load `val` from origin 1 at `16 * idx + 8`, branch to Block 8 returning `val`
          wp_erased_enter_l2
          wp_erased_pure
          have hLoadVal :
              w0.mem.loadVal .w64 ⟨1, 16 * idx + 8, 8⟩ = .int .w64 (pairs[idx]'hIdxLt).2 := by
            change Val.decodeLE .w64 (((encodeAuxvPairs pairs).drop (16 * idx + 8)).take 8) = _
            rw [encodeAuxvPairs_slice_val pairs idx hIdxLt, val_decodeLE_w64]
          have hAddrVal :
              (auxvPtr + BitVec.ofNat 64 (16 * idx)) + 8#64 =
                auxvPtr + BitVec.ofNat 64 (16 * idx + 8) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          refine wpOps_cons_load_world_off_erased
            (oid := 1) (o := ⟨.immut dqAuxv, ⟨auxvPtr, (encodeAuxvPairs pairs).length⟩⟩)
            (off := 16 * idx + 8)
            rfl hNwAuxv hWs0
            (by exact hAddrVal)
            (by dsimp only [MemW.bytes]; rw [hLenAuxv]; omega) ?_
          rw [hLoadVal]
          wp_erased_term
          refine wp_getauxval_ret onExit pl (pairs[idx]'hIdxLt).2 ab _ _ _ ?_
          dsimp only [getauxvalV4Spec, Shallow.interpWorld, shallowStateOfSep, w0]
          rw [hLookEq, lookupAuxvFirst_drop_step pairs idx hIdxLt tag, hMatch]
          simp only [↓reduceIte]
          change ((Shallow.interp (L := arm64V4Arch.logic)
            (getauxvalMem pl auxvPtr dqLibc dqAuxv pairs tp' errnoVal) ∗
              tpidrOwn .discarded tp') ∗ F) ⊢ _
          rw [getauxvalMem_interp]
          refine Entails.trans (sepConj_elim_left _ _) ?_
          refine Entails.trans (Q := ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
              ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
              (tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full errnoVal))
            (by sep_perm) ?_
          refine pure_sepConj_intro_left trivial ?_
          exact sepConj_mono_right _ (sepConj_mono_right _ (errnoOwn_intro tp' errnoVal))
        · -- Mismatch: advance `curPtr` by 16 and loop back to Block 2
          wp_erased_enter_l2
          wp_erased_steps
          have hNextPtr :
              (auxvPtr + BitVec.ofNat 64 (16 * idx)) + 16#64 =
                auxvPtr + BitVec.ofNat 64 (16 * (idx + 1)) := by
            have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
            rw [BitVec.add_assoc, h16, ← BitVec.ofNat_add]
            exact congrArg (auxvPtr + BitVec.ofNat 64 ·) (by omega)
          rw [hNextPtr]
          have hNextLook :
              lookupAuxvFirst pairs tag = lookupAuxvFirst (pairs.drop (idx + 1)) tag := by
            rw [hLookEq, lookupAuxvFirst_drop_step pairs idx hIdxLt tag, hMatch]
            simp only [Bool.false_eq_true, ↓reduceIte]
          have hNextMeas :
              loopMeas [.int .w64 tag, .int .w64 (auxvPtr + BitVec.ofNat 64 (16 * (idx + 1)))] w0 < m := by
            dsimp only [loopMeas]
            have hSub : ((auxvPtr + BitVec.ofNat 64 (16 * (idx + 1))) - auxvPtr).toNat =
                16 * (idx + 1) := by
              have hEq : (auxvPtr + BitVec.ofNat 64 (16 * (idx + 1))) - auxvPtr =
                  BitVec.ofNat 64 (16 * (idx + 1)) := by bv_omega
              rw [hEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [hSub, Nat.mul_div_right (idx + 1) (by decide)]
            omega
          exact hExit 2 [.int .w64 tag, .int .w64 (auxvPtr + BitVec.ofNat 64 (16 * (idx + 1)))] w0
            (by simp) (Or.inl ⟨rfl, ⟨rfl, idx + 1, hIdxLt, rfl, hNextLook⟩, hNextMeas⟩)
  -- Entry Region (Block 0 → Block 1 → Block 2 loop)
  refine regionLiftTerm_single_block_erased rfl fun bArgs w F ⟨hArgs, hW⟩ _ => ?_
  subst hArgs hW
  wp_erased_steps
  wp_erased_split heq23
  · exact False.elim (hne23 (LawfulBEq.eq_of_beq heq23))
  · wp_erased_enter_l2
    wp_erased_pure
    have hLibc8 :
        (((getauxvalEnvCtx pl).symAddr 0 + BitVec.ofInt 64 8) &&& 0xfffffffffffff000#64) +
          (((getauxvalEnvCtx pl).symAddr 0 + BitVec.ofInt 64 8) &&& 0x0000000000000fff#64) =
          pl.symAddr "__libc" + 8#64 :=
      page_add_lo12 (pl.symAddr "__libc" + 8#64)
    have hLoadAuxv : w0.mem.loadVal .w64 ⟨0, 0, 8⟩ = .int .w64 auxvPtr := by
      change Val.decodeLE .w64 (((leBytes64 auxvPtr).drop 0).take 8) = _
      rw [List.drop_zero, List.take_of_length_le (by simp), val_decodeLE_w64]
    refine wpOps_cons_load_world_off_erased
      (oid := 0) (o := ⟨.immut dqLibc, ⟨pl.symAddr "__libc" + 8#64, 8⟩⟩) (off := 0)
      rfl (by simpa [Extent.NoWrap] using hNwLibc) hWs0
      (by simpa [envGet, Val.as64, BitVec.add_zero, arm64V4Arch] using hLibc8)
      (by dsimp only [MemW.bytes]; omega) ?_
    rw [hLoadAuxv]
    wp_erased_term
    have hZeroPtr : auxvPtr = auxvPtr + BitVec.ofNat 64 (16 * 0) := by simp
    exact hLoop [.int .w64 tag, .int .w64 auxvPtr] w0 F
      ⟨rfl, 0, Nat.zero_le _, by rw [← hZeroPtr], rfl⟩
      (fun _ _ _ _ h => False.elim h)

public section

/-- `getauxvalAtom` satisfies `getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs`. -/
theorem getauxval_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64))
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt getauxvalAtom.id 0x48 = none) :
    AbiCallOk onExit (pl.atomAddr getauxvalAtom.id)
      (CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs) := by
  have hVen : (CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ⊢
      AtomVeneersLoaded getauxvalAtom pl := by
    refine Entails.trans (affine_elim _) ?_
    refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
    have h48 : r.offset = 0x48 := by
      have hall : ∀ r ∈ getauxvalAtom.relocs,
          (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x48 := by decide
      exact hall r hr hkind
    rw [h48]; exact hven_errno
  have hLower := getauxval_lowerSound onExit pl
    (CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
    (getauxvalEnvCtx pl) (sepConj_elim_left _ _) hVen
    (fun desc calleeCc sig spec hdesc hcc hsig hcall => by
      simp only [getauxval_hints, List.mem_singleton] at hdesc
      subst hdesc
      simp only [getauxval_ccTable, getauxval_ccEntries, List.find?] at hcc
      have hccEq : calleeCc = cc0_1 := by
        injection hcc with h1
        exact h1.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 0 1 0 .sysv := by
        rw [callConvToCallSig?_cc0_1 0] at hsig
        exact Option.some.inj hsig |>.symm
      subst hsigEq
      rcases hcall with ⟨_, _, tp, rfl⟩
      refine ⟨rfl, ?_⟩
      refine Entails.trans (sepConj_elim_right _ _) ?_
      simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
        BitVec.add_zero] using
        fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc0_1 0) rfl (Nat.le_refl 0)
          (fun _ => Entails.refl _)
          (fun _ rb' => by
            change (tpidrOwn .discarded tp ∗ ⌜rb'.x0 = tp - 0xa4#64⌝) ⊢
              (tpidrOwn .discarded tp ∗ ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 (tp - 0xa4#64)]⌝)
            exact sepConj_mono_right _ (pure_elim fun hx0 => pure_intro (by rw [hx0])))
          (errno_location_alias_sym_ok (onExit := onExit) tp hsym_errno))
    (fun desc hdesc => by
      simp only [getauxval_hints, List.mem_cons, List.not_mem_nil, or_false] at hdesc
      rcases hdesc with rfl | rfl <;>
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, getauxvalEnvCtx])
  have hAlloc : getauxval_l2.allocas = [] := by
    rw [getauxval_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_regionLiftTerm_abiSpec_noTpidr_noAllocas
    (stSpec := shallowStateOfSep)
    (rv := { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8], exits := [] })
    (pre := fun args w =>
      ∃ (tag tp' : BitVec 64) (errnoVal : BitVec 32),
        args = [.int .w64 tag] ∧
        tag ≠ 23#64 ∧
        (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
        (pl.symAddr "__libc" + 8#64).toNat + 8 ≤ 2 ^ 64 ∧
        auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
        (tp' - 0xa4#64).toNat + 4 ≤ 2 ^ 64 ∧
        w = { mem := getauxvalMem pl auxvPtr dqLibc dqAuxv pairs tp' errnoVal
              user := tpidrOwn .discarded tp' })
    (exitPost := fun _ _ _ => False)
    (v4Spec := getauxvalV4Spec pl auxvPtr dqLibc dqAuxv pairs)
    hAlloc (Nat.le_refl 32) ?_ ?_ hLower ?_ ?_ rfl (fun _ _ _ _ h => h)
  · intro rb
    exact Entails.refl _
  · intro rb rb'
    dsimp only [getauxvalV4Spec, getauxvalSpec, readCallConvArgs, readCallConvRets,
      getauxval_cc, Arm64Loc.readMachineRegs]
    refine pure_sepConj_elim_left fun hret => ?_
    have hx0 : rb'.x0 = lookupAuxvFirst pairs rb.x0 := by
      have h := List.cons.inj hret
      exact Val.int.inj h.1 |>.2 |> eq_of_heq
    exact pure_sepConj_intro_left hx0 (Entails.refl _)
  · intro args
    dsimp only [getauxvalV4Spec]
    cases args with
    | nil => exact pure_elim False.elim
    | cons a rest =>
      cases a with
      | int w tag =>
        cases w with
        | w64 =>
          cases rest with
          | nil =>
            dsimp only [ErrnoOwn, ptsToU64, ptsToU32]
            refine pure_sepConj_elim_left fun ⟨hne23, _hne0, hnz, hbnd⟩ => ?_
            refine Entails.trans (sepConj_mono_left _ (shallow_ptsTo_noWrap _ _ _)) ?_
            refine Entails.trans (Q := ⌜(pl.symAddr "__libc" + 8#64).toNat + (leBytes64 auxvPtr).length ≤ 2 ^ 64⌝ ∗
                (ptsTo (pl.symAddr "__libc" + 8#64) dqLibc (leBytes64 auxvPtr) ∗
                  ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
                  (∃ₛ tp', ∃ₛ errnoVal, tpidrOwn .discarded tp' ∗
                    ptsTo (tp' - 0xa4#64) .full (leBytes32 errnoVal))))
              (by sep_perm) ?_
            refine pure_sepConj_elim_left fun hNwLibc => ?_
            refine Entails.trans (Q := (∃ₛ tp', ∃ₛ errnoVal, tpidrOwn .discarded tp' ∗
                ptsTo (tp' - 0xa4#64) .full (leBytes32 errnoVal)) ∗
                (ptsTo (pl.symAddr "__libc" + 8#64) dqLibc (leBytes64 auxvPtr) ∗
                  ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs)))
              (by sep_perm) ?_
            simp only [sepExists_sepConj_left]
            refine sepExists_elim fun tp' => sepExists_elim fun errnoVal => ?_
            refine Entails.trans (Q := ptsTo (tp' - 0xa4#64) .full (leBytes32 errnoVal) ∗
                (tpidrOwn .discarded tp' ∗
                  ptsTo (pl.symAddr "__libc" + 8#64) dqLibc (leBytes64 auxvPtr) ∗
                  ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs)))
              (by sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _ (shallow_ptsTo_noWrap _ _ _)) ?_
            refine Entails.trans (Q := ⌜(tp' - 0xa4#64).toNat + (leBytes32 errnoVal).length ≤ 2 ^ 64⌝ ∗
                ((ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
                  ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
                  ptsToU32 (tp' - 0xa4#64) .full errnoVal) ∗
                  tpidrOwn .discarded tp'))
              (by dsimp only [ptsToU64, ptsToU32]; sep_perm) ?_
            refine pure_sepConj_elim_left fun hNwErrno => ?_
            let w0 : WorldState SepProp :=
              { mem := getauxvalMem pl auxvPtr dqLibc dqAuxv pairs tp' errnoVal
                user := tpidrOwn .discarded tp' }
            refine Entails.trans ?_ (sepExists_intro _ w0)
            refine pure_sepConj_intro_left
              ⟨tag, tp', errnoVal, rfl, hne23, hnz,
                by simpa using hNwLibc, hbnd, by simpa using hNwErrno, rfl⟩ ?_
            rw [shallow_interpWorld_sep]
            dsimp only [w0]
            rw [getauxvalMem_interp]
            exact Entails.refl _
          | cons _ _ => exact pure_elim False.elim
        | _ => exact pure_elim False.elim
      | _ => exact pure_elim False.elim
  · intro args ab w0 ⟨tag, tp', errnoVal, hargs, hne23, hnz, hNwLibc, hbnd, hNwErrno, hw0⟩
    subst hargs hw0
    exact wp_getauxval_region onExit pl auxvPtr dqLibc dqAuxv pairs tag tp' errnoVal ab
      hne23 hnz hNwLibc hbnd hNwErrno

@[fn_spec "getauxval"]
theorem getauxval_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64))
    (hsym : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt getauxvalAtom.id 0x48 = none) :
    AbiCallOk onExit (pl.symAddr "getauxval")
      (CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs) := by
  rw [hsym]
  exact getauxval_atom_ok onExit pl auxvPtr dqLibc dqAuxv pairs hsym_errno hven_errno

end -- public section

end VerifiedLibraries.MuslRust
