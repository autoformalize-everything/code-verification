/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.ABI.V2
public import ProofLib.Core.ObjUnit
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Defs
public import VerifiedLibraries.Libcxx.Generated.StdIntrosortU16Decomp
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.V5Helpers

/-!
# Shared V5 Tier-0 Infrastructure for `std::__1::__introsort<uint16_t*>`

Internal support module (imported privately by `IntrosortSmall`, `IntrosortInsSort`,
`IntrosortPivot`, `IntrosortEqualPivot`, and `Introsort`; never exported in `Introsort`'s public
cone):
- `introsortProg`, `introsortArch`, `wpIntrosortBlk`
- `u16` array `wpOps` load/store rules (`wpOps_load_u16`, `wpOps_store_u16`, `wpOps_store_u32_pair`,
  `wpOps_load_u16_sent`)
- VA-bound extraction (`ptsTo_u16List_va_bound_full`)
- `BitVec 16`/`32`/`64` comparison, pointer-order, `cswap2`, and `bvInsertBits` lemmas.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU16Decomp

/-! ## 1. `MidProg` & `wpIntrosortBlk` Definitions -/

/-- Single-function `MidProg` registering `stdIntrosortU16_l2` at `sym := 2, cc := 3`
    (matching both top-level calls and self-recursive `call sym2 cc3` in `B21`). -/
@[expose] def introsortProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := stdIntrosortU16_l2, cc := 3 }

/-- Depth-indexed Tier-0 `V4Arch` for `stdIntrosortU16_l2`. -/
abbrev introsortArch (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (d : Nat) :
    V4Arch SepProp :=
  progArchN arm64V4Arch .erased introsortProg ext { tlsBase := 0#64 } (fun o _ => onExit o) d

/-- Shorthand for `wpBlockTerm` on `stdIntrosortU16_l2` at depth `d`. -/
abbrev wpIntrosortBlk (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (d : Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 }
    stdIntrosortU16_l2 ab post post (fun o _ => onExit o) blkId args

/-- Shorthand for `wpOps` on `stdIntrosortU16_l2` at depth `d`. -/
abbrev wpIntrosortOps (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (d : Nat)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val)
    (k : List Val → SepProp) : SepProp :=
  wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
    (fun o _ => onExit o) ops env k

/-! ## 2. VA Bounds & Pointer Arithmetic -/

/-- Non-empty `uint16_t` array VA bound: `first.toNat + 2 * xs.length ≤ 2 ^ 48`. -/
theorem ptsTo_u16List_va_bound_full (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16))
    (hne : xs ≠ []) :
    ptsTo base dq (u16ListBytes xs) ⊢
      ⌜base.toNat + 2 * xs.length ≤ 2 ^ 48⌝ ∗ ptsTo base dq (u16ListBytes xs) := by
  rw [← pers_and_eq_sepConj]
  refine sepAnd_intro ?_ (Entails.refl _)
  have hneBytes : u16ListBytes xs ≠ [] := by
    cases xs with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp [u16ListBytes_cons, Arm64.leBytes16]
  refine Entails.trans (ptsTo_va_bound hneBytes) (pure_elim fun hva => pure_intro ?_)
  rw [u16ListBytes_length] at hva
  have hlim : USER_VA_LIMIT ≤ 2 ^ 48 := by decide
  omega

/-- Always-available length bound: `2 * xs.length ≤ 2 ^ 48`. -/
theorem ptsTo_u16List_len_bound (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16)) :
    ptsTo base dq (u16ListBytes xs) ⊢
      ⌜2 * xs.length ≤ 2 ^ 48⌝ ∗ ptsTo base dq (u16ListBytes xs) := by
  rw [← pers_and_eq_sepConj]
  exact sepAnd_intro (ptsTo_u16List_va_bound base dq xs) (Entails.refl _)

theorem bv64_ptr_toNat {base : BitVec 64} {n i : Nat}
    (hva : base.toNat + 2 * n ≤ 2 ^ 48) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 (2 * i)).toNat = base.toNat + 2 * i := by
  have h1 : base.toNat + 2 * i < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h1]

theorem bv64_ptr_ult_iff {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 2 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (2 * i)).ult (base + BitVec.ofNat 64 (2 * j)) = decide (i < j) := by
  rw [BitVec.ult, bv64_ptr_toNat hva hi, bv64_ptr_toNat hva hj]
  by_cases h : i < j
  · have h' : base.toNat + 2 * i < base.toNat + 2 * j := by omega
    simp [h, h']
  · have h' : ¬ (base.toNat + 2 * i < base.toNat + 2 * j) := by omega
    simp [h, h']

theorem bv64_ptr_uge_iff {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 2 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (!(base + BitVec.ofNat 64 (2 * i)).ult (base + BitVec.ofNat 64 (2 * j))) = decide (j ≤ i) := by
  rw [bv64_ptr_ult_iff hva hi hj]
  by_cases h : i < j
  · simp [h, show ¬ j ≤ i by omega]
  · simp [h, show j ≤ i by omega]

theorem bv64_ptr_eq_iff {base : BitVec 64} {n i j : Nat}
    (hva : base.toNat + 2 * n ≤ 2 ^ 48) (hi : i ≤ n) (hj : j ≤ n) :
    (base + BitVec.ofNat 64 (2 * i) == base + BitVec.ofNat 64 (2 * j)) = decide (i = j) := by
  by_cases h : i = j
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro hEq
    have hNat := congrArg BitVec.toNat hEq
    rw [bv64_ptr_toNat hva hi, bv64_ptr_toNat hva hj] at hNat
    omega

theorem bv64_ptr_add_neg2 (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (2 * i) + 0xfffffffffffffffe#64 = base + BitVec.ofNat 64 (2 * (i - 1)) := by
  have h1 : (0xfffffffffffffffe#64 : BitVec 64) = -2#64 := by decide
  rw [h1, ← BitVec.sub_eq_add_neg]
  exact bv64_two_mul_sub_two base hi

theorem bv64_ptr_add_neg4 (base : BitVec 64) {i : Nat} (hi : 2 ≤ i) :
    base + BitVec.ofNat 64 (2 * i) + 0xfffffffffffffffc#64 = base + BitVec.ofNat 64 (2 * (i - 2)) := by
  bv_omega

/-! ## 3. `uint16_t` Array `wpOps` Load & Store Rules -/

/-- Load `.w16` directly from `ptsTo base dq (u16ListBytes xs)` at element index `i`. -/
theorem wpOps_load_u16 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64}
    {ptrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {xs : List (BitVec 16)} {i : Nat} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = base + BitVec.ofNat 64 (2 * i))
    (hi : i < xs.length)
    (hCont : (ptsTo base dq (u16ListBytes xs) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w16 (xs[i]'hi) :: env) k) :
    (ptsTo base dq (u16ListBytes xs) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.load .w16 ptrVar :: rest) env k := by
  have hBound : 2 * i + MemW.w16.bytes ≤ (u16ListBytes xs).length := by
    rw [u16ListBytes_length]; simp [MemW.bytes]; omega
  refine wpOps_load_slice_erased (A := introsortArch ext onExit d) (w := .w16)
    (base := base) (dq := dq) (bs := u16ListBytes xs) (off := 2 * i) (F := F)
    hAddr hBound ?_
  have hTake : ((u16ListBytes xs).drop (2 * i)).take MemW.w16.bytes = Arm64.leBytes16 (xs[i]'hi) :=
    u16ListBytes_drop_take_two xs hi
  rw [hTake, val_decodeLE_w16_leBytes16]
  exact hCont

/-- Load `.w16` from a single `ptsTo addr dq (Arm64.leBytes16 v)` (e.g. left sentinel at
    `first - 2#64`). -/
theorem wpOps_load_u16_elem {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64}
    {ptrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 16} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = addr)
    (hCont : (ptsTo addr dq (Arm64.leBytes16 v) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest (.int .w16 v :: env) k) :
    (ptsTo addr dq (Arm64.leBytes16 v) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.load .w16 ptrVar :: rest) env k := by
  refine wpOps_load_ptsTo_erased (A := introsortArch ext onExit d) (w := .w16)
    (a := addr) (dq := dq) (bs := Arm64.leBytes16 v) (F := F)
    hAddr (by simp [Arm64.leBytes16, MemW.bytes]) ?_
  rw [val_decodeLE_w16_leBytes16]
  exact hCont

/-- Store `.w16` directly into `ptsTo base .full (u16ListBytes xs)` at element index `i`. -/
theorem wpOps_store_u16 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64}
    {ptrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {xs : List (BitVec 16)} {i : Nat} {v : BitVec 16} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = base + BitVec.ofNat 64 (2 * i))
    (hVal : envGet env valVar = .int .w16 v)
    (hi : i < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64)
    (hCont : (ptsTo base .full (u16ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest env k) :
    (ptsTo base .full (u16ListBytes xs) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.store .w16 ptrVar valVar :: rest) env k := by
  have hFocus := u16Array_focus_elem base .full xs i hi hBound
  refine Entails.trans (sepConj_mono_left F hFocus) ?_
  refine Entails.trans (by sep_perm) ?_
  refine wpOps_store_full_erased (A := introsortArch ext onExit d) (w := .w16)
    (a := base + BitVec.ofNat 64 (2 * i)) (oldBs := Arm64.leBytes16 (xs[i]'hi))
    (F := (∀ₛ v' : BitVec 16, ptsTo (base + BitVec.ofNat 64 (2 * i)) .full (Arm64.leBytes16 v') -∗
        ptsTo base .full (u16ListBytes (xs.set i v'))) ∗ F)
    hAddr (by simp [Arm64.leBytes16, MemW.bytes]) ?_
  rw [hVal, val_encodeLE_w16]
  refine Entails.trans (by sep_perm :
    ptsTo (base + BitVec.ofNat 64 (2 * i)) .full (Arm64.leBytes16 v) ∗
      ((∀ₛ v' : BitVec 16, ptsTo (base + BitVec.ofNat 64 (2 * i)) .full (Arm64.leBytes16 v') -∗
        ptsTo base .full (u16ListBytes (xs.set i v'))) ∗ F) ⊢
    (ptsTo (base + BitVec.ofNat 64 (2 * i)) .full (Arm64.leBytes16 v) ∗
      (∀ₛ v' : BitVec 16, ptsTo (base + BitVec.ofNat 64 (2 * i)) .full (Arm64.leBytes16 v') -∗
        ptsTo base .full (u16ListBytes (xs.set i v')))) ∗ F) ?_
  refine Entails.trans (sepConj_mono_left F
    (Entails.trans (sepConj_mono_right _ (sepForall_elim _ v)) (sepImp_mp_symm _ _))) hCont

private theorem val_encodeLE_w32_eq_pair (v : BitVec 32) :
    Val.encodeLE .w32 (.int .w32 v) =
      Arm64.leBytes16 (v.extractLsb' 0 16) ++ Arm64.leBytes16 (v.extractLsb' 16 16) := by
  simp only [Val.encodeLE, Val.asInt, Arm64.leBytes32, Arm64.leBytes16, List.cons_append,
    List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk, show k < 16 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk, show 8 + k < 16 by omega, show 16 + (8 + k) = 24 + k by omega]

private theorem u16Array_focus_pair (base : BitVec 64) (xs : List (BitVec 16))
    (i : Nat) (hi : i + 1 < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64) :
    ptsTo base .full (u16ListBytes xs) ⊢
      ptsTo (base + BitVec.ofNat 64 (2 * i)) .full
        (Arm64.leBytes16 (xs[i]'(by omega)) ++ Arm64.leBytes16 (xs[i + 1]'hi)) ∗
      (∀ₛ v0 : BitVec 16, ∀ₛ v1 : BitVec 16,
        ptsTo (base + BitVec.ofNat 64 (2 * i)) .full
          (Arm64.leBytes16 v0 ++ Arm64.leBytes16 v1) -∗
        ptsTo base .full (u16ListBytes ((xs.set i v0).set (i + 1) v1))) := by
  have hi0 : i < xs.length := by omega
  have hSplit1 := u16Array_split3 base .full xs i hi0 hBound
  have hDropDecomp : xs.drop (i + 1) = [xs[i + 1]'hi] ++ xs.drop (i + 2) := by
    rw [List.singleton_append]
    exact List.drop_eq_getElem_cons hi
  have hPairAddr : base + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 2 =
      base + BitVec.ofNat 64 (2 * (i + 1)) := by bv_omega
  have hTailAddr : base + BitVec.ofNat 64 (2 * (i + 1)) + BitVec.ofNat 64 2 =
      base + BitVec.ofNat 64 (2 * (i + 2)) := by bv_omega
  have hDropSplit : ptsTo (base + BitVec.ofNat 64 (2 * (i + 1))) .full (u16ListBytes (xs.drop (i + 1))) =
      ptsTo (base + BitVec.ofNat 64 (2 * (i + 1))) .full (Arm64.leBytes16 (xs[i + 1]'hi)) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * (i + 2))) .full (u16ListBytes (xs.drop (i + 2))) := by
    rw [hDropDecomp, u16ListBytes_append, u16ListBytes_cons, u16ListBytes_nil, List.append_nil,
      ptsTo_append (by rw [leBytes16_length, u16ListBytes_length, List.length_drop]; omega),
      leBytes16_length, hTailAddr]
  have hJoinPair : ∀ (a b : BitVec 16),
      ptsTo (base + BitVec.ofNat 64 (2 * i)) .full (Arm64.leBytes16 a ++ Arm64.leBytes16 b) =
      ptsTo (base + BitVec.ofNat 64 (2 * i)) .full (Arm64.leBytes16 a) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * (i + 1))) .full (Arm64.leBytes16 b) := fun a b => by
    rw [ptsTo_append (by rw [leBytes16_length, leBytes16_length]; omega), leBytes16_length, hPairAddr]
  rw [hSplit1, hDropSplit]
  refine Entails.trans (by sep_perm :
    (ptsTo base .full (u16ListBytes (xs.take i)) ∗
      ptsTo (base + BitVec.ofNat 64 (2 * i)) .full (Arm64.leBytes16 (xs[i]'hi0)) ∗
      (ptsTo (base + BitVec.ofNat 64 (2 * (i + 1))) .full (Arm64.leBytes16 (xs[i + 1]'hi)) ∗
        ptsTo (base + BitVec.ofNat 64 (2 * (i + 2))) .full (u16ListBytes (xs.drop (i + 2))))) ⊢
    ((ptsTo (base + BitVec.ofNat 64 (2 * i)) .full (Arm64.leBytes16 (xs[i]'hi0)) ∗
        ptsTo (base + BitVec.ofNat 64 (2 * (i + 1))) .full (Arm64.leBytes16 (xs[i + 1]'hi))) ∗
      (ptsTo base .full (u16ListBytes (xs.take i)) ∗
        ptsTo (base + BitVec.ofNat 64 (2 * (i + 2))) .full (u16ListBytes (xs.drop (i + 2)))))) ?_
  rw [← hJoinPair (xs[i]'hi0) (xs[i + 1]'hi)]
  refine sepConj_mono_right _ (sepForall_intro fun v0 => sepForall_intro fun v1 => sepImp_intro ?_)
  rw [hJoinPair v0 v1]
  have hSetDecomp : (xs.set i v0).set (i + 1) v1 = xs.take i ++ [v0, v1] ++ xs.drop (i + 2) := by
    have h1 := u16List_set_decompose (xs.set i v0) (i + 1) v1 (by simp; exact hi)
    have h2 := u16List_set_decompose xs i v0 hi0
    have hTakeLen : (xs.take i).length = i := by simp; omega
    rw [h1, h2]
    have hTake : (xs.take i ++ [v0] ++ xs.drop (i + 1)).take (i + 1) = xs.take i ++ [v0] := by
      rw [List.take_append_of_le_length (by simp [hTakeLen])]
      exact List.take_of_length_le (by simp [hTakeLen])
    have hDrop : (xs.take i ++ [v0] ++ xs.drop (i + 1)).drop (i + 2) = xs.drop (i + 2) := by
      rw [List.drop_append]
      have hLenL : (xs.take i ++ [v0]).length = i + 1 := by simp [hTakeLen]
      rw [List.drop_eq_nil_of_le (by omega), List.nil_append, hLenL, List.drop_drop,
        show i + 1 + (i + 2 - (i + 1)) = i + 2 by omega]
    rw [hTake, hDrop]
    simp [List.append_assoc]
  rw [hSetDecomp, u16ListBytes_append, u16ListBytes_append,
    u16ListBytes_cons, u16ListBytes_cons, u16ListBytes_nil, List.append_nil]
  rw [ptsTo_append (by simp only [List.length_append, u16ListBytes_length, leBytes16_length,
      List.length_take, List.length_drop]; omega)]
  rw [ptsTo_append (by simp only [List.length_append, u16ListBytes_length, leBytes16_length,
      List.length_take]; omega)]
  simp only [List.length_append, u16ListBytes_length, leBytes16_length, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hi0)]
  rw [hJoinPair v0 v1]
  have hA1 : base + BitVec.ofNat 64 (2 * i + (2 + 2)) = base + BitVec.ofNat 64 (2 * (i + 2)) := by bv_omega
  rw [hA1]
  exact by sep_perm

/-- Store `.w32` (coalesced pair of adjacent `uint16_t`s) directly into
    `ptsTo base .full (u16ListBytes xs)` at `(i, i + 1)`. -/
theorem wpOps_store_u32_pair {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64}
    {ptrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {xs : List (BitVec 16)} {i : Nat} {v : BitVec 32} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = base + BitVec.ofNat 64 (2 * i))
    (hVal : envGet env valVar = .int .w32 v)
    (hi : i + 1 < xs.length) (hBound : 2 * xs.length ≤ 2 ^ 64)
    (hCont : (ptsTo base .full
        (u16ListBytes ((xs.set i (v.extractLsb' 0 16)).set (i + 1) (v.extractLsb' 16 16))) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest env k) :
    (ptsTo base .full (u16ListBytes xs) ∗ F) ⊢
      wpOps (introsortArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.store .w32 ptrVar valVar :: rest) env k := by
  have hFocus := u16Array_focus_pair base xs i hi hBound
  refine Entails.trans (sepConj_mono_left F hFocus) ?_
  refine Entails.trans (by sep_perm) ?_
  refine wpOps_store_full_erased (A := introsortArch ext onExit d) (w := .w32)
    (a := base + BitVec.ofNat 64 (2 * i))
    (oldBs := Arm64.leBytes16 (xs[i]'(by omega)) ++ Arm64.leBytes16 (xs[i + 1]'hi))
    (F := (∀ₛ v0 : BitVec 16, ∀ₛ v1 : BitVec 16,
        ptsTo (base + BitVec.ofNat 64 (2 * i)) .full
          (Arm64.leBytes16 v0 ++ Arm64.leBytes16 v1) -∗
        ptsTo base .full (u16ListBytes ((xs.set i v0).set (i + 1) v1))) ∗ F)
    hAddr (by simp [Arm64.leBytes16, MemW.bytes]) ?_
  rw [hVal, val_encodeLE_w32_eq_pair]
  refine Entails.trans (by sep_perm :
    ptsTo (base + BitVec.ofNat 64 (2 * i)) .full
      (Arm64.leBytes16 (v.extractLsb' 0 16) ++ Arm64.leBytes16 (v.extractLsb' 16 16)) ∗
      ((∀ₛ v0 : BitVec 16, ∀ₛ v1 : BitVec 16,
        ptsTo (base + BitVec.ofNat 64 (2 * i)) .full
          (Arm64.leBytes16 v0 ++ Arm64.leBytes16 v1) -∗
        ptsTo base .full (u16ListBytes ((xs.set i v0).set (i + 1) v1))) ∗ F) ⊢
    (ptsTo (base + BitVec.ofNat 64 (2 * i)) .full
      (Arm64.leBytes16 (v.extractLsb' 0 16) ++ Arm64.leBytes16 (v.extractLsb' 16 16)) ∗
      (∀ₛ v0 : BitVec 16, ∀ₛ v1 : BitVec 16,
        ptsTo (base + BitVec.ofNat 64 (2 * i)) .full
          (Arm64.leBytes16 v0 ++ Arm64.leBytes16 v1) -∗
        ptsTo base .full (u16ListBytes ((xs.set i v0).set (i + 1) v1)))) ∗ F) ?_
  refine Entails.trans (sepConj_mono_left F (Entails.trans
    (sepConj_mono_right _ (Entails.trans (sepForall_elim _ (v.extractLsb' 0 16))
      (sepForall_elim _ (v.extractLsb' 16 16))))
    (sepImp_mp_symm _ _))) hCont

/-! ## 4. `BitVec 16`/`32` Comparison, `cswap2`, & `bvInsertBits` Lemmas -/

theorem bv32_zext16_ult (a b : BitVec 16) :
    (a.zeroExtend 32).ult (b.zeroExtend 32) = u16Lt a b := by
  simp only [u16Lt, BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have ha : a.toNat < 2 ^ 32 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b
  · have hlt : a.toNat < b.toNat := BitVec.lt_def.mp h
    simp [h, hlt]
  · have hge : ¬ a.toNat < b.toNat := fun hlt => h (BitVec.lt_def.mpr hlt)
    simp [h, hge]

theorem bv32_zext16_ugt (a b : BitVec 16) :
    (b.zeroExtend 32).ult (a.zeroExtend 32) = u16Lt b a :=
  bv32_zext16_ult b a

theorem bv32_zext16_uge (a b : BitVec 16) :
    (!(a.zeroExtend 32).ult (b.zeroExtend 32)) = !(u16Lt a b) := by
  rw [bv32_zext16_ult]

theorem bv32_zext16_ule (a b : BitVec 16) :
    (a.zeroExtend 32).ule (b.zeroExtend 32) = !(u16Lt b a) := by
  rw [BitVec.ule_eq_not_ult, bv32_zext16_ult]

theorem bv16_trunc_zext32 (a : BitVec 16) : (a.zeroExtend 32).truncate 16 = a := by bv_omega
theorem bv16_trunc_zext64 (a : BitVec 16) : (a.zeroExtend 64).truncate 16 = a := by bv_omega
theorem bv32_trunc_zext64_16 (a : BitVec 16) : (a.zeroExtend 64).truncate 32 = a.zeroExtend 32 := by bv_omega
theorem bv32_and_ffff_zext16 (a : BitVec 16) : (a.zeroExtend 32 &&& 0xffff#32) = a.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by omega)]
  have hmask : (65535 : Nat) % 2 ^ 32 = 2 ^ 16 - 1 := by decide
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]

theorem bv16_cswap_max (a b : BitVec 16) :
    (if u16Lt b a = true then a.zeroExtend 32 else b.zeroExtend 32).truncate 16 =
      (cswap2 u16Lt a b).2 := by
  dsimp [cswap2]
  cases u16Lt b a <;> simp

theorem bv16_cswap_min (a b : BitVec 16) :
    (if u16Lt a b = true then a.zeroExtend 32 else b.zeroExtend 32).truncate 16 =
      (cswap2 u16Lt a b).1 := by
  dsimp [cswap2]
  by_cases h1 : a < b
  · have hlt : u16Lt a b = true := (u16Lt_eq_true_iff_lt a b).mpr h1
    have hgt : u16Lt b a = false := (u16Lt_eq_false_iff_le a b).mpr (BitVec.le_of_lt h1)
    simp [hlt, hgt]
  · by_cases h2 : b < a
    · have hlt : u16Lt a b = false := by
        rw [u16Lt_eq_false_iff_le]; exact BitVec.le_of_lt h2
      have hgt : u16Lt b a = true := (u16Lt_eq_true_iff_lt b a).mpr h2
      simp [hlt, hgt]
    · have heq : a = b := by
        have h1' : ¬ a.toNat < b.toNat := fun h => h1 (BitVec.lt_def.mpr h)
        have h2' : ¬ b.toNat < a.toNat := fun h => h2 (BitVec.lt_def.mpr h)
        exact BitVec.eq_of_toNat_eq (by omega)
      subst heq
      simp

theorem bv32_cswap_max (a b : BitVec 16) :
    (if (b.zeroExtend 32).ult (a.zeroExtend 32) = true
      then a.zeroExtend 32 else b.zeroExtend 32) =
    (cswap2 u16Lt a b).2.zeroExtend 32 := by
  rw [bv32_zext16_ult]; dsimp [cswap2]; cases u16Lt b a <;> rfl

theorem bv32_cswap_min (a b : BitVec 16) :
    (if (a.zeroExtend 32).ult (b.zeroExtend 32) = true
      then a.zeroExtend 32 else b.zeroExtend 32) =
    (cswap2 u16Lt a b).1.zeroExtend 32 := by
  have h := congrArg (BitVec.zeroExtend 32) (bv16_cswap_min a b)
  rw [bv32_zext16_ult]
  cases hlt : u16Lt a b <;> simp [hlt] at h ⊢ <;> exact h

theorem bv32_cswap_min' (a b : BitVec 16) :
    (if (b.zeroExtend 32).ult (a.zeroExtend 32) = true
      then b.zeroExtend 32 else a.zeroExtend 32) =
    (cswap2 u16Lt a b).1.zeroExtend 32 := by
  rw [bv32_zext16_ult]; dsimp [cswap2]; cases u16Lt b a <;> rfl

theorem bv32_cswap_max' (a b : BitVec 16) :
    (if (a.zeroExtend 32).ult (b.zeroExtend 32) = true
      then b.zeroExtend 32 else a.zeroExtend 32) =
    (cswap2 u16Lt a b).2.zeroExtend 32 := by
  rw [bv32_zext16_ult]
  dsimp [cswap2]
  by_cases h1 : a < b
  · have hlt : u16Lt a b = true := (u16Lt_eq_true_iff_lt a b).mpr h1
    have hgt : u16Lt b a = false := (u16Lt_eq_false_iff_le a b).mpr (BitVec.le_of_lt h1)
    simp [hlt, hgt]
  · by_cases h2 : b < a
    · have hlt : u16Lt a b = false := by rw [u16Lt_eq_false_iff_le]; exact BitVec.le_of_lt h2
      have hgt : u16Lt b a = true := (u16Lt_eq_true_iff_lt b a).mpr h2
      simp [hlt, hgt]
    · have heq : a = b := by
        have h1' : ¬ a.toNat < b.toNat := fun h => h1 (BitVec.lt_def.mpr h)
        have h2' : ¬ b.toNat < a.toNat := fun h => h2 (BitVec.lt_def.mpr h)
        exact BitVec.eq_of_toNat_eq (by omega)
      subst heq
      simp

theorem bv16_zext32_zext64 (a : BitVec 16) :
    (a.zeroExtend 32).zeroExtend 64 = a.zeroExtend 64 := by bv_omega

theorem bv32_sw16_ult (a b : BitVec 16) :
    (BitVec.setWidth 32 a).ult (BitVec.setWidth 32 b) = u16Lt a b :=
  bv32_zext16_ult a b

theorem bv32_sw16_ule (a b : BitVec 16) :
    (BitVec.setWidth 32 a).ule (BitVec.setWidth 32 b) = !(u16Lt b a) :=
  bv32_zext16_ule a b

theorem bv32_sw16_max (a b : BitVec 16) :
    (if (BitVec.setWidth 32 b).ult (BitVec.setWidth 32 a) = true
      then BitVec.setWidth 32 a else BitVec.setWidth 32 b) =
    BitVec.setWidth 32 (cswap2 u16Lt a b).2 :=
  bv32_cswap_max a b

theorem bv32_sw16_min (a b : BitVec 16) :
    (if (BitVec.setWidth 32 a).ult (BitVec.setWidth 32 b) = true
      then BitVec.setWidth 32 a else BitVec.setWidth 32 b) =
    BitVec.setWidth 32 (cswap2 u16Lt a b).1 :=
  bv32_cswap_min a b

theorem bv32_sw16_min' (a b : BitVec 16) :
    (if (BitVec.setWidth 32 b).ult (BitVec.setWidth 32 a) = true
      then BitVec.setWidth 32 b else BitVec.setWidth 32 a) =
    BitVec.setWidth 32 (cswap2 u16Lt a b).1 :=
  bv32_cswap_min' a b

theorem bv32_sw16_max' (a b : BitVec 16) :
    (if (BitVec.setWidth 32 a).ult (BitVec.setWidth 32 b) = true
      then BitVec.setWidth 32 b else BitVec.setWidth 32 a) =
    BitVec.setWidth 32 (cswap2 u16Lt a b).2 :=
  bv32_cswap_max' a b

theorem bv16_sw16_sw32 (a : BitVec 16) :
    BitVec.setWidth 16 (BitVec.setWidth 32 a) = a :=
  bv16_trunc_zext32 a

theorem bv16_sw16_sw64 (a : BitVec 16) :
    BitVec.setWidth 16 (BitVec.setWidth 64 a) = a :=
  bv16_trunc_zext64 a

theorem bv32_sw32_sw64_16 (a : BitVec 16) :
    BitVec.setWidth 32 (BitVec.setWidth 64 a) = BitVec.setWidth 32 a :=
  bv32_trunc_zext64_16 a

theorem bv32_sw32_and_ffff (a : BitVec 16) :
    (BitVec.setWidth 32 a &&& 0xffff#32) = BitVec.setWidth 32 a :=
  bv32_and_ffff_zext16 a

theorem cswap2_comm_fst (a b : BitVec 16) :
    (cswap2 u16Lt b a).1 = (cswap2 u16Lt a b).1 := by
  have h1 := bv32_sw16_min a b
  have h2 := bv32_sw16_min' b a
  have h := h1.symm.trans h2
  have h' := congrArg (BitVec.setWidth 16) h
  simpa [bv16_sw16_sw32] using h'.symm

theorem cswap2_comm_snd (a b : BitVec 16) :
    (cswap2 u16Lt b a).2 = (cswap2 u16Lt a b).2 := by
  have h1 := bv32_sw16_max a b
  have h2 := bv32_sw16_max' b a
  have h := h1.symm.trans h2
  have h' := congrArg (BitVec.setWidth 16) h
  simpa [bv16_sw16_sw32] using h'.symm

theorem bv32_insertBits_16_16_lo (lo hi : BitVec 16) :
    (bvInsertBits 16 16 (lo.zeroExtend 32) (hi.zeroExtend 32)).extractLsb' 0 16 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add]
  rw [bvInsertBits_getLsbD (hi := by omega), ite_eq_right (fun h => by omega)]
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show k < 32 by omega, decide_true, Bool.true_and]

theorem bv32_insertBits_16_16_hi (lo hi : BitVec 16) :
    (bvInsertBits 16 16 (lo.zeroExtend 32) (hi.zeroExtend 32)).extractLsb' 16 16 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  rw [bvInsertBits_getLsbD (hi := by omega), ite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel_left, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    show k < 32 by omega, decide_true, Bool.true_and]

theorem bv32_insertBits_sw16_lo (lo hi : BitVec 16) :
    (bvInsertBits 16 16 (BitVec.setWidth 32 lo) (BitVec.setWidth 32 hi)).extractLsb' 0 16 = lo :=
  bv32_insertBits_16_16_lo lo hi

theorem bv32_insertBits_sw16_hi (lo hi : BitVec 16) :
    (bvInsertBits 16 16 (BitVec.setWidth 32 lo) (BitVec.setWidth 32 hi)).extractLsb' 16 16 = hi :=
  bv32_insertBits_16_16_hi lo hi

/-! ## 5. Conditional-Swap Array Permutation Helpers -/

/-- Conditional swap of two elements `i, j` in `xs` via `cswap2 u16Lt`. -/
@[expose] def cswapAt (xs : List (BitVec 16)) (i j : Nat) : List (BitVec 16) :=
  if h : i < xs.length ∧ j < xs.length then
    let p := cswap2 u16Lt (xs[i]'h.1) (xs[j]'h.2)
    (xs.set i p.1).set j p.2
  else xs

theorem cswapAt_length (xs : List (BitVec 16)) (i j : Nat) :
    (cswapAt xs i j).length = xs.length := by
  dsimp [cswapAt]; split <;> simp

theorem cswapAt_perm (xs : List (BitVec 16)) (i j : Nat) :
    (cswapAt xs i j).Perm xs := by
  dsimp [cswapAt]
  split
  · next h =>
    dsimp [cswap2]
    cases u16Lt (xs[j]'h.2) (xs[i]'h.1)
    · simp only [Bool.false_eq_true, ite_false, List.set_getElem_self]
      exact List.Perm.refl _
    · simp only [ite_true]
      rw [← listSwap_eq_set_set xs h.1 h.2]
      exact listSwap_perm xs i j
  · exact List.Perm.refl _

private theorem list_count_set_eq (l : List (BitVec 16)) (idx : Nat) (hidx : idx < l.length)
    (v a : BitVec 16) :
    (l.set idx v).count a + (if l[idx]'hidx == a then 1 else 0) =
      l.count a + (if v == a then 1 else 0) := by
  have hdecomp := congrArg (List.count a) (u16List_decompose l idx hidx)
  have hset := congrArg (List.count a) (u16List_set_decompose l idx v hidx)
  simp only [List.count_append, List.count_singleton] at hdecomp hset
  omega

/-- General 3-element permutation on 3 distinct indices `(i, j, k)`: writing any permutation
    `[x', y', z']` of `[xs[i], xs[j], xs[k]]` to `(i, j, k)` yields a permutation of `xs`. -/
theorem set3_perm_of_perm3 {xs : List (BitVec 16)} {i j k : Nat}
    {x' y' z' : BitVec 16}
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : [x', y', z'].Perm [xs[i]'hi, xs[j]'hj, xs[k]'hk]) :
    (((xs.set i x').set j y').set k z').Perm xs := by
  rw [List.perm_iff_count]
  intro a
  have hL1 := list_count_set_eq ((xs.set i x').set j y') k (by simp; exact hk) z' a
  have hL2 := list_count_set_eq (xs.set i x') j (by simp; exact hj) y' a
  have hL3 := list_count_set_eq xs i hi x' a
  have hgk : (((xs.set i x').set j y')[k]'(by simp; exact hk)) = xs[k]'hk := by
    rw [List.getElem_set_ne hjk, List.getElem_set_ne hik]
  have hgj : ((xs.set i x')[j]'(by simp; exact hj)) = xs[j]'hj := by
    rw [List.getElem_set_ne hij]
  rw [hgk] at hL1; rw [hgj] at hL2
  have hpCount := (List.perm_iff_count.mp hp) a
  simp only [List.count_cons, List.count_nil] at hpCount
  omega

/-- General 2-element permutation on 2 distinct indices `(i, j)`. -/
theorem set2_perm_of_perm2 {xs : List (BitVec 16)} {i j : Nat}
    {x' y' : BitVec 16}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i ≠ j)
    (hp : [x', y'].Perm [xs[i]'hi, xs[j]'hj]) :
    ((xs.set i x').set j y').Perm xs := by
  rw [List.perm_iff_count]
  intro a
  have h1 := list_count_set_eq (xs.set i x') j (by simp; exact hj) y' a
  have h2 := list_count_set_eq xs i hi x' a
  have hgj : ((xs.set i x')[j]'(by simp; exact hj)) = xs[j]'hj := by
    rw [List.getElem_set_ne hij]
  rw [hgj] at h1
  have hpCount := (List.perm_iff_count.mp hp) a
  simp only [List.count_cons, List.count_nil] at hpCount
  omega

end VerifiedLibraries.Libcxx.Sort
