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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Defs

import ProofLib.Arm64.V5
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.V5Helpers
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.FindPure
import VerifiedLibraries.Libcxx.Generated.StdFindVecU16Decomp

/-!
# ProofLib V5 Machine Proof for LLVM 22 `libc++` `std::__1::__find_vectorized<uint16_t>`

Proves functional correctness and memory safety of `std::__1::__find_vectorized<[const] uint16_t, uint16_t>`
(`stdFindVecU16_l2`, `185` insns, `0` allocas, `6` `.atom` relocs to `stdFindCst16CanonAtom`,
NEON SIMD 4×8-lane unrolled loop + 8-lane loop + overlapping 8-lane tail + scalar tail) on
**ProofLib V5 Tier 0 (`MidProg`)**.

Public exports (in `namespace VerifiedLibraries.Libcxx.Sort`):
- `libcxx_std_find_vectorized_u16_fnSpecAt`
- `libcxx_std_find_vectorized_u16_abi_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.StdFindVecU16Decomp

/-! ## 1. `MidProg` Setup, Memory & Arithmetic Helpers -/

private def findProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := stdFindVecU16_l2, cc := 0 }

private abbrev findExt (roAddr fnAddr : BitVec 64) : Arm64EnvCtx :=
  { symAddr := fun s => if s == 0 then roAddr else fnAddr
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
    callConvs := stdFindVecU16_ccTable }

private def findPost (first last : BitVec 64) (val : BitVec 16) (dq : Dfrac)
    (xs : List (BitVec 16)) (rets : List Val) : SepProp :=
  match rets with
  | [.int .w64 r0] =>
    ptsTo first dq (u16ListBytes xs) ∗
    ⌜r0 = first + BitVec.ofNat 64 (2 * firstMatchIdx xs val) ∧
      (r0 == last) = !(xs.contains val)⌝
  | _ => ⌜False⌝

private abbrev findMem (first roAddr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 16)) : SepProp :=
  ptsTo first dq (u16ListBytes xs) ∗ ptsTo roAddr .discarded stdFindCst16CanonAtom.bytes

private abbrev findCtx (onExit : ProcessOutcome → Prop) (roAddr fnAddr first last : BitVec 64)
    (val : BitVec 16) (dq : Dfrac) (xs : List (BitVec 16)) (ab : AllocaId → BitVec 64) :
    MidBlockCtx arm64V4Arch .erased :=
  { prog := findProg, ext := findExt roAddr fnAddr, cfg := { tlsBase := 0#64 },
    onExit := fun o _ => onExit o, fn := stdFindVecU16_l2, ab := ab,
    post := findPost first last val dq xs }

private theorem bv64_add_u16_off (first : BitVec 64) (pos k : Nat) :
    first + BitVec.ofNat 64 (2 * pos) + BitVec.ofNat 64 (2 * k) =
      first + BitVec.ofNat 64 (2 * (pos + k)) := by bv_omega

private theorem bv64_last_sub16 (first : BitVec 64) {n : Nat} (hn : 8 ≤ n) :
    first + BitVec.ofNat 64 (2 * n) + 0xfffffffffffffff0#64 =
      first + BitVec.ofNat 64 (2 * (n - 8)) := by
  have h : 2 * n = 2 * (n - 8) + 16 := by omega
  rw [h]; bv_omega

private theorem envGetList_mask_drop (env' : List Val) (shift : Nat) (vars : List VarId)
    (hOk : vars.all (fun v => v == 6 || decide (shift ≤ v)) = true) :
    envGetList env' vars =
      vars.map (fun v => if v == 6 then envGet env' 6 else envGet (env'.drop shift) (v - shift)) := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hOk
    simp only [envGetList, List.map_cons]
    congr 1
    · by_cases hv : v = 6
      · subst hv; simp
      · have hGe : shift ≤ v := hOk.1.resolve_left hv
        simp only [beq_eq_false_iff_ne.mpr hv, Bool.false_eq_true, ↓reduceIte]
        unfold envGet
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_of_le hGe]
    · exact ih hOk.2

private theorem envGet_cons_succ (v : Val) (env : List Val) (k : Nat) :
    envGet (v :: env) (k + 1) = envGet env k := rfl

private theorem no_match_of_miss8 (xs : List (BitVec 16)) (val : BitVec 16) (pos : Nat)
    (h8 : pos + 8 ≤ xs.length)
    (hNoBefore : ∀ j (hj : j < pos), xs[j]'(by omega) ≠ val)
    (hMiss : ¬(match8Idx (xs[pos]'(by omega)) (xs[pos + 1]'(by omega)) (xs[pos + 2]'(by omega))
      (xs[pos + 3]'(by omega)) (xs[pos + 4]'(by omega)) (xs[pos + 5]'(by omega))
      (xs[pos + 6]'(by omega)) (xs[pos + 7]'(by omega)) val < 8)) :
    ∀ j (hj : j < pos + 8), xs[j]'(by omega) ≠ val := by
  have hLe := match8Idx_le (xs[pos]'(by omega)) (xs[pos + 1]'(by omega)) (xs[pos + 2]'(by omega))
    (xs[pos + 3]'(by omega)) (xs[pos + 4]'(by omega)) (xs[pos + 5]'(by omega))
    (xs[pos + 6]'(by omega)) (xs[pos + 7]'(by omega)) val
  have ⟨hNoneM, _⟩ := match8Idx_spec xs val pos h8
  exact no_match_of_step8 xs val pos h8 hNoBefore (fun j hj => hNoneM j (by omega))

private theorem wpOps_load_u16_array
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {first : BitVec 64} {dq : Dfrac} {xs : List (BitVec 16)} {F : SepProp} {idx : Nat}
    (hAddr : (envGet env addrVar).as64 = first + BitVec.ofNat 64 (2 * idx))
    (hIdx : idx < xs.length)
    (hCont : (ptsTo first dq (u16ListBytes xs) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest (.int .w16 xs[idx] :: env) k) :
    (ptsTo first dq (u16ListBytes xs) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load .w16 addrVar :: rest) env k := by
  have hDec : Val.decodeLE .w16 (((u16ListBytes xs).drop (2 * idx)).take MemW.w16.bytes) =
      .int .w16 xs[idx] := by
    simp only [MemW.bytes, u16ListBytes_drop_take_two xs hIdx, val_decodeLE_w16_leBytes16]
  refine wpOps_load_slice_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (off := 2 * idx) hAddr (by rw [u16ListBytes_length]; simp only [MemW.bytes]; omega) ?_
  rw [hDec]; exact hCont

private theorem wpOps_load_cst16
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {first roAddr : BitVec 64} {dq : Dfrac} {xs : List (BitVec 16)}
    (hAddr : (envGet env addrVar).as64 = roAddr)
    (hCont : findMem first roAddr dq xs ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest (.v128 cst16Vec :: env) k) :
    findMem first roAddr dq xs ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load .w128 addrVar :: rest) env k := by
  refine wpOps_load_ptsTo_pulled_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (hPull := sepConj_comm _ _) hAddr rfl ?_
  rw [val_decodeLE_w128_cst16]; exact hCont

/-! ## 2. Reusable 8-Lane NEON Probe Steppers (Blocks 4, 14, 15, 16, 17) -/

private theorem wpOps_add_const_u16
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {first roAddr : BitVec 64} {dq : Dfrac} {xs : List (BitVec 16)}
    {pos elemOff : Nat} {curVar : VarId} {env : List Val} {rest : List Op} {k : List Val → SepProp}
    (hCur : envGet env curVar = .int .w64 (first + BitVec.ofNat 64 (2 * pos)))
    (hCont : ∀ vConst : Val,
      findMem first roAddr dq xs ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest
          (.int .w64 (first + BitVec.ofNat 64 (2 * (pos + elemOff))) :: vConst :: env) k) :
    findMem first roAddr dq xs ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.pure (.const .w64 (BitVec.ofNat 64 (2 * elemOff))) [] ::
         .pure (.bin .add .w64) [curVar + 1, 0] :: rest) env k := by
  prog_pure_n 1
  have hArgs : envGetList (.int .w64 (BitVec.ofNat 64 (2 * elemOff)) :: env) [curVar + 1, 0] =
      [.int .w64 (first + BitVec.ofNat 64 (2 * pos)), .int .w64 (BitVec.ofNat 64 (2 * elemOff))] := by
    simp only [envGetList, List.map_cons, List.map_nil, envGet_cons_succ, hCur]; rfl
  refine wpOps_pure_erased_step_val (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (v := .int .w64 (first + BitVec.ofNat 64 (2 * (pos + elemOff)))) (by
      rw [hArgs]; simp only [evalCorePureOp, evalBinOp]
      exact congrArg (Val.int .w64) (bv64_add_u16_off first pos elemOff)) ?_
  exact hCont _

private theorem wpOps_lane_load_insert
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {first roAddr : BitVec 64} {dq : Dfrac} {xs : List (BitVec 16)}
    {vt : BitVec 128} {pos elemOff : Nat} {lane : BitVec 4} {curVar : VarId}
    {env : List Val} {rest : List Op} {k : List Val → SepProp}
    (hTop : envGet env 0 = .v128 vt)
    (hCur : envGet env curVar = .int .w64 (first + BitVec.ofNat 64 (2 * pos)))
    (hIdx : pos + elemOff < xs.length)
    (hCont : ∀ vAddr vConst : Val,
      findMem first roAddr dq xs ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest
          (.v128 (Arm64.setSimdLane vt 16 lane.toNat ((xs[pos + elemOff]'hIdx).zeroExtend 128)) ::
           .int .w16 (xs[pos + elemOff]'hIdx) :: vAddr :: vConst :: env) k) :
    findMem first roAddr dq xs ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.pure (.const .w64 (BitVec.ofNat 64 (2 * elemOff))) [] ::
         .pure (.bin .add .w64) [curVar + 1, 0] ::
         .load .w16 0 ::
         .isaRaw (SimdRawKey.simdLaneInsert .w16 lane).toRawId [3, 0] :: rest) env k := by
  refine wpOps_add_const_u16 hCur fun vConst => ?_
  refine wpOps_load_u16_array (idx := pos + elemOff) rfl hIdx ?_
  have hIns : envGetList (.int .w16 (xs[pos + elemOff]'hIdx) ::
      .int .w64 (first + BitVec.ofNat 64 (2 * (pos + elemOff))) :: vConst :: env) [3, 0] =
      [.v128 vt, .int .w16 (xs[pos + elemOff]'hIdx)] := by
    simp only [envGetList, List.map_cons, List.map_nil, envGet_cons_succ, hTop]; rfl
  refine wpOps_isaRaw_simdLaneInsert16 lane hIns ?_
  exact hCont _ _

private def probe8ZeroOps (curIdx : Nat) : List Op :=
  [ .load .w16 curIdx, .isaRaw 0x101 [0],
    .pure (.const .w64 2#64) [], .pure (.bin .add .w64) [curIdx + 3, 0], .load .w16 0, .isaRaw 0xa11 [3, 0],
    .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [curIdx + 7, 0], .load .w16 0, .isaRaw 0xa12 [3, 0],
    .pure (.const .w64 6#64) [], .pure (.bin .add .w64) [curIdx + 11, 0], .load .w16 0, .isaRaw 0xa13 [3, 0],
    .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [curIdx + 15, 0], .load .w16 0, .isaRaw 0xa14 [3, 0],
    .pure (.const .w64 0xa#64) [], .pure (.bin .add .w64) [curIdx + 19, 0], .load .w16 0, .isaRaw 0xa15 [3, 0],
    .pure (.const .w64 0xc#64) [], .pure (.bin .add .w64) [curIdx + 23, 0], .load .w16 0, .isaRaw 0xa16 [3, 0],
    .pure (.const .w64 0xe#64) [], .pure (.bin .add .w64) [curIdx + 27, 0], .load .w16 0, .isaRaw 0xa17 [3, 0],
    .isaRaw 0x3b1 [0, 33], .isaRaw 0x7aa [0], .isaRaw 0x110 [0],
    .pure (.const .w64 1#64) [], .pure (.bin .and .w64) [1, 0],
    .pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [1, 0] ]

private def probe8OffOps (off : BitVec 64) : List Op :=
  [ .pure (.const .w64 off) [], .pure (.bin .add .w64) [9, 0], .load .w16 0, .isaRaw 0x101 [0],
    .pure (.const .w64 (off + 2#64)) [], .pure (.bin .add .w64) [13, 0], .load .w16 0, .isaRaw 0xa11 [3, 0],
    .pure (.const .w64 (off + 4#64)) [], .pure (.bin .add .w64) [17, 0], .load .w16 0, .isaRaw 0xa12 [3, 0],
    .pure (.const .w64 (off + 6#64)) [], .pure (.bin .add .w64) [21, 0], .load .w16 0, .isaRaw 0xa13 [3, 0],
    .pure (.const .w64 (off + 8#64)) [], .pure (.bin .add .w64) [25, 0], .load .w16 0, .isaRaw 0xa14 [3, 0],
    .pure (.const .w64 (off + 0xa#64)) [], .pure (.bin .add .w64) [29, 0], .load .w16 0, .isaRaw 0xa15 [3, 0],
    .pure (.const .w64 (off + 0xc#64)) [], .pure (.bin .add .w64) [33, 0], .load .w16 0, .isaRaw 0xa16 [3, 0],
    .pure (.const .w64 (off + 0xe#64)) [], .pure (.bin .add .w64) [37, 0], .load .w16 0, .isaRaw 0xa17 [3, 0],
    .isaRaw 0x3b1 [0, 35], .isaRaw 0x7aa [0], .isaRaw 0x110 [0],
    .pure (.const .w64 1#64) [], .pure (.bin .and .w64) [1, 0],
    .pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [1, 0] ]

private theorem wpOps_probe8_tail
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {first roAddr : BitVec 64} {dq : Dfrac} {xs : List (BitVec 16)} {val : BitVec 16}
    {a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16} {dupVar : VarId}
    {env : List Val} {rest : List Op} {k : List Val → SepProp}
    (hVec : envGet env 0 = .v128 (pack8h a0 a1 a2 a3 a4 a5 a6 a7))
    (hDup : envGet env dupVar = .v128 (dup8h val))
    (hCont : ∀ v5 v4 v3 v2 v1 : Val,
      findMem first roAddr dq xs ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest
          (.bool (decide (match8Idx a0 a1 a2 a3 a4 a5 a6 a7 val < 8)) ::
           v1 :: v2 :: v3 :: v4 :: v5 ::
           .v128 (cmeq8hMask a0 a1 a2 a3 a4 a5 a6 a7 val) :: env) k) :
    findMem first roAddr dq xs ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.isaRaw 0x3b1 [0, dupVar] :: .isaRaw 0x7aa [0] :: .isaRaw 0x110 [0] ::
         .pure (.const .w64 1#64) [] :: .pure (.bin .and .w64) [1, 0] ::
         .pure (.const .w64 0#64) [] :: .pure (.cmp .ne .w64) [1, 0] :: rest) env k := by
  have hIns : envGetList env [0, dupVar] =
      [.v128 (pack8h a0 a1 a2 a3 a4 a5 a6 a7), .v128 (dup8h val)] := by
    simp only [envGetList, List.map_cons, List.map_nil, hVec, hDup]
  refine wpOps_isaRaw_cmeq8h hIns ?_
  refine wpOps_isaRaw_umaxv8h rfl ?_
  refine wpOps_isaRaw_fmovWFromS rfl ?_
  prog_pure_n 4
  rw [simd_umaxv8h_ne_zero]
  exact hCont _ _ _ _ _

private theorem wpOps_probe8_zero_condBr
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {first roAddr : BitVec 64} {dq : Dfrac} {xs : List (BitVec 16)} {val : BitVec 16}
    {curIdx pos : Nat} {blkId tb eb : BlockId} {tArgs eArgs : List VarId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {env : List Val}
    (hCur : envGet env curIdx = .int .w64 (first + BitVec.ofNat 64 (2 * pos)))
    (hDup : envGet env 3 = .v128 (dup8h val))
    (h8 : pos + 8 ≤ xs.length)
    (hTArgs : tArgs.all (fun v => v == 6 || decide (37 ≤ v)) = true)
    (hEArgs : eArgs.all (fun v => v == 6 || decide (37 ≤ v)) = true)
    (hCont :
      let m := match8Idx (xs[pos]'(by omega)) (xs[pos + 1]'(by omega)) (xs[pos + 2]'(by omega))
        (xs[pos + 3]'(by omega)) (xs[pos + 4]'(by omega)) (xs[pos + 5]'(by omega))
        (xs[pos + 6]'(by omega)) (xs[pos + 7]'(by omega)) val
      let mask := cmeq8hMask (xs[pos]'(by omega)) (xs[pos + 1]'(by omega)) (xs[pos + 2]'(by omega))
        (xs[pos + 3]'(by omega)) (xs[pos + 4]'(by omega)) (xs[pos + 5]'(by omega))
        (xs[pos + 6]'(by omega)) (xs[pos + 7]'(by omega)) val
      let mkArgs := fun vars : List VarId =>
        vars.map (fun v => if v == 6 then Val.v128 mask else envGet env (v - 37))
      (m < 8 → findMem first roAddr dq xs ⊢ jump tb (mkArgs tArgs)) ∧
      (¬(m < 8) → findMem first roAddr dq xs ⊢ jump eb (mkArgs eArgs))) :
    findMem first roAddr dq xs ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (probe8ZeroOps curIdx) env (fun env' =>
          wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId jump post tailPost
            (.condBr 0 tb tArgs eb eArgs) env') := by
  dsimp only [probe8ZeroOps]
  refine wpOps_load_u16_array (idx := pos) (by rw [hCur]) (by omega) ?_
  refine wpOps_isaRaw_scalarToV128_w16 rfl ?_
  refine wpOps_lane_load_insert (elemOff := 1) (lane := 1#4) (curVar := curIdx + 2)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := 2) (lane := 2#4) (curVar := curIdx + 6)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := 3) (lane := 3#4) (curVar := curIdx + 10)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := 4) (lane := 4#4) (curVar := curIdx + 14)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := 5) (lane := 5#4) (curVar := curIdx + 18)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := 6) (lane := 6#4) (curVar := curIdx + 22)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := 7) (lane := 7#4) (curVar := curIdx + 26)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_probe8_tail
    (a0 := xs[pos]'(by omega)) (a1 := xs[pos + 1]'(by omega)) (a2 := xs[pos + 2]'(by omega))
    (a3 := xs[pos + 3]'(by omega)) (a4 := xs[pos + 4]'(by omega)) (a5 := xs[pos + 5]'(by omega))
    (a6 := xs[pos + 6]'(by omega)) (a7 := xs[pos + 7]'(by omega))
    (by change Val.v128 _ = Val.v128 _; congr 1; exact simd_pack8h_eq _ _ _ _ _ _ _ _)
    (by simpa [envGet_cons_succ] using hDup) fun _ _ _ _ _ => ?_
  refine wpOps_nil_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (wpTerm_condBr_erased (A := progArch arm64V4Arch .erased P ext cfg onExit) ?_)
  dsimp only [envGet, Val.asBool]
  rw [envGetList_mask_drop _ 37 tArgs hTArgs, envGetList_mask_drop _ 37 eArgs hEArgs]
  by_cases hHit : match8Idx (xs[pos]'(by omega)) (xs[pos + 1]'(by omega)) (xs[pos + 2]'(by omega))
      (xs[pos + 3]'(by omega)) (xs[pos + 4]'(by omega)) (xs[pos + 5]'(by omega))
      (xs[pos + 6]'(by omega)) (xs[pos + 7]'(by omega)) val < 8
  · simp only [hHit, decide_true]; exact hCont.1 hHit
  · simp only [hHit, decide_false]; exact hCont.2 hHit

private theorem wpOps_probe8_off_condBr
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {first roAddr : BitVec 64} {dq : Dfrac} {xs : List (BitVec 16)} {val : BitVec 16}
    {pos elemOff : Nat} {blkId tb eb : BlockId} {tArgs eArgs : List VarId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {env : List Val}
    (hCur : envGet env 8 = .int .w64 (first + BitVec.ofNat 64 (2 * pos)))
    (hDup : envGet env 3 = .v128 (dup8h val))
    (h8 : pos + elemOff + 8 ≤ xs.length)
    (hTArgs : tArgs.all (fun v => v == 6 || decide (39 ≤ v)) = true)
    (hEArgs : eArgs.all (fun v => v == 6 || decide (39 ≤ v)) = true)
    (hCont :
      let p := pos + elemOff
      let m := match8Idx (xs[p]'(by omega)) (xs[p + 1]'(by omega)) (xs[p + 2]'(by omega))
        (xs[p + 3]'(by omega)) (xs[p + 4]'(by omega)) (xs[p + 5]'(by omega))
        (xs[p + 6]'(by omega)) (xs[p + 7]'(by omega)) val
      let mask := cmeq8hMask (xs[p]'(by omega)) (xs[p + 1]'(by omega)) (xs[p + 2]'(by omega))
        (xs[p + 3]'(by omega)) (xs[p + 4]'(by omega)) (xs[p + 5]'(by omega))
        (xs[p + 6]'(by omega)) (xs[p + 7]'(by omega)) val
      let mkArgs := fun vars : List VarId =>
        vars.map (fun v => if v == 6 then Val.v128 mask else envGet env (v - 39))
      (m < 8 → findMem first roAddr dq xs ⊢ jump tb (mkArgs tArgs)) ∧
      (¬(m < 8) → findMem first roAddr dq xs ⊢ jump eb (mkArgs eArgs))) :
    findMem first roAddr dq xs ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (probe8OffOps (BitVec.ofNat 64 (2 * elemOff))) env (fun env' =>
          wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId jump post tailPost
            (.condBr 0 tb tArgs eb eArgs) env') := by
  dsimp only [probe8OffOps]
  have hOff : ∀ j : Nat, BitVec.ofNat 64 (2 * elemOff) + BitVec.ofNat 64 (2 * j) =
      BitVec.ofNat 64 (2 * (elemOff + j)) := fun j => by bv_omega
  rw [hOff 1, hOff 2, hOff 3, hOff 4, hOff 5, hOff 6, hOff 7]
  refine wpOps_add_const_u16 (elemOff := elemOff) (curVar := 8) hCur fun _ => ?_
  refine wpOps_load_u16_array (idx := pos + elemOff) rfl (by omega) ?_
  refine wpOps_isaRaw_scalarToV128_w16 rfl ?_
  refine wpOps_lane_load_insert (elemOff := elemOff + 1) (lane := 1#4) (curVar := 12)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := elemOff + 2) (lane := 2#4) (curVar := 16)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := elemOff + 3) (lane := 3#4) (curVar := 20)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := elemOff + 4) (lane := 4#4) (curVar := 24)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := elemOff + 5) (lane := 5#4) (curVar := 28)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := elemOff + 6) (lane := 6#4) (curVar := 32)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := elemOff + 7) (lane := 7#4) (curVar := 36)
    rfl (by simpa [envGet_cons_succ] using hCur) (by omega) fun _ _ => ?_
  have hElem : ∀ (k : Nat) (h1 : pos + (elemOff + k) < xs.length),
      xs[pos + (elemOff + k)]'h1 = xs[pos + elemOff + k]'(by omega) := fun k _ => by
    congr 1; omega
  refine wpOps_probe8_tail
    (a0 := xs[pos + elemOff]'(by omega)) (a1 := xs[pos + elemOff + 1]'(by omega))
    (a2 := xs[pos + elemOff + 2]'(by omega)) (a3 := xs[pos + elemOff + 3]'(by omega))
    (a4 := xs[pos + elemOff + 4]'(by omega)) (a5 := xs[pos + elemOff + 5]'(by omega))
    (a6 := xs[pos + elemOff + 6]'(by omega)) (a7 := xs[pos + elemOff + 7]'(by omega))
    (by change Val.v128 _ = Val.v128 _; congr 1
        rw [hElem 1, hElem 2, hElem 3, hElem 4, hElem 5, hElem 6, hElem 7]
        exact simd_pack8h_eq _ _ _ _ _ _ _ _)
    (by simpa [envGet_cons_succ] using hDup) fun _ _ _ _ _ => ?_
  refine wpOps_nil_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (wpTerm_condBr_erased (A := progArch arm64V4Arch .erased P ext cfg onExit) ?_)
  dsimp only [envGet, Val.asBool]
  rw [envGetList_mask_drop _ 39 tArgs hTArgs, envGetList_mask_drop _ 39 eArgs hEArgs]
  by_cases hHit : match8Idx (xs[pos + elemOff]'(by omega)) (xs[pos + elemOff + 1]'(by omega))
      (xs[pos + elemOff + 2]'(by omega)) (xs[pos + elemOff + 3]'(by omega))
      (xs[pos + elemOff + 4]'(by omega)) (xs[pos + elemOff + 5]'(by omega))
      (xs[pos + elemOff + 6]'(by omega)) (xs[pos + elemOff + 7]'(by omega)) val < 8
  · simp only [hHit, decide_true]; exact hCont.1 hHit
  · simp only [hHit, decide_false]; exact hCont.2 hHit

/-! ## 3. Bottom-Up Block & Loop Proofs -/

section Blocks

variable (onExit : ProcessOutcome → Prop) (roAddr fnAddr first last val64 : BitVec 64)
variable (dq : Dfrac) (xs : List (BitVec 16)) (ab : AllocaId → BitVec 64)

private abbrev fctx := findCtx onExit roAddr fnAddr first last (BitVec.truncate 16 val64) dq xs ab

private theorem finish_ret (idx : Nat)
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length)) (hLen : 2 * xs.length < 2 ^ 64)
    (hIdx : idx = firstMatchIdx xs (BitVec.truncate 16 val64)) :
    findMem first roAddr dq xs ⊢
      findPost first last (BitVec.truncate 16 val64) dq xs
        [.int .w64 (first + BitVec.ofNat 64 (2 * idx))] := by
  dsimp only [findPost]
  have hPair := firstMatchIdx_post_pair first last xs (BitVec.truncate 16 val64) idx hLast hLen hIdx
  exact sepConj_mono (Entails.refl _) (Entails.trans (affine_elim _) (pure_intro hPair))

private theorem wp_blk11 (idx : Nat)
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length)) (hLen : 2 * xs.length < 2 ^ 64)
    (hIdx : idx = firstMatchIdx xs (BitVec.truncate 16 val64)) :
    findMem first roAddr dq xs ⊢
      (fctx onExit roAddr fnAddr first last val64 dq xs ab).wpBlk 11
        [.int .w64 (first + BitVec.ofNat 64 (2 * idx))] := by
  prog_enter; prog_steps_block
  exact finish_ret roAddr first last val64 dq xs idx hLast hLen hIdx

private theorem hit_idx_eq (pos : Nat) (h8 : pos + 8 ≤ xs.length)
    (hNoBefore : ∀ j (hj : j < pos), xs[j]'(by omega) ≠ BitVec.truncate 16 val64)
    (hHit : match8Idx (xs[pos]'(by omega)) (xs[pos + 1]'(by omega)) (xs[pos + 2]'(by omega))
      (xs[pos + 3]'(by omega)) (xs[pos + 4]'(by omega)) (xs[pos + 5]'(by omega))
      (xs[pos + 6]'(by omega)) (xs[pos + 7]'(by omega)) (BitVec.truncate 16 val64) < 8) :
    pos + match8Idx (xs[pos]'(by omega)) (xs[pos + 1]'(by omega)) (xs[pos + 2]'(by omega))
      (xs[pos + 3]'(by omega)) (xs[pos + 4]'(by omega)) (xs[pos + 5]'(by omega))
      (xs[pos + 6]'(by omega)) (xs[pos + 7]'(by omega)) (BitVec.truncate 16 val64) =
      firstMatchIdx xs (BitVec.truncate 16 val64) := by
  have ⟨hNoneM, hHitM⟩ := match8Idx_spec xs (BitVec.truncate 16 val64) pos h8
  symm
  refine firstMatchIdx_eq_of_hit xs (BitVec.truncate 16 val64) _ (by omega) (hHitM hHit) ?_
  intro j hj
  by_cases hjp : j < pos
  · exact hNoBefore j hjp
  · have h := hNoneM (j - pos) (by omega)
    have hidx : pos + (j - pos) = j := by omega
    simpa [hidx] using h

private theorem wp_blk12 (pos : Nat)
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length)) (hLen : 2 * xs.length < 2 ^ 64)
    (h8 : pos + 8 ≤ xs.length)
    (hNoBefore : ∀ j (hj : j < pos), xs[j]'(by omega) ≠ BitVec.truncate 16 val64)
    (hHit : match8Idx (xs[pos]'(by omega)) (xs[pos + 1]'(by omega)) (xs[pos + 2]'(by omega))
      (xs[pos + 3]'(by omega)) (xs[pos + 4]'(by omega)) (xs[pos + 5]'(by omega))
      (xs[pos + 6]'(by omega)) (xs[pos + 7]'(by omega)) (BitVec.truncate 16 val64) < 8) :
    let mask := cmeq8hMask (xs[pos]'(by omega)) (xs[pos + 1]'(by omega)) (xs[pos + 2]'(by omega))
      (xs[pos + 3]'(by omega)) (xs[pos + 4]'(by omega)) (xs[pos + 5]'(by omega))
      (xs[pos + 6]'(by omega)) (xs[pos + 7]'(by omega)) (BitVec.truncate 16 val64)
    findMem first roAddr dq xs ⊢
      (fctx onExit roAddr fnAddr first last val64 dq xs ab).wpBlk 12
        [.int .w64 (first + BitVec.ofNat 64 (2 * pos)), .v128 cst16Vec, .v128 mask] := by
  dsimp only []; prog_enter
  refine wpOps_isaRaw_and16b rfl ?_
  refine wpOps_isaRaw_addv8h rfl ?_
  refine wpOps_isaRaw_fmovWFromS rfl ?_
  prog_pure_n 7; prog_steps_block
  rw [simd_firstMatch_nosent_shl1 _ _ _ _ _ _ _ _ _ hHit, bv64_add_u16_off]
  exact finish_ret roAddr first last val64 dq xs _ hLast hLen
    (hit_idx_eq val64 xs pos h8 hNoBefore hHit)

private theorem wp_blk24 (pos elemOff : Nat)
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length)) (hLen : 2 * xs.length < 2 ^ 64)
    (h8 : pos + elemOff + 8 ≤ xs.length)
    (hNoBefore : ∀ j (hj : j < pos + elemOff), xs[j]'(by omega) ≠ BitVec.truncate 16 val64)
    (hHit : match8Idx (xs[pos + elemOff]'(by omega)) (xs[pos + elemOff + 1]'(by omega))
      (xs[pos + elemOff + 2]'(by omega)) (xs[pos + elemOff + 3]'(by omega))
      (xs[pos + elemOff + 4]'(by omega)) (xs[pos + elemOff + 5]'(by omega))
      (xs[pos + elemOff + 6]'(by omega)) (xs[pos + elemOff + 7]'(by omega))
      (BitVec.truncate 16 val64) < 8) :
    let p := pos + elemOff
    let mask := cmeq8hMask (xs[p]'(by omega)) (xs[p + 1]'(by omega)) (xs[p + 2]'(by omega))
      (xs[p + 3]'(by omega)) (xs[p + 4]'(by omega)) (xs[p + 5]'(by omega))
      (xs[p + 6]'(by omega)) (xs[p + 7]'(by omega)) (BitVec.truncate 16 val64)
    findMem first roAddr dq xs ⊢
      (fctx onExit roAddr fnAddr first last val64 dq xs ab).wpBlk 24
        [.int .w64 (first + BitVec.ofNat 64 (2 * pos)), .v128 (mask &&& cst16Vec),
         .int .w64 (BitVec.ofNat 64 (2 * elemOff))] := by
  dsimp only []; prog_enter
  refine wpOps_isaRaw_addv8h rfl ?_
  refine wpOps_isaRaw_fmovWFromS rfl ?_
  prog_pure_n 8; prog_steps_block
  rw [simd_firstMatch_nosent_shl1 _ _ _ _ _ _ _ _ _ hHit]
  have hAddr : ∀ k : Nat, first + BitVec.ofNat 64 (2 * pos) +
      (BitVec.ofNat 64 (2 * elemOff) + BitVec.ofNat 64 (2 * k)) =
      first + BitVec.ofNat 64 (2 * (pos + elemOff + k)) := fun _ => by bv_omega
  rw [hAddr]
  exact finish_ret roAddr first last val64 dq xs _ hLast hLen
    (hit_idx_eq val64 xs (pos + elemOff) h8 hNoBefore hHit)

private theorem wp_blk8
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length))
    (hLen : 2 * xs.length < 2 ^ 64) (hGe8 : 8 ≤ xs.length)
    (hNoBefore : ∀ j (hj : j < xs.length - 8), xs[j]'(by omega) ≠ BitVec.truncate 16 val64) :
    findMem first roAddr dq xs ⊢
      (fctx onExit roAddr fnAddr first last val64 dq xs ab).wpBlk 8
        [.int .w64 last, .v128 (dup8h (BitVec.truncate 16 val64))] := by
  obtain ⟨s, hs⟩ : ∃ s, s = xs.length - 8 := ⟨_, rfl⟩
  have hS : s + 8 = xs.length := by omega
  have hNoS : ∀ j (hj : j < s), xs[j]'(by omega) ≠ BitVec.truncate 16 val64 := by
    intro j hj; exact hNoBefore j (by omega)
  prog_enter; prog_pure_n 2
  rw [show last + 0xfffffffffffffff0#64 = first + BitVec.ofNat 64 (2 * s) from by
    rw [hLast, hs]; exact bv64_last_sub16 first hGe8]
  refine wpOps_load_u16_array (idx := s) rfl (by omega) ?_
  prog_pure_n 3
  refine wpOps_isaRaw_fmovSFromW rfl ?_
  rw [zext16_trunc32_zext128]
  prog_pure_n 2
  refine wpOps_load_u16_array (idx := s + 1) (by dsimp only [envGet, Val.as64]; exact bv64_two_mul_add_two first s) (by omega) ?_
  refine wpOps_isaRaw_simdLaneInsert16 1#4 rfl ?_
  refine wpOps_load_u16_array (idx := s + 2) (by dsimp only [envGet, Val.as64]; exact bv64_add_u16_off first s 2) (by omega) ?_
  refine wpOps_isaRaw_simdLaneInsert16 2#4 rfl ?_
  refine wpOps_lane_load_insert (elemOff := 3) (lane := 3#4) (curVar := 11) rfl rfl (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := 4) (lane := 4#4) (curVar := 15) rfl rfl (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := 5) (lane := 5#4) (curVar := 19) rfl rfl (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := 6) (lane := 6#4) (curVar := 23) rfl rfl (by omega) fun _ _ => ?_
  refine wpOps_lane_load_insert (elemOff := 7) (lane := 7#4) (curVar := 27) rfl rfl (by omega) fun _ _ => ?_
  rw [show Arm64.setSimdLane (Arm64.setSimdLane (Arm64.setSimdLane (Arm64.setSimdLane
        (Arm64.setSimdLane (Arm64.setSimdLane (Arm64.setSimdLane ((xs[s]'(by omega)).zeroExtend 128)
          16 (1#4).toNat ((xs[s + 1]'(by omega)).zeroExtend 128))
          16 (2#4).toNat ((xs[s + 2]'(by omega)).zeroExtend 128))
          16 (3#4).toNat ((xs[s + 3]'(by omega)).zeroExtend 128))
          16 (4#4).toNat ((xs[s + 4]'(by omega)).zeroExtend 128))
          16 (5#4).toNat ((xs[s + 5]'(by omega)).zeroExtend 128))
          16 (6#4).toNat ((xs[s + 6]'(by omega)).zeroExtend 128))
          16 (7#4).toNat ((xs[s + 7]'(by omega)).zeroExtend 128) =
        pack8h (xs[s]'(by omega)) (xs[s + 1]'(by omega)) (xs[s + 2]'(by omega))
          (xs[s + 3]'(by omega)) (xs[s + 4]'(by omega)) (xs[s + 5]'(by omega))
          (xs[s + 6]'(by omega)) (xs[s + 7]'(by omega)) from simd_pack8h_eq _ _ _ _ _ _ _ _]
  prog_pure_n 3
  refine wpOps_isaRaw_cmeq8h rfl ?_
  prog_pure_n 4
  refine wpOps_load_cst16 rfl ?_
  refine wpOps_isaRaw_and16b rfl ?_
  refine wpOps_isaRaw_addv8h rfl ?_
  refine wpOps_isaRaw_fmovWFromS rfl ?_
  prog_pure_n 9; prog_steps_block
  rw [simd_firstMatch_sent_shl1, bv64_add_u16_off]
  have hIdx : s + match8Idx (xs[s]'(by omega)) (xs[s + 1]'(by omega)) (xs[s + 2]'(by omega))
      (xs[s + 3]'(by omega)) (xs[s + 4]'(by omega)) (xs[s + 5]'(by omega))
      (xs[s + 6]'(by omega)) (xs[s + 7]'(by omega)) (BitVec.truncate 16 val64) =
      firstMatchIdx xs (BitVec.truncate 16 val64) := by
    have hLeM := match8Idx_le (xs[s]'(by omega)) (xs[s + 1]'(by omega)) (xs[s + 2]'(by omega))
      (xs[s + 3]'(by omega)) (xs[s + 4]'(by omega)) (xs[s + 5]'(by omega))
      (xs[s + 6]'(by omega)) (xs[s + 7]'(by omega)) (BitVec.truncate 16 val64)
    by_cases hHit : match8Idx (xs[s]'(by omega)) (xs[s + 1]'(by omega)) (xs[s + 2]'(by omega))
        (xs[s + 3]'(by omega)) (xs[s + 4]'(by omega)) (xs[s + 5]'(by omega))
        (xs[s + 6]'(by omega)) (xs[s + 7]'(by omega)) (BitVec.truncate 16 val64) < 8
    · exact hit_idx_eq val64 xs s (by omega) hNoS hHit
    · have hEq8 : match8Idx (xs[s]'(by omega)) (xs[s + 1]'(by omega)) (xs[s + 2]'(by omega))
          (xs[s + 3]'(by omega)) (xs[s + 4]'(by omega)) (xs[s + 5]'(by omega))
          (xs[s + 6]'(by omega)) (xs[s + 7]'(by omega)) (BitVec.truncate 16 val64) = 8 := by omega
      rw [hEq8, hS]
      have hAll := no_match_of_miss8 xs (BitVec.truncate 16 val64) s (by omega) hNoS hHit
      exact (firstMatchIdx_eq_length_of_none xs _ (fun j hj => hAll j (by omega))).symm
  exact finish_ret roAddr first last val64 dq xs _ hLast hLen hIdx

private theorem wp_blk9_loop
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length)) (hLen : 2 * xs.length < 2 ^ 64)
    (pos : Nat) (hLt : pos < xs.length)
    (hNoBefore : ∀ j (hj : j < pos), xs[j]'(by omega) ≠ BitVec.truncate 16 val64) :
    findMem first roAddr dq xs ⊢
      (fctx onExit roAddr fnAddr first last val64 dq xs ab).wpBlk 9
        [.int .w64 (first + BitVec.ofNat 64 (2 * pos)), .int .w64 last, .int .w64 val64] := by
  let inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ p : Nat,
      ⌜rem = xs.length - p ∧ p < xs.length ∧
        args = [.int .w64 (first + BitVec.ofNat 64 (2 * p)), .int .w64 last, .int .w64 val64] ∧
        (∀ j (hj : j < xs.length), j < p → xs[j]'hj ≠ BitVec.truncate 16 val64)⌝ ∗
      findMem first roAddr dq xs
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased findProg (findExt roAddr fnAddr)
      { tlsBase := 0#64 } (fun o _ => onExit o))
    (lm := .erased) (envCtx := findExt roAddr fnAddr) (cfg := { tlsBase := 0#64 })
    (fn := stdFindVecU16_l2) (ab := ab)
    (post := findPost first last (BitVec.truncate 16 val64) dq xs)
    (tailPost := findPost first last (BitVec.truncate 16 val64) dq xs)
    (onExit := fun o _ => onExit o) (loopBlk := 9) (inv := inv) (by
      intro rem args ih
      refine sepExists_elim fun p => pure_sepConj_elim_left fun ⟨hRem, hP, hArgs, hNo⟩ => ?_
      have hNoP : ∀ j (hj : j < p), xs[j]'(by omega) ≠ BitVec.truncate 16 val64 :=
        fun j hj => hNo j (by omega) hj
      subst hArgs; prog_enter
      refine wpOps_load_u16_array (idx := p) rfl hP ?_
      prog_pure_n 4; prog_steps_block
      have hCmp : (xs[p].zeroExtend 32 == (BitVec.truncate 16 val64).zeroExtend 32) =
          decide (xs[p] = BitVec.truncate 16 val64) := by
        by_cases heq : xs[p] = BitVec.truncate 16 val64
        · simp [heq]
        · have hne32 : xs[p].zeroExtend 32 ≠ (BitVec.truncate 16 val64).zeroExtend 32 := by
            intro h; apply heq; have := congrArg (BitVec.truncate 16) h; simpa using this
          simp [heq, beq_false_of_ne hne32]
      rw [hCmp]
      by_cases hHit : xs[p] = BitVec.truncate 16 val64
      · simp only [hHit, decide_true, ↓reduceIte]
        exact wp_blk11 onExit roAddr fnAddr first last val64 dq xs ab p hLast hLen
          (firstMatchIdx_eq_of_hit xs _ p hP hHit hNoP).symm
      · simp only [hHit, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hNo' := no_match_of_step1 xs (BitVec.truncate 16 val64) p hP hNoP hHit
        prog_enter; prog_pure_n 3; prog_steps_block
        rw [bv64_two_mul_add_two]
        have hNeLast : (first + BitVec.ofNat 64 (2 * (p + 1)) != last) = decide (p + 1 < xs.length) := by
          rw [hLast]
          by_cases hlt' : p + 1 < xs.length
          · simp only [hlt', decide_true, bne_iff_ne]
            intro hEq
            have hOff : BitVec.ofNat 64 (2 * (p + 1)) = BitVec.ofNat 64 (2 * xs.length) := by bv_omega
            have hNat := congrArg BitVec.toNat hOff
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (p + 1) < 2 ^ 64),
              Nat.mod_eq_of_lt hLen] at hNat
            omega
          · have hEq' : p + 1 = xs.length := by omega
            simp [hEq']
        rw [hNeLast]
        by_cases hMore : p + 1 < xs.length
        · simp only [hMore, decide_true, ↓reduceIte]
          refine Entails.trans ?_ (ih (xs.length - (p + 1)) _ (by omega))
          refine Entails.trans ?_ (sepExists_intro _ (p + 1))
          exact pure_sepConj_intro_left ⟨rfl, hMore, rfl, fun j _ hj => hNo' j hj⟩ (Entails.refl _)
        · simp only [hMore, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hEnd : p + 1 = xs.length := by omega
          exact wp_blk11 onExit roAddr fnAddr first last val64 dq xs ab (p + 1) hLast hLen
            (by rw [hEnd]; exact (firstMatchIdx_eq_length_of_none xs _ (fun j hj => hNo' j (by omega))).symm))
  refine Entails.trans ?_ (hLoop (xs.length - pos) _)
  refine Entails.trans ?_ (sepExists_intro _ pos)
  exact pure_sepConj_intro_left ⟨rfl, hLt, rfl, fun j _ hj => hNoBefore j hj⟩ (Entails.refl _)

private theorem wp_blk7
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length)) (hLen : 2 * xs.length < 2 ^ 64)
    (pos : Nat) (hLt : pos < xs.length) (hRem : xs.length - pos < 8)
    (hNoBefore : ∀ j (hj : j < pos), xs[j]'(by omega) ≠ BitVec.truncate 16 val64) :
    findMem first roAddr dq xs ⊢
      (fctx onExit roAddr fnAddr first last val64 dq xs ab).wpBlk 7
        [.int .w64 (first + BitVec.ofNat 64 (2 * pos)), .int .w64 last, .int .w64 val64,
         .int .w64 first, .v128 (dup8h (BitVec.truncate 16 val64)),
         .int .w64 (first + BitVec.ofNat 64 (2 * pos))] := by
  prog_enter; prog_pure_n 3; prog_steps_block
  rw [show (first + BitVec.ofNat 64 (2 * pos)) - first = BitVec.ofNat 64 (2 * pos) from by bv_omega]
  have hUle : BitVec.ule (BitVec.ofNat 64 (2 * pos)) 14#64 = decide (pos < 8) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * pos < 2 ^ 64)]
    by_cases h8 : pos < 8 <;> simp [h8] <;> omega
  rw [hUle]
  by_cases hSmall : pos < 8
  · simp only [hSmall, decide_true, ↓reduceIte]
    exact wp_blk9_loop onExit roAddr fnAddr first last val64 dq xs ab hLast hLen pos hLt hNoBefore
  · simp only [hSmall, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact wp_blk8 onExit roAddr fnAddr first last val64 dq xs ab hLast hLen (by omega)
      (fun j hj => hNoBefore j (by omega))

private theorem wp_blk6
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length)) (hLen : 2 * xs.length < 2 ^ 64)
    (pos : Nat) (hLe : pos ≤ xs.length) (hRem : xs.length - pos < 8)
    (hNoBefore : ∀ j (hj : j < pos), xs[j]'(by omega) ≠ BitVec.truncate 16 val64) :
    findMem first roAddr dq xs ⊢
      (fctx onExit roAddr fnAddr first last val64 dq xs ab).wpBlk 6
        [.int .w64 (first + BitVec.ofNat 64 (2 * pos)), .int .w64 last, .int .w64 val64,
         .int .w64 first, .v128 (dup8h (BitVec.truncate 16 val64)),
         .int .w64 (first + BitVec.ofNat 64 (2 * pos))] := by
  prog_enter; prog_pure_n 1; prog_steps_block
  have hEq : (last == first + BitVec.ofNat 64 (2 * pos)) = decide (pos = xs.length) := by
    rw [hLast]
    by_cases hp : pos = xs.length
    · simp [hp]
    · simp only [hp, decide_false, beq_eq_false_iff_ne]
      intro hBv
      have hOff : BitVec.ofNat 64 (2 * xs.length) = BitVec.ofNat 64 (2 * pos) := by bv_omega
      have hNat := congrArg BitVec.toNat hOff
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLen,
        Nat.mod_eq_of_lt (by omega : 2 * pos < 2 ^ 64)] at hNat
      omega
  rw [hEq]
  by_cases hDone : pos = xs.length
  · simp only [hDone, decide_true, ↓reduceIte]
    exact wp_blk11 onExit roAddr fnAddr first last val64 dq xs ab xs.length hLast hLen
      (firstMatchIdx_eq_length_of_none xs _ (fun j hj => hNoBefore j (by omega))).symm
  · simp only [hDone, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact wp_blk7 onExit roAddr fnAddr first last val64 dq xs ab hLast hLen pos (by omega) hRem hNoBefore

private theorem wp_blk4_loop
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length)) (hLen : 2 * xs.length < 2 ^ 64)
    (pos : Nat) (h8 : pos + 8 ≤ xs.length)
    (hNoBefore : ∀ j (hj : j < pos), xs[j]'(by omega) ≠ BitVec.truncate 16 val64) :
    findMem first roAddr dq xs ⊢
      (fctx onExit roAddr fnAddr first last val64 dq xs ab).wpBlk 4
        [.int .w64 (first + BitVec.ofNat 64 (2 * pos)), .int .w64 last, .int .w64 val64,
         .int .w64 first, .v128 (dup8h (BitVec.truncate 16 val64)),
         .int .w64 (first + BitVec.ofNat 64 (2 * pos)),
         .int .w64 (BitVec.ofNat 64 (2 * (xs.length - pos))), .v128 cst16Vec] := by
  let inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ p : Nat,
      ⌜rem = xs.length - p ∧ p + 8 ≤ xs.length ∧
        args = [.int .w64 (first + BitVec.ofNat 64 (2 * p)), .int .w64 last, .int .w64 val64,
                .int .w64 first, .v128 (dup8h (BitVec.truncate 16 val64)),
                .int .w64 (first + BitVec.ofNat 64 (2 * p)),
                .int .w64 (BitVec.ofNat 64 (2 * (xs.length - p))), .v128 cst16Vec] ∧
        (∀ j (hj : j < xs.length), j < p → xs[j]'hj ≠ BitVec.truncate 16 val64)⌝ ∗
      findMem first roAddr dq xs
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased findProg (findExt roAddr fnAddr)
      { tlsBase := 0#64 } (fun o _ => onExit o))
    (lm := .erased) (envCtx := findExt roAddr fnAddr) (cfg := { tlsBase := 0#64 })
    (fn := stdFindVecU16_l2) (ab := ab)
    (post := findPost first last (BitVec.truncate 16 val64) dq xs)
    (tailPost := findPost first last (BitVec.truncate 16 val64) dq xs)
    (onExit := fun o _ => onExit o) (loopBlk := 4) (inv := inv) (by
      intro rem args ih
      refine sepExists_elim fun p => pure_sepConj_elim_left fun ⟨hRem, hP8, hArgs, hNo⟩ => ?_
      have hNoP : ∀ j (hj : j < p), xs[j]'(by omega) ≠ BitVec.truncate 16 val64 :=
        fun j hj => hNo j (by omega) hj
      subst hArgs; prog_enter
      change findMem first roAddr dq xs ⊢ wpOps _ _ _ _ _ _ (probe8ZeroOps 7) _ _
      refine wpOps_probe8_zero_condBr (curIdx := 7) (pos := p) rfl rfl hP8 rfl rfl ?_
      dsimp only []
      constructor
      · intro hHit
        simp only [List.map_cons, List.map_nil, Nat.reduceBEq, Nat.reduceSub,
          Bool.false_eq_true, eq_self, ↓reduceIte, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact wp_blk12 onExit roAddr fnAddr first last val64 dq xs ab p hLast hLen hP8 hNoP hHit
      · intro hMiss
        simp only [List.map_cons, List.map_nil, Nat.reduceBEq, Nat.reduceSub,
          Bool.false_eq_true, ↓reduceIte, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have hNo' := no_match_of_miss8 xs (BitVec.truncate 16 val64) p hP8 hNoP hMiss
        prog_enter; prog_pure_n 8; prog_steps_block
        rw [show BitVec.ofNat 64 (2 * (xs.length - p)) - 16#64 =
              BitVec.ofNat 64 (2 * (xs.length - (p + 8))) from by
              have h : 2 * (xs.length - p) = 2 * (xs.length - (p + 8)) + 16 := by omega
              rw [h, BitVec.ofNat_add]; bv_omega,
            show first + BitVec.ofNat 64 (2 * p) + 16#64 =
              first + BitVec.ofNat 64 (2 * (p + 8)) from by bv_omega]
        have hUgt : BitVec.ult 14#64 (BitVec.ofNat 64 (2 * (xs.length - (p + 8)))) =
            decide (p + 16 ≤ xs.length) := by
          simp only [BitVec.ult, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 * (xs.length - (p + 8)) < 2 ^ 64)]
          by_cases h16 : p + 16 ≤ xs.length <;> simp [h16] <;> omega
        rw [hUgt]
        by_cases hMore : p + 16 ≤ xs.length
        · simp only [hMore, decide_true, ↓reduceIte]
          refine Entails.trans ?_ (ih (xs.length - (p + 8)) _ (by omega))
          refine Entails.trans ?_ (sepExists_intro _ (p + 8))
          exact pure_sepConj_intro_left ⟨rfl, by omega, rfl, fun j _ hj => hNo' j hj⟩ (Entails.refl _)
        · simp only [hMore, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact wp_blk6 onExit roAddr fnAddr first last val64 dq xs ab hLast hLen (p + 8)
            (by omega) (by omega) hNo')
  refine Entails.trans ?_ (hLoop (xs.length - pos) _)
  refine Entails.trans ?_ (sepExists_intro _ pos)
  exact pure_sepConj_intro_left ⟨rfl, h8, rfl, fun j _ hj => hNoBefore j hj⟩ (Entails.refl _)

private theorem wp_blk2
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length)) (hLen : 2 * xs.length < 2 ^ 64)
    (pos : Nat) (hLe : pos ≤ xs.length)
    (hNoBefore : ∀ j (hj : j < pos), xs[j]'(by omega) ≠ BitVec.truncate 16 val64) :
    findMem first roAddr dq xs ⊢
      (fctx onExit roAddr fnAddr first last val64 dq xs ab).wpBlk 2
        [.int .w64 (first + BitVec.ofNat 64 (2 * pos)), .int .w64 last, .int .w64 val64,
         .int .w64 first, .int .w64 (BitVec.ofNat 64 (2 * (xs.length - pos))),
         .v128 (dup8h (BitVec.truncate 16 val64)),
         .int .w64 (first + BitVec.ofNat 64 (2 * pos))] := by
  prog_enter; prog_pure_n 2; prog_steps_block
  have hUlt : BitVec.ult (BitVec.ofNat 64 (2 * (xs.length - pos))) 15#64 =
      decide (xs.length - pos < 8) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 * (xs.length - pos) < 2 ^ 64)]
    by_cases h8 : xs.length - pos < 8 <;> simp [h8] <;> omega
  rw [hUlt]
  by_cases hSmall : xs.length - pos < 8
  · simp only [hSmall, decide_true, ↓reduceIte]
    exact wp_blk6 onExit roAddr fnAddr first last val64 dq xs ab hLast hLen pos hLe hSmall hNoBefore
  · simp only [hSmall, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 8
    refine wpOps_load_cst16 rfl ?_
    prog_pure_n 2; prog_term; prog_term
    rw [show last - (first + BitVec.ofNat 64 (2 * pos)) = BitVec.ofNat 64 (2 * (xs.length - pos)) from by
          rw [hLast]
          have h : 2 * xs.length = 2 * pos + 2 * (xs.length - pos) := by omega
          rw [h, BitVec.ofNat_add]; bv_omega]
    exact wp_blk4_loop onExit roAddr fnAddr first last val64 dq xs ab hLast hLen pos (by omega) hNoBefore

private theorem wp_blk14_loop
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length)) (hLen : 2 * xs.length < 2 ^ 64)
    (pos : Nat) (h32 : pos + 32 ≤ xs.length)
    (hNoBefore : ∀ j (hj : j < pos), xs[j]'(by omega) ≠ BitVec.truncate 16 val64) :
    findMem first roAddr dq xs ⊢
      (fctx onExit roAddr fnAddr first last val64 dq xs ab).wpBlk 14
        [.int .w64 (first + BitVec.ofNat 64 (2 * pos)), .int .w64 last, .int .w64 val64,
         .int .w64 first, .int .w64 (BitVec.ofNat 64 (2 * (xs.length - pos))),
         .v128 (dup8h (BitVec.truncate 16 val64)),
         .int .w64 (first + BitVec.ofNat 64 (2 * pos)), .int .w64 16#64, .v128 cst16Vec] := by
  let inv : Nat → List Val → SepProp := fun rem args =>
    ∃ₛ p : Nat,
      ⌜rem = xs.length - p ∧ p + 32 ≤ xs.length ∧
        args = [.int .w64 (first + BitVec.ofNat 64 (2 * p)), .int .w64 last, .int .w64 val64,
                .int .w64 first, .int .w64 (BitVec.ofNat 64 (2 * (xs.length - p))),
                .v128 (dup8h (BitVec.truncate 16 val64)),
                .int .w64 (first + BitVec.ofNat 64 (2 * p)), .int .w64 16#64, .v128 cst16Vec] ∧
        (∀ j (hj : j < xs.length), j < p → xs[j]'hj ≠ BitVec.truncate 16 val64)⌝ ∗
      findMem first roAddr dq xs
  have hLoop := wpBlockTerm_loop_gen (A := progArch arm64V4Arch .erased findProg (findExt roAddr fnAddr)
      { tlsBase := 0#64 } (fun o _ => onExit o))
    (lm := .erased) (envCtx := findExt roAddr fnAddr) (cfg := { tlsBase := 0#64 })
    (fn := stdFindVecU16_l2) (ab := ab)
    (post := findPost first last (BitVec.truncate 16 val64) dq xs)
    (tailPost := findPost first last (BitVec.truncate 16 val64) dq xs)
    (onExit := fun o _ => onExit o) (loopBlk := 14) (inv := inv) (by
      intro rem args ih
      refine sepExists_elim fun p => pure_sepConj_elim_left fun ⟨hRem, hP32, hArgs, hNoRaw⟩ => ?_
      have hNo0 : ∀ j (hj : j < p), xs[j]'(by omega) ≠ BitVec.truncate 16 val64 :=
        fun j hj => hNoRaw j (by omega) hj
      subst hArgs; prog_enter
      change findMem first roAddr dq xs ⊢ wpOps _ _ _ _ _ _ (probe8ZeroOps 8) _ _
      refine wpOps_probe8_zero_condBr (curIdx := 8) (pos := p) rfl rfl (by omega) rfl rfl ?_
      dsimp only []
      refine ⟨fun hHit0 => ?_, fun hMiss0 => ?_⟩
      · simp only [List.map_cons, List.map_nil, Nat.reduceBEq, Nat.reduceSub,
          Bool.false_eq_true, eq_self, ↓reduceIte, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        prog_enter; prog_pure_n 1; prog_term; prog_term
        prog_enter; refine wpOps_isaRaw_and16b rfl ?_; prog_term; prog_term
        exact wp_blk24 onExit roAddr fnAddr first last val64 dq xs ab p 0 hLast hLen
          (by omega) (by simpa using hNo0) (by simpa using hHit0)
      · simp only [List.map_cons, List.map_nil, Nat.reduceBEq, Nat.reduceSub,
          Bool.false_eq_true, ↓reduceIte, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have hNo1 := no_match_of_miss8 xs (BitVec.truncate 16 val64) p (by omega) hNo0 hMiss0
        prog_enter
        change findMem first roAddr dq xs ⊢ wpOps _ _ _ _ _ _ (probe8OffOps (BitVec.ofNat 64 (2 * 8))) _ _
        refine wpOps_probe8_off_condBr (pos := p) (elemOff := 8) rfl rfl (by omega) rfl rfl ?_
        dsimp only []
        refine ⟨fun hHit1 => ?_, fun hMiss1 => ?_⟩
        · simp only [List.map_cons, List.map_nil, Nat.reduceBEq, Nat.reduceSub,
            Bool.false_eq_true, eq_self, ↓reduceIte, envGet, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          prog_enter; refine wpOps_isaRaw_and16b rfl ?_; prog_term; prog_term
          exact wp_blk24 onExit roAddr fnAddr first last val64 dq xs ab p 8 hLast hLen (by omega) hNo1 hHit1
        · simp only [List.map_cons, List.map_nil, Nat.reduceBEq, Nat.reduceSub,
            Bool.false_eq_true, ↓reduceIte, envGet, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have hNo2 := no_match_of_miss8 xs (BitVec.truncate 16 val64) (p + 8) (by omega) hNo1 hMiss1
          prog_enter
          change findMem first roAddr dq xs ⊢ wpOps _ _ _ _ _ _ (probe8OffOps (BitVec.ofNat 64 (2 * 16))) _ _
          refine wpOps_probe8_off_condBr (pos := p) (elemOff := 16) rfl rfl (by omega) rfl rfl ?_
          dsimp only []
          refine ⟨fun hHit2 => ?_, fun hMiss2 => ?_⟩
          · simp only [List.map_cons, List.map_nil, Nat.reduceBEq, Nat.reduceSub,
              Bool.false_eq_true, eq_self, ↓reduceIte, envGet, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            prog_enter; refine wpOps_isaRaw_and16b rfl ?_; prog_pure_n 1; prog_term; prog_term
            exact wp_blk24 onExit roAddr fnAddr first last val64 dq xs ab p 16 hLast hLen (by omega) hNo2 hHit2
          · simp only [List.map_cons, List.map_nil, Nat.reduceBEq, Nat.reduceSub,
              Bool.false_eq_true, ↓reduceIte, envGet, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
            have hNo3 := no_match_of_miss8 xs (BitVec.truncate 16 val64) (p + 16) (by omega) hNo2 hMiss2
            prog_enter
            change findMem first roAddr dq xs ⊢ wpOps _ _ _ _ _ _ (probe8OffOps (BitVec.ofNat 64 (2 * 24))) _ _
            refine wpOps_probe8_off_condBr (pos := p) (elemOff := 24) rfl rfl (by omega) rfl rfl ?_
            dsimp only []
            refine ⟨fun hHit3 => ?_, fun hMiss3 => ?_⟩
            · simp only [List.map_cons, List.map_nil, Nat.reduceBEq, Nat.reduceSub,
                Bool.false_eq_true, eq_self, ↓reduceIte, envGet, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              prog_enter; refine wpOps_isaRaw_and16b rfl ?_; prog_pure_n 1; prog_term; prog_term
              exact wp_blk24 onExit roAddr fnAddr first last val64 dq xs ab p 24 hLast hLen (by omega) hNo3 hHit3
            · simp only [List.map_cons, List.map_nil, Nat.reduceBEq, Nat.reduceSub,
                Bool.false_eq_true, ↓reduceIte, envGet, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              have hNo4 := no_match_of_miss8 xs (BitVec.truncate 16 val64) (p + 24) (by omega) hNo3 hMiss3
              prog_enter; prog_pure_n 8; prog_steps_block
              rw [show BitVec.ofNat 64 (2 * (xs.length - p)) - 64#64 =
                    BitVec.ofNat 64 (2 * (xs.length - (p + 32))) from by
                    have h : 2 * (xs.length - p) = 2 * (xs.length - (p + 32)) + 64 := by omega
                    rw [h, BitVec.ofNat_add]; bv_omega,
                  show first + BitVec.ofNat 64 (2 * p) + 64#64 =
                    first + BitVec.ofNat 64 (2 * (p + 32)) from by bv_omega]
              have hUle : BitVec.ule (BitVec.ofNat 64 (2 * (xs.length - (p + 32)))) 0x3e#64 =
                  decide (xs.length - (p + 32) < 32) := by
                simp only [BitVec.ule, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : 2 * (xs.length - (p + 32)) < 2 ^ 64)]
                by_cases h32' : xs.length - (p + 32) < 32 <;> simp [h32'] <;> omega
              rw [hUle]
              by_cases hToTail : xs.length - (p + 32) < 32
              · simp only [hToTail, decide_true, ↓reduceIte]
                exact wp_blk2 onExit roAddr fnAddr first last val64 dq xs ab hLast hLen
                  (p + 32) (by omega) hNo4
              · simp only [hToTail, decide_false, Bool.false_eq_true, ↓reduceIte]
                prog_enter; prog_term; prog_term
                refine Entails.trans ?_ (ih (xs.length - (p + 32)) _ (by omega))
                refine Entails.trans ?_ (sepExists_intro _ (p + 32))
                exact pure_sepConj_intro_left ⟨rfl, by omega, rfl, fun j _ hj => hNo4 j hj⟩ (Entails.refl _))
  refine Entails.trans ?_ (hLoop (xs.length - pos) _)
  refine Entails.trans ?_ (sepExists_intro _ pos)
  exact pure_sepConj_intro_left ⟨rfl, h32, rfl, fun j _ hj => hNoBefore j hj⟩ (Entails.refl _)

private theorem wp_entry
    (hLast : last = first + BitVec.ofNat 64 (2 * xs.length)) (hLen : 2 * xs.length < 2 ^ 64) :
    findMem first roAddr dq xs ⊢
      (fctx onExit roAddr fnAddr first last val64 dq xs ab).wpFn
        [.int .w64 first, .int .w64 last, .int .w64 val64] := by
  prog_enter
  refine wpOps_isaRaw_dupGpr8h rfl ?_
  prog_pure_n 5; prog_steps_block
  rw [show last - first = BitVec.ofNat 64 (2 * xs.length) from by rw [hLast]; bv_omega]
  have hUge : BitVec.ule 0x3f#64 (BitVec.ofNat 64 (2 * xs.length)) = decide (32 ≤ xs.length) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLen]
    by_cases h32 : 32 ≤ xs.length <;> simp [h32] <;> omega
  rw [hUge]
  have hFirst0 : first = first + BitVec.ofNat 64 (2 * 0) := by bv_omega
  have hNo0 : ∀ j (hj : j < 0), xs[j]'(by omega) ≠ BitVec.truncate 16 val64 := fun _ hj => by omega
  by_cases hGe32 : 32 ≤ xs.length
  · simp only [hGe32, decide_true, ↓reduceIte]
    prog_enter; prog_pure_n 10
    refine wpOps_load_cst16 rfl ?_
    prog_pure_n 2; prog_term; prog_term
    simpa only [Nat.sub_zero, ← hFirst0] using
      wp_blk14_loop onExit roAddr fnAddr first last val64 dq xs ab hLast hLen 0 (by omega) hNo0
  · simp only [hGe32, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 4; prog_term; prog_term
    simpa only [Nat.sub_zero, ← hFirst0] using
      wp_blk2 onExit roAddr fnAddr first last val64 dq xs ab hLast hLen 0 (Nat.zero_le _) hNo0

end Blocks

/-! ## 4. Public `FnSpecAt` & `AbiCallOk` Exports -/

private theorem stdFindVecU16_cc_eq : stdFindVecU16_cc = aapcs64CallConv 3 1 0 0 false := rfl
private theorem stdFindVecU16_stack_eq :
    stdFindVecU16_hints.frameSize + stdFindVecU16_hints.maxCalleeStack = 0 := rfl
private theorem stdFindVecU16_noCallRelocs :
    stdFindVecU16CanonAtom.relocs.all (fun r => decide (r.kind ≠ .call26 ∧ r.kind ≠ .jump26)) = true := by
  decide
private theorem stdFindVecU16_nonGotRelocs : nonGotRelocs stdFindVecU16CanonAtom.relocs = true := by decide

private theorem stdFindVecU16_dataRefs_ok (pl' : LinkPlacement) (roAddr fnAddr : BitVec 64)
    (hRoAddr : roAddr = pl'.atomAddr canonStdFindCst16Id) :
    ∀ (desc : Arm64DataRefDesc), desc ∈ stdFindVecU16_hints.dataRefs →
      (findExt roAddr fnAddr).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl'.resolveTarget desc.target desc.addend := by
  intro desc hMem
  simp only [stdFindVecU16_hints, List.mem_singleton] at hMem
  subst hMem
  simp [LinkPlacement.resolveTarget, hRoAddr]

private theorem matchGprList_3_ctx_elim {ctx Q : SepProp}
    {f : List (BitVec 64) → SepProp} {args : List Val}
    (h : ∀ x0 x1 x2 : BitVec 64, args = [.int .w64 x0, .int .w64 x1, .int .w64 x2] →
      (ctx ∗ f [x0, x1, x2]) ⊢ Q) :
    (ctx ∗ Bridges.matchGprList 3 args f) ⊢ Q := by
  have hFalse : (ctx ∗ (⌜False⌝ : SepProp)) ⊢ Q :=
    Entails.trans (sepConj_mono (affine_elim _) (Entails.refl _)) (by rw [emp_sepConj]; exact pure_elim False.elim)
  rcases args with _ | ⟨a0, r0⟩
  · exact hFalse
  · rcases a0 with ⟨w0, x0⟩ | _ | _
    · cases w0 <;> try exact hFalse
      rcases r0 with _ | ⟨a1, r1⟩
      · exact hFalse
      · rcases a1 with ⟨w1, x1⟩ | _ | _
        · cases w1 <;> try exact hFalse
          rcases r1 with _ | ⟨a2, r2⟩
          · exact hFalse
          · rcases a2 with ⟨w2, x2⟩ | _ | _
            · cases w2 <;> try exact hFalse
              rcases r2 with _ | ⟨_, _⟩
              · exact h x0 x1 x2 rfl
              · exact hFalse
            · exact hFalse
            · exact hFalse
        · exact hFalse
        · exact hFalse
    · exact hFalse
    · exact hFalse

public section

/-- Placement-generic `FnSpecAt` theorem for LLVM 22 `libc++`
    `std::__1::__find_vectorized<[const] uint16_t, uint16_t>`. -/
theorem libcxx_std_find_vectorized_u16_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (cst16 : ObjDataAtom)
    (dq : Dfrac) (xs : List (BitVec 16)) (mcs : Nat := 0)
    (hMatchAtom : isStdFindVecU16Atom atom cst16.id = true)
    (hMatchCst : isStdFindCst16Atom cst16 = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hRo : ctx ⊢ RODataAtomLoaded cst16 pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (stdFindVecU16Spec dq xs mcs) := by
  let idMap := sortIdMap2 canonStdFindVecU16Id atom.id canonStdFindCst16Id cst16.id
  let pl' := pullPlacement0 pl idMap id
  have hIdCode : atom.id = idMap canonStdFindVecU16Id := by simp [idMap, sortIdMap2]
  have hIdCst : cst16.id = idMap canonStdFindCst16Id := by
    simp [idMap, sortIdMap2, canonStdFindVecU16Id, canonStdFindCst16Id]
  have hAtomAddr : pl'.atomAddr stdFindVecU16CanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (idMap stdFindVecU16CanonAtom.id) = pl.atomAddr atom.id
    rw [show stdFindVecU16CanonAtom.id = canonStdFindVecU16Id from rfl, ← hIdCode]
  have hCstAddr : pl'.atomAddr canonStdFindCst16Id = pl.atomAddr cst16.id := by
    simp [pl', pullPlacement0, hIdCst]
  unfold isStdFindVecU16Atom at hMatchAtom
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatchAtom
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatchAtom
  have hCode' : ctx ⊢ CodeAtomLoaded stdFindVecU16CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match hIdCode rfl hAlign hBytes hRels
      stdFindVecU16_nonGotRelocs)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdFindVecU16CanonAtom pl' :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noCallRelocs stdFindVecU16_noCallRelocs)
  have hRo' : ctx ⊢ RODataAtomLoaded stdFindCst16CanonAtom pl' :=
    Entails.trans hRo (roDataAtomLoaded_of_cst16_match hIdCst hMatchCst)
  have hRoPts : ctx ⊢ ptsTo (pl.atomAddr cst16.id) .discarded stdFindCst16CanonAtom.bytes := by
    have hSlice := RODataAtomLoaded.to_ptsTo_slice (atom := stdFindCst16CanonAtom) (pl := pl')
      (off := 0) (len := 16) rfl rfl (by decide)
    have hBytesTake : (stdFindCst16CanonAtom.bytes.drop 0).take 16 = stdFindCst16CanonAtom.bytes := rfl
    have hAddr0 : pl'.atomAddr stdFindCst16CanonAtom.id + BitVec.ofNat 64 0 = pl.atomAddr cst16.id := by
      simp [stdFindCst16CanonAtom, hCstAddr]
    rw [hBytesTake, hAddr0] at hSlice
    exact Entails.trans hRo' hSlice
  let roAddr := pl.atomAddr cst16.id
  let fnAddr := pl.atomAddr atom.id
  let ext := findExt roAddr fnAddr
  have hEntryAddr : ext.symAddr 1 = pl.atomAddr atom.id := rfl
  rw [← hEntryAddr]
  refine fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 3) (nRets := 1)
    (sn := mcs) (stackNeed := 0) rfl (Nat.zero_le mcs) ?_
  refine abiCallOk_of_singleMidFn_noTpidr_ctx (ext := ext) (stackOf := fun _ => 0)
    (sym := 1) (ccId := 0) (cc := aapcs64CallConv 3 1 0 0 false)
    (sig := CallSig.c 3 1 0 .sysv) (fn := stdFindVecU16_l2)
    (hExt := fun _ _ _ _ _ hCalls => False.elim hCalls)
    (hLookup := rfl)
    (hSig := ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 3 1 0 .sysv (by omega) (by omega))
    (hLower := fun envCtx hSym _ _ _ => by
      have hL := stdFindVecU16_lowerSound onExit pl' ctx envCtx hCode' hVen' (by
        intro desc hMem; rw [hSym]
        exact stdFindVecU16_dataRefs_ok pl' roAddr fnAddr hCstAddr.symm desc hMem)
      rw [hAtomAddr, ← hEntryAddr, stdFindVecU16_cc_eq, stdFindVecU16_stack_eq] at hL
      exact hL) ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec]
  refine matchGprList_3_ctx_elim fun first last val64 hArgs => ?_
  subst hArgs
  dsimp only [stdFindVecU16Spec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
    List.map, Bridges.matchGprList]
  ipm enter as [hCtx, [hArr, pure hLast]]
  ipm have hRoMem borrowing hCtx by hRoPts
  ipm have pure hLen48 borrowing hArr by ptsTo_u16List_va_bound first dq xs
  have hLen : 2 * xs.length < 2 ^ 64 := by omega
  ipm exit
  prog_inline
  intro ab _
  refine Entails.trans (sepConj_mono (pers_elim _)
    (Entails.trans (sepConj_mono (affine_elim _) (Entails.refl _))
      (by rw [emp_sepConj]; exact Entails.refl _))) ?_
  rw [sepConj_comm]
  refine Entails.trans (wp_entry onExit roAddr fnAddr first last val64 dq xs ab hLast hLen) ?_
  dsimp only [fctx, findCtx, MidBlockCtx.wpFn, findProg]
  refine wpFnTerm_mono (A := progArch arm64V4Arch .erased
    (MidProg.empty.add 1 { fn := stdFindVecU16_l2, cc := 0 }) ext { tlsBase := 0#64 }
    (fun o _ => onExit o)) _ _ _ _ _ ?_ ?_ (fun _ _ h => h) _
  all_goals
    intro rets
    rcases rets with _ | ⟨r0, rest⟩
    · exact pure_elim False.elim
    · rcases r0 with ⟨w, r⟩ | _ | _
      · cases w <;> try exact pure_elim False.elim
        rcases rest with _ | ⟨_, _⟩
        · dsimp only [findPost, Bridges.matchGprList, List.map, CallSpec.listGetD]
          exact Entails.refl _
        · exact pure_elim False.elim
      · exact pure_elim False.elim
      · exact pure_elim False.elim

/-- Placement-generic `AbiCallOk` theorem for LLVM 22 `libc++`
    `std::__1::__find_vectorized<[const] uint16_t, uint16_t>`. -/
theorem libcxx_std_find_vectorized_u16_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (cst16 : ObjDataAtom)
    (dq : Dfrac) (xs : List (BitVec 16)) (mcs : Nat := 0)
    (hMatchAtom : isStdFindVecU16Atom atom cst16.id = true)
    (hMatchCst : isStdFindCst16Atom cst16 = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hRo : ctx ⊢ RODataAtomLoaded cst16 pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stdFindVecU16Spec dq xs mcs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_find_vectorized_u16_fnSpecAt onExit pl ctx atom cst16 dq xs mcs
      hMatchAtom hMatchCst hCode hRo)

end

end VerifiedLibraries.Libcxx.Sort
