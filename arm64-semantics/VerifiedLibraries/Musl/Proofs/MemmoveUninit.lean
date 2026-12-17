/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2
public import VerifiedLibraries.Musl.Proofs.MemmoveAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Generated.MemmoveV4
import VerifiedLibraries.Musl.Proofs.MemmoveHelpers
import VerifiedLibraries.Musl.Proofs.Pure.Memmove
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# Disjoint Uninitialized Shallow `Origins` + `RegionLiftTerm` Proof (`VerifiedLibraries.Musl.Proofs.MemmoveUninit`)

Verifies disjoint `memmove(dst, src, n)` from read-only `ptsTo src dq srcBytes` into uninitialized
`ptsToUninit dst n` against the out-of-source generated V4 certificate
`VerifiedLibraries.Musl.Generated.MemmoveV4` (`zigMemmove_lowerSound`, `NoTpidr`):
1. Enters in `Origins` (`MemState.ofSingleImmut src dq srcBytes`) paired with
   `WorldState (UninitBuf × UninitBuf)` (uninitialized destination + 128-byte scratch alloca) via
   `abiCallOk_of_regionLiftTerm_noTpidr_args`.
2. Runs all six paths (`n = 0`, `1..3`, `4..15`, `16..63`, forward `D2` loop via
   `regionLiftTerm_loop`, backward `D1` loop via `regionLiftTerm_loop`) over
   `WorldState DstWindowState` using `wpOps_load_world_erased` (`Origins`) and
   `wpOps_store_dstWindow_world_erased`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Proofs

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.MemmoveV4

public section

@[expose] def zigMemmoveUninitV4Spec (dq : Dfrac) (srcBytes : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜srcBytes.length = n.toNat ∧
          dst.toNat + n.toNat ≤ 2 ^ 64 ∧
          src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗
        ptsTo src dq srcBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, .int .w64 _], [.int .w64 ret] =>
        ptsTo dst .full srcBytes ∗
        ptsTo src dq srcBytes ∗
        ⌜ret = dst⌝
    | _, _ => ⌜False⌝

end

/-! ## Private `Origins` / `DstWindowState` / `RegionLiftTerm` Helpers -/

local macro "v4_enter" : tactic => `(tactic| v4_enter_l2)
local macro "v4_pure" : tactic => `(tactic| (change arm64V4Arch.logic.Entails _ _; wp_erased_pure))
local macro "simp_env" : tactic =>
  `(tactic| simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ])
local macro "simp_cmp" h:ident : tactic =>
  `(tactic| simp only [envGet, Val.asBool, evalCmpPred, argAt, Val.asInt,
    List.getD_cons_zero, List.getD_cons_succ, ↓reduceDIte] at $h:ident)

section Helpers

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}

private abbrev uninitPost (dq : Dfrac) (srcBytes : List (BitVec 8))
    (dst src n : BitVec 64) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets => |==> (allocaRes zigMemmove_l2.allocas ab ∗
    (zigMemmoveUninitV4Spec dq srcBytes).post [.int .w64 dst, .int .w64 src, .int .w64 n] rets)

private theorem uninit_finish_of_dstWorld_bupd {dq : Dfrac} {srcBytes : List (BitVec 8)}
    {dst src n : BitVec 64} {w : WorldState DstWindowState} {F : SepProp}
    (hMem : w.mem = MemState.ofSingleImmut src dq srcBytes)
    (hUser : w.user = ⟨dst, srcBytes, 0, srcBytes.length⟩)
    (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128)
    (hAlloca : F ⊢ |==> ptsToUninit (ab 0) 128) :
    (interpWorld dstWindowState w ∗ F) ⊢
      uninitPost dq srcBytes dst src n ab [.int .w64 dst] := by
  have hWorld : interpWorld dstWindowState w = (ptsTo src dq srcBytes ∗ ptsTo dst .full srcBytes) := by
    simp only [interpWorld, dstWindowState, ipm_atomsep_sepConj, hMem, hUser,
      interp_ofSingleImmut, dstWindow_full]
  rw [hWorld]
  refine Entails.trans (bupd_sep_pair (bupd_intro _) hAlloca) (bupd_mono ?_)
  dsimp only [zigMemmoveUninitV4Spec]
  rw [show zigMemmove_l2.allocas = [{ size := 128, align := 16 }] from rfl, allocaRes_single_128]
  refine Entails.trans
    (Q := ⌜(ab 0).toNat ≤ 2 ^ 64 - 128⌝ ∗ ⌜dst = dst⌝ ∗
      ((ptsTo src dq srcBytes ∗ ptsTo dst .full srcBytes) ∗ ptsToUninit (ab 0) 128))
    (pure_sepConj_intro_left hAbBnd (pure_sepConj_intro_left rfl Entails.rfl)) ?_
  sep_perm

private theorem uninit_finish_of_dstWorld {dq : Dfrac} {srcBytes : List (BitVec 8)}
    {dst src n : BitVec 64} {w : WorldState DstWindowState}
    (hMem : w.mem = MemState.ofSingleImmut src dq srcBytes)
    (hUser : w.user = ⟨dst, srcBytes, 0, srcBytes.length⟩)
    (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128) :
    (interpWorld dstWindowState w ∗ ptsToUninit (ab 0) 128) ⊢
      uninitPost dq srcBytes dst src n ab [.int .w64 dst] :=
  uninit_finish_of_dstWorld_bupd hMem hUser hAbBnd (bupd_intro _)

private theorem uninit_store_dst
    {mw : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState DstWindowState} {dst : BitVec 64} {srcBs : List (BitVec 8)}
    {lo hi off : Nat} {F : SepProp}
    (hUser : w.user = ⟨dst, srcBs, lo, hi⟩)
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 off)
    (hVal : Val.encodeLE mw (envGet env valVar) = readSlice srcBs off mw.bytes :=
      by exact Val.encodeLE_decodeLE _ (readSlice_length (by (try dsimp only [MemW.bytes]); omega)))
    (hlo_hi : lo ≤ hi := by (try dsimp only [MemW.bytes]); omega)
    (hhi_bnd : hi ≤ srcBs.length := by (try dsimp only [MemW.bytes]); omega)
    (hlen64 : srcBs.length ≤ 2 ^ 64 := by (try dsimp only [MemW.bytes]); omega)
    (hoff_bnd : off + mw.bytes ≤ srcBs.length := by (try dsimp only [MemW.bytes]); omega)
    (htouch1 : off ≤ hi := by (try dsimp only [MemW.bytes]); omega)
    (htouch2 : lo ≤ off + mw.bytes := by (try dsimp only [MemW.bytes]); omega)
    (hCont : (interpWorld dstWindowState
        (w.withUser ⟨dst, srcBs, min lo off, max hi (off + mw.bytes)⟩) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (interpWorld dstWindowState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store mw addrVar valVar :: rest) env k := by
  have hW : w = ⟨w.mem, ⟨dst, srcBs, lo, hi⟩⟩ := by cases w; simp only at hUser; subst hUser; rfl
  rw [hW] at hCont ⊢
  exact wpOps_store_dstWindow_world_erased hAddr hVal hlo_hi hhi_bnd hlen64 hoff_bnd htouch1 htouch2 hCont

/-! ## Per-Path `Origins` + `DstWindowState` Proofs -/

private theorem memmove_uninit_blk7
    {dq : Dfrac} {srcBytes : List (BitVec 8)} {dst src n : BitVec 64}
    {w : WorldState DstWindowState}
    (hMem : w.mem = MemState.ofSingleImmut src dq srcBytes)
    (hUser : w.user = ⟨dst, srcBytes, 0, srcBytes.length⟩)
    (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128) :
    (interpWorld dstWindowState w ∗ ptsToUninit (ab 0) 128) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
        (uninitPost dq srcBytes dst src n ab) (uninitPost dq srcBytes dst src n ab)
        onExit 7 [.int .w64 dst] := by
  wp_erased_steps
  exact uninit_finish_of_dstWorld hMem hUser hAbBnd

private theorem memmove_uninit_blk3
    {dq : Dfrac} {srcBytes : List (BitVec 8)} {dst src n : BitVec 64}
    (hlen : srcBytes.length = n.toNat) (hsrc_le : src.toNat + n.toNat ≤ 2 ^ 64)
    (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128) (hn_lo : 1 ≤ n.toNat) (hn_hi : n.toNat ≤ 3) :
    let w0 : WorldState DstWindowState := ⟨MemState.ofSingleImmut src dq srcBytes, ⟨dst, srcBytes, 0, 0⟩⟩
    (interpWorld dstWindowState w0 ∗ ptsToUninit (ab 0) 128) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
        (uninitPost dq srcBytes dst src n ab) (uninitPost dq srcBytes dst src n ab)
        onExit 3 [.int .w64 dst, .int .w64 src, .int .w64 n] := by
  intro w0
  have hlen64 : srcBytes.length ≤ 2 ^ 64 := by omega
  have hsrc_nw : src.toNat + srcBytes.length ≤ 2 ^ 64 := by omega
  have hmid_bv : n >>> 1 = BitVec.ofNat 64 (n.toNat / 2) := bv64_lsr1_fin64 (by omega)
  have hlast_bv : n - 1#64 = BitVec.ofNat 64 (n.toNat - 1) := bv64_sub_nat (c := 1) (by omega)
  v4_enter; wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := 0) (bv64_add_zero_off src)
    (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := n.toNat - 1)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := n.toNat / 2)
    (by simp only [envGet, List.getD_cons_zero, hmid_bv]) (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  refine uninit_store_dst rfl (off := 0) (bv64_add_zero_off dst) (hCont := ?_)
  wp_erased_pure
  refine uninit_store_dst rfl (off := n.toNat / 2)
    (by simp only [envGet, List.getD_cons_zero, hmid_bv]) (hCont := ?_)
  wp_erased_pure
  refine uninit_store_dst rfl (off := n.toNat - 1)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) (hCont := ?_)
  wp_erased_steps
  have hlo0 : min (min (min 0 0) (n.toNat / 2)) (n.toNat - 1) = 0 := by omega
  have hhiN : max (max (max 0 (0 + MemW.w8.bytes)) (n.toNat / 2 + MemW.w8.bytes))
      (n.toNat - 1 + MemW.w8.bytes) = srcBytes.length := by simp only [MemW.bytes]; omega
  exact uninit_finish_of_dstWorld rfl (by simp only [WorldState.withUser, hlo0, hhiN]) hAbBnd

private theorem memmove_uninit_blk6
    {dq : Dfrac} {srcBytes : List (BitVec 8)} {dst src n : BitVec 64}
    (hlen : srcBytes.length = n.toNat) (hsrc_le : src.toNat + n.toNat ≤ 2 ^ 64)
    (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128) (hn_lo : 4 ≤ n.toNat) (hn_hi : n.toNat ≤ 15) :
    let w0 : WorldState DstWindowState := ⟨MemState.ofSingleImmut src dq srcBytes, ⟨dst, srcBytes, 0, 0⟩⟩
    (interpWorld dstWindowState w0 ∗ ptsToUninit (ab 0) 128) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
        (uninitPost dq srcBytes dst src n ab) (uninitPost dq srcBytes dst src n ab)
        onExit 6 [.int .w64 dst, .int .w64 src, .int .w64 n] := by
  intro w0
  have hlen64 : srcBytes.length ≤ 2 ^ 64 := by omega
  have hsrc_nw : src.toNat + srcBytes.length ≤ 2 ^ 64 := by omega
  let k4 := ((n.toNat / 2) / 4) * 4; let m4 := n.toNat - 4 - k4
  have hcb := caseB_bounds hn_lo hn_hi
  have hlast_bv : n - 4#64 = BitVec.ofNat 64 (n.toNat - 4) := bv64_sub_nat (c := 4) (by omega)
  have hk4_bv : (n >>> 1) &&& 4#64 = BitVec.ofNat 64 k4 := bv64_lsr1_and4 (by omega)
  have hm4_bv : (n - 4#64) - ((n >>> 1) &&& 4#64) = BitVec.ofNat 64 m4 := by
    rw [hlast_bv, hk4_bv]; exact bv64_sub_eq_ofNat (by omega)
  v4_enter; wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := 0) (bv64_add_zero_off src)
    (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := n.toNat - 4)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := k4)
    (by simp only [envGet, List.getD_cons_zero, hk4_bv]) (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := m4)
    (by simp only [envGet, List.getD_cons_zero, hm4_bv]) (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  refine uninit_store_dst rfl (off := 0) (bv64_add_zero_off dst) (hCont := ?_)
  wp_erased_pure
  refine uninit_store_dst rfl (off := k4)
    (by simp only [envGet, List.getD_cons_zero, hk4_bv]) (hCont := ?_)
  wp_erased_pure
  refine uninit_store_dst rfl (off := m4)
    (by simp only [envGet, List.getD_cons_zero, hm4_bv]) (hCont := ?_)
  wp_erased_pure
  refine uninit_store_dst rfl (off := n.toNat - 4)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) (hCont := ?_)
  simp only [wpOps]; wp_erased_term
  have hlo0 : min (min (min (min 0 0) k4) m4) (n.toNat - 4) = 0 := by omega
  have hhiN : max (max (max (max 0 (0 + MemW.w32.bytes)) (k4 + MemW.w32.bytes))
      (m4 + MemW.w32.bytes)) (n.toNat - 4 + MemW.w32.bytes) = srcBytes.length := by
    simp only [MemW.bytes]; omega
  exact memmove_uninit_blk7 rfl (by simp only [WorldState.withUser, hlo0, hhiN]) hAbBnd

private theorem memmove_uninit_blk5
    {dq : Dfrac} {srcBytes : List (BitVec 8)} {dst src n : BitVec 64}
    (hlen : srcBytes.length = n.toNat) (hsrc_le : src.toNat + n.toNat ≤ 2 ^ 64)
    (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128) (hn_lo : 16 ≤ n.toNat) (hn_hi : n.toNat ≤ 63) :
    let w0 : WorldState DstWindowState := ⟨MemState.ofSingleImmut src dq srcBytes, ⟨dst, srcBytes, 0, 0⟩⟩
    (interpWorld dstWindowState w0 ∗ ptsToUninit (ab 0) 128) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
        (uninitPost dq srcBytes dst src n ab) (uninitPost dq srcBytes dst src n ab)
        onExit 5 [.int .w64 dst, .int .w64 src, .int .w64 n] := by
  intro w0
  have hlen64 : srcBytes.length ≤ 2 ^ 64 := by omega
  have hsrc_nw : src.toNat + srcBytes.length ≤ 2 ^ 64 := by omega
  let k16 := ((n.toNat / 2) / 16) * 16; let m16 := n.toNat - 16 - k16
  have hcc := caseC_bounds hn_lo hn_hi
  have hlast_bv : n - 16#64 = BitVec.ofNat 64 (n.toNat - 16) := bv64_sub_nat (c := 16) (by omega)
  have hk16_bv : (n >>> 1) &&& 16#64 = BitVec.ofNat 64 k16 := bv64_lsr1_and16 (by omega)
  have hm16_bv : (n - 16#64) - ((n >>> 1) &&& 16#64) = BitVec.ofNat 64 m16 := by
    rw [hlast_bv, hk16_bv]; exact bv64_sub_eq_ofNat (by omega)
  have hSplit : ptsToUninit (ab 0) 128 =
      ((ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
        ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
        ptsToUninit (ab 0 + 64#64) 64) ∗ emp) := by
    rw [uninit128_split_b5, sepConj_emp]
  rw [hSplit]
  v4_enter; wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := 0) (bv64_add_zero_off src)
    (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := n.toNat - 16)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := k16)
    (by simp only [envGet, List.getD_cons_zero, hk16_bv]) (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := m16)
    (by simp only [envGet, List.getD_cons_zero, hm16_bv]) (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  refine uninit_store_dst rfl (off := 0) (bv64_add_zero_off dst) (hCont := ?_)
  wp_erased_pure
  refine uninit_store_dst rfl (off := k16)
    (by simp only [envGet, List.getD_cons_zero, hk16_bv]) (hCont := ?_)
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0) (by simp only [envGet]; rfl) ?_
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0 + 16#64) (by simp only [envGet]; rfl) ?_
  wp_erased_pure
  refine uninit_store_dst rfl (off := m16)
    (by simp only [envGet, List.getD_cons_zero, hm16_bv]) (hCont := ?_)
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0 + 32#64) (by simp only [envGet]; rfl) ?_
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0 + 48#64) (by simp only [envGet, base32_add_16]; rfl) ?_
  wp_erased_pure
  refine uninit_store_dst rfl (off := n.toNat - 16)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) (hCont := ?_)
  simp only [wpOps]; refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  have hlo0 : min (min (min (min 0 0) k16) m16) (n.toNat - 16) = 0 := by omega
  have hhiN : max (max (max (max 0 (0 + MemW.w128.bytes)) (k16 + MemW.w128.bytes))
      (m16 + MemW.w128.bytes)) (n.toNat - 16 + MemW.w128.bytes) = srcBytes.length := by
    simp only [MemW.bytes]; omega
  simp_env
  refine uninit_finish_of_dstWorld_bupd rfl (by simp only [WorldState.withUser, hlo0, hhiN]) hAbBnd ?_
  refine Entails.trans (Q :=
      ptsTo (ab 0) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (readSlice srcBytes 0 16))) ∗
      ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (readSlice srcBytes k16 16))) ∗
      ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (readSlice srcBytes m16 16))) ∗
      ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (readSlice srcBytes (n.toNat - 16) 16))) ∗
      ptsToUninit (ab 0 + 64#64) 64)
    (by simp only [MemW.bytes]; sep_perm)
    (reclaim_4slots_bupd (Val.encodeLE_length .w128 _) (Val.encodeLE_length .w128 _)
      (Val.encodeLE_length .w128 _) (Val.encodeLE_length .w128 _) ?_)
  rw [uninit128_split_b5]

private theorem memmove_uninit_d1
    {dq : Dfrac} {srcBytes : List (BitVec 8)} {dst src n : BitVec 64}
    (hlen : srcBytes.length = n.toNat) (hdst_le : dst.toNat + n.toNat ≤ 2 ^ 64)
    (hsrc_le : src.toNat + n.toNat ≤ 2 ^ 64) (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128)
    (hn_ge : 64 ≤ n.toNat) :
    let span := n.toNat - (dst.toNat + n.toNat) % 16
    let w0 : WorldState DstWindowState := ⟨MemState.ofSingleImmut src dq srcBytes, ⟨dst, srcBytes, span, span⟩⟩
    (interpWorld dstWindowState w0 ∗ ptsToUninit (ab 0) 128) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
        (uninitPost dq srcBytes dst src n ab) (uninitPost dq srcBytes dst src n ab)
        onExit 9 [.int .w64 dst, .int .w64 src, .int .w64 n, .int .w64 (ab 0 + 128#64)] := by
  intro span w0
  have hn_lt : n.toNat < 2 ^ 64 := n.isLt
  have hlen64 : srcBytes.length ≤ 2 ^ 64 := by omega
  have hsrc_nw : src.toNat + srcBytes.length ≤ 2 ^ 64 := by omega
  let cnt := span / 16; let rem := span % 16
  have hspan_ge : 49 ≤ span := by omega
  have hspan_le : span ≤ n.toNat := by omega
  have hcnt_pos : 1 ≤ cnt := by omega
  have hcnt_lt : cnt < 2 ^ 64 := by omega
  have hrem_lt : rem < 16 := by omega
  have hspan_eq : rem + 16 * cnt = span := by omega
  have hlast_bv : n - 16#64 = BitVec.ofNat 64 (n.toNat - 16) := bv64_sub_nat (c := 16) (by omega)
  have hend_bv : (n + dst) &&& 18446744073709551600#64 = dst + BitVec.ofNat 64 span := by
    conv => lhs; lhs; lhs; rw [bv64_toNat_self n]
    exact d1_align_down_eq_le hn_ge hn_lt hdst_le
  have hspan_bv : ((n + dst) &&& 18446744073709551600#64) - dst = BitVec.ofNat 64 span := by
    rw [hend_bv]; exact bv64_add_sub_left dst _
  have hcnt_bv : (((n + dst) &&& 18446744073709551600#64) - dst) >>> 4 = BitVec.ofNat 64 cnt := by
    rw [hspan_bv]; exact lsr4_ofNat_eq (by omega)
  let qFirst := readSlice srcBytes 0 16
  let qLast := readSlice srcBytes (n.toNat - 16) 16
  have hqFirst_len : qFirst.length = 16 := readSlice_length (by omega)
  have hqLast_len : qLast.length = 16 := readSlice_length (by omega)
  let post := uninitPost dq srcBytes dst src n ab
  let scratchF : SepProp :=
    (ptsTo (ab 0 + 80#64) .full qFirst ∗ ptsTo (ab 0 + 64#64) .full qLast ∗
      (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 96#64) 32)) ∗ emp
  -- Block 11 → Block 12 backward loop via `RegionLiftTerm` (`regionLiftTerm_loop` over `WorldState DstWindowState`).
  let loopInv : List Val → WorldState DstWindowState → Prop := fun largs w =>
    ∃ r : Nat,
      1 ≤ r ∧ r ≤ cnt ∧
      largs = [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64),
               .int .w64 (BitVec.ofNat 64 r),
               .int .w64 (dst + BitVec.ofNat 64 (rem + 16 * (r - 1))),
               .int .w64 (src + BitVec.ofNat 64 (rem + 16 * (r - 1)))] ∧
      w.mem = MemState.ofSingleImmut src dq srcBytes ∧
      w.user = ⟨dst, srcBytes, rem + 16 * r, span⟩
  let loopMeas : List Val → WorldState DstWindowState → Nat := fun largs _ =>
    (largs.getD 3 (.int .w64 0#64)).as64.toNat
  let exitPost : RegionPost DstWindowState := fun b exitArgs w' =>
    b = 12 ∧
    exitArgs = [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64)] ∧
    w'.mem = MemState.ofSingleImmut src dq srcBytes ∧
    w'.user = ⟨dst, srcBytes, rem, span⟩
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab post post onExit
      dstWindowState { entry := 11, bodyBlocks := [11], exits := [12] } loopInv exitPost :=
    regionLiftTerm_loop loopInv loopMeas exitPost fun m => by
      v4_region_single_l2
      intro largs w F ⟨⟨r, hr_lo, hr_hi, hlargs, hMem, hUser⟩, hm⟩ hExit
      subst hlargs
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      have hr_lt : r < 2 ^ 64 := by omega
      have hm_eq : r = m := by
        simp only [loopMeas, List.getD_cons_succ, List.getD_cons_zero, Val.as64,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt] at hm
        exact hm
      let off := rem + 16 * (r - 1)
      v4_pure
      refine wpOps_load_singleImmut_world_erased hMem (off := off) rfl
        (by simp only [MemW.bytes]; omega) hsrc_nw ?_
      v4_pure
      refine uninit_store_dst hUser (off := off) rfl (hCont := ?_)
      v4_pure; simp only [wpOps]
      have hmin : min (rem + 16 * r) off = off := by omega
      have hmax : max span (off + MemW.w128.bytes) = span := by simp only [MemW.bytes]; omega
      refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun hT => ?_) (fun hF => ?_)
      · have hne : r ≠ 1 := by intro h1; subst h1; simp_cmp hT; exact Bool.false_ne_true hT
        have hr_sub : BitVec.ofNat 64 r - 1#64 = BitVec.ofNat 64 (r - 1) :=
          bv64_sub_eq_ofNat (c := 1) (by omega)
        have hd_next : (dst + BitVec.ofNat 64 (rem + 16 * (r - 1))) + 18446744073709551600#64 =
            dst + BitVec.ofNat 64 (rem + 16 * (r - 1 - 1)) := by
          rw [bv64_add_neg16 (by omega)]; congr 2; omega
        have hs_next : (src + BitVec.ofNat 64 (rem + 16 * (r - 1))) + 18446744073709551600#64 =
            src + BitVec.ofNat 64 (rem + 16 * (r - 1 - 1)) := by
          rw [bv64_add_neg16 (by omega)]; congr 2; omega
        simp_env; simp only [hr_sub, hd_next, hs_next]
        refine hExit 11 _ _ (by simp) (Or.inl ⟨rfl, ?_, ?_⟩)
        · refine ⟨r - 1, by omega, by omega, rfl, hMem, ?_⟩
          dsimp only [WorldState.withUser]
          rw [hmin, hmax]
        · simp only [loopMeas, List.getD_cons_succ, List.getD_cons_zero, Val.as64,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r - 1 < 2 ^ 64 by omega)]
          omega
      · have hr1 : r = 1 := by
          by_cases h1 : r = 1
          · exact h1
          · exfalso; have hbv := bv64_ofNat_beq_false hr_lt (by decide) h1
            simp_cmp hF; simp only [bne, hbv] at hF; exact Bool.noConfusion hF
        simp_env
        refine hExit 12 _ _ (by simp) (Or.inr ⟨by simp, rfl, rfl, hMem, ?_⟩)
        dsimp only [WorldState.withUser]
        rw [hmin, hmax, show off = rem by omega]
  -- Block 12 epilogue over `WorldState DstWindowState`.
  have hBlk12 : ∀ w' : WorldState DstWindowState,
      w'.mem = MemState.ofSingleImmut src dq srcBytes →
      w'.user = ⟨dst, srcBytes, rem, span⟩ →
      (interpWorld dstWindowState w' ∗ scratchF) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab post post onExit
          12 [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64)] := by
    intro w' hMem hUser
    dsimp only [scratchF]; v4_enter; wp_erased_pure
    refine wpOps_load_ptsTo16_frame_erased (a := ab 0 + 80#64) (bs := qFirst)
      (by simp only [envGet, ab128_add_neg48]; rfl) hqFirst_len ?_
    wp_erased_pure
    refine wpOps_load_ptsTo16_frame_erased (a := ab 0 + 64#64) (bs := qLast)
      (by simp only [envGet]; rfl) hqLast_len ?_
    refine uninit_store_dst hUser (off := 0) (bv64_add_zero_off dst) (hCont := ?_)
    wp_erased_pure
    refine uninit_store_dst rfl (off := n.toNat - 16)
      (by simp only [envGet, List.getD_cons_zero, hlast_bv]) (hCont := ?_)
    simp only [wpOps]; refine wpTerm_ret_erased (A := arm64V4Arch) ?_
    have hlo0 : min (min rem 0) (n.toNat - 16) = 0 := by omega
    have hhiN : max (max span (0 + MemW.w128.bytes)) (n.toNat - 16 + MemW.w128.bytes) = srcBytes.length := by
      simp only [MemW.bytes]; omega
    simp_env
    refine uninit_finish_of_dstWorld_bupd hMem (by simp only [WorldState.withUser, hlo0, hhiN]) hAbBnd ?_
    refine Entails.trans
      (Q := ptsTo (ab 0 + 80#64) .full qFirst ∗ ptsTo (ab 0 + 64#64) .full qLast ∗
        (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 96#64) 32))
      (by sep_perm) (reclaim_2slots_bupd hqFirst_len hqLast_len ?_)
    rw [uninit128_split_d1]
  -- Block 9 prologue → Block 10 → Block 11 loop.
  have hSplit : ptsToUninit (ab 0) 128 =
      ((ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
        (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 96#64) 32)) ∗ emp) := by
    rw [uninit128_split_d1, sepConj_emp]
  rw [hSplit]
  v4_enter; wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := 0) (bv64_add_zero_off src)
    (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := n.toNat - 16)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0 + 80#64)
    (by simp only [envGet, ab128_add_neg48]; rfl) ?_
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0 + 64#64)
    (by simp only [envGet]; rfl) ?_
  wp_erased_pure; simp only [wpOps]
  refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun hT => ?_) (fun _ => ?_)
  · exfalso; have hbv := bv64_ofNat_beq_false hcnt_lt (by decide) (by omega : cnt ≠ 0)
    simp_cmp hT; simp only [hcnt_bv, hbv] at hT; exact Bool.false_ne_true hT
  · have hEnc1 := Val.encodeLE_decodeLE .w128 hqFirst_len
    have hEnc2 := Val.encodeLE_decodeLE .w128 hqLast_len
    simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ, MemW.bytes] at hEnc1 hEnc2 ⊢
    v4_enter; wp_erased_pure; simp only [wpOps]
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    have hd0 : ((n + dst) &&& 18446744073709551600#64) - 16#64 =
        dst + BitVec.ofNat 64 (rem + 16 * (cnt - 1)) := by
      rw [hend_bv, bv64_add_sub_ofNat (c := 16) (by omega)]; congr 2; omega
    rw [hEnc1, hEnc2]
    simp_env; simp only [hcnt_bv, hd0, bv64_add_sub_left]
    change _ ⊢ _
    refine Entails.trans (Q := interpWorld dstWindowState w0 ∗ scratchF)
      (by dsimp only [scratchF]; sep_perm) ?_
    refine hLoop _ w0 scratchF ⟨cnt, hcnt_pos, Nat.le_refl cnt, rfl, rfl, by dsimp only [w0]; rw [hspan_eq]⟩ ?_
    intro b exitArgs w' _ ⟨hb, hArgs, hMem, hUser⟩
    subst hb; subst hArgs
    exact hBlk12 w' hMem hUser

private theorem memmove_uninit_d2
    {dq : Dfrac} {srcBytes : List (BitVec 8)} {dst src n : BitVec 64}
    (hlen : srcBytes.length = n.toNat) (hsrc_le : src.toNat + n.toNat ≤ 2 ^ 64)
    (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128) (hn_ge : 64 ≤ n.toNat) :
    let head := 16 - src.toNat % 16
    let w0 : WorldState DstWindowState := ⟨MemState.ofSingleImmut src dq srcBytes, ⟨dst, srcBytes, head, head⟩⟩
    (interpWorld dstWindowState w0 ∗ ptsToUninit (ab 0) 128) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
        (uninitPost dq srcBytes dst src n ab) (uninitPost dq srcBytes dst src n ab)
        onExit 13 [.int .w64 dst, .int .w64 src, .int .w64 n, .int .w64 (ab 0 + 128#64)] := by
  intro head w0
  have hn_lt : n.toNat < 2 ^ 64 := n.isLt
  have hlen64 : srcBytes.length ≤ 2 ^ 64 := by omega
  have hsrc_nw : src.toNat + srcBytes.length ≤ 2 ^ 64 := by omega
  let cnt := (n.toNat - head) / 16
  have hhead_lo : 1 ≤ head := by omega
  have hhead_hi : head ≤ 16 := by omega
  have hcnt_pos : 1 ≤ cnt := by omega
  have hlast_bv : n - 16#64 = BitVec.ofNat 64 (n.toNat - 16) := bv64_sub_nat (c := 16) (by omega)
  have hhead_bv : 16#64 - (src &&& 15#64) = BitVec.ofNat 64 head := d2_head_eq src
  have hrem_bv : n - BitVec.ofNat 64 head = BitVec.ofNat 64 (n.toNat - head) := bv64_sub_nat (c := head) (by omega)
  have hcnt_bv : BitVec.ofNat 64 (n.toNat - head) >>> 4 = BitVec.ofNat 64 cnt :=
    lsr4_ofNat_eq (by omega)
  let qFirst := readSlice srcBytes 0 16
  let qLast := readSlice srcBytes (n.toNat - 16) 16
  have hqFirst_len : qFirst.length = 16 := readSlice_length (by omega)
  have hqLast_len : qLast.length = 16 := readSlice_length (by omega)
  let post := uninitPost dq srcBytes dst src n ab
  let scratchF : SepProp :=
    (ptsTo (ab 0 + 96#64) .full qFirst ∗ ptsTo (ab 0 + 112#64) .full qLast ∗
      ptsToUninit (ab 0) 96) ∗ emp
  -- Block 14 → Block 15 forward loop via `RegionLiftTerm` (`regionLiftTerm_loop` over `WorldState DstWindowState`).
  let loopInv : List Val → WorldState DstWindowState → Prop := fun largs w =>
    ∃ r : Nat,
      1 ≤ r ∧ r ≤ cnt ∧
      largs = [.int .w64 dst, .int .w64 src, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64),
               .int .w64 (BitVec.ofNat 64 (head + 16 * (cnt - r))),
               .int .w64 (BitVec.ofNat 64 r)] ∧
      w.mem = MemState.ofSingleImmut src dq srcBytes ∧
      w.user = ⟨dst, srcBytes, head, head + 16 * (cnt - r)⟩
  let loopMeas : List Val → WorldState DstWindowState → Nat := fun largs _ =>
    (largs.getD 5 (.int .w64 0#64)).as64.toNat
  let exitPost : RegionPost DstWindowState := fun b exitArgs w' =>
    b = 15 ∧
    exitArgs = [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64)] ∧
    w'.mem = MemState.ofSingleImmut src dq srcBytes ∧
    w'.user = ⟨dst, srcBytes, head, head + 16 * cnt⟩
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab post post onExit
      dstWindowState { entry := 14, bodyBlocks := [14], exits := [15] } loopInv exitPost :=
    regionLiftTerm_loop loopInv loopMeas exitPost fun m => by
      v4_region_single_l2
      intro largs w F ⟨⟨r, hr_lo, hr_hi, hlargs, hMem, hUser⟩, hm⟩ hExit
      subst hlargs
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      have hr_lt : r < 2 ^ 64 := by omega
      have hm_eq : r = m := by
        simp only [loopMeas, List.getD_cons_succ, List.getD_cons_zero, Val.as64,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt] at hm
        exact hm
      let off := head + 16 * (cnt - r)
      v4_pure
      refine wpOps_load_singleImmut_world_erased hMem (off := off) rfl
        (by simp only [MemW.bytes]; omega) hsrc_nw ?_
      v4_pure
      refine uninit_store_dst hUser (off := off) rfl (hCont := ?_)
      v4_pure; simp only [wpOps]
      have hmin : min head off = head := by omega
      have hmax : max (head + 16 * (cnt - r)) (off + MemW.w128.bytes) = off + 16 := by
        simp only [MemW.bytes, off]; omega
      refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun hT => ?_) (fun hF => ?_)
      · have hne : r ≠ 1 := by intro h1; subst h1; simp_cmp hT; exact Bool.false_ne_true hT
        have hr_sub : BitVec.ofNat 64 r - 1#64 = BitVec.ofNat 64 (r - 1) :=
          bv64_sub_eq_ofNat (c := 1) (by omega)
        have hoff_next : BitVec.ofNat 64 (head + 16 * (cnt - r)) + 16#64 =
            BitVec.ofNat 64 (head + 16 * (cnt - (r - 1))) := by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
          congr 1; omega
        simp_env; simp only [hr_sub, hoff_next]
        refine hExit 14 _ _ (by simp) (Or.inl ⟨rfl, ?_, ?_⟩)
        · refine ⟨r - 1, by omega, by omega, rfl, hMem, ?_⟩
          dsimp only [WorldState.withUser]
          rw [hmin, hmax, show off + 16 = head + 16 * (cnt - (r - 1)) by omega]
        · simp only [loopMeas, List.getD_cons_succ, List.getD_cons_zero, Val.as64,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r - 1 < 2 ^ 64 by omega)]
          omega
      · have hr1 : r = 1 := by
          by_cases h1 : r = 1
          · exact h1
          · exfalso; have hbv := bv64_ofNat_beq_false hr_lt (by decide) h1
            simp_cmp hF; simp only [bne, hbv] at hF; exact Bool.noConfusion hF
        simp_env
        refine hExit 15 _ _ (by simp) (Or.inr ⟨by simp, rfl, rfl, hMem, ?_⟩)
        dsimp only [WorldState.withUser]
        rw [hmin, hmax, show off + 16 = head + 16 * cnt by omega]
  -- Block 15 epilogue over `WorldState DstWindowState`.
  have hBlk15 : ∀ w' : WorldState DstWindowState,
      w'.mem = MemState.ofSingleImmut src dq srcBytes →
      w'.user = ⟨dst, srcBytes, head, head + 16 * cnt⟩ →
      (interpWorld dstWindowState w' ∗ scratchF) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab post post onExit
          15 [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64)] := by
    intro w' hMem hUser
    dsimp only [scratchF]; v4_enter; wp_erased_pure
    refine wpOps_load_ptsTo16_frame_erased (a := ab 0 + 96#64) (bs := qFirst)
      (by simp only [envGet, ab128_add_neg32]; rfl) hqFirst_len ?_
    wp_erased_pure
    refine wpOps_load_ptsTo16_frame_erased (a := ab 0 + 112#64) (bs := qLast)
      (by simp only [envGet, ab128_add_neg16]; rfl) hqLast_len ?_
    wp_erased_pure
    refine uninit_store_dst hUser (off := n.toNat - 16)
      (by simp only [envGet, List.getD_cons_zero, hlast_bv]) (hCont := ?_)
    refine uninit_store_dst rfl (off := 0) (bv64_add_zero_off dst) (hCont := ?_)
    simp only [wpOps]; refine wpTerm_ret_erased (A := arm64V4Arch) ?_
    have hlo0 : min (min head (n.toNat - 16)) 0 = 0 := by omega
    have hhiN : max (max (head + 16 * cnt) (n.toNat - 16 + MemW.w128.bytes)) (0 + MemW.w128.bytes) =
        srcBytes.length := by simp only [MemW.bytes]; omega
    simp_env
    refine uninit_finish_of_dstWorld_bupd hMem (by simp only [WorldState.withUser, hlo0, hhiN]) hAbBnd ?_
    refine Entails.trans
      (Q := ptsTo (ab 0 + 96#64) .full qFirst ∗ ptsTo (ab 0 + 112#64) .full qLast ∗
        ptsToUninit (ab 0) 96)
      (by sep_perm) (reclaim_2slots_bupd hqFirst_len hqLast_len ?_)
    rw [uninit128_split_d2]
  -- Block 13 prologue → Block 14 loop.
  have hSplit : ptsToUninit (ab 0) 128 =
      ((ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 16 ∗
        ptsToUninit (ab 0) 96) ∗ emp) := by
    rw [uninit128_split_d2, sepConj_emp]
  rw [hSplit]
  v4_enter; wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := 0) (bv64_add_zero_off src)
    (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  wp_erased_pure
  refine wpOps_load_singleImmut_world_erased rfl (off := n.toNat - 16)
    (by simp only [envGet, List.getD_cons_zero, hlast_bv]) (by simp only [MemW.bytes]; omega) hsrc_nw ?_
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0 + 96#64)
    (by simp only [envGet, ab128_add_neg32]; rfl) ?_
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0 + 112#64)
    (by simp only [envGet, ab128_add_neg16]; rfl) ?_
  simp only [wpOps]; refine wpTerm_br_erased (A := arm64V4Arch) ?_
  have hEnc1 := Val.encodeLE_decodeLE .w128 hqFirst_len
  have hEnc2 := Val.encodeLE_decodeLE .w128 hqLast_len
  simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, MemW.bytes] at hEnc1 hEnc2 ⊢
  rw [hEnc1, hEnc2]
  have h16z : BitVec.zeroExtend W.w64.bits 16#32 = 16#64 := rfl
  simp_env; simp only [h16z, hhead_bv, hrem_bv, hcnt_bv]
  change _ ⊢ _
  refine Entails.trans (Q := interpWorld dstWindowState w0 ∗ scratchF)
    (by dsimp only [scratchF]; sep_perm) ?_
  have hhead0 : head + 16 * (cnt - cnt) = head := by simp
  refine hLoop _ w0 scratchF ⟨cnt, hcnt_pos, Nat.le_refl cnt, by simp only [hhead0], rfl,
    by dsimp only [w0]; rw [hhead0]⟩ ?_
  intro b exitArgs w' _ ⟨hb, hArgs, hMem, hUser⟩
  subst hb; subst hArgs
  exact hBlk15 w' hMem hUser

end Helpers

/-! ## Closed `RegionLiftTerm` (`Origins` + `WorldState UninitBuf`) & `AbiCallOk` Theorem -/

private def uninitEntrySpec : ShallowState (UninitBuf × UninitBuf) SepProp :=
  ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep) uninitBufState uninitBufState

private def uninitPre (dq : Dfrac) (srcBytes : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (args : List Val) (w : WorldState (UninitBuf × UninitBuf)) : Prop :=
  ∃ dst src n : BitVec 64,
    args = [.int .w64 dst, .int .w64 src, .int .w64 n] ∧
    srcBytes.length = n.toNat ∧
    dst.toNat + n.toNat ≤ 2 ^ 64 ∧
    src.toNat + n.toNat ≤ 2 ^ 64 ∧
    (ab 0).toNat ≤ 2 ^ 64 - 128 ∧
    w.mem = MemState.ofSingleImmut src dq srcBytes ∧
    w.user = (⟨dst, n.toNat⟩, ⟨ab 0, 128⟩)

private theorem zigMemmove_uninit_regionLiftTerm
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (dq : Dfrac) (srcBytes : List (BitVec 8)) (args : List Val) (ab : AllocaId → BitVec 64) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
      (fun rets => |==> (allocaRes zigMemmove_l2.allocas ab ∗
        (zigMemmoveUninitV4Spec dq srcBytes).post args rets))
      (fun rets => |==> (allocaRes zigMemmove_l2.allocas ab ∗
        (zigMemmoveUninitV4Spec dq srcBytes).post args rets))
      onExit uninitEntrySpec
      { entry := 0, bodyBlocks := List.range 16, exits := [] }
      (fun args' w => args' = args ∧ uninitPre dq srcBytes ab args' w)
      (fun _ _ _ => False) := by
  intro args' w F ⟨hEqArgs, dst, src, n, hArgs, hlen, hdst_le, hsrc_le, hAbBnd, hMem, hUser⟩ _
  subst hEqArgs; subst hArgs
  have hlen64 : srcBytes.length ≤ 2 ^ 64 := by omega
  have hToDstWindow : ∀ (k : Nat), k ≤ srcBytes.length →
      (interpWorld uninitEntrySpec w ∗ F) ⊢
        (interpWorld dstWindowState ⟨MemState.ofSingleImmut src dq srcBytes, ⟨dst, srcBytes, k, k⟩⟩ ∗
          ptsToUninit (ab 0) 128) := by
    intro k hk
    simp only [interpWorld, uninitEntrySpec, ShallowState.prod, uninitBufState, dstWindowState,
      ipm_atomsep_sepConj, hMem, hUser]
    refine Entails.trans (sepConj_elim_left _ F) ?_
    rw [← hlen, dstWindow_empty dst srcBytes hk hlen64]
    sep_perm
  change arm64V4Arch.logic.Entails _
    (wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
      (uninitPost dq srcBytes dst src n ab) (uninitPost dq srcBytes dst src n ab)
      onExit 0 [.int .w64 dst, .int .w64 src, .int .w64 n])
  v4_enter; wp_erased_pure; simp only [wpOps]
  refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun hgt15 => ?_) (fun hle15 => ?_)
  · have hn_ge16 : 16 ≤ n.toNat := by
      simp_cmp hgt15; simp only [BitVec.ult_iff_toNat_lt] at hgt15; change 15 < n.toNat at hgt15; omega
    simp_env; v4_enter; wp_erased_pure; simp only [wpOps]
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun hgt63 => ?_) (fun hle63 => ?_)
    · have hn_ge64 : 64 ≤ n.toNat := by
        simp_cmp hgt63; simp only [BitVec.ult_iff_toNat_lt] at hgt63; change 63 < n.toNat at hgt63; omega
      simp_env; v4_enter; wp_erased_pure; simp only [wpOps]
      refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun _ => ?_) (fun _ => ?_)
      · simp_env
        exact Entails.trans (hToDstWindow (16 - src.toNat % 16) (by omega))
          (memmove_uninit_d2 hlen hsrc_le hAbBnd hn_ge64)
      · simp_env
        exact Entails.trans (hToDstWindow (n.toNat - (dst.toNat + n.toNat) % 16) (by omega))
          (memmove_uninit_d1 hlen hdst_le hsrc_le hAbBnd hn_ge64)
    · have hn_le63 : n.toNat ≤ 63 := by
        simp_cmp hle63; simp only [BitVec.ult, decide_eq_false_iff_not] at hle63; change ¬ (63 < n.toNat) at hle63; omega
      simp_env
      exact Entails.trans (hToDstWindow 0 (by omega))
        (memmove_uninit_blk5 hlen hsrc_le hAbBnd hn_ge16 hn_le63)
  · have hn_le15 : n.toNat ≤ 15 := by
      simp_cmp hle15; simp only [BitVec.ult, decide_eq_false_iff_not] at hle15; change ¬ (15 < n.toNat) at hle15; omega
    simp_env; v4_enter; wp_erased_pure; simp only [wpOps]
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun hgt3 => ?_) (fun hle3 => ?_)
    · have hn_ge4 : 4 ≤ n.toNat := by
        simp_cmp hgt3; simp only [BitVec.ult_iff_toNat_lt] at hgt3; change 3 < n.toNat at hgt3; omega
      simp_env
      exact Entails.trans (hToDstWindow 0 (by omega))
        (memmove_uninit_blk6 hlen hsrc_le hAbBnd hn_ge4 hn_le15)
    · have hn_le3 : n.toNat ≤ 3 := by
        simp_cmp hle3; simp only [BitVec.ult, decide_eq_false_iff_not] at hle3; change ¬ (3 < n.toNat) at hle3; omega
      simp_env; v4_enter; wp_erased_pure; simp only [wpOps]
      refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun heq0 => ?_) (fun hne0 => ?_)
      · have hn0 : n.toNat = 0 := by
          simp_cmp heq0; simp only [beq_iff_eq] at heq0; rw [heq0]; rfl
        have hlen0 : srcBytes.length = 0 := by omega
        simp_env
        refine Entails.trans (hToDstWindow 0 (by omega)) ?_
        exact memmove_uninit_blk7 rfl (by simp only [hlen0]) hAbBnd
      · have hn_ge1 : 1 ≤ n.toNat := by
          simp_cmp hne0; simp only [beq_eq_false_iff_ne] at hne0
          have : n.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h); omega
        simp_env
        exact Entails.trans (hToDstWindow 0 (by omega))
          (memmove_uninit_blk3 hlen hsrc_le hAbBnd hn_ge1 hn_le3)

public section

/-- Arbitrary-`CodeAtom` `AbiCallOk` proof for disjoint uninitialized `memmove` lifted directly
    from `Origins` (`MemState.ofSingleImmut`) + `WorldState UninitBuf` + `RegionLiftTerm`
    (`abiCallOk_of_regionLiftTerm_noTpidr_args`). -/
theorem zigMemmove_uninit_v4_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dq : Dfrac) (srcBytes : List (BitVec 8))
    (hMatch : matchesNoRelocAtom u_zigMemmoveAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (V4CallSpec.toAbiSpec tplCc3_1 144 (zigMemmoveUninitV4Spec dq srcBytes)) := by
  let ctx := CodeAtomLoaded atom pl
  let pl' := constAtomAddrPlacement atom.id pl
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) zigMemmove_ccTable
  have hCodeCanon : ctx ⊢ CodeAtomLoaded u_zigMemmoveAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  have hVen : ctx ⊢ AtomVeneersLoaded u_zigMemmoveAtom pl' :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower := zigMemmove_lowerSound onExit pl' ctx envCtx hCodeCanon hVen
  have hAbi : AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (V4CallSpec.toAbiSpec zigMemmove_cc
        (zigMemmove_hints.frameSize + zigMemmove_hints.maxCalleeStack)
        (zigMemmoveUninitV4Spec dq srcBytes)) := by
    refine abiCallOk_of_regionLiftTerm_noTpidr_args
      (U := UninitBuf × UninitBuf) (stSpec := uninitEntrySpec)
      (rv := { entry := 0, bodyBlocks := List.range 16, exits := [] })
      (pre := fun args0 ab args' w => args' = args0 ∧ uninitPre dq srcBytes ab args' w)
      (exitPost := fun _ _ _ => False)
      rfl rfl hLower ?_ (fun args ab => zigMemmove_uninit_regionLiftTerm dq srcBytes args ab)
    · intro args ab
      dsimp only [zigMemmoveUninitV4Spec]
      split
      · rename_i dst src n
        rw [show zigMemmove_l2.allocas = [{ size := 128, align := 16 }] from rfl,
            allocaRes_single_128]
        refine Entails.trans
          (Q := ⌜srcBytes.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧
              src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
            (⌜(ab 0).toNat ≤ 2 ^ 64 - 128⌝ ∗
              (ptsTo src dq srcBytes ∗ (ptsToUninit dst n.toNat ∗ ptsToUninit (ab 0) 128))))
          (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hlen, hdst_le, hsrc_le⟩ => ?_
        refine pure_sepConj_elim_left fun hAbBnd => ?_
        let w0 : WorldState (UninitBuf × UninitBuf) :=
          ⟨MemState.ofSingleImmut src dq srcBytes, (⟨dst, n.toNat⟩, ⟨ab 0, 128⟩)⟩
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left
          ⟨rfl, dst, src, n, rfl, hlen, hdst_le, hsrc_le, hAbBnd, rfl, rfl⟩ ?_
        simp only [interpWorld, uninitEntrySpec, ShallowState.prod, uninitBufState,
          ipm_atomsep_sepConj, w0, interp_ofSingleImmut]
        exact Entails.refl _
      · exact pure_sepConj_elim_left False.elim
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

end

end VerifiedLibraries.Musl.Proofs
