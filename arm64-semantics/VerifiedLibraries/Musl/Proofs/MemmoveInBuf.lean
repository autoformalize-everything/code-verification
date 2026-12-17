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
# Overlapping Single-Buffer Shallow `FlatFallback` + `RegionLiftTerm` Proof (`VerifiedLibraries.Musl.Proofs.MemmoveInBuf`)

Verifies arbitrary overlapping or non-overlapping shifts `(dstOff, srcOff, n)` inside a single
buffer `ptsTo buf .full bufBytes` against the out-of-source generated V4 certificate
`VerifiedLibraries.Musl.Generated.MemmoveV4` (`zigMemmove_lowerSound`, `NoTpidr`):
1. Enters in `Origins` (`MemState.ofSingleMut buf bufBytes`) paired with `WorldState UninitBuf`
   (the 128-byte scratch alloca) via `abiCallOk_of_regionLiftTerm_noTpidr`.
2. Drops the mutable buffer origin to `FlatSlab` via `FlatFallback` (`interp_origin_to_flat_sep`).
3. Runs all six paths (`n = 0`, `1..3`, `4..15`, `16..63`, forward `D2` loop via
   `regionLiftTerm_loop`, backward `D1` loop via `regionLiftTerm_loop`) over `WorldState FlatSlab`
   using `wpOps_load_slab_erased`, `wpOps_store_slab_erased`, and `FlatSlab.toBytes_writeRange`.
4. Restores the updated `FlatSlab` back into `Origins` via `interp_flat_to_origin_sep`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Proofs

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.MemmoveV4

public section

@[expose] def zigMemmoveInBufV4Spec (buf : BitVec 64) (bufBytes : List (BitVec 8))
    (dstOff srcOff : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜dst = buf + BitVec.ofNat 64 dstOff ∧
          src = buf + BitVec.ofNat 64 srcOff ∧
          dstOff + n.toNat ≤ bufBytes.length ∧
          srcOff + n.toNat ≤ bufBytes.length ∧
          buf.toNat + bufBytes.length ≤ 2 ^ 64⌝ ∗
        ptsTo buf .full bufBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 _, .int .w64 n], [.int .w64 ret] =>
        ptsTo buf .full
          (AtomSep.Pure.writeSlice bufBytes dstOff
            (AtomSep.Pure.readSlice bufBytes srcOff n.toNat)) ∗
        ⌜ret = dst⌝
    | _, _ => ⌜False⌝

end

/-! ## Private `FlatSlab` / `Origins` / `RegionLiftTerm` Helpers -/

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

private abbrev inbufPost (buf dst src n : BitVec 64) (bufBytes : List (BitVec 8))
    (dstOff srcOff : Nat) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets => |==> (allocaRes zigMemmove_l2.allocas ab ∗
    (zigMemmoveInBufV4Spec buf bufBytes dstOff srcOff).post
      [.int .w64 dst, .int .w64 src, .int .w64 n] rets)

private theorem interp_singleMut_writeOrigin (buf : BitVec 64) (bufBytes newBs : List (BitVec 8)) :
    interp (L := AtomSep.IPM.instIpmLogicAtomSep)
        ((MemState.ofSingleMut buf bufBytes).writeOrigin 0 newBs) =
      ptsTo buf .full newBs := by
  have ho : (MemState.ofSingleMut buf bufBytes).origins[0]? =
      some (some ⟨.mut, ⟨buf, bufBytes.length⟩⟩) := rfl
  rw [interp_writeOrigin_eq (L := AtomSep.IPM.instIpmLogicAtomSep) ho newBs]
  simp only [MemState.free, MemState.ofSingleMut, List.set, interp, interpFrom, Kind.dq,
    ipm_atomsep_sepConj, ipm_atomsep_emp, ipm_atomsep_ptsTo, sepConj_emp]

/-- Convert an updated `WorldState FlatSlab` back into `Origins` via `interp_flat_to_origin_sep`
    and discharge `inbufPost` with a `|==>` alloca-reclamation entailment. -/
private theorem inbuf_finish_of_flatWorld_bupd {buf dst src n : BitVec 64}
    {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    {w : WorldState FlatSlab} {F : SepProp}
    (hMem : w.mem = (MemState.ofSingleMut buf bufBytes).free 0)
    (hBase : w.user.base = buf)
    (hBytes : w.user.toBytes = writeSlice bufBytes dstOff (readSlice bufBytes srcOff n.toNat))
    (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128)
    (hAlloca : F ⊢ |==> ptsToUninit (ab 0) 128) :
    (interpWorld flatSlabState w ∗ F) ⊢
      inbufPost buf dst src n bufBytes dstOff srcOff ab [.int .w64 dst] := by
  have ho : (MemState.ofSingleMut buf bufBytes).origins[0]? =
      some (some ⟨.mut, ⟨buf, bufBytes.length⟩⟩) := rfl
  have hToOrig : interpWorld flatSlabState w ⊢
      ptsTo buf .full (writeSlice bufBytes dstOff (readSlice bufBytes srcOff n.toNat)) := by
    simp only [interpWorld, flatSlabState, ipm_atomsep_sepConj, hMem]
    refine Entails.trans (by sep_perm)
      (Entails.trans (interp_flat_to_origin_sep ho rfl w.user hBase) ?_)
    rw [interp_singleMut_writeOrigin, hBytes]
    exact Entails.refl _
  refine Entails.trans (bupd_sep_pair (Entails.trans hToOrig (bupd_intro _)) hAlloca) (bupd_mono ?_)
  dsimp only [zigMemmoveInBufV4Spec]
  rw [show zigMemmove_l2.allocas = [{ size := 128, align := 16 }] from rfl, allocaRes_single_128]
  refine Entails.trans
    (Q := ⌜(ab 0).toNat ≤ 2 ^ 64 - 128⌝ ∗ ⌜dst = dst⌝ ∗
      (ptsTo buf .full _ ∗ ptsToUninit (ab 0) 128))
    (pure_sepConj_intro_left hAbBnd (pure_sepConj_intro_left rfl Entails.rfl)) ?_
  sep_perm

private theorem inbuf_finish_of_flatWorld {buf dst src n : BitVec 64}
    {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    {w : WorldState FlatSlab}
    (hMem : w.mem = (MemState.ofSingleMut buf bufBytes).free 0)
    (hBase : w.user.base = buf)
    (hBytes : w.user.toBytes = writeSlice bufBytes dstOff (readSlice bufBytes srcOff n.toNat))
    (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128) :
    (interpWorld flatSlabState w ∗ ptsToUninit (ab 0) 128) ⊢
      inbufPost buf dst src n bufBytes dstOff srcOff ab [.int .w64 dst] :=
  inbuf_finish_of_flatWorld_bupd hMem hBase hBytes hAbBnd (bupd_intro _)

private theorem flatWorld_load_inbuf
    {mw : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState FlatSlab} {buf : BitVec 64} {bs : List (BitVec 8)} {idx : Nat} {F : SepProp}
    (hBase : w.user.base = buf) (hLen : w.user.len = bs.length) (hBytes : w.user.toBytes = bs)
    (hAddr : (envGet env addrVar).as64 = buf + BitVec.ofNat 64 idx)
    (hBnd : idx + mw.bytes ≤ bs.length)
    (hCont : (interpWorld flatSlabState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (Val.decodeLE mw (readSlice bs idx mw.bytes) :: env) k) :
    (interpWorld flatSlabState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load mw addrVar :: rest) env k := by
  refine wpOps_load_flatWorld_erased (off := idx) (by rw [hBase]; exact hAddr) (by omega) ?_
  rw [hBytes]; exact hCont

private theorem flatWorld_store_window
    {mw : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState FlatSlab} {buf : BitVec 64} {bufBytes : List (BitVec 8)}
    {dstOff srcOff lo hi off : Nat} {F : SepProp}
    (hBase : w.user.base = buf) (hLen : w.user.len = bufBytes.length)
    (hBytes : w.user.toBytes = InBufWindow bufBytes dstOff srcOff lo hi)
    (hAddr : (envGet env addrVar).as64 = buf + BitVec.ofNat 64 (dstOff + off))
    (hVal : envGet env valVar = Val.decodeLE mw (readSlice bufBytes (srcOff + off) mw.bytes))
    (hBnds : lo ≤ hi ∧ dstOff + hi ≤ bufBytes.length ∧ srcOff + hi ≤ bufBytes.length ∧
      dstOff + off + mw.bytes ≤ bufBytes.length ∧ srcOff + off + mw.bytes ≤ bufBytes.length ∧
      off ≤ hi ∧ lo ≤ off + mw.bytes)
    (hCont : ∀ s' : FlatSlab,
      s'.base = buf → s'.len = bufBytes.length →
      s'.toBytes = InBufWindow bufBytes dstOff srcOff (min lo off) (max hi (off + mw.bytes)) →
      (interpWorld flatSlabState (w.withUser s') ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (interpWorld flatSlabState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store mw addrVar valVar :: rest) env k := by
  obtain ⟨hlo_hi, hdst_hi, hsrc_hi, hdst_off, hsrc_off, htouch1, htouch2⟩ := hBnds
  refine wpOps_store_flatWorld_erased (off := dstOff + off) (by rw [hBase]; exact hAddr)
    (by omega) ?_
  have hEnc : Val.encodeLE mw (envGet env valVar) = readSlice bufBytes (srcOff + off) mw.bytes := by
    rw [hVal]; exact Val.encodeLE_decodeLE mw (readSlice_length hsrc_off)
  refine hCont _ hBase hLen ?_
  rw [hEnc]
  exact flatSlab_toBytes_writeRange_inBufWindow hBytes hLen hlo_hi hdst_hi hsrc_hi
    hdst_off hsrc_off htouch1 htouch2

/-! ## Per-Path `FlatSlab` Proofs (`Block 7`, `1..3`, `4..15`, `16..63`, `D2`, `D1`) -/

private theorem zigMemmove_inbuf_blk7
    {buf dst src n : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    {w : WorldState FlatSlab}
    (hMem : w.mem = (MemState.ofSingleMut buf bufBytes).free 0)
    (hBase : w.user.base = buf)
    (hBytes : w.user.toBytes = writeSlice bufBytes dstOff (readSlice bufBytes srcOff n.toNat))
    (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128) :
    (interpWorld flatSlabState w ∗ ptsToUninit (ab 0) 128) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
        (inbufPost buf dst src n bufBytes dstOff srcOff ab)
        (inbufPost buf dst src n bufBytes dstOff srcOff ab) onExit 7 [.int .w64 dst] := by
  wp_erased_steps
  exact inbuf_finish_of_flatWorld hMem hBase hBytes hAbBnd

private theorem zigMemmove_inbuf_blk3
    {buf dst src n : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    {w : WorldState FlatSlab}
    (hMem : w.mem = (MemState.ofSingleMut buf bufBytes).free 0)
    (hBase : w.user.base = buf) (hLen : w.user.len = bufBytes.length)
    (hBytes : w.user.toBytes = bufBytes) (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128)
    (hdst : dst = buf + BitVec.ofNat 64 dstOff) (hsrc : src = buf + BitVec.ofNat 64 srcOff)
    (hdst_bnd : dstOff + n.toNat ≤ bufBytes.length) (hsrc_bnd : srcOff + n.toNat ≤ bufBytes.length)
    (hn_lo : 1 ≤ n.toNat) (hn_hi : n.toNat ≤ 3) :
    (interpWorld flatSlabState w ∗ ptsToUninit (ab 0) 128) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
        (inbufPost buf dst src n bufBytes dstOff srcOff ab)
        (inbufPost buf dst src n bufBytes dstOff srcOff ab)
        onExit 3 [.int .w64 dst, .int .w64 src, .int .w64 n] := by
  have hhalf : n >>> 1 = BitVec.ofNat 64 (n.toNat / 2) := bv64_lsr1_fin64 (by omega)
  have hn1 : n - 1#64 = BitVec.ofNat 64 (n.toNat - 1) := bv64_sub_nat (c := 1) (by omega)
  have hInit : w.user.toBytes = InBufWindow bufBytes dstOff srcOff 0 0 := by
    rw [hBytes, inBufWindow_empty]
  v4_enter; wp_erased_pure
  refine flatWorld_load_inbuf hBase hLen hBytes (idx := srcOff + 0)
    (by simp only [envGet, hsrc, Nat.add_zero]; rfl) (by simp only [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine flatWorld_load_inbuf hBase hLen hBytes (idx := srcOff + (n.toNat - 1))
    (by simp only [envGet, hsrc, hn1, bv64_off_add]; rfl) (by simp only [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine flatWorld_load_inbuf hBase hLen hBytes (idx := srcOff + n.toNat / 2)
    (by simp only [envGet, hsrc, hhalf, bv64_off_add]; rfl) (by simp only [MemW.bytes]; omega) ?_
  refine flatWorld_store_window hBase hLen hInit (off := 0)
    (by simp only [envGet, hdst, Nat.add_zero]; rfl) rfl (by simp only [MemW.bytes]; omega)
    fun s1 hB1 hL1 hBy1 => ?_
  wp_erased_pure
  refine flatWorld_store_window hB1 hL1 hBy1 (off := n.toNat / 2)
    (by simp only [envGet, hdst, hhalf, bv64_off_add]; rfl) rfl (by simp only [MemW.bytes]; omega)
    fun s2 hB2 hL2 hBy2 => ?_
  wp_erased_pure
  refine flatWorld_store_window hB2 hL2 hBy2 (off := n.toNat - 1)
    (by simp only [envGet, hdst, hn1, bv64_off_add]; rfl) rfl (by simp only [MemW.bytes]; omega)
    fun s3 hB3 _ hBy3 => ?_
  wp_erased_steps
  have hlo : min (min (min 0 0) (n.toNat / 2)) (n.toNat - 1) = 0 := by omega
  have hhi : max (max (max 0 (0 + MemW.w8.bytes)) (n.toNat / 2 + MemW.w8.bytes))
      (n.toNat - 1 + MemW.w8.bytes) = n.toNat := by simp only [MemW.bytes]; omega
  rw [hlo, hhi, inBufWindow_full] at hBy3
  exact inbuf_finish_of_flatWorld hMem hB3 hBy3 hAbBnd

private theorem zigMemmove_inbuf_blk6
    {buf dst src n : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    {w : WorldState FlatSlab}
    (hMem : w.mem = (MemState.ofSingleMut buf bufBytes).free 0)
    (hBase : w.user.base = buf) (hLen : w.user.len = bufBytes.length)
    (hBytes : w.user.toBytes = bufBytes) (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128)
    (hdst : dst = buf + BitVec.ofNat 64 dstOff) (hsrc : src = buf + BitVec.ofNat 64 srcOff)
    (hdst_bnd : dstOff + n.toNat ≤ bufBytes.length) (hsrc_bnd : srcOff + n.toNat ≤ bufBytes.length)
    (hn_lo : 4 ≤ n.toNat) (hn_hi : n.toNat ≤ 15) :
    (interpWorld flatSlabState w ∗ ptsToUninit (ab 0) 128) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
        (inbufPost buf dst src n bufBytes dstOff srcOff ab)
        (inbufPost buf dst src n bufBytes dstOff srcOff ab)
        onExit 6 [.int .w64 dst, .int .w64 src, .int .w64 n] := by
  let m4 := ((n.toNat / 2) / 4) * 4; let k4 := n.toNat - 4 - m4
  obtain ⟨hm4_bnd, hk4_bnd, hm4_le4, hk4_le, hmax_le, hn4_le, hmax_eq⟩ := caseB_bounds hn_lo hn_hi
  have hn4 : n - 4#64 = BitVec.ofNat 64 (n.toNat - 4) := bv64_sub_nat (c := 4) (by omega)
  have hm4_bv : (n >>> 1) &&& 4#64 = BitVec.ofNat 64 m4 := bv64_lsr1_and4 (by omega)
  have hk4_bv : (n - 4#64) - ((n >>> 1) &&& 4#64) = BitVec.ofNat 64 k4 := by
    rw [hn4, hm4_bv]; exact bv64_sub_eq_ofNat (n := n.toNat - 4) (c := m4) (by omega)
  have hInit : w.user.toBytes = InBufWindow bufBytes dstOff srcOff 0 0 := by
    rw [hBytes, inBufWindow_empty]
  v4_enter; wp_erased_pure
  refine flatWorld_load_inbuf hBase hLen hBytes (idx := srcOff + 0)
    (by simp only [envGet, hsrc, Nat.add_zero]; rfl) (by simp only [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine flatWorld_load_inbuf hBase hLen hBytes (idx := srcOff + (n.toNat - 4))
    (by simp only [envGet, hsrc, hn4, bv64_off_add]; rfl) (by simp only [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine flatWorld_load_inbuf hBase hLen hBytes (idx := srcOff + m4)
    (by simp only [envGet, hsrc, hm4_bv, bv64_off_add]; rfl) (by simp only [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine flatWorld_load_inbuf hBase hLen hBytes (idx := srcOff + k4)
    (by simp only [envGet, hsrc, hk4_bv, bv64_off_add]; rfl) (by simp only [MemW.bytes]; omega) ?_
  refine flatWorld_store_window hBase hLen hInit (off := 0)
    (by simp only [envGet, hdst, Nat.add_zero]; rfl) rfl (by simp only [MemW.bytes]; omega)
    fun s1 hB1 hL1 hBy1 => ?_
  wp_erased_pure
  refine flatWorld_store_window hB1 hL1 hBy1 (off := m4)
    (by simp only [envGet, hdst, hm4_bv, bv64_off_add]; rfl) rfl (by simp only [MemW.bytes]; omega)
    fun s2 hB2 hL2 hBy2 => ?_
  wp_erased_pure
  refine flatWorld_store_window hB2 hL2 hBy2 (off := k4)
    (by simp only [envGet, hdst, hk4_bv, bv64_off_add]; rfl) rfl (by simp only [MemW.bytes]; omega)
    fun s3 hB3 hL3 hBy3 => ?_
  wp_erased_pure
  refine flatWorld_store_window hB3 hL3 hBy3 (off := n.toNat - 4)
    (by simp only [envGet, hdst, hn4, bv64_off_add]; rfl) rfl (by simp only [MemW.bytes]; omega)
    fun s4 hB4 _ hBy4 => ?_
  simp only [wpOps]; wp_erased_term
  have hlo : min (min (min (min 0 0) m4) k4) (n.toNat - 4) = 0 := by omega
  have hhi : max (max (max (max 0 (0 + MemW.w32.bytes)) (m4 + MemW.w32.bytes))
      (k4 + MemW.w32.bytes)) (n.toNat - 4 + MemW.w32.bytes) = n.toNat := by simp only [MemW.bytes]; omega
  rw [hlo, hhi, inBufWindow_full] at hBy4
  exact zigMemmove_inbuf_blk7 hMem hB4 hBy4 hAbBnd

private theorem zigMemmove_inbuf_blk5
    {buf dst src n : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    {w : WorldState FlatSlab}
    (hMem : w.mem = (MemState.ofSingleMut buf bufBytes).free 0)
    (hBase : w.user.base = buf) (hLen : w.user.len = bufBytes.length)
    (hBytes : w.user.toBytes = bufBytes) (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128)
    (hdst : dst = buf + BitVec.ofNat 64 dstOff) (hsrc : src = buf + BitVec.ofNat 64 srcOff)
    (hdst_bnd : dstOff + n.toNat ≤ bufBytes.length) (hsrc_bnd : srcOff + n.toNat ≤ bufBytes.length)
    (hn_lo : 16 ≤ n.toNat) (hn_hi : n.toNat ≤ 63) :
    (interpWorld flatSlabState w ∗ ptsToUninit (ab 0) 128) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
        (inbufPost buf dst src n bufBytes dstOff srcOff ab)
        (inbufPost buf dst src n bufBytes dstOff srcOff ab)
        onExit 5 [.int .w64 dst, .int .w64 src, .int .w64 n] := by
  let m16 := ((n.toNat / 2) / 16) * 16; let k16 := n.toNat - 16 - m16
  obtain ⟨hm16_bnd, hk16_bnd, hm16_le16, hk16_le, hmax_le, hn16_le, hmax_eq⟩ := caseC_bounds hn_lo hn_hi
  have hn16 : n - 16#64 = BitVec.ofNat 64 (n.toNat - 16) := bv64_sub_nat (c := 16) (by omega)
  have hm16_bv : (n >>> 1) &&& 16#64 = BitVec.ofNat 64 m16 := bv64_lsr1_and16 (by omega)
  have hk16_bv : (n - 16#64) - ((n >>> 1) &&& 16#64) = BitVec.ofNat 64 k16 := by
    rw [hn16, hm16_bv]; exact bv64_sub_eq_ofNat (n := n.toNat - 16) (c := m16) (by omega)
  have hInit : w.user.toBytes = InBufWindow bufBytes dstOff srcOff 0 0 := by
    rw [hBytes, inBufWindow_empty]
  have hSplit : ptsToUninit (ab 0) 128 =
      ((ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
        ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
        ptsToUninit (ab 0 + 64#64) 64) ∗ emp) := by
    rw [uninit128_split_b5, sepConj_emp]
  rw [hSplit]
  v4_enter; wp_erased_pure
  refine flatWorld_load_inbuf hBase hLen hBytes (idx := srcOff + 0)
    (by simp only [envGet, hsrc, Nat.add_zero]; rfl) (by simp only [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine flatWorld_load_inbuf hBase hLen hBytes (idx := srcOff + (n.toNat - 16))
    (by simp only [envGet, hsrc, hn16, bv64_off_add]; rfl) (by simp only [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine flatWorld_load_inbuf hBase hLen hBytes (idx := srcOff + m16)
    (by simp only [envGet, hsrc, hm16_bv, bv64_off_add]; rfl) (by simp only [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine flatWorld_load_inbuf hBase hLen hBytes (idx := srcOff + k16)
    (by simp only [envGet, hsrc, hk16_bv, bv64_off_add]; rfl) (by simp only [MemW.bytes]; omega) ?_
  refine flatWorld_store_window hBase hLen hInit (off := 0)
    (by simp only [envGet, hdst, Nat.add_zero]; rfl) rfl (by simp only [MemW.bytes]; omega)
    fun s1 hB1 hL1 hBy1 => ?_
  wp_erased_pure
  refine flatWorld_store_window hB1 hL1 hBy1 (off := m16)
    (by simp only [envGet, hdst, hm16_bv, bv64_off_add]; rfl) rfl (by simp only [MemW.bytes]; omega)
    fun s2 hB2 hL2 hBy2 => ?_
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0) (by simp only [envGet]; rfl) ?_
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0 + 16#64) (by simp only [envGet]; rfl) ?_
  wp_erased_pure
  refine flatWorld_store_window hB2 hL2 hBy2 (off := k16)
    (by simp only [envGet, hdst, hk16_bv, bv64_off_add]; rfl) rfl (by simp only [MemW.bytes]; omega)
    fun s3 hB3 hL3 hBy3 => ?_
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0 + 32#64) (by simp only [envGet]; rfl) ?_
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0 + 48#64) (by simp only [envGet, base32_add_16]; rfl) ?_
  wp_erased_pure
  refine flatWorld_store_window hB3 hL3 hBy3 (off := n.toNat - 16)
    (by simp only [envGet, hdst, hn16, bv64_off_add]; rfl) rfl (by simp only [MemW.bytes]; omega)
    fun s4 hB4 _ hBy4 => ?_
  simp only [wpOps]; refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  have hlo : min (min (min (min 0 0) m16) k16) (n.toNat - 16) = 0 := by omega
  have hhi : max (max (max (max 0 (0 + MemW.w128.bytes)) (m16 + MemW.w128.bytes))
      (k16 + MemW.w128.bytes)) (n.toNat - 16 + MemW.w128.bytes) = n.toNat := by simp only [MemW.bytes]; omega
  rw [hlo, hhi, inBufWindow_full] at hBy4
  simp_env
  refine inbuf_finish_of_flatWorld_bupd hMem hB4 hBy4 hAbBnd ?_
  refine Entails.trans (Q :=
      ptsTo (ab 0) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (readSlice bufBytes (srcOff + 0) 16))) ∗
      ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (readSlice bufBytes (srcOff + m16) 16))) ∗
      ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (readSlice bufBytes (srcOff + k16) 16))) ∗
      ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (readSlice bufBytes (srcOff + (n.toNat - 16)) 16))) ∗
      ptsToUninit (ab 0 + 64#64) 64)
    (by simp only [MemW.bytes]; sep_perm)
    (reclaim_4slots_bupd (Val.encodeLE_length .w128 _) (Val.encodeLE_length .w128 _)
      (Val.encodeLE_length .w128 _) (Val.encodeLE_length .w128 _) ?_)
  rw [uninit128_split_b5]

private theorem zigMemmove_inbuf_d2
    {buf dst src n : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    {w0 : WorldState FlatSlab}
    (hMem0 : w0.mem = (MemState.ofSingleMut buf bufBytes).free 0)
    (hBase0 : w0.user.base = buf) (hLen0 : w0.user.len = bufBytes.length)
    (hBytes0 : w0.user.toBytes = bufBytes) (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128)
    (hdst : dst = buf + BitVec.ofNat 64 dstOff) (hsrc : src = buf + BitVec.ofNat 64 srcOff)
    (hdst_bnd : dstOff + n.toNat ≤ bufBytes.length) (hsrc_bnd : srcOff + n.toNat ≤ bufBytes.length)
    (hn_ge : 64 ≤ n.toNat) (hle : dstOff ≤ srcOff) :
    (interpWorld flatSlabState w0 ∗ ptsToUninit (ab 0) 128) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
        (inbufPost buf dst src n bufBytes dstOff srcOff ab)
        (inbufPost buf dst src n bufBytes dstOff srcOff ab)
        onExit 13 [.int .w64 dst, .int .w64 src, .int .w64 n, .int .w64 (ab 0 + 128#64)] := by
  let head := 16 - src.toNat % 16; let cnt0 := (n.toNat - head) / 16; let hiEnd := head + 16 * cnt0
  have hhead_lo : 1 ≤ head := by omega
  have hhead_hi : head ≤ 16 := by omega
  have hcnt0_ge : 3 ≤ cnt0 := by omega
  have hhiEnd_lo : n.toNat - 16 ≤ hiEnd := by omega
  have hhiEnd_hi : hiEnd ≤ n.toNat := by omega
  have hn16 : n - 16#64 = BitVec.ofNat 64 (n.toNat - 16) := bv64_sub_nat (c := 16) (by omega)
  have hhead_bv : 16#64 - (src &&& 15#64) = BitVec.ofNat 64 head := d2_head_eq src
  have hrem_bv : n - BitVec.ofNat 64 head = BitVec.ofNat 64 (n.toNat - head) := bv64_sub_nat (c := head) (by omega)
  have hcnt0_bv : BitVec.ofNat 64 (n.toNat - head) >>> 4 = BitVec.ofNat 64 cnt0 :=
    lsr4_ofNat_eq (by have := n.isLt; omega)
  let qFirstBytes := readSlice bufBytes (srcOff + 0) 16
  let qLastBytes := readSlice bufBytes (srcOff + (n.toNat - 16)) 16
  have hqFirst_len : qFirstBytes.length = 16 := readSlice_length (by omega)
  have hqLast_len : qLastBytes.length = 16 := readSlice_length (by omega)
  let post := inbufPost buf dst src n bufBytes dstOff srcOff ab
  let scratchF : SepProp :=
    (ptsTo (ab 0 + 96#64) .full qFirstBytes ∗ ptsTo (ab 0 + 112#64) .full qLastBytes ∗
      ptsToUninit (ab 0) 96) ∗ emp
  -- Block 14 → Block 15 forward loop via `RegionLiftTerm` (`regionLiftTerm_loop` over `WorldState FlatSlab`).
  let loopInv : List Val → WorldState FlatSlab → Prop := fun largs w =>
    ∃ off rem : Nat,
      largs = [.int .w64 dst, .int .w64 src, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64),
               .int .w64 (BitVec.ofNat 64 off), .int .w64 (BitVec.ofNat 64 rem)] ∧
      1 ≤ rem ∧ head ≤ off ∧ off + 16 * rem = hiEnd ∧
      w.mem = (MemState.ofSingleMut buf bufBytes).free 0 ∧
      w.user.base = buf ∧ w.user.len = bufBytes.length ∧
      w.user.toBytes = InBufWindow bufBytes dstOff srcOff head off
  let loopMeas : List Val → WorldState FlatSlab → Nat := fun largs _ =>
    (largs.getD 5 (.int .w64 0#64)).as64.toNat
  let exitPost : RegionPost FlatSlab := fun b exitArgs w' =>
    b = 15 ∧
    exitArgs = [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64)] ∧
    w'.mem = (MemState.ofSingleMut buf bufBytes).free 0 ∧
    w'.user.base = buf ∧ w'.user.len = bufBytes.length ∧
    w'.user.toBytes = InBufWindow bufBytes dstOff srcOff head hiEnd
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab post post onExit
      flatSlabState { entry := 14, bodyBlocks := [14], exits := [15] } loopInv exitPost :=
    regionLiftTerm_loop loopInv loopMeas exitPost fun m => by
      v4_region_single_l2
      intro largs w F ⟨⟨off, rem, hlargs, hrem_ge, hoff_ge, hoff_eq, hMem, hBase, hLen, hBytes⟩, hm⟩ hExit
      subst hlargs
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      have hrem_lt : rem < 2 ^ 64 := by have := n.isLt; omega
      have hm_eq : rem = m := by
        simp only [loopMeas, List.getD_cons_succ, List.getD_cons_zero, Val.as64,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at hm
        exact hm
      have hwin_len := inBufWindow_length (bufBs := bufBytes) (dstOff := dstOff) (srcOff := srcOff)
        hoff_ge (by omega) (by omega)
      v4_pure
      refine flatWorld_load_inbuf hBase (by rw [hLen, hwin_len]) hBytes (idx := srcOff + off)
        (by simp only [envGet, hsrc, bv64_off_add]; rfl) (by simp only [MemW.bytes]; omega) ?_
      have hread : readSlice (InBufWindow bufBytes dstOff srcOff head off) (srcOff + off) 16 =
          readSlice bufBytes (srcOff + off) 16 :=
        inBufWindow_read_fwd hle hoff_ge (by omega) (by omega) (Nat.le_refl off)
      v4_pure
      refine flatWorld_store_window hBase hLen hBytes (off := off)
        (by simp only [envGet, hdst, bv64_off_add]; rfl)
        (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, MemW.bytes, hread])
        (by simp only [MemW.bytes]; omega) fun s' hB' hL' hBy' => ?_
      have hmin : min head off = head := Nat.min_eq_left hoff_ge
      have hmax : max off (off + MemW.w128.bytes) = off + 16 := by simp [MemW.bytes]
      rw [hmin, hmax] at hBy'
      v4_pure; simp only [wpOps]
      refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun hT => ?_) (fun hF => ?_)
      · have hne : rem ≠ 1 := by intro h1; subst h1; simp_cmp hT; exact Bool.false_ne_true hT
        have hrem_sub : BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) :=
          bv64_sub_eq_ofNat (n := rem) (c := 1) hrem_ge
        have hoff_add : BitVec.ofNat 64 off + 16#64 = BitVec.ofNat 64 (off + 16) := by
          rw [← BitVec.ofNat_add]
        simp_env; simp only [hrem_sub, hoff_add]
        refine hExit 14 _ (w.withUser s') (by simp) (Or.inl ⟨rfl, ?_, ?_⟩)
        · exact ⟨off + 16, rem - 1, rfl, by omega, by omega, by omega, hMem, hB', hL', hBy'⟩
        · simp only [loopMeas, List.getD_cons_succ, List.getD_cons_zero, Val.as64,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rem - 1 < 2 ^ 64 by omega)]
          omega
      · have h1 : rem = 1 := by
          by_cases h1 : rem = 1
          · exact h1
          · exfalso; have hbv := bv64_ofNat_beq_false hrem_lt (by decide) h1
            simp_cmp hF; simp only [bne, hbv] at hF; exact Bool.noConfusion hF
        have hhi : off + 16 = hiEnd := by omega
        rw [hhi] at hBy'; simp_env
        exact hExit 15 _ (w.withUser s') (by simp) (Or.inr ⟨by simp, rfl, rfl, hMem, hB', hL', hBy'⟩)
  -- Block 15 epilogue over `WorldState FlatSlab` (restores `FlatSlab → Origins` on return).
  have hBlk15 : ∀ w' : WorldState FlatSlab,
      w'.mem = (MemState.ofSingleMut buf bufBytes).free 0 →
      w'.user.base = buf → w'.user.len = bufBytes.length →
      w'.user.toBytes = InBufWindow bufBytes dstOff srcOff head hiEnd →
      (interpWorld flatSlabState w' ∗ scratchF) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab post post onExit
          15 [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64)] := by
    intro w' hMem hBase hLen hBytes
    dsimp only [scratchF]; v4_enter; wp_erased_pure
    refine wpOps_load_ptsTo16_frame_erased (a := ab 0 + 96#64) (bs := qFirstBytes)
      (by simp only [envGet, ab128_add_neg32]; rfl) hqFirst_len ?_
    wp_erased_pure
    refine wpOps_load_ptsTo16_frame_erased (a := ab 0 + 112#64) (bs := qLastBytes)
      (by simp only [envGet, ab128_add_neg16]; rfl) hqLast_len ?_
    wp_erased_pure
    refine flatWorld_store_window hBase hLen hBytes (off := n.toNat - 16)
      (by simp only [envGet, hdst, hn16, bv64_off_add]; rfl) rfl (by simp only [MemW.bytes]; omega)
      fun s1 hB1 hL1 hBy1 => ?_
    refine flatWorld_store_window hB1 hL1 hBy1 (off := 0)
      (by simp only [envGet, hdst, Nat.add_zero]; rfl) rfl (by simp only [MemW.bytes]; omega)
      fun s2 hB2 _ hBy2 => ?_
    simp only [wpOps]; refine wpTerm_ret_erased (A := arm64V4Arch) ?_
    have hlo : min (min head (n.toNat - 16)) 0 = 0 := by omega
    have hhi : max (max hiEnd (n.toNat - 16 + MemW.w128.bytes)) (0 + MemW.w128.bytes) = n.toNat := by
      simp only [MemW.bytes]; omega
    rw [hlo, hhi, inBufWindow_full] at hBy2; simp only [envGetList]
    refine inbuf_finish_of_flatWorld_bupd hMem hB2 hBy2 hAbBnd ?_
    refine Entails.trans
      (Q := ptsTo (ab 0 + 96#64) .full qFirstBytes ∗ ptsTo (ab 0 + 112#64) .full qLastBytes ∗
        ptsToUninit (ab 0) 96)
      (by sep_perm) (reclaim_2slots_bupd hqFirst_len hqLast_len ?_)
    rw [uninit128_split_d2]
  -- Block 13 prologue: save head/tail 16B to scratch alloca, enter Block 14 loop.
  have hSplit : ptsToUninit (ab 0) 128 =
      ((ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 16 ∗
        ptsToUninit (ab 0) 96) ∗ emp) := by
    rw [uninit128_split_d2, sepConj_emp]
  rw [hSplit]
  v4_enter; wp_erased_pure
  refine flatWorld_load_inbuf hBase0 hLen0 hBytes0 (idx := srcOff + 0)
    (by simp only [envGet, hsrc, Nat.add_zero]; rfl) (by simp only [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine flatWorld_load_inbuf hBase0 hLen0 hBytes0 (idx := srcOff + (n.toNat - 16))
    (by simp only [envGet, hsrc, hn16, bv64_off_add]; rfl) (by simp only [MemW.bytes]; omega) ?_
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
  simp_env; simp only [h16z, hhead_bv, hrem_bv, hcnt0_bv]
  change _ ⊢ _
  refine Entails.trans (Q := interpWorld flatSlabState w0 ∗ scratchF)
    (by dsimp only [scratchF]; sep_perm) ?_
  refine hLoop _ w0 scratchF
    ⟨head, cnt0, rfl, by omega, Nat.le_refl head, rfl, hMem0, hBase0, hLen0,
      by rw [hBytes0, inBufWindow_empty]⟩ ?_
  intro b exitArgs w' _ ⟨hb, hArgs, hMem, hBase, hLen, hBytes⟩
  subst hb; subst hArgs
  exact hBlk15 w' hMem hBase hLen hBytes

private theorem zigMemmove_inbuf_d1
    {buf dst src n : BitVec 64} {bufBytes : List (BitVec 8)} {dstOff srcOff : Nat}
    {w0 : WorldState FlatSlab}
    (hMem0 : w0.mem = (MemState.ofSingleMut buf bufBytes).free 0)
    (hBase0 : w0.user.base = buf) (hLen0 : w0.user.len = bufBytes.length)
    (hBytes0 : w0.user.toBytes = bufBytes) (hAbBnd : (ab 0).toNat ≤ 2 ^ 64 - 128)
    (hdst : dst = buf + BitVec.ofNat 64 dstOff) (hsrc : src = buf + BitVec.ofNat 64 srcOff)
    (hdst_bnd : dstOff + n.toNat ≤ bufBytes.length) (hsrc_bnd : srcOff + n.toNat ≤ bufBytes.length)
    (hbuf_bnd : buf.toNat + bufBytes.length ≤ 2 ^ 64)
    (hn_ge : 64 ≤ n.toNat) (hlt : srcOff < dstOff) :
    (interpWorld flatSlabState w0 ∗ ptsToUninit (ab 0) 128) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
        (inbufPost buf dst src n bufBytes dstOff srcOff ab)
        (inbufPost buf dst src n bufBytes dstOff srcOff ab)
        onExit 9 [.int .w64 dst, .int .w64 src, .int .w64 n, .int .w64 (ab 0 + 128#64)] := by
  have hdst_toNat : dst.toNat = buf.toNat + dstOff := by
    rw [hdst, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  let span := n.toNat - (dst.toNat + n.toNat) % 16
  let cnt0 := span / 16; let loEnd := span % 16
  have hspan_lo : n.toNat - 15 ≤ span := by omega
  have hspan_hi : span ≤ n.toNat := by omega
  have hspan_lt : span < 2 ^ 64 := by have := n.isLt; omega
  have hcnt0_ge : 3 ≤ cnt0 := by omega
  have hcnt0_lt : cnt0 < 2 ^ 64 := by omega
  have hloEnd_lt : loEnd < 16 := Nat.mod_lt _ (by decide)
  have hn16 : n - 16#64 = BitVec.ofNat 64 (n.toNat - 16) := bv64_sub_nat (c := 16) (by omega)
  have halign_eq : (n + dst) &&& 18446744073709551600#64 = dst + BitVec.ofNat 64 span := by
    conv => lhs; lhs; lhs; rw [bv64_toNat_self n]
    exact d1_align_down_eq_le hn_ge n.isLt (by omega)
  have hspan_bv : ((n + dst) &&& 18446744073709551600#64) - dst = BitVec.ofNat 64 span := by
    rw [halign_eq]; exact bv64_add_sub_left dst (BitVec.ofNat 64 span)
  have hcnt0_bv : (BitVec.ofNat 64 span) >>> 4 = BitVec.ofNat 64 cnt0 := lsr4_ofNat_eq hspan_lt
  let qFirstBytes := readSlice bufBytes (srcOff + 0) 16
  let qLastBytes := readSlice bufBytes (srcOff + (n.toNat - 16)) 16
  have hqFirst_len : qFirstBytes.length = 16 := readSlice_length (by omega)
  have hqLast_len : qLastBytes.length = 16 := readSlice_length (by omega)
  let post := inbufPost buf dst src n bufBytes dstOff srcOff ab
  let scratchF : SepProp :=
    (ptsTo (ab 0 + 80#64) .full qFirstBytes ∗ ptsTo (ab 0 + 64#64) .full qLastBytes ∗
      (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 96#64) 32)) ∗ emp
  -- Block 11 → Block 12 backward loop via `RegionLiftTerm` (`regionLiftTerm_loop` over `WorldState FlatSlab`).
  let loopInv : List Val → WorldState FlatSlab → Prop := fun largs w =>
    ∃ lo rem : Nat,
      largs = [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64),
               .int .w64 (BitVec.ofNat 64 rem),
               .int .w64 (dst + BitVec.ofNat 64 (lo - 16)),
               .int .w64 (src + BitVec.ofNat 64 (lo - 16))] ∧
      1 ≤ rem ∧ 16 * rem ≤ lo ∧ lo ≤ span ∧ lo - 16 * rem = loEnd ∧
      w.mem = (MemState.ofSingleMut buf bufBytes).free 0 ∧
      w.user.base = buf ∧ w.user.len = bufBytes.length ∧
      w.user.toBytes = InBufWindow bufBytes dstOff srcOff lo span
  let loopMeas : List Val → WorldState FlatSlab → Nat := fun largs _ =>
    (largs.getD 3 (.int .w64 0#64)).as64.toNat
  let exitPost : RegionPost FlatSlab := fun b exitArgs w' =>
    b = 12 ∧
    exitArgs = [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64)] ∧
    w'.mem = (MemState.ofSingleMut buf bufBytes).free 0 ∧
    w'.user.base = buf ∧ w'.user.len = bufBytes.length ∧
    w'.user.toBytes = InBufWindow bufBytes dstOff srcOff loEnd span
  have hLoop : RegionLiftTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab post post onExit
      flatSlabState { entry := 11, bodyBlocks := [11], exits := [12] } loopInv exitPost :=
    regionLiftTerm_loop loopInv loopMeas exitPost fun m => by
      v4_region_single_l2
      intro largs w F ⟨⟨lo, rem, hlargs, hrem_ge, hlo_ge, hlo_le, hlo_eq, hMem, hBase, hLen, hBytes⟩, hm⟩ hExit
      subst hlargs
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      have hrem_lt : rem < 2 ^ 64 := by omega
      have hm_eq : rem = m := by
        simp only [loopMeas, List.getD_cons_succ, List.getD_cons_zero, Val.as64,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at hm
        exact hm
      have hwin_len := inBufWindow_length (bufBs := bufBytes) (dstOff := dstOff) (srcOff := srcOff)
        hlo_le (by omega) (by omega)
      v4_pure
      refine flatWorld_load_inbuf hBase (by rw [hLen, hwin_len]) hBytes (idx := srcOff + (lo - 16))
        (by simp only [envGet, hsrc, bv64_off_add]; rfl) (by simp only [MemW.bytes]; omega) ?_
      have hread : readSlice (InBufWindow bufBytes dstOff srcOff lo span) (srcOff + (lo - 16)) 16 =
          readSlice bufBytes (srcOff + (lo - 16)) 16 :=
        inBufWindow_read_bwd (by omega) hlo_le (by omega) (by omega) (by omega)
      v4_pure
      refine flatWorld_store_window hBase hLen hBytes (off := lo - 16)
        (by simp only [envGet, hdst, bv64_off_add]; rfl)
        (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, MemW.bytes, hread])
        (by simp only [MemW.bytes]; omega) fun s' hB' hL' hBy' => ?_
      have hmin : min lo (lo - 16) = lo - 16 := by omega
      have hmax : max span (lo - 16 + MemW.w128.bytes) = span := by simp [MemW.bytes]; omega
      rw [hmin, hmax] at hBy'
      v4_pure; simp only [wpOps]
      refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun hT => ?_) (fun hF => ?_)
      · have hne : rem ≠ 1 := by intro h1; subst h1; simp_cmp hT; exact Bool.false_ne_true hT
        have hrem_sub : BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) :=
          bv64_sub_eq_ofNat (n := rem) (c := 1) hrem_ge
        have hdst_step := bv64_add_neg16 (base := dst) (off := lo - 16) (by omega)
        have hsrc_step := bv64_add_neg16 (base := src) (off := lo - 16) (by omega)
        simp_env; simp only [hrem_sub, hdst_step, hsrc_step]
        refine hExit 11 _ (w.withUser s') (by simp) (Or.inl ⟨rfl, ?_, ?_⟩)
        · exact ⟨lo - 16, rem - 1, rfl, by omega, by omega, by omega, by omega, hMem, hB', hL', hBy'⟩
        · simp only [loopMeas, List.getD_cons_succ, List.getD_cons_zero, Val.as64,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rem - 1 < 2 ^ 64 by omega)]
          omega
      · have h1 : rem = 1 := by
          by_cases h1 : rem = 1
          · exact h1
          · exfalso; have hbv := bv64_ofNat_beq_false hrem_lt (by decide) h1
            simp_cmp hF; simp only [bne, hbv] at hF; exact Bool.noConfusion hF
        have hlo_fin : lo - 16 = loEnd := by omega
        rw [hlo_fin] at hBy'; simp_env
        exact hExit 12 _ (w.withUser s') (by simp) (Or.inr ⟨by simp, rfl, rfl, hMem, hB', hL', hBy'⟩)
  -- Block 12 epilogue over `WorldState FlatSlab` (restores `FlatSlab → Origins` on return).
  have hBlk12 : ∀ w' : WorldState FlatSlab,
      w'.mem = (MemState.ofSingleMut buf bufBytes).free 0 →
      w'.user.base = buf → w'.user.len = bufBytes.length →
      w'.user.toBytes = InBufWindow bufBytes dstOff srcOff loEnd span →
      (interpWorld flatSlabState w' ∗ scratchF) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab post post onExit
          12 [.int .w64 dst, .int .w64 (ab 0 + 128#64), .int .w64 (n - 16#64)] := by
    intro w' hMem hBase hLen hBytes
    dsimp only [scratchF]; v4_enter; wp_erased_pure
    refine wpOps_load_ptsTo16_frame_erased (a := ab 0 + 80#64) (bs := qFirstBytes)
      (by simp only [envGet, ab128_add_neg48]; rfl) hqFirst_len ?_
    wp_erased_pure
    refine wpOps_load_ptsTo16_frame_erased (a := ab 0 + 64#64) (bs := qLastBytes)
      (by simp only [envGet]; rfl) hqLast_len ?_
    refine flatWorld_store_window hBase hLen hBytes (off := 0)
      (by simp only [envGet, hdst, Nat.add_zero]; rfl) rfl (by simp only [MemW.bytes]; omega)
      fun s1 hB1 hL1 hBy1 => ?_
    wp_erased_pure
    refine flatWorld_store_window hB1 hL1 hBy1 (off := n.toNat - 16)
      (by simp only [envGet, hdst, hn16, bv64_off_add]; rfl) rfl (by simp only [MemW.bytes]; omega)
      fun s2 hB2 _ hBy2 => ?_
    simp only [wpOps]; refine wpTerm_ret_erased (A := arm64V4Arch) ?_
    have hlo : min (min loEnd 0) (n.toNat - 16) = 0 := by omega
    have hhi : max (max span (0 + MemW.w128.bytes)) (n.toNat - 16 + MemW.w128.bytes) = n.toNat := by
      simp only [MemW.bytes]; omega
    rw [hlo, hhi, inBufWindow_full] at hBy2; simp only [envGetList]
    refine inbuf_finish_of_flatWorld_bupd hMem hB2 hBy2 hAbBnd ?_
    refine Entails.trans
      (Q := ptsTo (ab 0 + 80#64) .full qFirstBytes ∗ ptsTo (ab 0 + 64#64) .full qLastBytes ∗
        (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 96#64) 32))
      (by sep_perm) (reclaim_2slots_bupd hqFirst_len hqLast_len ?_)
    rw [uninit128_split_d1]
  -- Block 9 prologue: save head/tail 16B to scratch alloca, enter Block 10 → Block 11 loop.
  have hSplit : ptsToUninit (ab 0) 128 =
      ((ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
        (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 96#64) 32)) ∗ emp) := by
    rw [uninit128_split_d1, sepConj_emp]
  rw [hSplit]
  v4_enter; wp_erased_pure
  refine flatWorld_load_inbuf hBase0 hLen0 hBytes0 (idx := srcOff + 0)
    (by simp only [envGet, hsrc, Nat.add_zero]; rfl) (by simp only [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine flatWorld_load_inbuf hBase0 hLen0 hBytes0 (idx := srcOff + (n.toNat - 16))
    (by simp only [envGet, hsrc, hn16, bv64_off_add]; rfl) (by simp only [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0 + 80#64)
    (by simp only [envGet, ab128_add_neg48]; rfl) ?_
  wp_erased_pure
  refine wpOps_store_uninit16_frame_erased (a := ab 0 + 64#64)
    (by simp only [envGet]; rfl) ?_
  wp_erased_pure; simp only [wpOps]
  refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun hT => ?_) (fun _ => ?_)
  · exfalso; have hbv := bv64_ofNat_beq_false hcnt0_lt (by decide) (by omega : cnt0 ≠ 0)
    simp_cmp hT; simp only [hspan_bv, hcnt0_bv, hbv] at hT; exact Bool.false_ne_true hT
  · have hEnc1 := Val.encodeLE_decodeLE .w128 hqFirst_len
    have hEnc2 := Val.encodeLE_decodeLE .w128 hqLast_len
    simp only [envGetList, envGet, List.map, List.getD_cons_zero, List.getD_cons_succ, MemW.bytes] at hEnc1 hEnc2 ⊢
    v4_enter; wp_erased_pure; simp only [wpOps]
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    have hdst_init : ((n + dst) &&& 18446744073709551600#64) - 16#64 =
        dst + BitVec.ofNat 64 (span - 16) := by
      rw [halign_eq]; exact bv64_add_sub_ofNat (c := 16) (by omega)
    have hsrc_init : src + ((((n + dst) &&& 18446744073709551600#64) - 16#64) - dst) =
        src + BitVec.ofNat 64 (span - 16) := by rw [hdst_init, bv64_add_sub_left]
    rw [hEnc1, hEnc2]
    simp_env; rw [hsrc_init, hdst_init, hspan_bv, hcnt0_bv]
    refine Entails.trans (Q := interpWorld flatSlabState w0 ∗ scratchF)
      (by dsimp only [scratchF]; sep_perm) ?_
    refine hLoop _ w0 scratchF
      ⟨span, cnt0, rfl, by omega, by omega, Nat.le_refl span, by omega, hMem0, hBase0, hLen0,
        by rw [hBytes0, inBufWindow_empty]⟩ ?_
    intro b exitArgs w' _ ⟨hb, hArgs, hMem, hBase, hLen, hBytes⟩
    subst hb; subst hArgs
    exact hBlk12 w' hMem hBase hLen hBytes

end Helpers

/-! ## Closed `RegionLiftTerm` (`Origins → FlatSlab → Origins`) & `AbiCallOk` Theorem -/

private def inbufPre (buf : BitVec 64) (bufBytes : List (BitVec 8)) (dstOff srcOff : Nat)
    (ab : AllocaId → BitVec 64) (args : List Val) (w : WorldState UninitBuf) : Prop :=
  ∃ dst src n : BitVec 64,
    args = [.int .w64 dst, .int .w64 src, .int .w64 n] ∧
    dst = buf + BitVec.ofNat 64 dstOff ∧
    src = buf + BitVec.ofNat 64 srcOff ∧
    dstOff + n.toNat ≤ bufBytes.length ∧
    srcOff + n.toNat ≤ bufBytes.length ∧
    buf.toNat + bufBytes.length ≤ 2 ^ 64 ∧
    (ab 0).toNat ≤ 2 ^ 64 - 128 ∧
    w.mem = MemState.ofSingleMut buf bufBytes ∧
    w.user = ⟨ab 0, 128⟩

private theorem zigMemmove_inbuf_regionLiftTerm
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (buf : BitVec 64) (bufBytes : List (BitVec 8)) (dstOff srcOff : Nat)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
      (fun rets => |==> (allocaRes zigMemmove_l2.allocas ab ∗
        (zigMemmoveInBufV4Spec buf bufBytes dstOff srcOff).post args rets))
      (fun rets => |==> (allocaRes zigMemmove_l2.allocas ab ∗
        (zigMemmoveInBufV4Spec buf bufBytes dstOff srcOff).post args rets))
      onExit uninitBufState
      { entry := 0, bodyBlocks := List.range 16, exits := [] }
      (fun args' w => args' = args ∧ inbufPre buf bufBytes dstOff srcOff ab args' w)
      (fun _ _ _ => False) := by
  intro args' w F ⟨hEqArgs, dst, src, n, hArgs, hdst, hsrc, hdst_bnd, hsrc_bnd, hbuf_bnd, hAbBnd, hMem, hUser⟩ _
  subst hEqArgs; subst hArgs
  -- Transition from `Origins` (`MemState.ofSingleMut`) to `FlatSlab` via `FlatFallback` (`interp_origin_to_flat_sep`).
  have ho : w.mem.origins[0]? = some (some ⟨.mut, ⟨buf, bufBytes.length⟩⟩) := by rw [hMem]; rfl
  have hws : w.mem.WellSized := by rw [hMem]; exact MemState.wellSized_ofSingleMut buf bufBytes
  let s0 : FlatSlab := FlatSlab.ofBytes buf bufBytes hbuf_bnd
  let wf : WorldState FlatSlab := ⟨(MemState.ofSingleMut buf bufBytes).free 0, s0⟩
  have hToFlat : (interpWorld uninitBufState w ∗ F) ⊢
      (interpWorld flatSlabState wf ∗ ptsToUninit (ab 0) 128) := by
    simp only [interpWorld, uninitBufState, flatSlabState, ipm_atomsep_sepConj, hUser]
    refine Entails.trans (sepConj_elim_left _ F) ?_
    refine Entails.trans (sepConj_mono_left _ (interp_origin_to_flat_sep ho rfl hws hbuf_bnd)) ?_
    have hEqS0 : FlatSlab.ofBytes buf (w.mem.bytes 0) (by rw [hws 0 _ ho]; exact hbuf_bnd) = s0 := by
      simp only [s0, hMem, MemState.ofSingleMut]
    rw [hEqS0, hMem]
    sep_perm
  have hBase0 : wf.user.base = buf := rfl
  have hLen0 : wf.user.len = bufBytes.length := rfl
  have hBytes0 : wf.user.toBytes = bufBytes := FlatSlab.ofBytes_toBytes buf bufBytes hbuf_bnd
  refine Entails.trans hToFlat ?_
  change arm64V4Arch.logic.Entails _
    (wpBlockTerm arm64V4Arch .erased envCtx cfg zigMemmove_l2 ab
      (inbufPost buf dst src n bufBytes dstOff srcOff ab)
      (inbufPost buf dst src n bufBytes dstOff srcOff ab)
      onExit 0 [.int .w64 dst, .int .w64 src, .int .w64 n])
  v4_enter; wp_erased_pure; simp only [wpOps]
  refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun h15T => ?_) (fun h15F => ?_)
  · have hn16 : 16 ≤ n.toNat := by
      simp_cmp h15T; simp only [BitVec.ult_iff_toNat_lt] at h15T; change 15 < n.toNat at h15T; omega
    simp_env; v4_enter; wp_erased_pure; simp only [wpOps]
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun h63T => ?_) (fun h63F => ?_)
    · have hn64 : 64 ≤ n.toNat := by
        simp_cmp h63T; simp only [BitVec.ult_iff_toNat_lt] at h63T; change 63 < n.toNat at h63T; omega
      have hdst_toNat : dst.toNat = buf.toNat + dstOff := by
        rw [hdst, BitVec.toNat_add, BitVec.toNat_ofNat]
        change (buf.toNat + dstOff % 2 ^ 64) % 2 ^ 64 = buf.toNat + dstOff
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hsrc_toNat : src.toNat = buf.toNat + srcOff := by
        rw [hsrc, BitVec.toNat_add, BitVec.toNat_ofNat]
        change (buf.toNat + srcOff % 2 ^ 64) % 2 ^ 64 = buf.toNat + srcOff
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp_env; v4_enter; wp_erased_pure; simp only [wpOps]
      refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun hgeT => ?_) (fun hgeF => ?_)
      · have hle : dstOff ≤ srcOff := by
          simp_cmp hgeT; simp only [BitVec.ule_iff_toNat_le] at hgeT; omega
        simp_env
        exact zigMemmove_inbuf_d2 rfl hBase0 hLen0 hBytes0 hAbBnd hdst hsrc hdst_bnd hsrc_bnd hn64 hle
      · have hlt : srcOff < dstOff := by
          simp_cmp hgeF; simp only [BitVec.ule, decide_eq_false_iff_not] at hgeF; omega
        simp_env
        exact zigMemmove_inbuf_d1 rfl hBase0 hLen0 hBytes0 hAbBnd hdst hsrc hdst_bnd hsrc_bnd hbuf_bnd hn64 hlt
    · have hn63 : n.toNat ≤ 63 := by
        simp_cmp h63F; simp only [BitVec.ult, decide_eq_false_iff_not] at h63F; change ¬ (63 < n.toNat) at h63F; omega
      simp_env
      exact zigMemmove_inbuf_blk5 rfl hBase0 hLen0 hBytes0 hAbBnd hdst hsrc hdst_bnd hsrc_bnd hn16 hn63
  · have hn15 : n.toNat ≤ 15 := by
      simp_cmp h15F; simp only [BitVec.ult, decide_eq_false_iff_not] at h15F; change ¬ (15 < n.toNat) at h15F; omega
    simp_env; v4_enter; wp_erased_pure; simp only [wpOps]
    refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun h3T => ?_) (fun h3F => ?_)
    · have hn4 : 4 ≤ n.toNat := by
        simp_cmp h3T; simp only [BitVec.ult_iff_toNat_lt] at h3T; change 3 < n.toNat at h3T; omega
      simp_env
      exact zigMemmove_inbuf_blk6 rfl hBase0 hLen0 hBytes0 hAbBnd hdst hsrc hdst_bnd hsrc_bnd hn4 hn15
    · have hn3 : n.toNat ≤ 3 := by
        simp_cmp h3F; simp only [BitVec.ult, decide_eq_false_iff_not] at h3F; change ¬ (3 < n.toNat) at h3F; omega
      simp_env; v4_enter; wp_erased_pure; simp only [wpOps]
      refine wpTerm_condBr_split_erased (A := arm64V4Arch) (fun h0T => ?_) (fun h0F => ?_)
      · have hn0 : n.toNat = 0 := by
          simp_cmp h0T; simp only [beq_iff_eq] at h0T; rw [h0T]; rfl
        simp_env
        have hBytesZ : wf.user.toBytes = writeSlice bufBytes dstOff (readSlice bufBytes srcOff n.toNat) := by
          rw [hBytes0, hn0, readSlice_zero_eq, writeSlice_nil_eq]
        exact zigMemmove_inbuf_blk7 rfl hBase0 hBytesZ hAbBnd
      · have hn1 : 1 ≤ n.toNat := by
          simp_cmp h0F; simp only [beq_eq_false_iff_ne] at h0F
          have : n.toNat ≠ 0 := fun h => h0F (BitVec.eq_of_toNat_eq h); omega
        simp_env
        exact zigMemmove_inbuf_blk3 rfl hBase0 hLen0 hBytes0 hAbBnd hdst hsrc hdst_bnd hsrc_bnd hn1 hn3

public section

/-- Arbitrary-`CodeAtom` `AbiCallOk` proof for overlapping single-buffer `memmove` lifted directly
    from `Origins` + `FlatFallback` (`FlatSlab`) + `RegionLiftTerm` (`abiCallOk_of_regionLiftTerm_noTpidr`). -/
theorem zigMemmove_inbuf_v4_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (buf : BitVec 64) (bufBytes : List (BitVec 8))
    (dstOff srcOff : Nat)
    (hMatch : matchesNoRelocAtom u_zigMemmoveAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (V4CallSpec.toAbiSpec tplCc3_1 144 (zigMemmoveInBufV4Spec buf bufBytes dstOff srcOff)) := by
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
        (zigMemmoveInBufV4Spec buf bufBytes dstOff srcOff)) := by
    refine abiCallOk_of_regionLiftTerm_noTpidr_args
      (U := UninitBuf) (stSpec := uninitBufState)
      (rv := { entry := 0, bodyBlocks := List.range 16, exits := [] })
      (pre := fun args0 ab args' w => args' = args0 ∧ inbufPre buf bufBytes dstOff srcOff ab args' w)
      (exitPost := fun _ _ _ => False)
      rfl rfl hLower ?_ (fun args ab => zigMemmove_inbuf_regionLiftTerm buf bufBytes dstOff srcOff args ab)
    · intro args ab
      dsimp only [zigMemmoveInBufV4Spec]
      split
      · rename_i dst src n
        rw [show zigMemmove_l2.allocas = [{ size := 128, align := 16 }] from rfl,
            allocaRes_single_128]
        refine Entails.trans
          (Q := ⌜dst = buf + BitVec.ofNat 64 dstOff ∧ src = buf + BitVec.ofNat 64 srcOff ∧
            dstOff + n.toNat ≤ bufBytes.length ∧ srcOff + n.toNat ≤ bufBytes.length ∧
            buf.toNat + bufBytes.length ≤ 2 ^ 64⌝ ∗
            (⌜(ab 0).toNat ≤ 2 ^ 64 - 128⌝ ∗
              (ptsTo buf .full bufBytes ∗ ptsToUninit (ab 0) 128)))
          (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hdst, hsrc, hdst_bnd, hsrc_bnd, hbuf_bnd⟩ => ?_
        refine pure_sepConj_elim_left fun hAbBnd => ?_
        let w0 : WorldState UninitBuf := ⟨MemState.ofSingleMut buf bufBytes, ⟨ab 0, 128⟩⟩
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left
          ⟨rfl, dst, src, n, rfl, hdst, hsrc, hdst_bnd, hsrc_bnd, hbuf_bnd, hAbBnd, rfl, rfl⟩ ?_
        simp only [interpWorld, uninitBufState, ipm_atomsep_sepConj, w0, interp_ofSingleMut]
        exact Entails.refl _
      · exact pure_sepConj_elim_left False.elim
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

end

end VerifiedLibraries.Musl.Proofs
