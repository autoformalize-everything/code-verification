/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
public import VerifiedLibraries.MuslRust.Generated.MemcpyDecomp
public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics

/-!
# `memcpy` (`MuslRust` AArch64 `src/string/aarch64/memcpy.S` V4 Shallow Base)

Shared `DstPrefix` copy invariant, 64-bit address normalization lemmas, `ProofLib.V4.Shallow`
load/store steppers (`wpOps_load_src_world`, `wpOps_store_dstPrefix_world`, `wpOps_ldp_off_src`,
`wpOps_stp_off_dstPrefix`), and small-size (`n = 0`, `1..3`, `4..7`, `8..15`, `16..32`) V4 block
proofs for `memcpy_l2`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace VerifiedLibraries.MuslRust.MemcpyTac

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Parameterized Destination Prefix Invariant (`DstPrefix`) & Pure Helpers -/

/-- Destination sub-buffer `[dst, dst + m)` (`k ≤ m ≤ srcBs.length`) whose first `k` bytes hold
    `srcBs.take k` and whose remaining `m - k` bytes are `ptsToUninit`. -/
@[expose] def DstPrefix (dst : BitVec 64) (srcBs : List (BitVec 8)) (m k : Nat) : SepProp :=
  ptsTo dst .full (srcBs.take k) ∗
    ptsToUninit (dst + BitVec.ofNat 64 k) (m - k)

theorem dstPrefix_zero (dst : BitVec 64) (srcBs : List (BitVec 8)) (m : Nat) :
    ptsToUninit dst m = DstPrefix dst srcBs m 0 := by
  unfold DstPrefix
  simp only [List.take_zero, ptsTo_nil, AtomSep.atomAddr_add_zero, Nat.sub_zero, emp_sepConj]

theorem dstPrefix_full (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    DstPrefix dst srcBs srcBs.length srcBs.length = ptsTo dst .full srcBs := by
  unfold DstPrefix
  simp only [List.take_length, Nat.sub_self, ptsToUninit_zero, sepConj_emp]

theorem take_append_readSlice {bs : List (BitVec 8)} {off w : Nat} :
    bs.take off ++ AtomSep.Pure.readSlice bs off w = bs.take (off + w) :=
  (List.take_add (l := bs) (i := off) (j := w)).symm

theorem add_len_neg_lit {base : BitVec 64} {n offSlice m : Nat} {negLit : BitVec 64}
    (hm : (0#64 - negLit).toNat = m)
    (hneg : BitVec.ofNat 64 m + negLit = 0#64)
    (hle : m ≤ n) (heq : n - m = offSlice) :
    base + BitVec.ofNat 64 n + negLit = base + BitVec.ofNat 64 offSlice := by
  subst heq; subst hm
  conv => lhs; lhs; arg 2; rw [(Nat.sub_add_cancel hle).symm, BitVec.ofNat_add]
  rw [BitVec.add_assoc base, BitVec.add_assoc (BitVec.ofNat 64 (n - (0#64 - negLit).toNat)),
      hneg, BitVec.add_zero]

theorem add_len_neg_lit_add {base : BitVec 64} {n offSlice m k : Nat} {negLit : BitVec 64}
    (hm : (0#64 - negLit).toNat = m)
    (hneg : BitVec.ofNat 64 m + negLit = 0#64)
    (hle : m ≤ n) (heq : (n - m) + k = offSlice) :
    base + BitVec.ofNat 64 n + negLit + BitVec.ofNat 64 k = base + BitVec.ofNat 64 offSlice := by
  rw [add_len_neg_lit hm hneg hle rfl, BitVec.add_assoc, ← BitVec.ofNat_add, heq]

theorem sub_low_add_lit {base : BitVec 64} {low k offSlice : Nat}
    (hlow : low ≤ k) (heq : k - low = offSlice) :
    base - BitVec.ofNat 64 low + BitVec.ofNat 64 k = base + BitVec.ofNat 64 offSlice := by
  subst heq
  conv => lhs; arg 2; rw [(Nat.sub_add_cancel hlow).symm, Nat.add_comm, BitVec.ofNat_add]
  rw [← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem sub_low_add_lit_add {base : BitVec 64} {low k1 k2 offSlice : Nat}
    (hlow : low ≤ k1) (heq : (k1 - low) + k2 = offSlice) :
    base - BitVec.ofNat 64 low + BitVec.ofNat 64 k1 + BitVec.ofNat 64 k2 =
      base + BitVec.ofNat 64 offSlice := by
  rw [sub_low_add_lit hlow rfl, BitVec.add_assoc, ← BitVec.ofNat_add, heq]

theorem add_sub16_add_lit {base : BitVec 64} {curOff k offSlice : Nat}
    (hk : 16 ≤ k) (heq : curOff + (k - 16) = offSlice) :
    base + BitVec.ofNat 64 curOff - 16#64 + BitVec.ofNat 64 k =
      base + BitVec.ofNat 64 offSlice := by
  subst heq
  have hk' : BitVec.ofNat 64 k = 16#64 + BitVec.ofNat 64 (k - 16) := by
    conv => lhs; rw [(Nat.sub_add_cancel hk).symm, Nat.add_comm]
    rw [BitVec.ofNat_add]
  rw [hk', ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem add_sub16_add_lit_add {base : BitVec 64} {curOff k1 k2 offSlice : Nat}
    (hk : 16 ≤ k1) (heq : curOff + (k1 - 16) + k2 = offSlice) :
    base + BitVec.ofNat 64 curOff - 16#64 + BitVec.ofNat 64 k1 + BitVec.ofNat 64 k2 =
      base + BitVec.ofNat 64 offSlice := by
  rw [add_sub16_add_lit hk rfl, BitVec.add_assoc, ← BitVec.ofNat_add, heq]

theorem add_off_add_lit {base : BitVec 64} {a b offSlice : Nat}
    (heq : a + b = offSlice) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 offSlice := by
  subst heq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem add_off_add_lit_add {base : BitVec 64} {a b c offSlice : Nat}
    (heq : a + b + c = offSlice) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 c =
      base + BitVec.ofNat 64 offSlice := by
  rw [add_off_add_lit rfl, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc, heq]

theorem bv64_eq_ofNat_toNat (x : BitVec 64) :
    x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

end VerifiedLibraries.MuslRust.MemcpyTac

end -- public section

/-! ## 2. ProofLib V4 Shallow `memcpy` Steppers & Small-Size Blocks -/

namespace VerifiedLibraries.MuslRust.V4

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.MemcpyTac
open VerifiedLibraries.MuslRust.Generated.MemcpyDecomp

private theorem readSlice_take_of_le {bs : List (BitVec 8)} {k off w : Nat}
    (hkw : off + w ≤ k) :
    AtomSep.Pure.readSlice (bs.take k) off w = AtomSep.Pure.readSlice bs off w := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem spliceBytes_take_readSlice_eq {bs : List (BitVec 8)} {k off w : Nat}
    (hk : k ≤ bs.length) (hkw : off + w ≤ k) :
    spliceBytes (bs.take k) off w (AtomSep.Pure.readSlice bs off w) = bs.take k := by
  have hbnd : off + w ≤ (bs.take k).length := by simp [hk]; omega
  rw [← readSlice_take_of_le hkw]
  unfold spliceBytes
  have hsplit := AtomSep.Pure.split_slice_three hbnd
  simpa [AtomSep.Pure.readSlice] using hsplit.symm

public section

/-- Decoded V4 value for width `w` at byte offset `off` inside `srcBs`. -/
abbrev sliceVal (w : MemW) (srcBs : List (BitVec 8)) (off : Nat) : Val :=
  Val.decodeLE w (AtomSep.Pure.readSlice srcBs off w.bytes)

/-- Shallow `WorldState SepProp` holding immutable source bytes at origin `0` and destination
    state `dstP` in `user`. -/
abbrev memcpyWorld (src : BitVec 64) (dq : Dfrac) (srcBs : List (BitVec 8))
    (dstP : SepProp) : WorldState SepProp :=
  ⟨memStateSingleImmut dq src srcBs, dstP⟩

/-- Standard postcondition for `memcpyUninitSpec` lifted into `NoTpidr` / `noAllocas` V4 WP. -/
@[expose] def memcpyPost (dst src : BitVec 64) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    List Val → SepProp :=
  fun rets => match rets with
    | [.int .w64 rv] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rv = dst⌝
    | _ => ⌜False⌝

theorem memcpyWorld_interp_eq (src : BitVec 64) (dq : Dfrac) (srcBs : List (BitVec 8))
    (dstP : SepProp) :
    Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs dstP) =
      (ptsTo src dq srcBs ∗ dstP) := by
  rw [shallow_interpWorld_sep, memStateSingleImmut_interp_eq]

section V4MemcpySteps

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp}

/-- Width-generic `Shallow` load from immutable source origin `0` in `memcpyWorld`. -/
theorem wpOps_load_src_world {w : MemW} {addrVar : VarId}
    {src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)} {idx : Nat}
    {dstP F : SepProp}
    (hSrcNw : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = src + BitVec.ofNat 64 idx)
    (hBnd : idx + w.bytes ≤ srcBs.length)
    (hCont : (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs dstP) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (sliceVal w srcBs idx :: env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs dstP) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k :=
  wpOps_cons_load_world_off_erased (oid := 0) (o := ⟨.immut dq, ⟨src, srcBs.length⟩⟩) (off := idx)
    rfl hSrcNw (memStateSingleImmut_wellSized dq src srcBs) hAddr hBnd hCont

/-- Width-generic V4 store into `DstPrefix dst srcBs m kIdx` inside `memcpyWorld`, handling both
    in-prefix overwrites (via `wpOps_cons_store_shallow_off_erased`) and overlapping
    initialized+uninitialized extensions (via `wpOps_bupd_left_erased` + `wpOps_store_uninit_erased`). -/
theorem wpOps_store_dstPrefix_world {w : MemW} {addrVar valVar : VarId}
    {src dst : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    {m kIdx offSlice kNext : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 offSlice)
    (hVal : envGet env valVar = sliceVal w srcBs offSlice)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hm_le : m ≤ srcBs.length) (hk_le : kIdx ≤ m)
    (hoff_le_k : offSlice ≤ kIdx) (hbnd : offSlice + w.bytes ≤ m)
    (hkNext : max kIdx (offSlice + w.bytes) = kNext)
    (hCont : (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs m kNext)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs m kIdx)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  subst hkNext
  have hbnd_src : offSlice + w.bytes ≤ srcBs.length := Nat.le_trans hbnd hm_le
  have hk_src : kIdx ≤ srcBs.length := Nat.le_trans hk_le hm_le
  have hEnc : Val.encodeLE w (envGet env valVar) = AtomSep.Pure.readSlice srcBs offSlice w.bytes := by
    rw [hVal]
    exact Val.encodeLE_decodeLE w (AtomSep.Pure.readSlice_length hbnd_src)
  by_cases hinside : offSlice + w.bytes ≤ kIdx
  · have hmax : max kIdx (offSlice + w.bytes) = kIdx := by omega
    have hTakeLen : (srcBs.take kIdx).length = kIdx := List.length_take_of_le hk_src
    have hDstNw : dst.toNat + (srcBs.take kIdx).length ≤ 2 ^ 64 := by rw [hTakeLen]; omega
    let stDst := memStateSingleMut dst (srcBs.take kIdx)
    let frame := Shallow.interp (L := arm64V4Arch.logic) (memStateSingleImmut dq src srcBs) ∗
      ptsToUninit (dst + BitVec.ofNat 64 kIdx) (m - kIdx) ∗ F
    have hPull :
        (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
            (memcpyWorld src dq srcBs (DstPrefix dst srcBs m kIdx)) ∗ F) ⊢
        (Shallow.interp (L := arm64V4Arch.logic) stDst ∗ frame) := by
      rw [shallow_interpWorld_sep]
      dsimp only [memcpyWorld, DstPrefix, stDst, frame]
      rw [← memStateSingleMut_interp_eq dst (srcBs.take kIdx)]
      sep_perm
    refine Entails.trans hPull ?_
    refine wpOps_cons_store_shallow_off_erased (st := stDst) (oid := 0)
      (o := ⟨.mut, ⟨dst, (srcBs.take kIdx).length⟩⟩) (off := offSlice)
      rfl rfl hDstNw (memStateSingleMut_wellSized dst (srcBs.take kIdx)) hAddr
      (by rw [hTakeLen]; omega) ?_
    have hStEq : Shallow.interp (L := arm64V4Arch.logic)
        (stDst.storeVal w ⟨0, offSlice, w.bytes⟩ (envGet env valVar)) =
        ptsTo dst .full (srcBs.take kIdx) := by
      change (ptsTo dst .full
        (spliceBytes (srcBs.take kIdx) offSlice w.bytes (Val.encodeLE w (envGet env valVar))) ∗ emp) = _
      rw [hEnc, spliceBytes_take_readSlice_eq hk_src hinside, sepConj_emp]
    rw [hStEq]
    refine Entails.trans ?_ hCont
    rw [hmax, shallow_interpWorld_sep]
    dsimp only [memcpyWorld, DstPrefix, frame]
    sep_perm
  · have hmax : max kIdx (offSlice + w.bytes) = offSlice + w.bytes := by omega
    have hUpd :
        (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
            (memcpyWorld src dq srcBs (DstPrefix dst srcBs m kIdx)) ∗ F) ⊢
        |==> (ptsToUninit (dst + BitVec.ofNat 64 offSlice) w.bytes ∗
          (Shallow.interp (L := arm64V4Arch.logic) (memStateSingleImmut dq src srcBs) ∗
            ptsTo dst .full (srcBs.take offSlice) ∗
            ptsToUninit (dst + BitVec.ofNat 64 (offSlice + w.bytes)) (m - (offSlice + w.bytes)) ∗ F)) := by
      rw [shallow_interpWorld_sep]
      have htake_take : (srcBs.take kIdx).take offSlice = srcBs.take offSlice := by
        rw [List.take_take, Nat.min_eq_left hoff_le_k]
      have hk_add : (dst + BitVec.ofNat 64 kIdx) + BitVec.ofNat 64 ((offSlice + w.bytes) - kIdx) =
          dst + BitVec.ofNat 64 (offSlice + w.bytes) := by
        rw [AtomSep.atomAddr_add_off_add, show kIdx + (offSlice + w.bytes - kIdx) = offSlice + w.bytes by omega]
      have hrem_sub : (m - kIdx) - ((offSlice + w.bytes) - kIdx) = m - (offSlice + w.bytes) := by omega
      have hcarve :
          (Shallow.interp (L := arm64V4Arch.logic) (memStateSingleImmut dq src srcBs) ∗
            DstPrefix dst srcBs m kIdx) ∗ F ⊢
          |==> (Shallow.interp (L := arm64V4Arch.logic) (memStateSingleImmut dq src srcBs) ∗
            ptsTo dst .full (srcBs.take offSlice) ∗
            (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (kIdx - offSlice) ∗
              ptsToUninit (dst + BitVec.ofNat 64 kIdx) ((offSlice + w.bytes) - kIdx)) ∗
            ptsToUninit (dst + BitVec.ofNat 64 (offSlice + w.bytes)) (m - (offSlice + w.bytes)) ∗ F) := by
        unfold DstPrefix
        rw [← htake_take, ← hk_add, ← hrem_sub]
        sep_frame
      have hu_merge :
          (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (kIdx - offSlice) ∗
            ptsToUninit (dst + BitVec.ofNat 64 kIdx) ((offSlice + w.bytes) - kIdx)) =
          ptsToUninit (dst + BitVec.ofNat 64 offSlice) w.bytes := by
        symm
        conv => lhs; rw [show w.bytes = (kIdx - offSlice) + ((offSlice + w.bytes) - kIdx) by omega]
        rw [ptsToUninit_add (by omega), AtomSep.atomAddr_add_off_add,
            show offSlice + (kIdx - offSlice) = kIdx by omega]
      refine Entails.trans hcarve (bupd_mono ?_)
      rw [hu_merge]
      sep_perm
    refine wpOps_bupd_left_erased hUpd ?_
    refine wpOps_store_uninit_erased (A := arm64V4Arch) hAddr ?_
    simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
    rw [hEnc]
    have hlen_t1 : (srcBs.take offSlice).length = offSlice := by simp [Nat.le_trans hoff_le_k hk_src]
    have hpts_recomb :
        (ptsTo dst .full (srcBs.take offSlice) ∗
          ptsTo (dst + BitVec.ofNat 64 offSlice) .full (AtomSep.Pure.readSlice srcBs offSlice w.bytes)) =
        ptsTo dst .full (srcBs.take (offSlice + w.bytes)) := by
      have happ := ptsTo_append (addr := dst) (dq := .full)
        (bs1 := srcBs.take offSlice) (bs2 := AtomSep.Pure.readSlice srcBs offSlice w.bytes)
        (by rw [hlen_t1, AtomSep.Pure.readSlice_length hbnd_src]; omega)
      rw [hlen_t1, take_append_readSlice] at happ
      exact happ.symm
    refine Entails.trans ?_ hCont
    rw [hmax, shallow_interpWorld_sep]
    dsimp only [memcpyWorld, DstPrefix]
    rw [← hpts_recomb]
    sep_perm

/-- Close a `ret [v]` terminator returning `dst` once `ptsTo dst .full srcBs` is complete. -/
theorem wpOps_ret_memcpy {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp} {tailPost : List Val → SepProp}
    {v : VarId} (hv : envGet env v = .int .w64 dst) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (ptsTo dst .full srcBs)) ∗ emp) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
        (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump
          (memcpyPost dst src dq srcBs) tailPost (.ret [v]) env') := by
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_ret_erased (A := arm64V4Arch) ?_)
  change (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
      (memcpyWorld src dq srcBs (ptsTo dst .full srcBs)) ∗ emp) ⊢
    memcpyPost dst src dq srcBs [envGet env v]
  rw [hv, memcpyWorld_interp_eq, sepConj_emp]
  unfold memcpyPost
  refine Entails.trans (Q := ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ emp) (by sep_perm) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (pure_intro rfl))

/-- Compound 16-byte offset load stepper (`ldp xA, xB, [base, #offC]`) over `memcpyWorld`. -/
theorem wpOps_ldp_off_src {baseVar : VarId} {offC : BitVec 64}
    {src base : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)} {idx : Nat}
    {dstP F : SepProp}
    (hSrcNw : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hBase : envGet env baseVar = .int .w64 base)
    (hAddr : base + offC = src + BitVec.ofNat 64 idx)
    (hBnd : idx + 16 ≤ srcBs.length)
    (hCont : (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs dstP) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (sliceVal .w64 srcBs (idx + 8) ::
         .int .w64 (base + offC + 8#64) :: .int .w64 8#64 ::
         sliceVal .w64 srcBs idx ::
         .int .w64 (base + offC) :: .int .w64 offC :: env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs dstP) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        (.pure (.const .w64 offC) [] :: .pure (.bin .add .w64) [baseVar + 1, 0] :: .load .w64 0 ::
         .pure (.const .w64 8#64) [] :: .pure (.bin .add .w64) [2, 0] :: .load .w64 0 :: rest)
        env k := by
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 (base + offC))
    (by change evalCorePureOp _ _ _ (.bin .add .w64) [envGet env baseVar, .int .w64 offC] = _; rw [hBase]; rfl) ?_
  refine wpOps_load_src_world (w := .w64) (idx := idx) hSrcNw
    (by simpa [envGet, Val.as64] using hAddr) (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 (base + offC + 8#64)) rfl ?_
  refine wpOps_load_src_world (w := .w64) (idx := idx + 8) hSrcNw
    (by change base + offC + 8#64 = _; rw [hAddr, BitVec.add_assoc, ← BitVec.ofNat_add])
    (by dsimp [MemW.bytes]; omega) hCont

/-- Compound 16-byte offset store stepper (`stp xA, xB, [base, #offC]`) into `DstPrefix`. -/
theorem wpOps_stp_off_dstPrefix {baseVar vLo vHi : VarId} {offC : BitVec 64}
    {src dst base : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    {m kIdx offSlice : Nat} {F : SepProp}
    (hBase : envGet env baseVar = .int .w64 base)
    (hLo : envGet env vLo = sliceVal .w64 srcBs offSlice)
    (hHi : envGet env vHi = sliceVal .w64 srcBs (offSlice + 8))
    (hAddr : base + offC = dst + BitVec.ofNat 64 offSlice)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hm_le : m ≤ srcBs.length) (hk_le : kIdx ≤ m)
    (hoff_le_k : offSlice ≤ kIdx) (hbnd : offSlice + 16 ≤ m)
    (hCont : (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs m (max kIdx (offSlice + 16)))) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w64 (base + offC + 8#64) :: .int .w64 8#64 ::
         .int .w64 (base + offC) :: .int .w64 offC :: env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs m kIdx)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        (.pure (.const .w64 offC) [] :: .pure (.bin .add .w64) [baseVar + 1, 0] ::
         .store .w64 0 (vLo + 2) :: .pure (.const .w64 8#64) [] ::
         .pure (.bin .add .w64) [1, 0] :: .store .w64 0 (vHi + 4) :: rest)
        env k := by
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 (base + offC))
    (by change evalCorePureOp _ _ _ (.bin .add .w64) [envGet env baseVar, .int .w64 offC] = _; rw [hBase]; rfl) ?_
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := offSlice) (kNext := max kIdx (offSlice + 8))
    (by simpa [envGet, Val.as64] using hAddr) (by simpa [envGet] using hLo)
    hdst_bound hm_le hk_le hoff_le_k (by dsimp [MemW.bytes]; omega) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 (base + offC + 8#64)) rfl ?_
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := offSlice + 8)
    (kNext := max kIdx (offSlice + 16))
    (by change base + offC + 8#64 = _; rw [hAddr, BitVec.add_assoc, ← BitVec.ofNat_add])
    (by simpa [envGet] using hHi)
    hdst_bound hm_le (by omega) (by omega) (by dsimp [MemW.bytes]; omega)
    (by dsimp [MemW.bytes]; omega) hCont

end V4MemcpySteps

/-! ## 3. Small-Size `memcpy_l2` Block Proofs (`n = 0`, `1..3`, `4..7`, `8..15`, `16..32`) -/

private theorem offsets_1_3_fin :
    ∀ k : Fin 4, 1 ≤ k.val →
      let n := k.val; let off1 := (BitVec.ofNat 64 n >>> 1).toNat; let off2 := n - 1
      off1 + 1 ≤ n ∧ off2 + 1 ≤ n ∧ off1 ≤ 1 ∧ off2 ≤ max 1 (off1 + 1) ∧
      max (max (max 0 (0 + 1)) (off1 + 1)) (off2 + 1) = n := by decide

section SmallBlocks

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {tailPost : List Val → SepProp}

/-- Block 10 (`+0x88`): `ret` returning `x0 = dst`. -/
theorem memcpy_v4_blk10 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)} :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (ptsTo dst .full srcBs)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 10 [.int .w64 dst] := by
  wp_erased_enter_l2
  exact wpOps_ret_memcpy rfl

/-- Block 9 (`+0x6c`): `1 ≤ n ≤ 3` byte copy, branching to block 10. -/
theorem memcpy_v4_blk9 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 1 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 3) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 9
        [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 (src + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 srcBs.length)] := by
  let n := srcBs.length
  let off1 := (BitVec.ofNat 64 n >>> 1).toNat
  let off2 := n - 1
  have hfin := offsets_1_3_fin ⟨n, by omega⟩ hn_lo
  dsimp only at hfin
  rcases hfin with ⟨hoff1_bnd, hoff2_bnd, hoff1_le, hoff2_le, hmax_end⟩
  have hoff1_eq : BitVec.ofNat 64 n >>> ((1#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 off1 := by
    change BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (BitVec.ofNat 64 n >>> 1).toNat
    exact bv64_eq_ofNat_toNat _
  wp_erased_enter_l2
  wp_erased_pure
  refine wpOps_load_src_world (w := .w8) (idx := 0) hsrc_bound (by simp [envGet, Val.as64])
    (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_load_src_world (w := .w8) (idx := off2) hsrc_bound
    (by exact add_len_neg_lit (m := 1) rfl rfl (by omega) rfl) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_load_src_world (w := .w8) (idx := off1) hsrc_bound
    (by change src + (BitVec.ofNat 64 n >>> ((1#64 : BitVec 64).toNat % 64)) = _; rw [hoff1_eq])
    (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_store_dstPrefix_world (w := .w8) (offSlice := 0) (kNext := 1)
    (by simp [envGet, Val.as64]) rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_dstPrefix_world (w := .w8) (offSlice := off1) (kNext := max 1 (off1 + 1))
    (by change dst + (BitVec.ofNat 64 n >>> ((1#64 : BitVec 64).toNat % 64)) = _; rw [hoff1_eq])
    rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) rfl ?_
  wp_erased_pure
  refine wpOps_store_dstPrefix_world (w := .w8) (offSlice := off2) (kNext := srcBs.length)
    (by exact add_len_neg_lit (m := 1) rfl rfl (by omega) rfl) rfl
    hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_)
  rw [dstPrefix_full]
  exact memcpy_v4_blk10

/-- Block 7 (`+0x54`): `4 ≤ n ≤ 7` overlapping 32-bit copy, returning `dst`. -/
theorem memcpy_v4_blk7 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 4 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 7) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 7
        [.int .w64 dst, .int .w64 src,
         .int .w64 (src + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 srcBs.length)] := by
  wp_erased_enter_l2
  refine wpOps_load_src_world (w := .w32) (idx := 0) hsrc_bound (by simp [envGet, Val.as64])
    (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_load_src_world (w := .w32) (idx := srcBs.length - 4) hsrc_bound
    (by exact add_len_neg_lit (m := 4) rfl rfl (by omega) rfl) (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_store_dstPrefix_world (w := .w32) (offSlice := 0) (kNext := 4)
    (by simp [envGet, Val.as64]) rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_dstPrefix_world (w := .w32) (offSlice := srcBs.length - 4) (kNext := srcBs.length)
    (by exact add_len_neg_lit (m := 4) rfl rfl (by omega) rfl) rfl
    hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [dstPrefix_full]
  exact wpOps_ret_memcpy rfl

/-- Block 5 (`+0x38`): `8 ≤ n ≤ 15` overlapping 64-bit copy, returning `dst`. -/
theorem memcpy_v4_blk5 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 8 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 15) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 5
        [.int .w64 dst, .int .w64 src,
         .int .w64 (src + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 srcBs.length)] := by
  wp_erased_enter_l2
  refine wpOps_load_src_world (w := .w64) (idx := 0) hsrc_bound (by simp [envGet, Val.as64])
    (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_load_src_world (w := .w64) (idx := srcBs.length - 8) hsrc_bound
    (by exact add_len_neg_lit (m := 8) rfl rfl (by omega) rfl) (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := 0) (kNext := 8)
    (by simp [envGet, Val.as64]) rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := srcBs.length - 8) (kNext := srcBs.length)
    (by exact add_len_neg_lit (m := 8) rfl rfl (by omega) rfl) rfl
    hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [dstPrefix_full]
  exact wpOps_ret_memcpy rfl

/-- Block 3 (`+0x20`): `16 ≤ n ≤ 32` overlapping 16-byte copy, returning `dst`. -/
theorem memcpy_v4_blk3 {dst src : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 16 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 32) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep
        (memcpyWorld src dq srcBs (DstPrefix dst srcBs srcBs.length 0)) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memcpy_l2 ab
        (memcpyPost dst src dq srcBs) tailPost onExit 3
        [.int .w64 dst, .int .w64 src,
         .int .w64 (src + BitVec.ofNat 64 srcBs.length),
         .int .w64 (dst + BitVec.ofNat 64 srcBs.length)] := by
  wp_erased_enter_l2
  refine wpOps_load_src_world (w := .w64) (idx := 0) hsrc_bound (by simp [envGet, Val.as64])
    (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_load_src_world (w := .w64) (idx := 8) hsrc_bound rfl (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_load_src_world (w := .w64) (idx := srcBs.length - 16) hsrc_bound
    (by exact add_len_neg_lit (m := 16) rfl rfl (by omega) rfl) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_load_src_world (w := .w64) (idx := srcBs.length - 8) hsrc_bound
    (by exact add_len_neg_lit_add (m := 16) (k := 8) rfl rfl (by omega) (by omega))
    (by dsimp [MemW.bytes]; omega) ?_
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := 0) (kNext := 8)
    (by simp [envGet, Val.as64]) rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := 8) (kNext := 16)
    rfl rfl hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := srcBs.length - 16)
    (kNext := max 16 (srcBs.length - 8))
    (by exact add_len_neg_lit (m := 16) rfl rfl (by omega) rfl) rfl
    hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  wp_erased_pure
  refine wpOps_store_dstPrefix_world (w := .w64) (offSlice := srcBs.length - 8) (kNext := srcBs.length)
    (by exact add_len_neg_lit_add (m := 16) (k := 8) rfl rfl (by omega) (by omega)) rfl
    hdst_bound (by omega) (by omega) (by omega)
    (by dsimp [MemW.bytes]; omega) (by dsimp [MemW.bytes]; omega) ?_
  rw [dstPrefix_full]
  exact wpOps_ret_memcpy rfl

end SmallBlocks

end -- public section

end VerifiedLibraries.MuslRust.V4
