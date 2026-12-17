/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
public import VerifiedLibraries.MuslRust.Generated.MemmoveDecomp
public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem

/-!
# `memmove` Generic V4 Shallow Copy Loops & Disjoint Instantiations (`MemmoveBase`)

Shared buffer-slice invariants (`MemmoveDstPrefix`, `DstSuffix`, `FwdBufBs`, `BwdBufBs`),
width-generic `ProofLib.V4.Shallow` buffer load/store steppers (`wpOps_load_buf_shallow`,
`wpOps_store_buf_shallow`), generic ProofLib V4 forward (blocks `3..16`) and backward
(blocks `17..26`) copy-loop proofs parameterized by `Inv : Nat → SepProp`, and their
disjoint-buffer instantiations for `memmove_l2`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.MemmoveDecomp

/-! ## 1. Buffer-Slice Invariants & Pure Helpers -/

/-- Destination buffer `[dst, dst + srcBs.length)` (`k ≤ srcBs.length`) whose first `k` bytes
    hold `srcBs.take k` and whose remaining `srcBs.length - k` bytes are `ptsToUninit`. -/
@[expose] def MemmoveDstPrefix (dst : BitVec 64) (srcBs : List (BitVec 8)) (k : Nat) : SepProp :=
  ptsTo dst .full (srcBs.take k) ∗
    ptsToUninit (dst + BitVec.ofNat 64 k) (srcBs.length - k)

theorem memmoveDstPrefix_zero (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    ptsToUninit dst srcBs.length = MemmoveDstPrefix dst srcBs 0 := by
  unfold MemmoveDstPrefix
  simp only [List.take_zero, ptsTo_nil, AtomSep.atomAddr_add_zero, Nat.sub_zero, emp_sepConj]

theorem memmoveDstPrefix_full (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    MemmoveDstPrefix dst srcBs srcBs.length = ptsTo dst .full srcBs := by
  unfold MemmoveDstPrefix
  simp only [List.take_length, Nat.sub_self, ptsToUninit_zero, sepConj_emp]

/-- Destination buffer `[dst, dst + srcBs.length)` (`rem ≤ srcBs.length`) whose first `rem` bytes
    are `ptsToUninit` and whose trailing `srcBs.length - rem` bytes hold `srcBs.drop rem`. -/
@[expose] def DstSuffix (dst : BitVec 64) (srcBs : List (BitVec 8)) (rem : Nat) : SepProp :=
  ptsToUninit dst rem ∗
    ptsTo (dst + BitVec.ofNat 64 rem) .full (srcBs.drop rem)

theorem dstSuffix_full (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    ptsToUninit dst srcBs.length = DstSuffix dst srcBs srcBs.length := by
  unfold DstSuffix
  simp only [List.drop_length, ptsTo_nil, sepConj_emp]

theorem dstSuffix_zero (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    DstSuffix dst srcBs 0 = ptsTo dst .full srcBs := by
  unfold DstSuffix
  simp only [ptsToUninit_zero, AtomSep.atomAddr_add_zero, List.drop_zero, emp_sepConj]

/-- Current buffer contents after `k` forward-copied bytes (`dstOff ≤ srcOff`). -/
@[expose] def FwdBufBs (bufBs : List (BitVec 8)) (dstOff srcOff k : Nat) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff k)

theorem fwdBufBs_zero (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    FwdBufBs bufBs dstOff srcOff 0 = bufBs := by
  unfold FwdBufBs
  rw [readSlice_zero, writeSlice_nil]

/-- Current buffer contents with `rem` backward-copied bytes remaining (`srcOff ≤ dstOff`). -/
@[expose] def BwdBufBs (bufBs : List (BitVec 8)) (dstOff srcOff n rem : Nat) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice bufBs (dstOff + rem) (AtomSep.Pure.readSlice bufBs (srcOff + rem) (n - rem))

theorem bwdBufBs_full (bufBs : List (BitVec 8)) (dstOff srcOff n : Nat) :
    BwdBufBs bufBs dstOff srcOff n n = bufBs := by
  unfold BwdBufBs
  rw [Nat.sub_self, readSlice_zero, writeSlice_nil]

theorem bwdBufBs_zero (bufBs : List (BitVec 8)) (dstOff srcOff n : Nat) :
    BwdBufBs bufBs dstOff srcOff n 0 =
      AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n) := by
  unfold BwdBufBs
  simp only [Nat.add_zero, Nat.sub_zero]

private theorem take_append_readSlice {bs : List (BitVec 8)} {off w : Nat} :
    bs.take off ++ AtomSep.Pure.readSlice bs off w = bs.take (off + w) :=
  (List.take_add (l := bs) (i := off) (j := w)).symm

private theorem bv64_or_zero_left (x : BitVec 64) : (0#64 ||| x) = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem bv64_add_ofNat (x : BitVec 64) (a b : Nat) :
    (x + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) :=
  AtomSep.atomAddr_add_off_add x a b

private theorem bv64_sub_one_ofNat {n : Nat} :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + BitVec.ofNat 64 1 by
        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]]
  rw [BitVec.add_sub_cancel]

private theorem bv64_sub_eight_ofNat {a b : Nat} :
    BitVec.ofNat 64 (a + (b + 1) * 8) - 8#64 = BitVec.ofNat 64 (a + b * 8) := by
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      show a + (b + 1) * 8 = (a + b * 8) + 8 by omega,
      show BitVec.ofNat 64 ((a + b * 8) + 8) = BitVec.ofNat 64 (a + b * 8) + BitVec.ofNat 64 8 by
        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]]
  rw [BitVec.add_sub_cancel]

/-! ## 2. Width-Generic `Shallow` Buffer & Uninit Store Steppers -/

section WpMemHelpers

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp}

/-- Width-generic `Shallow` load from `ptsTo base dq bs` at byte offset `off`. -/
theorem wpOps_load_buf_shallow {w : MemW} {addrVar : VarId}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hNw : base.toNat + bs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ bs.length)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (Val.decodeLE w (AtomSep.Pure.readSlice bs off w.bytes) :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  rw [← memStateSingleImmut_interp_eq dq base bs] at hCont ⊢
  exact wpOps_cons_load_shallow_off_erased (st := memStateSingleImmut dq base bs) (oid := 0)
    (o := ⟨.immut dq, ⟨base, bs.length⟩⟩) (off := off)
    rfl hNw (memStateSingleImmut_wellSized dq base bs) hAddr hBnd hCont

/-- Width-generic `Shallow` store into `ptsTo base .full fullBs` at byte offset `off`. -/
theorem wpOps_store_buf_shallow {w : MemW} {addrVar valVar : VarId}
    {base : BitVec 64} {fullBs outBs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hNw : base.toNat + fullBs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ fullBs.length)
    (hOut : AtomSep.Pure.writeSlice fullBs off (Val.encodeLE w (envGet env valVar)) = outBs)
    (hCont : (ptsTo base .full outBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full fullBs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  rw [← memStateSingleMut_interp_eq base fullBs]
  refine wpOps_cons_store_shallow_off_erased (st := memStateSingleMut base fullBs) (oid := 0)
    (o := ⟨.mut, ⟨base, fullBs.length⟩⟩) (off := off)
    rfl rfl hNw (memStateSingleMut_wellSized base fullBs) hAddr hBnd ?_
  have hEncLen : (Val.encodeLE w (envGet env valVar)).length = w.bytes := Val.encodeLE_length w _
  have hStEq : Shallow.interp (L := arm64V4Arch.logic)
      ((memStateSingleMut base fullBs).storeVal w ⟨0, off, w.bytes⟩ (envGet env valVar)) =
      ptsTo base .full outBs := by
    change (ptsTo base .full
      (spliceBytes fullBs off w.bytes (Val.encodeLE w (envGet env valVar))) ∗ emp) = _
    have hSplice : spliceBytes fullBs off w.bytes (Val.encodeLE w (envGet env valVar)) = outBs := by
      rw [← hOut]; unfold spliceBytes AtomSep.Pure.writeSlice; rw [hEncLen]
    rw [hSplice, sepConj_emp]
  rw [hStEq]
  exact hCont

private theorem dstPrefix_step_split {dst : BitVec 64} {srcBs : List (BitVec 8)} {pos w : Nat}
    (hdst : dst.toNat + srcBs.length ≤ 2 ^ 64) (hkw : pos + w ≤ srcBs.length) :
    MemmoveDstPrefix dst srcBs pos ⊢
      ptsToUninit (dst + BitVec.ofNat 64 pos) w ∗
        (ptsTo dst .full (srcBs.take pos) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (pos + w)) (srcBs.length - (pos + w))) := by
  have hu_split :
      ptsToUninit (dst + BitVec.ofNat 64 pos) (srcBs.length - pos) =
        (ptsToUninit (dst + BitVec.ofNat 64 pos) w ∗
          ptsToUninit (dst + BitVec.ofNat 64 (pos + w)) (srcBs.length - (pos + w))) := by
    conv => lhs; rw [show srcBs.length - pos = w + (srcBs.length - (pos + w)) by omega]
    rw [ptsToUninit_add (by omega), AtomSep.atomAddr_add_off_add]
  unfold MemmoveDstPrefix; rw [hu_split]; sep_perm

private theorem dstPrefix_step_merge {dst : BitVec 64} {srcBs newBs : List (BitVec 8)} {pos w : Nat}
    (hdst : dst.toNat + srcBs.length ≤ 2 ^ 64) (hkw : pos + w ≤ srcBs.length)
    (hnew : newBs = AtomSep.Pure.readSlice srcBs pos w) :
    (ptsTo (dst + BitVec.ofNat 64 pos) .full newBs ∗
      (ptsTo dst .full (srcBs.take pos) ∗
        ptsToUninit (dst + BitVec.ofNat 64 (pos + w)) (srcBs.length - (pos + w)))) ⊢
      MemmoveDstPrefix dst srcBs (pos + w) := by
  have hlen_tk : (srcBs.take pos).length = pos := by simp; omega
  have hpts_merge :
      (ptsTo dst .full (srcBs.take pos) ∗ ptsTo (dst + BitVec.ofNat 64 pos) .full newBs) =
        ptsTo dst .full (srcBs.take (pos + w)) := by
    rw [hnew]
    have happ := ptsTo_append (addr := dst) (dq := .full)
      (bs1 := srcBs.take pos) (bs2 := AtomSep.Pure.readSlice srcBs pos w)
      (by rw [hlen_tk, AtomSep.Pure.readSlice_length hkw]; omega)
    rw [hlen_tk, take_append_readSlice] at happ
    exact happ.symm
  unfold MemmoveDstPrefix; rw [← hpts_merge]; sep_perm

private theorem wpOps_fwd_store_uninit {w : MemW} {addrVar valVar : VarId}
    {dst : BitVec 64} {srcBs : List (BitVec 8)} {pos : Nat} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 pos)
    (hVal : envGet env valVar = Val.decodeLE w (AtomSep.Pure.readSlice srcBs pos w.bytes))
    (hDst : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hBnd : pos + w.bytes ≤ srcBs.length)
    (hCont : (MemmoveDstPrefix dst srcBs (pos + w.bytes) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (MemmoveDstPrefix dst srcBs pos ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  have hEnc : Val.encodeLE w (envGet env valVar) = AtomSep.Pure.readSlice srcBs pos w.bytes := by
    rw [hVal]; exact Val.encodeLE_decodeLE w (AtomSep.Pure.readSlice_length hBnd)
  refine Entails.trans (sepConj_mono_left R (dstPrefix_step_split hDst hBnd)) ?_
  refine Entails.trans (Q := ptsToUninit (dst + BitVec.ofNat 64 pos) w.bytes ∗
    ((ptsTo dst .full (srcBs.take pos) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (pos + w.bytes)) (srcBs.length - (pos + w.bytes))) ∗ R))
    (by sep_perm) ?_
  refine wpOps_store_uninit_erased (A := arm64V4Arch) hAddr ?_
  simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
  refine Entails.trans (Q := ((ptsTo (dst + BitVec.ofNat 64 pos) .full (Val.encodeLE w (envGet env valVar)) ∗
    (ptsTo dst .full (srcBs.take pos) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (pos + w.bytes)) (srcBs.length - (pos + w.bytes)))) ∗ R))
    (by sep_perm) ?_
  exact Entails.trans (sepConj_mono_left R (dstPrefix_step_merge hDst hBnd hEnc)) hCont

private theorem dstSuffix_step_split {dst : BitVec 64} {srcBs : List (BitVec 8)}
    {remBefore remAfter w : Nat}
    (hDst : dst.toNat + srcBs.length ≤ 2 ^ 64) (hRem : remBefore ≤ srcBs.length)
    (hSub : remAfter + w = remBefore) :
    DstSuffix dst srcBs remBefore ⊢
      ptsToUninit (dst + BitVec.ofNat 64 remAfter) w ∗
        (ptsToUninit dst remAfter ∗
          ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore)) := by
  have hu_split :
      ptsToUninit dst remBefore =
        (ptsToUninit dst remAfter ∗ ptsToUninit (dst + BitVec.ofNat 64 remAfter) w) := by
    rw [← hSub, ptsToUninit_add (by omega)]
  unfold DstSuffix; rw [hu_split]; sep_perm

private theorem dstSuffix_step_merge {dst : BitVec 64} {srcBs newBs : List (BitVec 8)}
    {remBefore remAfter w : Nat}
    (hDst : dst.toNat + srcBs.length ≤ 2 ^ 64) (hRem : remBefore ≤ srcBs.length)
    (hSub : remAfter + w = remBefore)
    (hNew : newBs = AtomSep.Pure.readSlice srcBs remAfter w) :
    (ptsTo (dst + BitVec.ofNat 64 remAfter) .full newBs ∗
      (ptsToUninit dst remAfter ∗
        ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore))) ⊢
      DstSuffix dst srcBs remAfter := by
  have hbnd : remAfter + w ≤ srcBs.length := by omega
  have hpts_merge :
      (ptsTo (dst + BitVec.ofNat 64 remAfter) .full newBs ∗
        ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore)) =
      ptsTo (dst + BitVec.ofNat 64 remAfter) .full (srcBs.drop remAfter) := by
    rw [hNew]
    have hlen_w : (AtomSep.Pure.readSlice srcBs remAfter w).length = w :=
      AtomSep.Pure.readSlice_length hbnd
    have hlen_dr : (srcBs.drop remBefore).length = srcBs.length - remBefore := by simp
    have happ := ptsTo_append (addr := dst + BitVec.ofNat 64 remAfter) (dq := .full)
      (bs1 := AtomSep.Pure.readSlice srcBs remAfter w) (bs2 := srcBs.drop remBefore)
      (by rw [hlen_w, hlen_dr]; omega)
    have hslice_eq :
        AtomSep.Pure.readSlice srcBs remAfter w ++ srcBs.drop remBefore = srcBs.drop remAfter := by
      have h1 := readSlice_append_drop srcBs (rem := remBefore) (w := w) (by omega)
      rwa [show remBefore - w = remAfter by omega] at h1
    rw [hlen_w, AtomSep.atomAddr_add_off_add, hSub, hslice_eq] at happ
    exact happ.symm
  unfold DstSuffix; rw [← hpts_merge]; sep_perm

private theorem wpOps_bwd_store_uninit {w : MemW} {addrVar valVar : VarId}
    {dst : BitVec 64} {srcBs : List (BitVec 8)} {remBefore remAfter : Nat} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 remAfter)
    (hVal : envGet env valVar = Val.decodeLE w (AtomSep.Pure.readSlice srcBs remAfter w.bytes))
    (hDst : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hRem : remBefore ≤ srcBs.length)
    (hSub : remAfter + w.bytes = remBefore)
    (hCont : (DstSuffix dst srcBs remAfter ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (DstSuffix dst srcBs remBefore ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  have hbnd : remAfter + w.bytes ≤ srcBs.length := by omega
  have hEnc : Val.encodeLE w (envGet env valVar) = AtomSep.Pure.readSlice srcBs remAfter w.bytes := by
    rw [hVal]; exact Val.encodeLE_decodeLE w (AtomSep.Pure.readSlice_length hbnd)
  refine Entails.trans (sepConj_mono_left R (dstSuffix_step_split hDst hRem hSub)) ?_
  refine Entails.trans (Q := ptsToUninit (dst + BitVec.ofNat 64 remAfter) w.bytes ∗
    ((ptsToUninit dst remAfter ∗
      ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore)) ∗ R))
    (by sep_perm) ?_
  refine wpOps_store_uninit_erased (A := arm64V4Arch) hAddr ?_
  simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
  refine Entails.trans (Q := ((ptsTo (dst + BitVec.ofNat 64 remAfter) .full (Val.encodeLE w (envGet env valVar)) ∗
    (ptsToUninit dst remAfter ∗
      ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore))) ∗ R))
    (by sep_perm) ?_
  exact Entails.trans (sepConj_mono_left R (dstSuffix_step_merge hDst hRem hSub hEnc)) hCont

end WpMemHelpers

/-! ## 3. Generic Forward (Blocks 3–16) & Backward (Blocks 17–26) V4 WP Loops -/

section GenericLoops

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {post tailPost : List Val → SepProp}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}

/-- Block 27 (`+0x120`): `mov x0, x7; ret`. -/
theorem memmove_wp_ret {P : SepProp} {dst : BitVec 64}
    (hPost : P ⊢ post [.int .w64 dst]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit
      27 [.int .w64 dst] := by
  wp_erased_enter_l2
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_ret_erased (A := arm64V4Arch) ?_)
  simpa [envGetList, envGet, bv64_or_zero_left] using hPost

/-- One atomic `w`-width load/store step over `Inv : Nat → SepProp` at byte offset `off`,
    transitioning `Inv sBefore` to `Inv sAfter`. -/
abbrev StepCopy (w : MemW) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (dst src : BitVec 64) (Inv : Nat → SepProp) (off sBefore sAfter : Nat) : Prop :=
  ∃ v : Val,
    (∀ {env rest cont sVar}, (envGet env sVar).as64 = src + BitVec.ofNat 64 off →
      (Inv sBefore ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) cont) →
      Inv sBefore ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w sVar :: rest) env cont) ∧
    (∀ {env rest cont dVar vVar}, (envGet env dVar).as64 = dst + BitVec.ofNat 64 off →
      envGet env vVar = v →
      (Inv sAfter ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env cont) →
      Inv sBefore ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w dVar vVar :: rest) env cont)

private theorem memmove_wp_fwd_tail_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (tailLeft kBase idx : Nat)
    (hn_lt : n < 2 ^ 64) (hsum : kBase + idx + tailLeft = n)
    (hStep1 : ∀ k, k + 1 ≤ n → StepCopy .w8 envCtx cfg ab onExit dst src Inv k k (k + 1))
    (hRet : Inv n ⊢ post [.int .w64 dst]) :
    Inv (kBase + idx) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 15
        [.int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (dst + BitVec.ofNat 64 kBase),
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 (idx + tailLeft)),
         .int .w64 (src + BitVec.ofNat 64 kBase)] := by
  induction tailLeft generalizing idx with
  | zero =>
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hcmp
      · rw [show kBase + idx = n by omega]
        exact memmove_wp_ret hRet
      · exfalso; simp at hcmp
  | succ t ih =>
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hcmp
      · exfalso
        have heq : BitVec.ofNat 64 (idx + (t + 1)) = BitVec.ofNat 64 idx := LawfulBEq.eq_of_beq hcmp
        have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
      · wp_erased_enter_l2
        wp_erased_pure
        obtain ⟨_, hLd, hSt⟩ := hStep1 (kBase + idx) (by omega)
        refine hLd (by exact bv64_add_ofNat src kBase idx) ?_
        wp_erased_pure
        refine hSt (by exact bv64_add_ofNat dst kBase idx) rfl ?_
        wp_erased_pure
        wp_erased_term
        have hx1' : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hx1', show kBase + idx + 1 = kBase + (idx + 1) by omega,
            show idx + (t + 1) = idx + 1 + t by omega]
        exact ih (idx + 1) (by omega)

private theorem memmove_wp_fwd_tail_enter_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (kBase rem : Nat)
    (hn_lt : n < 2 ^ 64) (hsum : kBase + rem = n)
    (hStep1 : ∀ k, k + 1 ≤ n → StepCopy .w8 envCtx cfg ab onExit dst src Inv k k (k + 1))
    (hRet : Inv n ⊢ post [.int .w64 dst]) :
    Inv kBase ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 14
        [.int .w64 (dst + BitVec.ofNat 64 kBase),
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 (src + BitVec.ofNat 64 kBase)] := by
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  simpa only [Nat.add_zero, Nat.zero_add] using
    memmove_wp_fwd_tail_generic (envCtx := envCtx) (cfg := cfg) (ab := ab)
      (post := post) (tailPost := tailPost) (onExit := onExit)
      Inv rem kBase 0 hn_lt (by omega) hStep1 hRet

private theorem memmove_wp_fwd_words_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (wordsLeft k wIdx rem : Nat)
    (hn_lt : n < 2 ^ 64) (hrem_eq : k + rem = n) (hw_sum : wIdx + wordsLeft = rem / 8)
    (hStep1 : ∀ j, j + 1 ≤ n → StepCopy .w8 envCtx cfg ab onExit dst src Inv j j (j + 1))
    (hStep8 : ∀ j, j + 8 ≤ n → StepCopy .w64 envCtx cfg ab onExit dst src Inv j j (j + 8))
    (hRet : Inv n ⊢ post [.int .w64 dst]) :
    Inv (k + wIdx * 8) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 11
        [.int .w64 (BitVec.ofNat 64 rem),
         .int .w64 (dst + BitVec.ofNat 64 k),
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 (rem / 8)),
         .int .w64 (src + BitVec.ofNat 64 k),
         .int .w64 (BitVec.ofNat 64 (wIdx * 8)),
         .int .w64 (BitVec.ofNat 64 ((rem / 8) * 8))] := by
  induction wordsLeft generalizing wIdx with
  | zero =>
      have hw_eq : wIdx = rem / 8 := by omega
      subst hw_eq
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hcmp
      · exfalso; simp at hcmp
      · wp_erased_enter_l2
        wp_erased_pure
        wp_erased_term
        rw [sub_lsl3_div8_eq (rem := rem) (by omega),
            bv64_add_ofNat dst k (rem / 8 * 8), bv64_add_ofNat src k (rem / 8 * 8)]
        exact memmove_wp_fwd_tail_enter_generic Inv (k + rem / 8 * 8) (rem % 8) hn_lt (by omega) hStep1 hRet
  | succ w ih =>
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hcmp
      · wp_erased_enter_l2
        wp_erased_pure
        obtain ⟨_, hLd, hSt⟩ := hStep8 (k + wIdx * 8) (by omega)
        refine hLd (by exact bv64_add_ofNat src k (wIdx * 8)) ?_
        wp_erased_pure
        refine hSt (by exact bv64_add_ofNat dst k (wIdx * 8)) rfl ?_
        wp_erased_pure
        wp_erased_term
        have hx5' : BitVec.ofNat 64 (wIdx * 8) + 8#64 = BitVec.ofNat 64 ((wIdx + 1) * 8) := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul]
        rw [hx5', show k + wIdx * 8 + 8 = k + (wIdx + 1) * 8 by omega]
        exact ih (wIdx + 1) (by omega)
      · exfalso
        simp only [bne_eq_false_iff_eq] at hcmp
        have ht := congrArg BitVec.toNat hcmp; simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega

private theorem memmove_wp_fwd_head_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (rem k : Nat)
    (hn_lt : n < 2 ^ 64) (hrem_eq : k + rem = n)
    (hStep1 : ∀ j, j + 1 ≤ n → StepCopy .w8 envCtx cfg ab onExit dst src Inv j j (j + 1))
    (hStep8 : ∀ j, j + 8 ≤ n → StepCopy .w64 envCtx cfg ab onExit dst src Inv j j (j + 8))
    (hRet : Inv n ⊢ post [.int .w64 dst]) :
    Inv k ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 5
        [.int .w64 (dst + BitVec.ofNat 64 k),
         .int .w64 (src + BitVec.ofNat 64 n),
         .int .w64 dst,
         .int .w64 (src + BitVec.ofNat 64 n),
         .int .w64 (src + BitVec.ofNat 64 k)] := by
  induction rem generalizing k with
  | zero =>
      have hk_full : k = n := by omega
      rw [hk_full]
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hAligned
      · have hrem0 : (src + BitVec.ofNat 64 n) - (src + BitVec.ofNat 64 n) = BitVec.ofNat 64 0 := by simp
        have hx5_0 : (dst + BitVec.ofNat 64 n) &&& 7#64 = BitVec.ofNat 64 0 := LawfulBEq.eq_of_beq hAligned
        rw [hrem0, hx5_0]
        wp_erased_enter_l2
        wp_erased_pure
        wp_erased_term
        rw [show (BitVec.ofNat 64 0 >>> 3) = BitVec.ofNat 64 0 from rfl,
            show (BitVec.ofNat 64 0 &&& 0xfffffffffffffff8#64) = BitVec.ofNat 64 0 from rfl]
        simpa only [Nat.add_zero, Nat.zero_mul, Nat.zero_div] using
          memmove_wp_fwd_words_generic (envCtx := envCtx) (cfg := cfg) (ab := ab)
            (post := post) (tailPost := tailPost) (onExit := onExit)
            Inv 0 n 0 0 hn_lt (by omega) (by omega) hStep1 hStep8 hRet
      · wp_erased_enter_l2
        wp_erased_pure
        wp_erased_split hEq
        · exact memmove_wp_ret hRet
        · exfalso; simp at hEq
  | succ r ih =>
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hAligned
      · have hrem_bv : (src + BitVec.ofNat 64 n) - (src + BitVec.ofNat 64 k) = BitVec.ofNat 64 (r + 1) := by
          have h := sub_add_ofNat_eq src (n := n) (k := k) (by omega)
          rw [show n - k = r + 1 by omega] at h; exact h
        have hx5_0 : (dst + BitVec.ofNat 64 k) &&& 7#64 = BitVec.ofNat 64 0 := LawfulBEq.eq_of_beq hAligned
        rw [hrem_bv, hx5_0]
        wp_erased_enter_l2
        wp_erased_pure
        wp_erased_term
        rw [lsr3_ofNat_eq (rem := r + 1) (by omega), and_not7_ofNat_eq (rem := r + 1) (by omega)]
        simpa only [Nat.zero_mul, Nat.add_zero] using
          memmove_wp_fwd_words_generic (envCtx := envCtx) (cfg := cfg) (ab := ab)
            (post := post) (tailPost := tailPost) (onExit := onExit)
            Inv ((r + 1) / 8) k 0 (r + 1) hn_lt (by omega) (by omega) hStep1 hStep8 hRet
      · wp_erased_enter_l2
        wp_erased_pure
        wp_erased_split hEq
        · exfalso
          have hk_eq := (add_ofNat_eq_iff src (by omega) hn_lt).mp (LawfulBEq.eq_of_beq hEq); omega
        · wp_erased_enter_l2
          wp_erased_pure
          obtain ⟨_, hLd, hSt⟩ := hStep1 k (by omega)
          refine hLd rfl ?_
          wp_erased_pure
          refine hSt rfl rfl ?_
          wp_erased_term
          rw [bv64_add_ofNat dst k 1, bv64_add_ofNat src k 1]
          exact ih (k + 1) (by omega)

/-- Generic forward copy loop proof (Block 3, `+0x038`) parameterized by `Inv : Nat → SepProp`. -/
theorem memmove_wp_fwd_generic {dst src par : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (hn_lt : n < 2 ^ 64)
    (hStep1 : ∀ j, j + 1 ≤ n → StepCopy .w8 envCtx cfg ab onExit dst src Inv j j (j + 1))
    (hStep8 : ∀ j, j + 8 ≤ n → StepCopy .w64 envCtx cfg ab onExit dst src Inv j j (j + 8))
    (hRet : Inv n ⊢ post [.int .w64 dst]) :
    Inv 0 ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 3
        [.int .w64 dst,
         .int .w64 par,
         .int .w64 (BitVec.ofNat 64 n),
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 n),
         .int .w64 src,
         .int .w64 (src - BitVec.ofNat 64 n)] := by
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_split hpar
  · wp_erased_enter_l2
    wp_erased_pure
    wp_erased_term
    rw [bv64_or_zero_left dst]
    simpa only [AtomSep.atomAddr_add_zero] using
      memmove_wp_fwd_tail_enter_generic (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (post := post) (tailPost := tailPost) (onExit := onExit)
        Inv 0 n hn_lt (by omega) hStep1 hRet
  · wp_erased_enter_l2
    wp_erased_pure
    wp_erased_term
    rw [memmove_src_end src (BitVec.ofNat 64 n), bv64_or_zero_left dst]
    simpa only [AtomSep.atomAddr_add_zero] using
      memmove_wp_fwd_head_generic (envCtx := envCtx) (cfg := cfg) (ab := ab)
        (post := post) (tailPost := tailPost) (onExit := onExit)
        Inv n 0 hn_lt (by omega) hStep1 hStep8 hRet

private theorem memmove_wp_bwd_bytes_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (rem : Nat)
    (hn_lt : n < 2 ^ 64) (hrem_le : rem ≤ n)
    (hStep1 : ∀ r, r + 1 ≤ n → StepCopy .w8 envCtx cfg ab onExit dst src Inv r (r + 1) r)
    (hRet : Inv 0 ⊢ post [.int .w64 dst]) :
    Inv rem ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 18
        [.int .w64 dst,
         .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 src] := by
  induction rem with
  | zero =>
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hcmp
      · exact memmove_wp_ret hRet
      · exfalso; simp at hcmp
  | succ r ih =>
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hcmp
      · exfalso
        have heq : BitVec.ofNat 64 (r + 1) = 0#64 := LawfulBEq.eq_of_beq hcmp
        have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      · wp_erased_enter_l2
        wp_erased_pure
        have hsub1 : BitVec.ofNat 64 (r + 1) - 1#64 = BitVec.ofNat 64 r := bv64_sub_one_ofNat (n := r)
        obtain ⟨_, hLd, hSt⟩ := hStep1 r hrem_le
        refine hLd (by change src + (BitVec.ofNat 64 (r + 1) - 1#64) = _; rw [hsub1]) ?_
        wp_erased_pure
        refine hSt (by change dst + (BitVec.ofNat 64 (r + 1) - 1#64) = _; rw [hsub1]) rfl ?_
        wp_erased_term
        rw [hsub1]
        exact ih (by omega)

private theorem memmove_wp_bwd_words_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (words remOrig : Nat)
    (hn_lt : n < 2 ^ 64) (hrem_le : remOrig ≤ n) (hw_le : remOrig % 8 + words * 8 ≤ remOrig)
    (hStep1 : ∀ r, r + 1 ≤ n → StepCopy .w8 envCtx cfg ab onExit dst src Inv r (r + 1) r)
    (hStep8 : ∀ r0 r1, r1 ≤ n → r0 + 8 = r1 → StepCopy .w64 envCtx cfg ab onExit dst src Inv r0 r1 r0)
    (hRet : Inv 0 ⊢ post [.int .w64 dst]) :
    Inv (remOrig % 8 + words * 8) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 25
        [.int .w64 (BitVec.ofNat 64 (remOrig % 8 + words * 8)),
         .int .w64 (BitVec.ofNat 64 (remOrig % 8)),
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 remOrig),
         .int .w64 src] := by
  induction words with
  | zero =>
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hcmp
      · exfalso; simp at hcmp
      · wp_erased_enter_l2
        wp_erased_pure
        wp_erased_term
        rw [and_7_ofNat_eq remOrig]
        simpa only [Nat.zero_mul, Nat.add_zero] using
          memmove_wp_bwd_bytes_generic (envCtx := envCtx) (cfg := cfg) (ab := ab)
            (post := post) (tailPost := tailPost) (onExit := onExit)
            Inv (remOrig % 8) hn_lt (by omega) hStep1 hRet
  | succ w ih =>
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hcmp
      · rw [bv64_sub_eight_ofNat (a := remOrig % 8) (b := w)]
        wp_erased_enter_l2
        wp_erased_pure
        obtain ⟨_, hLd, hSt⟩ := hStep8 (remOrig % 8 + w * 8) (remOrig % 8 + (w + 1) * 8) (by omega) (by omega)
        refine hLd rfl ?_
        wp_erased_pure
        refine hSt rfl rfl ?_
        wp_erased_term
        exact ih (by omega)
      · exfalso
        simp only [bne_eq_false_iff_eq] at hcmp
        have ht := congrArg BitVec.toNat hcmp; simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega

private theorem memmove_wp_bwd_tail_generic {dst src : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (rem : Nat)
    (hn_lt : n < 2 ^ 64) (hrem_le : rem ≤ n)
    (hStep1 : ∀ r, r + 1 ≤ n → StepCopy .w8 envCtx cfg ab onExit dst src Inv r (r + 1) r)
    (hStep8 : ∀ r0 r1, r1 ≤ n → r0 + 8 = r1 → StepCopy .w64 envCtx cfg ab onExit dst src Inv r0 r1 r0)
    (hRet : Inv 0 ⊢ post [.int .w64 dst]) :
    Inv rem ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 20
        [.int .w64 dst,
         .int .w64 (BitVec.ofNat 64 rem),
         .int .w64 src] := by
  induction rem with
  | zero =>
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hAligned
      · wp_erased_enter_l2
        wp_erased_pure
        wp_erased_term
        rw [show (BitVec.ofNat 64 0 &&& 7#64) = BitVec.ofNat 64 0 from rfl, bv64_or_zero_left _]
        simpa only [Nat.zero_mod, Nat.zero_mul, Nat.add_zero] using
          memmove_wp_bwd_words_generic (envCtx := envCtx) (cfg := cfg) (ab := ab)
            (post := post) (tailPost := tailPost) (onExit := onExit)
            Inv 0 0 hn_lt (by omega) (by omega) hStep1 hStep8 hRet
      · wp_erased_enter_l2
        wp_erased_pure
        wp_erased_split hcmp
        · exact memmove_wp_ret hRet
        · exfalso; simp at hcmp
  | succ r ih =>
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hAligned
      · wp_erased_enter_l2
        wp_erased_pure
        wp_erased_term
        have hdiv_mod : (r + 1) % 8 + ((r + 1) / 8) * 8 = r + 1 := by omega
        rw [and_7_ofNat_eq (r + 1), bv64_or_zero_left _]
        simpa only [hdiv_mod] using
          memmove_wp_bwd_words_generic (envCtx := envCtx) (cfg := cfg) (ab := ab)
            (post := post) (tailPost := tailPost) (onExit := onExit)
            Inv ((r + 1) / 8) (r + 1) hn_lt hrem_le (by omega) hStep1 hStep8 hRet
      · rw [bv64_sub_one_ofNat (n := r)]
        wp_erased_enter_l2
        wp_erased_pure
        wp_erased_split hcmp
        · exfalso
          have heq : BitVec.ofNat 64 (r + 1) = 0#64 := LawfulBEq.eq_of_beq hcmp
          have ht := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at ht
          rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
        · wp_erased_enter_l2
          wp_erased_pure
          obtain ⟨_, hLd, hSt⟩ := hStep1 r hrem_le
          refine hLd rfl ?_
          wp_erased_pure
          refine hSt rfl rfl ?_
          wp_erased_term
          rw [bv64_or_zero_left _]
          exact ih (by omega)

/-- Generic backward copy loop proof (Block 17, `+0x0bc`) parameterized by `Inv : Nat → SepProp`. -/
theorem memmove_wp_bwd_generic {dst src par : BitVec 64} {n : Nat}
    (Inv : Nat → SepProp) (hn_lt : n < 2 ^ 64)
    (hStep1 : ∀ r, r + 1 ≤ n → StepCopy .w8 envCtx cfg ab onExit dst src Inv r (r + 1) r)
    (hStep8 : ∀ r0 r1, r1 ≤ n → r0 + 8 = r1 → StepCopy .w64 envCtx cfg ab onExit dst src Inv r0 r1 r0)
    (hRet : Inv 0 ⊢ post [.int .w64 dst]) :
    Inv n ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 17
        [.int .w64 par,
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 n),
         .int .w64 src] := by
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_split hpar
  · exact memmove_wp_bwd_tail_generic Inv n hn_lt (Nat.le_refl _) hStep1 hStep8 hRet
  · exact memmove_wp_bwd_bytes_generic Inv n hn_lt (Nat.le_refl _) hStep1 hRet

/-! ## 4. Disjoint-Buffer Forward & Backward Instantiations -/

/-- Block 3 (`+0x038`): forward disjoint copy (unaligned byte loop or aligned 8-byte word loop). -/
theorem memmove_wp_fwd_disj {dq : Dfrac} {dst src par : BitVec 64}
    {srcBs : List (BitVec 8)}
    (hn_lt : srcBs.length < 2 ^ 64)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hRet : (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs) ⊢ post [.int .w64 dst]) :
    (ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 3
        [.int .w64 dst,
         .int .w64 par,
         .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 src,
         .int .w64 (src - BitVec.ofNat 64 srcBs.length)] := by
  rw [memmoveDstPrefix_zero dst srcBs]
  refine memmove_wp_fwd_generic (fun k => MemmoveDstPrefix dst srcBs k ∗ ptsTo src dq srcBs)
    hn_lt ?_ ?_ (by rw [memmoveDstPrefix_full]; exact hRet)
  · intro k hbnd
    refine ⟨Val.decodeLE .w8 (AtomSep.Pure.readSlice srcBs k 1), ?_, ?_⟩
    · intro env rest cont sVar hAddr hCont
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
      refine wpOps_load_buf_shallow (w := .w8) hsrc_bound hAddr (by dsimp [MemW.bytes]; omega) ?_
      exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont
    · intro env rest cont dVar vVar hAddr hVal hCont
      exact wpOps_fwd_store_uninit (w := .w8) hAddr hVal hdst_bound (by dsimp [MemW.bytes]; omega) hCont
  · intro k hbnd
    refine ⟨Val.decodeLE .w64 (AtomSep.Pure.readSlice srcBs k 8), ?_, ?_⟩
    · intro env rest cont sVar hAddr hCont
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
      refine wpOps_load_buf_shallow (w := .w64) hsrc_bound hAddr (by dsimp [MemW.bytes]; omega) ?_
      exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont
    · intro env rest cont dVar vVar hAddr hVal hCont
      exact wpOps_fwd_store_uninit (w := .w64) hAddr hVal hdst_bound (by dsimp [MemW.bytes]; omega) hCont

/-- Block 17 (`+0x0bc`): backward disjoint copy (aligned 8-byte word loop or unaligned byte loop). -/
theorem memmove_wp_bwd_disj {dq : Dfrac} {dst src par : BitVec 64}
    {srcBs : List (BitVec 8)}
    (hn_lt : srcBs.length < 2 ^ 64)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hRet : (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs) ⊢ post [.int .w64 dst]) :
    (ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 17
        [.int .w64 par,
         .int .w64 dst,
         .int .w64 (BitVec.ofNat 64 srcBs.length),
         .int .w64 src] := by
  rw [dstSuffix_full dst srcBs]
  refine memmove_wp_bwd_generic (fun rem => DstSuffix dst srcBs rem ∗ ptsTo src dq srcBs)
    hn_lt ?_ ?_ (by rw [dstSuffix_zero]; exact hRet)
  · intro r hbnd
    refine ⟨Val.decodeLE .w8 (AtomSep.Pure.readSlice srcBs r 1), ?_, ?_⟩
    · intro env rest cont sVar hAddr hCont
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
      refine wpOps_load_buf_shallow (w := .w8) hsrc_bound hAddr (by dsimp [MemW.bytes]; omega) ?_
      exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont
    · intro env rest cont dVar vVar hAddr hVal hCont
      exact wpOps_bwd_store_uninit (w := .w8) hAddr hVal hdst_bound hbnd rfl hCont
  · intro r0 r1 hr1 hsub
    have hbnd : r0 + 8 ≤ srcBs.length := by omega
    refine ⟨Val.decodeLE .w64 (AtomSep.Pure.readSlice srcBs r0 8), ?_, ?_⟩
    · intro env rest cont sVar hAddr hCont
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
      refine wpOps_load_buf_shallow (w := .w64) hsrc_bound hAddr (by dsimp [MemW.bytes]; omega) ?_
      exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont
    · intro env rest cont dVar vVar hAddr hVal hCont
      exact wpOps_bwd_store_uninit (w := .w64) hAddr hVal hdst_bound hr1 hsub hCont

end GenericLoops

end VerifiedLibraries.MuslRust

end -- public section
