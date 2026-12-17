/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Generated.MemmoveDecomp
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.MuslRust.Proofs.Leaves.MemmoveBase
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem

/-!
# `memmove` (`MuslRust` AArch64 `src/string/memmove.c` ProofLib V4 Shallow Proof)

Proves `memmoveAtom` (`296` bytes, `74` insns, tail-calling `memcpy` at `+0x68` when
`(src - n) - dst <=u -2n`, and otherwise running forward or backward 8-byte aligned word +
byte copy loops) via ProofLib V4 Shallow (`memmove_l2`, `memmove_lowerSound` `NoTpidr`) against:
- `memmoveSpec` (disjoint buffers from `Contracts.lean`, unconditionally for any `dq : Dfrac`),
- `memmoveUninitNeSpec` / `memmoveUninitSpec` (destination `ptsToUninit`),
- `memmoveInBufSpec` (overlapping or non-overlapping slices within a single `ptsTo base .full bufBs`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.MemmoveDecomp

/-! ## 1. Pure In-Buffer Step Lemmas & Loop Instantiations -/

private theorem bv64_or_zero_left (x : BitVec 64) : (0#64 ||| x) = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem fwdBufBs_len {bufBs : List (BitVec 8)} {dstOff srcOff k n : Nat}
    (hdst : dstOff + n ≤ bufBs.length) (hsrc : srcOff + n ≤ bufBs.length) (hk : k ≤ n) :
    (FwdBufBs bufBs dstOff srcOff k).length = bufBs.length :=
  AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.readSlice_length (by omega)]; omega)

private theorem bwdBufBs_len {bufBs : List (BitVec 8)} {dstOff srcOff n rem : Nat}
    (hdst : dstOff + n ≤ bufBs.length) (hsrc : srcOff + n ≤ bufBs.length) (hrem : rem ≤ n) :
    (BwdBufBs bufBs dstOff srcOff n rem).length = bufBs.length :=
  AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.readSlice_length (by omega)]; omega)

private theorem fwd_step {bufBs : List (BitVec 8)} {dstOff srcOff n w : Nat} (k : Nat)
    (hle : dstOff ≤ srcOff) (hdst : dstOff + n ≤ bufBs.length)
    (hsrc : srcOff + n ≤ bufBs.length) (hkw : k + w ≤ n) :
    AtomSep.Pure.writeSlice (FwdBufBs bufBs dstOff srcOff k) (dstOff + k)
      (AtomSep.Pure.readSlice (FwdBufBs bufBs dstOff srcOff k) (srcOff + k) w) =
    FwdBufBs bufBs dstOff srcOff (k + w) := by
  unfold FwdBufBs
  rw [fwd_read_eq hle hdst hsrc hkw]
  exact fwd_write_step hdst hsrc hkw

private theorem bwd_step {bufBs : List (BitVec 8)} {dstOff srcOff n w : Nat} (r0 r1 : Nat)
    (hle : srcOff ≤ dstOff) (hdst : dstOff + n ≤ bufBs.length)
    (hsrc : srcOff + n ≤ bufBs.length) (hr1 : r1 ≤ n) (hsub : r0 + w = r1) :
    AtomSep.Pure.writeSlice (BwdBufBs bufBs dstOff srcOff n r1) (dstOff + r0)
      (AtomSep.Pure.readSlice (BwdBufBs bufBs dstOff srcOff n r1) (srcOff + r0) w) =
    BwdBufBs bufBs dstOff srcOff n r0 := by
  have hw : w ≤ r1 := by omega
  have hr0 : r1 - w = r0 := by omega
  subst hr0
  unfold BwdBufBs
  rw [bwd_read_eq (w := w) hle hdst hsrc hr1 hw]
  exact bwd_write_step (w := w) hdst hsrc hr1 hw

section InBufLoops

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {post tailPost : List Val → SepProp}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}

private theorem memmove_wp_fwd_inbuf {base par : BitVec 64} {bufBs : List (BitVec 8)}
    {dstOff srcOff n : Nat}
    (hle : dstOff ≤ srcOff)
    (hdst : dstOff + n ≤ bufBs.length)
    (hsrc : srcOff + n ≤ bufBs.length)
    (hbase : base.toNat + bufBs.length ≤ 2 ^ 64)
    (hn_lt : n < 2 ^ 64)
    (hRet : ptsTo base .full (FwdBufBs bufBs dstOff srcOff n) ⊢
      post [.int .w64 (base + BitVec.ofNat 64 dstOff)]) :
    ptsTo base .full bufBs ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 3
        [.int .w64 (base + BitVec.ofNat 64 dstOff),
         .int .w64 par,
         .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (base + BitVec.ofNat 64 dstOff),
         .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (base + BitVec.ofNat 64 srcOff),
         .int .w64 ((base + BitVec.ofNat 64 srcOff) - BitVec.ofNat 64 n)] := by
  rw [← fwdBufBs_zero bufBs dstOff srcOff]
  refine memmove_wp_fwd_generic (fun k => ptsTo base .full (FwdBufBs bufBs dstOff srcOff k))
    hn_lt ?_ ?_ hRet
  · intro k hkw
    have hlen : (FwdBufBs bufBs dstOff srcOff k).length = bufBs.length :=
      fwdBufBs_len hdst hsrc (by omega)
    have hnw : base.toNat + (FwdBufBs bufBs dstOff srcOff k).length ≤ 2 ^ 64 := by rw [hlen]; exact hbase
    have hbndS : srcOff + k + 1 ≤ (FwdBufBs bufBs dstOff srcOff k).length := by rw [hlen]; omega
    have hbndD : dstOff + k + 1 ≤ (FwdBufBs bufBs dstOff srcOff k).length := by rw [hlen]; omega
    refine ⟨Val.decodeLE .w8 (AtomSep.Pure.readSlice (FwdBufBs bufBs dstOff srcOff k) (srcOff + k) 1), ?_, ?_⟩
    · intro env rest cont sVar hAddr hCont
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      refine wpOps_load_buf_shallow (w := .w8) (base := base) (off := srcOff + k)
        hnw (by rw [hAddr, AtomSep.atomAddr_add_off_add]) (by dsimp [MemW.bytes]; exact hbndS) ?_
      exact Entails.trans (Entails.of_eq (sepConj_emp _)) hCont
    · intro env rest cont dVar vVar hAddr hVal hCont
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      refine wpOps_store_buf_shallow (w := .w8) (base := base) (off := dstOff + k)
        (outBs := FwdBufBs bufBs dstOff srcOff (k + 1))
        hnw (by rw [hAddr, AtomSep.atomAddr_add_off_add]) (by dsimp [MemW.bytes]; exact hbndD)
        (by
          rw [hVal, Val.encodeLE_decodeLE .w8 (AtomSep.Pure.readSlice_length hbndS)]
          exact fwd_step k hle hdst hsrc hkw) ?_
      exact Entails.trans (Entails.of_eq (sepConj_emp _)) hCont
  · intro k hkw
    have hlen : (FwdBufBs bufBs dstOff srcOff k).length = bufBs.length :=
      fwdBufBs_len hdst hsrc (by omega)
    have hnw : base.toNat + (FwdBufBs bufBs dstOff srcOff k).length ≤ 2 ^ 64 := by rw [hlen]; exact hbase
    have hbndS : srcOff + k + 8 ≤ (FwdBufBs bufBs dstOff srcOff k).length := by rw [hlen]; omega
    have hbndD : dstOff + k + 8 ≤ (FwdBufBs bufBs dstOff srcOff k).length := by rw [hlen]; omega
    refine ⟨Val.decodeLE .w64 (AtomSep.Pure.readSlice (FwdBufBs bufBs dstOff srcOff k) (srcOff + k) 8), ?_, ?_⟩
    · intro env rest cont sVar hAddr hCont
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      refine wpOps_load_buf_shallow (w := .w64) (base := base) (off := srcOff + k)
        hnw (by rw [hAddr, AtomSep.atomAddr_add_off_add]) (by dsimp [MemW.bytes]; exact hbndS) ?_
      exact Entails.trans (Entails.of_eq (sepConj_emp _)) hCont
    · intro env rest cont dVar vVar hAddr hVal hCont
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      refine wpOps_store_buf_shallow (w := .w64) (base := base) (off := dstOff + k)
        (outBs := FwdBufBs bufBs dstOff srcOff (k + 8))
        hnw (by rw [hAddr, AtomSep.atomAddr_add_off_add]) (by dsimp [MemW.bytes]; exact hbndD)
        (by
          rw [hVal, Val.encodeLE_decodeLE .w64 (AtomSep.Pure.readSlice_length hbndS)]
          exact fwd_step k hle hdst hsrc hkw) ?_
      exact Entails.trans (Entails.of_eq (sepConj_emp _)) hCont

private theorem memmove_wp_bwd_inbuf {base par : BitVec 64} {bufBs : List (BitVec 8)}
    {dstOff srcOff n : Nat}
    (hle : srcOff ≤ dstOff)
    (hdst : dstOff + n ≤ bufBs.length)
    (hsrc : srcOff + n ≤ bufBs.length)
    (hbase : base.toNat + bufBs.length ≤ 2 ^ 64)
    (hn_lt : n < 2 ^ 64)
    (hRet : ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n)) ⊢
      post [.int .w64 (base + BitVec.ofNat 64 dstOff)]) :
    ptsTo base .full bufBs ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg memmove_l2 ab post tailPost onExit 17
        [.int .w64 par,
         .int .w64 (base + BitVec.ofNat 64 dstOff),
         .int .w64 (BitVec.ofNat 64 n),
         .int .w64 (base + BitVec.ofNat 64 srcOff)] := by
  rw [← bwdBufBs_full bufBs dstOff srcOff n]
  refine memmove_wp_bwd_generic (fun rem => ptsTo base .full (BwdBufBs bufBs dstOff srcOff n rem))
    hn_lt ?_ ?_ (by rw [bwdBufBs_zero]; exact hRet)
  · intro r hrem
    have hlen : (BwdBufBs bufBs dstOff srcOff n (r + 1)).length = bufBs.length :=
      bwdBufBs_len hdst hsrc hrem
    have hnw : base.toNat + (BwdBufBs bufBs dstOff srcOff n (r + 1)).length ≤ 2 ^ 64 := by
      rw [hlen]; exact hbase
    have hbndS : srcOff + r + 1 ≤ (BwdBufBs bufBs dstOff srcOff n (r + 1)).length := by rw [hlen]; omega
    have hbndD : dstOff + r + 1 ≤ (BwdBufBs bufBs dstOff srcOff n (r + 1)).length := by rw [hlen]; omega
    refine ⟨Val.decodeLE .w8 (AtomSep.Pure.readSlice (BwdBufBs bufBs dstOff srcOff n (r + 1)) (srcOff + r) 1),
      ?_, ?_⟩
    · intro env rest cont sVar hAddr hCont
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      refine wpOps_load_buf_shallow (w := .w8) (base := base) (off := srcOff + r)
        hnw (by rw [hAddr, AtomSep.atomAddr_add_off_add]) (by dsimp [MemW.bytes]; exact hbndS) ?_
      exact Entails.trans (Entails.of_eq (sepConj_emp _)) hCont
    · intro env rest cont dVar vVar hAddr hVal hCont
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      refine wpOps_store_buf_shallow (w := .w8) (base := base) (off := dstOff + r)
        (outBs := BwdBufBs bufBs dstOff srcOff n r)
        hnw (by rw [hAddr, AtomSep.atomAddr_add_off_add]) (by dsimp [MemW.bytes]; exact hbndD)
        (by
          rw [hVal, Val.encodeLE_decodeLE .w8 (AtomSep.Pure.readSlice_length hbndS)]
          exact bwd_step r (r + 1) hle hdst hsrc hrem rfl) ?_
      exact Entails.trans (Entails.of_eq (sepConj_emp _)) hCont
  · intro r0 r1 hr1 hsub
    have hlen : (BwdBufBs bufBs dstOff srcOff n r1).length = bufBs.length :=
      bwdBufBs_len hdst hsrc hr1
    have hnw : base.toNat + (BwdBufBs bufBs dstOff srcOff n r1).length ≤ 2 ^ 64 := by
      rw [hlen]; exact hbase
    have hbndS : srcOff + r0 + 8 ≤ (BwdBufBs bufBs dstOff srcOff n r1).length := by rw [hlen]; omega
    have hbndD : dstOff + r0 + 8 ≤ (BwdBufBs bufBs dstOff srcOff n r1).length := by rw [hlen]; omega
    refine ⟨Val.decodeLE .w64 (AtomSep.Pure.readSlice (BwdBufBs bufBs dstOff srcOff n r1) (srcOff + r0) 8),
      ?_, ?_⟩
    · intro env rest cont sVar hAddr hCont
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      refine wpOps_load_buf_shallow (w := .w64) (base := base) (off := srcOff + r0)
        hnw (by rw [hAddr, AtomSep.atomAddr_add_off_add]) (by dsimp [MemW.bytes]; exact hbndS) ?_
      exact Entails.trans (Entails.of_eq (sepConj_emp _)) hCont
    · intro env rest cont dVar vVar hAddr hVal hCont
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      refine wpOps_store_buf_shallow (w := .w64) (base := base) (off := dstOff + r0)
        (outBs := BwdBufBs bufBs dstOff srcOff n r0)
        hnw (by rw [hAddr, AtomSep.atomAddr_add_off_add]) (by dsimp [MemW.bytes]; exact hbndD)
        (by
          rw [hVal, Val.encodeLE_decodeLE .w64 (AtomSep.Pure.readSlice_length hbndS)]
          exact bwd_step r0 r1 hle hdst hsrc hr1 hsub) ?_
      exact Entails.trans (Entails.of_eq (sepConj_emp _)) hCont

end InBufLoops

/-! ## 2. V4 Specifications, Entry Proofs, & Public `AbiCallOk` / `@[fn_spec]` Exports -/

private def memcpyUninitV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜srcBs.length = n.toNat ∧
          dst.toNat + n.toNat ≤ 2 ^ 64 ∧
          src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗
        ptsTo src dq srcBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, .int .w64 _], [.int .w64 ret] =>
        ptsTo dst .full srcBs ∗
        ptsTo src dq srcBs ∗
        ⌜ret = dst⌝
    | _, _ => ⌜False⌝

private def memmoveUninitNeV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜srcBs.length = n.toNat ∧
          (dst ≠ src ∨ n.toNat = 0) ∧
          dst.toNat + n.toNat ≤ 2 ^ 64 ∧
          src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗
        ptsTo src dq srcBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, .int .w64 _], [.int .w64 ret] =>
        ptsTo dst .full srcBs ∗
        ptsTo src dq srcBs ∗
        ⌜ret = dst⌝
    | _, _ => ⌜False⌝

private def memmoveDisjEnvCtx (dq : Dfrac) (srcBs : List (BitVec 8)) : Arm64EnvCtx where
  calls := fun sym cc spec => sym = 0 ∧ cc = 1 ∧ spec = memcpyUninitV4Spec dq srcBs
  callsInd := fun _ _ _ => False
  symAddr := fun _ => 0#64

private def memmoveOverlapEnvCtx : Arm64EnvCtx where
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False
  symAddr := fun _ => 0#64

private theorem readCallConvArgs_cc3_1 (rb : MachineRegs) :
    readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl

private theorem readCallConvRets_cc3_1 (rb' : MachineRegs) :
    readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] := rfl

private def memmoveInBufOverlapSpec (base : BitVec 64) (bufBs : List (BitVec 8))
    (dstOff srcOff : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 dstOff ∧
      rb.x1 = base + BitVec.ofNat 64 srcOff ∧
      dstOff + rb.x2.toNat ≤ bufBs.length ∧
      srcOff + rb.x2.toNat ≤ bufBs.length ∧
      rb.x2.toNat < 2 ^ 63 ∧
      base.toNat + bufBs.length ≤ 2 ^ 64 ∧
      0 < rb.x2.toNat ∧
      dstOff < srcOff + rb.x2.toNat ∧
      srcOff < dstOff + rb.x2.toNat⌝ ∗
    ptsTo base .full bufBs
  post := fun rb rb' =>
    ptsTo base .full
      (AtomSep.Pure.writeSlice bufBs dstOff
        (AtomSep.Pure.readSlice bufBs srcOff rb.x2.toNat)) ∗
    ⌜rb'.x0 = rb.x0⌝

private def memmoveInBufOverlapV4Spec (base : BitVec 64) (bufBs : List (BitVec 8))
    (dstOff srcOff : Nat) : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜dst = base + BitVec.ofNat 64 dstOff ∧
          src = base + BitVec.ofNat 64 srcOff ∧
          dstOff + n.toNat ≤ bufBs.length ∧
          srcOff + n.toNat ≤ bufBs.length ∧
          n.toNat < 2 ^ 63 ∧
          base.toNat + bufBs.length ≤ 2 ^ 64 ∧
          0 < n.toNat ∧
          dstOff < srcOff + n.toNat ∧
          srcOff < dstOff + n.toNat⌝ ∗
        ptsTo base .full bufBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 _, .int .w64 n], [.int .w64 ret] =>
        ptsTo base .full
          (AtomSep.Pure.writeSlice bufBs dstOff
            (AtomSep.Pure.readSlice bufBs srcOff n.toNat)) ∗
        ⌜ret = dst⌝
    | _, _ => ⌜False⌝

private theorem memmove_in_buf_overlap_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr memmoveAtom.id)
      (CodeAtomLoaded memmoveAtom pl)
      (memmoveInBufOverlapSpec base bufBs dstOff srcOff) := by
  have hVen : CodeAtomLoaded memmoveAtom pl ⊢ AtomVeneersLoaded memmoveAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      have h68 : r.offset = 0x68 := by revert r hr; decide
      rw [h68]; exact hven_memcpy)
  have hLower := memmove_lowerSound onExit pl
    (CodeAtomLoaded memmoveAtom pl) memmoveOverlapEnvCtx (Entails.refl _) hVen
    (fun _ _ _ _ _ _ _ h => False.elim h)
  refine abiCallOk_of_v4_noTpidr_noAllocas (cc := cc3_1)
    (v4Spec := memmoveInBufOverlapV4Spec base bufBs dstOff srcOff) rfl (Nat.le_refl 0)
    (fun rb => by rw [readCallConvArgs_cc3_1]; exact Entails.refl _)
    (fun rb rb' => by rw [readCallConvArgs_cc3_1, readCallConvRets_cc3_1]; exact Entails.refl _)
    hLower ?_
  intro args ab
  by_cases hArgs : ∃ dst src n, args = [.int .w64 dst, .int .w64 src, .int .w64 n]
  · rcases hArgs with ⟨dst, src, n, rfl⟩
    have hEntry : memmove_l2.entry = 0 := rfl
    dsimp only [memmoveInBufOverlapV4Spec, wpFnTerm]
    rw [hEntry]
    refine pure_sepConj_elim_left ?_
    rintro ⟨hdst_eq, hsrc_eq, hdst_bound, hsrc_bound, hn_lt63, hbase_bound, hn_pos, hov1, hov2⟩
    subst hdst_eq hsrc_eq
    have hn_lt : n.toNat < 2 ^ 64 := by omega
    have hdst_lt : dstOff < 2 ^ 64 := by omega
    have hsrc_lt : srcOff < 2 ^ 64 := by omega
    have hn_bv : n = BitVec.ofNat 64 n.toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hRet :
        ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff
          (AtomSep.Pure.readSlice bufBs srcOff n.toNat)) ⊢
        (ptsTo base .full
          (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n.toNat)) ∗
          ⌜base + BitVec.ofNat 64 dstOff = base + BitVec.ofNat 64 dstOff⌝) :=
      Entails.trans (by sep_perm) (sepConj_mono_right _ (pure_intro rfl))
    -- Block 0: entry
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_split hEq
    · have hx01 : base + BitVec.ofNat 64 dstOff = base + BitVec.ofNat 64 srcOff :=
        LawfulBEq.eq_of_beq hEq
      have hoff_eq : dstOff = srcOff := (add_ofNat_eq_iff base hdst_lt hsrc_lt).mp hx01
      subst hoff_eq
      rw [bv64_or_zero_left _]
      refine Entails.trans (Entails.of_eq
        (congrArg (ptsTo base .full) (Pure.writeSlice_readSlice_self hdst_bound).symm)) ?_
      exact memmove_wp_ret hRet
    · rw [bv64_or_zero_left _, bv64_or_zero_left _, bv64_or_zero_left _]
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hUle
      · exfalso
        have hle_bv : ((base + BitVec.ofNat 64 srcOff - n) - (base + BitVec.ofNat 64 dstOff)) ≤
            (0#64 - (n <<< 1)) := by
          change decide (((base + BitVec.ofNat 64 srcOff - n) - (base + BitVec.ofNat 64 dstOff)) ≤
            (0#64 - (n <<< 1))) = true at hUle
          exact of_decide_eq_true hUle
        rw [hn_bv] at hle_bv
        exact memmove_overlap_not_ls base hn_lt63 hov1 hov2 hle_bv
      · wp_erased_enter_l2
        wp_erased_pure
        wp_erased_split hUge
        · have hle_bv : base + BitVec.ofNat 64 srcOff ≤ base + BitVec.ofNat 64 dstOff := by
            change decide (base + BitVec.ofNat 64 srcOff ≤ base + BitVec.ofNat 64 dstOff) = true at hUge
            exact of_decide_eq_true hUge
          have hsrc_le_dst : srcOff ≤ dstOff :=
            (add_ofNat_le_iff (by omega) (by omega)).mp hle_bv
          have hArgEq :
              [Val.int .w64 (((base + BitVec.ofNat 64 srcOff) ^^^ (base + BitVec.ofNat 64 dstOff)) &&& 7#64),
               Val.int .w64 (base + BitVec.ofNat 64 dstOff),
               Val.int .w64 n,
               Val.int .w64 (base + BitVec.ofNat 64 srcOff)] =
              [Val.int .w64 (((base + BitVec.ofNat 64 srcOff) ^^^ (base + BitVec.ofNat 64 dstOff)) &&& 7#64),
               Val.int .w64 (base + BitVec.ofNat 64 dstOff),
               Val.int .w64 (BitVec.ofNat 64 n.toNat),
               Val.int .w64 (base + BitVec.ofNat 64 srcOff)] := by rw [← hn_bv]
          rw [hArgEq]
          exact memmove_wp_bwd_inbuf hsrc_le_dst hdst_bound hsrc_bound hbase_bound hn_lt hRet
        · have hlt_bv : ¬ (base + BitVec.ofNat 64 srcOff ≤ base + BitVec.ofNat 64 dstOff) := by
            change decide (base + BitVec.ofNat 64 srcOff ≤ base + BitVec.ofNat 64 dstOff) = false at hUge
            exact of_decide_eq_false hUge
          have hdst_le_src : dstOff ≤ srcOff := by
            have hnot : ¬ (srcOff ≤ dstOff) := fun h =>
              hlt_bv ((add_ofNat_le_iff (by omega) (by omega)).mpr h)
            omega
          have hArgEq :
              [Val.int .w64 (base + BitVec.ofNat 64 dstOff),
               Val.int .w64 (((base + BitVec.ofNat 64 srcOff) ^^^ (base + BitVec.ofNat 64 dstOff)) &&& 7#64),
               Val.int .w64 n,
               Val.int .w64 (base + BitVec.ofNat 64 dstOff),
               Val.int .w64 n,
               Val.int .w64 (base + BitVec.ofNat 64 srcOff),
               Val.int .w64 ((base + BitVec.ofNat 64 srcOff) - n)] =
              [Val.int .w64 (base + BitVec.ofNat 64 dstOff),
               Val.int .w64 (((base + BitVec.ofNat 64 srcOff) ^^^ (base + BitVec.ofNat 64 dstOff)) &&& 7#64),
               Val.int .w64 (BitVec.ofNat 64 n.toNat),
               Val.int .w64 (base + BitVec.ofNat 64 dstOff),
               Val.int .w64 (BitVec.ofNat 64 n.toNat),
               Val.int .w64 (base + BitVec.ofNat 64 srcOff),
               Val.int .w64 ((base + BitVec.ofNat 64 srcOff) - BitVec.ofNat 64 n.toNat)] := by rw [← hn_bv]
          rw [hArgEq]
          exact memmove_wp_fwd_inbuf hdst_le_src hdst_bound hsrc_bound hbase_bound hn_lt hRet
  · have hFalse : (memmoveInBufOverlapV4Spec base bufBs dstOff srcOff).pre args = ⌜False⌝ := by
      dsimp only [memmoveInBufOverlapV4Spec]
      split
      · exfalso; exact hArgs ⟨_, _, _, rfl⟩
      · rfl
    rw [hFalse]
    exact pure_elim False.elim

public section

#derive_abi_frames memmoveUninitSpec
#derive_abi_frames memmoveSpec

/-- Disjoint `memmove(dst, src, n)` into `ptsToUninit dst n` with `dst ≠ src ∨ n = 0`
    (`stackNeed := 0`). -/
@[expose] def memmoveUninitNeSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜srcBs.length = rb.x2.toNat ∧
      (rb.x0 ≠ rb.x1 ∨ rb.x2.toNat = 0) ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat ∗
    ptsTo rb.x1 dq srcBs
  post := fun rb rb' =>
    ptsTo rb.x0 .full srcBs ∗
    ptsTo rb.x1 dq srcBs ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames memmoveUninitNeSpec

/-- Overlapping or non-overlapping `memmove(base + dstOff, base + srcOff, n)` inside a
    single mutable buffer `ptsTo base .full bufBs` (`stackNeed := 0`). -/
@[expose] def memmoveInBufSpec (base : BitVec 64) (bufBs : List (BitVec 8))
    (dstOff srcOff : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 dstOff ∧
      rb.x1 = base + BitVec.ofNat 64 srcOff ∧
      dstOff + rb.x2.toNat ≤ bufBs.length ∧
      srcOff + rb.x2.toNat ≤ bufBs.length ∧
      rb.x2.toNat < 2 ^ 63 ∧
      base.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
    ptsTo base .full bufBs
  post := fun rb rb' =>
    ptsTo base .full
      (AtomSep.Pure.writeSlice bufBs dstOff
        (AtomSep.Pure.readSlice bufBs srcOff rb.x2.toNat)) ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames memmoveInBufSpec

/-- `memmoveAtom` satisfies `memmoveUninitNeSpec dq srcBs`. -/
theorem memmove_uninit_ne_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr memmoveAtom.id)
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveUninitNeSpec dq srcBs) := by
  have _ := hndef_memcpy
  have hVen : (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl) ⊢
      AtomVeneersLoaded memmoveAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      have h68 : r.offset = 0x68 := by revert r hr; decide
      rw [h68]; exact hven_memcpy)
  have hLower := memmove_lowerSound onExit pl
    (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
    (memmoveDisjEnvCtx dq srcBs) (sepConj_elim_left _ _) hVen
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [memmove_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      change some cc3_1 = some calleeCc at hCc; cases hCc
      rw [callConvToCallSig?_cc3_1] at hSig; cases hSig
      rcases hCall with ⟨_, _, rfl⟩
      refine ⟨rfl, ?_⟩
      simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
        BitVec.add_zero] using
        Entails.trans (sepConj_elim_right _ _) <|
          VerifiedLibraries.MuslRust.V4.fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc3_1 0) rfl (Nat.le_refl 0)
            (fun rb => by rw [readCallConvArgs_cc3_1]; exact Entails.refl _)
            (fun rb rb' => by rw [readCallConvArgs_cc3_1, readCallConvRets_cc3_1]; exact Entails.refl _)
            (memcpy_uninit_sym_ok dq srcBs hsym_memcpy))
  refine abiCallOk_of_v4_noTpidr_noAllocas (cc := cc3_1)
    (v4Spec := memmoveUninitNeV4Spec dq srcBs) rfl (Nat.le_refl 0)
    (fun rb => by rw [readCallConvArgs_cc3_1]; exact Entails.refl _)
    (fun rb rb' => by rw [readCallConvArgs_cc3_1, readCallConvRets_cc3_1]; exact Entails.refl _)
    hLower ?_
  intro args ab
  by_cases hArgs : ∃ dst src n, args = [.int .w64 dst, .int .w64 src, .int .w64 n]
  · rcases hArgs with ⟨dst, src, n, rfl⟩
    have hEntry : memmove_l2.entry = 0 := rfl
    dsimp only [memmoveUninitNeV4Spec, wpFnTerm]
    rw [hEntry]
    refine pure_sepConj_elim_left ?_
    rintro ⟨hlen, hne_or_z, hdst_bound, hsrc_bound⟩
    have hn_lt : srcBs.length < 2 ^ 64 := by rw [hlen]; exact n.isLt
    have hn_bv : n = BitVec.ofNat 64 srcBs.length := by
      rw [hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hRet :
        (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs) ⊢
        (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜dst = dst⌝) :=
      Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (pure_intro rfl)))
    -- Block 0: entry
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_split hEq
    · have hz : srcBs.length = 0 := by
        have hx01 : dst = src := LawfulBEq.eq_of_beq hEq
        rcases hne_or_z with hne | hz
        · exact False.elim (hne hx01)
        · rw [hlen]; exact hz
      have hnil : srcBs = [] := List.eq_nil_of_length_eq_zero hz
      subst hnil
      rw [bv64_or_zero_left _, ← hlen, List.length_nil, ptsToUninit_zero, emp_sepConj]
      have hnil_eq : ptsTo src dq [] = (ptsTo dst .full [] ∗ ptsTo src dq []) := by
        conv => rhs; rw [ptsTo_nil, emp_sepConj]
      rw [hnil_eq]
      exact memmove_wp_ret hRet
    · rw [bv64_or_zero_left _, bv64_or_zero_left _, bv64_or_zero_left _]
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_split hUle
      · -- Block 8: tailCall memcpy(dst, src, n)
        wp_erased_enter_l2
        refine wpOps_nil_erased (A := arm64V4Arch)
          (wpTerm_tailCall_erased (A := arm64V4Arch) (spec := memcpyUninitV4Spec dq srcBs) (F := emp)
            ⟨rfl, rfl, rfl⟩ ?_ ?_)
        · dsimp only [memcpyUninitV4Spec, envGetList, List.map, envGet, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.cons_append, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          simp only [arm64V4Arch_logic_sepConj]
          rw [sepConj_emp]
          exact pure_sepConj_intro_left ⟨hlen, hdst_bound, hsrc_bound⟩ (Entails.refl _)
        · intro rets
          dsimp only [memcpyUninitV4Spec, envGetList, List.map, envGet, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.cons_append, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          simp only [arm64V4Arch_logic_sepConj]
          rw [sepConj_emp]
          exact Entails.refl _
      · -- Block 2: direction dispatch
        wp_erased_enter_l2
        wp_erased_pure
        wp_erased_split hUge
        · rw [← hlen, hn_bv]
          exact memmove_wp_bwd_disj hn_lt (by rw [hlen]; exact hdst_bound)
            (by rw [hlen]; exact hsrc_bound) hRet
        · rw [← hlen, hn_bv]
          exact memmove_wp_fwd_disj hn_lt (by rw [hlen]; exact hdst_bound)
            (by rw [hlen]; exact hsrc_bound) hRet
  · have hFalse : (memmoveUninitNeV4Spec dq srcBs).pre args = ⌜False⌝ := by
      dsimp only [memmoveUninitNeV4Spec]
      split
      · exfalso; exact hArgs ⟨_, _, _, rfl⟩
      · rfl
    rw [hFalse]
    exact pure_elim False.elim

/-- `memmoveAtom` satisfies `memmoveUninitSpec dq srcBs` whenever non-empty `ptsTo _ dq _`
    is disjoint from `ptsToUninit` at the same address. -/
theorem memmove_uninit_atom_ok_of_disjoint (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hdisj : ∀ addr (bs : List (BitVec 8)) (n : Nat),
      0 < bs.length → 0 < n → (ptsTo addr dq bs ∗ ptsToUninit addr n) ⊢ ⌜False⌝)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr memmoveAtom.id)
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveUninitSpec dq srcBs) := by
  intro rb cap hsp hcap
  dsimp only [memmoveUninitSpec, memcpyUninitSpec]
  apply Reaches.assert_pure
    (φ := srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hlen, hdst_bound, hsrc_bound⟩
  by_cases hne_or_z : rb.x0 ≠ rb.x1 ∨ rb.x2.toNat = 0
  · refine Reaches.mono_pre
      (P' := (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp cap ∗ (memmoveUninitNeSpec dq srcBs).pre rb)
      ?_ (memmove_uninit_ne_atom_ok onExit pl dq srcBs hsym_memcpy hndef_memcpy hven_memcpy
            rb cap hsp hcap)
    dsimp only [memmoveUninitNeSpec]
    sep_frame
  · have heq : rb.x0 = rb.x1 := Classical.not_not.mp (not_or.mp hne_or_z).1
    have hpos : 0 < rb.x2.toNat := Nat.pos_of_ne_zero (not_or.mp hne_or_z).2
    have hfalse :
        ((CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl) ∗
          regsOwn rb ∗ StackBelow rb.sp cap ∗
          (⌜srcBs.length = rb.x2.toNat ∧
              rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
              rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs)) ⊢ ⌜False⌝ := by
      rw [heq]
      refine Entails.trans ?_ (hdisj rb.x1 srcBs rb.x2.toNat (by omega) hpos)
      sep_cancel
    exact Reaches.assert_pure hfalse False.elim

/-- `memmoveAtom` satisfies `memmoveSpec dq dstBs srcBs` (from `Contracts.lean`). -/
theorem memmove_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr memmoveAtom.id)
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveSpec dq dstBs srcBs) := by
  intro rb cap hsp hcap
  dsimp only [memmoveSpec, memcpySpec]
  apply Reaches.assert_pure
    (φ := dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hdst_len, hsrc_len, hdst_bound, hsrc_bound⟩
  by_cases hne_or_z : rb.x0 ≠ rb.x1 ∨ rb.x2.toNat = 0
  · refine Reaches.bupd_left
      (Q := (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl) ∗
        regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜srcBs.length = rb.x2.toNat ∧
            (rb.x0 ≠ rb.x1 ∨ rb.x2.toNat = 0) ∧
            rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
            rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs))
      (by
        rw [← hdst_len]
        sep_frame
        refine ⟨by omega, ?_, by rw [hdst_len]; exact hdst_bound, by rw [hdst_len]; exact hsrc_bound⟩
        rcases hne_or_z with hne | hz
        · exact Or.inl hne
        · exact Or.inr (List.eq_nil_of_length_eq_zero (by omega)))
      (memmove_uninit_ne_atom_ok onExit pl dq srcBs hsym_memcpy hndef_memcpy hven_memcpy
        rb cap hsp hcap)
  · have heq : rb.x0 = rb.x1 := Classical.not_not.mp (not_or.mp hne_or_z).1
    have hpos : 0 < rb.x2.toNat := Nat.pos_of_ne_zero (not_or.mp hne_or_z).2
    have hfalse :
        ((CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl) ∗
          regsOwn rb ∗ StackBelow rb.sp cap ∗
          (⌜dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
              rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
            ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs)) ⊢ ⌜False⌝ := by
      rw [heq]
      refine Entails.trans ?_
        (ptsTo_disjoint_full (addr := rb.x1) (dq := dq) (bs1 := dstBs) (bs2 := srcBs)
          (by omega) (by omega))
      sep_cancel
    exact Reaches.assert_pure hfalse False.elim

private theorem ptsTo_split3 (addr : BitVec 64) {b1 b2 b3 : List (BitVec 8)}
    (h : b1.length + b2.length + b3.length ≤ 2 ^ 64) :
    ptsTo addr .full (b1 ++ b2 ++ b3) =
      (ptsTo addr .full b1 ∗
        ptsTo (addr + BitVec.ofNat 64 b1.length) .full b2 ∗
        ptsTo (addr + BitVec.ofNat 64 (b1.length + b2.length)) .full b3) := by
  rw [List.append_assoc, ptsTo_append (by rw [List.length_append]; omega),
      ptsTo_append (by omega), AtomSep.atomAddr_add_off_add]

private theorem addr_off_len_bound {base : BitVec 64} {off n bufLen : Nat}
    (hn_pos : 0 < n) (hoff : off + n ≤ bufLen) (hbase : base.toNat + bufLen ≤ 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  let M := 2 ^ 64
  have hbaseM : base.toNat + bufLen ≤ M := hbase
  have hoff_lt : off < M := by omega
  have hsum_lt : base.toNat + off < M := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (base.toNat + off % M) % M + n ≤ M
  rw [Nat.mod_eq_of_lt hoff_lt, Nat.mod_eq_of_lt hsum_lt]
  omega

private theorem ptsTo_writeSlice_split_lt (base : BitVec 64) (bufBs midBs : List (BitVec 8))
    {dstOff srcOff n : Nat} (hdisj : dstOff + n ≤ srcOff) (hsrc : srcOff + n ≤ bufBs.length)
    (hmid : midBs.length = n) (hlen : bufBs.length ≤ 2 ^ 64) :
    ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff midBs) =
      (ptsTo base .full (bufBs.take dstOff) ∗
        ptsTo (base + BitVec.ofNat 64 dstOff) .full midBs ∗
        (ptsTo (base + BitVec.ofNat 64 (dstOff + n)) .full
          (AtomSep.Pure.readSlice bufBs (dstOff + n) (srcOff - (dstOff + n))) ∗
          ptsTo (base + BitVec.ofNat 64 srcOff) .full (AtomSep.Pure.readSlice bufBs srcOff n) ∗
          ptsTo (base + BitVec.ofNat 64 (srcOff + n)) .full (bufBs.drop (srcOff + n)))) := by
  have htake : (bufBs.take dstOff).length = dstOff := List.length_take_of_le (by omega)
  have hdrop : (bufBs.drop (dstOff + n)).length = bufBs.length - (dstOff + n) := List.length_drop
  have hm : (AtomSep.Pure.readSlice bufBs (dstOff + n) (srcOff - (dstOff + n))).length =
      srcOff - (dstOff + n) := AtomSep.Pure.readSlice_length (by omega)
  have hs : (AtomSep.Pure.readSlice bufBs srcOff n).length = n := AtomSep.Pure.readSlice_length hsrc
  have ht : (bufBs.drop (srcOff + n)).length = bufBs.length - (srcOff + n) := List.length_drop
  unfold AtomSep.Pure.writeSlice
  rw [hmid, ptsTo_split3 base (by rw [htake, hmid, hdrop]; omega), htake, hmid]
  congr 2; congr 1
  rw [drop_split_slice n hdisj,
      ptsTo_split3 (base + BitVec.ofNat 64 (dstOff + n)) (by rw [hm, hs, ht]; omega),
      AtomSep.atomAddr_add_off_add, AtomSep.atomAddr_add_off_add, hm, hs,
      show dstOff + n + (srcOff - (dstOff + n)) = srcOff by omega,
      show dstOff + n + (srcOff - (dstOff + n) + n) = srcOff + n by omega]

private theorem ptsTo_writeSlice_split_gt (base : BitVec 64) (bufBs midBs : List (BitVec 8))
    {dstOff srcOff n : Nat} (hdisj : srcOff + n ≤ dstOff) (hdst : dstOff + n ≤ bufBs.length)
    (hmid : midBs.length = n) (hlen : bufBs.length ≤ 2 ^ 64) :
    ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff midBs) =
      ((ptsTo base .full (bufBs.take srcOff) ∗
          ptsTo (base + BitVec.ofNat 64 srcOff) .full (AtomSep.Pure.readSlice bufBs srcOff n) ∗
          ptsTo (base + BitVec.ofNat 64 (srcOff + n)) .full
            (AtomSep.Pure.readSlice bufBs (srcOff + n) (dstOff - (srcOff + n)))) ∗
        ptsTo (base + BitVec.ofNat 64 dstOff) .full midBs ∗
        ptsTo (base + BitVec.ofNat 64 (dstOff + n)) .full (bufBs.drop (dstOff + n))) := by
  have htake_d : (bufBs.take dstOff).length = dstOff := List.length_take_of_le (by omega)
  have htake_s : (bufBs.take srcOff).length = srcOff := List.length_take_of_le (by omega)
  have hs : (AtomSep.Pure.readSlice bufBs srcOff n).length = n :=
    AtomSep.Pure.readSlice_length (by omega)
  have hm : (AtomSep.Pure.readSlice bufBs (srcOff + n) (dstOff - (srcOff + n))).length =
      dstOff - (srcOff + n) := AtomSep.Pure.readSlice_length (by omega)
  have ht : (bufBs.drop (dstOff + n)).length = bufBs.length - (dstOff + n) := List.length_drop
  unfold AtomSep.Pure.writeSlice
  rw [hmid, ptsTo_split3 base (by rw [htake_d, hmid, ht]; omega), htake_d, hmid]
  congr 1
  rw [take_split_slice hdisj (by omega),
      ptsTo_split3 base (by rw [htake_s, hs, hm]; omega), htake_s, hs]

/-- `memmoveAtom` satisfies `memmoveInBufSpec base bufBs dstOff srcOff`. -/
theorem memmove_in_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr memmoveAtom.id)
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveInBufSpec base bufBs dstOff srcOff) := by
  intro rb cap hsp hcap
  dsimp only [memmoveInBufSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = base + BitVec.ofNat 64 dstOff ∧
      rb.x1 = base + BitVec.ofNat 64 srcOff ∧
      dstOff + rb.x2.toNat ≤ bufBs.length ∧
      srcOff + rb.x2.toNat ≤ bufBs.length ∧
      rb.x2.toNat < 2 ^ 63 ∧
      base.toNat + bufBs.length ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hx0, hx1, hdst_bound, hsrc_bound, hn_lt63, hbase_bound⟩
  by_cases hn0 : rb.x2.toNat = 0
  · have hcall := AbiCallOk.frame (ptsTo base .full bufBs)
      (memmove_uninit_ne_atom_ok onExit pl .full [] hsym_memcpy hndef_memcpy hven_memcpy)
      rb cap hsp hcap
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [AbiSpec.frame, memmoveUninitNeSpec]
      rw [hn0, ptsToUninit_zero, ptsTo_nil]
      sep_frame
    · intro pc'
      dsimp only [AbiSpec.frame, memmoveUninitNeSpec]
      rw [hn0, readSlice_zero, writeSlice_nil, ptsTo_nil]
      apply sepConj_mono_right
      apply sepExists_mono
      intro rb'
      sep_frame
  · have hn_pos : 0 < rb.x2.toNat := Nat.pos_of_ne_zero hn0
    by_cases hdisj1 : dstOff + rb.x2.toNat ≤ srcOff
    · let dstSlice := AtomSep.Pure.readSlice bufBs dstOff rb.x2.toNat
      let srcSlice := AtomSep.Pure.readSlice bufBs srcOff rb.x2.toNat
      let R := ptsTo base .full (bufBs.take dstOff) ∗
        ptsTo (base + BitVec.ofNat 64 (dstOff + rb.x2.toNat)) .full
          (AtomSep.Pure.readSlice bufBs (dstOff + rb.x2.toNat) (srcOff - (dstOff + rb.x2.toNat))) ∗
        ptsTo (base + BitVec.ofNat 64 (srcOff + rb.x2.toNat)) .full (bufBs.drop (srcOff + rb.x2.toNat))
      have hdst_len : dstSlice.length = rb.x2.toNat := AtomSep.Pure.readSlice_length hdst_bound
      have hsrc_len : srcSlice.length = rb.x2.toNat := AtomSep.Pure.readSlice_length hsrc_bound
      have hhd_dst := addr_off_len_bound hn_pos hdst_bound hbase_bound
      have hhd_src := addr_off_len_bound hn_pos hsrc_bound hbase_bound
      have hpre_eq : ptsTo base .full bufBs =
          (ptsTo base .full (bufBs.take dstOff) ∗
            ptsTo (base + BitVec.ofNat 64 dstOff) .full dstSlice ∗
            (ptsTo (base + BitVec.ofNat 64 (dstOff + rb.x2.toNat)) .full
              (AtomSep.Pure.readSlice bufBs (dstOff + rb.x2.toNat) (srcOff - (dstOff + rb.x2.toNat))) ∗
              ptsTo (base + BitVec.ofNat 64 srcOff) .full srcSlice ∗
              ptsTo (base + BitVec.ofNat 64 (srcOff + rb.x2.toNat)) .full
                (bufBs.drop (srcOff + rb.x2.toNat)))) := by
        conv => lhs; rw [← Pure.writeSlice_readSlice_self hdst_bound]
        exact ptsTo_writeSlice_split_lt base bufBs dstSlice hdisj1 hsrc_bound hdst_len (by omega)
      have hcall := AbiCallOk.frame R
        (memmove_atom_ok onExit pl .full dstSlice srcSlice hsym_memcpy hndef_memcpy hven_memcpy)
        rb cap hsp hcap
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
      · dsimp only [AbiSpec.frame, memmoveSpec, memcpySpec, R]
        rw [hpre_eq, hx0, hx1]
        sep_frame
      · intro pc'
        dsimp only [AbiSpec.frame, memmoveSpec, memcpySpec, R]
        apply sepConj_mono_right
        apply sepExists_mono
        intro rb'
        rw [ptsTo_writeSlice_split_lt base bufBs srcSlice hdisj1 hsrc_bound hsrc_len (by omega),
            hx0, hx1]
        sep_frame
    · by_cases hdisj2 : srcOff + rb.x2.toNat ≤ dstOff
      · let dstSlice := AtomSep.Pure.readSlice bufBs dstOff rb.x2.toNat
        let srcSlice := AtomSep.Pure.readSlice bufBs srcOff rb.x2.toNat
        let R := ptsTo base .full (bufBs.take srcOff) ∗
          ptsTo (base + BitVec.ofNat 64 (srcOff + rb.x2.toNat)) .full
            (AtomSep.Pure.readSlice bufBs (srcOff + rb.x2.toNat) (dstOff - (srcOff + rb.x2.toNat))) ∗
          ptsTo (base + BitVec.ofNat 64 (dstOff + rb.x2.toNat)) .full (bufBs.drop (dstOff + rb.x2.toNat))
        have hdst_len : dstSlice.length = rb.x2.toNat := AtomSep.Pure.readSlice_length hdst_bound
        have hsrc_len : srcSlice.length = rb.x2.toNat := AtomSep.Pure.readSlice_length hsrc_bound
        have hhd_dst := addr_off_len_bound hn_pos hdst_bound hbase_bound
        have hhd_src := addr_off_len_bound hn_pos hsrc_bound hbase_bound
        have hpre_eq : ptsTo base .full bufBs =
            ((ptsTo base .full (bufBs.take srcOff) ∗
                ptsTo (base + BitVec.ofNat 64 srcOff) .full srcSlice ∗
                ptsTo (base + BitVec.ofNat 64 (srcOff + rb.x2.toNat)) .full
                  (AtomSep.Pure.readSlice bufBs (srcOff + rb.x2.toNat) (dstOff - (srcOff + rb.x2.toNat)))) ∗
              ptsTo (base + BitVec.ofNat 64 dstOff) .full dstSlice ∗
              ptsTo (base + BitVec.ofNat 64 (dstOff + rb.x2.toNat)) .full
                (bufBs.drop (dstOff + rb.x2.toNat))) := by
          conv => lhs; rw [← Pure.writeSlice_readSlice_self hdst_bound]
          exact ptsTo_writeSlice_split_gt base bufBs dstSlice hdisj2 hdst_bound hdst_len (by omega)
        have hcall := AbiCallOk.frame R
          (memmove_atom_ok onExit pl .full dstSlice srcSlice hsym_memcpy hndef_memcpy hven_memcpy)
          rb cap hsp hcap
        refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
        · dsimp only [AbiSpec.frame, memmoveSpec, memcpySpec, R]
          rw [hpre_eq, hx0, hx1]
          sep_frame
        · intro pc'
          dsimp only [AbiSpec.frame, memmoveSpec, memcpySpec, R]
          apply sepConj_mono_right
          apply sepExists_mono
          intro rb'
          rw [ptsTo_writeSlice_split_gt base bufBs srcSlice hdisj2 hdst_bound hsrc_len (by omega),
              hx0, hx1]
          sep_frame
      · have hOv := (memmove_in_buf_overlap_atom_ok onExit pl base bufBs dstOff srcOff hven_memcpy).mono_ctx
          (sepConj_elim_left (CodeAtomLoaded memmoveAtom pl) (CodeAtomLoaded memcpyAtom pl)) rb cap hsp hcap
        refine Reaches.mono_pre ?_ hOv
        dsimp only [memmoveInBufOverlapSpec]
        sep_frame
        exact ⟨hx0, hx1, hdst_bound, hsrc_bound, hn_lt63, hbase_bound, hn_pos, by omega, by omega⟩

@[fn_spec "memmove"]
theorem memmove_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "memmove")
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveSpec dq dstBs srcBs) := by
  rw [hsym]
  exact memmove_atom_ok onExit pl dq dstBs srcBs hsym_memcpy hndef_memcpy hven_memcpy

@[fn_spec "memmove"]
theorem memmove_in_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hsym : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "memmove")
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveInBufSpec base bufBs dstOff srcOff) := by
  rw [hsym]
  exact memmove_in_buf_atom_ok onExit pl base bufBs dstOff srcOff hsym_memcpy hndef_memcpy hven_memcpy

@[fn_spec "memmove"]
theorem memmove_uninit_ne_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "memmove")
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveUninitNeSpec dq srcBs) := by
  rw [hsym]
  exact memmove_uninit_ne_atom_ok onExit pl dq srcBs hsym_memcpy hndef_memcpy hven_memcpy

@[fn_spec "memmove"]
theorem memmove_uninit_sym_ok_of_disjoint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hdisj : ∀ addr (bs : List (BitVec 8)) (n : Nat),
      0 < bs.length → 0 < n → (ptsTo addr dq bs ∗ ptsToUninit addr n) ⊢ ⌜False⌝)
    (hsym : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "memmove")
      (CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
      (memmoveUninitSpec dq srcBs) := by
  rw [hsym]
  exact memmove_uninit_atom_ok_of_disjoint onExit pl dq srcBs hdisj
    hsym_memcpy hndef_memcpy hven_memcpy

end -- public section

end VerifiedLibraries.MuslRust
