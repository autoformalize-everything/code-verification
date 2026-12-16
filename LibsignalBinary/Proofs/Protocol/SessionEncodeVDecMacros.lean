/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.Lift.AbiBridge
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode2 -- proof-setup: allow-public-import

/-!
# Shared VDec `LowIR` Protobuf-Encoding Macros (`Protocol.SessionEncodeVDecMacros`)

Private-import-only VDec `LowIR` framing helpers and protobuf-encoding macros shared across
`SessionEncode3` and `SessionEncode4` in [LibsignalBinary](../../../README.md). Kept separate
from `SessionEncode2` (which is publicly re-exported by `SessionEncode`) so `ProofLib.VDec`
`@[simp]` lemmas do not leak into downstream `Cli` proofs.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionEncodeVDecMacros

open AtomSep (
  SepProp Dfrac Entails ptsToU64 sepExists_sepConj_left
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn prostEncodeVarintCapSpec)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen u32Proto3FieldLen bytesProto3FieldLen bv_ofNat_add cap_add_one_beq_zero_ne_true
  ofNat64_eq_zero_iff ofNat64_ne_zero_iff
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeProto3U32 encodeProto3Bytes encodeDelimited
)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (
  vecU8CapOwn_drop_pure vecU8CapOwn_drop_copy vecU8CapOwn_close_slice memcpy_cap_pure
  VecDataRest vecDataRest_of_pos rustVecU8Own_eq_dataRest cap_eq_absurd
)
open VDec.IR (CalleeEnv IRReaches wpOps_call1)
open VDec.Lift (abiCallSpec sepPure_frame_intro)

public theorem irReaches_open_vec {fn : VDec.IR.IRFn} {callees : CalleeEnv}
    {ab : VDec.IR.AllocaId → BitVec 64} {post : List VDec.IR.Val → SepProp}
    {bid : VDec.IR.BlockId} {args : List VDec.IR.Val}
    {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {dq : Dfrac} {xs : List (BitVec 8)}
    {P R : SepProp}
    (hent : P ⊢ RustVecU8Own block ptr dq xs ∗ R)
    (h : ∀ (fCap : Nat) (fBuf : BitVec 64),
      (ptr.toNat + 24 ≤ 2 ^ 64 ∧ xs.length ≤ fCap ∧ fCap < 2 ^ 63 ∧
        fBuf ≠ 0#64 ∧ fBuf.toNat + fCap ≤ 2 ^ 64) →
      IRReaches fn callees ab post bid args
        (ptsToU64 ptr dq (BitVec.ofNat 64 fCap) ∗
         ptsToU64 (ptr + 8#64) dq fBuf ∗
         ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 xs.length) ∗
         VecDataRest block fBuf dq fCap xs ∗ R)) :
    IRReaches fn callees ab post bid args P := by
  refine IRReaches.conseq hent ?_
  rw [rustVecU8Own_eq_dataRest block ptr dq xs, sepExists_sepConj_left]
  refine IRReaches.exists_left fun fCap => ?_
  rw [sepExists_sepConj_left]
  refine IRReaches.exists_left fun fBuf => ?_
  exact IRReaches.conseq (by sep_perm) (IRReaches.pure_left fun hfp => h fCap fBuf hfp)

set_option hygiene false in
macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_; dsimp only [VDec.IR.wpBlock, $b:term]; ir_steps))

set_option hygiene false in
macro "ir_call_varint" val:term "," vecPtr:term "," bufPtr:term "," cap:term "," bs:term : tactic => `(tactic| (
  apply wpOps_call1 (sym := 1)
    (spec := abiCallSpec 2 1 (prostEncodeVarintCapSpec $val $vecPtr $bufPtr $cap $bs))
  · exact ⟨$val, $vecPtr, $bufPtr, $cap, $bs, rfl⟩
  · ir_abi_simp; dsimp only [prostEncodeVarintCapSpec]
    apply sepPure_frame_intro ⟨rfl, rfl, by
      (try simp only [List.length_append, List.length_singleton]); omega⟩
    ir_pull_frame
  intro _rvVarint; ir_abi_simp; dsimp only [prostEncodeVarintCapSpec]))

set_option hygiene false in
macro "ir_call_memcpy" dq:term "," xs:term "," hpure:term : tactic => `(tactic| (
  apply wpOps_call1 (sym := 0) (spec := abiCallSpec 3 1 (memcpyUninitSpec $dq $xs))
  · exact ⟨$dq, $xs, rfl⟩
  · ir_abi_simp; dsimp only [memcpyUninitSpec]; apply sepPure_frame_intro $hpure; ir_pull_frame
  intro _rv; ir_abi_simp; dsimp only [memcpyUninitSpec]
  refine VDec.IR.wpOps.conseq SessionEncode2.drop_memcpy_post_pure ?_))

set_option hygiene false in
macro "ir_push_tag_varint" bCap:term "," bEmit:term ","
    vecPtr:term "," bufPtr:term "," cap:term "," tagByte:term "," val:term "," curBs:term ","
    hv:term "," hc64:term : tactic => `(tactic| (
  refine IRReaches.conseq
    (by sep_rw [vecU8CapOwn_drop_pure (cap := $cap) $curBs (by omega)]; exact Entails.rfl) ?_
  ir_blk $bCap; ir_branch_bv hcap_ptv
  · exfalso; exact cap_eq_absurd (by omega) $hc64 hcap_ptv
  ir_blk $bEmit
  refine VDec.IR.wpOps.conseq (by
    sep_rw [SessionEncode2.vecU8CapOwn_close_byte_u8 $curBs $tagByte $hv (by omega)]
    exact Entails.rfl) ?_
  ir_call_varint $val, $vecPtr, $bufPtr, $cap, ($curBs ++ [$tagByte])
  ir_steps))

set_option hygiene false in
macro "ir_u32_field" bChk:term "," bCap:term "," bEmit:term ","
    vecPtr:term "," bufPtr:term "," cap:term "," tagByte:term "," v:term "," curBs:term ","
    hfitBs:term "," hv:term "," hc64:term "," hk:term : tactic => `(tactic| (
  have hfit_u :
      ($curBs : List (BitVec 8)).length + (encodeProto3U32 $tagByte $v).length ≤ $cap := $hfitBs
  ir_blk $bChk; ir_branch_bv hz0
  · have hz : $v = 0#32 := by simpa [beq_iff_eq] using hz0
    exact IRReaches.conseq (by
      rw [show $curBs ++ encodeProto3U32 $tagByte $v = $curBs by simp [encodeProto3U32, hz]]
      sep_perm) $hk
  · have hnz : $v ≠ 0#32 := by simpa [beq_eq_false_iff_ne] using hz0
    have hfl :
        (encodeProto3U32 $tagByte $v).length =
          1 + (encodeVarint (($v : BitVec 32).zeroExtend 64)).length := by
      simp [encodeProto3U32, hnz]; omega
    ir_push_tag_varint $bCap, $bEmit, $vecPtr, $bufPtr, $cap, $tagByte,
      (($v : BitVec 32).zeroExtend 64), $curBs, $hv, $hc64
    exact IRReaches.conseq (by
      rw [show ($curBs ++ [$tagByte]) ++ encodeVarint (($v : BitVec 32).zeroExtend 64) =
          $curBs ++ encodeProto3U32 $tagByte $v by
        simp [encodeProto3U32, hnz, List.append_assoc]]
      sep_perm) $hk))

set_option hygiene false in
macro "ir_bytes_body" bCap:term "," bTag:term "," bCopy:term ","
    block:term "," dq:term "," vecPtr:term "," bufPtr:term "," cap:term ","
    tagByte:term "," xs:term "," curBs:term "," hnz:term "," hfitBs:term ","
    hv:term "," hc64:term "," fCap:ident "," fBuf:ident ","
    hfLe:ident "," hf63:ident "," hfBnd:ident : tactic => `(tactic| (
  have hfit_bs_arg :
      ($curBs : List (BitVec 8)).length + (encodeProto3Bytes $tagByte $xs).length ≤ $cap := $hfitBs
  have hpos_f : 1 ≤ ($xs : List (BitVec 8)).length := by omega
  have hfit_f : ($curBs : List (BitVec 8)).length +
      (1 + (encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)).length +
       ($xs : List (BitVec 8)).length) ≤ $cap := by
    have hfl : (encodeProto3Bytes $tagByte $xs).length =
        1 + (encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)).length +
        ($xs : List (BitVec 8)).length := by
      rw [encodeProto3Bytes, ite_eq_right (by simpa using $hnz)]; simp; omega
    omega
  refine IRReaches.conseq
    (by sep_rw [vecU8CapOwn_drop_pure (cap := $cap) $curBs (by omega)]; exact Entails.rfl) ?_
  ir_blk $bCap; ir_branch_bv hcap_f
  · exfalso; exact cap_eq_absurd (by omega) $hc64 hcap_f
  ir_blk $bTag
  refine VDec.IR.wpOps.conseq (by
    sep_rw [SessionEncode2.vecU8CapOwn_close_byte_u8 $curBs $tagByte $hv (by omega)]
    exact Entails.rfl) ?_
  ir_call_varint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length),
    $vecPtr, $bufPtr, $cap, ($curBs ++ [$tagByte])
  let midF := ($curBs ++ [$tagByte]) ++
    encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)
  have hmidF_len : midF.length + ($xs : List (BitVec 8)).length ≤ $cap := by
    simp only [midF, List.length_append, List.length_singleton]; omega
  refine VDec.IR.wpOps.conseq (by
    sep_rw [vecU8CapOwn_drop_copy midF hmidF_len]
    rw [vecDataRest_of_pos $block $fBuf $dq $fCap $xs hpos_f $hfLe]; exact Entails.rfl) ?_
  ir_steps; ir_branch_bv hresv_f
  first
  | { exfalso; simp only [decide_eq_true_eq] at hresv_f
      exact SessionEncode2.toNat_sub_not_lt hmidF_len $hc64 hresv_f }
  | swap
    { exfalso; simp only [decide_eq_false_iff_not, Nat.not_le] at hresv_f
      exact SessionEncode2.toNat_sub_not_lt hmidF_len $hc64 hresv_f }
  ir_blk $bCopy
  obtain ⟨hmp1, hmp2, hmp3⟩ := memcpy_cap_pure hpos_f hmidF_len $hfLe $hf63 $hfBnd $hv
  ir_call_memcpy $dq, $xs, ⟨hmp1, hmp2, hmp3⟩
  ir_steps
  refine IRReaches.conseq (by
    sep_rw [vecU8CapOwn_close_slice midF $xs $hv hmidF_len]
    sep_rw [Entails.of_eq (vecDataRest_of_pos $block $fBuf $dq $fCap $xs hpos_f $hfLe).symm]
    exact Entails.rfl) ?_))

set_option hygiene false in
macro "ir_bytes_field" bChk:term "," bCap:term "," bTag:term "," bCopy:term ","
    block:term "," dq:term "," vecPtr:term "," bufPtr:term "," cap:term ","
    fieldPtr:term "," tagByte:term "," xs:term "," curBs:term "," hfitBs:term ","
    hv:term "," hc64:term "," hk:term : tactic => `(tactic| (
  apply SessionEncodeVDecMacros.irReaches_open_vec
    (block := $block) (ptr := $fieldPtr) (dq := $dq) (xs := $xs)
  · ir_pull_frame
  intro fCap fBuf ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
  have hrep := SessionEncode2.rustVec_repack $block $fieldPtr fBuf $dq fCap $xs
    ⟨hf24, hfLe, hf63, hfNe, hfBnd⟩
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrep ⊢
  ir_blk $bChk; ir_branch_bv hz0
  · have hz : ($xs : List (BitVec 8)).length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hz0
    exact IRReaches.conseq (by
      (conv_lhs => rw [← show $curBs ++ encodeProto3Bytes $tagByte $xs = $curBs by
        simp [encodeProto3Bytes, hz]])
      sep_rw [hrep]; sep_perm) $hk
  · have hnz : ($xs : List (BitVec 8)).length ≠ 0 := fun hz => by simp [hz] at hz0
    ir_bytes_body $bCap, $bTag, $bCopy, $block, $dq, $vecPtr, $bufPtr, $cap,
      $tagByte, $xs, $curBs, hnz, $hfitBs, $hv, $hc64, fCap, fBuf, hfLe, hf63, hfBnd
    exact IRReaches.conseq (by
      rw [show (($curBs ++ [$tagByte]) ++
          encodeVarint (BitVec.ofNat 64 ($xs : List (BitVec 8)).length)) ++ $xs =
          $curBs ++ encodeProto3Bytes $tagByte $xs by
        rw [encodeProto3Bytes, ite_eq_right (by simpa using hnz)]; simp [List.append_assoc]]
      sep_rw [hrep]; sep_perm) $hk))

set_option hygiene false in
macro "ir_opt_u32_bytes_body"
    b0:term "," b1:term "," b2:term "," b3:term "," b4:term "," b5:term "," b6:term "," b7:term ","
    b8:term "," b9:term "," b10:term "," b11:term "," b12:term "," b13:term ","
    id8:term "," id10:term ","
    block:term "," dq:term "," basePtr:term "," vecPtr:term "," bufPtr:term "," cap:term ","
    msgTag:term "," uVal:term "," bVal:term "," curBs:term "," encLen:term "," hlenEq:term ","
    hfitMsg:term "," hout:term "," houtEq:term "," hv:term "," hc64:term ","
    fCap:ident "," fBuf:ident "," hfLe:ident "," hf63:ident "," hfBnd:ident ","
    hpack:term "," flatP:term "," Frame:ident "," hk:ident : tactic => `(tactic| (
  have hlenEq_t := $hlenEq
  have hlen_u :
      $encLen = u32Proto3FieldLen $uVal + bytesProto3FieldLen ($bVal : List (BitVec 8)).length := by
    simpa [List.length_append, SessionEncode1.encodeProto3U32_length,
      SessionEncode1.encodeProto3Bytes_length] using hlenEq_t
  have hfit_m : ($curBs : List (BitVec 8)).length +
      (encodeDelimited $msgTag
        (encodeProto3U32 0x08#8 $uVal ++ encodeProto3Bytes 0x12#8 $bVal)).length ≤ $cap := $hfitMsg
  have hnl_m : 1 + varintLen (BitVec.ofNat 64 $encLen) + $encLen =
      (encodeDelimited $msgTag
        (encodeProto3U32 0x08#8 $uVal ++ encodeProto3Bytes 0x12#8 $bVal)).length := by
    rw [encodeDelimited, List.length_append, List.length_append, List.length_singleton,
      SessionEncode1.encodeVarint_length, ← hlenEq_t]
  have hp_lt : $encLen < 2 ^ 64 := by omega
  have hfit_p0 : ($curBs : List (BitVec 8)).length + 1 ≤ $cap := by omega
  have hfit_vl :
      ($curBs : List (BitVec 8)).length + 1 + (encodeVarint (BitVec.ofNat 64 $encLen)).length ≤
        $cap := by
    rw [SessionEncode1.encodeVarint_length]; omega
  let bsHdr := $curBs ++ [$msgTag] ++ encodeVarint (BitVec.ofNat 64 $encLen)
  let bsIdx := bsHdr ++ encodeProto3U32 0x08#8 $uVal
  suffices hk_tail : ∀ r0' : BitVec 64, IRReaches _ _ _ _ $id10
      [.i64 (BitVec.ofNat 64 ($bVal : List (BitVec 8)).length),
       .i64 $basePtr, .i64 $vecPtr, .i64 r0']
      ($flatP ∗ VecU8CapOwn $vecPtr $bufPtr $cap bsIdx ∗ $Frame) by
    ir_blk $b0; ir_branch_bv hcmn
    · exfalso; exact cap_add_one_beq_zero_ne_true $hf63 hcmn
    refine IRReaches.conseq
      (by sep_rw [vecU8CapOwn_drop_pure (cap := $cap) $curBs hfit_p0]; exact Entails.rfl) ?_
    ir_blk $b1; ir_branch_bv hcap0
    · exfalso; exact cap_eq_absurd hfit_p0 $hc64 hcap0
    ir_blk $b2; ir_branch_bv hidx0
    · refine IRReaches.conseq (by
        sep_rw [SessionEncode2.vecU8CapOwn_close_byte_u8 $curBs $msgTag $hv hfit_p0]
        exact Entails.rfl) ?_
      have hz_idx : $uVal = 0#32 := by simpa [beq_iff_eq] using hidx0
      have hbsIdx_eq : bsIdx = bsHdr := by simp [bsIdx, encodeProto3U32, hz_idx]
      ir_blk $b6; ir_branch_bv hkey_nz
      · have hnz_k : ($bVal : List (BitVec 8)).length ≠ 0 :=
          (ofNat64_ne_zero_iff (by omega)).mp hkey_nz
        have h1 : $encLen =
            1 + varintLen (BitVec.ofNat 64 ($bVal : List (BitVec 8)).length) +
              ($bVal : List (BitVec 8)).length := by
          simpa [u32Proto3FieldLen, bytesProto3FieldLen, hz_idx, hnz_k] using hlen_u
        ir_blk $b4
        rw [SessionEncode2.hw_bytes_field_len_vdec (by omega),
          show BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 ($bVal : List (BitVec 8)).length) +
              ($bVal : List (BitVec 8)).length) = BitVec.ofNat 64 $encLen by rw [h1]]
        ir_call_varint (BitVec.ofNat 64 $encLen), $vecPtr, $bufPtr, $cap, ($curBs ++ [$msgTag])
        ir_steps; ir_branch_bv hnz_i
        · exfalso; simp [hz_idx] at hnz_i
        · ir_blk $b5
          exact IRReaches.conseq (by rw [hbsIdx_eq]; dsimp only [bsHdr]; sep_perm) (hk_tail _)
      · have hz_k : ($bVal : List (BitVec 8)).length = 0 := by
          by_contra hne
          exact Bool.eq_false_iff.mp hkey_nz ((ofNat64_ne_zero_iff (by omega)).mpr hne)
        have hlen_z : $encLen = 0 := by
          simpa [u32Proto3FieldLen, bytesProto3FieldLen, hz_idx, hz_k] using hlen_u
        ir_blk $b7; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 $encLen by rw [hlen_z]]
        ir_call_varint (BitVec.ofNat 64 $encLen), $vecPtr, $bufPtr, $cap, ($curBs ++ [$msgTag])
        ir_steps; ir_branch_bv hz_i
        · exact IRReaches.conseq (by rw [hbsIdx_eq]; dsimp only [bsHdr]; sep_perm) (hk_tail _)
        · exfalso; simp [hz_idx] at hz_i
    · refine IRReaches.conseq (by
        sep_rw [SessionEncode2.vecU8CapOwn_close_byte_u8 $curBs $msgTag $hv hfit_p0]
        exact Entails.rfl) ?_
      have hnz_idx : $uVal ≠ 0#32 := by simpa [beq_eq_false_iff_ne] using hidx0
      suffices hk_u : IRReaches _ _ _ _ $id8
          [.i64 $vecPtr, .i64 (($uVal : BitVec 32).zeroExtend 64),
           .i64 (BitVec.ofNat 64 ($bVal : List (BitVec 8)).length), .i64 $basePtr]
          ($flatP ∗ VecU8CapOwn $vecPtr $bufPtr $cap bsHdr ∗ $Frame) by
        ir_blk $b3; rw [SessionEncode2.hw_varint_plus_one_vdec]; ir_branch_bv hkey0
        · have hz_k : ($bVal : List (BitVec 8)).length = 0 :=
            (ofNat64_eq_zero_iff (by omega)).mp hkey0
          have h1 : $encLen = 1 + varintLen (($uVal : BitVec 32).zeroExtend 64) := by
            simpa [u32Proto3FieldLen, bytesProto3FieldLen, hnz_idx, hz_k] using hlen_u
          ir_blk $b7
          rw [BitVec.zero_add,
            show BitVec.ofNat 64 (1 + varintLen (($uVal : BitVec 32).zeroExtend 64)) =
              BitVec.ofNat 64 $encLen by rw [h1]]
          ir_call_varint (BitVec.ofNat 64 $encLen), $vecPtr, $bufPtr, $cap, ($curBs ++ [$msgTag])
          ir_steps; ir_branch_bv hz_i
          · exfalso; simp [hnz_idx] at hz_i
          · exact IRReaches.conseq (by dsimp only [bsHdr]; sep_perm) hk_u
        · have hnz_k : ($bVal : List (BitVec 8)).length ≠ 0 := fun hz => by simp [hz] at hkey0
          have h1 : $encLen = (1 + varintLen (($uVal : BitVec 32).zeroExtend 64)) +
              (1 + varintLen (BitVec.ofNat 64 ($bVal : List (BitVec 8)).length) +
                ($bVal : List (BitVec 8)).length) := by
            simpa [u32Proto3FieldLen, bytesProto3FieldLen, hnz_idx, hnz_k] using hlen_u
          ir_blk $b4
          rw [SessionEncode2.hw_varint_raw_vdec, bv_ofNat_add (by omega),
            bv_ofNat_add (by omega), bv_ofNat_add (by omega),
            show BitVec.ofNat 64 ((($bVal : List (BitVec 8)).length +
                varintLen (BitVec.ofNat 64 ($bVal : List (BitVec 8)).length) + 1) +
                (1 + varintLen (($uVal : BitVec 32).zeroExtend 64))) =
                BitVec.ofNat 64 $encLen by congr 1; omega]
          ir_call_varint (BitVec.ofNat 64 $encLen), $vecPtr, $bufPtr, $cap, ($curBs ++ [$msgTag])
          ir_steps; ir_branch_bv hnz_i
          · exact IRReaches.conseq (by dsimp only [bsHdr]; sep_perm) hk_u
          · exfalso; simp [hnz_idx] at hnz_i
      have hfit_iv :
          bsHdr.length + 1 + (encodeVarint (($uVal : BitVec 32).zeroExtend 64)).length ≤ $cap := by
        simp only [u32Proto3FieldLen, hnz_idx, ↓reduceIte] at hlen_u
        simp only [bsHdr, List.length_append, List.length_singleton,
          SessionEncode1.encodeVarint_length]; omega
      ir_push_tag_varint $b8, $b9, $vecPtr, $bufPtr, $cap, 0x08#8,
        (($uVal : BitVec 32).zeroExtend 64), bsHdr, $hv, $hc64
      exact IRReaches.conseq (by
        rw [show (bsHdr ++ [0x08#8]) ++ encodeVarint (($uVal : BitVec 32).zeroExtend 64) = bsIdx by
          simp [bsIdx, encodeProto3U32, hnz_idx, List.append_assoc]]
        sep_perm) (hk_tail _)
  intro r0'
  have hfit_b0 : bsIdx.length + (encodeProto3Bytes 0x12#8 $bVal).length ≤ $cap := by
    simp only [bsIdx, bsHdr, List.length_append, List.length_singleton,
      SessionEncode1.encodeVarint_length,
      SessionEncode1.encodeProto3U32_length, SessionEncode1.encodeProto3Bytes_length]; omega
  have hout_m : bsIdx ++ encodeProto3Bytes 0x12#8 $bVal = $hout := by
    dsimp only [bsIdx, bsHdr]; exact $houtEq
  have hpack_t := $hpack
  ir_blk $b10; ir_branch_bv hkey0
  · have hz : ($bVal : List (BitVec 8)).length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hkey0
    exact IRReaches.conseq (by
      rw [show bsIdx = $hout by rw [← hout_m]; simp [encodeProto3Bytes, hz]]
      sep_rw [hpack_t]; sep_perm) ($hk _)
  · have hnz : ($bVal : List (BitVec 8)).length ≠ 0 := fun hz => by simp [hz] at hkey0
    ir_bytes_body $b11, $b12, $b13, $block, $dq, $vecPtr, $bufPtr, $cap,
      0x12#8, $bVal, bsIdx, hnz, hfit_b0, $hv, $hc64, $fCap, $fBuf, $hfLe, $hf63, $hfBnd
    exact IRReaches.conseq (by
      rw [show ((bsIdx ++ [0x12#8]) ++
          encodeVarint (BitVec.ofNat 64 ($bVal : List (BitVec 8)).length)) ++ $bVal = $hout by
        rw [← hout_m]; simp [encodeProto3Bytes, hnz, List.append_assoc]]
      sep_rw [hpack_t]; sep_perm) ($hk _)))

end LibsignalBinary.Proofs.Protocol.SessionEncodeVDecMacros
