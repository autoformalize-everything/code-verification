/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
import GeneratedLean.VDec.SpqrMergePolyEncDecomp

/-!
# SPQR v1.6.0 `PolynomialEncoder` `prost::encoding::message::merge` Proof (`ProtoMergePolyEnc`)

ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2`) verification of `mergePolyEncoderAtom`
(`depth = 98`, `maxStack = 1`, `alloca 0:72` = 24B local `Vec<u8>` + 48B `DecodeErrorKind`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append length_leBytes64
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder pbToProtoPolyEncoder)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr decodeVarint decodeKey checkWireType skipField
  mergeUint32 mergeBytes mergeRepeatedBytes mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin protoPrefixStep_polynomialEncoder_mergeField
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  extRustDeallocSym extProstDecodeErrorFromSym extProstDecodeErrorPushSym extGrowOneVecU8Sym
  SpqrByteVecOwn SpqrByteVecSliceOwn
)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialEncoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergePolyEncoderAtom decodeVarintAtom skipFieldAtom bytesMergeAtom
  decodeVarint_suffix mergeBytes_suffix ProstSubCursorOwn prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers SpqrProtoCodecDeps)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (
  mergeRepeatedBytes_ne mergeRepeatedBytes_err mergeRepeatedBytes_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (
  nestedVec_ne_iff_lt nestedVec_eq_of_not_ne elem_slot_bound polyEnc_pts_bound_step
  polyEnc_polys_bound_step mergeMessage_count_le uninit_24_split_8_8_8 sc24_empty_unpack
  sc24_hdr_to_uninit sc24_unpack_q_u64 sc24_q_u64_to_uninit madd_len24 add_len1
  nestedVecBody_eq_ent uninit_push_slot_split_madd
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU LoopBudgetU
  loopBudgetU_has_step_lin loopBudgetU_decode_varint_ok_or_lin
  loopU_err_of_field loopU_step_not_canon loopU_step_canon_info loopU_ok_of_field
  polyCapAt_succ_of_lt polyCapAt_succ_of_eq polyCapAt_eq_self_iff
  MaybeExactNestedByteVecOwn maybeZeroCapByteVec_of_words PolyEncFlexOwn polyEncFlexOwn_to_own
  prostMessageMergeUnifiedSpec bytesCostP bytesCostS growVecCostP growVecCostS
  SpqrProtoCodecDepsU err_from_uninit_u_ok err_push_wrap_u_ok
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_bytes_merge_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  spqrProtoCodecDepsToU stackNeedU_varint_le stackNeedU_bytes_le stackNeedU_growVec_le
  loopBudgetU_varint_le entry_dv_ok_or_lin
  maybeExactNestedByteVec_open maybeExactNestedByteVec_push
  polyEncStepCanon
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  bv64_add24_16 bv64_add24_8 bv64_add24_9 checkCall_ofFn_c fnSpecAt_atom_add_zero
  fnSpecAt_errFromUninit fnSpecAt_errPushWrap fnSpecAt_freeBlockNoRefund fnSpecAt_nestedByteVecGrowOne
  fnSpecAt_subBytesMerge fnSpecAt_subDecodeVarint fnSpecAt_subSkipField forget_subCursor_v2
  freeBlockNoRefundV2Spec liftFn_prostMerge_abiCallOk nestedByteVecGrowOneV2Spec pmPost
  pm_and7_eq_wt_u64 pm_errKind_tail_ok pm_err_ptr_ne_zero pm_join2_b8 pm_ret_err pm_ret_ok
  pm_tag_eq pm_tag_ne pm_tag_trunc32_zext64 pm_wt_eq0 pm_wt_ne0
  prostErrFromUninitV2Spec prostErrPushWrapV2Spec ptsToU32_to_raw ptsToU64_to_raw
  raw_to_ptsToU32 raw_to_ptsToU64 subBytesMergeV2Spec subDecodeVarintV2Spec subSkipFieldV2Spec
  uninit_48_for_err10 uninit_split_72 uninit_split_8 uninit_split_at)
open GeneratedLean.VDec.SpqrMergePolyEncDecomp (
  spqrMergePolyEncHints spqrMergePolyEncIR spqrMergePolyEncMachCFG spqrMergePolyEnc_decompiled)

@[expose] public def polyEncoderCallOffs : List Nat :=
  [0x34, 0x74, 0xb4, 0x108, 0x124, 0x168, 0x184, 0x1b8, 0x1d8, 0x258, 0x294, 0x2b8, 0x2d8, 0x31c, 0x344]

/-! ## 1. Pure `mergeMessage` `pts` & `polys` Length-Bound Preservation -/

private theorem polyEnc_mergeField_len_step (m : PolynomialEncoder) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat)
    (m' : PolynomialEncoder) (rest' : List (BitVec 8))
    (hok : PolynomialEncoder.mergeField m tag wt rest d = .ok (m', rest')) :
    m'.pts.length + rest'.length ≤ m.pts.length + rest.length + 1 ∧
      m'.polys.length + rest'.length ≤ m.polys.length + rest.length + 1 := by
  have hle := (protoPrefixStep_polynomialEncoder_mergeField m tag wt d).length_le hok
  unfold PolynomialEncoder.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeUint32 wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok; unfold mergeRepeatedBytes at hok
      rcases hm : mergeBytes wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have ⟨hlt, _⟩ := mergeBytes_suffix hm
      dsimp only; rw [List.length_append, List.length_singleton]; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : tag == 3#32
      · simp only [h3, ↓reduceIte] at hok; unfold mergeRepeatedBytes at hok
        rcases hm : mergeBytes wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; have ⟨hlt, _⟩ := mergeBytes_suffix hm
        dsimp only; rw [List.length_append, List.length_singleton]; omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; omega

public theorem polyEnc_mergeMessage_pts_le {wt : WireType} {m m' : PolynomialEncoder}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage PolynomialEncoder.mergeField wt m bs d = .ok (m', rest')) :
    m'.pts.length + rest'.length ≤ m.pts.length + bs.length :=
  mergeMessage_count_le protoPrefixStep_polynomialEncoder_mergeField (fun m t w r d m' r' h => (polyEnc_mergeField_len_step m t w r d m' r' h).1) hok

public theorem polyEnc_mergeMessage_polys_le {wt : WireType} {m m' : PolynomialEncoder}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage PolynomialEncoder.mergeField wt m bs d = .ok (m', rest')) :
    m'.polys.length + rest'.length ≤ m.polys.length + bs.length :=
  mergeMessage_count_le protoPrefixStep_polynomialEncoder_mergeField (fun m t w r d m' r' h => (polyEnc_mergeField_len_step m t w r d m' r' h).2) hok

public theorem polyEnc_mergeMessage_pts_polys_le {wt : WireType} {m m' : PolynomialEncoder}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage PolynomialEncoder.mergeField wt m bs d = .ok (m', rest')) :
    m'.pts.length + rest'.length ≤ m.pts.length + bs.length ∧
      m'.polys.length + rest'.length ≤ m.polys.length + bs.length :=
  ⟨polyEnc_mergeMessage_pts_le hok, polyEnc_mergeMessage_polys_le hok⟩

/-! ## 2. ProofLib V2 Infrastructure & Local Scratch Helpers -/

private abbrev peCfg (pl : LinkPlacement) (mcs : Nat) : CallCfg :=
  CallCfg.ofFn pl spqrMergePolyEncMachCFG spqrMergePolyEncHints mcs .sysv

private theorem pe_chkShape :
    VDec.V2.checkFnCallSpecShape spqrMergePolyEncMachCFG spqrMergePolyEncHints spqrMergePolyEncIR
      (CallSig.c 3 1 0 .sysv).argLocs (CallSig.c 3 1 0 .sysv).retLocs = true := by
  dsimp only [CallSig.c]; decide

private theorem pe_sym0 (pl : LinkPlacement) (mcs : Nat) :
    (peCfg pl mcs).symAddr 0 = pl.symAddr extRustDeallocSym := rfl
private theorem pe_sym1 (pl : LinkPlacement) (mcs : Nat) :
    (peCfg pl mcs).symAddr 1 = pl.symAddr extProstDecodeErrorPushSym := rfl
private theorem pe_sym2 (pl : LinkPlacement) (mcs : Nat) :
    (peCfg pl mcs).symAddr 2 = pl.symAddr extGrowOneVecU8Sym := rfl
private theorem pe_sym3 (pl : LinkPlacement) (mcs : Nat) :
    (peCfg pl mcs).symAddr 3 = pl.symAddr extProstDecodeErrorFromSym := rfl
private theorem pe_sym4 (pl : LinkPlacement) (mcs : Nat) :
    (peCfg pl mcs).symAddr 4 = pl.atomAddr skipFieldAtom.id + 0#64 := rfl
private theorem pe_sym5 (pl : LinkPlacement) (mcs : Nat) :
    (peCfg pl mcs).symAddr 5 = pl.atomAddr bytesMergeAtom.id + 0#64 := rfl
private theorem pe_sym6 (pl : LinkPlacement) (mcs : Nat) :
    (peCfg pl mcs).symAddr 6 = pl.atomAddr decodeVarintAtom.id + 0#64 := rfl

private theorem pe_chk_free (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (peCfg pl mcs).checkCall (some 0) 3 0 (CallSig.c 3 0 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyEncMachCFG spqrMergePolyEncHints mcs 0 3 0 sn (hstk := h)
private theorem pe_chk_push (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (peCfg pl mcs).checkCall (some 1) 5 0 (CallSig.c 5 0 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyEncMachCFG spqrMergePolyEncHints mcs 1 5 0 sn (hstk := h)
private theorem pe_chk_grow (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (peCfg pl mcs).checkCall (some 2) 1 0 (CallSig.c 1 0 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyEncMachCFG spqrMergePolyEncHints mcs 2 1 0 sn (hstk := h)
private theorem pe_chk_from (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (peCfg pl mcs).checkCall (some 3) 1 1 (CallSig.c 1 1 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyEncMachCFG spqrMergePolyEncHints mcs 3 1 1 sn (hstk := h)
private theorem pe_chk_skip (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (peCfg pl mcs).checkCall (some 4) 4 1 (CallSig.c 4 1 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyEncMachCFG spqrMergePolyEncHints mcs 4 4 1 sn (hstk := h)
private theorem pe_chk_bytes (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (peCfg pl mcs).checkCall (some 5) 3 1 (CallSig.c 3 1 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyEncMachCFG spqrMergePolyEncHints mcs 5 3 1 sn (hstk := h)
private theorem pe_chk_dv (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (peCfg pl mcs).checkCall (some 6) 1 2 (CallSig.c 1 2 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyEncMachCFG spqrMergePolyEncHints mcs 6 1 2 sn (hstk := h)

private theorem bv64_add24_8' (p : BitVec 64) : (p + 0x18#64) + 8#64 = p + 0x20#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem bv64_add24_16' (p : BitVec 64) : (p + 0x18#64) + 16#64 = p + 0x28#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem ptsToU64_to_raw_at {p q : BitVec 64} (h : p = q) (w : BitVec 64) :
    ptsToU64 p .full w ⊢ ptsTo q .full (leBytes64 w) := by
  subst h; exact ptsToU64_to_raw p w

private theorem raw_to_ptsToU64_at {p q : BitVec 64} (h : p = q) (w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ ptsToU64 q .full w := by
  subst h; exact raw_to_ptsToU64 p w

private theorem raw_to_ptsToU64_add1 {p q : BitVec 64} (h : p = q) (len : Nat) :
    ptsTo p .full (leBytes64 (BitVec.ofNat 64 len + 1#64)) ⊢ ptsToU64 q .full (BitVec.ofNat 64 (len + 1)) := by
  subst h; rw [add_len1]; exact raw_to_ptsToU64 p _

private theorem bv64_add24_8_nat (p : BitVec 64) : p + BitVec.ofNat 64 (24 + 8) = p + 0x20#64 := rfl
private theorem bv64_add24_8_unfold (p : BitVec 64) :
    p + BitVec.ofNat 64 (24 + 8) = (p + 0x18#64) + 8#64 := (bv64_add24_8' p).symm

private theorem polyEncFlexOwn_unpack (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : PolynomialEncoder) :
    PolyEncFlexOwn exact block p m ⊢
      ∃ₛ pad : List (BitVec 8), ⌜p.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        MaybeExactNestedByteVecOwn exact block p m.pts ∗
        MaybeExactNestedByteVecOwn exact block (p + 0x18#64) m.polys ∗
        ptsToU32 (p + 0x30#64) .full m.idx ∗ ptsTo (p + 0x34#64) .full pad := Entails.rfl

section PolynomialEncoderV2

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : PolynomialEncoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
  (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}

private abbrev peMcs : Nat := deps.stackNeedU 0 5424 - spqrMergePolyEncHints.layout.frameSize

private abbrev PeWp (wt : WireType) (bid : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (peCfg pl (peMcs deps)) spqrMergePolyEncIR ab
    (pmPost PolynomialEncoderPBOwn PolynomialEncoder.mergeField heap block wt 98 1
      msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98)
      (msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98) ab 72)
    bid args tailPost

private theorem wp_pe_ok (wt : WireType) (mOk : PolynomialEncoder) (rem : List (BitVec 8))
    (pa sa : Nat) (hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 = .ok (mOk, rem))
    (hpa : physAvail - msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa)
    (hsa : slotsAvail - msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗ PolynomialEncoderPBOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 35 [] := by
  iStart as [#hctx ha24 ha48 hm hbuf hd hh]
  wp_steps; wp_jump; wp_steps; wp_ret
  iApply (pm_ret_ok hmm hpa hsa); rw [uninit_split_72 (ab 0)]; iFrame

private theorem wp_pe_7 (_hlin : mode = .linear) (wt : WireType) (mErr : PolynomialEncoder)
    (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 = .error e)
    (hpa : physAvail - msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa)
    (hsa : slotsAvail - msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗ PolynomialEncoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 7 [.i64 boxPtr] := by
  iStart as [#hctx ha24 ha48 hm hb hs hd herr hh]
  wp_steps; wp_ret; iApply (pm_ret_err mErr hmm hpa hsa); rw [uninit_split_72 (ab 0)]; iFrame

private theorem wp_pe_6 (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialEncoder)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 72 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa - deps.errSlots) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗
      ptsTo (ab 0 + 24#64) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
      ptsTo (ab 0 + 32#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (24 + (8 + tailBs.length))) (40 - tailBs.length) ∗
      PolynomialEncoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 6 [] := by
  subst hlin
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hstk := deps.baseCalleeStack_bounds
  have hchk := pe_chk_from pl (peMcs deps) (32 + deps.allocStack) (by
    dsimp only [peMcs, spqrMergePolyEncHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  have hab24 : (ab 0 + 24#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
  have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0 + 24#64) init 0 pa sa)
  rw [← pe_sym3 pl (peMcs deps)] at hspec
  iStart as [#hctx ha24 h0 htail hrem hm hb hs hd hh]
  have hkt := pm_errKind_tail_ok k hk tailBs ht
  pm_norm_err_addrs
  pm_do_errFrom hctx, hspec,
    (prostErrFromUninitV2Spec heap block (ab 0 + 24#64) init 0 pa sa deps.allocStack),
    (ab 0 + 24#64), (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
    [h0 htail hrem hh],
    ⟨rfl, hab24, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retFrom ha48' herr hh'
  wp_jump
  iDestruct (prostDecodeErrOwn_mono block retFrom (by decide : 0 ≤ 1)) with [herr] as herr1
  iApply (wp_pe_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
    rfl wt mErr retFrom (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm (by omega) (by omega)); iFrame

private theorem wp_pe_4 (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialEncoder)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 72 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa - deps.errSlots) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsTo (ab 0 + 32#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (24 + (8 + tailBs.length))) (40 - tailBs.length) ∗
      PolynomialEncoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 4 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  iStart as [#hctx ha24 ha8 htail hrem hm hb hs hd hh]
  wp_steps; wp_jump
  iApply (wp_pe_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
    hlin wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame

private theorem wp_pe_51 (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialEncoder)
    (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa - prostErrStepSlots) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsTo (ab 0 + 24#64) .full (leBytes64 boxPtr) ∗
      ptsToUninit (ab 0 + 32#64) 40 ∗ PolynomialEncoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 51 [.i64 msgStr, .i64 msgLen, .i64 fldStr, .i64 fldLen] := by
  subst hlin
  have hstk := deps.baseCalleeStack_bounds
  have hchk := pe_chk_push pl (peMcs deps) (176 + Nat.max deps.allocStack deps.reallocStack) (by
    dsimp only [peMcs, spqrMergePolyEncHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
  have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps rfl (ab 0 + 24#64) boxPtr entry 0 pa sa)
  rw [← pe_sym1 pl (peMcs deps)] at hspec
  iStart as [#hctx ha24 hbox ha40 hm hb hs hd herr hh]
  pm_do_errPush hctx, hspec,
    (prostErrPushWrapV2Spec heap block (ab 0 + 24#64) boxPtr entry 0 pa sa deps.allocStack deps.reallocStack),
    (ab 0 + 24#64), boxPtr, [hbox ha40 herr hh], ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_s, hs_s⟩ => pa' sa' hpe ha48 herr' hh'
  wp_jump; wp_steps; wp_ret
  iApply (pm_ret_err (pa := pa') (sa := sa') mErr hmm (by omega) (by omega))
  rw [uninit_split_72 (ab 0)]; iFrame

private theorem wp_pe_dealloc_err (hlin : mode = .linear) (isPts : Bool) (mErr : PolynomialEncoder)
    (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hmm : mergeMessage PolynomialEncoder.mergeField .lengthDelimited msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 .lengthDelimited () msg bs 98 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 .lengthDelimited () msg bs 98 ≤ sa - prostErrStepSlots) :
    (ctx ∗ SpqrByteVecOwn block (ab 0) .full [] ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
      PolynomialEncoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      .lengthDelimited (if isPts then 47 else 44) [.i64 boxPtr] := by
  subst hlin
  have hstk := deps.baseCalleeStack_bounds
  have hchk_fr := pe_chk_free pl (peMcs deps) deps.freeStack (by
    dsimp only [peMcs, spqrMergePolyEncHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  iStart as [#hctx hsc ha48 hm hb hs hd herr hh]
  iDestruct (sc24_empty_unpack block (ab 0)) with [hsc] as ⟨%cap, %scPtr, %hsc_p, hcap, hptr, hlen, hbody⟩
  rcases hsc_p with ⟨hab24, hcap63, hsc_nz⟩
  iDestruct (ptsToU64_to_raw (ab 0) (BitVec.ofNat 64 cap)) with [hcap] as hcap_r
  cases isPts <;> (
    wp_steps; wp_branch hcz
    · have hcap0 : cap = 0 := by
        have hto := congrArg BitVec.toNat (show BitVec.ofNat 64 cap = 0#64 by simpa using hcz)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; exact hto
      subst hcap0; simp only [↓reduceIte]
      iDestruct (raw_to_ptsToU64 (ab 0) 0#64) with [hcap_r] as hcap
      iMod (sc24_hdr_to_uninit (ab 0) 0#64 scPtr 0#64 hab24) with [hcap hptr hlen] as ha24
      iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 24#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
      wp_steps; wp_jump; try (wp_steps; wp_jump)
      iApply (wp_pe_51 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl .lengthDelimited mErr boxPtr _ _ _ _ pa sa e hmm hp_s hs_s hpa' hsa'); pm_norm_err_addrs; iFrame
    · have hcap_ne : cap ≠ 0 := by intro h0; subst h0; simp at hcz
      simp only [hcap_ne, ↓reduceIte]
      iDestruct hbody as ⟨hbu, hblk⟩
      iDestruct (ptsToU64_to_raw (ab 0 + 8#64) scPtr) with [hptr] as hptr_r
      have hspec_fr := fnSpecAt_freeBlockNoRefund (deps.dealloc_ok rfl scPtr cap pa sa)
      rw [← pe_sym0 pl (peMcs deps)] at hspec_fr
      pm_call_free hctx, hspec_fr,
        (freeBlockNoRefundV2Spec heap block scPtr cap pa sa deps.freeStack),
        [hbu hblk hh], ⟨rfl, hsc_nz⟩ => hh'
      wp_steps; wp_jump
      iDestruct (raw_to_ptsToU64 (ab 0) (BitVec.ofNat 64 cap)) with [hcap_r] as hcap
      iDestruct (raw_to_ptsToU64 (ab 0 + 8#64) scPtr) with [hptr_r] as hptr
      iMod (sc24_hdr_to_uninit (ab 0) (BitVec.ofNat 64 cap) scPtr 0#64 hab24) with [hcap hptr hlen] as ha24
      iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 24#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
      wp_steps; wp_jump; try (wp_steps; wp_jump)
      iApply (wp_pe_51 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl .lengthDelimited mErr boxPtr _ _ _ _ pa sa e hmm hp_s hs_s hpa' hsa'); pm_norm_err_addrs; iFrame)

private theorem wp_pe_u32_arm (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 72 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length)
    (hlen_le : len.toNat ≤ rest0.length) (curM : PolynomialEncoder)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
    (hcur_le : cur.length ≤ rest0.length)
    (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hpolys_cur : curM.polys.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest))
    (hloop_eq : mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialEncoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
    (hih : ∀ (m' : PolynomialEncoder) (c' : List (BitVec 8)) (p' s' : Nat),
      c'.length < cur.length → c'.length ≤ rest0.length →
      m'.pts.length + c'.length ≤ deps.maxVecCap → m'.polys.length + c'.length ≤ deps.maxVecCap →
      mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
        mergeLoopBin PolynomialEncoder.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 97 →
      LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () m' c' (rest0.length - len.toNat) 97 p' s' →
      (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr m' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
      PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr, .i64 1#64, .i64 24#64]) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
      PolyEncFlexOwn (mode == .canon) block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      .lengthDelimited 27
      [.i64 (keyVal &&& 7#64), .i64 bufPtrPtr, .i64 msgPtr, .i64 slicePtr,
        .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 24#64] := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hmax_lt := deps.h_maxWireLen_lt; have hstk := deps.baseCalleeStack_bounds
  have hchk_dv := pe_chk_dv pl (peMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide))
  iStart as [#hctx ha24 ha48 hmsg hcur hdata hh]
  wp_steps; wp_branch hwt_nz
  · have hwt_ne0 := pm_wt_ne0 hwt_lt hwt_tr8 (by simpa using hwt_nz)
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField
      hdv0 hlen_le hgt hdk (show PolynomialEncoder.mergeField curM 1#32 wt_f rest 97 = .error (.unexpectedWireType .varint wt_f) by
        simp [PolynomialEncoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne0]) hloop_eq hb
    subst hlin
    have hchk_from := pe_chk_from pl (peMcs deps) (32 + deps.allocStack) (by
      dsimp only [peMcs, spqrMergePolyEncHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
    have hab24 : (ab 0 + 24#64).toNat + 48 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (24#64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    iDestruct (polyEncFlexOwn_to_own false block msgPtr curM) with [hmsg] as hm_own
    iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
    iDestruct (Entails.of_eq (uninit_48_for_err10 (ab 0 + 24#64))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
    let init := leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 0#8]
    have hspec_f := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0 + 24#64) init 0 curPhys curSlots)
    rw [← pe_sym3 pl (peMcs deps)] at hspec_f
    pm_norm_err_addrs; wp_steps
    have hjoin := pm_join2_b8 (ab 0 + 24#64) ((keyVal &&& 7#64).truncate 8) 0#8
    rw [bv64_add24_8, bv64_add24_9] at hjoin
    iDestruct (hjoin) with [ha1a ha1b] as htail2
    have hkt := pm_errKind_tail_ok 6 (by decide) [(keyVal &&& 7#64).truncate 8, 0#8] (by simp)
    pm_do_errFrom hctx, hspec_f,
      (prostErrFromUninitV2Spec heap block (ab 0 + 24#64) init 0 curPhys curSlots deps.allocStack),
      (ab 0 + 24#64), 0x8000000000000006#64, [(keyVal &&& 7#64).truncate 8, 0#8], (by simp),
      [ha8 htail2 ha38 hh],
      ⟨rfl, hab24, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
    wp_jump
    iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 24#64) 48 (by decide) (by decide))) with [ha48'] as [ha8' ha40']
    wp_steps; wp_jump; wp_steps; wp_jump
    iApply (wp_pe_51 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      rfl .lengthDelimited curM retF _ _ _ _ (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots) e hmm (by omega) (by omega) (by omega) (by omega)); pm_norm_err_addrs; iFrame
  · have hwt0 := pm_wt_eq0 hwt_lt hwt_tr8 (by simpa using hwt_nz); subst hwt0
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
    have hdv_can : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
      cases mode with
      | linear => exact Or.inl rfl
      | canon =>
        obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk hb
        rcases hdv : decodeVarint rest with _ | ⟨v, r⟩
        · simp [PolynomialEncoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv] at hmf_ok
        · exact Or.inr ⟨v, r, rfl⟩
    have hspec_dv := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
      (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) hdv_can))
    rw [← pe_sym6 pl (peMcs deps)] at hspec_dv
    pm_call_dv hctx, hspec_dv,
      (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.varintPhys deps.varintSlots deps.varintStack),
      [hcur hdata hh], ⟨rfl, hdv_p, hdv_s⟩ => ret0 ret1 hpostDv
    rcases hdv_v : decodeVarint rest with edv | ⟨v, rest'⟩
    · dsimp only; iDestruct hpostDv as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
      rcases hpe with ⟨hret_dv, hpa_dv, hsa_dv⟩
      iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := ret1) (k := 0)) with [herr] as [%hne0 herr]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField
        hdv0 hlen_le hgt hdk (show PolynomialEncoder.mergeField curM 1#32 .varint rest 97 = .error edv by
          simp [PolynomialEncoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv_v]) hloop_eq hb
      subst hlin; wp_steps; wp_branch hbz
      · exfalso; simp [hret_dv] at hbz
      · wp_steps; wp_branch hnz
        · iDestruct (polyEncFlexOwn_to_own false block msgPtr curM) with [hmsg] as hm_own
          iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 24#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
          wp_steps; wp_jump; wp_steps; wp_jump
          iApply (wp_pe_51 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            rfl .lengthDelimited curM ret1 _ _ _ _ pa' sa' e hmm (by omega) (by omega) (by omega) (by omega)); pm_norm_err_addrs; iFrame
        · exfalso; exact hne0 (by simpa using hnz)
    · dsimp only; iDestruct hpostDv as ⟨%hpok, hcur', hd', hh'⟩
      have ⟨hlt_v, _⟩ := decodeVarint_suffix hdv_v
      wp_steps; wp_branch hbz
      · have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialEncoder_mergeField hgt hdk
          (show PolynomialEncoder.mergeField curM 1#32 .varint rest 97 = .ok ({ curM with idx := v.truncate 32 }, rest') by
            simp [PolynomialEncoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv_v])
          (costP := 0) (costS := 0) (nextF := ())
          (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun hcan => by simp [polyEncStepCanon])
          (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
        rw [hpok.2]
        iDestruct (polyEncFlexOwn_unpack (mode == .canon) block msgPtr curM) with [hmsg] as ⟨%pad, %hbp, hpts, hpolys, hidx, hpad⟩
        iDestruct (ptsToU32_to_raw (msgPtr + 0x30#64) curM.idx) with [hidx] as hidx
        wp_steps; wp_jump
        iDestruct (raw_to_ptsToU32 (msgPtr + 0x30#64) (v.truncate 32)) with [hidx] as hidx
        iApply (hih { curM with idx := v.truncate 32 } rest' curPhys curSlots (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega) hloop' hb')
        iFrame; unfold PolyEncFlexOwn; iExists pad; iSplit; · exact hbp
        · dsimp only [pbToProtoPolyEncoder]; iFrame
      · exfalso; simp [hpok.1] at hbz

private theorem polyEncFlexOwn_focus (isPts : Bool) (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : PolynomialEncoder) :
    PolyEncFlexOwn exact block p m ⊢
      ∃ₛ pad : List (BitVec 8), ⌜p.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        MaybeExactNestedByteVecOwn exact block (if isPts then p else p + 0x18#64) (if isPts then m.pts else m.polys) ∗
        MaybeExactNestedByteVecOwn exact block (if isPts then p + 0x18#64 else p) (if isPts then m.polys else m.pts) ∗
        ptsToU32 (p + 0x30#64) .full m.idx ∗ ptsTo (p + 0x34#64) .full pad := by
  cases isPts <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iStart as h; iDestruct (polyEncFlexOwn_unpack exact block p m) with [h] as ⟨%pad, %hb, h1, h2, h3, h4⟩
    iExists pad; iSplit; · exact hb
    · iFrame
  · exact polyEncFlexOwn_unpack exact block p m

private theorem polyEncFlexOwn_refold (isPts : Bool) (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : PolynomialEncoder) (nb : List (BitVec 8)) (pad : List (BitVec 8))
    (hb : p.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4) :
    (MaybeExactNestedByteVecOwn exact block (if isPts then p else p + 0x18#64)
        ((if isPts then m.pts else m.polys) ++ [nb]) ∗
      MaybeExactNestedByteVecOwn exact block (if isPts then p + 0x18#64 else p)
        (if isPts then m.polys else m.pts) ∗
      ptsToU32 (p + 0x30#64) .full m.idx ∗ ptsTo (p + 0x34#64) .full pad) ⊢
    PolyEncFlexOwn exact block p
      (if isPts then { m with pts := m.pts ++ [nb] } else { m with polys := m.polys ++ [nb] }) := by
  cases isPts <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
  · iStart as [h1 h2 h3 h4]; unfold PolyEncFlexOwn; iExists pad; iSplit; · exact hb
    · dsimp only [pbToProtoPolyEncoder]; iFrame

local macro "def_pe_vec_arm" pushName:ident armName:ident isPtsNum:num : command => do
  let isPts := isPtsNum.getNat != 0
  let isPtsTerm ← if isPts then `(term| true) else `(term| false)
  let tagVal ← if isPts then `(term| 2#32) else `(term| 3#32)
  let pushBid := Lean.Syntax.mkNumLit (if isPts then "26" else "21")
  let armBid := Lean.Syntax.mkNumLit (if isPts then "22" else "17")
  let fldBase ← if isPts then `(term| msgPtr) else `(term| msgPtr + 0x18#64)
  let othBase ← if isPts then `(term| msgPtr + 0x18#64) else `(term| msgPtr)
  let ptrBase ← if isPts then `(term| msgPtr + 8#64) else `(term| msgPtr + 0x20#64)
  let lenBase ← if isPts then `(term| msgPtr + 16#64) else `(term| msgPtr + 0x28#64)
  let fldAcc ← if isPts then `(term| curM.pts) else `(term| curM.polys)
  let othAcc ← if isPts then `(term| curM.polys) else `(term| curM.pts)
  let updAcc ← if isPts then `(term| { curM with pts := curM.pts ++ [newBs] })
               else `(term| { curM with polys := curM.polys ++ [newBs] })
  let boundStep ← if isPts then `(ident| polyEnc_pts_bound_step) else `(ident| polyEnc_polys_bound_step)
  let off8Eq ← if isPts then `(term| fun _ : BitVec 64 => rfl) else `(term| bv64_add24_8')
  let off16Eq ← if isPts then `(term| fun _ : BitVec 64 => rfl) else `(term| bv64_add24_16')
  let off8Nat ← if isPts then `(term| fun _ : BitVec 64 => rfl) else `(term| bv64_add24_8_nat)
  let fixGrowPtrTac ← if isPts then `(tactic| skip)
    else `(tactic| iDestruct (Entails.of_eq (congrArg (fun a => ptsToU64 a .full bufPtr) (bv64_add24_8_unfold msgPtr))) with [hptr] as hptr)
  let depsId := Lean.mkIdent `deps
  let modeId := Lean.mkIdent `mode
  let simpHscTac ← if isPts then
    `(tactic| simp only [show (2#32 == 1#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hsc)
  else
    `(tactic| simp only [show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hsc)
  let simpFocTac ← if isPts then `(tactic| simp only [↓reduceIte] at hfoc) else `(tactic| simp only [Bool.false_eq_true, ↓reduceIte] at hfoc)
  let simpRefTac ← if isPts then `(tactic| simp only [↓reduceIte] at href) else `(tactic| simp only [Bool.false_eq_true, ↓reduceIte] at href)
  let mfNeProof ← if isPts then
    `(term| fun curM wt_f rest (hne : wt_f ≠ .lengthDelimited) =>
      show PolynomialEncoder.mergeField curM 2#32 wt_f rest 97 = .error (.unexpectedWireType .lengthDelimited wt_f) by
        simp only [PolynomialEncoder.mergeField, show (2#32 == 1#32) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, mergeRepeatedBytes_ne _ rest hne, Bind.bind, Except.bind])
  else
    `(term| fun curM wt_f rest (hne : wt_f ≠ .lengthDelimited) =>
      show PolynomialEncoder.mergeField curM 3#32 wt_f rest 97 = .error (.unexpectedWireType .lengthDelimited wt_f) by
        simp only [PolynomialEncoder.mergeField, show (3#32 == 1#32) = false from rfl,
          show (3#32 == 2#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          mergeRepeatedBytes_ne _ rest hne, Bind.bind, Except.bind])
  let mfErrProof ← if isPts then
    `(term| fun curM wt_f rest emb (hmb : mergeBytes wt_f rest = .error emb) =>
      show PolynomialEncoder.mergeField curM 2#32 wt_f rest 97 = .error emb by
        simp only [PolynomialEncoder.mergeField, show (2#32 == 1#32) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, mergeRepeatedBytes_err _ hmb, Bind.bind, Except.bind])
  else
    `(term| fun curM wt_f rest emb (hmb : mergeBytes wt_f rest = .error emb) =>
      show PolynomialEncoder.mergeField curM 3#32 wt_f rest 97 = .error emb by
        simp only [PolynomialEncoder.mergeField, show (3#32 == 1#32) = false from rfl,
          show (3#32 == 2#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          mergeRepeatedBytes_err _ hmb, Bind.bind, Except.bind])
  let mfOkProof ← if isPts then
    `(term| fun curM wt_f rest newBs rest' (hmb : mergeBytes wt_f rest = .ok (newBs, rest')) =>
      show PolynomialEncoder.mergeField curM 2#32 wt_f rest 97 = .ok ({ curM with pts := curM.pts ++ [newBs] }, rest') by
        simp only [PolynomialEncoder.mergeField, show (2#32 == 1#32) = false from rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, mergeRepeatedBytes_ok _ hmb, Bind.bind, Except.bind])
  else
    `(term| fun curM wt_f rest newBs rest' (hmb : mergeBytes wt_f rest = .ok (newBs, rest')) =>
      show PolynomialEncoder.mergeField curM 3#32 wt_f rest 97 = .ok ({ curM with polys := curM.polys ++ [newBs] }, rest') by
        simp only [PolynomialEncoder.mergeField, show (3#32 == 1#32) = false from rfl,
          show (3#32 == 2#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          mergeRepeatedBytes_ok _ hmb, Bind.bind, Except.bind])
  `(
    omit [SepPersistent ctx] in
    private theorem $pushName (lim : BitVec 64) (hab0 : (ab 0).toNat + 24 ≤ 2 ^ 64)
        (cap : Nat) (bufPtr : BitVec 64) (vs : List (List (BitVec 8))) (newBs : List (BitVec 8))
        (hhdr24 : ($fldBase).toNat + 24 ≤ 2 ^ 64) (hlt_cap : vs.length < cap)
        (hcap63 : cap * 24 < 2 ^ 63) (hbnz : bufPtr ≠ 0#64) (hal8 : bufPtr.toNat % 8 = 0)
        (hbbnd : bufPtr.toNat + cap * 24 ≤ 2 ^ 64)
        (hex_next : (mode == .canon) = true → cap = LibsignalBinary.Proofs.Spqr.PoolAlloc4b1.polyCapAt (vs.length + 1) ∧ vs.length < 16)
        (R : SepProp)
        (hcont : (ptsToUninit (ab 0) 24 ∗
          MaybeExactNestedByteVecOwn (mode == .canon) block ($fldBase) (vs ++ [newBs]) ∗ R) ⊢
          PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
            .lengthDelimited 9 [.i64 slicePtr, .i64 lim, .i64 bufPtrPtr, .i64 msgPtr, .i64 1#64, .i64 24#64]) :
        (SpqrByteVecOwn block (ab 0) .full newBs ∗
          ptsToU64 ($fldBase) .full (BitVec.ofNat 64 cap) ∗
          ptsTo ($ptrBase) .full (leBytes64 bufPtr) ∗
          ptsTo ($lenBase) .full (leBytes64 (BitVec.ofNat 64 vs.length)) ∗
          SpqrByteVecSliceOwn block bufPtr .full vs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (vs.length * 24)) ((cap - vs.length) * 24) ∗
          block bufPtr (cap * 24) ∗ R) ⊢
        PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
          .lengthDelimited $pushBid
          [.i64 msgPtr, .i64 (BitVec.ofNat 64 vs.length), .i64 24#64, .i64 slicePtr, .i64 lim,
            .i64 bufPtrPtr, .i64 1#64] := by
      iStart as [hsc hcap hptr_r hlen_r hsl hun hblk hR]
      iDestruct (sc24_unpack_q_u64 block (ab 0) newBs) with [hsc] as ⟨%q0, %wLen, %B, %hrepack, hq0, hwl, hB⟩
      iDestruct (uninit_push_slot_split_madd bufPtr hlt_cap hbbnd) with [hun] as [hu16 [hu8 hrem]]
      wp_steps; wp_jump
      iMod (sc24_q_u64_to_uninit (ab 0) q0 wLen hab0) with [hq0 hwl] as ha24'
      have hrep : (ptsTo (bufPtr + BitVec.ofNat 64 vs.length * 24#64) .full (leBytes128 (word128OfBytesLE (leBytes128 q0) 0)) ∗
          ptsTo (bufPtr + BitVec.ofNat 64 vs.length * 24#64 + 16#64) .full (leBytes64 wLen) ∗ B) ⊢
          SpqrByteVecOwn block (bufPtr + BitVec.ofNat 64 (vs.length * 24)) .full newBs := by
        rw [AtomSep.word128OfBytesLE_leBytes128, madd_len24]
        exact hrepack (bufPtr + BitVec.ofNat 64 (vs.length * 24)) (elem_slot_bound hlt_cap hbbnd)
      iDestruct (hrep) with [hu16 hu8 hB] as helem
      iDestruct (raw_to_ptsToU64_at ($off8Eq msgPtr).symm bufPtr) with [hptr_r] as hptr
      iDestruct (raw_to_ptsToU64_add1 ($off16Eq msgPtr).symm vs.length) with [hlen_r] as hlen
      iDestruct (maybeExactNestedByteVec_push (mode == .canon) block ($fldBase) bufPtr cap vs newBs
        hhdr24 hlt_cap hcap63 hbnz hal8 hbbnd hex_next)
        with [hcap hptr hlen hsl helem hrem hblk] as hfld'
      iApply (hcont); iFrame

    private theorem $armName (rest0 : List (BitVec 8)) (len : BitVec 64)
        (hab0 : (ab 0).toNat + 72 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
        (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length)
        (hlen_le : len.toNat ≤ rest0.length) (curM : PolynomialEncoder)
        (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length)
        (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
        (hpolys_cur : curM.polys.length + cur.length ≤ deps.maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
        (hwt_lt : (keyVal &&& 7#64).toNat < 6)
        (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk : decodeKey cur = .ok (($tagVal, wt_f), rest))
        (hloop_eq : mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
          mergeLoopBin PolynomialEncoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
        (hb : LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
        (hih : ∀ (m' : PolynomialEncoder) (c' : List (BitVec 8)) (p' s' : Nat),
          c'.length < cur.length → c'.length ≤ rest0.length →
          m'.pts.length + c'.length ≤ deps.maxVecCap → m'.polys.length + c'.length ≤ deps.maxVecCap →
          mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
            mergeLoopBin PolynomialEncoder.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 97 →
          LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () m' c' (rest0.length - len.toNat) 97 p' s' →
          (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
            PolyEncFlexOwn (mode == .canon) block msgPtr m' ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
          PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
            .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr, .i64 1#64, .i64 24#64]) :
        (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
          PolyEncFlexOwn (mode == .canon) block msgPtr curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
          .lengthDelimited $armBid
          [.i64 (keyVal &&& 7#64), .i64 bufPtrPtr, .i64 1#64, .i64 msgPtr, .i64 24#64,
            .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
      have hmax_lt := deps.h_maxWireLen_lt; have hstk := deps.baseCalleeStack_bounds
      have hchk_bm := pe_chk_bytes pl (peMcs deps) deps.bytesStack (stackNeedU_bytes_le deps 0 5424 160 (by decide) (by decide))
      have hchk_gr := pe_chk_grow pl (peMcs deps) deps.growVecStack (stackNeedU_growVec_le deps 0 5424 160 (by decide) (by decide))
      have hab24 : (ab 0 + 24#64).toNat + 48 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (24#64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      iStart as [#hctx ha24 ha48 hmsg hcur hdata hh]
      wp_steps; wp_branch hwt_ne
      · have hwt_ne2 : wt_f ≠ .lengthDelimited := by
          intro heq; subst heq
          have h2 := pm_and7_eq_wt_u64 hwt_lt hwt_tr8
          exact (by simpa using hwt_ne : keyVal &&& 7#64 ≠ 2#64) (by simpa [WireType.toU32] using h2)
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField
          hdv0 hlen_le hgt hdk ($mfNeProof curM wt_f rest hwt_ne2) hloop_eq hb
        subst hlin
        have hchk_from := pe_chk_from pl (peMcs ($depsId)) (32 + ($depsId).allocStack) (by
          dsimp only [peMcs, spqrMergePolyEncHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
        iDestruct (polyEncFlexOwn_to_own false block msgPtr curM) with [hmsg] as hm_own
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err10 (ab 0 + 24#64))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
        let init := leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 2#8]
        have hspec_f := fnSpecAt_errFromUninit (err_from_uninit_u_ok ($depsId) rfl (ab 0 + 24#64) init 0 curPhys curSlots)
        rw [← pe_sym3 pl (peMcs ($depsId))] at hspec_f
        pm_norm_err_addrs; wp_steps
        have hjoin := pm_join2_b8 (ab 0 + 24#64) ((keyVal &&& 7#64).truncate 8) 2#8
        rw [bv64_add24_8, bv64_add24_9] at hjoin
        iDestruct (hjoin) with [ha1a ha1b] as htail2
        have hkt := pm_errKind_tail_ok 6 (by decide) [(keyVal &&& 7#64).truncate 8, 2#8] (by simp)
        pm_do_errFrom hctx, hspec_f,
          (prostErrFromUninitV2Spec heap block (ab 0 + 24#64) init 0 curPhys curSlots ($depsId).allocStack),
          (ab 0 + 24#64), 0x8000000000000006#64, [(keyVal &&& 7#64).truncate 8, 2#8], (by simp),
          [ha8 htail2 ha38 hh],
          ⟨rfl, hab24, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
        wp_jump
        iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 24#64) 48 (by decide) (by decide))) with [ha48'] as [ha8' ha40']
        wp_steps; wp_jump; try (wp_steps; wp_jump)
        iApply (wp_pe_51 ($depsId) msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          rfl .lengthDelimited curM retF _ _ _ _ (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots) e hmm (by omega) (by omega) (by omega) (by omega)); pm_norm_err_addrs; iFrame
      · have ⟨hbg_p, hbg_s, hlen16_can, hbm_can⟩ :
            bytesCostP $modeId ($depsId).bytesPhys wt_f rest + growVecCostP $modeId ($depsId).growVecPhys ($fldAcc).length ≤ curPhys ∧
            bytesCostS $modeId ($depsId).bytesSlots wt_f rest + growVecCostS $modeId ($depsId).growVecSlots ($fldAcc).length ≤ curSlots ∧
            ($modeId = .canon → ($fldAcc).length < 16) ∧
            ($modeId = .canon → ($modeId == .canon) = true ∧ ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) := by
          cases $modeId:term with
          | linear =>
            have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
            dsimp only [bytesCostP, bytesCostS, growVecCostP, growVecCostS]
            exact ⟨by omega, by omega, (fun h => nomatch h), (fun h => nomatch h)⟩
          | canon =>
            obtain ⟨_, cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
            unfold polyEncStepCanon at hsc
            $simpHscTac:tactic
            split at hsc
            · rename_i h16
              have h16_lt : ($fldAcc).length < 16 := by
                have := (Bool.and_eq_true _ _).mp h16; simpa using this.1
              rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
              · simp [hmb, Except.toOption] at h16
              · simp only [Option.some.injEq, Prod.mk.injEq] at hsc
                rcases hsc with ⟨_, hcp_eq, hcs_eq⟩; subst hcp_eq; subst hcs_eq
                exact ⟨hcp, hcs, fun _ => h16_lt, fun _ => ⟨rfl, newBs, cur', rfl⟩⟩
            · simp at hsc
        iDestruct (Entails.of_eq (uninit_24_split_8_8_8 (ab 0))) with [ha24] as [ha0 [ha8 ha16]]
        wp_steps
        iDestruct (maybeZeroCapByteVec_of_words ($modeId == .canon) block (ab 0) 1#64 (by omega) (by decide))
          with [ha0 ha8 ha16] as hsc_vec
        have hspec_bm := fnSpecAt_atom_add_zero (fnSpecAt_subBytesMerge
          (sub_bytes_merge_u_ok ($depsId) ($modeId == .canon) wt_f (ab 0) bufPtrPtr slicePtr dataPtr dq [] bs rest curPhys curSlots (by omega) hbm_can))
        rw [← pe_sym5 pl (peMcs ($depsId))] at hspec_bm
        pm_call_bytes hctx, hspec_bm,
          (subBytesMergeV2Spec ($modeId == .canon) heap block wt_f (ab 0) bufPtrPtr slicePtr dataPtr dq [] bs rest
            curPhys curSlots (bytesCostP $modeId ($depsId).bytesPhys wt_f rest) (bytesCostS $modeId ($depsId).bytesSlots wt_f rest) ($depsId).bytesStack),
          [hsc_vec hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by omega, by omega, by omega⟩ => retBm hpostBm
        rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
        · dsimp only; iDestruct hpostBm as ⟨%pa', %sa', %hpe, hsc', hb', hs', hd', herr, hh'⟩
          rcases hpe with ⟨hpa_b, hsa_b⟩
          iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retBm) (k := 0)) with [herr] as [%hne0 herr]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField
            hdv0 hlen_le hgt hdk ($mfErrProof curM wt_f rest emb hmb) hloop_eq hb
          subst hlin; dsimp only [bytesCostP, bytesCostS] at hpa_b hsa_b
          wp_steps; wp_branch hnz
          · iDestruct (polyEncFlexOwn_to_own false block msgPtr curM) with [hmsg] as hm_own
            iApply (wp_pe_dealloc_err ($depsId) msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
              rfl $isPtsTerm curM retBm pa' sa' e hmm (by omega) (by omega) (by omega) (by omega)); iFrame
          · exfalso; exact hne0 (by simpa using hnz)
        · dsimp only; iDestruct hpostBm as ⟨%pa', %sa', %hpe, hsc', hcur', hd', hh'⟩
          rcases hpe with ⟨hret_b, hpa_b, hsa_b⟩
          have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
          wp_steps; wp_branch hnz
          · simp [hret_b] at hnz
          · have hfoc := polyEncFlexOwn_focus $isPtsTerm ($modeId == .canon) block msgPtr curM
            $simpFocTac:tactic
            iDestruct (hfoc) with [hmsg] as ⟨%pad, %hbp, hfld, hoth, hidx, hpad⟩
            iDestruct (maybeExactNestedByteVec_open ($modeId == .canon) block ($fldBase) ($fldAcc))
              with [hfld] as ⟨%cap, %bufPtr, %hp_v, hcap, hptr, hlen, hbody⟩
            rcases hp_v with ⟨hex_cap, hhdr24, hlen_cap, hcap63, hbnz, hal8, hbbnd⟩
            have ⟨hfld_le_cap, hpts_next, hpolys_next⟩ := $boundStep newBs hpts_cur hpolys_cur hlt_dv hlt_mb
            have hmf : PolynomialEncoder.mergeField curM $tagVal wt_f rest 97 = .ok ($updAcc, rest') :=
              $mfOkProof curM wt_f rest newBs rest' hmb
            have hcost_lin : $modeId = .linear → bytesCostP $modeId ($depsId).bytesPhys wt_f rest + growVecCostP $modeId ($depsId).growVecPhys ($fldAcc).length ≤ ($depsId).stepPhys * (cur.length - rest'.length) ∧
                bytesCostS $modeId ($depsId).bytesSlots wt_f rest + growVecCostS $modeId ($depsId).growVecSlots ($fldAcc).length ≤ ($depsId).stepSlots * (cur.length - rest'.length) := by
              intro hlin; subst hlin; have := Nat.mul_le_mul_left ($depsId).stepPhys (show 1 ≤ cur.length - rest'.length by omega)
              have := Nat.mul_le_mul_left ($depsId).stepSlots (show 1 ≤ cur.length - rest'.length by omega)
              dsimp only [bytesCostP, bytesCostS, growVecCostP, growVecCostS]; omega
            have hcost_can : $modeId = .canon → polyEncStepCanon () curM $tagVal wt_f rest = some ((),
                bytesCostP $modeId ($depsId).bytesPhys wt_f rest + growVecCostP $modeId ($depsId).growVecPhys ($fldAcc).length,
                bytesCostS $modeId ($depsId).bytesSlots wt_f rest + growVecCostS $modeId ($depsId).growVecSlots ($fldAcc).length) := by
              intro hcan; have h16 := hlen16_can hcan
              simp [polyEncStepCanon, h16, hmb, Except.toOption, bytesCostP, bytesCostS, growVecCostP, growVecCostS, hcan]
            iDestruct (ptsToU64_to_raw ($fldBase) (BitVec.ofNat 64 cap)) with [hcap] as hcap_r
            iDestruct (ptsToU64_to_raw_at ($off16Eq msgPtr) (BitVec.ofNat 64 ($fldAcc).length)) with [hlen] as hlen_r
            wp_steps; wp_branch hne_cap
            · have hlt_cap := nestedVec_ne_iff_lt hlen_cap (by simpa using hne_cap)
              simp only [show cap ≠ 0 by omega, ↓reduceIte]
              iDestruct hbody as ⟨hsl, hun, hblk⟩
              have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialEncoder_mergeField hgt hdk hmf
                (costP := bytesCostP $modeId ($depsId).bytesPhys wt_f rest + growVecCostP $modeId ($depsId).growVecPhys ($fldAcc).length)
                (costS := bytesCostS $modeId ($depsId).bytesSlots wt_f rest + growVecCostS $modeId ($depsId).growVecSlots ($fldAcc).length)
                (nextF := ()) (nextPhys := pa') (nextSlots := sa') hcost_lin hcost_can (by omega) (by omega) hloop_eq hb
              iDestruct (ptsToU64_to_raw_at ($off8Nat msgPtr) bufPtr) with [hptr] as hptr_r
              iDestruct (raw_to_ptsToU64 ($fldBase) (BitVec.ofNat 64 cap)) with [hcap_r] as hcap
              let R1 : SepProp := ctx ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
                MaybeExactNestedByteVecOwn ($modeId == .canon) block ($othBase) ($othAcc) ∗
                ptsToU32 (msgPtr + 0x30#64) .full curM.idx ∗ ptsTo (msgPtr + 0x34#64) .full pad ∗
                ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa'
              iApply ($pushName ($depsId) msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                (BitVec.ofNat 64 (rest0.length - len.toNat)) (by omega) cap bufPtr ($fldAcc) newBs
                hhdr24 hlt_cap hcap63 hbnz hal8 hbbnd (fun hm => by
                  have hm_eq : $modeId = .canon := by cases $modeId:term <;> simp at hm ⊢
                  obtain ⟨hcap_eq, _⟩ := hex_cap hm; subst hcap_eq; exact ⟨(polyCapAt_succ_of_lt (hlen16_can hm_eq) hlt_cap).symm, hlen16_can hm_eq⟩) R1 (by
                dsimp only [R1]
                iStart as [ha24' hfld' [#hctx ha48 hoth hidx hpad hcur' hd' hh']]
                have href := polyEncFlexOwn_refold $isPtsTerm ($modeId == .canon) block msgPtr curM newBs pad hbp
                $simpRefTac:tactic
                iDestruct (href) with [hfld' hoth hidx hpad] as hm'
                iApply (hih ($updAcc) rest' pa' sa' (by omega) (by omega) hpts_next hpolys_next hloop' hb'); iFrame))
              dsimp only [R1]; iFrame
            · have hcap_eq := nestedVec_eq_of_not_ne hcap63 hlen_cap (by simpa using hne_cap); subst hcap_eq
              have hbody_ent := nestedVecBody_eq_ent block bufPtr ($fldAcc)
              simp only [↓reduceIte] at hbody_ent ⊢
              iDestruct (hbody_ent) with [hbody] as hbody
              have hcan_grow : $modeId = .canon → ($fldAcc).length = 0 ∨ ($fldAcc).length = 4 ∨ ($fldAcc).length = 8 := by
                intro hm; obtain ⟨hce, _⟩ := hex_cap (by simp [hm]); exact (polyCapAt_eq_self_iff (hlen16_can hm)).mp hce
              iDestruct (raw_to_ptsToU64 ($fldBase) (BitVec.ofNat 64 ($fldAcc).length)) with [hcap_r] as hcap
              have hspec_gr := fnSpecAt_nestedByteVecGrowOne (($depsId).grow_vec_ok ($fldBase) bufPtr ($fldAcc) pa' sa' hfld_le_cap hgrow_min hcan_grow)
              rw [← pe_sym2 pl (peMcs ($depsId))] at hspec_gr
              iDestruct (hspec_gr) with [#hctx] as #hgrow_pm
              wp_steps
              wp_call (nestedByteVecGrowOneV2Spec heap block ($fldBase) bufPtr ($fldAcc) pa' sa'
                (growVecCostP $modeId ($depsId).growVecPhys ($fldAcc).length) (growVecCostS $modeId ($depsId).growVecSlots ($fldAcc).length) ($depsId).growVecStack)
              dsimp only [LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.nestedByteVecGrowOneV2Spec,
                AtomSep.ABI.V2.CallSpec.fn1_void, AtomSep.ABI.V2.CallSpec.a64,
                AtomSep.ABI.V2.CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
              iSplitL [hcap hptr hbody hh']
              · iSplit; · exact ⟨rfl, hhdr24, hbnz, hbbnd, by omega, by omega⟩
                · $fixGrowPtrTac:tactic; iFrame
              iIntros hpostGr; iClear hgrow_pm
              iDestruct hpostGr as ⟨%newPtr, %pa2, %sa2, %hpg, hcap, hptr, hsl, hun, hblk, hh2⟩
              rcases hpg with ⟨hlt_cap, hnew63, hnnz, hnal8, hnbnd, hpa2, hsa2⟩
              wp_steps; wp_jump
              have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialEncoder_mergeField hgt hdk hmf
                (costP := bytesCostP $modeId ($depsId).bytesPhys wt_f rest + growVecCostP $modeId ($depsId).growVecPhys ($fldAcc).length)
                (costS := bytesCostS $modeId ($depsId).bytesSlots wt_f rest + growVecCostS $modeId ($depsId).growVecSlots ($fldAcc).length)
                (nextF := ()) (nextPhys := pa2) (nextSlots := sa2) hcost_lin hcost_can (by omega) (by omega) hloop_eq hb
              try rw [BitVec.add_assoc msgPtr 24#64 8#64, show (24#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 (24 + 8) from rfl]
              iDestruct (ptsToU64_to_raw_at ($off8Nat msgPtr) newPtr) with [hptr] as hptr_r
              let R2 : SepProp := ctx ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
                MaybeExactNestedByteVecOwn ($modeId == .canon) block ($othBase) ($othAcc) ∗
                ptsToU32 (msgPtr + 0x30#64) .full curM.idx ∗ ptsTo (msgPtr + 0x34#64) .full pad ∗
                ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa2 sa2
              iApply ($pushName ($depsId) msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                (BitVec.ofNat 64 (rest0.length - len.toNat)) (by omega) (rawVecGrowOneCap ($fldAcc).length) newPtr ($fldAcc) newBs
                hhdr24 hlt_cap hnew63 hnnz hnal8 hnbnd (fun hm => by
                  have hm_eq : $modeId = .canon := by cases $modeId:term <;> simp at hm ⊢
                  exact ⟨polyCapAt_succ_of_eq (hcan_grow hm_eq), hlen16_can hm_eq⟩) R2 (by
                dsimp only [R2]
                iStart as [ha24' hfld' [#hctx ha48 hoth hidx hpad hcur' hd' hh2]]
                have href := polyEncFlexOwn_refold $isPtsTerm ($modeId == .canon) block msgPtr curM newBs pad hbp
                $simpRefTac:tactic
                iDestruct (href) with [hfld' hoth hidx hpad] as hm'
                iApply (hih ($updAcc) rest' pa2 sa2 (by omega) (by omega) hpts_next hpolys_next hloop' hb'); iFrame))
              dsimp only [R2]; iFrame
  )

def_pe_vec_arm wp_pe_polys_push wp_pe_polys_arm 0
def_pe_vec_arm wp_pe_pts_push wp_pe_pts_arm 1

private theorem wp_pe_loop (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 72 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (fuel : Nat) (curM : PolynomialEncoder) (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      cur.length ≤ fuel → cur.length ≤ rest0.length →
      curM.pts.length + cur.length ≤ deps.maxVecCap → curM.polys.length + cur.length ≤ deps.maxVecCap →
      mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
        mergeLoopBin PolynomialEncoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97 →
      LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots →
      (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr, .i64 1#64, .i64 24#64] := by
  intro fuel
  refine Nat.strongRecOn fuel fun fuel ih curM cur curPhys curSlots hfuel hcur_le hpts_cur hpolys_cur hloop_eq hb => ?_
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hstk := deps.baseCalleeStack_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  have hdv_b := fun (hgt : rest0.length - len.toNat < cur.length) => loopBudgetU_varint_le deps hgt hb
  have hchk_dv := pe_chk_dv pl (peMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide))
  iStart as [#hctx ha24 ha48 hmsg hcur hdata hh]
  pm_loop_key_cascade bufPtrPtr, slicePtr, dataPtr, bs, rest0, len, cur, (ab 0 + 24#64),
    [hctx ha48 hmsg hcur hdata hh],
    protoPrefixStep_polynomialEncoder_mergeField, hdv0, hr0_sub, hr0_le, hlen_le,
    hcur_lt64, hlim_lt64, hloop_eq, hb,
    (by
      have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega)
          (loopBudgetU_decode_varint_ok_or_lin ‹rest0.length - len.toNat < cur.length› hb)))
      rw [← pe_sym6 pl (peMcs deps)] at h; exact h),
    (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots deps.varintPhys deps.varintSlots deps.varintStack),
    (hdv_b ‹_›).1, (hdv_b ‹_›).2,
    flexToOwn := polyEncFlexOwn_to_own (mode == .canon) block msgPtr curM,
    okRet := (fun hmm hpa hsa => wp_pe_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited curM cur curPhys curSlots hmm hpa hsa),
    errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_pe_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin .lengthDelimited curM bp pa sa e hmm hpa hsa),
    errStore := (fun hlin k hk tbs ht e hmm hp hs hpa hsa => wp_pe_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin .lengthDelimited curM k hk tbs ht curPhys curSlots e hab0 hmm hp hs hpa hsa)
    => keyVal rest wt_f tag hgt hlt_dv hwt_lt hwt_tr8 hdk
  have hih_next := fun m' c' p' s' (hlt : c'.length < cur.length) hle hpt hpo =>
    ih c'.length (by omega) m' c' p' s' (Nat.le_refl _) hle hpt hpo
  wp_steps; wp_branch ht1
  · have ht1_eq : tag = 1#32 := pm_tag_eq (by simpa [tag] using ht1)
    iApply (wp_pe_u32_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
      hcur_le hpts_cur hpolys_cur hgt hlt_dv hwt_lt hwt_tr8 (by dsimp only [tag] at ht1_eq; rwa [← ht1_eq]) hloop_eq hb hih_next); iFrame
  · have ht1_ne : tag ≠ 1#32 := pm_tag_ne (by simpa [tag] using ht1)
    wp_steps; wp_branch ht2
    · have ht2_eq : tag = 2#32 := pm_tag_eq (by simpa [tag] using ht2)
      iApply (wp_pe_pts_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rest0 len hab0 hbs_max hgrow_min hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
        hcur_le hpts_cur hpolys_cur hgt hlt_dv hwt_lt hwt_tr8 (by dsimp only [tag] at ht2_eq; rwa [← ht2_eq]) hloop_eq hb hih_next); iFrame
    · have ht2_ne : tag ≠ 2#32 := pm_tag_ne (by simpa [tag] using ht2)
      wp_steps; wp_branch ht3
      · have ht3_ne : tag ≠ 3#32 := pm_tag_ne (by simpa [tag] using ht3)
        have hlin := loopU_step_not_canon hgt hdk (by simp [polyEncStepCanon, tag, ht1_ne, ht2_ne, ht3_ne]) hb
        subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
        have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
        have hchk_sk := pe_chk_skip pl (peMcs deps) deps.skipStack (by
          dsimp only [peMcs, spqrMergePolyEncHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
        have hspec_sk := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
          (sub_skip_field_u_ok deps rfl wt_f tag 97 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)))
        rw [← pe_sym4 pl (peMcs deps)] at hspec_sk
        have ht1_ne' : keyVal.truncate 32 >>> 3 ≠ 1#32 := ht1_ne
        have ht2_ne' : keyVal.truncate 32 >>> 3 ≠ 2#32 := ht2_ne
        have ht3_ne' : keyVal.truncate 32 >>> 3 ≠ 3#32 := ht3_ne
        pm_skip_arm_eq hctx, hspec_sk,
          (subSkipFieldV2Spec heap block wt_f tag 97 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.skipPhys deps.skipSlots deps.skipStack),
          [hmsg hcur hdata hh], ⟨hwt_tr8.symm, pm_tag_trunc32_zext64 tag, rfl, rfl, by omega, by omega, by omega⟩,
          (), curM,
          protoPrefixStep_polynomialEncoder_mergeField, hdv0, hlen_le, hgt, hdk, hloop_eq, hb,
          flexToOwn := polyEncFlexOwn_to_own false block msgPtr curM,
          stepErr := (fun esk hsk => by dsimp only [tag] at hsk; simp only [PolynomialEncoder.mergeField, beq_eq_false_iff_ne.mpr ht1_ne', beq_eq_false_iff_ne.mpr ht2_ne', beq_eq_false_iff_ne.mpr ht3_ne', Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk]; rfl),
          stepOk := (fun rest' hsk => by dsimp only [tag] at hsk; simp only [PolynomialEncoder.mergeField, beq_eq_false_iff_ne.mpr ht1_ne', beq_eq_false_iff_ne.mpr ht2_ne', beq_eq_false_iff_ne.mpr ht3_ne', Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk]),
          errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_pe_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin .lengthDelimited curM bp pa sa e hmm hpa hsa)
          => rest' hlt_sk hloop' hb'
        iApply (hih_next curM rest' curPhys curSlots (by omega) (by omega) (by omega) (by omega) hloop' hb'); iFrame
      · have ht3_eq : tag = 3#32 := pm_tag_eq (by simpa [tag] using ht3)
        iApply (wp_pe_polys_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          rest0 len hab0 hbs_max hgrow_min hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
          hcur_le hpts_cur hpolys_cur hgt hlt_dv hwt_lt hwt_tr8 (by dsimp only [tag] at ht3_eq; rwa [← ht3_eq]) hloop_eq hb hih_next); iFrame

/-- Unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<PolynomialEncoder>`
(`depth = 98`, `maxStack = 1`) over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
public theorem merge_polynomial_encoder_unified_atom_ok (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hpts_max : msg.pts.length + bs.length ≤ deps.maxVecCap)
    (hpolys_max : msg.polys.length + bs.length ≤ deps.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcan : mode = .canon →
      (mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt () msg bs 98).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergePolyEncoderAtom.id) ctx
      (prostMessageMergeUnifiedSpec (fun b p _ d => PolyEncFlexOwn (mode == .canon) b p d)
        PolynomialEncoderPBOwn PolynomialEncoder.mergeField
        heap block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98)
        (msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98)
        (deps.stackNeedU 0 5424)) := by
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hstk := deps.baseCalleeStack_bounds
  have hframe : spqrMergePolyEncHints.layout.frameSize < deps.stackNeedU 0 5424 := by
    cases mode <;> dsimp only [spqrMergePolyEncHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed] <;> omega
  refine liftFn_prostMerge_abiCallOk mergePolyEncoderAtom spqrMergePolyEncMachCFG spqrMergePolyEncHints
    spqrMergePolyEncIR polyEncoderCallOffs 72 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hcode := hcode) (hven_no := hven) (hdec := spqrMergePolyEnc_decompiled) (hframe := hframe)
    (hchkShape := pe_chkShape) (hbody := ?_)
  intro ab wtVal tailPost hab0 hwt_tr _hdep hbs_lt62 hphys hslots
  have hchk_dv := pe_chk_dv pl (peMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide))
  iStart as [#hctx ha72 hmsg hbuf hdata hh]
  iDestruct (Entails.of_eq (uninit_split_72 (ab 0))) with [ha72] as [ha24 ha48]
  pm_entry_styleB PolynomialEncoder.mergeField, msg, 98, 97,
    bufPtrPtr, slicePtr, dataPtr, bs, wt, wtVal, hwt_tr, (ab 0 + 24#64),
    [hctx ha48 hmsg hbuf hdata hh],
    protoPrefixStep_polynomialEncoder_mergeField, hcan, hphys, hslots,
    deps,
    (by
      have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan)))
      rw [← pe_sym6 pl (peMcs deps)] at h; exact h),
    (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail deps.varintPhys deps.varintSlots deps.varintStack),
    flexToOwn := polyEncFlexOwn_to_own false block msgPtr msg,
    errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_pe_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin .lengthDelimited msg bp pa sa e hmm hpa hsa),
    errStore := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa => wp_pe_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa),
    errFrom := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa => wp_pe_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa)
    => len rest0 hdv0 hlt0 hr0_sub hr0_lt64 hlen_le hb0 hcur
  wp_steps; wp_jump
  iApply (wp_pe_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
    rest0 len hab0 hbs_max hgrow_min hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
    rest0.length msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) rfl hb0); iFrame

end PolynomialEncoderV2

/-- Verified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<PolynomialEncoder>`
(`depth = 98`, `maxStack = 1`). -/
public theorem merge_polynomial_encoder_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : PolynomialEncoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hpts_max : msg.pts.length + bs.length ≤ deps.maxVecCap)
    (hpolys_max : msg.polys.length + bs.length ≤ deps.maxVecCap)
    (hgrow_min : 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergePolyEncoderAtom.id) ctx
      (prostMessageMergeSpec PolynomialEncoderPBOwn PolynomialEncoder.mergeField
        m.Heap m.Block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed PolynomialEncoder.mergeField deps.stepPhys deps.errPhys 1 wt msg bs 98)
        (mergeSlotsNeed PolynomialEncoder.mergeField deps.stepSlots deps.errSlots 1 wt msg bs 98)
        (deps.levelStackNeed 0)) :=
  merge_polynomial_encoder_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr
    dataPtr dq msg bs physAvail slotsAvail wt hbs_max hpts_max hpolys_max
    (fun _ => hgrow_min) (fun h => nomatch h) hcode hven

end LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc
