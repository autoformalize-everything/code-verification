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
import GeneratedLean.VDec.SpqrMergePolyDecDecomp

/-!
# SPQR v1.6.0 `PolynomialDecoder` `prost::encoding::message::merge` Proof (`ProtoMergePolyDec`)

ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2`) verification of `mergePolyDecoderAtom`
(`depth = 98`, `maxStack = 1`, `alloca 0:72` = 24B local `Vec<u8>` + 48B `DecodeErrorKind`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append length_leBytes64
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr decodeVarint decodeKey checkWireType skipField
  mergeUint32 mergeBool mergeBytes mergeRepeatedBytes mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin protoPrefixStep_polynomialDecoder_mergeField
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  extRustDeallocSym extProstDecodeErrorFromSym extProstDecodeErrorPushSym extGrowOneVecU8Sym
  SpqrByteVecOwn SpqrByteVecSliceOwn
)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialDecoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergePolyDecoderAtom decodeVarintAtom skipFieldAtom bytesMergeAtom
  decodeVarint_suffix mergeBytes_suffix ProstSubCursorOwn prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers SpqrProtoCodecDeps)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (
  mergeBool_ne mergeBool_err mergeBool_ok mergeRepeatedBytes_ne mergeRepeatedBytes_err mergeRepeatedBytes_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (
  nestedVec_ne_iff_lt nestedVec_eq_of_not_ne elem_slot_bound polyDec_pts_bound_step
  mergeMessage_count_le uninit_24_split_8_8_8 sc24_empty_unpack sc24_hdr_to_uninit
  sc24_unpack_q_u64 sc24_q_u64_to_uninit madd_len24 add_len1 nestedVecBody_eq_ent
  uninit_push_slot_split_madd
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU LoopBudgetU
  loopBudgetU_has_step_lin loopBudgetU_decode_varint_ok_or_lin
  loopU_err_of_field loopU_step_not_canon loopU_step_canon_info loopU_ok_of_field
  polyCapAt_succ_of_lt polyCapAt_succ_of_eq polyCapAt_eq_self_iff
  MaybeExactNestedByteVecOwn maybeZeroCapByteVec_of_words PolyDecFlexOwn polyDecFlexOwn_to_own
  prostMessageMergeUnifiedSpec bytesCostP bytesCostS growVecCostP growVecCostS
  SpqrProtoCodecDepsU err_from_uninit_u_ok err_push_wrap_u_ok
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_bytes_merge_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  spqrProtoCodecDepsToU stackNeedU_varint_le stackNeedU_bytes_le stackNeedU_growVec_le
  loopBudgetU_varint_le entry_dv_ok_or_lin
  maybeExactNestedByteVec_open maybeExactNestedByteVec_push
  polyDecStepCanon
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  bv64_add24_8 bv64_add24_9 checkCall_ofFn_c fnSpecAt_atom_add_zero
  fnSpecAt_errFromUninit fnSpecAt_errPushWrap fnSpecAt_freeBlockNoRefund fnSpecAt_nestedByteVecGrowOne
  fnSpecAt_subBytesMerge fnSpecAt_subDecodeVarint fnSpecAt_subSkipField forget_subCursor_v2
  freeBlockNoRefundV2Spec liftFn_prostMerge_abiCallOk nestedByteVecGrowOneV2Spec pmPost
  pm_and7_eq_wt_u64 pm_errKind_tail_ok pm_err_ptr_ne_zero pm_join2_b8 pm_ret_err pm_ret_ok
  pm_tag_eq pm_tag_gt_false pm_tag_gt_true pm_tag_lt29 pm_tag_ne pm_tag_trunc32_zext64
  pm_wt_eq0 pm_wt_ne0 prostErrFromUninitV2Spec prostErrPushWrapV2Spec ptsToU32_to_raw
  ptsToU64_to_raw raw_to_ptsToU32 raw_to_ptsToU64 subBytesMergeV2Spec subDecodeVarintV2Spec
  subPState_z_eq_beq subSkipFieldV2Spec uninit_48_for_err10 uninit_split_72 uninit_split_8 uninit_split_at)
open GeneratedLean.VDec.SpqrMergePolyDecDecomp (
  spqrMergePolyDecHints spqrMergePolyDecIR spqrMergePolyDecMachCFG spqrMergePolyDec_decompiled)

@[expose] public def polyDecoderCallOffs : List Nat :=
  [0x34, 0x74, 0xb4, 0xf8, 0x128, 0x148, 0x160, 0x190, 0x1ac, 0x268, 0x2ac, 0x2f0, 0x338, 0x358, 0x380]

/-! ## 1. Pure `mergeMessage` `pts` Length-Bound Preservation -/

private theorem polyDec_mergeField_pts_step (m : PolynomialDecoder) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat)
    (m' : PolynomialDecoder) (rest' : List (BitVec 8))
    (hok : PolynomialDecoder.mergeField m tag wt rest d = .ok (m', rest')) :
    m'.pts.length + rest'.length ≤ m.pts.length + rest.length + 1 := by
  have hle := (protoPrefixStep_polynomialDecoder_mergeField m tag wt d).length_le hok
  unfold PolynomialDecoder.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeUint32 wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      rcases hm : mergeUint32 wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; dsimp only; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : tag == 3#32
      · simp only [h3, ↓reduceIte] at hok; unfold mergeRepeatedBytes at hok
        rcases hm : mergeBytes wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; have ⟨hlt, _⟩ := mergeBytes_suffix hm
        dsimp only; rw [List.length_append, List.length_singleton]; omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases h4 : tag == 4#32
        · simp only [h4, ↓reduceIte] at hok
          rcases hm : mergeBool wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
          rcases hok with ⟨rfl, rfl⟩; dsimp only; omega
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hok
          rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
          rcases hok with ⟨rfl, rfl⟩; omega

public theorem polyDec_mergeMessage_pts_le {wt : WireType} {m m' : PolynomialDecoder}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage PolynomialDecoder.mergeField wt m bs d = .ok (m', rest')) :
    m'.pts.length + rest'.length ≤ m.pts.length + bs.length :=
  mergeMessage_count_le protoPrefixStep_polynomialDecoder_mergeField polyDec_mergeField_pts_step hok

/-! ## 2. ProofLib V2 Infrastructure & Scratch Helpers -/

private abbrev pdCfg (pl : LinkPlacement) (mcs : Nat) : CallCfg :=
  CallCfg.ofFn pl spqrMergePolyDecMachCFG spqrMergePolyDecHints mcs .sysv

private theorem pd_chkShape :
    VDec.V2.checkFnCallSpecShape spqrMergePolyDecMachCFG spqrMergePolyDecHints spqrMergePolyDecIR
      (CallSig.c 3 1 0 .sysv).argLocs (CallSig.c 3 1 0 .sysv).retLocs = true := by
  dsimp only [CallSig.c]; decide

private theorem pd_sym0 (pl : LinkPlacement) (mcs : Nat) :
    (pdCfg pl mcs).symAddr 0 = pl.symAddr extRustDeallocSym := rfl
private theorem pd_sym1 (pl : LinkPlacement) (mcs : Nat) :
    (pdCfg pl mcs).symAddr 1 = pl.symAddr extProstDecodeErrorPushSym := rfl
private theorem pd_sym2 (pl : LinkPlacement) (mcs : Nat) :
    (pdCfg pl mcs).symAddr 2 = pl.symAddr extGrowOneVecU8Sym := rfl
private theorem pd_sym3 (pl : LinkPlacement) (mcs : Nat) :
    (pdCfg pl mcs).symAddr 3 = pl.symAddr extProstDecodeErrorFromSym := rfl
private theorem pd_sym4 (pl : LinkPlacement) (mcs : Nat) :
    (pdCfg pl mcs).symAddr 4 = pl.atomAddr skipFieldAtom.id + 0#64 := rfl
private theorem pd_sym5 (pl : LinkPlacement) (mcs : Nat) :
    (pdCfg pl mcs).symAddr 5 = pl.atomAddr bytesMergeAtom.id + 0#64 := rfl
private theorem pd_sym6 (pl : LinkPlacement) (mcs : Nat) :
    (pdCfg pl mcs).symAddr 6 = pl.atomAddr decodeVarintAtom.id + 0#64 := rfl

private theorem pd_chk_free (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (pdCfg pl mcs).checkCall (some 0) 3 0 (CallSig.c 3 0 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyDecMachCFG spqrMergePolyDecHints mcs 0 3 0 sn (hstk := h)
private theorem pd_chk_push (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (pdCfg pl mcs).checkCall (some 1) 5 0 (CallSig.c 5 0 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyDecMachCFG spqrMergePolyDecHints mcs 1 5 0 sn (hstk := h)
private theorem pd_chk_grow (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (pdCfg pl mcs).checkCall (some 2) 1 0 (CallSig.c 1 0 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyDecMachCFG spqrMergePolyDecHints mcs 2 1 0 sn (hstk := h)
private theorem pd_chk_from (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (pdCfg pl mcs).checkCall (some 3) 1 1 (CallSig.c 1 1 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyDecMachCFG spqrMergePolyDecHints mcs 3 1 1 sn (hstk := h)
private theorem pd_chk_skip (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (pdCfg pl mcs).checkCall (some 4) 4 1 (CallSig.c 4 1 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyDecMachCFG spqrMergePolyDecHints mcs 4 4 1 sn (hstk := h)
private theorem pd_chk_bytes (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (pdCfg pl mcs).checkCall (some 5) 3 1 (CallSig.c 3 1 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyDecMachCFG spqrMergePolyDecHints mcs 5 3 1 sn (hstk := h)
private theorem pd_chk_dv (pl : LinkPlacement) (mcs sn : Nat) (h : sn ≤ mcs) :
    (pdCfg pl mcs).checkCall (some 6) 1 2 (CallSig.c 1 2 sn .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergePolyDecMachCFG spqrMergePolyDecHints mcs 6 1 2 sn (hstk := h)

private theorem raw_to_ptsToU64_add1 (p : BitVec 64) (len : Nat) :
    ptsTo p .full (leBytes64 (BitVec.ofNat 64 len + 1#64)) ⊢ ptsToU64 p .full (BitVec.ofNat 64 (len + 1)) := by
  rw [add_len1]; exact raw_to_ptsToU64 p _

private theorem csinc32_eq_bool (v : BitVec 64) :
    (if ConditionHolds .EQ (AtomSep.subPState v 0#64) = true then 0#32 else 0#32 + 1#32).truncate 8 =
      (if (v != 0#64) = true then 1#8 else 0#8) := by
  simp only [ConditionHolds, subPState_z_eq_beq]
  cases hv : (v == 0#64) <;> simp [bne, hv]

private theorem ptsToU8_to_raw (p : BitVec 64) (b : BitVec 8) :
    ptsToU8 p .full b ⊢ ptsTo p .full [b] := Entails.rfl

private theorem raw_to_ptsToU8 (p : BitVec 64) (b : BitVec 8) :
    ptsTo p .full [b] ⊢ ptsToU8 p .full b := Entails.rfl

private theorem polyDecFlexOwn_unpack (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : PolynomialDecoder) :
    PolyDecFlexOwn exact block p m ⊢
      ∃ₛ pad : List (BitVec 8), ⌜p.toNat + 40 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
        MaybeExactNestedByteVecOwn exact block p m.pts ∗
        ptsToU32 (p + 0x18#64) .full m.ptsNeeded ∗
        ptsToU32 (p + 0x1c#64) .full m.polys ∗
        ptsToU8 (p + 0x20#64) .full (if m.isComplete then 1#8 else 0#8) ∗
        ptsTo (p + 0x21#64) .full pad := Entails.rfl

section PolynomialDecoderV2

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : PolynomialDecoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
  (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}

private abbrev pdMcs : Nat := deps.stackNeedU 0 5424 - spqrMergePolyDecHints.layout.frameSize

private abbrev PdWp (wt : WireType) (bid : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (pdCfg pl (pdMcs deps)) spqrMergePolyDecIR ab
    (pmPost PolynomialDecoderPBOwn PolynomialDecoder.mergeField heap block wt 98 1
      msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98)
      (msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98) ab 72)
    bid args tailPost

private theorem wp_pd_ok (wt : WireType) (mOk : PolynomialDecoder) (rem : List (BitVec 8))
    (pa sa : Nat) (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .ok (mOk, rem))
    (hpa : physAvail - msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa)
    (hsa : slotsAvail - msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗ PolynomialDecoderPBOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 42 [] := by
  iStart as [#hctx ha24 ha48 hm hbuf hd hh]
  wp_steps; wp_jump; wp_steps; wp_ret
  iApply (pm_ret_ok hmm hpa hsa); rw [uninit_split_72 (ab 0)]; iFrame

private theorem wp_pd_7 (_hlin : mode = .linear) (wt : WireType) (mErr : PolynomialDecoder)
    (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hpa : physAvail - msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa)
    (hsa : slotsAvail - msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗ PolynomialDecoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa) ⊢
    PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 7 [.i64 boxPtr] := by
  iStart as [#hctx ha24 ha48 hm hb hs hd herr hh]
  wp_steps; wp_ret; iApply (pm_ret_err mErr hmm hpa hsa); rw [uninit_split_72 (ab 0)]; iFrame

private theorem wp_pd_6 (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialDecoder)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 72 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa - deps.errSlots) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗
      ptsTo (ab 0 + 24#64) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
      ptsTo (ab 0 + 32#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (24 + (8 + tailBs.length))) (40 - tailBs.length) ∗
      PolynomialDecoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 6 [] := by
  subst hlin
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hstk := deps.baseCalleeStack_bounds
  have hchk := pd_chk_from pl (pdMcs deps) (32 + deps.allocStack) (by
    dsimp only [pdMcs, spqrMergePolyDecHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  have hab24 : (ab 0 + 24#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
  have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0 + 24#64) init 0 pa sa)
  rw [← pd_sym3 pl (pdMcs deps)] at hspec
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
  iApply (wp_pd_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
    rfl wt mErr retFrom (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm (by omega) (by omega)); iFrame

private theorem wp_pd_4 (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialDecoder)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 72 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa - deps.errSlots) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsTo (ab 0 + 32#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (24 + (8 + tailBs.length))) (40 - tailBs.length) ∗
      PolynomialDecoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 4 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  iStart as [#hctx ha24 ha8 htail hrem hm hb hs hd hh]
  wp_steps; wp_jump
  iApply (wp_pd_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
    hlin wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame

private theorem wp_pd_57 (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialDecoder)
    (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ sa - prostErrStepSlots) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsTo (ab 0 + 24#64) .full (leBytes64 boxPtr) ∗
      ptsToUninit (ab 0 + 32#64) 40 ∗ PolynomialDecoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 57 [.i64 msgStr, .i64 msgLen, .i64 fldStr, .i64 fldLen] := by
  subst hlin
  have hstk := deps.baseCalleeStack_bounds
  have hchk := pd_chk_push pl (pdMcs deps) (176 + Nat.max deps.allocStack deps.reallocStack) (by
    dsimp only [pdMcs, spqrMergePolyDecHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
  have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps rfl (ab 0 + 24#64) boxPtr entry 0 pa sa)
  rw [← pd_sym1 pl (pdMcs deps)] at hspec
  iStart as [#hctx ha24 hbox ha40 hm hb hs hd herr hh]
  pm_do_errPush hctx, hspec,
    (prostErrPushWrapV2Spec heap block (ab 0 + 24#64) boxPtr entry 0 pa sa deps.allocStack deps.reallocStack),
    (ab 0 + 24#64), boxPtr, [hbox ha40 herr hh], ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_s, hs_s⟩ => pa' sa' hpe ha48 herr' hh'
  wp_jump; wp_steps; wp_ret
  iApply (pm_ret_err (pa := pa') (sa := sa') mErr hmm (by omega) (by omega))
  rw [uninit_split_72 (ab 0)]; iFrame

local macro "def_pd_varint_arm" name:ident kindNum:num : command => do
  let k := kindNum.getNat
  let tagVal ← match k with | 0 => `(term| 1#32) | 1 => `(term| 2#32) | _ => `(term| 4#32)
  let bidLit := Lean.Syntax.mkNumLit (match k with | 0 => "29" | 1 => "17" | _ => "23")
  let updFn ← match k with
    | 0 => `(term| fun (m : PolynomialDecoder) (v : BitVec 64) => { m with ptsNeeded := v.truncate 32 })
    | 1 => `(term| fun (m : PolynomialDecoder) (v : BitVec 64) => { m with polys := v.truncate 32 })
    | _ => `(term| fun (m : PolynomialDecoder) (v : BitVec 64) => { m with isComplete := v != 0#64 })
  let isBool ← if k == 2 then `(term| true) else `(term| false)
  let isPtsN ← if k == 0 then `(term| true) else `(term| false)
  let depsId := Lean.mkIdent `deps
  let modeId := Lean.mkIdent `mode
  let rwBoolTac ← if k == 2 then `(tactic| rw [csinc32_eq_bool]) else `(tactic| skip)
  let mfNeProof ← if k == 2 then
    `(term| fun curM wt_f rest (hne : wt_f ≠ .varint) =>
      show PolynomialDecoder.mergeField curM 4#32 wt_f rest 97 = .error (.unexpectedWireType .varint wt_f) by
        simp [PolynomialDecoder.mergeField, mergeBool_ne _ hne, Bind.bind, Except.bind])
  else
    `(term| fun curM wt_f rest (hne : wt_f ≠ .varint) =>
      show PolynomialDecoder.mergeField curM $tagVal wt_f rest 97 = .error (.unexpectedWireType .varint wt_f) by
        simp [PolynomialDecoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, Ne.symm hne])
  let mfErrProof ← if k == 2 then
    `(term| fun curM rest edv (hdv : decodeVarint rest = .error edv) =>
      show PolynomialDecoder.mergeField curM 4#32 .varint rest 97 = .error edv by
        simp [PolynomialDecoder.mergeField, mergeBool_err hdv, Bind.bind, Except.bind])
  else
    `(term| fun curM rest edv (hdv : decodeVarint rest = .error edv) =>
      show PolynomialDecoder.mergeField curM $tagVal .varint rest 97 = .error edv by
        simp [PolynomialDecoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv])
  let mfOkProof ← if k == 2 then
    `(term| fun curM rest v rest' (hdv : decodeVarint rest = .ok (v, rest')) =>
      show PolynomialDecoder.mergeField curM 4#32 .varint rest 97 = .ok ($updFn curM v, rest') by
        simp [PolynomialDecoder.mergeField, mergeBool_ok hdv, Bind.bind, Except.bind])
  else
    `(term| fun curM rest v rest' (hdv : decodeVarint rest = .ok (v, rest')) =>
      show PolynomialDecoder.mergeField curM $tagVal .varint rest 97 = .ok ($updFn curM v, rest') by
        simp [PolynomialDecoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv])
  `(
    private theorem $name (rest0 : List (BitVec 8)) (len : BitVec 64)
        (hab0 : (ab 0).toNat + 72 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length)
        (hlen_le : len.toNat ≤ rest0.length) (curM : PolynomialDecoder)
        (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
        (hwt_lt : (keyVal &&& 7#64).toNat < 6)
        (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk : decodeKey cur = .ok (($tagVal, wt_f), rest))
        (hloop_eq : mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
          mergeLoopBin PolynomialDecoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
        (hb : LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
        (hih : ∀ (m' : PolynomialDecoder) (c' : List (BitVec 8)) (p' s' : Nat),
          c'.length < cur.length → c'.length ≤ rest0.length → m'.pts.length + c'.length ≤ deps.maxVecCap →
          mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
            mergeLoopBin PolynomialDecoder.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 97 →
          LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () m' c' (rest0.length - len.toNat) 97 p' s' →
          (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
            PolyDecFlexOwn (mode == .canon) block msgPtr m' ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
          PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
            .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 1#64, .i64 msgPtr, .i64 24#64]) :
        (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
          PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
          .lengthDelimited $bidLit
          [.i64 (keyVal &&& 7#64), .i64 bufPtrPtr, .i64 msgPtr, .i64 slicePtr,
            .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 24#64] := by
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
      have hmax_lt := deps.h_maxWireLen_lt; have hstk := deps.baseCalleeStack_bounds
      have hchk_dv := pd_chk_dv pl (pdMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide))
      have hab24 : (ab 0 + 24#64).toNat + 48 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (24#64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      iStart as [#hctx ha24 ha48 hmsg hcur hdata hh]
      wp_steps; wp_branch hwt_nz
      · have hwt_ne0 := pm_wt_ne0 hwt_lt hwt_tr8 (by simpa using hwt_nz)
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField
          hdv0 hlen_le hgt hdk ($mfNeProof curM wt_f rest hwt_ne0) hloop_eq hb
        subst hlin
        have hchk_from := pd_chk_from pl (pdMcs ($depsId)) (32 + ($depsId).allocStack) (by
          dsimp only [pdMcs, spqrMergePolyDecHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
        iDestruct (polyDecFlexOwn_to_own false block msgPtr curM) with [hmsg] as hm_own
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err10 (ab 0 + 24#64))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
        let init := leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 0#8]
        have hspec_f := fnSpecAt_errFromUninit (err_from_uninit_u_ok ($depsId) rfl (ab 0 + 24#64) init 0 curPhys curSlots)
        rw [← pd_sym3 pl (pdMcs ($depsId))] at hspec_f
        pm_norm_err_addrs; wp_steps
        have hjoin := pm_join2_b8 (ab 0 + 24#64) ((keyVal &&& 7#64).truncate 8) 0#8
        rw [bv64_add24_8, bv64_add24_9] at hjoin
        iDestruct (hjoin) with [ha1a ha1b] as htail2
        have hkt := pm_errKind_tail_ok 6 (by decide) [(keyVal &&& 7#64).truncate 8, 0#8] (by simp)
        pm_do_errFrom hctx, hspec_f,
          (prostErrFromUninitV2Spec heap block (ab 0 + 24#64) init 0 curPhys curSlots ($depsId).allocStack),
          (ab 0 + 24#64), 0x8000000000000006#64, [(keyVal &&& 7#64).truncate 8, 0#8], (by simp),
          [ha8 htail2 ha38 hh],
          ⟨rfl, hab24, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
        wp_jump
        iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 24#64) 48 (by decide) (by decide))) with [ha48'] as [ha8' ha40']
        wp_steps; wp_jump
        iApply (wp_pd_57 ($depsId) msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          rfl .lengthDelimited curM retF _ _ _ _ (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots) e hmm (by omega) (by omega) (by omega) (by omega)); pm_norm_err_addrs; iFrame
      · have hwt0 := pm_wt_eq0 hwt_lt hwt_tr8 (by simpa using hwt_nz); subst hwt0
        have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le ($depsId) hgt hb
        have hdv_can : $modeId = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
          cases $modeId:term with
          | linear => exact Or.inl rfl
          | canon =>
            obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk hb
            rcases hdv : decodeVarint rest with _ | ⟨v, r⟩
            · rw [$mfErrProof curM rest _ hdv] at hmf_ok; cases hmf_ok
            · exact Or.inr ⟨v, r, rfl⟩
        have hspec_dv := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
          (sub_decode_varint_u_ok ($depsId) bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) hdv_can))
        rw [← pd_sym6 pl (pdMcs ($depsId))] at hspec_dv
        pm_call_dv hctx, hspec_dv,
          (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots ($depsId).varintPhys ($depsId).varintSlots ($depsId).varintStack),
          [hcur hdata hh], ⟨rfl, hdv_p, hdv_s⟩ => ret0 ret1 hpostDv
        rcases hdv_v : decodeVarint rest with edv | ⟨v, rest'⟩
        · dsimp only; iDestruct hpostDv as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
          rcases hpe with ⟨hret_dv, hpa_dv, hsa_dv⟩
          iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := ret1) (k := 0)) with [herr] as [%hne0 herr]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField
            hdv0 hlen_le hgt hdk ($mfErrProof curM rest edv hdv_v) hloop_eq hb
          subst hlin; wp_steps; wp_branch hbz
          · exfalso; simp [hret_dv] at hbz
          · wp_steps; wp_branch hnz
            · iDestruct (polyDecFlexOwn_to_own false block msgPtr curM) with [hmsg] as hm_own
              iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 24#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
              wp_steps; wp_jump
              iApply (wp_pd_57 ($depsId) msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                rfl .lengthDelimited curM ret1 _ _ _ _ pa' sa' e hmm (by omega) (by omega) (by omega) (by omega)); pm_norm_err_addrs; iFrame
            · exfalso; exact hne0 (by simpa using hnz)
        · dsimp only; iDestruct hpostDv as ⟨%hpok, hcur', hd', hh'⟩
          have ⟨hlt_v, _⟩ := decodeVarint_suffix hdv_v
          wp_steps; wp_branch hbz
          · rw [hpok.2]
            have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialDecoder_mergeField hgt hdk
              (nextM := $updFn curM v) ($mfOkProof curM rest v rest' hdv_v)
              (costP := 0) (costS := 0) (nextF := ())
              (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun hcan => by simp [polyDecStepCanon])
              (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
            iDestruct (polyDecFlexOwn_unpack ($modeId == .canon) block msgPtr curM) with [hmsg] as ⟨%pad, %hbp, hpts, hpn, hpo, hic, hpad⟩
            iDestruct (ptsToU32_to_raw (msgPtr + 0x18#64) curM.ptsNeeded) with [hpn] as hpn
            iDestruct (ptsToU32_to_raw (msgPtr + 0x1c#64) curM.polys) with [hpo] as hpo
            iDestruct (ptsToU8_to_raw (msgPtr + 0x20#64) (if curM.isComplete then 1#8 else 0#8)) with [hic] as hic
            wp_steps; wp_jump
            $rwBoolTac:tactic
            iDestruct (raw_to_ptsToU32 (msgPtr + 0x18#64) (if $isPtsN then v.truncate 32 else curM.ptsNeeded)) with [hpn] as hpn
            iDestruct (raw_to_ptsToU32 (msgPtr + 0x1c#64) (if !$isPtsN && !$isBool then v.truncate 32 else curM.polys)) with [hpo] as hpo
            iDestruct (raw_to_ptsToU8 (msgPtr + 0x20#64) (if $isBool then (if (v != 0#64) = true then 1#8 else 0#8) else (if curM.isComplete then 1#8 else 0#8))) with [hic] as hic
            iApply (hih ($updFn curM v) rest' curPhys curSlots (by omega) (by omega) (by dsimp only; omega) hloop' hb')
            iFrame; unfold PolyDecFlexOwn; iExists pad; iSplit; · exact hbp
            · dsimp only [pbToProtoPolyDecoder, ite_true, ite_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false]; iFrame
          · exfalso; simp [hpok.1] at hbz
  )

def_pd_varint_arm wp_pd_ptsNeeded_arm 0
def_pd_varint_arm wp_pd_polys_arm 1
def_pd_varint_arm wp_pd_bool_arm 2

private theorem wp_pd_dealloc_err (hlin : mode = .linear)
    (curM : PolynomialDecoder) (errPtr : BitVec 64) (pa' sa' : Nat) (e : DecodeErr)
    (hmm : mergeMessage PolynomialDecoder.mergeField .lengthDelimited msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa') (hs_s : prostErrStepSlots ≤ sa')
    (hpa_ge : physAvail - msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 .lengthDelimited () msg bs 98 ≤ pa' - prostErrStepPhys)
    (hsa_ge : slotsAvail - msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 .lengthDelimited () msg bs 98 ≤ sa' - prostErrStepSlots) :
    (ctx ∗ SpqrByteVecOwn block (ab 0) .full [] ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
      PolynomialDecoderPBOwn block msgPtr .full curM ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block errPtr 0 ∗ heap pa' sa') ⊢
    PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      .lengthDelimited 54 [.i64 errPtr] := by
  subst hlin
  have hstk := deps.baseCalleeStack_bounds
  have hchk_fr := pd_chk_free pl (pdMcs deps) deps.freeStack (by
    dsimp only [pdMcs, spqrMergePolyDecHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  iStart as [#hctx hsc' ha48 hm_own hb' hs' hd' herr hh']
  iDestruct (sc24_empty_unpack block (ab 0)) with [hsc'] as ⟨%cap, %scPtr, %hsc_p, hcap, hptr, hlen, hbody⟩
  rcases hsc_p with ⟨hab24', hcap63, hsc_nz⟩
  iDestruct (ptsToU64_to_raw (ab 0) (BitVec.ofNat 64 cap)) with [hcap] as hcap_r
  wp_steps; wp_branch hcz
  · have hcap0 : cap = 0 := by
      have hto := congrArg BitVec.toNat (show BitVec.ofNat 64 cap = 0#64 by simpa using hcz)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; exact hto
    subst hcap0; simp only [↓reduceIte]
    iDestruct (raw_to_ptsToU64 (ab 0) 0#64) with [hcap_r] as hcap
    iMod (sc24_hdr_to_uninit (ab 0) 0#64 scPtr 0#64 hab24') with [hcap hptr hlen] as ha24'
    iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 24#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
    wp_steps; wp_jump
    iApply (wp_pd_57 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      rfl .lengthDelimited curM errPtr _ _ _ _ pa' sa' e hmm hp_s hs_s hpa_ge hsa_ge); pm_norm_err_addrs; iFrame
  · have hcap_ne : cap ≠ 0 := by intro h0; subst h0; simp at hcz
    simp only [hcap_ne, ↓reduceIte]
    iDestruct hbody as ⟨hbu, hblk⟩
    iDestruct (ptsToU64_to_raw (ab 0 + 8#64) scPtr) with [hptr] as hptr_r
    have hspec_fr := fnSpecAt_freeBlockNoRefund (deps.dealloc_ok rfl scPtr cap pa' sa')
    rw [← pd_sym0 pl (pdMcs deps)] at hspec_fr
    pm_call_free hctx, hspec_fr,
      (freeBlockNoRefundV2Spec heap block scPtr cap pa' sa' deps.freeStack),
      [hbu hblk hh'], ⟨rfl, hsc_nz⟩ => hh2
    wp_steps; wp_jump
    iDestruct (raw_to_ptsToU64 (ab 0) (BitVec.ofNat 64 cap)) with [hcap_r] as hcap
    iDestruct (raw_to_ptsToU64 (ab 0 + 8#64) scPtr) with [hptr_r] as hptr
    iMod (sc24_hdr_to_uninit (ab 0) (BitVec.ofNat 64 cap) scPtr 0#64 hab24') with [hcap hptr hlen] as ha24'
    iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 24#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
    wp_steps; wp_jump
    iApply (wp_pd_57 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      rfl .lengthDelimited curM errPtr _ _ _ _ pa' sa' e hmm hp_s hs_s hpa_ge hsa_ge); pm_norm_err_addrs; iFrame

omit [SepPersistent ctx] in
private theorem wp_pd_pts_push (lim : BitVec 64) (hab0 : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (cap : Nat) (bufPtr : BitVec 64) (vs : List (List (BitVec 8))) (newBs : List (BitVec 8))
    (hhdr24 : msgPtr.toNat + 24 ≤ 2 ^ 64) (hlt_cap : vs.length < cap)
    (hcap63 : cap * 24 < 2 ^ 63) (hbnz : bufPtr ≠ 0#64) (hal8 : bufPtr.toNat % 8 = 0)
    (hbbnd : bufPtr.toNat + cap * 24 ≤ 2 ^ 64)
    (hex_next : (mode == .canon) = true → cap = LibsignalBinary.Proofs.Spqr.PoolAlloc4b1.polyCapAt (vs.length + 1) ∧ vs.length < 16)
    (R : SepProp)
    (hcont : (ptsToUninit (ab 0) 24 ∗
      MaybeExactNestedByteVecOwn (mode == .canon) block msgPtr (vs ++ [newBs]) ∗ R) ⊢
      PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 9 [.i64 slicePtr, .i64 lim, .i64 bufPtrPtr, .i64 1#64, .i64 msgPtr, .i64 24#64]) :
    (SpqrByteVecOwn block (ab 0) .full newBs ∗
      ptsToU64 msgPtr .full (BitVec.ofNat 64 cap) ∗
      ptsTo (msgPtr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (msgPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 vs.length)) ∗
      SpqrByteVecSliceOwn block bufPtr .full vs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (vs.length * 24)) ((cap - vs.length) * 24) ∗
      block bufPtr (cap * 24) ∗ R) ⊢
    PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      .lengthDelimited 37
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
  iDestruct (raw_to_ptsToU64 (msgPtr + 8#64) bufPtr) with [hptr_r] as hptr
  iDestruct (raw_to_ptsToU64_add1 (msgPtr + 16#64) vs.length) with [hlen_r] as hlen
  iDestruct (maybeExactNestedByteVec_push (mode == .canon) block msgPtr bufPtr cap vs newBs
    hhdr24 hlt_cap hcap63 hbnz hal8 hbbnd hex_next)
    with [hcap hptr hlen hsl helem hrem hblk] as hpts'
  iApply (hcont); iFrame

private theorem wp_pd_pts_arm (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 72 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length)
    (hlen_le : len.toNat ≤ rest0.length) (curM : PolynomialDecoder)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
    (hcur_le : cur.length ≤ rest0.length) (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((3#32, wt_f), rest))
    (hloop_eq : mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialDecoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
    (hih : ∀ (m' : PolynomialDecoder) (c' : List (BitVec 8)) (p' s' : Nat),
      c'.length < cur.length → c'.length ≤ rest0.length → m'.pts.length + c'.length ≤ deps.maxVecCap →
      mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
        mergeLoopBin PolynomialDecoder.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 97 →
      LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () m' c' (rest0.length - len.toNat) 97 p' s' →
      (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr m' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
      PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 1#64, .i64 msgPtr, .i64 24#64]) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
      PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      .lengthDelimited 33
      [.i64 (keyVal &&& 7#64), .i64 bufPtrPtr, .i64 1#64, .i64 msgPtr, .i64 24#64,
        .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hmax_lt := deps.h_maxWireLen_lt; have hstk := deps.baseCalleeStack_bounds
  have hchk_bm := pd_chk_bytes pl (pdMcs deps) deps.bytesStack (stackNeedU_bytes_le deps 0 5424 160 (by decide) (by decide))
  have hchk_gr := pd_chk_grow pl (pdMcs deps) deps.growVecStack (stackNeedU_growVec_le deps 0 5424 160 (by decide) (by decide))
  have hab24 : (ab 0 + 24#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  iStart as [#hctx ha24 ha48 hmsg hcur hdata hh]
  wp_steps; wp_branch hwt_ne
  · have hwt_ne2 : wt_f ≠ .lengthDelimited := by
      intro heq; subst heq
      have h2 := pm_and7_eq_wt_u64 hwt_lt hwt_tr8
      exact (by simpa using hwt_ne : keyVal &&& 7#64 ≠ 2#64) (by simpa [WireType.toU32] using h2)
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField
      hdv0 hlen_le hgt hdk (by
        simp only [PolynomialDecoder.mergeField, show (3#32 == 1#32) = false from rfl,
          show (3#32 == 2#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          mergeRepeatedBytes_ne _ rest hwt_ne2, Bind.bind, Except.bind]; rfl) hloop_eq hb
    subst hlin
    have hchk_from := pd_chk_from pl (pdMcs deps) (32 + deps.allocStack) (by
      dsimp only [pdMcs, spqrMergePolyDecHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
    iDestruct (polyDecFlexOwn_to_own false block msgPtr curM) with [hmsg] as hm_own
    iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
    iDestruct (Entails.of_eq (uninit_48_for_err10 (ab 0 + 24#64))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
    let init := leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 2#8]
    have hspec_f := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0 + 24#64) init 0 curPhys curSlots)
    rw [← pd_sym3 pl (pdMcs deps)] at hspec_f
    pm_norm_err_addrs; wp_steps
    have hjoin := pm_join2_b8 (ab 0 + 24#64) ((keyVal &&& 7#64).truncate 8) 2#8
    rw [bv64_add24_8, bv64_add24_9] at hjoin
    iDestruct (hjoin) with [ha1a ha1b] as htail2
    have hkt := pm_errKind_tail_ok 6 (by decide) [(keyVal &&& 7#64).truncate 8, 2#8] (by simp)
    pm_do_errFrom hctx, hspec_f,
      (prostErrFromUninitV2Spec heap block (ab 0 + 24#64) init 0 curPhys curSlots deps.allocStack),
      (ab 0 + 24#64), 0x8000000000000006#64, [(keyVal &&& 7#64).truncate 8, 2#8], (by simp),
      [ha8 htail2 ha38 hh],
      ⟨rfl, hab24, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
    wp_jump
    iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 24#64) 48 (by decide) (by decide))) with [ha48'] as [ha8' ha40']
    wp_steps; wp_jump
    iApply (wp_pd_57 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      rfl .lengthDelimited curM retF _ _ _ _ (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots) e hmm (by omega) (by omega) (by omega) (by omega)); pm_norm_err_addrs; iFrame
  · have ⟨hbg_p, hbg_s, hlen16_can, hbm_can⟩ :
        bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length ≤ curPhys ∧
        bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length ≤ curSlots ∧
        (mode = .canon → curM.pts.length < 16) ∧
        (mode = .canon → (mode == .canon) = true ∧ ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) := by
      cases mode with
      | linear =>
        have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
        dsimp only [bytesCostP, bytesCostS, growVecCostP, growVecCostS]
        exact ⟨by omega, by omega, (fun h => nomatch h), (fun h => nomatch h)⟩
      | canon =>
        obtain ⟨_, cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
        unfold polyDecStepCanon at hsc
        simp only [show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
          show (3#32 == 4#32) = false from rfl, Bool.or_false, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte] at hsc
        split at hsc
        · rename_i h16
          have h16_lt : curM.pts.length < 16 := by
            have := (Bool.and_eq_true _ _).mp h16
            simpa using this.1
          rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
          · simp [hmb, Except.toOption] at h16
          · simp only [Option.some.injEq, Prod.mk.injEq] at hsc
            rcases hsc with ⟨_, rfl, rfl⟩
            exact ⟨hcp, hcs, fun _ => h16_lt, fun _ => ⟨rfl, newBs, cur', rfl⟩⟩
        · simp at hsc
    iDestruct (Entails.of_eq (uninit_24_split_8_8_8 (ab 0))) with [ha24] as [ha0 [ha8 ha16]]
    wp_steps
    iDestruct (maybeZeroCapByteVec_of_words (mode == .canon) block (ab 0) 1#64 (by omega) (by decide))
      with [ha0 ha8 ha16] as hsc_vec
    have hspec_bm := fnSpecAt_atom_add_zero (fnSpecAt_subBytesMerge
      (sub_bytes_merge_u_ok deps (mode == .canon) wt_f (ab 0) bufPtrPtr slicePtr dataPtr dq [] bs rest curPhys curSlots (by omega) hbm_can))
    rw [← pd_sym5 pl (pdMcs deps)] at hspec_bm
    pm_call_bytes hctx, hspec_bm,
      (subBytesMergeV2Spec (mode == .canon) heap block wt_f (ab 0) bufPtrPtr slicePtr dataPtr dq [] bs rest
        curPhys curSlots (bytesCostP mode deps.bytesPhys wt_f rest) (bytesCostS mode deps.bytesSlots wt_f rest) deps.bytesStack),
      [hsc_vec hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by omega, by omega, by omega⟩ => retBm hpostBm
    rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
    · dsimp only; iDestruct hpostBm as ⟨%pa', %sa', %hpe, hsc', hb', hs', hd', herr, hh'⟩
      rcases hpe with ⟨hpa_b, hsa_b⟩
      iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retBm) (k := 0)) with [herr] as [%hne0 herr]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField
        hdv0 hlen_le hgt hdk (by
          simp only [PolynomialDecoder.mergeField, show (3#32 == 1#32) = false from rfl,
            show (3#32 == 2#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            mergeRepeatedBytes_err _ hmb, Bind.bind, Except.bind]; rfl) hloop_eq hb
      subst hlin; dsimp only [bytesCostP, bytesCostS] at hpa_b hsa_b
      wp_steps; wp_branch hnz
      · iDestruct (polyDecFlexOwn_to_own false block msgPtr curM) with [hmsg] as hm_own
        iApply (wp_pd_dealloc_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          rfl curM retBm pa' sa' e hmm (by omega) (by omega) (by omega) (by omega)); iFrame
      · exfalso; exact hne0 (by simpa using hnz)
    · dsimp only; iDestruct hpostBm as ⟨%pa', %sa', %hpe, hsc', hcur', hd', hh'⟩
      rcases hpe with ⟨hret_b, hpa_b, hsa_b⟩
      have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
      have ⟨hpts_le_cap, hpts_next⟩ := polyDec_pts_bound_step newBs hpts_cur hlt_dv hlt_mb
      have hmf : PolynomialDecoder.mergeField curM 3#32 wt_f rest 97 = .ok ({ curM with pts := curM.pts ++ [newBs] }, rest') := by
        simp only [PolynomialDecoder.mergeField, show (3#32 == 1#32) = false from rfl,
          show (3#32 == 2#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          mergeRepeatedBytes_ok _ hmb, Bind.bind, Except.bind]
      have hcost_lin : mode = .linear → bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length ≤ deps.stepPhys * (cur.length - rest'.length) ∧
          bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length ≤ deps.stepSlots * (cur.length - rest'.length) := by
        intro hlin; subst hlin; have := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur.length - rest'.length by omega)
        have := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur.length - rest'.length by omega)
        dsimp only [bytesCostP, bytesCostS, growVecCostP, growVecCostS]; omega
      have hcost_can : mode = .canon → polyDecStepCanon () curM 3#32 wt_f rest = some ((),
          bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length,
          bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length) := by
        intro hcan; have h16 := hlen16_can hcan
        simp [polyDecStepCanon, h16, hmb, Except.toOption, bytesCostP, bytesCostS, growVecCostP, growVecCostS, hcan]
      wp_steps; wp_branch hnz
      · simp [hret_b] at hnz
      · iDestruct (polyDecFlexOwn_unpack (mode == .canon) block msgPtr curM) with [hmsg] as ⟨%pad, %hbp, hpts, hpn, hpo, hic, hpad⟩
        iDestruct (maybeExactNestedByteVec_open (mode == .canon) block msgPtr curM.pts)
          with [hpts] as ⟨%cap, %bufPtr, %hp_v, hcap, hptr, hlen, hbody⟩
        rcases hp_v with ⟨hex_cap, hhdr24, hlen_cap, hcap63, hbnz, hal8, hbbnd⟩
        iDestruct (ptsToU64_to_raw msgPtr (BitVec.ofNat 64 cap)) with [hcap] as hcap_r
        iDestruct (ptsToU64_to_raw (msgPtr + 16#64) (BitVec.ofNat 64 curM.pts.length)) with [hlen] as hlen_r
        wp_steps; wp_branch hne_cap
        · have hlt_cap := nestedVec_ne_iff_lt hlen_cap (by simpa using hne_cap)
          simp only [show cap ≠ 0 by omega, ↓reduceIte]
          iDestruct hbody as ⟨hsl, hun, hblk⟩
          have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialDecoder_mergeField hgt hdk hmf
            (costP := bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length)
            (costS := bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length)
            (nextF := ()) (nextPhys := pa') (nextSlots := sa') hcost_lin hcost_can (by omega) (by omega) hloop_eq hb
          iDestruct (ptsToU64_to_raw (msgPtr + 8#64) bufPtr) with [hptr] as hptr_r
          iDestruct (raw_to_ptsToU64 msgPtr (BitVec.ofNat 64 cap)) with [hcap_r] as hcap
          let R1 : SepProp := ctx ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
            ptsToU32 (msgPtr + 0x18#64) .full curM.ptsNeeded ∗
            ptsToU32 (msgPtr + 0x1c#64) .full curM.polys ∗
            ptsToU8 (msgPtr + 0x20#64) .full (if curM.isComplete then 1#8 else 0#8) ∗
            ptsTo (msgPtr + 0x21#64) .full pad ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa'
          iApply (wp_pd_pts_push deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            (BitVec.ofNat 64 (rest0.length - len.toNat)) (by omega) cap bufPtr curM.pts newBs
            hhdr24 hlt_cap hcap63 hbnz hal8 hbbnd (fun hm => by
              have hm_eq : mode = .canon := by cases mode <;> simp at hm ⊢
              obtain ⟨rfl, _⟩ := hex_cap hm; exact ⟨(polyCapAt_succ_of_lt (hlen16_can hm_eq) hlt_cap).symm, hlen16_can hm_eq⟩) R1 (by
            dsimp only [R1]
            iStart as [ha24' hpts' [#hctx ha48 hpn hpo hic hpad hcur' hd' hh']]
            iApply (hih { curM with pts := curM.pts ++ [newBs] } rest' pa' sa' (by omega) (by omega) hpts_next hloop' hb')
            iFrame; unfold PolyDecFlexOwn; iExists pad; iSplit; · exact hbp
            · dsimp only [pbToProtoPolyDecoder]; iFrame))
          dsimp only [R1]; iFrame
        · have hcap_eq := nestedVec_eq_of_not_ne hcap63 hlen_cap (by simpa using hne_cap); subst hcap_eq
          have hbody_ent := nestedVecBody_eq_ent block bufPtr curM.pts
          simp only [↓reduceIte] at hbody_ent ⊢
          iDestruct (hbody_ent) with [hbody] as hbody
          have hcan_grow : mode = .canon → curM.pts.length = 0 ∨ curM.pts.length = 4 ∨ curM.pts.length = 8 := by
            intro hm; obtain ⟨hce, _⟩ := hex_cap (by simp [hm]); exact (polyCapAt_eq_self_iff (hlen16_can hm)).mp hce
          iDestruct (raw_to_ptsToU64 msgPtr (BitVec.ofNat 64 curM.pts.length)) with [hcap_r] as hcap
          have hspec_gr := fnSpecAt_nestedByteVecGrowOne (deps.grow_vec_ok msgPtr bufPtr curM.pts pa' sa' hpts_le_cap hgrow_min hcan_grow)
          rw [← pd_sym2 pl (pdMcs deps)] at hspec_gr
          pm_call_grow hctx, hspec_gr,
            (nestedByteVecGrowOneV2Spec heap block msgPtr bufPtr curM.pts pa' sa'
              (growVecCostP mode deps.growVecPhys curM.pts.length) (growVecCostS mode deps.growVecSlots curM.pts.length) deps.growVecStack),
            [hcap hptr hbody hh'], ⟨rfl, hhdr24, hbnz, hbbnd, by omega, by omega⟩ => hpostGr
          iDestruct hpostGr as ⟨%newPtr, %pa2, %sa2, %hpg, hcap, hptr, hsl, hun, hblk, hh2⟩
          rcases hpg with ⟨hlt_cap, hnew63, hnnz, hnal8, hnbnd, hpa2, hsa2⟩
          wp_steps; wp_jump
          have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialDecoder_mergeField hgt hdk hmf
            (costP := bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length)
            (costS := bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length)
            (nextF := ()) (nextPhys := pa2) (nextSlots := sa2) hcost_lin hcost_can (by omega) (by omega) hloop_eq hb
          iDestruct (ptsToU64_to_raw (msgPtr + 8#64) newPtr) with [hptr] as hptr_r
          let R2 : SepProp := ctx ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
            ptsToU32 (msgPtr + 0x18#64) .full curM.ptsNeeded ∗
            ptsToU32 (msgPtr + 0x1c#64) .full curM.polys ∗
            ptsToU8 (msgPtr + 0x20#64) .full (if curM.isComplete then 1#8 else 0#8) ∗
            ptsTo (msgPtr + 0x21#64) .full pad ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa2 sa2
          iApply (wp_pd_pts_push deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            (BitVec.ofNat 64 (rest0.length - len.toNat)) (by omega) (rawVecGrowOneCap curM.pts.length) newPtr curM.pts newBs
            hhdr24 hlt_cap hnew63 hnnz hnal8 hnbnd (fun hm => by
              have hm_eq : mode = .canon := by cases mode <;> simp at hm ⊢
              exact ⟨polyCapAt_succ_of_eq (hcan_grow hm_eq), hlen16_can hm_eq⟩) R2 (by
            dsimp only [R2]
            iStart as [ha24' hpts' [#hctx ha48 hpn hpo hic hpad hcur' hd' hh2]]
            iApply (hih { curM with pts := curM.pts ++ [newBs] } rest' pa2 sa2 (by omega) (by omega) hpts_next hloop' hb')
            iFrame; unfold PolyDecFlexOwn; iExists pad; iSplit; · exact hbp
            · dsimp only [pbToProtoPolyDecoder]; iFrame))
          dsimp only [R2]; iFrame

private theorem wp_pd_skip (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) (curM : PolynomialDecoder)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
    (hcur_le : cur.length ≤ rest0.length) (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((keyVal.truncate 32 >>> 3, wt_f), rest))
    (ht1 : keyVal.truncate 32 >>> 3 ≠ 1#32) (ht2 : keyVal.truncate 32 >>> 3 ≠ 2#32)
    (ht3 : keyVal.truncate 32 >>> 3 ≠ 3#32) (ht4 : keyVal.truncate 32 >>> 3 ≠ 4#32)
    (hloop_eq : mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialDecoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
    (hih : ∀ (m' : PolynomialDecoder) (c' : List (BitVec 8)) (p' s' : Nat),
      c'.length < cur.length → c'.length ≤ rest0.length → m'.pts.length + c'.length ≤ deps.maxVecCap →
      mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
        mergeLoopBin PolynomialDecoder.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 97 →
      LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () m' c' (rest0.length - len.toNat) 97 p' s' →
      (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr m' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
      PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 1#64, .i64 msgPtr, .i64 24#64]) :
    (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
      PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      .lengthDelimited 27
      [.i64 bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 (BitVec.zeroExtend 64 (keyVal.truncate 32 >>> 3)),
        .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 msgPtr, .i64 24#64] := by
  have hlin := loopU_step_not_canon hgt hdk (by simp [polyDecStepCanon, ht1, ht2, ht3, ht4]) hb
  subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
  have hchk_sk := pd_chk_skip pl (pdMcs deps) deps.skipStack (by
    dsimp only [pdMcs, spqrMergePolyDecHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  have hspec_sk := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
    (sub_skip_field_u_ok deps rfl wt_f (keyVal.truncate 32 >>> 3) 97 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)))
  rw [← pd_sym4 pl (pdMcs deps)] at hspec_sk
  iStart as [#hctx ha24 ha48 hmsg hcur hdata hh]
  pm_skip_arm_eq hctx, hspec_sk,
    (subSkipFieldV2Spec heap block wt_f (keyVal.truncate 32 >>> 3) 97 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.skipPhys deps.skipSlots deps.skipStack),
    [hmsg hcur hdata hh], ⟨hwt_tr8.symm, pm_tag_trunc32_zext64 _, rfl, rfl, by omega, by omega, by omega⟩,
    (), curM,
    protoPrefixStep_polynomialDecoder_mergeField, hdv0, hlen_le, hgt, hdk, hloop_eq, hb,
    flexToOwn := polyDecFlexOwn_to_own false block msgPtr curM,
    stepErr := (fun esk hsk => by simp only [PolynomialDecoder.mergeField, beq_eq_false_iff_ne.mpr ht1, beq_eq_false_iff_ne.mpr ht2, beq_eq_false_iff_ne.mpr ht3, beq_eq_false_iff_ne.mpr ht4, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk]; rfl),
    stepOk := (fun rest' hsk => by simp only [PolynomialDecoder.mergeField, beq_eq_false_iff_ne.mpr ht1, beq_eq_false_iff_ne.mpr ht2, beq_eq_false_iff_ne.mpr ht3, beq_eq_false_iff_ne.mpr ht4, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk]),
    errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_pd_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin .lengthDelimited curM bp pa sa e hmm hpa hsa)
    => rest' hlt_sk hloop' hb'
  iApply (hih curM rest' curPhys curSlots (by omega) (by omega) (by omega) hloop' hb'); iFrame

private theorem wp_pd_loop (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 72 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (fuel : Nat) (curM : PolynomialDecoder) (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      cur.length ≤ fuel → cur.length ≤ rest0.length → curM.pts.length + cur.length ≤ deps.maxVecCap →
      mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
        mergeLoopBin PolynomialDecoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97 →
      LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots →
      (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 48 ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      PdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 1#64, .i64 msgPtr, .i64 24#64] := by
  intro fuel
  refine Nat.strongRecOn fuel fun fuel ih curM cur curPhys curSlots hfuel hcur_le hpts_cur hloop_eq hb => ?_
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hstk := deps.baseCalleeStack_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  have hdv_b := fun (hgt : rest0.length - len.toNat < cur.length) => loopBudgetU_varint_le deps hgt hb
  have hchk_dv := pd_chk_dv pl (pdMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide))
  iStart as [#hctx ha24 ha48 hmsg hcur hdata hh]
  pm_loop_key_cascade bufPtrPtr, slicePtr, dataPtr, bs, rest0, len, cur, (ab 0 + 24#64),
    [hctx ha48 hmsg hcur hdata hh],
    protoPrefixStep_polynomialDecoder_mergeField, hdv0, hr0_sub, hr0_le, hlen_le,
    hcur_lt64, hlim_lt64, hloop_eq, hb,
    (by
      have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega)
          (loopBudgetU_decode_varint_ok_or_lin ‹rest0.length - len.toNat < cur.length› hb)))
      rw [← pd_sym6 pl (pdMcs deps)] at h; exact h),
    (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots deps.varintPhys deps.varintSlots deps.varintStack),
    (hdv_b ‹_›).1, (hdv_b ‹_›).2,
    flexToOwn := polyDecFlexOwn_to_own (mode == .canon) block msgPtr curM,
    okRet := (fun hmm hpa hsa => wp_pd_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited curM cur curPhys curSlots hmm hpa hsa),
    errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_pd_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin .lengthDelimited curM bp pa sa e hmm hpa hsa),
    errStore := (fun hlin k hk tbs ht e hmm hp hs hpa hsa => wp_pd_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin .lengthDelimited curM k hk tbs ht curPhys curSlots e hab0 hmm hp hs hpa hsa)
    => keyVal rest wt_f tag hgt hlt_dv hwt_lt hwt_tr8 hdk
  have hih_next := fun m' c' p' s' (hlt : c'.length < cur.length) hle hpt =>
    ih c'.length (by omega) m' c' p' s' (Nat.le_refl _) hle hpt
  have htag_lt29 : (keyVal.truncate 32 >>> 3).toNat < 2 ^ 29 := pm_tag_lt29 keyVal
  wp_steps; wp_branch hgt2
  · have htag_gt2 : 2 < (keyVal.truncate 32 >>> 3).toNat :=
      pm_tag_gt_true htag_lt29 (by decide) hgt2
    have ht1_ne : keyVal.truncate 32 >>> 3 ≠ 1#32 := by intro h; simp [h] at htag_gt2
    have ht2_ne : keyVal.truncate 32 >>> 3 ≠ 2#32 := by intro h; simp [h] at htag_gt2
    wp_steps; wp_branch ht3
    · have ht3_eq : tag = 3#32 := pm_tag_eq (by simpa [tag] using ht3)
      iApply (wp_pd_pts_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rest0 len hab0 hbs_max hgrow_min hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
        hcur_le hpts_cur hgt hlt_dv hwt_lt hwt_tr8 (by dsimp only [tag] at ht3_eq; rwa [← ht3_eq]) hloop_eq hb hih_next); iFrame
    · have ht3_ne : keyVal.truncate 32 >>> 3 ≠ 3#32 := pm_tag_ne (by simpa using ht3)
      wp_steps; wp_branch ht4
      · have ht4_ne : keyVal.truncate 32 >>> 3 ≠ 4#32 := pm_tag_ne (by simpa using ht4)
        iApply (wp_pd_skip deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          rest0 len hbs_max hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
          hcur_le hpts_cur hgt hlt_dv hwt_tr8 hdk ht1_ne ht2_ne ht3_ne ht4_ne hloop_eq hb hih_next); iFrame
      · have ht4_eq : tag = 4#32 := pm_tag_eq (by simpa [tag] using ht4)
        iApply (wp_pd_bool_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
          hcur_le hpts_cur hgt hlt_dv hwt_lt hwt_tr8 (by dsimp only [tag] at ht4_eq; rwa [← ht4_eq]) hloop_eq hb hih_next); iFrame
  · have htag_le2 : (keyVal.truncate 32 >>> 3).toNat ≤ 2 :=
      pm_tag_gt_false htag_lt29 (by decide) hgt2
    have ht3_ne : keyVal.truncate 32 >>> 3 ≠ 3#32 := by intro h; simp [h] at htag_le2
    have ht4_ne : keyVal.truncate 32 >>> 3 ≠ 4#32 := by intro h; simp [h] at htag_le2
    wp_steps; wp_branch ht1
    · have ht1_eq : tag = 1#32 := pm_tag_eq (by simpa [tag] using ht1)
      iApply (wp_pd_ptsNeeded_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
        hcur_le hpts_cur hgt hlt_dv hwt_lt hwt_tr8 (by dsimp only [tag] at ht1_eq; rwa [← ht1_eq]) hloop_eq hb hih_next); iFrame
    · have ht1_ne : keyVal.truncate 32 >>> 3 ≠ 1#32 := pm_tag_ne (by simpa using ht1)
      wp_steps; wp_branch ht2
      · have ht2_ne : keyVal.truncate 32 >>> 3 ≠ 2#32 := pm_tag_ne (by simpa using ht2)
        iApply (wp_pd_skip deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          rest0 len hbs_max hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
          hcur_le hpts_cur hgt hlt_dv hwt_tr8 hdk ht1_ne ht2_ne ht3_ne ht4_ne hloop_eq hb hih_next); iFrame
      · have ht2_eq : tag = 2#32 := pm_tag_eq (by simpa [tag] using ht2)
        iApply (wp_pd_polys_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
          hcur_le hpts_cur hgt hlt_dv hwt_lt hwt_tr8 (by dsimp only [tag] at ht2_eq; rwa [← ht2_eq]) hloop_eq hb hih_next); iFrame

/-- Unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<PolynomialDecoder>`
(`depth = 98`, `maxStack = 1`) over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
public theorem merge_polynomial_decoder_unified_atom_ok (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hpts_max : msg.pts.length + bs.length ≤ deps.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcan : mode = .canon → (mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt () msg bs 98).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergePolyDecoderAtom.id) ctx
      (prostMessageMergeUnifiedSpec (fun b p _ d => PolyDecFlexOwn (mode == .canon) b p d)
        PolynomialDecoderPBOwn PolynomialDecoder.mergeField
        heap block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98)
        (msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98)
        (deps.stackNeedU 0 5424)) := by
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hstk := deps.baseCalleeStack_bounds
  have hframe : spqrMergePolyDecHints.layout.frameSize < deps.stackNeedU 0 5424 := by
    cases mode <;> dsimp only [spqrMergePolyDecHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed] <;> omega
  refine liftFn_prostMerge_abiCallOk mergePolyDecoderAtom spqrMergePolyDecMachCFG spqrMergePolyDecHints
    spqrMergePolyDecIR polyDecoderCallOffs 72 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hcode := hcode) (hven_no := hven) (hdec := spqrMergePolyDec_decompiled) (hframe := hframe)
    (hchkShape := pd_chkShape) (hbody := ?_)
  intro ab wtVal tailPost hab0 hwt_tr _hdep hbs_lt62 hphys hslots
  have hchk_dv := pd_chk_dv pl (pdMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide))
  iStart as [#hctx ha72 hmsg hbuf hdata hh]
  iDestruct (Entails.of_eq (uninit_split_72 (ab 0))) with [ha72] as [ha24 ha48]
  pm_entry_styleB PolynomialDecoder.mergeField, msg, 98, 97,
    bufPtrPtr, slicePtr, dataPtr, bs, wt, wtVal, hwt_tr, (ab 0 + 24#64),
    [hctx ha48 hmsg hbuf hdata hh],
    protoPrefixStep_polynomialDecoder_mergeField, hcan, hphys, hslots,
    deps,
    (by
      have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan)))
      rw [← pd_sym6 pl (pdMcs deps)] at h; exact h),
    (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail deps.varintPhys deps.varintSlots deps.varintStack),
    flexToOwn := polyDecFlexOwn_to_own false block msgPtr msg,
    errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_pd_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin .lengthDelimited msg bp pa sa e hmm hpa hsa),
    errStore := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa => wp_pd_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa),
    errFrom := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa => wp_pd_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa)
    => len rest0 hdv0 hlt0 hr0_sub hr0_lt64 hlen_le hb0 hcur
  wp_steps; wp_jump
  iApply (wp_pd_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
    rest0 len hab0 hbs_max hgrow_min hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
    rest0.length msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _) (by omega) rfl hb0); iFrame

end PolynomialDecoderV2

/-- Verified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<PolynomialDecoder>`
(`depth = 98`, `maxStack = 1`). -/
public theorem merge_polynomial_decoder_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : PolynomialDecoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hpts_max : msg.pts.length + bs.length ≤ deps.maxVecCap)
    (hgrow_min : 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergePolyDecoderAtom.id) ctx
      (prostMessageMergeSpec PolynomialDecoderPBOwn PolynomialDecoder.mergeField
        m.Heap m.Block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed PolynomialDecoder.mergeField deps.stepPhys deps.errPhys 1 wt msg bs 98)
        (mergeSlotsNeed PolynomialDecoder.mergeField deps.stepSlots deps.errSlots 1 wt msg bs 98)
        (deps.levelStackNeed 0)) :=
  merge_polynomial_decoder_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr
    dataPtr dq msg bs physAvail slotsAvail wt hbs_max hpts_max (fun _ => hgrow_min)
    (fun h => nomatch h) hcode hven

end LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec
