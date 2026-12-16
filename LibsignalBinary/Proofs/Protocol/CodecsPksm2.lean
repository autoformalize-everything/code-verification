/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsPksmVDecBase
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.PksmTryFromDecomp

/-!
# `P028` (`PreKeySignalMessage::try_from`) VDec Protobuf Decode Loop (`Protocol.CodecsPksm2`)

Proves strong-induction `pksm_decode_loop_at_0f8` (`B10..B82 -> B83`, `+0x0f8..+0x474`) for
`P028` (`PreKeySignalMessage::try_from`) via `ProofLib.VDec` (`liftFnBlock_reaches_sp` over
`GeneratedLean.VDec.PksmTryFromDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm2

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs Reaches StackBelow regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add
  ptsTo_uninit_of_full pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_assoc sepExists_intro sepExists_elim emp bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint decodeKey mergeUint32 mergeBytes skipField recursionLimit
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (
  mergeProtoField decodeProtoLoop decodeProto
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore decodeVarintSlowSym decodeErrorFromKindSym decodeErrorPushSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorBoxOwn speTagBaseWord
  vecNoneNicheWord RustVecU8Own OptVecU8Own
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire SliceRefOwn
  prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec
  ProstPushBudgetOk prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
  decodeVarintSliceAtom prostInt32MergeAtom prostBytesMergeVecAtom prostSkipFieldAtom
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  decodeVarint_cons_bit7_false decodeVarintAux_suffix drop_chain suffix_of_drop_k
  prostDecodeErrorBox4_of_inner prostDecodeErrorBox4_of_err0 prostDecodeErrorInner_peek_nz
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (
  PksmFieldsBounded pksmSubStackNeed pksm_mergeField_suffix_only pksm_mergeField_bounded
  wireType_ofNat_of_lt6 wireType_ofNat_of_ge6 key_hi32_iff key_and7_toNat
  PksmCalleeSavedArea PksmProtoFieldsOwn PksmLoopRegs PksmPostLoopRegs
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (
  PksmLoopJoinAt474 PksmProtoFieldsL pksmProtoFieldsL_to_own
)
open LibsignalBinary.Proofs.Protocol.CodecsPksmVDecBase (
  pksmLayoutRegions pksmCalleeSlots pksm_framePrivateOwn_of_callee
  pksm_callee_of_framePrivateOwn simdMask_fe_of_simd9To15 simd9To15_of_simdMask_fe
  irReachesExit_alloca0_congr irFnAlloca0
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface deserSubDecodeVarintSliceSpec deserSubDecodeVarintSlowSpec
  deserSubSkipFieldSpec deserSubInt32MergeSpec deserSubBytesMergeVecSpec
)
open GeneratedLean.VDec.PksmTryFromDecomp (
  pksmTryFromMachCFG pksmTryFromHints pksmTryFromIR
  pksmTryFrom_decompiled pksmTryFrom_all64 pksmTryFrom_noVen
)
open VDec.IR (CalleeEnv IRCallSpec IRReachesExit Val envGet)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv CalleeAbiEnvTailSp
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  abiCallSpec FnHints FnLiftState FnStateRel SymVal
  initFnBlockState blockStackArgs StackArgsRel allocaBaseOf
  liftFnBlock_reaches_sp checkFnDecompiled_withMaxCalleeStack
  allBlockIn64_withMaxCalleeStack checkFnMachAtom_mono_got checkFnMachAtom_noGot
  gotSlotsOk_of_noGot toDeBruijn
)

attribute [local irreducible] pksmSubStackNeed

/-! ## 1. Pure Helpers (Key Decode, Cursor Advance, Separation Packing) -/

private theorem forget_ptsTo (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  simpa [h] using ptsTo_uninit_of_full p bs

private theorem forget_u64 (p w : BitVec 64) : ptsToU64 p .full w ⊢ |==> ptsToUninit p 8 := by
  simpa [ptsToU64, AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full p (leBytes64 w)

private theorem forget_u32 (p : BitVec 64) (w : BitVec 32) :
    ptsToU32 p .full w ⊢ |==> ptsToUninit p 4 := by
  simpa [ptsToU32, AtomSep.Pure.leBytes32_length] using ptsTo_uninit_of_full p (leBytes32 w)

private theorem uninit_split (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) ⊢ ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
  Entails.of_eq (ptsToUninit_add h)

private theorem uninit_merge (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n ⊢ ptsToUninit p (m + n) :=
  Entails.of_eq (ptsToUninit_add h).symm

private theorem cursor_chain_ptr (dataPtr : BitVec 64) {bs cur rest : List (BitVec 8)}
    (hbs64 : bs.length < 2 ^ 64) (hcur_le : cur.length ≤ bs.length)
    (hrest_le : rest.length ≤ cur.length) :
    (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) +
        BitVec.ofNat 64 (cur.length - rest.length) =
      dataPtr + BitVec.ofNat 64 (bs.length - rest.length) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1; congr 1; omega

private theorem lsr3_w32_eq_div8 {key : BitVec 64} (hk : key.toNat < 2 ^ 32) :
    ((key.truncate 32) >>> 3).zeroExtend 64 = BitVec.ofNat 64 (key.toNat / 8) ∧
    ((key.truncate 32) >>> 3) = BitVec.ofNat 32 (key.toNat / 8) ∧
    key.toNat / 8 < 2 ^ 29 := by
  have htr : (key.truncate 32).toNat = key.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk]
  have h29 : key.toNat / 8 < 2 ^ 29 := by omega
  have h32 : ((key.truncate 32) >>> 3) = BitVec.ofNat 32 (key.toNat / 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, htr, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
  refine ⟨?_, h32, h29⟩
  rw [h32]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 64)]

private theorem decodeKey_of_valid {cur rest : List (BitVec 8)} {key : BitVec 64} {wt : WireType}
    (hdv : decodeVarint cur = some (key, rest)) (hk32 : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt) (htag : 1 ≤ key.toNat / 8) :
    decodeKey cur = some ((key.toNat / 8, wt), rest) := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  have hn2 : ¬ (key.toNat / 8 < 1) := by omega
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hn1, ↓reduceIte, hwt, hn2]

private theorem decodeKey_none_of_ge32 {cur rest : List (BitVec 8)} {key : BitVec 64}
    (hdv : decodeVarint cur = some (key, rest)) (hge : 2 ^ 32 ≤ key.toNat) :
    decodeKey cur = none := by
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hge, ↓reduceIte]

private theorem decodeKey_none_of_wt_ge6 {cur rest : List (BitVec 8)} {key : BitVec 64}
    (hdv : decodeVarint cur = some (key, rest)) (hk32 : key.toNat < 2 ^ 32)
    (hge : 6 ≤ key.toNat % 8) :
    decodeKey cur = none := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hn1, ↓reduceIte, wireType_ofNat_of_ge6 hge]

private theorem decodeKey_none_of_tag0 {cur rest : List (BitVec 8)} {key : BitVec 64} {wt : WireType}
    (hdv : decodeVarint cur = some (key, rest)) (hk32 : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt) (ht0 : key.toNat / 8 = 0) :
    decodeKey cur = none := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hn1, ↓reduceIte, hwt, ht0]; rfl

private theorem decodeKey_none_of_varint_none {cur : List (BitVec 8)}
    (hdv : decodeVarint cur = none) : decodeKey cur = none := by
  unfold decodeKey; rw [hdv]

private theorem fast1_cursor_advance {protoPtr : BitVec 64} {protoBs rest : List (BitVec 8)} {b0 : BitVec 8}
    (hcur_le : (b0 :: rest).length ≤ protoBs.length)
    (hcur_drop : b0 :: rest = protoBs.drop (protoBs.length - (b0 :: rest).length))
    (hpbs32 : protoBs.length < 2 ^ 32) (hf : b0.getLsbD 7 = false) :
    decodeVarint (b0 :: rest) = some (b0.signExtend 64, rest) ∧
    (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: rest).length)) + 1#64 =
      protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length) ∧
    BitVec.ofNat 64 (b0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length ∧
    rest.length < (b0 :: rest).length ∧
    rest.length ≤ protoBs.length ∧
    rest = protoBs.drop (protoBs.length - rest.length) := by
  have hbs64 : protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
  have hs1 := suffix_of_drop_k (s := b0 :: rest) (rest := rest) (k := 1) (by simp) rfl
  have hdc := drop_chain hcur_le hcur_drop hs1.1 hs1.2
  have hptr := cursor_chain_ptr protoPtr hbs64 hcur_le hs1.1
  rw [show (b0 :: rest).length - rest.length = 1 by simp] at hptr
  have hsub : BitVec.ofNat 64 (b0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length := by
    simp only [List.length_cons]; bv_omega
  exact ⟨decodeVarint_cons_bit7_false rest hf, hptr, hsub, by simp, hdc.1, hdc.2⟩

private theorem slice_varint_cursor_advance {protoPtr : BitVec 64} {protoBs cur rest : List (BitVec 8)}
    {key : BitVec 64} (hdv : decodeVarint cur = some (key, rest))
    (hcur_le : cur.length ≤ protoBs.length)
    (hcur_drop : cur = protoBs.drop (protoBs.length - cur.length))
    (hpbs32 : protoBs.length < 2 ^ 32) :
    let k := cur.length - rest.length
    1 ≤ k ∧ k ≤ cur.length ∧
    BitVec.ofNat 64 cur.length - BitVec.ofNat 64 k = BitVec.ofNat 64 rest.length ∧
    (protoPtr + BitVec.ofNat 64 (protoBs.length - cur.length)) + BitVec.ofNat 64 k =
      protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length) ∧
    rest.length < cur.length ∧
    rest.length ≤ protoBs.length ∧
    rest = protoBs.drop (protoBs.length - rest.length) := by
  obtain ⟨j, hj1, hjl, hr⟩ := decodeVarintAux_suffix cur 0 0 key rest hdv
  have hbs64 : protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
  have hs1 := suffix_of_drop_k hjl hr
  have hdc := drop_chain hcur_le hcur_drop hs1.1 hs1.2
  have hrlen : rest.length = cur.length - j := by rw [hr, List.length_drop]
  dsimp only
  refine ⟨by omega, by omega, ?_, cursor_chain_ptr protoPtr hbs64 hcur_le hs1.1,
    by omega, hdc.1, hdc.2⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem ptsTo_split_at_drop {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : Nat} (hk : k ≤ bs.length) (hbs64 : bs.length < 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have happ : bs.take k ++ bs.drop k = bs := List.take_append_drop k bs
  conv_lhs => rw [← happ]
  rw [ptsTo_append (addr := p) (dq := dq) (by rw [hlen, List.length_drop]; omega), hlen]

private theorem ptsTo_split_head {p : BitVec 64} {dq : Dfrac} {b : BitVec 8} {tl : List (BitVec 8)}
    (hlen64 : (b :: tl).length < 2 ^ 64) :
    ptsTo p dq (b :: tl) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq tl) := by
  rw [show (b :: tl) = [b] ++ tl from rfl, ptsTo_append (by simp at hlen64 ⊢; omega)]
  rfl

private theorem ptsTo_split_last {p : BitVec 64} {dq : Dfrac} {cur : List (BitVec 8)}
    (hne : cur ≠ []) (hlen64 : cur.length < 2 ^ 64) :
    ptsTo p dq cur =
      (ptsTo p dq cur.dropLast ∗ ptsToU8 ((p + BitVec.ofNat 64 cur.length) - 1#64) dq (cur.getLast hne)) := by
  have happ : cur.dropLast ++ [cur.getLast hne] = cur := List.dropLast_append_getLast hne
  have hdl : cur.dropLast.length = cur.length - 1 := List.length_dropLast
  have hpos : 1 ≤ cur.length := List.length_pos_of_ne_nil hne
  have haddr : p + BitVec.ofNat 64 cur.dropLast.length = (p + BitVec.ofNat 64 cur.length) - 1#64 := by
    rw [hdl]; bv_omega
  conv_lhs => rw [← happ]
  rw [ptsTo_append (by rw [hdl, List.length_singleton]; omega), haddr]; rfl

private theorem prost_push0_budget {pa sa : Nat}
    (hp : mallocPhysCost 128 ≤ pa) (hs : mallocSlotsCost 128 ≤ sa) :
    ProstPushBudgetOk 0 0 pa sa ∧
    prostPushCapAfter 0 0 = 4 ∧
    prostPushPhysAfter 0 0 pa = pa - mallocPhysCost 128 ∧
    prostPushSlotsAfter 0 0 sa = sa - mallocSlotsCost 128 := by
  have hcap : DefsSpecsWire.prostRawVecGrowOneCap 0 = 4 := by
    unfold DefsSpecsWire.prostRawVecGrowOneCap; simp only [Nat.max_def]; decide
  have h4_le : 4 * 32 ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by
    unfold VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; omega
  have h128 : 32 * 4 = 128 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [ProstPushBudgetOk]; rw [hcap]; exact ⟨h4_le, by rw [h128]; exact hp, by rw [h128]; exact hs⟩
  · unfold prostPushCapAfter; simp only [Nat.lt_irrefl, ↓reduceIte, hcap]
  · unfold prostPushPhysAfter DefsSpecsWire.prostGrowPhysAfter; simp only [Nat.lt_irrefl, ↓reduceIte, hcap, h128]
  · unfold prostPushSlotsAfter DefsSpecsWire.prostGrowSlotsAfter; simp only [Nat.lt_irrefl, ↓reduceIte, hcap, h128]

private theorem optU32_none_unpack (p : BitVec 64) :
    OptU32WordAt p .full none ⊢
      ∃ₛ bs : List (BitVec 8), ⌜p.toNat + 8 ≤ 2 ^ 64 ∧ bs.length = 4⌝ ∗
        ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full bs := by
  unfold OptU32WordAt; exact Entails.rfl

private theorem optU32_some_unpack (p : BitVec 64) (v : BitVec 32) :
    OptU32WordAt p .full (some v) ⊢
      ⌜p.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full v := by
  unfold OptU32WordAt; exact Entails.rfl

private theorem optU32_some_repack (p : BitVec 64) (v : BitVec 32) (hb : p.toNat + 8 ≤ 2 ^ 64) :
    (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full v) ⊢ OptU32WordAt p .full (some v) := by
  unfold OptU32WordAt; exact pure_sepConj_intro_left hb Entails.rfl

private theorem u64_0_split (p : BitVec 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 from by decide,
      ptsTo_append (addr := p) (by decide)]
  rfl

private theorem u64_1_split (p : BitVec 64) :
    ptsToU64 p .full 1#64 = (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 from by decide,
      ptsTo_append (addr := p) (by decide)]
  rfl

private theorem optU32_d1_split (p : BitVec 64) :
    ptsTo p .full (leBytes64 1#64) = (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full 0#32) :=
  u64_1_split p

private theorem optU32_merge_uninit (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 4) :
    (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full bs) ⊢ |==> ptsToUninit p 8 := by
  refine Entails.trans (AtomSep.sepConj_mono (forget_u32 p 0#32) (forget_ptsTo (p + 4#64) bs 4 hbs)) ?_
  exact Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono (uninit_merge p 4 4 (by decide)))

private theorem forget_u32_pair (p : BitVec 64) (a b : BitVec 32) :
    (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) ⊢ |==> ptsToUninit p 8 := by
  refine Entails.trans (AtomSep.sepConj_mono (forget_u32 p a) (forget_u32 (p + 4#64) b)) ?_
  exact Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono (uninit_merge p 4 4 (by decide)))

private theorem v8_preserve_trunc {v8 : BitVec 128} {u : BitVec 64}
    (hv8 : v8.truncate 64 = 1#64) :
    (((v8.truncate 64).zeroExtend 128 &&& 0xffffffffffffffff#128) |||
      (u.zeroExtend 128 <<< 64)).truncate 64 = 1#64 := by
  rw [VDec.IR.truncate64_fmovHiD, hv8]; decide

private theorem tag_cmp_gt {tag k : Nat} (ht29 : tag < 2 ^ 29) (hk : k < 16)
    (h : ((!(BitVec.ofNat 32 tag == BitVec.ofNat 32 k)) &&
      ((AtomSep.subPState (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k)).n ==
        (AtomSep.subPState (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k)).v)) = true) :
    k + 1 ≤ tag := by
  have hz : (AtomSep.subPState (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k)).z =
      (BitVec.ofNat 32 tag == BitVec.ofNat 32 k) :=
    AtomSep.conditionHolds_EQ_subPState (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k)
  have hgt : ConditionHolds .GT (AtomSep.subPState (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k)) = true := by
    unfold ConditionHolds; rw [hz]; exact h
  rw [AtomSep.conditionHolds_GT_subPState] at hgt; unfold BitVec.slt at hgt
  rw [decide_eq_true_eq, BitVec.toInt, BitVec.toInt,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hgt
  split at hgt <;> split at hgt <;> omega

private theorem tag_cmp_le {tag k : Nat} (ht29 : tag < 2 ^ 29) (hk : k < 16)
    (h : ((!(BitVec.ofNat 32 tag == BitVec.ofNat 32 k)) &&
      ((AtomSep.subPState (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k)).n ==
        (AtomSep.subPState (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k)).v)) = false) :
    tag ≤ k := by
  have hz : (AtomSep.subPState (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k)).z =
      (BitVec.ofNat 32 tag == BitVec.ofNat 32 k) :=
    AtomSep.conditionHolds_EQ_subPState (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k)
  have hgt : ConditionHolds .GT (AtomSep.subPState (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k)) = false := by
    unfold ConditionHolds; rw [hz]; exact h
  rw [AtomSep.conditionHolds_GT_subPState] at hgt; unfold BitVec.slt at hgt
  rw [decide_eq_false_iff_not, BitVec.toInt, BitVec.toInt,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hgt
  split at hgt <;> split at hgt <;> omega

private theorem tag_cmp_eq {tag k : Nat} (ht29 : tag < 2 ^ 29) (hk : k < 16)
    (h : (BitVec.ofNat 32 tag == BitVec.ofNat 32 k) = true) :
    tag = k := by
  rw [beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact this

private theorem tag_cmp_ne_of_eq_false {tag k : Nat} (_ht29 : tag < 2 ^ 29) (_hk : k < 16)
    (h : (BitVec.ofNat 32 tag == BitVec.ofNat 32 k) = false) :
    tag ≠ k := by
  intro heq; rw [heq, beq_self_eq_true] at h; cases h

private theorem tag_cmp_ne {tag k : Nat} (_ht29 : tag < 2 ^ 29) (_hk : k < 16)
    (h : (!(BitVec.ofNat 32 tag == BitVec.ofNat 32 k)) = true) :
    tag ≠ k := by
  intro heq; rw [heq, beq_self_eq_true] at h; cases h

private theorem tag_cmp_eq_of_ne_false {tag k : Nat} (ht29 : tag < 2 ^ 29) (hk : k < 16)
    (h : (!(BitVec.ofNat 32 tag == BitVec.ofNat 32 k)) = false) :
    tag = k := by
  rw [Bool.not_eq_false', beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact this

private theorem cap_add1_ne_zero {cap : Nat} (hcap63 : cap < 2 ^ 63)
    (h : ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = false) : False := by
  rw [AtomSep.conditionHolds_NE_addPState, bne_eq_false_iff_eq] at h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at h1
  omega

/-! ## 2. VDec Loop Callee Environment (`pksmLoopCallees`) -/

private def pksmLoopCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut) : CalleeEnv :=
  calleeEnvOfList pl pksmTryFromMachCFG.symSigs [
    -- 0: decode_varint_slow (1, 2)
    fun s => ∃ bufPtrPtr slicePtr dataPtr dq bs cur st,
      s = abiCallSpec 1 2 (deserSubDecodeVarintSlowSpec L.ops subStack physOut slotsOut
        bufPtrPtr slicePtr dataPtr dq bs cur st),
    fun _ => False, -- 1: rust_alloc
    fun _ => False, -- 2: rust_dealloc
    fun _ => False, -- 3: rust_no_alloc_shim
    -- 4: DecodeError::push (5, 0)
    fun s => ∃ selfPtr dq boxPtr kindBytes cap es entry pa sa,
      s = abiCallSpec 5 0 (prostDecodeErrorPushCallSpec m.Heap m.Block selfPtr dq boxPtr kindBytes
        cap es entry pa sa (176 + Nat.max m.mallocStackNeed m.reallocStackNeed)),
    fun _ => False, -- 5: PublicKey::deserialize
    fun _ => False, -- 6: SignalMessage::try_from
    -- 7: DecodeError::from (1, 1)
    fun s => ∃ kindPtr dq kindBytes pa sa,
      s = abiCallSpec 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block kindPtr dq kindBytes
        pa sa (32 + m.mallocStackNeed)),
    fun _ => False, -- 8: IdentityKey::try_from
    fun _ => False, -- 9: drop_glue<SignalProtocolError>
    fun _ => False, -- 10: drop_glue<DecodeError>
    -- 11: skip_field (4, 1)
    fun s => ∃ wt tag bufPtrPtr slicePtr dataPtr dq bs rest curLen st,
      s = abiCallSpec 4 1 (deserSubSkipFieldSpec L.ops subStack physOut slotsOut
        wt tag bufPtrPtr slicePtr dataPtr dq bs rest curLen st),
    -- 12: bytes::merge (3, 1)
    fun s => ∃ idx wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest curLen st,
      s = abiCallSpec 3 1 (deserSubBytesMergeVecSpec L.ops bsLen subStack physOut slotsOut
        idx wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest curLen st),
    -- 13: int32::merge (3, 1)
    fun s => ∃ wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest curLen st,
      s = abiCallSpec 3 1 (deserSubInt32MergeSpec L.ops subStack physOut slotsOut
        wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest curLen st),
    fun _ => False, -- 14: Box::try_clone_from_ref_in
    fun _ => False, -- 15: Vec::into_boxed_slice
    -- 16: decode_varint_slice (3, 0)
    fun s => ∃ sretPtr dataPtr dq bs cur st,
      s = abiCallSpec 3 0 (deserSubDecodeVarintSliceSpec L.ops subStack physOut slotsOut
        sretPtr dataPtr dq bs cur st),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False
  ]

private theorem pksmLoopCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack smStack physOut slotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut)
    (hpl : ProtocolPlacementCore pl) (hwire : ProtocolExtWire onExit pl ctx m)
    (hsub : pksmSubStackNeed m smStack ≤ subStack) :
    CalleeAbiEnv onExit pksmTryFromAtom pl ctx subStack
      pksmTryFromMachCFG.symSigs (pksmLoopCallees L) pksmTryFromMachCFG.sretSyms := by
  have hnv : ∀ {sym},
      ∀ r ∈ pksmTryFromAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym →
        pl.veneerAt pksmTryFromAtom.id r.offset = none :=
    fun {_} => pksmTryFrom_noVen pl (fun off _ => hpl.no_veneers pksmTryFromAtom.id off)
  have hpush_le : 176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ subStack := by
    have := hsub
    unfold pksmSubStackNeed LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.smSubStackNeed at this
    simp only [Nat.max_def] at this ⊢
    split at this <;> split <;> omega
  have hfrom_le : 32 + m.mallocStackNeed ≤ subStack := by
    have := hpush_le; simp only [Nat.max_def] at this; split at this <;> omega
  apply calleeAbiEnv_ofList
  intro i P hget
  match i with
  | 0 =>
    cases hget
    exact calleeEntryOk_abi (symId := 0) (symName := decodeVarintSlowSym) rfl hnv
      fun _ ⟨bufPtrPtr, slicePtr, dataPtr, dq, bs, cur, st, hs⟩ =>
        ⟨_, hs, {}, Nat.le_refl _, L.decode_varint_slow_ok bufPtrPtr slicePtr dataPtr dq bs cur st⟩
  | 4 =>
    cases hget
    exact calleeEntryOk_abi (symId := 4) (symName := decodeErrorPushSym) rfl hnv
      fun _ ⟨selfPtr, dq, boxPtr, kindBytes, cap, es, entry, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hpush_le, hwire.prost_err_push_ok selfPtr dq boxPtr kindBytes cap es entry pa sa⟩
  | 7 =>
    cases hget
    exact calleeEntryOk_abi (symId := 7) (symName := decodeErrorFromKindSym) rfl hnv
      fun _ ⟨kindPtr, dq, kindBytes, pa, sa, hs⟩ =>
        ⟨_, hs, {}, hfrom_le, hwire.prost_err_from_ok kindPtr dq kindBytes pa sa⟩
  | 11 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 11) (calleeId := prostSkipFieldAtom.id) (by decide) hnv
      fun _ ⟨wt, tag, bufPtrPtr, slicePtr, dataPtr, dq, bs, rest, curLen, st, hs⟩ =>
        ⟨_, hs, {}, Nat.le_refl _, L.skip_field_ok wt tag bufPtrPtr slicePtr dataPtr dq bs rest curLen st⟩
  | 12 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 12) (calleeId := prostBytesMergeVecAtom.id) (by decide) hnv
      fun _ ⟨idx, wt, vecPtr, bufPtrPtr, slicePtr, dataPtr, dq, oldBs, bs, rest, curLen, st, hs⟩ =>
        ⟨_, hs, {}, Nat.le_refl _,
          L.bytes_merge_vec_ok idx wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest curLen st⟩
  | 13 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 13) (calleeId := prostInt32MergeAtom.id) (by decide) hnv
      fun _ ⟨wt, valPtr, bufPtrPtr, slicePtr, dataPtr, dq, oldVal, bs, rest, curLen, st, hs⟩ =>
        ⟨_, hs, {}, Nat.le_refl _, L.int32_merge_ok wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest curLen st⟩
  | 16 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 16) (calleeId := decodeVarintSliceAtom.id) (by decide) hnv
      fun _ ⟨sretPtr, dataPtr, dq, bs, cur, st, hs⟩ =>
        ⟨_, hs, {}, Nat.le_refl _, L.decode_varint_slice_ok sretPtr dataPtr dq bs cur st⟩
  | 1 | 2 | 3 | 5 | 6 | 8 | 9 | 10 | 14 | 15
  | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 =>
    cases hget; exact calleeEntryOk_data

/-! ## 3. Loop Environment & Shared Exit / Continuation IR Lemmas (`B82`, `B70`, `B9`) -/

private structure PksmLoopEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (bsLen subStack physOut slotsOut : Nat)
    (L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut) where
  spF : BitVec 64
  sretPtr : BitVec 64
  slicePtr : BitVec 64
  protoPtr : BitVec 64
  dqSlice : Dfrac
  verByte : BitVec 8
  protoBs : List (BitVec 8)
  Frame : SepProp
  hspF : spF.toNat + 608 ≤ 2 ^ 64
  hpbs_bs : protoBs.length ≤ bsLen
  hbs32 : bsLen < 2 ^ 32
  hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64

private def PksmLoopEnv.exitHook {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L) :
    VDec.IR.BlockId → List Val → SepProp → Prop :=
  fun bid args P =>
    bid = 83 ∧
    ∃ (errPtr : BitVec 64) (pOut : ProtoPreKeySignalMessage) (pa sa : Nat),
      args = [.i64 errPtr, .i64 e.sretPtr, .i64 (e.verByte.zeroExtend 64),
              .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)] ∧
      physOut ≤ pa ∧ slotsOut ≤ sa ∧
      match decodeProto e.protoBs with
      | some pModel =>
        errPtr = 0#64 ∧ pOut = pModel ∧ PksmFieldsBounded bsLen pOut ∧
        P = ptsToUninit (e.spF + 12#64) 268 ∗ ptsToUninit (e.spF + 0x118#64) 16 ∗
            PksmProtoFieldsOwn m.Block e.spF pOut ∗ ptsToUninit (e.spF + 0x1a8#64) 72 ∗
            ptsTo e.protoPtr e.dqSlice e.protoBs ∗ m.Heap pa sa ∗ e.Frame
      | none =>
        errPtr ≠ 0#64 ∧
        P = ptsToUninit (e.spF + 12#64) 268 ∗ ptsToUninit (e.spF + 0x118#64) 16 ∗
            PksmProtoFieldsOwn m.Block e.spF pOut ∗ ptsToUninit (e.spF + 0x1a8#64) 72 ∗
            ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
            ptsTo e.protoPtr e.dqSlice e.protoBs ∗ m.Heap pa sa ∗ e.Frame

private abbrev PksmLoopReaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L)
    (bid : VDec.IR.BlockId) (args : List Val) (P : SepProp) : Prop :=
  IRReachesExit pksmTryFromIR (pksmLoopCallees L) (fun _ => e.spF + 12#64)
    (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) e.exitHook bid args P

private theorem pksm_b83_err_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L)
    {errPtr : BitVec 64} {pErr : ProtoPreKeySignalMessage} {pa sa : Nat}
    (hnone : decodeProto e.protoBs = none) (herrNz : errPtr ≠ 0#64)
    (hpa : physOut ≤ pa) (hsa : slotsOut ≤ sa) :
    PksmLoopReaches e 83
      [.i64 errPtr, .i64 e.sretPtr, .i64 (e.verByte.zeroExtend 64),
       .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
      (ptsToUninit (e.spF + 12#64) 268 ∗ ptsToUninit (e.spF + 0x118#64) 16 ∗
        PksmProtoFieldsOwn m.Block e.spF pErr ∗ ptsToUninit (e.spF + 0x1a8#64) 72 ∗
        ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsTo e.protoPtr e.dqSlice e.protoBs ∗ m.Heap pa sa ∗ e.Frame) := by
  refine IRReachesExit.exit_hook ⟨rfl, errPtr, pErr, pa, sa, rfl, hpa, hsa, ?_⟩
  rw [hnone]; exact ⟨herrNz, rfl⟩

private theorem pksm_b82_push_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L)
    {errPtr msgPtr msgLen fldPtr fldLen : BitVec 64}
    {pErr : ProtoPreKeySignalMessage} {pa sa : Nat}
    (hnone : decodeProto e.protoBs = none)
    (hpa128 : mallocPhysCost 128 ≤ pa) (hsa128 : mallocSlotsCost 128 ≤ sa)
    (hpaOut : physOut ≤ pa - mallocPhysCost 128) (hsaOut : slotsOut ≤ sa - mallocSlotsCost 128) :
    PksmLoopReaches e 82
      [.i64 msgPtr, .i64 msgLen, .i64 fldPtr, .i64 fldLen,
       .i64 e.sretPtr, .i64 (e.verByte.zeroExtend 64),
       .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
      (ptsToUninit (e.spF + 12#64) 268 ∗ ptsToUninit (e.spF + 0x118#64) 16 ∗
        PksmProtoFieldsOwn m.Block e.spF pErr ∗
        ptsToU64 (e.spF + 0x1a8#64) .full (e.spF + 0x118#64) ∗
        ptsToU64 (e.spF + 0x1b0#64) .full errPtr ∗ ptsToUninit (e.spF + 0x1b8#64) 56 ∗
        ProstDecodeErr0Own m.Block errPtr ∗
        ptsTo e.protoPtr e.dqSlice e.protoBs ∗ m.Heap pa sa ∗ e.Frame) := by
  ir_enter
  ir_sep_apply (prostDecodeErr0Own_peek_nz m.Block errPtr)
  ir_pure_left herrNz
  dsimp only [ProstDecodeErr0Own]
  ir_exists kindBytes
  ir_pure_left hkind
  obtain ⟨hbud, hcap4, hpaEq, hsaEq⟩ := prost_push0_budget hpa128 hsa128
  ir_call (prostDecodeErrorPushCallSpec m.Heap m.Block (e.spF + 0x1b0#64) .full errPtr kindBytes 0 []
    ⟨msgPtr, msgLen, fldPtr, fldLen⟩ pa sa (176 + Nat.max m.mallocStackNeed m.reallocStackNeed))
  · ir_steps
    ir_sep_apply (forget_u64 (e.spF + 0x1a8#64) (e.spF + 0x118#64))
    ir_sep_apply (forget_u64 (e.spF + 0x1b0#64) errPtr)
    ir_sep_apply (uninit_merge (e.spF + 0x1a8#64) 8 8 (by decide))
    ir_sep_apply (show (ptsToUninit (e.spF + 0x1a8#64) 16 ∗ ptsToUninit (e.spF + 0x1b8#64) 56) ⊢
        ptsToUninit (e.spF + 0x1a8#64) 72 by
      rw [show e.spF + 0x1b8#64 = (e.spF + 0x1a8#64) + 16#64 by bv_omega]
      exact uninit_merge (e.spF + 0x1a8#64) 16 56 (by decide))
    dsimp only [List.length_nil, List.nil_append]
    rw [hcap4, hpaEq, hsaEq]
    ir_sep_apply (prostDecodeErrorBox4_of_inner hkind (by decide : (4 : Nat) ≤ 4))
    exact IRReachesExit.conseq (by sep_perm) (pksm_b83_err_exit e (pErr := pErr) hnone herrNz hpaOut hsaOut)
  · exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨by bv_omega, rfl, rfl, rfl, rfl, hbud⟩

private theorem pksm_b70_from_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L)
    {kindTag : BitVec 64} {k : Nat} {pErr : ProtoPreKeySignalMessage} {s : L.ops.State} {rem : Nat}
    (hnone : decodeProto e.protoBs = none) (hrem : 1 ≤ rem) (hinv : L.ops.Inv s rem)
    (hkLt : k < 11) (hkEq : kindTag = speTagBaseWord + BitVec.ofNat 64 k)
    {tail40 : List (BitVec 8)} (htail40 : tail40.length = 40) :
    PksmLoopReaches e 70
      [.i64 kindTag, .i64 e.sretPtr, .i64 (e.verByte.zeroExtend 64),
       .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
      (ptsToUninit (e.spF + 12#64) 268 ∗ ptsToUninit (e.spF + 0x118#64) 16 ∗
        PksmProtoFieldsL L e.spF s pErr ∗
        ptsToUninit (e.spF + 0x1a8#64) 8 ∗
        ptsToUninit (e.spF + 0x1b0#64) 8 ∗ ptsTo (e.spF + 0x1b8#64) .full tail40 ∗
        ptsToUninit (e.spF + 0x1e0#64) 16 ∗
        ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap s ∗ e.Frame) := by
  ir_enter
  ir_sep_apply (pksmProtoFieldsL_to_own L e.spF s pErr)
  ir_sep_apply (L.exit_err_from hrem hinv)
  ir_exists pa; ir_exists sa
  ir_pure_left ⟨hpa72, hsa72, hpaOut, hsaOut⟩
  ir_steps
  have hkind_merge : (ptsToU64 (e.spF + 0x1b0#64) .full kindTag ∗ ptsTo (e.spF + 0x1b8#64) .full tail40) ⊢
      ptsTo (e.spF + 0x1b0#64) .full (leBytes64 kindTag ++ tail40) := by
    dsimp only [ptsToU64]
    rw [ptsTo_append (addr := e.spF + 0x1b0#64) (by simp [AtomSep.Pure.leBytes64_length, htail40]),
        AtomSep.Pure.leBytes64_length, show (e.spF + 0x1b0#64) + 8#64 = e.spF + 0x1b8#64 by bv_omega]
    exact Entails.rfl
  ir_sep_apply hkind_merge
  ir_call (prostDecodeErrorFromCallSpec m.Heap m.Block (e.spF + 0x1b0#64) .full
    (leBytes64 kindTag ++ tail40) pa sa (32 + m.mallocStackNeed)) with errPtr
  · ir_steps
    ir_sep_apply (prostDecodeErrorInner_peek_nz m.Block errPtr (leBytes64 kindTag ++ tail40) 0 [])
    ir_pure_left herrNz
    have hnonOwn : ProstKindNonOwning (leBytes64 kindTag ++ tail40) := by
      refine ⟨by simp [AtomSep.Pure.leBytes64_length, htail40], k, hkLt, ?_⟩
      rw [List.take_left' (by simp [AtomSep.Pure.leBytes64_length]), hkEq]
    ir_sep_apply (prostDecodeErrorBox4_of_inner hnonOwn (by decide : (0 : Nat) ≤ 4))
    ir_sep_apply (forget_ptsTo (e.spF + 0x1b0#64) (leBytes64 kindTag ++ tail40) 48
      (by simp [AtomSep.Pure.leBytes64_length, htail40]))
    ir_sep_apply (show (ptsToUninit (e.spF + 0x1a8#64) 8 ∗ ptsToUninit (e.spF + 0x1b0#64) 48 ∗
        ptsToUninit (e.spF + 0x1e0#64) 16) ⊢ ptsToUninit (e.spF + 0x1a8#64) 72 by
      rw [show e.spF + 0x1b0#64 = (e.spF + 0x1a8#64) + 8#64 by bv_omega,
          show e.spF + 0x1e0#64 = (e.spF + 0x1a8#64) + 56#64 by bv_omega, ← sepConj_assoc]
      exact Entails.trans (AtomSep.sepConj_mono_left _ (uninit_merge (e.spF + 0x1a8#64) 8 48 (by decide)))
        (uninit_merge (e.spF + 0x1a8#64) 56 16 (by decide)))
    exact IRReachesExit.conseq (by sep_perm) (pksm_b83_err_exit e (pErr := pErr) hnone herrNz hpaOut hsaOut)
  · exact ⟨_, _, _, _, _, rfl⟩
  · exact ⟨by bv_omega, by have := e.hspF; bv_omega, by simp [AtomSep.Pure.leBytes64_length, htail40], hpa72, hsa72⟩

private theorem pksm_b9_cont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L)
    {v8 : BitVec 128} {nextBs : List (BitVec 8)}
    {pNext : ProtoPreKeySignalMessage} {sNext : L.ops.State}
    (hv8 : v8.truncate 64 = 1#64)
    (hnb_le : nextBs.length ≤ e.protoBs.length)
    (hnb_drop : nextBs = e.protoBs.drop (e.protoBs.length - nextBs.length))
    (hpb_next : PksmFieldsBounded bsLen pNext)
    (hdec_next : decodeProtoLoop nextBs.length pNext nextBs = decodeProto e.protoBs)
    (hs_next : L.ops.Inv sNext nextBs.length)
    (hstep : ∀ (bNext : BitVec 8) (tlNext : List (BitVec 8)) (v8' : BitVec 128),
      nextBs = bNext :: tlNext → v8'.truncate 64 = 1#64 →
      PksmLoopReaches e 10
        [.i64 (e.spF + 0x118#64), .i64 (BitVec.ofNat 64 (bNext :: tlNext).length),
         .i64 (e.spF + 0x120#64), .i64 e.sretPtr, .v128 v8',
         .i64 1#64, .i64 (e.verByte.zeroExtend 64), .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
        (ptsToUninit (e.spF + 12#64) 268 ∗ PksmProtoFieldsL L e.spF sNext pNext ∗
          ptsToUninit (e.spF + 0x1b0#64) 64 ∗
          ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
            (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - (bNext :: tlNext).length)) (bNext :: tlNext) ∗
          ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap sNext ∗ e.Frame)) :
    PksmLoopReaches e 9
      [.i64 e.sretPtr, .i64 (e.verByte.zeroExtend 64), .v128 v8,
       .i64 1#64, .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
      (ptsToUninit (e.spF + 12#64) 268 ∗ PksmProtoFieldsL L e.spF sNext pNext ∗
        ptsToUninit (e.spF + 0x1b0#64) 64 ∗
        ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
          (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - nextBs.length)) nextBs ∗
        ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap sNext ∗ e.Frame) := by
  ir_enter
  dsimp only [ProstBufCursorOwn, SliceRefOwn]
  ir_pure_left ⟨hbp, hsl, hcur⟩
  rw [show (e.spF + 0x118#64) + 8#64 = e.spF + 0x120#64 by bv_omega]
  ir_steps
  cases nextBs with
  | nil =>
    dsimp only [List.length_nil] at hdec_next hs_next ⊢
    ir_branch hz
    · ir_enter
      ir_sep_apply (pksmProtoFieldsL_to_own L e.spF sNext pNext)
      ir_sep_apply (L.exit_ok hs_next)
      ir_exists pa; ir_exists sa; ir_pure_left ⟨hpa, hsa⟩
      ir_sep_apply (forget_u64 (e.spF + 0x118#64) (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - 0)))
      ir_sep_apply (forget_u64 (e.spF + 0x120#64) 0#64)
      ir_sep_apply (show (ptsToUninit (e.spF + 0x118#64) 8 ∗ ptsToUninit (e.spF + 0x120#64) 8) ⊢
          ptsToUninit (e.spF + 0x118#64) 16 by
        rw [show e.spF + 0x120#64 = (e.spF + 0x118#64) + 8#64 by bv_omega]
        exact uninit_merge (e.spF + 0x118#64) 8 8 (by decide))
      ir_sep_apply (forget_u64 (e.spF + 0x1a8#64) (e.spF + 0x118#64))
      ir_sep_apply (show (ptsToUninit (e.spF + 0x1a8#64) 8 ∗ ptsToUninit (e.spF + 0x1b0#64) 64) ⊢
          ptsToUninit (e.spF + 0x1a8#64) 72 by
        rw [show e.spF + 0x1b0#64 = (e.spF + 0x1a8#64) + 8#64 by bv_omega]
        exact uninit_merge (e.spF + 0x1a8#64) 8 64 (by decide))
      have hex : PksmLoopReaches e 83
          [.i64 0#64, .i64 e.sretPtr, .i64 (e.verByte.zeroExtend 64),
           .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
          (ptsToUninit (e.spF + 12#64) 268 ∗ ptsToUninit (e.spF + 0x118#64) 16 ∗
            PksmProtoFieldsOwn m.Block e.spF pNext ∗ ptsToUninit (e.spF + 0x1a8#64) 72 ∗
            ptsTo e.protoPtr e.dqSlice e.protoBs ∗ m.Heap pa sa ∗ e.Frame) :=
        IRReachesExit.exit_hook ⟨rfl, 0#64, pNext, pa, sa, rfl, hpa, hsa, by
          rw [← hdec_next]; exact ⟨rfl, rfl, hpb_next, rfl⟩⟩
      exact IRReachesExit.conseq (by sep_perm) hex
    · cases hz
  | cons bNext tlNext =>
    ir_branch hz
    · exfalso
      rw [beq_iff_eq] at hz
      have hlen64 : (bNext :: tlNext).length < 2 ^ 64 := by
        have := e.hpbs_bs; have := e.hbs32; omega
      have ht := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at ht
      simp at ht
    · have hrep : (ptsToU64 (e.spF + 0x1a8#64) .full (e.spF + 0x118#64) ∗
          ptsToU64 (e.spF + 0x118#64) .full (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - (bNext :: tlNext).length)) ∗
          ptsToU64 (e.spF + 0x120#64) .full (BitVec.ofNat 64 (bNext :: tlNext).length)) ⊢
          ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
            (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - (bNext :: tlNext).length)) (bNext :: tlNext) := by
        dsimp only [ProstBufCursorOwn, SliceRefOwn]
        rw [show (e.spF + 0x118#64) + 8#64 = e.spF + 0x120#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨hbp, hsl, hcur⟩ Entails.rfl
      rw [show (e.spF + 0x118#64) + 8#64 = e.spF + 0x120#64 by bv_omega]
      exact IRReachesExit.conseq (by sep_rw [hrep]; sep_perm) (hstep bNext tlNext v8 rfl hv8)

/-! ## 4. Shared Field-Merge Dispatch (`B18..B63`) -/

private theorem pksm_optVec_prep_none {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (idx : Fin 4) (s : L.ops.State) (slot : BitVec 64)
    (hcap : L.ops.capEq idx s 0) (hbnd : slot.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 slot .full 0#64 ∗ ptsToU64 (slot + 8#64) .full 1#64 ∗ ptsToU64 (slot + 16#64) .full 0#64) ⊢
      L.ops.VecSlot idx s slot [] := by
  have hm : (ptsToU64 slot .full 0#64 ∗ ptsToU64 (slot + 8#64) .full 1#64) =
      ptsTo slot .full (leBytes64 0#64 ++ leBytes64 1#64) := by
    dsimp only [ptsToU64]
    rw [ptsTo_append (addr := slot) (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]
  rw [← sepConj_assoc, hm]
  exact L.vecSlot_zero_init idx s slot hcap hbnd

private abbrev PksmOkB9 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L)
    (tag : Nat) (wt : WireType) (rest : List (BitVec 8))
    (pCur : ProtoPreKeySignalMessage) : Prop :=
  ∀ {pNext : ProtoPreKeySignalMessage} {sNext : L.ops.State} {nextBs : List (BitVec 8)}
    {v8' : BitVec 128},
    v8'.truncate 64 = 1#64 →
    mergeProtoField pCur tag wt rest = some (pNext, nextBs) →
    nextBs.length ≤ e.protoBs.length →
    nextBs = e.protoBs.drop (e.protoBs.length - nextBs.length) →
    L.ops.Inv sNext nextBs.length →
    PksmLoopReaches e 9
      [.i64 e.sretPtr, .i64 (e.verByte.zeroExtend 64), .v128 v8',
       .i64 1#64, .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
      (ptsToUninit (e.spF + 12#64) 268 ∗ PksmProtoFieldsL L e.spF sNext pNext ∗
        ptsToUninit (e.spF + 0x1b0#64) 64 ∗
        ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
          (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - nextBs.length)) nextBs ∗
        ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap sNext ∗ e.Frame)

private theorem pksm_b62_skip {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L)
    {key : BitVec 64} {v8 : BitVec 128} {cur rest : List (BitVec 8)}
    {wt : WireType} {tag : Nat} {pCur : ProtoPreKeySignalMessage} {s : L.ops.State}
    (hv8 : v8.truncate 64 = 1#64)
    (hwt_tr8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htag64 : (key.truncate 32 >>> 3).zeroExtend 64 = BitVec.ofNat 64 tag)
    (htag29 : tag < 2 ^ 29) (hge9 : 9 ≤ tag)
    (hrest_lt : rest.length < cur.length) (hrest_le : rest.length ≤ e.protoBs.length)
    (hrest_drop : rest = e.protoBs.drop (e.protoBs.length - rest.length))
    (hs_inv : L.ops.Inv s cur.length)
    (hstep_eq : decodeProto e.protoBs =
      match mergeProtoField pCur tag wt rest with
      | none => none
      | some (p', nextBs) => decodeProtoLoop (cur.length - 1) p' nextBs)
    (hok_b9 : PksmOkB9 e tag wt rest pCur) :
    PksmLoopReaches e 62
      [.i64 (key &&& 7#64), .i64 ((key.truncate 32 >>> 3).zeroExtend 64),
       .i64 e.sretPtr, .i64 (e.verByte.zeroExtend 64), .v128 v8,
       .i64 1#64, .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
      (ptsToUninit (e.spF + 12#64) 268 ∗ PksmProtoFieldsL L e.spF s pCur ∗
        ptsToUninit (e.spF + 0x1b0#64) 64 ∗
        ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
          (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - rest.length)) rest ∗
        ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap s ∗ e.Frame) := by
  ir_enter
  have hmf_skip : mergeProtoField pCur tag wt rest =
      (skipField (2 * rest.length + 2) recursionLimit tag wt rest).map fun nb => (pCur, nb) := by
    obtain ⟨n, htag_eq⟩ : ∃ n, tag = n + 9 := ⟨tag - 9, by omega⟩
    rw [htag_eq]; unfold mergeProtoField; rfl
  ir_call (deserSubSkipFieldSpec L.ops subStack physOut slotsOut wt tag
    (e.spF + 0x1a8#64) (e.spF + 0x118#64) e.protoPtr e.dqSlice e.protoBs rest cur.length s) with errPtr
  · cases hsf : skipField (2 * rest.length + 2) recursionLimit tag wt rest with
    | some nextBs =>
      dsimp only [deserSubSkipFieldSpec]
      ir_pure_left ⟨herr0, hnb_le, hnb_drop⟩; ir_steps; ir_branch hbz
      · have hmf : mergeProtoField pCur tag wt rest = some (pCur, nextBs) := by
          rw [hmf_skip, hsf]; rfl
        have hnb_lt := Nat.lt_of_le_of_lt (pksm_mergeField_suffix_only hmf).1 hrest_lt
        exact IRReachesExit.conseq (by sep_perm)
          (hok_b9 (v8_preserve_trunc hv8) hmf hnb_le hnb_drop (L.inv_shrink hs_inv (Nat.le_of_lt hnb_lt)))
      · exfalso; rw [herr0] at hbz; cases hbz
    | none =>
      dsimp only [deserSubSkipFieldSpec]
      ir_exists pa; ir_exists sa; ir_pure_left ⟨herrNz, hpa, hsa⟩
      ir_steps; ir_branch hbz
      · exfalso; exact herrNz (beq_iff_eq.mp hbz)
      · ir_enter; ir_enter
        have hnone : decodeProto e.protoBs = none := by rw [hstep_eq, hmf_skip, hsf]; rfl
        ir_sep_apply (pksmProtoFieldsL_to_own L e.spF s pCur)
        ir_sep_apply (prostDecodeErrorBox4_of_err0 m.Block errPtr)
        ir_sep_apply (forget_u64 (e.spF + 0x1a8#64) (e.spF + 0x118#64))
        ir_sep_apply (show (ptsToUninit (e.spF + 0x1a8#64) 8 ∗ ptsToUninit (e.spF + 0x1b0#64) 64) ⊢
            ptsToUninit (e.spF + 0x1a8#64) 72 by
          rw [show e.spF + 0x1b0#64 = (e.spF + 0x1a8#64) + 8#64 by bv_omega]
          exact uninit_merge (e.spF + 0x1a8#64) 8 64 (by decide))
        exact IRReachesExit.conseq (by sep_perm) (pksm_b83_err_exit e (pErr := pCur) hnone herrNz hpa hsa)
  · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨hwt_tr8, by
      rw [htag64]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)],
      by bv_omega, by decide, htag29, hrest_lt, hrest_le, hrest_drop,
      Nat.lt_of_le_of_lt e.hpbs_bs e.hbs32, e.hslice_bd, hs_inv⟩

private theorem pksmProtoFieldsL_to_own_unfolded {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut)
    (spF : BitVec 64) (s : L.ops.State) (p : ProtoPreKeySignalMessage) :
    (L.ops.OptVecSlot 0 s (spF + 0x128#64) p.kyberCiphertext ∗
      L.ops.OptVecSlot 1 s (spF + 0x140#64) p.baseKey ∗
      L.ops.OptVecSlot 2 s (spF + 0x158#64) p.identityKey ∗
      L.ops.OptVecSlot 3 s (spF + 0x170#64) p.message ∗
      OptU32WordAt (spF + 0x188#64) .full p.registrationId ∗
      OptU32WordAt (spF + 0x190#64) .full p.preKeyId ∗
      OptU32WordAt (spF + 0x198#64) .full p.signedPreKeyId ∗
      OptU32WordAt (spF + 0x1a0#64) .full p.kyberPreKeyId) ⊢
      PksmProtoFieldsOwn m.Block spF p :=
  pksmProtoFieldsL_to_own L spF s p

set_option hygiene false in
local macro "pksm_u32_arm" callBid:term "," off:term "," valOff:term "," field:ident "," ht:term ","
    u1:term "," f1:ident "," u2:term "," f2:ident "," u3:term "," f3:ident : tactic =>
  `(tactic| (
    have hcall : ∀ (oldV : BitVec 32) (hb8 : (e.spF + $off).toNat + 8 ≤ 2 ^ 64),
        PksmLoopReaches e $callBid
          [.i64 (key &&& 7#64), .i64 e.sretPtr, .i64 (e.verByte.zeroExtend 64), .v128 v8,
           .i64 1#64, .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
          (ptsToUninit (e.spF + 12#64) 268 ∗
            L.ops.OptVecSlot 0 s (e.spF + 0x128#64) pCur.kyberCiphertext ∗
            L.ops.OptVecSlot 1 s (e.spF + 0x140#64) pCur.baseKey ∗
            L.ops.OptVecSlot 2 s (e.spF + 0x158#64) pCur.identityKey ∗
            L.ops.OptVecSlot 3 s (e.spF + 0x170#64) pCur.message ∗
            OptU32WordAt (e.spF + $u1) .full (pCur.$f1) ∗
            OptU32WordAt (e.spF + $u2) .full (pCur.$f2) ∗
            OptU32WordAt (e.spF + $u3) .full (pCur.$f3) ∗
            ptsToU32 (e.spF + $off) .full 1#32 ∗ ptsToU32 (e.spF + $valOff) .full oldV ∗
            ptsToUninit (e.spF + 0x1b0#64) 64 ∗
            ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
              (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - rest.length)) rest ∗
            ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap s ∗ e.Frame) := by
      intro oldV hb8; ir_enter
      ir_call (deserSubInt32MergeSpec L.ops subStack physOut slotsOut wt
        (e.spF + $valOff) (e.spF + 0x1a8#64) (e.spF + 0x118#64) e.protoPtr e.dqSlice
        oldV e.protoBs rest cur.length s) with errPtr
      · cases hm : mergeUint32 wt rest with
        | some vr =>
          dsimp only; obtain ⟨v, nextBs⟩ := vr
          ir_pure_left ⟨herr0, hnb_le, hnb_drop⟩; ir_steps; ir_branch hz <;> first
          | (exfalso; rw [herr0] at hz; revert hz; decide)
          | (let pNext : ProtoPreKeySignalMessage := { pCur with $field:ident := some v }
             have hmf : mergeProtoField pCur tag wt rest = some (pNext, nextBs) := by
               rw [$ht:term]; unfold mergeProtoField; rw [hm]; rfl
             have hnb_lt := Nat.lt_of_le_of_lt (pksm_mergeField_suffix_only hmf).1 hrest_lt
             ir_sep_apply (optU32_some_repack (e.spF + $off) v hb8)
             exact IRReachesExit.conseq (by unfold PksmProtoFieldsL; dsimp only [pNext]; sep_perm)
               (hok_b9 (v8_preserve_trunc hv8) hmf hnb_le hnb_drop (L.inv_shrink hs_inv (Nat.le_of_lt hnb_lt))))
        | none =>
          dsimp only
          ir_exists pa; ir_exists sa; ir_pure_left ⟨hpa128, hsa128, hpaOut, hsaOut⟩
          ir_sep_apply (prostDecodeErr0Own_peek_nz m.Block errPtr); ir_pure_left herrNz
          ir_steps; ir_branch hz <;> first
          | (exfalso; exact herrNz (by first | exact beq_iff_eq.mp hz | exact bne_eq_false_iff_eq.mp hz))
          | (ir_enter
             let pErr : ProtoPreKeySignalMessage := { pCur with $field:ident := some oldV }
             have hnone : decodeProto e.protoBs = none := by
               rw [hstep_eq, $ht:term]; unfold mergeProtoField; rw [hm]; rfl
             ir_sep_apply (optU32_some_repack (e.spF + $off) oldV hb8)
             ir_sep_apply (uninit_split (e.spF + 0x1b0#64) 8 56 (by decide))
             ir_sep_apply (show ptsToUninit ((e.spF + 0x1b0#64) + 8#64) 56 ⊢ ptsToUninit (e.spF + 0x1b8#64) 56 by
               rw [show (e.spF + 0x1b0#64) + 8#64 = e.spF + 0x1b8#64 by bv_omega]; exact Entails.rfl)
             first
             | (ir_steps; ir_enter; exact IRReachesExit.conseq (by
                  have hpf := pksmProtoFieldsL_to_own_unfolded L e.spF s pErr
                  dsimp only [pErr] at hpf ⊢; sep_rw [hpf]; sep_perm)
                  (pksm_b82_push_err e (errPtr := errPtr) (pErr := pErr) hnone hpa128 hsa128 hpaOut hsaOut))
             | (ir_enter; ir_steps; exact IRReachesExit.conseq (by
                  have hpf := pksmProtoFieldsL_to_own_unfolded L e.spF s pErr
                  dsimp only [pErr] at hpf ⊢; sep_rw [hpf]; sep_perm)
                  (pksm_b82_push_err e (errPtr := errPtr) (pErr := pErr) hnone hpa128 hsa128 hpaOut hsaOut)))
      · exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
      · exact ⟨hwt_tr8, by bv_omega, by bv_omega,
          by have := e.hspF; bv_omega, hrest_lt, hrest_le, hrest_drop,
          Nat.lt_of_le_of_lt e.hpbs_bs e.hbs32, e.hslice_bd, hs_inv⟩
    ir_enter; unfold PksmProtoFieldsL
    cases hopt : pCur.$field with
    | none =>
      ir_sep_apply (optU32_none_unpack (e.spF + $off))
      ir_exists oldBs; ir_pure_left ⟨hb8, hlen4⟩; ir_steps; ir_branch hb1
      · exfalso; revert hb1; decide
      · ir_enter; ir_sep_apply (optU32_merge_uninit (e.spF + $off) oldBs hlen4)
        ir_steps; rw [hv8]; ir_sep_rw [optU32_d1_split (e.spF + $off)]
        exact IRReachesExit.conseq (by sep_perm) (hcall 0#32 hb8)
    | some oldV =>
      ir_sep_apply (optU32_some_unpack (e.spF + $off) oldV)
      ir_pure_left hb8; ir_steps; ir_branch hb1
      · exact IRReachesExit.conseq (by sep_perm) (hcall oldV hb8)
      · exfalso; revert hb1; decide))

set_option hygiene false in
local macro "pksm_vec_arm" callBid:term "," idx:term "," off:term "," field:ident "," ht:term ","
    i1:term "," o1:term "," f1:ident "," i2:term "," o2:term "," f2:ident "," i3:term "," o3:term "," f3:ident : tactic =>
  `(tactic| (
    have hcall : ∀ (oldBs : List (BitVec 8)),
        PksmLoopReaches e $callBid
          [.i64 (key &&& 7#64), .i64 e.sretPtr, .i64 (e.verByte.zeroExtend 64), .v128 v8,
           .i64 1#64, .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
          (ptsToUninit (e.spF + 12#64) 268 ∗
            L.ops.VecSlot $idx s (e.spF + $off) oldBs ∗
            L.ops.OptVecSlot $i1 s (e.spF + $o1) (pCur.$f1) ∗
            L.ops.OptVecSlot $i2 s (e.spF + $o2) (pCur.$f2) ∗
            L.ops.OptVecSlot $i3 s (e.spF + $o3) (pCur.$f3) ∗
            OptU32WordAt (e.spF + 0x188#64) .full pCur.registrationId ∗
            OptU32WordAt (e.spF + 0x190#64) .full pCur.preKeyId ∗
            OptU32WordAt (e.spF + 0x198#64) .full pCur.signedPreKeyId ∗
            OptU32WordAt (e.spF + 0x1a0#64) .full pCur.kyberPreKeyId ∗
            ptsToUninit (e.spF + 0x1b0#64) 64 ∗
            ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
              (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - rest.length)) rest ∗
            ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap s ∗ e.Frame) := by
      intro oldBs; ir_enter
      ir_call (deserSubBytesMergeVecSpec L.ops bsLen subStack physOut slotsOut $idx wt
        (e.spF + $off) (e.spF + 0x1a8#64) (e.spF + 0x118#64) e.protoPtr e.dqSlice
        oldBs e.protoBs rest cur.length s) with errPtr
      · cases hm : mergeBytes wt rest with
        | some vr =>
          dsimp only; obtain ⟨valBs, nextBs⟩ := vr
          ir_exists s'; ir_pure_left ⟨herr0, hs'_inv, hother, hnb_le, hnb_drop⟩
          ir_steps; ir_branch hz
          · let pNext : ProtoPreKeySignalMessage := { pCur with $field:ident := some valBs }
            have hmf : mergeProtoField pCur tag wt rest = some (pNext, nextBs) := by
              rw [$ht:term]; unfold mergeProtoField; rw [hm]; rfl
            ir_sep_apply (L.vecSlot_to_opt_some $idx s' (e.spF + $off) valBs)
            rw [hother $i1 (by decide), hother $i2 (by decide), hother $i3 (by decide)]
            exact IRReachesExit.conseq (by unfold PksmProtoFieldsL; dsimp only [pNext]; sep_perm)
              (hok_b9 (v8_preserve_trunc hv8) hmf hnb_le hnb_drop hs'_inv)
          · exfalso; rw [herr0] at hz; cases hz
        | none =>
          dsimp only
          ir_exists pa; ir_exists sa; ir_pure_left ⟨hpa128, hsa128, hpaOut, hsaOut⟩
          ir_sep_apply (prostDecodeErr0Own_peek_nz m.Block errPtr); ir_pure_left herrNz
          ir_steps; ir_branch hz
          · exfalso; exact herrNz (beq_iff_eq.mp hz)
          · ir_enter; ir_enter
            ir_sep_apply (uninit_split (e.spF + 0x1b0#64) 8 56 (by decide)); ir_steps
            let pErr : ProtoPreKeySignalMessage := { pCur with $field:ident := some oldBs }
            have hnone : decodeProto e.protoBs = none := by
              rw [hstep_eq, $ht:term]; unfold mergeProtoField; rw [hm]; rfl
            ir_sep_apply (L.optVecSlot_to_own $i1 s (e.spF + $o1) (pCur.$f1))
            ir_sep_apply (L.optVecSlot_to_own $i2 s (e.spF + $o2) (pCur.$f2))
            ir_sep_apply (L.optVecSlot_to_own $i3 s (e.spF + $o3) (pCur.$f3))
            ir_sep_apply (show ptsToUninit ((e.spF + 0x1b0#64) + 8#64) 56 ⊢ ptsToUninit (e.spF + 0x1b8#64) 56 by
              rw [show (e.spF + 0x1b0#64) + 8#64 = e.spF + 0x1b8#64 by bv_omega]; exact Entails.rfl)
            first
            | exact IRReachesExit.conseq
                (by unfold PksmProtoFieldsOwn; dsimp only [pErr, OptVecU8Own]; sep_perm)
                (pksm_b82_push_err e (errPtr := errPtr) (pErr := pErr) hnone hpa128 hsa128 hpaOut hsaOut)
            | (ir_enter; exact IRReachesExit.conseq
                (by unfold PksmProtoFieldsOwn; dsimp only [pErr, OptVecU8Own]; sep_perm)
                (pksm_b82_push_err e (errPtr := errPtr) (pErr := pErr) hnone hpa128 hsa128 hpaOut hsaOut))
      · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
      · exact ⟨hwt_tr8, by bv_omega, by bv_omega,
          hrest_lt, hrest_le, hrest_drop, e.hpbs_bs, e.hbs32, e.hslice_bd, hs_inv⟩
    ir_enter; unfold PksmProtoFieldsL
    cases hopt : pCur.$field with
    | none =>
      ir_sep_apply (L.optVecSlot_none_unpack $idx s (e.spF + $off))
      ir_exists t1; ir_exists t2; ir_pure_left ⟨hcap0, hb24, ht1, ht2⟩
      ir_steps; ir_branch hne
      · exfalso; revert hne; decide
      · ir_enter
        ir_sep_apply (forget_u64 (e.spF + $off) vecNoneNicheWord)
        ir_sep_apply (forget_ptsTo ((e.spF + $off) + 8#64) t1 8 ht1)
        ir_sep_apply (forget_ptsTo ((e.spF + $off) + 16#64) t2 8 ht2)
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ir_steps
        ir_sep_apply (pksm_optVec_prep_none $idx s (e.spF + $off) hcap0 hb24)
        exact IRReachesExit.conseq (by sep_perm) (hcall [])
    | some oldBs =>
      ir_sep_apply (L.optVecSlot_some_unpack $idx s (e.spF + $off) oldBs)
      ir_exists cap; ir_pure_left ⟨hcap63, hcapEq⟩
      ir_steps; ir_branch hne
      · ir_sep_apply (L.vecSlot_repack $idx s (e.spF + $off) cap oldBs hcapEq)
        exact IRReachesExit.conseq (by sep_perm) (hcall oldBs)
      · exfalso; exact cap_add1_ne_zero hcap63 hne))

private theorem pksm_b29_ge5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L)
    {key : BitVec 64} {v8 : BitVec 128} {cur rest : List (BitVec 8)}
    {wt : WireType} {tag : Nat} {pCur : ProtoPreKeySignalMessage} {s : L.ops.State}
    (hv8 : v8.truncate 64 = 1#64)
    (hwt_tr8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htag64 : (key.truncate 32 >>> 3).zeroExtend 64 = BitVec.ofNat 64 tag)
    (htag32 : ((key.truncate 32 >>> 3).zeroExtend 64).truncate 32 = BitVec.ofNat 32 tag)
    (htag29 : tag < 2 ^ 29) (hge5 : 5 ≤ tag)
    (hrest_lt : rest.length < cur.length) (hrest_le : rest.length ≤ e.protoBs.length)
    (hrest_drop : rest = e.protoBs.drop (e.protoBs.length - rest.length))
    (hs_inv : L.ops.Inv s cur.length)
    (hstep_eq : decodeProto e.protoBs =
      match mergeProtoField pCur tag wt rest with
      | none => none
      | some (p', nextBs) => decodeProtoLoop (cur.length - 1) p' nextBs)
    (hok_b9 : PksmOkB9 e tag wt rest pCur) :
    PksmLoopReaches e 29
      [.i64 ((key.truncate 32 >>> 3).zeroExtend 64), .i64 (key &&& 7#64),
       .v128 v8, .i64 1#64, .i64 e.sretPtr,
       .i64 (e.verByte.zeroExtend 64), .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
      (ptsToUninit (e.spF + 12#64) 268 ∗ PksmProtoFieldsL L e.spF s pCur ∗
        ptsToUninit (e.spF + 0x1b0#64) 64 ∗
        ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
          (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - rest.length)) rest ∗
        ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap s ∗ e.Frame) := by
  ir_enter; rw [htag32]; ir_branch hgt6
  · have hge7 := tag_cmp_gt htag29 (by decide) hgt6
    ir_enter; rw [htag32]; ir_branch heq7
    · have ht7 := tag_cmp_eq htag29 (by decide) heq7
      pksm_u32_arm 8, 0x1a0#64, 0x1a4#64, kyberPreKeyId, ht7,
        0x188#64, registrationId, 0x190#64, preKeyId, 0x198#64, signedPreKeyId
    · have hne7 := tag_cmp_ne_of_eq_false htag29 (by decide) heq7
      ir_enter; rw [htag32]; ir_branch hne8
      · exact pksm_b62_skip e hv8 hwt_tr8 htag64 htag29
          (by have := tag_cmp_ne htag29 (by decide) hne8; omega)
          hrest_lt hrest_le hrest_drop hs_inv hstep_eq hok_b9
      · have ht8 := tag_cmp_eq_of_ne_false htag29 (by decide) hne8
        pksm_vec_arm 46, 0, 0x128#64, kyberCiphertext, ht8,
          1, 0x140#64, baseKey, 2, 0x158#64, identityKey, 3, 0x170#64, message
  · have hle6 := tag_cmp_le htag29 (by decide) hgt6
    ir_enter; rw [htag32]; ir_branch heq5
    · have ht5 := tag_cmp_eq htag29 (by decide) heq5
      pksm_u32_arm 54, 0x188#64, 0x18c#64, registrationId, ht5,
        0x190#64, preKeyId, 0x198#64, signedPreKeyId, 0x1a0#64, kyberPreKeyId
    · have hne5 := tag_cmp_ne_of_eq_false htag29 (by decide) heq5
      ir_enter; rw [htag32]; ir_branch hne6
      · exfalso; have := tag_cmp_ne htag29 (by decide) hne6; omega
      · have ht6 := tag_cmp_eq_of_ne_false htag29 (by decide) hne6
        pksm_u32_arm 34, 0x198#64, 0x19c#64, signedPreKeyId, ht6,
          0x188#64, registrationId, 0x190#64, preKeyId, 0x1a0#64, kyberPreKeyId

private theorem pksm_b22_le4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L)
    {key : BitVec 64} {v8 : BitVec 128} {cur rest : List (BitVec 8)}
    {wt : WireType} {tag : Nat} {pCur : ProtoPreKeySignalMessage} {s : L.ops.State}
    (hv8 : v8.truncate 64 = 1#64)
    (hwt_tr8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htag32 : ((key.truncate 32 >>> 3).zeroExtend 64).truncate 32 = BitVec.ofNat 32 tag)
    (htag29 : tag < 2 ^ 29) (htag_pos : 1 ≤ tag) (hle4 : tag ≤ 4)
    (hrest_lt : rest.length < cur.length) (hrest_le : rest.length ≤ e.protoBs.length)
    (hrest_drop : rest = e.protoBs.drop (e.protoBs.length - rest.length))
    (hs_inv : L.ops.Inv s cur.length)
    (hstep_eq : decodeProto e.protoBs =
      match mergeProtoField pCur tag wt rest with
      | none => none
      | some (p', nextBs) => decodeProtoLoop (cur.length - 1) p' nextBs)
    (hok_b9 : PksmOkB9 e tag wt rest pCur) :
    PksmLoopReaches e 22
      [.i64 ((key.truncate 32 >>> 3).zeroExtend 64), .i64 (key &&& 7#64),
       .i64 1#64, .v128 v8, .i64 e.sretPtr,
       .i64 (e.verByte.zeroExtend 64), .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
      (ptsToUninit (e.spF + 12#64) 268 ∗ PksmProtoFieldsL L e.spF s pCur ∗
        ptsToUninit (e.spF + 0x1b0#64) 64 ∗
        ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
          (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - rest.length)) rest ∗
        ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap s ∗ e.Frame) := by
  ir_enter; rw [htag32]; ir_branch hgt2
  · have hge3 := tag_cmp_gt htag29 (by decide) hgt2
    ir_enter; rw [htag32]; ir_branch heq3
    · have ht3 := tag_cmp_eq htag29 (by decide) heq3
      pksm_vec_arm 58, 2, 0x158#64, identityKey, ht3,
        0, 0x128#64, kyberCiphertext, 1, 0x140#64, baseKey, 3, 0x170#64, message
    · have hne3 := tag_cmp_ne_of_eq_false htag29 (by decide) heq3
      ir_enter; rw [htag32]; ir_branch hne4
      · exfalso; have := tag_cmp_ne htag29 (by decide) hne4; omega
      · have ht4 := tag_cmp_eq_of_ne_false htag29 (by decide) hne4
        pksm_vec_arm 40, 3, 0x170#64, message, ht4,
          0, 0x128#64, kyberCiphertext, 1, 0x140#64, baseKey, 2, 0x158#64, identityKey
  · have hle2 := tag_cmp_le htag29 (by decide) hgt2
    ir_enter; rw [htag32]; ir_branch heq1
    · have ht1 := tag_cmp_eq htag29 (by decide) heq1
      pksm_u32_arm 50, 0x190#64, 0x194#64, preKeyId, ht1,
        0x188#64, registrationId, 0x198#64, signedPreKeyId, 0x1a0#64, kyberPreKeyId
    · have hne1 := tag_cmp_ne_of_eq_false htag29 (by decide) heq1
      ir_enter; rw [htag32]; ir_branch hne2
      · exfalso; have := tag_cmp_ne htag29 (by decide) hne2; omega
      · have ht2 := tag_cmp_eq_of_ne_false htag29 (by decide) hne2
        pksm_vec_arm 27, 1, 0x140#64, baseKey, ht2,
          0, 0x128#64, kyberCiphertext, 2, 0x158#64, identityKey, 3, 0x170#64, message

private theorem pksm_b18_dispatch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L)
    {key : BitVec 64} {v8 : BitVec 128} {cur rest : List (BitVec 8)}
    {pCur : ProtoPreKeySignalMessage} {s : L.ops.State}
    (hv8 : v8.truncate 64 = 1#64)
    (hdv : decodeVarint cur = some (key, rest))
    (hcur_pos : 1 ≤ cur.length) (hrest_lt : rest.length < cur.length)
    (hrest_le : rest.length ≤ e.protoBs.length)
    (hrest_drop : rest = e.protoBs.drop (e.protoBs.length - rest.length))
    (hp_bnd : PksmFieldsBounded bsLen pCur)
    (hdec_eq : decodeProtoLoop cur.length pCur cur = decodeProto e.protoBs)
    (hs_inv : L.ops.Inv s cur.length)
    (hih : ∀ (bNext : BitVec 8) (tlNext : List (BitVec 8)) (v8' : BitVec 128)
      (pNext : ProtoPreKeySignalMessage) (sNext : L.ops.State),
      (bNext :: tlNext).length < cur.length →
      (bNext :: tlNext).length ≤ e.protoBs.length →
      bNext :: tlNext = e.protoBs.drop (e.protoBs.length - (bNext :: tlNext).length) →
      PksmFieldsBounded bsLen pNext →
      decodeProtoLoop (bNext :: tlNext).length pNext (bNext :: tlNext) = decodeProto e.protoBs →
      L.ops.Inv sNext (bNext :: tlNext).length →
      v8'.truncate 64 = 1#64 →
      PksmLoopReaches e 10
        [.i64 (e.spF + 0x118#64), .i64 (BitVec.ofNat 64 (bNext :: tlNext).length),
         .i64 (e.spF + 0x120#64), .i64 e.sretPtr, .v128 v8',
         .i64 1#64, .i64 (e.verByte.zeroExtend 64), .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
        (ptsToUninit (e.spF + 12#64) 268 ∗ PksmProtoFieldsL L e.spF sNext pNext ∗
          ptsToUninit (e.spF + 0x1b0#64) 64 ∗
          ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
            (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - (bNext :: tlNext).length)) (bNext :: tlNext) ∗
          ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap sNext ∗ e.Frame)) :
    PksmLoopReaches e 18
      [.i64 key, .i64 e.sretPtr, .v128 v8, .i64 1#64,
       .i64 (e.verByte.zeroExtend 64), .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
      (ptsToUninit (e.spF + 12#64) 268 ∗ PksmProtoFieldsL L e.spF s pCur ∗
        ptsToUninit (e.spF + 0x1b0#64) 64 ∗
        ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
          (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - rest.length)) rest ∗
        ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap s ∗ e.Frame) := by
  have hcur_cons : ∃ b0 tl, cur = b0 :: tl := by
    cases cur with | nil => simp at hcur_pos | cons b0 tl => exact ⟨b0, tl, rfl⟩
  have hcur_eq_step : ∀ tag wt, decodeKey cur = some ((tag, wt), rest) →
      decodeProtoLoop cur.length pCur cur =
        match mergeProtoField pCur tag wt rest with
        | none => none
        | some (p', nextBs) => decodeProtoLoop (cur.length - 1) p' nextBs := by
    intro tag wt hdk; obtain ⟨b0, tl, rfl⟩ := hcur_cons
    simp only [List.length_cons, decodeProtoLoop, hdk, Nat.add_sub_cancel]; rfl
  have hcur_err_none : decodeKey cur = none → decodeProto e.protoBs = none := by
    intro hdk; obtain ⟨b0, tl, rfl⟩ := hcur_cons
    rw [← hdec_eq]; simp [decodeProtoLoop, hdk]
  have hforget_cursor :
      ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
        (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - rest.length)) rest ⊢
      |==> (ptsToUninit (e.spF + 0x1a8#64) 8 ∗ ptsToUninit (e.spF + 0x118#64) 16) := by
    dsimp only [ProstBufCursorOwn, SliceRefOwn]
    refine pure_sepConj_elim_left fun _ => ?_
    rw [show (e.spF + 0x118#64) + 8#64 = e.spF + 0x120#64 by bv_omega]
    have h1 := forget_u64 (e.spF + 0x1a8#64) (e.spF + 0x118#64)
    have h2 := forget_u64 (e.spF + 0x118#64) (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - rest.length))
    have h3 := forget_u64 (e.spF + 0x120#64) (BitVec.ofNat 64 rest.length)
    have h23 : (ptsToU64 (e.spF + 0x118#64) .full (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - rest.length)) ∗
        ptsToU64 (e.spF + 0x120#64) .full (BitVec.ofNat 64 rest.length)) ⊢
        |==> ptsToUninit (e.spF + 0x118#64) 16 := by
      refine Entails.trans (AtomSep.sepConj_mono h2 h3) (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_))
      rw [show e.spF + 0x120#64 = (e.spF + 0x118#64) + 8#64 by bv_omega]
      exact uninit_merge (e.spF + 0x118#64) 8 8 (by decide)
    exact Entails.trans (AtomSep.sepConj_mono h1 h23) (AtomSep.bupd_sepConj _ _)
  ir_enter
  ir_branch hhi
  · -- `B67` (`key ≥ 2^32`) → `B70`
    have hge32 : 2 ^ 32 ≤ key.toNat := by
      have hne : (key >>> 32 == 0#64) = false := by simpa [bne_iff_ne, beq_iff_eq] using hhi
      by_contra hlt; push Not at hlt
      have ht := (key_hi32_iff key).mpr hlt
      rw [ht] at hne; cases hne
    have hnone : decodeProto e.protoBs = none := hcur_err_none (decodeKey_none_of_ge32 hdv hge32)
    ir_enter
    ir_sep_apply (uninit_split (e.spF + 0x1b0#64) 8 56 (by decide))
    ir_sep_apply (uninit_split (e.spF + 0x1b8#64) 8 48 (by decide))
    ir_sep_apply (uninit_split (e.spF + 0x1c0#64) 32 16 (by decide))
    ir_sep_apply (show ptsToUninit ((e.spF + 0x1c0#64) + 32#64) 16 ⊢ ptsToUninit (e.spF + 0x1e0#64) 16 by
      rw [show (e.spF + 0x1c0#64) + 32#64 = e.spF + 0x1e0#64 by bv_omega]; exact Entails.rfl)
    ir_steps
    ir_sep_apply hforget_cursor
    refine IRReachesExit.conseq (by sep_perm)
      (IRReachesExit.materialize_uninit (e.spF + 0x1c0#64) 32 fun pad32 hpad32 => ?_)
    have htail : (ptsToU64 (e.spF + 0x1b8#64) .full key ∗ ptsTo (e.spF + 0x1c0#64) .full pad32) ⊢
        ptsTo (e.spF + 0x1b8#64) .full (leBytes64 key ++ pad32) := by
      dsimp only [ptsToU64]
      rw [ptsTo_append (addr := e.spF + 0x1b8#64) (by simp [AtomSep.Pure.leBytes64_length, hpad32]),
          AtomSep.Pure.leBytes64_length, show (e.spF + 0x1b8#64) + 8#64 = e.spF + 0x1c0#64 by bv_omega]
      exact Entails.rfl
    exact IRReachesExit.conseq (by sep_rw [htail]; sep_perm)
      (pksm_b70_from_err e (pErr := pCur) (tail40 := leBytes64 key ++ pad32) hnone hcur_pos hs_inv (k := 4) (by decide) (by decide)
        (by simp [AtomSep.Pure.leBytes64_length, hpad32]))
  · -- `B19` (`key < 2^32`): check wire type `< 6`
    have hk32 : key.toNat < 2 ^ 32 := (key_hi32_iff key).mp (by simpa [bne_eq_false_iff_eq, beq_iff_eq] using hhi)
    ir_enter
    ir_branch hwt_ge6
    · -- `B68` (`wt ≥ 6`) → `B70`
      have hge6 : 6 ≤ key.toNat % 8 := by
        change ConditionHolds .CS (AtomSep.subPState (key &&& 7#64) 6#64) = true at hwt_ge6
        unfold AtomSep.subPState at hwt_ge6
        rw [AtomSep.conditionHolds_CS_sub, decide_eq_true_eq, BitVec.le_def, key_and7_toNat] at hwt_ge6
        exact hwt_ge6
      have hnone : decodeProto e.protoBs = none := hcur_err_none (decodeKey_none_of_wt_ge6 hdv hk32 hge6)
      ir_enter
      ir_sep_apply (uninit_split (e.spF + 0x1b0#64) 8 56 (by decide))
      ir_sep_apply (uninit_split (e.spF + 0x1b8#64) 8 48 (by decide))
      ir_sep_apply (uninit_split (e.spF + 0x1c0#64) 32 16 (by decide))
      ir_sep_apply (show ptsToUninit ((e.spF + 0x1c0#64) + 32#64) 16 ⊢ ptsToUninit (e.spF + 0x1e0#64) 16 by
        rw [show (e.spF + 0x1c0#64) + 32#64 = e.spF + 0x1e0#64 by bv_omega]; exact Entails.rfl)
      ir_steps
      ir_sep_apply hforget_cursor
      refine IRReachesExit.conseq (by sep_perm)
        (IRReachesExit.materialize_uninit (e.spF + 0x1c0#64) 32 fun pad32 hpad32 => ?_)
      have htail : (ptsToU64 (e.spF + 0x1b8#64) .full (key &&& 7#64) ∗ ptsTo (e.spF + 0x1c0#64) .full pad32) ⊢
          ptsTo (e.spF + 0x1b8#64) .full (leBytes64 (key &&& 7#64) ++ pad32) := by
        dsimp only [ptsToU64]
        rw [ptsTo_append (addr := e.spF + 0x1b8#64) (by simp [AtomSep.Pure.leBytes64_length, hpad32]),
            AtomSep.Pure.leBytes64_length, show (e.spF + 0x1b8#64) + 8#64 = e.spF + 0x1c0#64 by bv_omega]
        exact Entails.rfl
      exact IRReachesExit.conseq (by sep_rw [htail]; sep_perm)
        (pksm_b70_from_err e (pErr := pCur) (tail40 := leBytes64 (key &&& 7#64) ++ pad32) hnone hcur_pos hs_inv (k := 3) (by decide) (by decide)
          (by simp [AtomSep.Pure.leBytes64_length, hpad32]))
    · -- `B20` (`wt < 6`): check tag `≠ 0`
      have hlt6 : key.toNat % 8 < 6 := by
        change ConditionHolds .CS (AtomSep.subPState (key &&& 7#64) 6#64) = false at hwt_ge6
        unfold AtomSep.subPState at hwt_ge6
        rw [AtomSep.conditionHolds_CS_sub, decide_eq_false_iff_not, BitVec.le_def, key_and7_toNat,
            show (6#64 : BitVec 64).toNat = 6 from rfl] at hwt_ge6
        omega
      obtain ⟨wt, hwt_eq, hwt_nat⟩ := wireType_ofNat_of_lt6 hlt6
      obtain ⟨htag64, htag32_raw, htag29⟩ := lsr3_w32_eq_div8 hk32
      have hwt_tr8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, key_and7_toNat, BitVec.toNat_ofNat, ← hwt_nat]
      ir_enter
      ir_branch htag0
      · -- `B69` (`tag = 0`) → `B70`
        have ht0 : key.toNat / 8 = 0 := by
          rw [htag32_raw, beq_iff_eq] at htag0
          have := congrArg BitVec.toNat htag0
          rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl,
              Nat.mod_eq_of_lt (by omega)] at this
          exact this
        have hnone : decodeProto e.protoBs = none := hcur_err_none (decodeKey_none_of_tag0 hdv hk32 hwt_eq ht0)
        ir_enter
        ir_sep_apply hforget_cursor
        ir_sep_apply (uninit_split (e.spF + 0x1b0#64) 8 56 (by decide))
        ir_sep_apply (uninit_split (e.spF + 0x1b8#64) 40 16 (by decide))
        ir_sep_apply (show ptsToUninit ((e.spF + 0x1b8#64) + 40#64) 16 ⊢ ptsToUninit (e.spF + 0x1e0#64) 16 by
          rw [show (e.spF + 0x1b8#64) + 40#64 = e.spF + 0x1e0#64 by bv_omega]; exact Entails.rfl)
        refine IRReachesExit.conseq (by sep_perm)
          (IRReachesExit.materialize_uninit (e.spF + 0x1b8#64) 40 fun pad40 hpad40 => ?_)
        exact IRReachesExit.conseq (by sep_perm)
          (pksm_b70_from_err e (pErr := pCur) (tail40 := pad40) hnone hcur_pos hs_inv (k := 5) (by decide) (by decide) hpad40)
      · -- `B21` (`tag ≥ 1`): dispatch `tag > 4` (`B29`) vs `tag ≤ 4` (`B22`)
        have htag_pos : 1 ≤ key.toNat / 8 := by
          by_contra hlt; push Not at hlt
          have ht0 : key.toNat / 8 = 0 := by omega
          rw [htag32_raw, ht0, show BitVec.ofNat 32 0 = 0#32 from rfl, beq_self_eq_true] at htag0
          cases htag0
        set tag := key.toNat / 8
        have htag32 : ((key.truncate 32 >>> 3).zeroExtend 64).truncate 32 = BitVec.ofNat 32 tag := by
          rw [htag32_raw]; bv_omega
        have hdk : decodeKey cur = some ((tag, wt), rest) := decodeKey_of_valid hdv hk32 hwt_eq htag_pos
        have hstep_eq : decodeProto e.protoBs =
            match mergeProtoField pCur tag wt rest with
            | none => none
            | some (p', nextBs) => decodeProtoLoop (cur.length - 1) p' nextBs := by
          rw [← hdec_eq]; exact hcur_eq_step tag wt hdk
        have hok_b9 : PksmOkB9 e tag wt rest pCur := by
          intro pNext sNext nextBs v8' hv8' hmf hnb_le hnb_drop hs_next
          have hst := hstep_eq; rw [hmf] at hst; dsimp only at hst
          have hnb_lt := Nat.lt_of_le_of_lt (pksm_mergeField_suffix_only hmf).1 hrest_lt
          have hpb_next := pksm_mergeField_bounded hp_bnd (Nat.le_trans hrest_le e.hpbs_bs) hmf
          have hdec_next : decodeProtoLoop nextBs.length pNext nextBs = decodeProto e.protoBs := by
            rw [CodecsPksm2a.pksm_decodeLoop_fuel_irrel nextBs.length (cur.length - 1) pNext nextBs
              (Nat.le_refl _) (by omega), ← hst]
          exact pksm_b9_cont e hv8' hnb_le hnb_drop hpb_next hdec_next hs_next fun bN tlN v8'' hcons hv8'' =>
            hih bN tlN v8'' pNext sNext (by rw [← hcons]; exact hnb_lt) (by rw [← hcons]; exact hnb_le)
              (by rw [← hcons]; exact hnb_drop) hpb_next (by rw [← hcons]; exact hdec_next)
              (by rw [← hcons]; exact hs_next) hv8''
        ir_enter; rw [htag32]; ir_branch hgt4
        · exact pksm_b29_ge5 e hv8 hwt_tr8 htag64 htag32 htag29
            (tag_cmp_gt htag29 (by decide) hgt4) hrest_lt hrest_le hrest_drop hs_inv hstep_eq hok_b9
        · exact pksm_b22_le4 e hv8 hwt_tr8 htag32 htag29 htag_pos
            (tag_cmp_le htag29 (by decide) hgt4) hrest_lt hrest_le hrest_drop hs_inv hstep_eq hok_b9

/-! ## 5. Strong-Induction IR Loop (`B10..B17`, `B64`, `B65`, `B71`) -/

private theorem slice_drop_bd {protoPtr : BitVec 64} {protoBs rest : List (BitVec 8)}
    (hrest_le : rest.length ≤ protoBs.length)
    (_hpbs64 : protoBs.length < 2 ^ 64)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64) :
    (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)).toNat + rest.length ≤ 2 ^ 64 := by
  cases rest with
  | nil => simp; exact Nat.le_of_lt (Nat.mod_lt _ (by decide))
  | cons x xs =>
    have hsub_lt : protoBs.length - (x :: xs).length < protoBs.length := by
      simp only [List.length_cons] at hrest_le ⊢; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem pksm_b14_varint_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L)
    {b0 : BitVec 8} {tl : List (BitVec 8)} {v8 : BitVec 128}
    {pCur : ProtoPreKeySignalMessage} {s : L.ops.State}
    (hbp : (e.spF + 0x1a8#64).toNat + 8 ≤ 2 ^ 64)
    (hsl : (e.spF + 0x118#64).toNat + 16 ≤ 2 ^ 64)
    (hcur_le : (b0 :: tl).length ≤ e.protoBs.length)
    (hcur_drop : b0 :: tl = e.protoBs.drop (e.protoBs.length - (b0 :: tl).length))
    (hp_bnd : PksmFieldsBounded bsLen pCur)
    (hdec_eq : decodeProtoLoop (b0 :: tl).length pCur (b0 :: tl) = decodeProto e.protoBs)
    (hs_inv : L.ops.Inv s (b0 :: tl).length)
    (hv8 : v8.truncate 64 = 1#64)
    (hcond : ∃ hne : b0 :: tl ≠ [], 11 ≤ (b0 :: tl).length ∨ ((b0 :: tl).getLast hne).getLsbD 7 = false)
    (hih_disp : ∀ (bNext : BitVec 8) (tlNext : List (BitVec 8)) (v8' : BitVec 128)
      (pNext : ProtoPreKeySignalMessage) (sNext : L.ops.State),
      (bNext :: tlNext).length < (b0 :: tl).length →
      (bNext :: tlNext).length ≤ e.protoBs.length →
      bNext :: tlNext = e.protoBs.drop (e.protoBs.length - (bNext :: tlNext).length) →
      PksmFieldsBounded bsLen pNext →
      decodeProtoLoop (bNext :: tlNext).length pNext (bNext :: tlNext) = decodeProto e.protoBs →
      L.ops.Inv sNext (bNext :: tlNext).length →
      v8'.truncate 64 = 1#64 →
      PksmLoopReaches e 10
        [.i64 (e.spF + 0x118#64), .i64 (BitVec.ofNat 64 (bNext :: tlNext).length),
         .i64 (e.spF + 0x120#64), .i64 e.sretPtr, .v128 v8',
         .i64 1#64, .i64 (e.verByte.zeroExtend 64), .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
        (ptsToUninit (e.spF + 12#64) 268 ∗ PksmProtoFieldsL L e.spF sNext pNext ∗
          ptsToUninit (e.spF + 0x1b0#64) 64 ∗
          ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
            (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - (bNext :: tlNext).length)) (bNext :: tlNext) ∗
          ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap sNext ∗ e.Frame)) :
    PksmLoopReaches e 14
      [.i64 (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - (b0 :: tl).length)),
       .i64 (BitVec.ofNat 64 (b0 :: tl).length), .i64 (e.spF + 0x120#64),
       .i64 (e.spF + 0x118#64), .i64 e.sretPtr, .i64 (e.verByte.zeroExtend 64), .v128 v8,
       .i64 1#64, .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
      (ptsToUninit (e.spF + 12#64) 268 ∗ PksmProtoFieldsL L e.spF s pCur ∗
        ptsToUninit (e.spF + 0x1b0#64) 64 ∗
        ptsToU64 (e.spF + 0x1a8#64) .full (e.spF + 0x118#64) ∗
        ptsToU64 (e.spF + 0x118#64) .full (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - (b0 :: tl).length)) ∗
        ptsToU64 (e.spF + 0x120#64) .full (BitVec.ofNat 64 (b0 :: tl).length) ∗
        ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap s ∗ e.Frame) := by
  set cur : List (BitVec 8) := b0 :: tl
  set curPtr := e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - cur.length)
  have hpbs32 : e.protoBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt e.hpbs_bs e.hbs32
  have hpbs64 : e.protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
  have hcur_pos : 1 ≤ cur.length := by simp [cur]
  have hcur64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hpbs64
  ir_enter
  ir_sep_apply (uninit_split (e.spF + 0x1b0#64) 24 40 (by decide))
  ir_call (deserSubDecodeVarintSliceSpec L.ops subStack physOut slotsOut
    (e.spF + 0x1b0#64) e.protoPtr e.dqSlice e.protoBs cur s)
  · cases hdv : decodeVarint cur with
    | some kr =>
      dsimp only [deserSubDecodeVarintSliceSpec]
      obtain ⟨key, rest⟩ := kr
      obtain ⟨hk1, hk_le, hlen_sub, hptr_add, hrest_lt, hrest_le, hrest_drop⟩ :=
        slice_varint_cursor_advance hdv hcur_le hcur_drop hpbs32
      rw [u64_0_split (e.spF + 0x1b0#64)]
      ir_steps
      ir_branch hbit0
      · exfalso; revert hbit0; decide
      · ir_enter; ir_steps; ir_branch hcc
        · exfalso
          change ConditionHolds .CC (AtomSep.subPState _ _) = true at hcc
          unfold AtomSep.subPState at hcc
          rw [AtomSep.conditionHolds_CC_sub, decide_eq_true_eq, BitVec.lt_def,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt (by omega)] at hcc
          omega
        · ir_enter; ir_steps; ir_enter; ir_steps
          ir_sep_apply (forget_u32_pair (e.spF + 0x1b0#64) 0#32 0#32)
          ir_sep_apply (forget_u64 ((e.spF + 0x1b0#64) + 8#64) key)
          ir_sep_apply (forget_u64 ((e.spF + 0x1b0#64) + 16#64) (BitVec.ofNat 64 (cur.length - rest.length)))
          ir_sep_apply (show (ptsToUninit (e.spF + 0x1b0#64) 8 ∗
              ptsToUninit ((e.spF + 0x1b0#64) + 8#64) 8 ∗
              ptsToUninit ((e.spF + 0x1b0#64) + 16#64) 8 ∗
              ptsToUninit ((e.spF + 0x1b0#64) + 24#64) 40) ⊢
              ptsToUninit (e.spF + 0x1b0#64) 64 by
            have h16 := uninit_merge (e.spF + 0x1b0#64) 8 8 (by decide)
            have h24 := uninit_merge (e.spF + 0x1b0#64) 16 8 (by decide)
            have h64 := uninit_merge (e.spF + 0x1b0#64) 24 40 (by decide)
            exact Entails.trans (by sep_perm : _ ⊢ ((ptsToUninit (e.spF + 0x1b0#64) 8 ∗
              ptsToUninit ((e.spF + 0x1b0#64) + 8#64) 8) ∗
              ptsToUninit ((e.spF + 0x1b0#64) + 16#64) 8) ∗
              ptsToUninit ((e.spF + 0x1b0#64) + 24#64) 40)
              (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.trans (AtomSep.sepConj_mono_left _ h16) h24)) h64))
          rw [hptr_add, hlen_sub]
          have hcur_repack : (ptsToU64 (e.spF + 0x1a8#64) .full (e.spF + 0x118#64) ∗
              ptsToU64 (e.spF + 0x118#64) .full (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - rest.length)) ∗
              ptsToU64 (e.spF + 0x120#64) .full (BitVec.ofNat 64 rest.length)) ⊢
              ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
                (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - rest.length)) rest := by
            dsimp only [ProstBufCursorOwn, SliceRefOwn]
            rw [show (e.spF + 0x118#64) + 8#64 = e.spF + 0x120#64 by bv_omega]
            exact pure_sepConj_intro_left ⟨hbp, hsl, slice_drop_bd hrest_le hpbs64 e.hslice_bd⟩ Entails.rfl
          exact IRReachesExit.conseq (by sep_rw [hcur_repack]; sep_perm)
            (pksm_b18_dispatch e (v8_preserve_trunc hv8) hdv hcur_pos hrest_lt hrest_le hrest_drop
              hp_bnd hdec_eq hs_inv hih_disp)
    | none =>
      dsimp only [deserSubDecodeVarintSliceSpec]
      ir_exists boxPtr; ir_exists pad8; ir_exists pa; ir_exists sa
      ir_pure_left ⟨hpad8, hboxNz, hpa, hsa⟩
      rw [u64_1_split (e.spF + 0x1b0#64)]
      ir_steps; ir_branch hbit0
      · ir_enter; ir_steps
        have hnone : decodeProto e.protoBs = none := by
          rw [← hdec_eq]; simp [cur, decodeProtoLoop, decodeKey_none_of_varint_none hdv]
        ir_sep_apply (pksmProtoFieldsL_to_own L e.spF s pCur)
        ir_sep_apply (prostDecodeErrorBox4_of_err0 m.Block boxPtr)
        ir_sep_apply (forget_u64 (e.spF + 0x118#64) curPtr)
        ir_sep_apply (forget_u64 (e.spF + 0x120#64) (BitVec.ofNat 64 cur.length))
        ir_sep_apply (show (ptsToUninit (e.spF + 0x118#64) 8 ∗ ptsToUninit (e.spF + 0x120#64) 8) ⊢
            ptsToUninit (e.spF + 0x118#64) 16 by
          rw [show e.spF + 0x120#64 = (e.spF + 0x118#64) + 8#64 by bv_omega]
          exact uninit_merge (e.spF + 0x118#64) 8 8 (by decide))
        ir_sep_apply (forget_u64 (e.spF + 0x1a8#64) (e.spF + 0x118#64))
        ir_sep_apply (forget_u32_pair (e.spF + 0x1b0#64) 1#32 0#32)
        ir_sep_apply (forget_u64 ((e.spF + 0x1b0#64) + 8#64) boxPtr)
        ir_sep_apply (forget_ptsTo ((e.spF + 0x1b0#64) + 16#64) pad8 8 hpad8)
        ir_sep_apply (show (ptsToUninit (e.spF + 0x1a8#64) 8 ∗
            ptsToUninit (e.spF + 0x1b0#64) 8 ∗
            ptsToUninit ((e.spF + 0x1b0#64) + 8#64) 8 ∗
            ptsToUninit ((e.spF + 0x1b0#64) + 16#64) 8 ∗
            ptsToUninit ((e.spF + 0x1b0#64) + 24#64) 40) ⊢
            ptsToUninit (e.spF + 0x1a8#64) 72 by
          rw [show e.spF + 0x1b0#64 = (e.spF + 0x1a8#64) + 8#64 by bv_omega,
              show ((e.spF + 0x1a8#64) + 8#64) + 8#64 = (e.spF + 0x1a8#64) + 16#64 by bv_omega,
              show ((e.spF + 0x1a8#64) + 8#64) + 16#64 = (e.spF + 0x1a8#64) + 24#64 by bv_omega,
              show ((e.spF + 0x1a8#64) + 8#64) + 24#64 = (e.spF + 0x1a8#64) + 32#64 by bv_omega]
          have h16 := uninit_merge (e.spF + 0x1a8#64) 8 8 (by decide)
          have h24 := uninit_merge (e.spF + 0x1a8#64) 16 8 (by decide)
          have h32 := uninit_merge (e.spF + 0x1a8#64) 24 8 (by decide)
          have h72 := uninit_merge (e.spF + 0x1a8#64) 32 40 (by decide)
          exact Entails.trans (by sep_perm : _ ⊢ ((((ptsToUninit (e.spF + 0x1a8#64) 8 ∗
            ptsToUninit ((e.spF + 0x1a8#64) + 8#64) 8) ∗
            ptsToUninit ((e.spF + 0x1a8#64) + 16#64) 8) ∗
            ptsToUninit ((e.spF + 0x1a8#64) + 24#64) 8) ∗
            ptsToUninit ((e.spF + 0x1a8#64) + 32#64) 40))
            (Entails.trans (AtomSep.sepConj_mono_left _ (Entails.trans (AtomSep.sepConj_mono_left _
              (Entails.trans (AtomSep.sepConj_mono_left _ h16) h24)) h32)) h72))
        exact IRReachesExit.conseq (by sep_perm) (pksm_b83_err_exit e (pErr := pCur) hnone hboxNz hpa hsa)
      · exfalso; revert hbit0; decide
  · exact ⟨_, _, _, _, _, _, rfl⟩
  · exact ⟨by bv_omega, rfl, rfl, hcond, hcur_le, hcur_drop, hpbs32, by have := e.hspF; bv_omega,
      e.hslice_bd, hs_inv⟩

private theorem pksm_b10_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    {L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut}
    (e : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L)
    (n : Nat) :
    ∀ (b0 : BitVec 8) (tl : List (BitVec 8)) (v8 : BitVec 128)
      (pCur : ProtoPreKeySignalMessage) (s : L.ops.State),
      (b0 :: tl).length = n →
      (b0 :: tl).length ≤ e.protoBs.length →
      b0 :: tl = e.protoBs.drop (e.protoBs.length - (b0 :: tl).length) →
      PksmFieldsBounded bsLen pCur →
      decodeProtoLoop (b0 :: tl).length pCur (b0 :: tl) = decodeProto e.protoBs →
      L.ops.Inv s (b0 :: tl).length →
      v8.truncate 64 = 1#64 →
      PksmLoopReaches e 10
        [.i64 (e.spF + 0x118#64), .i64 (BitVec.ofNat 64 (b0 :: tl).length),
         .i64 (e.spF + 0x120#64), .i64 e.sretPtr, .v128 v8,
         .i64 1#64, .i64 (e.verByte.zeroExtend 64), .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
        (ptsToUninit (e.spF + 12#64) 268 ∗ PksmProtoFieldsL L e.spF s pCur ∗
          ptsToUninit (e.spF + 0x1b0#64) 64 ∗
          ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
            (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - (b0 :: tl).length)) (b0 :: tl) ∗
          ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap s ∗ e.Frame) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b0 tl v8 pCur s hn hcur_le hcur_drop hp_bnd hdec_eq hs_inv hv8
    set cur : List (BitVec 8) := b0 :: tl
    have hpbs32 : e.protoBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt e.hpbs_bs e.hbs32
    have hpbs64 : e.protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
    have hcur_pos : 1 ≤ cur.length := by simp [cur]
    have hcur64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hpbs64
    have hih_disp : ∀ (bNext : BitVec 8) (tlNext : List (BitVec 8)) (v8' : BitVec 128)
        (pNext : ProtoPreKeySignalMessage) (sNext : L.ops.State),
        (bNext :: tlNext).length < cur.length →
        (bNext :: tlNext).length ≤ e.protoBs.length →
        bNext :: tlNext = e.protoBs.drop (e.protoBs.length - (bNext :: tlNext).length) →
        PksmFieldsBounded bsLen pNext →
        decodeProtoLoop (bNext :: tlNext).length pNext (bNext :: tlNext) = decodeProto e.protoBs →
        L.ops.Inv sNext (bNext :: tlNext).length →
        v8'.truncate 64 = 1#64 →
        PksmLoopReaches e 10
          [.i64 (e.spF + 0x118#64), .i64 (BitVec.ofNat 64 (bNext :: tlNext).length),
           .i64 (e.spF + 0x120#64), .i64 e.sretPtr, .v128 v8',
           .i64 1#64, .i64 (e.verByte.zeroExtend 64), .i64 e.slicePtr, .i64 (BitVec.ofNat 64 bsLen)]
          (ptsToUninit (e.spF + 12#64) 268 ∗ PksmProtoFieldsL L e.spF sNext pNext ∗
            ptsToUninit (e.spF + 0x1b0#64) 64 ∗
            ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
              (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - (bNext :: tlNext).length)) (bNext :: tlNext) ∗
            ptsTo e.protoPtr e.dqSlice e.protoBs ∗ L.ops.LoopHeap sNext ∗ e.Frame) :=
      fun bN tlN v8' pN sN hlt hle hdr hp hd hi hv =>
        ih (bN :: tlN).length (hn ▸ hlt) bN tlN v8' pN sN rfl hle hdr hp hd hi hv
    -- Expose `cur` head byte `b0` in `ptsTo e.protoPtr e.dqSlice e.protoBs`
    let curPtr := e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - cur.length)
    have hsplit_cur : ptsTo e.protoPtr e.dqSlice e.protoBs =
        (ptsTo e.protoPtr e.dqSlice (e.protoBs.take (e.protoBs.length - cur.length)) ∗
         ptsToU8 curPtr e.dqSlice b0 ∗
         ptsTo (curPtr + 1#64) e.dqSlice tl) := by
      rw [ptsTo_split_at_drop (k := e.protoBs.length - cur.length) (Nat.sub_le _ _) hpbs64,
          ← hcur_drop, ptsTo_split_head hcur64]
    ir_enter
    dsimp only [ProstBufCursorOwn, SliceRefOwn]
    ir_pure_left ⟨hbp, hsl, hcur_bd⟩
    rw [show (e.spF + 0x118#64) + 8#64 = e.spF + 0x120#64 by bv_omega]
    ir_sep_rw [hsplit_cur]
    ir_steps
    ir_branch hbit63
    · -- `B12`: `b0` has high bit set (`cur` multi-byte varint)
      ir_sep_rw [hsplit_cur.symm]
      ir_enter; ir_branch hhi10
      · -- `cur.length ≥ 11` → `B14`
        have h11 : 11 ≤ cur.length := by
          have hz : (AtomSep.subPState (BitVec.ofNat 64 cur.length) 10#64).z =
              (BitVec.ofNat 64 cur.length == 10#64) :=
            AtomSep.conditionHolds_EQ_subPState (BitVec.ofNat 64 cur.length) 10#64
          have hhi' : ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 cur.length) 10#64) = true := by
            unfold ConditionHolds; rw [hz]; exact hhi10
          unfold AtomSep.subPState at hhi'
          rw [AtomSep.conditionHolds_HI_sub, decide_eq_true_eq, BitVec.lt_def] at hhi'
          change (10#64 : BitVec 64).toNat < (BitVec.ofNat 64 cur.length).toNat at hhi'
          rw [show (10#64 : BitVec 64).toNat = 10 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hcur64] at hhi'
          omega
        exact IRReachesExit.conseq (by sep_perm)
          (pksm_b14_varint_slice e hbp hsl hcur_le hcur_drop hp_bnd hdec_eq hs_inv hv8
            ⟨List.cons_ne_nil b0 tl, Or.inl h11⟩ hih_disp)
      · -- `B13`: `cur.length ≤ 10`, inspect last byte `cur.getLast`
        have hne : cur ≠ [] := List.cons_ne_nil b0 tl
        have hsplit_last : ptsTo e.protoPtr e.dqSlice e.protoBs =
            (ptsTo e.protoPtr e.dqSlice (e.protoBs.take (e.protoBs.length - cur.length)) ∗
             ptsTo curPtr e.dqSlice cur.dropLast ∗
             ptsToU8 ((curPtr + BitVec.ofNat 64 cur.length) - 1#64) e.dqSlice (cur.getLast hne)) := by
          rw [ptsTo_split_at_drop (k := e.protoBs.length - cur.length) (Nat.sub_le _ _) hpbs64,
              ← hcur_drop, ptsTo_split_last hne hcur64]
        ir_enter
        ir_sep_rw [hsplit_last]
        ir_steps
        ir_branch hlast_bit
        · -- `B64`: `decode_varint_slow`
          ir_sep_rw [hsplit_last.symm]
          have hcur_repack : (ptsToU64 (e.spF + 0x1a8#64) .full (e.spF + 0x118#64) ∗
              ptsToU64 (e.spF + 0x118#64) .full curPtr ∗
              ptsToU64 (e.spF + 0x120#64) .full (BitVec.ofNat 64 cur.length)) ⊢
              ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64) curPtr cur := by
            dsimp only [ProstBufCursorOwn, SliceRefOwn]
            rw [show (e.spF + 0x118#64) + 8#64 = e.spF + 0x120#64 by bv_omega]
            exact pure_sepConj_intro_left ⟨hbp, hsl, hcur_bd⟩ Entails.rfl
          ir_enter
          ir_sep_apply hcur_repack
          ir_call (deserSubDecodeVarintSlowSpec L.ops subStack physOut slotsOut
            (e.spF + 0x1a8#64) (e.spF + 0x118#64) e.protoPtr e.dqSlice e.protoBs cur s) with rTag rVal
          · cases hdv : decodeVarint cur with
            | some kr =>
              dsimp only [deserSubDecodeVarintSlowSpec]
              obtain ⟨key, rest⟩ := kr
              obtain ⟨_, _, _, _, hrest_lt, _, _⟩ :=
                slice_varint_cursor_advance (protoPtr := e.protoPtr) hdv hcur_le hcur_drop hpbs32
              ir_pure_left ⟨hr0, hr1, hrest_le, hrest_drop⟩
              subst hr0; subst hr1
              ir_steps; ir_branch hb0z
              · exact IRReachesExit.conseq (by sep_perm)
                  (pksm_b18_dispatch e (v8_preserve_trunc hv8) hdv hcur_pos hrest_lt hrest_le hrest_drop
                    hp_bnd hdec_eq hs_inv hih_disp)
              · exfalso; revert hb0z; decide
            | none =>
              dsimp only [deserSubDecodeVarintSlowSpec]
              ir_exists pa; ir_exists sa; ir_pure_left ⟨hr0, hr1Nz, hpa, hsa⟩
              subst hr0
              ir_steps; ir_branch hb0z
              · exfalso; revert hb0z; decide
              · ir_enter
                have hnone : decodeProto e.protoBs = none := by
                  rw [← hdec_eq]; simp [cur, decodeProtoLoop, decodeKey_none_of_varint_none hdv]
                ir_sep_apply (pksmProtoFieldsL_to_own L e.spF s pCur)
                ir_sep_apply (prostDecodeErrorBox4_of_err0 m.Block rVal)
                dsimp only [SliceRefOwn]
                ir_sep_apply (forget_u64 (e.spF + 0x118#64) (curPtr + BitVec.ofNat 64 (min 10 cur.length)))
                ir_sep_apply (show ptsToU64 ((e.spF + 0x118#64) + 8#64) .full (BitVec.ofNat 64 (cur.length - min 10 cur.length)) ⊢
                    |==> ptsToUninit (e.spF + 0x120#64) 8 by
                  rw [show (e.spF + 0x118#64) + 8#64 = e.spF + 0x120#64 by bv_omega]
                  exact forget_u64 (e.spF + 0x120#64) _)
                ir_sep_apply (show (ptsToUninit (e.spF + 0x118#64) 8 ∗ ptsToUninit (e.spF + 0x120#64) 8) ⊢
                    ptsToUninit (e.spF + 0x118#64) 16 by
                  rw [show e.spF + 0x120#64 = (e.spF + 0x118#64) + 8#64 by bv_omega]
                  exact uninit_merge (e.spF + 0x118#64) 8 8 (by decide))
                ir_sep_apply (forget_u64 (e.spF + 0x1a8#64) (e.spF + 0x118#64))
                ir_sep_apply (show (ptsToUninit (e.spF + 0x1a8#64) 8 ∗ ptsToUninit (e.spF + 0x1b0#64) 64) ⊢
                    ptsToUninit (e.spF + 0x1a8#64) 72 by
                  rw [show e.spF + 0x1b0#64 = (e.spF + 0x1a8#64) + 8#64 by bv_omega]
                  exact uninit_merge (e.spF + 0x1a8#64) 8 64 (by decide))
                exact IRReachesExit.conseq (by sep_perm) (pksm_b83_err_exit e (pErr := pCur) hnone hr1Nz hpa hsa)
          · exact ⟨_, _, _, _, _, _, _, rfl⟩
          · exact ⟨by bv_omega, hcur_pos, hcur_le, hcur_drop, hpbs32,
              e.hslice_bd, hs_inv⟩
        · -- `B14`: last byte has bit 7 = `false`
          ir_sep_rw [hsplit_last.symm]
          have hlast_f : (cur.getLast hne).getLsbD 7 = false := by
            generalize cur.getLast hne = b at hlast_bit ⊢
            revert hlast_bit; revert b; decide
          exact IRReachesExit.conseq (by sep_perm)
            (pksm_b14_varint_slice e hbp hsl hcur_le hcur_drop hp_bnd hdec_eq hs_inv hv8
              ⟨hne, Or.inr hlast_f⟩ hih_disp)
    · -- `B11 → B17 → B18`: fast 1-byte varint (`b0.getLsbD 7 = false`)
      ir_sep_rw [hsplit_cur.symm]
      have hb0_f : b0.getLsbD 7 = false := by
        revert hbit63; generalize b0 = b; revert b; decide
      obtain ⟨hdv, hptr_add, hlen_sub, hrest_lt, hrest_le, hrest_drop⟩ :=
        fast1_cursor_advance hcur_le hcur_drop hpbs32 hb0_f
      ir_enter; ir_enter; ir_steps
      rw [hptr_add, hlen_sub]
      have hcur_repack : (ptsToU64 (e.spF + 0x1a8#64) .full (e.spF + 0x118#64) ∗
          ptsToU64 (e.spF + 0x118#64) .full (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - tl.length)) ∗
          ptsToU64 (e.spF + 0x120#64) .full (BitVec.ofNat 64 tl.length)) ⊢
          ProstBufCursorOwn (e.spF + 0x1a8#64) (e.spF + 0x118#64)
            (e.protoPtr + BitVec.ofNat 64 (e.protoBs.length - tl.length)) tl := by
        dsimp only [ProstBufCursorOwn, SliceRefOwn]
        rw [show (e.spF + 0x118#64) + 8#64 = e.spF + 0x120#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨hbp, hsl, slice_drop_bd hrest_le hpbs64 e.hslice_bd⟩ Entails.rfl
      exact IRReachesExit.conseq (by sep_rw [hcur_repack]; sep_perm)
        (pksm_b18_dispatch e hv8 hdv hcur_pos hrest_lt hrest_le hrest_drop
          hp_bnd hdec_eq hs_inv hih_disp)

/-! ## 6. Machine-Level Lifting (`pksm_decode_loop_at_0f8`) -/

private def pksmBi10 : VDec.Lift.FnBlockInHint :=
  { spOff := (-608),
    symLocs := [(.gpr 22#5, .entrySp (-312)), (.gpr 29#5, .entrySp (-96)),
      (.slot 0, .savedD .d8), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30),
      (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26),
      (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23),
      (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20),
      (.slot 13, .savedCallee .x19)],
    ssaLocs := [(.gpr 26#5, .i64), (.gpr 2#5, .i64), (.gpr 25#5, .i64), (.gpr 19#5, .i64),
      (.vreg 8#5, .v128), (.gpr 23#5, .i64), (.gpr 27#5, .i64), (.gpr 21#5, .i64),
      (.gpr 20#5, .i64)],
    hasFlags := false, dSaved := 0xfe#8 }

private def pksmBi83 : VDec.Lift.FnBlockInHint :=
  { spOff := (-608),
    symLocs := [(.gpr 29#5, .entrySp (-96)),
      (.slot 0, .savedD .d8), (.slot 2, .savedCallee .x29), (.slot 3, .savedCallee .x30),
      (.slot 4, .savedCallee .x28), (.slot 5, .savedCallee .x27), (.slot 6, .savedCallee .x26),
      (.slot 7, .savedCallee .x25), (.slot 8, .savedCallee .x24), (.slot 9, .savedCallee .x23),
      (.slot 10, .savedCallee .x22), (.slot 11, .savedCallee .x21), (.slot 12, .savedCallee .x20),
      (.slot 13, .savedCallee .x19)],
    ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 27#5, .i64),
      (.gpr 21#5, .i64), (.gpr 20#5, .i64)],
    hasFlags := false, dSaved := 0xfe#8 }

private theorem pksm_bi10_eq : pksmTryFromHints.blockIns[10]? = some pksmBi10 := by decide
private theorem pksm_bi83_eq : pksmTryFromHints.blockIns[83]? = some pksmBi83 := by decide
private theorem pksm_mb10_eq :
    pksmTryFromMachCFG.blocks[10]? = some GeneratedLean.VDec.PksmTryFromDecomp.pksmTryFrom_blk_10 := by decide
private theorem pksm_mb83_eq :
    pksmTryFromMachCFG.blocks[83]? = some GeneratedLean.VDec.PksmTryFromDecomp.pksmTryFrom_blk_83 := by decide
private def pksmLayout0 : VDec.Lift.FrameLayout :=
  { frameSize := 608, maxCalleeStack := 0, regions := pksmLayoutRegions, stackArgsBytes := 0 }

private theorem pksm_layout_eq : pksmTryFromHints.layout = pksmLayout0 := by decide
private theorem pksm_layout_fs : pksmTryFromHints.layout.frameSize = 608 := by rw [pksm_layout_eq]; rfl
private theorem pksm_layout_regs : pksmTryFromHints.layout.regions = pksmLayoutRegions := by rw [pksm_layout_eq]; rfl
private theorem pksm_layout_alloca0 :
    (VDec.Lift.FrameLayout.allocaOffAux 0 pksmTryFromHints.layout.regions).getD 0 = 12 := by
  rw [pksm_layout_eq]; decide
private theorem pksm_fn_alloca0 : irFnAlloca0 pksmTryFromIR = true := by decide

private def pksmInit10 : FnLiftState × List VDec.IR.Ty :=
  (initFnBlockState pksmLayout0 pksmBi10).get (by decide)

private def pksmSt10 : FnLiftState := pksmInit10.1
private def pksmPt10 : List VDec.IR.Ty := pksmInit10.2

private def pksmInit83 : FnLiftState × List VDec.IR.Ty :=
  (initFnBlockState pksmLayout0 pksmBi83).get (by decide)

private def pksmSt83 : FnLiftState := pksmInit83.1

private theorem pksm_init10_eq (subStack : Nat) :
    initFnBlockState { pksmTryFromHints.layout with maxCalleeStack := subStack } pksmBi10 =
      some (pksmSt10, pksmPt10) := by
  rw [pksm_layout_eq]
  change initFnBlockState pksmLayout0 pksmBi10 = some pksmInit10
  exact (Option.some_get _).symm

private theorem pksm_init83_eq (subStack : Nat) {st83 : FnLiftState} {pt83 : List VDec.IR.Ty}
    (hinit : initFnBlockState { pksmTryFromHints.layout with maxCalleeStack := subStack } pksmBi83 =
      some (st83, pt83)) : st83 = pksmSt83 := by
  rw [pksm_layout_eq] at hinit
  have h1 : initFnBlockState pksmLayout0 pksmBi83 = some (st83, pt83) := hinit
  have h2 : initFnBlockState pksmLayout0 pksmBi83 = some pksmInit83 := (Option.some_get _).symm
  rw [h1] at h2
  exact congrArg Prod.fst (Option.some.inj h2)

private theorem pksm_st10_slots : pksmSt10.slots = pksmCalleeSlots := by decide
private theorem pksm_st10_nextId : pksmSt10.nextId = 9 := by decide
private theorem pksm_st10_spOff : pksmSt10.spOff = -608 := by decide
private theorem pksm_st10_dSaved : pksmSt10.dSaved = 0xfe#8 := by decide
private theorem pksm_st10_flags : pksmSt10.flags = none := by decide
private theorem pksm_st83_dSaved : pksmSt83.dSaved = 0xfe#8 := by decide
private theorem pksm_st83_slots : pksmSt83.slots = pksmCalleeSlots := by decide

private theorem pksm_b10_fnStateRel (pl : LinkPlacement) (subStack : Nat)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr : BitVec 64) (bsLen : Nat)
    (verByte : BitVec 8) (curLen : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 608 < 2 ^ 64)
    (hs : PksmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx26 : r.x26 = spF + 0x118#64) (hx25 : r.x25 = spF + 0x120#64)
    (hx2 : r.x2 = BitVec.ofNat 64 curLen) :
    FnStateRel pl { pksmTryFromHints.layout with maxCalleeStack := subStack }
      { rb0 with sp := spF + 608#64 } pksmSt10
      [.i64 (spF + 0x118#64), .i64 (BitVec.ofNat 64 curLen),
       .i64 (spF + 0x120#64), .i64 sretPtr, .v128 r.simd.v8,
       .i64 1#64, .i64 (verByte.zeroExtend 64), .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen)].reverse
      r (pl.atomAddr pksmTryFromAtom.id) := by
  rw [pksm_layout_eq]
  rcases hs with ⟨hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx27, _, hsimd⟩
  have hsp_add : (spF + 608#64).toNat = spF.toNat + 608 := by
    rw [BitVec.toNat_add, show (608#64 : BitVec 64).toNat = 608 from rfl,
        Nat.mod_eq_of_lt hspF]
  have hspec10 := VDec.Lift.initFnBlockState_spec (pksm_init10_eq 0)
  refine {
    depth := hspec10.1
    vdepth := hspec10.2.1
    slots_len := by rw [pksm_st10_slots]; rfl
    len_eq := by rw [pksm_st10_nextId]; rfl
    sp_bound := by change 608 ≤ (spF + 608#64).toNat; omega
    sp_align := by change (spF + 608#64).toNat % 16 = 0; omega
    sp_eq := by rw [pksm_st10_spOff]; change r.sp = (spF + 608#64) + BitVec.ofInt 64 (-608); rw [hsp]; bv_omega
    sp_range := by rw [pksm_st10_spOff]; change -(Int.ofNat 608) ≤ (-608) ∧ (-608 : Int) ≤ 0; decide
    sp_off_align := by rw [pksm_st10_spOff]; decide
    d_saved := by
      rw [pksm_st10_dSaved]
      exact simdMask_fe_of_simd9To15 (rb0 := { rb0 with sp := spF + 608#64 })
        (by dsimp only [CodecsWireMsg6b.Simd9To15Eq] at hsimd ⊢; exact hsimd)
    gpr_ok := by
      intro idx sv _ hget
      rw [pksm_st10_nextId]
      rcases idx with ⟨k, hk⟩
      change pksmSt10.gpr.get k = some sv at hget
      interval_cases k <;> (try (rw [show pksmSt10.gpr.get _ = none from by decide] at hget; cases hget))
      · have hsv : sv = .ssa 1 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 (BitVec.ofNat 64 curLen) = Val.i64 r.x2; rw [hx2]
      · have hsv : sv = .ssa 3 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 sretPtr = Val.i64 r.x19; rw [hx19]
      · have hsv : sv = .ssa 8 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 (BitVec.ofNat 64 bsLen) = Val.i64 r.x20; rw [hx20]
      · have hsv : sv = .ssa 7 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 slicePtr = Val.i64 r.x21; rw [hx21]
      · have hsv : sv = .entrySp (-312) := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf], ?_⟩
        change r.x22 = (spF + 608#64) + BitVec.ofInt 64 (-312); rw [hx22]; bv_omega
      · have hsv : sv = .ssa 5 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 1#64 = Val.i64 r.x23; rw [hx23]
      · have hsv : sv = .ssa 2 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 (spF + 0x120#64) = Val.i64 r.x25; rw [hx25]
      · have hsv : sv = .ssa 0 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 (spF + 0x118#64) = Val.i64 r.x26; rw [hx26]
      · have hsv : sv = .ssa 6 .i64 := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf]; omega, ?_⟩
        change Val.i64 (verByte.zeroExtend 64) = Val.i64 r.x27; rw [hx27]
      · have hsv : sv = .entrySp (-96) := Option.some.inj (hget.symm.trans (by decide))
        subst hsv; refine ⟨by dsimp [VDec.Lift.symValWf], ?_⟩
        change r.x29 = (spF + 608#64) + BitVec.ofInt 64 (-96); rw [hx29]; bv_omega
    vreg_ok := by
      intro idx id hget
      rw [pksm_st10_nextId]
      rcases idx with ⟨k, hk⟩
      change pksmSt10.vreg.get k = some id at hget
      interval_cases k <;> (try (rw [show pksmSt10.vreg.get _ = none from by decide] at hget; cases hget))
      have hid : id = 4 := Option.some.inj (hget.symm.trans (by decide))
      subst hid; exact ⟨by decide, rfl⟩
    slots_wf := by
      intro id sv hget
      rw [pksm_st10_slots] at hget
      rw [pksm_st10_nextId]
      rcases id with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp [pksmCalleeSlots] at hget <;> subst hget <;> dsimp [VDec.Lift.symValWf]
    flags_ok := by
      intro id hget; rw [pksm_st10_flags] at hget; cases hget
  }

private theorem pksm_b83_regs (pl : LinkPlacement) (subStack : Nat)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr errPtr : BitVec 64) (bsLen : Nat)
    (verByte : BitVec 8) {st83 : FnLiftState} {pt83 : List VDec.IR.Ty}
    (hinit : initFnBlockState { pksmTryFromHints.layout with maxCalleeStack := subStack } pksmBi83 =
      some (st83, pt83))
    (hrel : FnStateRel pl { pksmTryFromHints.layout with maxCalleeStack := subStack }
      { rb0 with sp := spF + 608#64 } st83
      [.i64 errPtr, .i64 sretPtr, .i64 (verByte.zeroExtend 64), .i64 slicePtr,
       .i64 (BitVec.ofNat 64 bsLen)].reverse
      r (pl.atomAddr pksmTryFromAtom.id)) :
    PksmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte ∧ r.x24 = errPtr ∧
    st83.slots = pksmCalleeSlots := by
  have hst_eq := pksm_init83_eq subStack hinit
  subst hst_eq
  have hsp : r.sp = spF := by
    have h := hrel.sp_eq
    change r.sp = (spF + 608#64) + BitVec.ofInt 64 (-608) at h
    rw [h]; bv_omega
  have hx29 : r.x29 = spF + 0x200#64 := by
    have h := (hrel.gpr_ok 29#5 (.entrySp (-96)) (by decide) rfl).2
    change r.x29 = (spF + 608#64) + BitVec.ofInt 64 (-96) at h
    rw [h]; bv_omega
  have hx24 : r.x24 = errPtr := by
    have h := (hrel.gpr_ok 24#5 (.ssa 0 .i64) (by decide) rfl).2
    change Val.i64 errPtr = Val.i64 r.x24 at h; injection h.symm
  have hx19 : r.x19 = sretPtr := by
    have h := (hrel.gpr_ok 19#5 (.ssa 1 .i64) (by decide) rfl).2
    change Val.i64 sretPtr = Val.i64 r.x19 at h; injection h.symm
  have hx27 : r.x27 = verByte.zeroExtend 64 := by
    have h := (hrel.gpr_ok 27#5 (.ssa 2 .i64) (by decide) rfl).2
    change Val.i64 (verByte.zeroExtend 64) = Val.i64 r.x27 at h; injection h.symm
  have hx21 : r.x21 = slicePtr := by
    have h := (hrel.gpr_ok 21#5 (.ssa 3 .i64) (by decide) rfl).2
    change Val.i64 slicePtr = Val.i64 r.x21 at h; injection h.symm
  have hx20 : r.x20 = BitVec.ofNat 64 bsLen := by
    have h := (hrel.gpr_ok 20#5 (.ssa 4 .i64) (by decide) rfl).2
    change Val.i64 (BitVec.ofNat 64 bsLen) = Val.i64 r.x20 at h; injection h.symm
  have hd := hrel.d_saved
  rw [pksm_st83_dSaved] at hd
  have hsimd : CodecsWireMsg6b.Simd9To15Eq rb0 r := by
    have h := simd9To15_of_simdMask_fe hd
    dsimp only [CodecsWireMsg6b.Simd9To15Eq] at h ⊢; exact h
  exact ⟨⟨hsp, hx29, hx19, hx20, hx21, hx27, hsimd⟩, hx24, pksm_st83_slots⟩

theorem pksm_decode_loop_at_0f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen subStack physOut slotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (smStack : Nat) (verByte b0 : BitVec 8)
    (protoBs curTail : List (BitVec 8)) (pCur : ProtoPreKeySignalMessage) (s0 : L.ops.State)
    (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 608 < 2 ^ 64)
    (hsub : pksmSubStackNeed m smStack ≤ subStack)
    (hcur_le : (b0 :: curTail).length ≤ protoBs.length)
    (hcur_drop : b0 :: curTail = protoBs.drop (protoBs.length - (b0 :: curTail).length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : PksmFieldsBounded bsLen pCur)
    (hdec_eq : decodeProtoLoop (b0 :: curTail).length pCur (b0 :: curTail) = decodeProto protoBs)
    (hs0_inv : L.ops.Inv s0 (b0 :: curTail).length)
    (hs : PksmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx26 : r.x26 = spF + 0x118#64) (hx25 : r.x25 = spF + 0x120#64)
    (hx2 : r.x2 = BitVec.ofNat 64 (b0 :: curTail).length)
    (hjoin : PksmLoopJoinAt474 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen subStack
      verByte protoBs physOut slotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x0f8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF subStack ∗
        PksmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 280 ∗
        PksmProtoFieldsL L spF s0 pCur ∗ ptsToUninit (spF + 0x1b0#64) 64 ∗
        ptsToUninit (spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (spF + 0x1a8#64) (spF + 0x118#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length))
          (b0 :: curTail) ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s0 ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  let rb0' : MachineRegs := { rb0 with sp := spF + 608#64 }
  have hrb0'_sp : rb0'.sp - 608#64 = spF := by dsimp [rb0']; bv_omega
  have hrb0'_ge : 608 ≤ rb0'.sp.toNat := by
    dsimp [rb0']
    rw [Nat.mod_eq_of_lt (by omega : spF.toNat + 608 < 18446744073709551616)]
    omega
  let hints' : FnHints := { pksmTryFromHints with
    layout := { pksmTryFromHints.layout with maxCalleeStack := subStack } }
  have hdec' := checkFnDecompiled_withMaxCalleeStack subStack pksmTryFrom_decompiled
  have ⟨hmach, hlift⟩ := Bool.and_eq_true _ _ |>.mp hdec'
  have hdecGot : VDec.Lift.checkFnDecompiledGotAt pksmTryFromAtom pksmTryFromMachCFG hints' pksmTryFromIR .sysv = true :=
    Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_mono_got hmach, hlift⟩
  have hnoGot : pksmTryFromMachCFG.hasGotRelocs = false := checkFnMachAtom_noGot hmach
  have hall64' : hints'.allBlockIn64 = true := allBlockIn64_withMaxCalleeStack subStack pksmTryFrom_all64
  have hfs' : hints'.layout.frameSize = 608 := pksm_layout_fs
  have hregs' : hints'.layout.regions = pksmLayoutRegions := pksm_layout_regs
  have hab0_eq : (fun _ => spF + 12#64) 0 = allocaBaseOf hints'.layout rb0'.sp 0 := by
    unfold allocaBaseOf
    have hoff : (VDec.Lift.FrameLayout.allocaOffAux 0 hints'.layout.regions).getD 0 = 12 := pksm_layout_alloca0
    rw [hfs', hoff, show BitVec.ofNat 64 608 = 608#64 from rfl, hrb0'_sp]
  let env : PksmLoopEnv ctx m bsLen subStack physOut slotsOut L :=
    ⟨spF, sretPtr, slicePtr, protoPtr, dqSlice, verByte, protoBs, Frame,
     Nat.le_of_lt hspF, hpbs_bs, hbs32, hslice_bd⟩
  have hv8 : r.simd.v8.truncate 64 = 1#64 := hs.2.2.2.2.2.2.2.2.1
  have hir := irReachesExit_alloca0_congr hab0_eq pksm_fn_alloca0
    (pksm_b10_loop env (b0 :: curTail).length b0 curTail r.simd.v8 pCur s0
      rfl hcur_le hcur_drop hp_bnd hdec_eq hs0_inv hv8)
  have hcalleesSp : CalleeAbiEnvTailSp onExit pksmTryFromAtom pl ctx hints'.layout.maxCalleeStack
      (hints'.layout.frameSize + hints'.layout.maxCalleeStack)
      (rb0'.sp - BitVec.ofNat 64 hints'.layout.frameSize) rb0'.sp
      pksmTryFromMachCFG.symSigs (pksmLoopCallees L) pksmTryFromMachCFG.sretSyms .sysv :=
    ((pksmLoopCallees_ok L hpl hwire hsub).toTail (Nat.le_add_left _ _)).toSp _ _
  have hinit10 : initFnBlockState hints'.layout pksmBi10 = some (pksmSt10, pksmPt10) :=
    pksm_init10_eq subStack
  have hba10 : blockStackArgs hints'.layout pksmBi10 = some [] := by
    change blockStackArgs { pksmTryFromHints.layout with maxCalleeStack := subStack } pksmBi10 = some []
    rw [pksm_layout_eq]
    change blockStackArgs pksmLayout0 pksmBi10 = some []
    decide
  have hblock := liftFnBlock_reaches_sp
    (onExit := onExit) (pl := pl) (ctx := ctx) (flavor := .sysv)
    (atom := pksmTryFromAtom) (m := pksmTryFromMachCFG) (hints := hints') (fn := pksmTryFromIR)
    (callees := pksmLoopCallees L) (rb0 := rb0') (dq := .full) (stackVals := [])
    (irPost := fun _ => ⌜False⌝) (irTailPost := fun _ => ⌜False⌝)
    (exitHook := env.exitHook) (finalPost := finalPost)
    (bid := 10)
    (hctx := hcode) (hgot := gotSlotsOk_of_noGot hnoGot)
    (hdec := hdecGot) (hall64 := hall64')
    (hsp_bound := by rw [hfs']; exact hrb0'_ge)
    (hcallees := hcalleesSp)
    (hreach := hir)
    (hRetAlloca := fun _ => Entails.trans (by sep_perm : ⌜False⌝ ⊢ ⌜False⌝ ∗ emp)
      (pure_sepConj_elim_left False.elim))
    (hRetPost := fun _ _ _ _ => by
      split <;> exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim))
    (hExitHook := fun bid args P mb bin st0 pt0 bSA rb hex hmb hbin hinit _ hrel _ => by
      rcases hex with ⟨rfl, errPtr, pOut, pa, sa, rfl, hpa, hsa, hmatch⟩
      have hmb83 : mb = GeneratedLean.VDec.PksmTryFromDecomp.pksmTryFrom_blk_83 :=
        Option.some.inj (hmb.symm.trans pksm_mb83_eq)
      have hbin83 : bin = pksmBi83 := Option.some.inj (hbin.symm.trans pksm_bi83_eq)
      subst hmb83 hbin83
      have ⟨hpost, hx24, hslots83⟩ := pksm_b83_regs pl subStack rb0 rb spF sretPtr slicePtr errPtr
        bsLen verByte hinit hrel
      have hpriv := pksm_callee_of_framePrivateOwn (pl := pl) (lay := hints'.layout) (rb0 := rb0')
        (env := [.i64 errPtr, .i64 sretPtr, .i64 (verByte.zeroExtend 64), .i64 slicePtr,
          .i64 (BitVec.ofNat 64 bsLen)].reverse)
        (nextId := st0.nextId) (atomBase := pl.atomAddr pksmTryFromAtom.id)
        hfs' hregs' hslots83 hrb0'_sp
      have hcs_eq : PksmCalleeSavedArea spF rb0' = PksmCalleeSavedArea spF rb0 := by
        unfold PksmCalleeSavedArea; rfl
      rw [hcs_eq] at hpriv
      have h280 : (ptsToUninit spF 12 ∗ ptsToUninit (spF + 12#64) 268) ⊢ ptsToUninit spF 280 :=
        uninit_merge spF 12 268 (by decide)
      have hpc83 : pl.atomAddr pksmTryFromAtom.id +
          BitVec.ofNat 64 GeneratedLean.VDec.PksmTryFromDecomp.pksmTryFrom_blk_83.startOff =
          pl.atomAddr pksmTryFromAtom.id + 0x474#64 := rfl
      have hmcs83 : hints'.layout.maxCalleeStack = subStack := rfl
      rw [hpc83, hfs', hmcs83, show BitVec.ofNat 64 608 = 608#64 from rfl, hrb0'_sp]
      have hj := hjoin rb pa sa hpost hpa hsa
      cases hdec : decodeProto protoBs with
      | some pModel =>
        rw [hdec] at hmatch hj
        rcases hmatch with ⟨rfl, rfl, hpOut_bnd, rfl⟩
        exact Reaches.mono_pre (by dsimp only [env, VDec.Lift.stackArgsOwn, VDec.Lift.stackArgsOwnAux]; sep_rw [hpriv, h280]; sep_perm)
          (hj hx24 hpOut_bnd)
      | none =>
        rw [hdec] at hmatch hj
        rcases hmatch with ⟨herrNz, rfl⟩
        exact Reaches.mono_pre (by dsimp only [env, VDec.Lift.stackArgsOwn, VDec.Lift.stackArgsOwnAux]; rw [hx24]; sep_rw [hpriv, h280]; sep_perm)
          (hj (by rw [hx24]; exact herrNz) pOut))
    (hmb := pksm_mb10_eq)
    (hbin := pksm_bi10_eq)
    (hinit := hinit10)
    (hba := hba10)
    (hrel := pksm_b10_fnStateRel pl subStack rb0 r spF sretPtr slicePtr bsLen verByte (b0 :: curTail).length
      hsp_al hspF hs hx26 hx25 hx2)
    (hsa := ⟨by dsimp only [hints', VDec.Lift.FrameLayout.numStackArgs]; rw [pksm_layout_eq]; rfl,
      fun _ _ h => by simp at h⟩)
  have hpc10 : pl.atomAddr pksmTryFromAtom.id +
      BitVec.ofNat 64 GeneratedLean.VDec.PksmTryFromDecomp.pksmTryFrom_blk_10.startOff =
      pl.atomAddr pksmTryFromAtom.id + 0x0f8#64 := rfl
  have hst10 : pksmSt10.slots = pksmCalleeSlots := rfl
  have hpriv10 := pksm_framePrivateOwn_of_callee (pl := pl) (lay := hints'.layout) (rb0 := rb0')
    (env := [.i64 (spF + 0x118#64), .i64 (BitVec.ofNat 64 (b0 :: curTail).length),
      .i64 (spF + 0x120#64), .i64 sretPtr, .v128 r.simd.v8,
      .i64 1#64, .i64 (verByte.zeroExtend 64), .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen)].reverse)
    (nextId := pksmSt10.nextId)
    (atomBase := pl.atomAddr pksmTryFromAtom.id)
    hfs' hregs' hst10 hrb0'_sp
  have hcs10_eq : PksmCalleeSavedArea spF rb0' = PksmCalleeSavedArea spF rb0 := by
    unfold PksmCalleeSavedArea; rfl
  rw [hcs10_eq] at hpriv10
  have h280_split : ptsToUninit spF 280 ⊢ ptsToUninit spF 12 ∗ ptsToUninit (spF + 12#64) 268 :=
    uninit_split spF 12 268 (by decide)
  have hmcs10 : hints'.layout.maxCalleeStack = subStack := rfl
  rw [hpc10, hfs', hmcs10, show BitVec.ofNat 64 608 = 608#64 from rfl, hrb0'_sp] at hblock
  exact Reaches.mono_pre (by dsimp only [env, VDec.Lift.stackArgsOwn, VDec.Lift.stackArgsOwnAux]; sep_rw [h280_split, hpriv10]; sep_perm) hblock

end LibsignalBinary.Proofs.Protocol.CodecsPksm2
