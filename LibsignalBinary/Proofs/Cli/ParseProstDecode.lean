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
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.CodecsProst5
import LibsignalBinary.Proofs.Cli.ParseProstVarint1
import LibsignalBinary.Proofs.Cli.ParseProstVarint
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.StoresDrop1

/-!
# `SignedPreKeyRecordStructure::decode` & `decode_kyber_pre_key` (`Cli.ParseProstDecode`)

Defines `signedPreKeyDecodeSpec`, `decodeKyberPreKeyFullSpec`, and proves `0-sorry`
`signed_pre_key_decode_atom_ok` (`206i`), `decode_kyber_pre_key_full_atom_ok`, and
`decode_kyber_pre_key_nonempty_atom_ok` (`33i`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstDecode

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit StackBelow regsOwn Reaches sepConj_mono_left
  sepConj_mono_right sepExists_intro sepExists_elim pure_sepConj_intro_left
  pure_sepConj_elim_left ptsTo_append ptsTo_uninit_of_full ptsToUninit_add bupd_frame_r)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType recursionLimit decodeVarint decodeKey
  skipField mergeBytes mergeUint32)
open CryptoVerification.RecordCodecs (decodeFieldsLoop skipUnknown le64 mergeFixed64
  SignedPreKeyRecordStructure KyberPreKeyRecord)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum
  ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord RustVecU8Own
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
  SignalProtocolErrorValOwn SignalProtocolErrorOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProstPushBudgetOk ProstGrowBudgetOk
  prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter prostGrowPhysAfter prostGrowSlotsAfter
  prostRawVecGrowOneCap prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CodecsProst5 (drop_chain suffix_of_drop_k decodeKey_some_drop
  skipField_some_suffix ptsTo_split_at_drop wireType_ofNat_of_lt6 wireType_ofNat_of_ge6
  key_and7_toNat key_hi32_iff)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParsePlacement CliParseLoadedCtx CliParseExtDeps
  SignedPreKeyRecordStructureOwn SignedPreKeyDecodeResultOwn KyberPreKeyResultOwn)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (CliProstBufCursorOwn CliProstDecodeErr0Own
  cliProstDecodeErr0Own_of_inner cliProstDecodeErr0Own_peek_nz cliProstDecodeVarintSpec_frameX16
  cliProstDecodeVarintSpec_frameX30 prostKindNonOwning_of_word ptsToU64_pair_eq
  reaches_perm_from_2nd bv64_ofNat_sub cursor_advance_bound decodeVarintAux_suffix)
open LibsignalBinary.Proofs.Cli.ParseProstVarint (cli_prost_decode_varint_atom_ok
  cli_prost_skip_field_atom_ok cli_prost_bytes_merge_atom_ok cliProstSkipFieldSpec_frameX16
  cliProstSkipFieldSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (bytesMergeStepPhys cliBytesMergeSubStack
  cliProstBytesMergeSpec_frameX16 cliProstBytesMergeSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx dropGlueDecodeErrorBoxSpec_frameX16
  dropGlueDecodeErrorBoxSpec_frameX30 cli_drop_glue_decode_error_box_of_code ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECODE_SPK_PHYS DECODE_SPK_SLOTS spkDecodeSteps
  decodeKyberPreKeySpec)
open LibsignalBinary.Generated.Cli (
  rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom
  lanon_003f00a79e91920624d59726495b7b90_5Atom lanon_003f00a79e91920624d59726495b7b90_6Atom
  lanon_003f00a79e91920624d59726495b7b90_10Atom)

abbrev cliSignedPreKeyDecodeAtom :=
  rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage27SignedPreKeyRecordStructureNtNtCslxaXlBbp2xk_5prost7message7Message6decodeRShECs1I412x8Eqqt_13libsignal_cliAtom
#derive_code_word_tree cliSignedPreKeyDecodeAtom

abbrev cliDecodeKyberPreKeyAtom :=
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom

/-! ## 1. Specs, Stack/Heap Budgets, & Pure Fuel/Suffix Lemmas -/

@[expose] def spkDecodeSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  9984 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

theorem spkDecodeSubStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    144 + m.mallocStackNeed ≤ spkDecodeSubStack m ∧
    400 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤
      spkDecodeSubStack m ∧
    96 * (100 + 1) + 160 + m.mallocStackNeed ≤ spkDecodeSubStack m ∧
    32 + m.mallocStackNeed ≤ spkDecodeSubStack m ∧
    176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ spkDecodeSubStack m ∧
    m.freeStackNeed ≤ spkDecodeSubStack m ∧
    128 + (224 + spkDecodeSubStack m) ≤
      12288 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) := by
  let M := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  have hm : m.mallocStackNeed ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hr : m.reallocStackNeed ≤ M :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hf : m.freeStackNeed ≤ M :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hmr : Nat.max m.mallocStackNeed m.reallocStackNeed ≤ M := Nat.max_le.mpr ⟨hm, hr⟩
  unfold spkDecodeSubStack
  exact ⟨by omega, by omega, by omega, by omega,
    Nat.le_trans (Nat.add_le_add_left hmr 176) (Nat.add_le_add_right (by decide : 176 ≤ 9984) _),
    by omega, by omega⟩

@[expose] def spkLoopPhys (k : Nat) : Nat := (4 * k + 4) * IO_STEP_PHYS
@[expose] def spkLoopSlots (k : Nat) : Nat := (4 * k + 4) * IO_STEP_SLOTS

private theorem spkLoop_le_decodeSpk {k : Nat} (hle : k ≤ 5) :
    spkLoopPhys k ≤ DECODE_SPK_PHYS ∧ spkLoopSlots k ≤ DECODE_SPK_SLOTS :=
  ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

private theorem spkBytesMergeStepPhys_le_two_ioStep {n : Nat} (hle : n ≤ FILE_CAP) :
    Nat.max 1081344 (Arm64.Process.pageAlignUp (Nat.max 72 (2 * n) + 20) + 16384) ≤
      2 * IO_STEP_PHYS ∧ Nat.max 72 (2 * n) ≤ MAX_MALLOC_REQ := by
  unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize FILE_CAP IO_STEP_PHYS MAX_MALLOC_REQ at *
  have hmax : Nat.max 72 (2 * n) ≤ 4194304 := Nat.max_le.mpr ⟨by omega, by omega⟩
  exact ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, by omega⟩

/-- `AbiSpec` for `<SignedPreKeyRecordStructure as prost::Message>::decode` (`206i`). -/
@[expose] def signedPreKeyDecodeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + spkDecodeSubStack m
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length ≤ FILE_CAP ∧
      spkLoopPhys (spkDecodeSteps bs.length .empty bs) ≤ physAvail ∧
      spkLoopSlots (spkDecodeSteps bs.length .empty bs) ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    SignedPreKeyDecodeResultOwn m.Block sretPtr
      (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    m.Heap (physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs))
           (slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs))

#derive_abi_frames signedPreKeyDecodeSpec

/-- Full `AbiSpec` for `libsignal_cli::stores::decode_kyber_pre_key` (`33i`). -/
@[expose] def decodeKyberPreKeyFullSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 12288 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ spkDecodeSteps bs.length .empty bs ≤ 5 ∧
      DECODE_SPK_PHYS ≤ physAvail ∧ DECODE_SPK_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    KyberPreKeyResultOwn m.Block sretPtr .full
      (if bs.isEmpty then .error .invalidProtobufEncoding else KyberPreKeyRecord.deserialize bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    m.Heap (physAvail - DECODE_SPK_PHYS) (slotsAvail - DECODE_SPK_SLOTS)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  cliProstDecodeVarintSpec_frameX16 cliProstDecodeVarintSpec_frameX30
  cliProstSkipFieldSpec_frameX16 cliProstSkipFieldSpec_frameX30
  cliProstBytesMergeSpec_frameX16 cliProstBytesMergeSpec_frameX30
  signedPreKeyDecodeSpec_frameX16 signedPreKeyDecodeSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30

attribute [local irreducible] spkDecodeSubStack cliBytesMergeSubStack

private theorem leBytes64_le64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    leBytes64 (le64 b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
  have hv : (le64 b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat +
      2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat + 2 ^ 48 * b6.toNat + 2 ^ 56 * b7.toNat := by
    unfold le64; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold leBytes64; simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, hv, Nat.shiftRight_eq_div_pow]; omega)

private theorem mergeBytes_some_suffix {wt : WireType} {bs val nextBs : List (BitVec 8)}
    (hok : mergeBytes wt bs = some (val, nextBs)) :
    wt = .lengthDelimited ∧ nextBs.length + 1 ≤ bs.length ∧
    nextBs = bs.drop (bs.length - nextBs.length) := by
  unfold mergeBytes at hok
  by_cases hwt : wt = .lengthDelimited
  · subst hwt; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hok
    cases hd : decodeVarint bs with
    | none => simp [hd] at hok
    | some p =>
      rcases p with ⟨len, mid⟩; simp only [hd] at hok
      obtain ⟨k, hk1, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 len mid hd
      by_cases hlt : mid.length < len.toNat
      · simp [hlt] at hok
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨_, rfl⟩
        have hmid_len : mid.length = bs.length - k := by rw [hdrop, List.length_drop]
        have hnext_len : (mid.drop len.toNat).length = mid.length - len.toNat := List.length_drop
        exact ⟨rfl, by omega, by rw [hdrop, List.drop_drop]; congr 1; rw [List.length_drop]; omega⟩
  · simp [hwt] at hok

private theorem spk_mergeField_some_suffix {rec rec' : SignedPreKeyRecordStructure}
    {tag : Nat} {wt : WireType} {bs nextBs : List (BitVec 8)}
    (hok : SignedPreKeyRecordStructure.mergeField rec tag wt bs = some (rec', nextBs)) :
    nextBs.length ≤ bs.length ∧ nextBs = bs.drop (bs.length - nextBs.length) := by
  unfold SignedPreKeyRecordStructure.mergeField at hok
  match tag with
  | 1 =>
    unfold mergeUint32 at hok; by_cases hwt : wt = .varint
    · subst hwt; cases hd : decodeVarint bs with
      | none => simp [hd] at hok
      | some p =>
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, hd, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hok
        rcases hok with ⟨_, rfl⟩
        obtain ⟨k, _, hkle, hdrop⟩ := decodeVarintAux_suffix bs 0 0 p.1 p.2 hd
        exact suffix_of_drop_k hkle hdrop
    · simp [hwt] at hok
  | 2 | 3 | 4 =>
    cases hm : mergeBytes wt bs with
    | none => simp [hm] at hok
    | some p =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩; have hs := mergeBytes_some_suffix hm; exact ⟨by omega, hs.2.2⟩
  | 5 =>
    unfold mergeFixed64 at hok; by_cases hwt : wt = .sixtyFourBit
    · subst hwt; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hok
      match bs with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨_, rfl⟩; exact suffix_of_drop_k (k := 8) (by simp) rfl
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
      | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => cases hok
    · simp [hwt] at hok
  | 0 | _ + 6 =>
    dsimp only [skipUnknown] at hok
    cases hs : skipField (2 * bs.length + 2) recursionLimit _ wt bs with
    | none => rw [hs] at hok; simp at hok
    | some _ =>
      rw [hs] at hok; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨_, rfl⟩; exact skipField_some_suffix hs

private theorem spk_fuel_irrel :
    ∀ (bs : List (BitVec 8)) (f1 f2 : Nat) (rec : SignedPreKeyRecordStructure),
      bs.length ≤ f1 → bs.length ≤ f2 →
      decodeFieldsLoop SignedPreKeyRecordStructure.mergeField f1 rec bs =
        decodeFieldsLoop SignedPreKeyRecordStructure.mergeField f2 rec bs ∧
      spkDecodeSteps f1 rec bs = spkDecodeSteps f2 rec bs
  | [], f1, f2, _, _, _ => by cases f1 <;> cases f2 <;> exact ⟨rfl, rfl⟩
  | _ :: _, 0, _, _, h1, _ => by simp at h1
  | _ :: _, _ + 1, 0, _, _, h2 => by simp at h2
  | b :: rest0, f1 + 1, f2 + 1, rec, h1, h2 => by
    unfold decodeFieldsLoop spkDecodeSteps
    cases hdk : decodeKey (b :: rest0) with
    | none => exact ⟨rfl, rfl⟩
    | some p =>
      rcases p with ⟨⟨tag, wt⟩, rest⟩
      have hrest_lt := (decodeKey_some_drop hdk).1
      dsimp only []
      cases hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest with
      | none => exact ⟨rfl, rfl⟩
      | some q =>
        have hlt := Nat.lt_of_le_of_lt (spk_mergeField_some_suffix hm).1 hrest_lt
        have ih := spk_fuel_irrel q.2 f1 f2 q.1 (by simp at h1 hlt ⊢; omega) (by simp at h2 hlt ⊢; omega)
        exact ⟨ih.1, congrArg (1 + ·) ih.2⟩

private theorem spk_step_none {bs : List (BitVec 8)} {rec : SignedPreKeyRecordStructure}
    (hne : bs ≠ []) (hnone : match decodeKey bs with
      | none => True | some ((t, w), r) => SignedPreKeyRecordStructure.mergeField rec t w r = none) :
    decodeFieldsLoop SignedPreKeyRecordStructure.mergeField bs.length rec bs = none := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b tl =>
    simp only [List.length_cons]; unfold decodeFieldsLoop
    cases hdk : decodeKey (b :: tl) with
    | none => rfl
    | some p => simp only [hdk] at hnone; dsimp only []; rw [hnone]

private theorem spk_step_ok {bs rest nextBs : List (BitVec 8)}
    {rec rec' : SignedPreKeyRecordStructure} {tag : Nat} {wt : WireType}
    (hne : bs ≠ []) (hdk : decodeKey bs = some ((tag, wt), rest))
    (hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest = some (rec', nextBs)) :
    decodeFieldsLoop SignedPreKeyRecordStructure.mergeField bs.length rec bs =
      decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
    spkDecodeSteps bs.length rec bs = 1 + spkDecodeSteps nextBs.length rec' nextBs := by
  rcases bs with _ | ⟨b, tail⟩
  · exact absurd rfl hne
  · simp only [List.length_cons]
    have h1 : decodeFieldsLoop SignedPreKeyRecordStructure.mergeField (tail.length + 1) rec (b :: tail) =
        decodeFieldsLoop SignedPreKeyRecordStructure.mergeField tail.length rec' nextBs := by
      conv_lhs => unfold decodeFieldsLoop; simp [hdk, hm]
    have h2 : spkDecodeSteps (tail.length + 1) rec (b :: tail) = 1 + spkDecodeSteps tail.length rec' nextBs := by
      conv_lhs => unfold spkDecodeSteps; simp [hdk, hm]
    have hrest_lt := (decodeKey_some_drop hdk).1
    have hnext_le := (spk_mergeField_some_suffix hm).1
    have hf := spk_fuel_irrel nextBs tail.length nextBs.length rec' (by simp at hrest_lt; omega) (Nat.le_refl _)
    exact ⟨h1.trans hf.1, h2.trans (congrArg (1 + ·) hf.2)⟩

private theorem spk_decodeSteps_pos {bs : List (BitVec 8)} (rec : SignedPreKeyRecordStructure)
    (hne : bs ≠ []) : 1 ≤ spkDecodeSteps bs.length rec bs := by
  rcases bs with _ | ⟨b, tail⟩
  · exact absurd rfl hne
  · simp only [List.length_cons, spkDecodeSteps]; split
    · omega
    · split <;> omega

/-! ## 2. Segment, Packaging, & Frame-Invariant Helpers -/

private abbrev VecBufOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp else ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap

private abbrev VecHdrOwn (vp ptr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ptsToU64 vp .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vp + 8#64) .full ptr ∗
  ptsToU64 (vp + 16#64) .full (BitVec.ofNat 64 bs.length)

private abbrev FreeSlotOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (cap : Nat) :
    SepProp :=
  if cap = 0 then emp else ptsToUninit ptr cap ∗ block ptr cap

private theorem reaches_apply_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp} (hsub : A ⊢ B) (hpull : P ⊢ A ∗ R)
    (hk : Reaches onExit pc (B ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R hsub)) hk

private theorem reaches_rw_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {r r' : MachineRegs} {post : BitVec 64 → SepProp}
    (h : r = r') (hk : Reaches onExit pc (ctx ∗ regsOwn r' ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := h ▸ hk

local macro "split_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg; rw [hseg]))

local macro "merge_seg" base:term:max ns:term:max : tactic =>
  `(tactic| (have hseg := ptsToUninit_eq_segments (base := $base) $ns (by decide)
             dsimp only [UninitSegments, listNatSum] at hseg
             simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hseg
             refine reaches_apply_sub (Entails.of_eq hseg.symm) (by sep_frame; exact Entails.rfl) ?_))

private class PullCtxRegs (ctx : SepProp) (P : SepProp)
    (r : outParam AtomSep.MachineRegs) (Out : outParam SepProp) : Prop where
  entails : P ⊢ ctx ∗ regsOwn r ∗ Out

private instance (priority := 100) (ctx : SepProp) (r : AtomSep.MachineRegs) (rest : SepProp) :
    PullCtxRegs ctx (ctx ∗ regsOwn r ∗ rest) r rest := ⟨Entails.rfl⟩

private instance (priority := 50) {ctx B Out : SepProp} {r : AtomSep.MachineRegs}
    [inst : PullCtxRegs ctx B r Out] (A : SepProp) :
    PullCtxRegs ctx (A ∗ B) r (A ∗ Out) :=
  ⟨(sepConj_mono_right A inst.entails).trans (by sep_perm)⟩

private theorem reaches_pull_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (ctx : SepProp) {P Out : SepProp} {r : AtomSep.MachineRegs} [inst : PullCtxRegs ctx P r Out]
    {post : BitVec 64 → SepProp} (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Out) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre inst.entails h

private theorem reaches_forget_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    {post : BitVec 64 → SepProp} (hlen : bs.length = n) (hextract : P ⊢ ptsTo addr .full bs ∗ F)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ F) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.mono_pre hextract (Reaches.bupd_left
    ((sepConj_mono_left F (ptsTo_uninit_of_full addr bs)).trans (bupd_frame_r _ F)) hk)

local macro "forget_pts" addr:term:max bs:term:max n:term:max hlen:term:max : tactic =>
  `(tactic| refine reaches_forget_any $addr $bs $n $hlen (by sep_frame; exact Entails.rfl) ?_)

local macro "forget_u64" addr:term:max w:term:max : tactic =>
  `(tactic| refine reaches_forget_any $addr (leBytes64 $w) 8 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_)

local macro "forget_u64p" addr:term:max w0:term:max w1:term:max : tactic =>
  `(tactic| refine reaches_forget_any $addr (leBytes64 $w0 ++ leBytes64 $w1) 16 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_)

private theorem spk_reaches_materialize_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp} (addr : BitVec 64) (n : Nat)
    {post : BitVec 64 → SepProp} (hextract : rest ⊢ ptsToUninit addr n ∗ F)
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo addr .full bs ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre ((sepConj_mono_right _ (sepConj_mono_right _ hextract)).trans (by sep_perm))
    (Reaches.materialize_uninit addr n fun bs hbs => Reaches.mono_pre (by sep_perm) (hk bs hbs))

private theorem ofNat64_ne_zero_of_lt63 {c : Nat} (hne : c ≠ 0) (hlt : c < 2 ^ 63) :
    (BitVec.ofNat 64 c == 0#64) = false :=
  Bool.eq_false_iff.mpr fun hz => hne ((ofNat64_eq_zero_iff (by omega)).mp hz)

private theorem key_hi32_ne_iff {key : BitVec 64} :
    (key >>> 32 != 0#64) = true ↔ 2 ^ 32 ≤ key.toNat := by
  rw [bne_iff_ne]; constructor
  · intro h; by_contra hlt; exact h (beq_iff_eq.mp (key_hi32_iff.mpr (by omega)))
  · intro hge heq; have := key_hi32_iff.mp (beq_iff_eq.mpr heq); omega

private theorem id_pad4_append (p : BitVec 64) (id : BitVec 32) (pad4 : List (BitVec 8))
    (hpad4 : pad4.length = 4) :
    ptsTo p .full (leBytes32 id ++ pad4) = (ptsToU32 p .full id ∗ ptsTo (p + 4#64) .full pad4) := by
  unfold ptsToU32
  simpa [show (leBytes32 id).length = 4 by simp] using
    ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 id) (bs2 := pad4) (by simp [hpad4])

private theorem leBytes64_word64_id_pad4 (id : BitVec 32) (pad4 : List (BitVec 8))
    (hpad4 : pad4.length = 4) :
    leBytes64 (word64OfBytesLE (leBytes32 id ++ pad4) 0) = leBytes32 id ++ pad4 := by
  have hl8 : (leBytes32 id ++ pad4).length = 8 := by simp [hpad4]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem pack_ptsTo_u64_tail (p w : BitVec 64) (tail : List (BitVec 8))
    (ht : tail.length ≤ 2 ^ 64 - 8) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 w ++ tail) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := tail)
    (by simp only [AtomSep.length_leBytes64]; omega)
  rw [show (leBytes64 w).length = 8 by simp] at h; exact h.symm

private theorem pack_kind_u64_u8_u8_tail (p w : BitVec 64) (b0 b1 : BitVec 8)
    (pad38 : List (BitVec 8)) (hp : pad38.length = 38) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full [b0] ∗
      ptsTo (p + 9#64) .full [b1] ∗ ptsTo (p + 10#64) .full pad38) =
      ptsTo p .full (leBytes64 w ++ ([b0] ++ ([b1] ++ pad38))) := by
  have h1 := ptsTo_append (addr := p + 9#64) (dq := .full) (bs1 := [b1]) (bs2 := pad38) (by simp [hp])
  have h2 := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := [b1] ++ pad38) (by simp [hp])
  have h3 := pack_ptsTo_u64_tail p w ([b0] ++ ([b1] ++ pad38)) (by simp [hp])
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  rw [← h3, ← h1, ← h2]

private theorem pack_rustVecU8 (block : BitVec 64 → Nat → SepProp) (vp ptr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) (hvp_bd : vp.toNat + 24 ≤ 2 ^ 64)
    (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63) (hpne : ptr ≠ 0#64)
    (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    (VecHdrOwn vp ptr cap bs ∗ VecBufOwn block ptr cap bs) ⊢ RustVecU8Own block vp .full bs := by
  unfold RustVecU8Own; dsimp only [VecHdrOwn, VecBufOwn]
  refine (Entails.trans ?_ (sepExists_intro _ cap))
  refine (Entails.trans ?_ (sepExists_intro _ ptr))
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hvp_bd, hle, hc63, hpne, hbd⟩ (by sep_perm)

private theorem pack_spk_record (block : BitVec 64 → Nat → SepProp)
    (p ptr1 ptr2 ptr3 : BitVec 64) (cap1 cap2 cap3 : Nat) (rec : SignedPreKeyRecordStructure)
    (pad4 : List (BitVec 8)) (hp_bd : p.toNat + 88 ≤ 2 ^ 64) (hpad4 : pad4.length = 4)
    (hle1 : rec.publicKey.length ≤ cap1) (hc1 : cap1 < 2 ^ 63) (hp1 : ptr1 ≠ 0#64) (hb1 : ptr1.toNat + cap1 ≤ 2 ^ 64)
    (hle2 : rec.privateKey.length ≤ cap2) (hc2 : cap2 < 2 ^ 63) (hp2 : ptr2 ≠ 0#64) (hb2 : ptr2.toNat + cap2 ≤ 2 ^ 64)
    (hle3 : rec.signature.length ≤ cap3) (hc3 : cap3 < 2 ^ 63) (hp3 : ptr3 ≠ 0#64) (hb3 : ptr3.toNat + cap3 ≤ 2 ^ 64) :
    (VecHdrOwn p ptr1 cap1 rec.publicKey ∗ VecBufOwn block ptr1 cap1 rec.publicKey ∗
     VecHdrOwn (p + 24#64) ptr2 cap2 rec.privateKey ∗ VecBufOwn block ptr2 cap2 rec.privateKey ∗
     VecHdrOwn (p + 48#64) ptr3 cap3 rec.signature ∗ VecBufOwn block ptr3 cap3 rec.signature ∗
     ptsToU64 (p + 72#64) .full rec.timestamp ∗ ptsToU32 (p + 80#64) .full rec.id ∗
     ptsTo (p + 84#64) .full pad4) ⊢ SignedPreKeyRecordStructureOwn block p .full rec := by
  have hv1 := pack_rustVecU8 block p ptr1 cap1 rec.publicKey (by omega) hle1 hc1 hp1 hb1
  have hv2 := pack_rustVecU8 block (p + 24#64) ptr2 cap2 rec.privateKey (by bv_omega) hle2 hc2 hp2 hb2
  have hv3 := pack_rustVecU8 block (p + 48#64) ptr3 cap3 rec.signature (by bv_omega) hle3 hc3 hp3 hb3
  unfold SignedPreKeyRecordStructureOwn
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine pure_sepConj_intro_left ⟨hp_bd, hpad4⟩ ?_; sep_rw [hv1, hv2, hv3]; sep_perm

private theorem rustVecU8Own_nil (block : BitVec 64 → Nat → SepProp) (vp : BitVec 64)
    (hbd : vp.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 vp .full 0#64 ∗ ptsToU64 (vp + 8#64) .full 1#64 ∗ ptsToU64 (vp + 16#64) .full 0#64) ⊢
      RustVecU8Own block vp .full [] := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [List.length_nil, ↓reduceIte, AtomSep.sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbd, Nat.le_refl 0, by decide, by decide, by decide⟩ Entails.rfl

private theorem prostDecodeErrorBox4_of_inner {block : BitVec 64 → Nat → SepProp}
    {boxPtr : BitVec 64} {kindBytes : List (BitVec 8)} {cap : Nat} {es : List ProstStackEntry}
    (hk : ProstKindNonOwning kindBytes) (hc : cap ≤ 4) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ⊢ ProstDecodeErrorBoxOwn block 4 boxPtr := by
  unfold ProstDecodeErrorBoxOwn
  refine Entails.trans ?_ (sepExists_intro _ kindBytes)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ es)
  exact pure_sepConj_intro_left ⟨hk, hc⟩ Entails.rfl

private theorem prostDecodeErrorBox4_of_err0 (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    CliProstDecodeErr0Own block boxPtr ⊢ ProstDecodeErrorBoxOwn block 4 boxPtr :=
  sepExists_elim fun _ => pure_sepConj_elim_left fun hk => prostDecodeErrorBox4_of_inner hk (by decide)

private theorem prostDecodeErrorInner_peek_nz (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ⊢
      ⌜boxPtr ≠ 0#64⌝ ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es := by
  conv_lhs => unfold ProstDecodeErrorInnerOwn
  refine sepExists_elim fun sp => pure_sepConj_elim_left fun hbnd => pure_sepConj_intro_left hbnd.1 ?_
  unfold ProstDecodeErrorInnerOwn
  refine Entails.trans ?_ (sepExists_intro _ sp)
  exact pure_sepConj_intro_left hbnd Entails.rfl

private theorem csp_of_simd {rb rEnd : MachineRegs}
    (hd8 : rEnd.simd.v8.truncate 64 = rb.simd.v8.truncate 64)
    (hd9 : rEnd.simd.v9.truncate 64 = rb.simd.v9.truncate 64)
    (hd10 : rEnd.simd.v10.truncate 64 = rb.simd.v10.truncate 64)
    (hd11 : rEnd.simd.v11.truncate 64 = rb.simd.v11.truncate 64)
    (hd12 : rEnd.simd.v12.truncate 64 = rb.simd.v12.truncate 64)
    (hd13 : rEnd.simd.v13.truncate 64 = rb.simd.v13.truncate 64)
    (hd14 : rEnd.simd.v14.truncate 64 = rb.simd.v14.truncate 64)
    (hd15 : rEnd.simd.v15.truncate 64 = rb.simd.v15.truncate 64)
    (h19 : rEnd.x19 = rb.x19 := by rfl) (h20 : rEnd.x20 = rb.x20 := by rfl)
    (h21 : rEnd.x21 = rb.x21 := by rfl) (h22 : rEnd.x22 = rb.x22 := by rfl)
    (h23 : rEnd.x23 = rb.x23 := by rfl) (h24 : rEnd.x24 = rb.x24 := by rfl)
    (h25 : rEnd.x25 = rb.x25 := by rfl) (h26 : rEnd.x26 = rb.x26 := by rfl)
    (h27 : rEnd.x27 = rb.x27 := by rfl) (h28 : rEnd.x28 = rb.x28 := by rfl)
    (h29 : rEnd.x29 = rb.x29 := by rfl) (hsp : rEnd.sp = rb.sp := by rfl) :
    CalleeSavedPreserved rb rEnd :=
  ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp,
    hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩

/-! ## 3. Stack-Frame Invariants & Context Bundles -/

private def SpkSavedRegs (rb r : MachineRegs) : Prop :=
  r.sp = rb.sp - 224#64 ∧ r.x29 = (rb.sp - 224#64) + 160#64 ∧
  r.x19 = rb.x0 ∧ r.x24 = (rb.sp - 224#64) + 16#64 ∧
  CalleeSavedPreserved rb
    { r with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
             x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp }

private theorem spkSavedRegs_step {rb r1 r2 : MachineRegs} (hs : SpkSavedRegs rb r1)
    (hsp : r2.sp = rb.sp - 224#64 := by rfl) (hx29 : r2.x29 = (rb.sp - 224#64) + 160#64 := by rfl)
    (hx19 : r2.x19 = rb.x0 := by rfl) (hx24 : r2.x24 = (rb.sp - 224#64) + 16#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { r1 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp }
      { r2 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp } := by exact {}) :
    SpkSavedRegs rb r2 :=
  ⟨hsp, hx29, hx19, hx24, CalleeSavedPreserved.trans hs.2.2.2.2 hnext⟩

private theorem spkSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : SpkSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 224#64 := by rfl) (hx29 : rMid.x29 = (rb.sp - 224#64) + 160#64 := by rfl)
    (hx19 : rMid.x19 = rb.x0 := by rfl) (hx24 : rMid.x24 = (rb.sp - 224#64) + 16#64 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
                  x23 := rMid.x23, x24 := rMid.x24, x29 := rMid.x29, sp := rMid.sp } rMid := by exact {}) :
    SpkSavedRegs rb { rbRet with
      x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
      x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
      x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } := by
  have hcs := hs.2.2.2.2
  exact ⟨hsp, hx29, hx19, hx24,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hmid.x25_eq.trans hcs.x25_eq, hmid.x26_eq.trans hcs.x26_eq,
     hmid.x27_eq.trans hcs.x27_eq, hmid.x28_eq.trans hcs.x28_eq, rfl, rfl,
     hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq), hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
     hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq), hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
     hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq), hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
     hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq), hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq)⟩⟩

private theorem spk_csp_of_epilogue {rb rMid rEnd : MachineRegs} (hs : SpkSavedRegs rb rMid)
    (hnext : CalleeSavedPreserved
      { rMid with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                  x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp } rEnd := by exact {}) :
    CalleeSavedPreserved rb rEnd :=
  CalleeSavedPreserved.trans hs.2.2.2.2 hnext

private def SpkSavedArea (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 224#64) subStack ∗
  ptsTo (rb.sp - 224#64 + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 224#64 + 176#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 224#64 + 192#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 224#64 + 208#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private def SpkFieldsStackOwn (block : BitVec 64 → Nat → SepProp) (sp0 : BitVec 64)
    (rec : SignedPreKeyRecordStructure) : SepProp :=
  RustVecU8Own block (sp0 + 16#64) .full rec.publicKey ∗
  RustVecU8Own block (sp0 + 40#64) .full rec.privateKey ∗
  RustVecU8Own block (sp0 + 64#64) .full rec.signature ∗
  ptsToU64 (sp0 + 88#64) .full rec.timestamp ∗
  ptsToU32 (sp0 + 96#64) .full rec.id ∗ ptsToUninit (sp0 + 100#64) 4

private def SpkDecodePost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (opt : Option SignedPreKeyRecordStructure)
    (physOut slotsOut : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb.sp (224 + spkDecodeSubStack m) ∗
      (SignedPreKeyDecodeResultOwn m.Block sretPtr opt ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physOut slotsOut)

private abbrev SpkErrTail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb : MachineRegs) (errPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8)) (paCur saCur : Nat) : SepProp :=
  ptsTo rb.x0 .full (leBytes64 vecNoneNicheWord ++ leBytes64 errPtr) ∗
  ptsToUninit (rb.x0 + 16#64) 72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
  ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur

private abbrev SpkLoopState {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) (slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs curBs : List (BitVec 8)) (rec : SignedPreKeyRecordStructure) (paCur saCur : Nat)
    (rb r : MachineRegs) : SepProp :=
  ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
  SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
  CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
    (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
  ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗ ptsToUninit rb.x0 88 ∗
  ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur

private def SpkLoopIH {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) (slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (opt : Option SignedPreKeyRecordStructure)
    (curLen physOut slotsOut : Nat) (rb : MachineRegs) : Prop :=
  ∀ (nextBs : List (BitVec 8)) (rec' : SignedPreKeyRecordStructure) (paNext saNext : Nat),
    nextBs.length < curLen → 1 ≤ nextBs.length → nextBs.length ≤ bs.length →
    nextBs = bs.drop (bs.length - nextBs.length) →
    opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs →
    spkLoopPhys (spkDecodeSteps nextBs.length rec' nextBs) ≤ paNext →
    spkLoopSlots (spkDecodeSteps nextBs.length rec' nextBs) ≤ saNext →
    physOut ≤ paNext - spkLoopPhys (spkDecodeSteps nextBs.length rec' nextBs) →
    slotsOut ≤ saNext - spkLoopSlots (spkDecodeSteps nextBs.length rec' nextBs) →
    ∀ (rLoop : MachineRegs), SpkSavedRegs rb rLoop →
      Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x68#64)
        (SpkLoopState ctx m slicePtr dqSlice bs nextBs rec' paNext saNext rb rLoop)
        (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb)

private structure SpkBase {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (bs : List (BitVec 8)) (rb : MachineRegs) where
  hsp : rb.sp.toNat % 16 = 0
  hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat
  hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64
  hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64
  hbs_cap : bs.length ≤ FILE_CAP
  hpl : CliParsePlacement pl
  hctx : ctx ⊢ CliParseLoadedCtx pl
  hext : CliParseExtDeps onExit pl ctx m

private theorem SpkBase.hcode {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {slicePtr : BitVec 64}
    {bs : List (BitVec 8)} {rb : MachineRegs} (B : SpkBase ctx m slicePtr bs rb) :
    ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
  Entails.trans B.hctx (by unfold CliParseLoadedCtx; sep_cancel)

private structure SpkStepCtx (bs rest : List (BitVec 8))
    (curLen curSteps paCur saCur physOut slotsOut : Nat) : Prop where
  hrest_lt : rest.length < curLen
  hrest_le : rest.length ≤ bs.length
  hrest_drop : rest = bs.drop (bs.length - rest.length)
  hpa_cur : spkLoopPhys curSteps ≤ paCur
  hsa_cur : spkLoopSlots curSteps ≤ saCur
  hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps
  hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps

private theorem spk_sub224_bound {rb : MachineRegs} {n : Nat}
    (hsp224 : 224 + n ≤ rb.sp.toNat) : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := by
  have hle : (224#64 : BitVec 64) ≤ rb.sp := by rw [BitVec.le_def]; change 224 ≤ rb.sp.toNat; omega
  have := rb.sp.isLt; rw [BitVec.toNat_sub_of_le hle]; change rb.sp.toNat - 224 + 224 ≤ 2 ^ 64; omega

private theorem spk_reaches_clear_vec_buf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64) (cap : Nat)
    (v : List (BitVec 8)) {post : BitVec 64 → SepProp} (hle : v.length ≤ cap)
    (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) (hextract : P ⊢ VecBufOwn block bufPtr cap v ∗ F)
    (hk : Reaches onExit pc (FreeSlotOwn block bufPtr cap ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_; dsimp only [VecBufOwn, FreeSlotOwn] at hk ⊢
  by_cases hc0 : cap = 0
  · simp only [hc0, ↓reduceIte] at hk ⊢; exact hk
  · simp only [hc0, ↓reduceIte] at hk ⊢
    have hu := ptsToUninit_add (addr := bufPtr) (m := v.length) (n := cap - v.length) (by omega)
    rw [show v.length + (cap - v.length) = cap by omega] at hu
    have hclr : (ptsTo bufPtr .full v ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap) ⊢
        |==> (ptsToUninit bufPtr cap ∗ block bufPtr cap) :=
      (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr v)).trans
        ((bupd_frame_r _ _).trans (AtomSep.bupd_mono
          ((Entails.of_eq (AtomSep.sepConj_assoc _ _ _).symm).trans (sepConj_mono_left _ (Entails.of_eq hu.symm)))))
    exact Reaches.bupd_left ((sepConj_mono_left F hclr).trans (bupd_frame_r _ F)) hk

private theorem spk_reaches_open_vec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (block : BitVec 64 → Nat → SepProp) (vp : BitVec 64) (bs : List (BitVec 8))
    {post : BitVec 64 → SepProp} (hextract : P ⊢ RustVecU8Own block vp .full bs ∗ F)
    (hk : ∀ (cap : Nat) (ptr : BitVec 64), vp.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap →
      cap < 2 ^ 63 → ptr ≠ 0#64 → ptr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc ((VecHdrOwn vp ptr cap bs ∗ VecBufOwn block ptr cap bs) ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  sym_open_inv [RustVecU8Own] as ⟨cap, ptr, h1, h2, h3, h4, h5⟩
  exact Reaches.mono_pre (by dsimp only [VecHdrOwn, VecBufOwn]; simp only [↓reduceIte]; sep_perm)
    (hk cap ptr h1 h2 h3 h4 h5)

private theorem spk_reaches_open_3vecs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (block : BitVec 64 → Nat → SepProp) (base : BitVec 64)
    (v1 v2 v3 : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ RustVecU8Own block base .full v1 ∗ RustVecU8Own block (base + 24#64) .full v2 ∗
      RustVecU8Own block (base + 48#64) .full v3 ∗ F)
    (hk : ∀ (cap1 : Nat) (ptr1 : BitVec 64) (cap2 : Nat) (ptr2 : BitVec 64) (cap3 : Nat) (ptr3 : BitVec 64),
      v1.length ≤ cap1 → cap1 < 2 ^ 63 → ptr1 ≠ 0#64 → ptr1.toNat + cap1 ≤ 2 ^ 64 →
      v2.length ≤ cap2 → cap2 < 2 ^ 63 → ptr2 ≠ 0#64 → ptr2.toNat + cap2 ≤ 2 ^ 64 →
      v3.length ≤ cap3 → cap3 < 2 ^ 63 → ptr3 ≠ 0#64 → ptr3.toNat + cap3 ≤ 2 ^ 64 →
      Reaches onExit pc (VecHdrOwn base ptr1 cap1 v1 ∗ VecBufOwn block ptr1 cap1 v1 ∗
        VecHdrOwn (base + 24#64) ptr2 cap2 v2 ∗ VecBufOwn block ptr2 cap2 v2 ∗
        VecHdrOwn (base + 48#64) ptr3 cap3 v3 ∗ VecBufOwn block ptr3 cap3 v3 ∗ F) post) :
    Reaches onExit pc P post := by
  refine spk_reaches_open_vec block base v1 hextract fun c1 p1 _ l1 hc1 hp1 hb1 => ?_
  refine spk_reaches_open_vec block (base + 24#64) v2 (by sep_perm) fun c2 p2 _ l2 hc2 hp2 hb2 => ?_
  refine spk_reaches_open_vec block (base + 48#64) v3 (by sep_perm) fun c3 p3 _ l3 hc3 hp3 hb3 => ?_
  exact Reaches.mono_pre (by sep_perm) (hk c1 p1 c2 p2 c3 p3 l1 hc1 hp1 hb1 l2 hc2 hp2 hb2 l3 hc3 hp3 hb3)

private theorem forget_cursor_and_slice {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp} (sp0 dPtr dLen : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hextract : rest ⊢ (ptsToU64 (sp0 + 104#64) .full sp0 ∗
       ptsToU64 sp0 .full dPtr ∗ ptsToU64 (sp0 + 8#64) .full dLen) ∗ F)
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗ ((ptsToUninit sp0 16 ∗ ptsToUninit (sp0 + 104#64) 8) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  sep_rw [Entails.of_eq (ptsToU64_pair_eq sp0 dPtr dLen).symm]
  forget_u64p sp0 dPtr dLen; forget_u64 (sp0 + 104#64) sp0
  exact Reaches.mono_pre (by sep_perm) hk

private theorem spk_bm_budget {stepPhys curSteps paCur saCur physOut slotsOut : Nat}
    (hstep : stepPhys ≤ 2 * IO_STEP_PHYS) (hpos : 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps) (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps) :
    2 * stepPhys ≤ paCur ∧ 72 ≤ saCur ∧ IO_STEP_PHYS ≤ paCur - 2 * stepPhys ∧
    IO_STEP_SLOTS ≤ saCur - 72 ∧ physOut ≤ paCur - 2 * stepPhys - IO_STEP_PHYS ∧
    slotsOut ≤ saCur - 72 - IO_STEP_SLOTS ∧
    (∀ nextSteps, nextSteps + 1 ≤ curSteps →
      spkLoopPhys nextSteps ≤ paCur - 2 * stepPhys ∧ spkLoopSlots nextSteps ≤ saCur - 72 ∧
      physOut ≤ (paCur - 2 * stepPhys) - spkLoopPhys nextSteps ∧
      slotsOut ≤ (saCur - 72) - spkLoopSlots nextSteps) := by
  have h5p : 5 * IO_STEP_PHYS ≤ spkLoopPhys curSteps := Nat.mul_le_mul_right _ (by omega)
  have h5s : 5 * IO_STEP_SLOTS ≤ spkLoopSlots curSteps := Nat.mul_le_mul_right _ (by omega)
  have : IO_STEP_SLOTS = 36 := rfl
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun nextSteps hlt1 => ?_⟩
  have hdp : spkLoopPhys nextSteps + 4 * IO_STEP_PHYS ≤ spkLoopPhys curSteps := by
    unfold spkLoopPhys; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hds : spkLoopSlots nextSteps + 4 * IO_STEP_SLOTS ≤ spkLoopSlots curSteps := by
    unfold spkLoopSlots; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem spk_step1_budget {curSteps paCur saCur physOut slotsOut : Nat}
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps) (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps) :
    2 * IO_STEP_PHYS ≤ paCur ∧ 2 * IO_STEP_SLOTS ≤ saCur ∧
    physOut ≤ paCur - 2 * IO_STEP_PHYS ∧ slotsOut ≤ saCur - 2 * IO_STEP_SLOTS ∧
    mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur ∧
    IO_STEP_PHYS ≤ paCur - mallocPhysCost 72 ∧ IO_STEP_SLOTS ≤ saCur - mallocSlotsCost 72 ∧
    physOut ≤ paCur - mallocPhysCost 72 - IO_STEP_PHYS ∧ slotsOut ≤ saCur - mallocSlotsCost 72 - IO_STEP_SLOTS ∧
    physOut ≤ paCur - mallocPhysCost 72 ∧ slotsOut ≤ saCur - mallocSlotsCost 72 ∧
    (∀ nextSteps, nextSteps ≤ curSteps →
      spkLoopPhys nextSteps ≤ paCur ∧ spkLoopSlots nextSteps ≤ saCur ∧
      physOut ≤ paCur - spkLoopPhys nextSteps ∧ slotsOut ≤ saCur - spkLoopSlots nextSteps) := by
  have h2p : 2 * IO_STEP_PHYS ≤ spkLoopPhys curSteps := Nat.mul_le_mul_right _ (by omega)
  have h2s : 2 * IO_STEP_SLOTS ≤ spkLoopSlots curSteps := Nat.mul_le_mul_right _ (by omega)
  have hm72 : mallocPhysCost 72 ≤ IO_STEP_PHYS ∧ mallocSlotsCost 72 ≤ IO_STEP_SLOTS := by decide
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, fun nextSteps hle => ?_⟩
  have hdp : spkLoopPhys nextSteps ≤ spkLoopPhys curSteps := Nat.mul_le_mul_right _ (by omega)
  have hds : spkLoopSlots nextSteps ≤ spkLoopSlots curSteps := Nat.mul_le_mul_right _ (by omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem spk_off_eq (sp0 : BitVec 64) :
    (sp0 + 160#64) - 56#64 = sp0 + 104#64 ∧ (sp0 + 160#64) - 48#64 = sp0 + 112#64 ∧
    (sp0 + 160#64) - 40#64 = sp0 + 120#64 ∧ (sp0 + 160#64) - 39#64 = sp0 + 121#64 ∧
    (sp0 + 16#64) + 24#64 = sp0 + 40#64 ∧ (sp0 + 16#64) + 48#64 = sp0 + 64#64 ∧
    (sp0 + 16#64) + 64#64 = sp0 + 80#64 ∧ (sp0 + 16#64) + 80#64 = sp0 + 96#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

private theorem ubfm3_lsr3_eq {key : BitVec 64} (hlt : key.toNat < 2 ^ 32) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (key.truncate 32) >>> 3))
    else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
      BitVec.zeroExtend 64 ((key.truncate 32).sshiftRight 3)
    else BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (key.truncate 32) >>> 3 &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)))) = BitVec.ofNat 64 (key.toNat / 8) := by
  change BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (key.truncate 32) >>> 3)) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem spk_tag_gt5_conds {tag : Nat} (hge6 : 6 ≤ tag) (hlt29 : tag < 2 ^ 29) :
    let w := BitVec.ofNat 32 tag
    w.sle 2#32 = false ∧ (w == 3#32) = false ∧ (w == 4#32) = false ∧ (w != 5#32) = true := by
  intro w
  have hw : w.toNat = tag := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 : w.sle 2#32 = false := Bool.eq_false_iff.mpr fun h => by
    rw [BitVec.sle_eq_decide, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, hw] at h
    simp only [show 2 * tag < 2 ^ 32 by omega, ↓reduceIte, show (2#32 : BitVec 32).toInt = 2 by decide] at h; omega
  have hne : ∀ k < 6, (w == BitVec.ofNat 32 k) = false := fun k hk => Bool.eq_false_iff.mpr fun h => by
    have he := congrArg BitVec.toNat (beq_iff_eq.mp h)
    rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at he; omega
  exact ⟨h1, hne 3 (by omega), hne 4 (by omega), bne_iff_ne.mpr fun he => by have h5 := hne 5 (by omega); simp [he] at h5⟩

private inductive SpkBytesField | pubKey | privKey | sig
private def spkBytesTagNum : SpkBytesField → Nat | .pubKey => 2 | .privKey => 3 | .sig => 4
private def spkBytesEntryOff : SpkBytesField → BitVec 64
  | .pubKey => 0xec#64 | .privKey => 0x4c#64 | .sig => 0x100#64
private def spkBytesFieldOff : SpkBytesField → BitVec 64
  | .pubKey => 16#64 | .privKey => 40#64 | .sig => 64#64
private def spkBytesFieldGet (rec : SignedPreKeyRecordStructure) : SpkBytesField → List (BitVec 8)
  | .pubKey => rec.publicKey | .privKey => rec.privateKey | .sig => rec.signature
private def spkBytesFieldSet (rec : SignedPreKeyRecordStructure) (v : List (BitVec 8)) :
    SpkBytesField → SignedPreKeyRecordStructure
  | .pubKey => { rec with publicKey := v } | .privKey => { rec with privateKey := v }
  | .sig => { rec with signature := v }
private def SpkOtherVecs (block : BitVec 64 → Nat → SepProp) (sp0 : BitVec 64)
    (rec : SignedPreKeyRecordStructure) : SpkBytesField → SepProp
  | .pubKey => RustVecU8Own block (sp0 + 40#64) .full rec.privateKey ∗ RustVecU8Own block (sp0 + 64#64) .full rec.signature
  | .privKey => RustVecU8Own block (sp0 + 16#64) .full rec.publicKey ∗ RustVecU8Own block (sp0 + 64#64) .full rec.signature
  | .sig => RustVecU8Own block (sp0 + 16#64) .full rec.publicKey ∗ RustVecU8Own block (sp0 + 40#64) .full rec.privateKey

/-! ## 4. Epilogues, Tag Branches, & Strong-Induction Field Loop -/

section SpkDecodeImpl

attribute [local irreducible] SignedPreKeyDecodeResultOwn ProstDecodeErrorBoxOwn

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {r : MachineRegs} {m : MallocngIface onExit pl} {slicePtr : BitVec 64} {dqSlice : Dfrac}
  {bs : List (BitVec 8)} {physOut slotsOut : Nat} {rb : MachineRegs}

set_option hygiene false in
local macro "spk_base_hdr" : tactic =>
  `(tactic| (have _hsp := B.hsp; have _hsp224 := B.hsp224; have _hcode := B.hcode))

set_option hygiene false in
local macro "spk_norm_saved_with" hs:ident "," r':term "," "[" extra:ident,* "]" : tactic =>
  `(tactic| (have hsp_r := ($hs).1; have hx29_r := ($hs).2.1
             have hx19_r := ($hs).2.2.1; have hx24_r := ($hs).2.2.2.1
             refine reaches_rw_regs (r' := $r')
               (by cases r; dsimp at hsp_r hx29_r hx19_r hx24_r $extra*
                   subst hsp_r hx29_r hx19_r hx24_r $extra*; rfl) ?_))

set_option hygiene false in
local macro "spk_norm_saved" hs:ident : tactic =>
  `(tactic| spk_norm_saved_with $hs,
      ({ r with x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
                x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 }), [])

set_option hygiene false in
local macro "spk_free_branch" cap:ident "," ptr:ident "," hc63:ident "," skipOff:num "," callOff:num ","
    cont:term "," tailUnf:ident* : tactic =>
  `(tactic| (
    by_cases hcz : $cap = 0
    · subst hcz; simp only [↓reduceIte]; sym_steps to $skipOff
      refine reaches_perm_from_2nd ($cont (spkSavedRegs_step hs))
        (by unfold SpkSavedArea SpkErrTail $tailUnf*; sep_frame)
    · simp only [hcz, ↓reduceIte]; have _hne := ofNat64_ne_zero_of_lt63 hcz $hc63
      sym_steps to $callOff
      sym_call (dealloc_no_refund_in_runtime_ctx m $ptr $cap paCur saCur
        ⟨B.hpl.runtime, B.hpl.no_veneers⟩ B.hext.runtimeCtx B.hext.mallocCtx)
      refine reaches_perm_from_2nd ($cont (spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›))
        (by unfold SpkSavedArea SpkErrTail $tailUnf*; sep_frame)))

set_option hygiene false in
local macro "spk_open_3vecs_pairs" : tactic =>
  `(tactic| (
    refine spk_reaches_open_3vecs m.Block (rb.sp - 224#64 + 16#64) rec.publicKey rec.privateKey rec.signature
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      fun cap1 ptr1 cap2 ptr2 cap3 ptr3 hle1 hc1 hp1 hbd1 hle2 hc2 hp2 hbd2 hle3 hc3 hp3 hbd3 => ?_
    have hp1p := (ptsToU64_pair_eq (rb.sp - 224#64 + 16#64) (BitVec.ofNat 64 cap1) ptr1).symm
    have hp2p := (ptsToU64_pair_eq (rb.sp - 224#64 + 40#64) (BitVec.ofNat 64 cap2) ptr2).symm
    have hp3p := (ptsToU64_pair_eq (rb.sp - 224#64 + 64#64) (BitVec.ofNat 64 cap3) ptr3).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp1p hp2p hp3p))

set_option hygiene false in
local macro "spk_forget_3vec_hdrs" : tactic =>
  `(tactic| (
    forget_u64p (rb.sp - 224#64 + 16#64) (BitVec.ofNat 64 cap1) ptr1
    forget_u64 (rb.sp - 224#64 + 32#64) (BitVec.ofNat 64 rec.publicKey.length)
    forget_u64p (rb.sp - 224#64 + 40#64) (BitVec.ofNat 64 cap2) ptr2
    forget_u64 (rb.sp - 224#64 + 56#64) (BitVec.ofNat 64 rec.privateKey.length)
    forget_u64p (rb.sp - 224#64 + 64#64) (BitVec.ofNat 64 cap3) ptr3))

private theorem spk_err_ret_at_2e0 (B : SpkBase ctx m slicePtr bs rb) (errPtr : BitVec 64)
    (paCur saCur : Nat) (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hs : SpkSavedRegs rb r) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x2e0#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗ SpkErrTail m rb errPtr slicePtr dqSlice bs paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  spk_base_hdr; dsimp only [SpkSavedArea, SpkDecodePost, SpkErrTail]; have hsp_r := hs.1
  refine reaches_rw_regs (r' := { r with sp := rb.sp - 224#64 }) (by cases r; dsimp at hsp_r; subst hsp_r; rfl) ?_
  refine spk_reaches_materialize_any (rb.x0 + 16#64) 72 (by sep_frame; exact Entails.rfl) fun tail72 htail72 => ?_
  sym_steps; sym_stack_free; sym_bind_regs rEnd
  refine AtomSep.Reaches.ret (Q := fun _ => StackBelow rb.sp (224 + spkDecodeSubStack m) ∗
    (SignedPreKeyDecodeResultOwn m.Block rb.x0 none ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physOut slotsOut))
    rfl (spk_csp_of_epilogue (rEnd := rEnd) hs) (Entails.trans ?_ (AtomSep.bupd_intro _))
  have hpack : (ptsTo rb.x0 .full (leBytes64 vecNoneNicheWord ++ leBytes64 errPtr) ∗
      ptsTo (rb.x0 + 16#64) .full tail72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr) ⊢
      SignedPreKeyDecodeResultOwn m.Block rb.x0 none := by
    rw [ptsToU64_pair_eq rb.x0 vecNoneNicheWord errPtr]; unfold SignedPreKeyDecodeResultOwn
    refine Entails.trans ?_ (sepExists_intro _ errPtr)
    refine Entails.trans ?_ (sepExists_intro _ tail72)
    exact pure_sepConj_intro_left ⟨B.hsret_bd, htail72⟩ (by sep_perm)
  sep_rw [hpack, m.Heap_mono hpa_rem hsa_rem]; sep_frame

private theorem spk_err_free3_at_2cc (B : SpkBase ctx m slicePtr bs rb)
    (errPtr ptr3 : BitVec 64) (cap3 paCur saCur : Nat) (hc3_63 : cap3 < 2 ^ 63)
    (hp3_ne : ptr3 ≠ 0#64) (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hs : SpkSavedRegs rb r) (hx20 : r.x20 = BitVec.ofNat 64 cap3) (hx21 : r.x21 = ptr3) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x2cc#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗ FreeSlotOwn m.Block ptr3 cap3 ∗
        SpkErrTail m rb errPtr slicePtr dqSlice bs paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  spk_base_hdr; have _hfree : m.freeStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.2.2.2.1
  have _hv := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x2dc
  dsimp only [SpkSavedArea, FreeSlotOwn, SpkErrTail]
  spk_norm_saved_with hs,
    { r with
      x19 := rb.x0, x20 := BitVec.ofNat 64 cap3, x21 := ptr3,
      x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 }, [hx20, hx21]
  spk_free_branch cap3, ptr3, hc3_63, 0x2e0, 0x2dc, (spk_err_ret_at_2e0 B errPtr paCur saCur hpa_rem hsa_rem),

private theorem spk_err_free2_at_2b8 (B : SpkBase ctx m slicePtr bs rb)
    (errPtr ptr2 ptr3 : BitVec 64) (cap2 cap3 paCur saCur : Nat) (hc2_63 : cap2 < 2 ^ 63)
    (hp2_ne : ptr2 ≠ 0#64) (hc3_63 : cap3 < 2 ^ 63) (hp3_ne : ptr3 ≠ 0#64)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur) (hs : SpkSavedRegs rb r)
    (hx22 : r.x22 = BitVec.ofNat 64 cap2) (hx23 : r.x23 = ptr2)
    (hx20 : r.x20 = BitVec.ofNat 64 cap3) (hx21 : r.x21 = ptr3) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x2b8#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗ FreeSlotOwn m.Block ptr2 cap2 ∗
        FreeSlotOwn m.Block ptr3 cap3 ∗ SpkErrTail m rb errPtr slicePtr dqSlice bs paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  spk_base_hdr; have _hfree : m.freeStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.2.2.2.1
  have _hv := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x2c8
  dsimp only [SpkSavedArea, FreeSlotOwn, SpkErrTail]
  spk_norm_saved_with hs,
    { r with
      x19 := rb.x0, x20 := BitVec.ofNat 64 cap3, x21 := ptr3, x22 := BitVec.ofNat 64 cap2,
      x23 := ptr2, x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64,
      sp := rb.sp - 224#64 }, [hx22, hx23, hx20, hx21]
  spk_free_branch cap2, ptr2, hc2_63, 0x2cc, 0x2c8,
    (fun h => spk_err_free3_at_2cc B errPtr ptr3 cap3 paCur saCur hc3_63 hp3_ne hpa_rem hsa_rem h rfl rfl),

set_option maxRecDepth 16384 in
private theorem spk_epilogue_err_at_290 (B : SpkBase ctx m slicePtr bs rb)
    (errPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (paCur saCur : Nat)
    (herr_nz : errPtr ≠ 0#64) (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hs : SpkSavedRegs rb r) (hx1 : r.x1 = errPtr) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x290#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 56 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  spk_base_hdr; have _hfree : m.freeStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.2.2.2.1
  have _hv := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x2b4
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  spk_norm_saved_with hs,
    { r with
      x1 := errPtr, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 }, [hx1]
  sym_bind_regs rOpen; spk_open_3vecs_pairs
  refine Reaches.mono_pre (by
    dsimp only [VecHdrOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hp1p, Entails.of_eq hp2p, Entails.of_eq hp3p]; exact Entails.rfl) ?_
  split_seg rb.x0 [16, 72]; apply reaches_pull_ctx_regs ctx
  sym_steps; sym_branch hcbz_err
  · exfalso; exact herr_nz (beq_iff_eq.mp hcbz_err)
  · sym_steps
    refine spk_reaches_clear_vec_buf m.Block ptr1 cap1 rec.publicKey hle1 hbd1 (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_clear_vec_buf m.Block ptr2 cap2 rec.privateKey hle2 hbd2 (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_clear_vec_buf m.Block ptr3 cap3 rec.signature hle3 hbd3 (by sep_frame; exact Entails.rfl) ?_
    spk_forget_3vec_hdrs
    forget_u64 (rb.sp - 224#64 + 80#64) (BitVec.ofNat 64 rec.signature.length)
    forget_u64 (rb.sp - 224#64 + 88#64) rec.timestamp
    forget_pts (rb.sp - 224#64 + 96#64) (leBytes32 rec.id) 4 (by simp)
    merge_seg (rb.sp - 224#64) [16, 16, 8, 16, 8, 16, 8, 8, 4, 4, 56]
    apply reaches_pull_ctx_regs ctx; dsimp only [FreeSlotOwn]
    spk_free_branch cap1, ptr1, hc1, 0x2b8, 0x2b4,
      (fun h => spk_err_free2_at_2b8 B errPtr ptr2 ptr3 cap2 cap3 paCur saCur hc2 hp2 hc3 hp3
        hpa_rem hsa_rem h rfl rfl rfl rfl), vecNoneNicheWord

private theorem spk_err0_to_epilogue (B : SpkBase ctx m slicePtr bs rb)
    (errPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (paCur saCur : Nat)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur) (hs : SpkSavedRegs rb r) (hx1 : r.x1 = errPtr) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x290#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToU64 (rb.sp - 224#64 + 104#64) .full (rb.sp - 224#64) ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗ CliProstDecodeErr0Own m.Block errPtr ∗
        ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  refine Reaches.mono_pre (by sep_rw [cliProstDecodeErr0Own_peek_nz m.Block errPtr]; exact Entails.rfl) ?_
  sym_open_inv as ⟨herr_nz⟩; sep_rw [prostDecodeErrorBox4_of_err0 m.Block errPtr]
  forget_u64 (rb.sp - 224#64 + 104#64) (rb.sp - 224#64); merge_seg (rb.sp - 224#64 + 104#64) [8, 48]
  exact Reaches.mono_pre (by sep_frame) (spk_epilogue_err_at_290 B errPtr rec paCur saCur herr_nz hpa_rem hsa_rem hs hx1)

set_option maxRecDepth 16384 in
private theorem spk_epilogue_ok_at_290 (B : SpkBase ctx m slicePtr bs rb)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (paCur saCur : Nat) (hopt : opt = some rec) (hpa_rem : physOut ≤ paCur)
    (hsa_rem : slotsOut ≤ saCur) (hs : SpkSavedRegs rb r) (hx1 : r.x1 = 0#64) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x290#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 56 ∗ ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  subst hopt; spk_base_hdr
  rcases spk_off_eq (rb.sp - 224#64) with ⟨_, _, _, _, _, _, _h24_64, _h24_80⟩
  dsimp only [SpkSavedArea, SpkFieldsStackOwn, SpkDecodePost]
  spk_norm_saved_with hs,
    { r with
      x1 := 0#64, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 }, [hx1]
  refine spk_reaches_materialize_any (rb.sp - 224#64 + 100#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  sym_bind_regs rOpen; spk_open_3vecs_pairs
  have hp80 := (ptsToU64_pair_eq (rb.sp - 224#64 + 80#64) (BitVec.ofNat 64 rec.signature.length) rec.timestamp).symm
  have hp96 := (id_pad4_append (rb.sp - 224#64 + 96#64) rec.id pad4 hpad4).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp80 hp96
  refine Reaches.mono_pre (by
    dsimp only [VecHdrOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hp1p, Entails.of_eq hp2p, Entails.of_eq hp3p, Entails.of_eq hp80, Entails.of_eq hp96]
    exact Entails.rfl) ?_
  split_seg rb.x0 [16, 16, 16, 16, 16, 8]; apply reaches_pull_ctx_regs ctx; sym_steps
  spk_forget_3vec_hdrs
  forget_u64p (rb.sp - 224#64 + 80#64) (BitVec.ofNat 64 rec.signature.length) rec.timestamp
  forget_pts (rb.sp - 224#64 + 96#64) (leBytes32 rec.id ++ pad4) 8 (by simp [hpad4])
  merge_seg (rb.sp - 224#64) [16, 16, 8, 16, 8, 16, 16, 8, 56]
  apply reaches_pull_ctx_regs ctx; sym_stack_free; sym_bind_regs rEnd
  refine AtomSep.Reaches.ret (Q := fun _ => StackBelow rb.sp (224 + spkDecodeSubStack m) ∗
    (SignedPreKeyDecodeResultOwn m.Block rb.x0 (some rec) ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physOut slotsOut))
    rfl (spk_csp_of_epilogue (rEnd := rEnd) hs) (Entails.trans ?_ (AtomSep.bupd_intro _))
  have hx9_rt : leBytes64 (word64OfBytesLE (leBytes32 rec.id ++ pad4) 0) =
      leBytes32 rec.id ++ pad4 := leBytes64_word64_id_pad4 rec.id pad4 hpad4
  rw [Nat.add_comm (spkDecodeSubStack m) 224,
    AtomSep.Pure.leBytes128_append rec.timestamp (BitVec.ofNat 64 rec.signature.length), hx9_rt]
  have hs0 := ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 cap1) ptr1
  have hs16 := ptsToU64_pair_eq (rb.x0 + 16#64) (BitVec.ofNat 64 rec.publicKey.length) (BitVec.ofNat 64 cap2)
  have hs32 := ptsToU64_pair_eq (rb.x0 + 32#64) ptr2 (BitVec.ofNat 64 rec.privateKey.length)
  have hs48 := ptsToU64_pair_eq (rb.x0 + 48#64) (BitVec.ofNat 64 cap3) ptr3
  have hs64 := ptsToU64_pair_eq (rb.x0 + 64#64) (BitVec.ofNat 64 rec.signature.length) rec.timestamp
  have hs80 := id_pad4_append (rb.x0 + 80#64) rec.id pad4 hpad4
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs16 hs32 hs48 hs64 hs80
  rw [hs0, hs16, hs32, hs48, hs64, hs80]
  have hrec := pack_spk_record m.Block rb.x0 ptr1 ptr2 ptr3 cap1 cap2 cap3 rec pad4
    B.hsret_bd hpad4 hle1 hc1 hp1 hbd1 hle2 hc2 hp2 hbd2 hle3 hc3 hp3 hbd3
  dsimp only [VecHdrOwn] at hrec; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec
  unfold SignedPreKeyDecodeResultOwn; dsimp only []; sep_rw [hrec, m.Heap_mono hpa_rem hsa_rem]; sep_frame

set_option maxRecDepth 16384 in
private theorem spk_push_err_at_288 (B : SpkBase ctx m slicePtr bs rb)
    (errPtr msgPtr fieldPtr fieldLen : BitVec 64) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (paCur saCur : Nat) (hopt : opt = none)
    (hpa_push : IO_STEP_PHYS ≤ paCur) (hsa_push : IO_STEP_SLOTS ≤ saCur)
    (hpa_rem : physOut ≤ paCur - IO_STEP_PHYS) (hsa_rem : slotsOut ≤ saCur - IO_STEP_SLOTS)
    (hs : SpkSavedRegs rb r) (hx0 : r.x0 = rb.sp - 224#64 + 112#64)
    (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = 27#64) (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x288#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗ ptsToU64 (rb.sp - 224#64 + 112#64) .full errPtr ∗
        ptsToUninit (rb.sp - 224#64 + 120#64) 40 ∗ CliProstDecodeErr0Own m.Block errPtr ∗
        ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  subst hopt; spk_base_hdr
  have hc128 : mallocPhysCost (32 * Nat.max 4 (2 * 0)) = 137216 ∧
      mallocSlotsCost (32 * Nat.max 4 (2 * 0)) = 32 := by decide
  have hpa_after : physOut ≤ prostPushPhysAfter 0 0 paCur := by
    unfold prostPushPhysAfter prostGrowPhysAfter prostRawVecGrowOneCap
    simp only [Nat.lt_irrefl, ↓reduceIte, hc128.1]; exact Nat.le_trans hpa_rem (Nat.sub_le_sub_left (by decide) paCur)
  have hsa_after : slotsOut ≤ prostPushSlotsAfter 0 0 saCur := by
    unfold prostPushSlotsAfter prostGrowSlotsAfter prostRawVecGrowOneCap
    simp only [Nat.lt_irrefl, ↓reduceIte, hc128.2]; exact Nat.le_trans hsa_rem (Nat.sub_le_sub_left (by decide) saCur)
  have _hpush_stack : 176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ spkDecodeSubStack m :=
    (spkDecodeSubStack_bounds m).2.2.2.2.1
  have _hv288 := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x288
  have _hoff48 := (spk_off_eq (rb.sp - 224#64)).2.1; dsimp only [SpkSavedArea]
  spk_norm_saved_with hs,
    { r with
      x0 := rb.sp - 224#64 + 112#64, x1 := msgPtr, x2 := 27#64, x3 := fieldPtr,
      x4 := fieldLen, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 }, [hx0, hx1, hx2, hx3, hx4]
  sym_open_inv [CliProstDecodeErr0Own] as ⟨kindBytes, hkind⟩
  let entry : ProstStackEntry := ⟨msgPtr, 27#64, fieldPtr, fieldLen⟩
  have _hbud : ProstPushBudgetOk 0 ([] : List ProstStackEntry).length paCur saCur := by
    unfold ProstPushBudgetOk prostRawVecGrowOneCap ProstGrowBudgetOk
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte, hc128.1, hc128.2]
    exact ⟨by decide, Nat.le_trans (by decide) hpa_push, Nat.le_trans (by decide) hsa_push⟩
  sym_call (B.hext.wire.prost_err_push_ok (rb.sp - 224#64 + 112#64) .full errPtr kindBytes 0 [] entry paCur saCur)
  have hs_call := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
  refine Reaches.mono_pre (by
    sep_rw [prostDecodeErrorInner_peek_nz m.Block errPtr kindBytes (prostPushCapAfter 0 0) [entry]]; exact Entails.rfl) ?_
  sym_open_inv as ⟨herr_nz⟩
  sep_rw [prostDecodeErrorBox4_of_inner (block := m.Block) (boxPtr := errPtr) (cap := prostPushCapAfter 0 0) (es := [entry]) hkind (by decide)]
  sym_steps; forget_u64 (rb.sp - 224#64 + 112#64) errPtr
  merge_seg (rb.sp - 224#64 + 104#64) [8, 8, 40]; apply reaches_pull_ctx_regs ctx
  refine reaches_perm_from_2nd
    (spk_epilogue_err_at_290 B errPtr rec (prostPushPhysAfter 0 0 paCur) (prostPushSlotsAfter 0 0 saCur)
      herr_nz hpa_after hsa_after (spkSavedRegs_step hs_call) rfl)
    (by unfold SpkSavedArea; sep_frame)

set_option maxRecDepth 16384 in
private theorem spk_from_err_at_174 (B : SpkBase ctx m slicePtr bs rb)
    (kindWord : BitVec 64) (k : Nat) (tail40 : List (BitVec 8))
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (paCur saCur : Nat) (hopt : opt = none) (hk11 : k < 11)
    (hkw : kindWord = speTagBaseWord + BitVec.ofNat 64 k) (htail40 : tail40.length = 40)
    (hpa_from : IO_STEP_PHYS ≤ paCur) (hsa_from : IO_STEP_SLOTS ≤ saCur)
    (hpa_rem : physOut ≤ paCur - IO_STEP_PHYS) (hsa_rem : slotsOut ≤ saCur - IO_STEP_SLOTS)
    (hs : SpkSavedRegs rb r) (hx8 : r.x8 = kindWord) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x174#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 112#64) 8 ∗
        ptsTo (rb.sp - 224#64 + 120#64) .full tail40 ∗ ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  subst hopt; spk_base_hdr
  have _hpa72 : mallocPhysCost 72 ≤ paCur := Nat.le_trans (by decide) hpa_from
  have _hsa72 : mallocSlotsCost 72 ≤ saCur := Nat.le_trans (by decide) hsa_from
  have hpa_after : physOut ≤ paCur - mallocPhysCost 72 := Nat.le_trans hpa_rem (Nat.sub_le_sub_left (by decide) paCur)
  have hsa_after : slotsOut ≤ saCur - mallocSlotsCost 72 := Nat.le_trans hsa_rem (Nat.sub_le_sub_left (by decide) saCur)
  have _hsp0_224 := spk_sub224_bound B.hsp224
  have _hfrom_stack : 32 + m.mallocStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.2.1
  have _hv17c := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x17c
  have _hoff48 := (spk_off_eq (rb.sp - 224#64)).2.1; dsimp only [SpkSavedArea]
  spk_norm_saved_with hs,
    { r with
      x8 := kindWord, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 }, [hx8]
  sym_steps to 0x17c
  have _h112_bd : (rb.sp - 224#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hcomb := pack_ptsTo_u64_tail (rb.sp - 224#64 + 112#64) kindWord tail40 (by simp [htail40])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomb; sep_rw [Entails.of_eq hcomb]
  have hlen48 : (leBytes64 kindWord ++ tail40).length = 48 := by simp [leBytes64, htail40]
  sym_call (B.hext.wire.prost_err_from_ok (rb.sp - 224#64 + 112#64) .full (leBytes64 kindWord ++ tail40) paCur saCur)
  have hs_call := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›; sym_bind_regs rFrom
  have hkind_ok := prostKindNonOwning_of_word tail40 htail40 hk11 hkw
  refine Reaches.mono_pre (by
    sep_rw [prostDecodeErrorInner_peek_nz m.Block rFrom.x0 (leBytes64 kindWord ++ tail40) 0 []]; exact Entails.rfl) ?_
  sym_open_inv as ⟨herr_nz⟩
  sep_rw [prostDecodeErrorBox4_of_inner (block := m.Block) (boxPtr := rFrom.x0) (cap := 0) (es := []) hkind_ok (by decide)]
  sym_steps to 0x290; forget_pts (rb.sp - 224#64 + 112#64) (leBytes64 kindWord ++ tail40) 48 hlen48
  merge_seg (rb.sp - 224#64 + 104#64) [8, 48]; apply reaches_pull_ctx_regs ctx
  refine reaches_perm_from_2nd
    (spk_epilogue_err_at_290 B rFrom.x0 rec (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
      herr_nz hpa_after hsa_after (spkSavedRegs_step hs_call) rfl)
    (by unfold SpkSavedArea; sep_frame)

private theorem spk_after_field_at_5c (B : SpkBase ctx m slicePtr bs rb)
    (rec' : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (nextBs : List (BitVec 8)) (curLen paNext saNext : Nat) (hlt : nextBs.length < curLen)
    (hle_bs : nextBs.length ≤ bs.length) (hdrop : nextBs = bs.drop (bs.length - nextBs.length))
    (hopt : opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs)
    (hpa_next : spkLoopPhys (spkDecodeSteps nextBs.length rec' nextBs) ≤ paNext)
    (hsa_next : spkLoopSlots (spkDecodeSteps nextBs.length rec' nextBs) ≤ saNext)
    (hpa_rem : physOut ≤ paNext - spkLoopPhys (spkDecodeSteps nextBs.length rec' nextBs))
    (hsa_rem : slotsOut ≤ saNext - spkLoopSlots (spkDecodeSteps nextBs.length rec' nextBs))
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x5c#64)
      (SpkLoopState ctx m slicePtr dqSlice bs nextBs rec' paNext saNext rb r)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have _hcode := B.hcode; have _hoff56 := (spk_off_eq (rb.sp - 224#64)).1
  dsimp only [SpkLoopState, SpkSavedArea]; spk_norm_saved hs
  sym_open_inv [CliProstBufCursorOwn] as ⟨hbpp_bd, hsl_bd, hnext_bd⟩
  sym_steps; sym_branch hcbz_rem
  · have hlen0 : nextBs.length = 0 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcbz_rem); have := B.hbs_cap; unfold FILE_CAP at this
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nextBs.length < 2 ^ 64)] at ht
    have hnil : nextBs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil; sym_steps to 0x290
    refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
    merge_seg (rb.sp - 224#64 + 104#64) [8, 48]; apply reaches_pull_ctx_regs ctx
    refine reaches_perm_from_2nd
      (spk_epilogue_ok_at_290 B rec' opt paNext saNext hopt (by omega) (by omega) (spkSavedRegs_step hs) rfl)
      (by unfold SpkSavedArea; sep_frame)
  · have hpos : 1 ≤ nextBs.length := by
      by_contra h0; have hz : nextBs.length = 0 := by omega
      rw [hz] at hcbz_rem; exact Bool.false_ne_true hcbz_rem.symm
    have hpack_cur :
        (ptsToU64 (rb.sp - 224#64 + 104#64) .full (rb.sp - 224#64) ∗
         ptsToU64 (rb.sp - 224#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) ∗
         ptsToU64 (rb.sp - 224#64 + 8#64) .full (BitVec.ofNat 64 nextBs.length)) ⊢
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs :=
      pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hnext_bd⟩ Entails.rfl
    refine reaches_perm_from_2nd
      (ih nextBs rec' paNext saNext hlt hpos hle_bs hdrop hopt hpa_next hsa_next hpa_rem hsa_rem _ (spkSavedRegs_step hs))
      (by unfold SpkSavedArea; sep_rw [hpack_cur]; sep_frame)

set_option hygiene false in
local macro "spk_finish_push_err" errPtr:term "," fieldPtr:term "," fieldLen:term ","
    paE:term "," saE:term "," hoptE:term "," hpa1:term "," hsa1:term "," hpa2:term "," hsa2:term ","
    hsE:term "," unfExtra:ident* : tactic =>
  `(tactic| (
    split_seg (rb.sp - 224#64 + 112#64) [8, 40]
    apply reaches_pull_ctx_regs ctx; sym_steps to 0x288
    refine reaches_perm_from_2nd
      (spk_push_err_at_288 B $errPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_5Atom.id)
        $fieldPtr $fieldLen rec opt $paE $saE $hoptE $hpa1 $hsa1 $hpa2 $hsa2
        (spkSavedRegs_step $hsE) hoff48 rfl rfl rfl rfl)
      (by unfold SpkSavedArea $unfExtra* ptsToU64; sep_frame)))

private theorem spk_from_and_push_at_260 (B : SpkBase ctx m slicePtr bs rb)
    (kindBytes : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (paCur saCur : Nat)
    (hopt : opt = none) (hkind : ProstKindNonOwning kindBytes)
    (hpa_in : 2 * IO_STEP_PHYS ≤ paCur) (hsa_in : 2 * IO_STEP_SLOTS ≤ saCur)
    (hpa_rem : physOut ≤ paCur - 2 * IO_STEP_PHYS) (hsa_rem : slotsOut ≤ saCur - 2 * IO_STEP_SLOTS)
    (hs : SpkSavedRegs rb r) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x260#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗ SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗ ptsTo (rb.sp - 224#64 + 112#64) .full kindBytes ∗
        ptsToUninit rb.x0 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  spk_base_hdr; have _hsp0_224 := spk_sub224_bound B.hsp224
  have _hfrom_stack : 32 + m.mallocStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.2.1
  have _hv264 := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x264
  have hoff48 := (spk_off_eq (rb.sp - 224#64)).2.1
  dsimp only [SpkSavedArea]; spk_norm_saved hs; sym_steps to 0x264
  have _h112_bd : (rb.sp - 224#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hm72 : mallocPhysCost 72 ≤ IO_STEP_PHYS ∧ mallocSlotsCost 72 ≤ IO_STEP_SLOTS := by decide
  have _hpa72 : mallocPhysCost 72 ≤ paCur := by have := hm72.1; omega
  have _hsa72 : mallocSlotsCost 72 ≤ saCur := by have := hm72.2; omega
  have _hkind_len : kindBytes.length = 48 := hkind.1
  sym_call (B.hext.wire.prost_err_from_ok (rb.sp - 224#64 + 112#64) .full kindBytes paCur saCur)
  have hs_call := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›; sym_bind_regs rFrom
  sep_rw [cliProstDecodeErr0Own_of_inner m.Block rFrom.x0 kindBytes hkind]
  forget_pts (rb.sp - 224#64 + 112#64) kindBytes 48 hkind.1
  spk_finish_push_err rFrom.x0, (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_10Atom.id), 9#64,
    (paCur - mallocPhysCost 72), (saCur - mallocSlotsCost 72), hopt,
    (by have := hm72.1; omega), (by have := hm72.2; omega),
    (by have := hm72.1; omega), (by have := hm72.2; omega), hs_call,

private theorem spk_branch_bytes_tag_ok (B : SpkBase ctx m slicePtr bs rb)
    (which : SpkBytesField) (wt : WireType) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (rest : List (BitVec 8))
    (curLen curSteps paCur saCur : Nat) (hsteps_pos : 1 ≤ curSteps)
    (S : SpkStepCtx bs rest curLen curSteps paCur saCur physOut slotsOut)
    (hopt_step : match SignedPreKeyRecordStructure.mergeField rec (spkBytesTagNum which) wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + spkBytesEntryOff which)
      (SpkLoopState ctx m slicePtr dqSlice bs rest rec paCur saCur rb r)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  spk_base_hdr
  have _hv54 := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x54
  have _hvf4 := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0xf4
  have _hv108 := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x108
  have _hbm_stack : 224 + cliBytesMergeSubStack m ≤ spkDecodeSubStack m := by
    have hb2 := (spkDecodeSubStack_bounds m).2.1; unfold cliBytesMergeSubStack; omega
  rcases spk_off_eq (rb.sp - 224#64) with ⟨_hoff56, hoff48, _, _, _h24_24, _h24_48, _, _⟩
  obtain ⟨hstep_le, _hmax_le⟩ := spkBytesMergeStepPhys_le_two_ioStep (Nat.le_trans S.hrest_le B.hbs_cap)
  rcases spk_bm_budget hstep_le hsteps_pos S.hpa_cur S.hsa_cur S.hpa_rem S.hsa_rem with
    ⟨_hpa_bm, _hsa_bm, hpa_e1, hsa_e1, hpa_e2, hsa_e2, hnext_bud⟩
  have _hr62 : rest.length < 2 ^ 62 := by have := B.hbs_cap; unfold FILE_CAP at this; have := S.hrest_le; omega
  have hsplit_bs := ptsTo_split_at_drop (dq := dqSlice) B.hslice_bd S.hrest_le S.hrest_drop
  dsimp only [SpkLoopState, SpkSavedArea, SpkFieldsStackOwn]; spk_norm_saved hs; rw [hsplit_bs]
  have hmerge_eq : SignedPreKeyRecordStructure.mergeField rec (spkBytesTagNum which) wt rest =
      (mergeBytes wt rest).map fun (v, r') => (spkBytesFieldSet rec v which, r') := by cases which <;> rfl
  let paAfter := paCur - 2 * bytesMergeStepPhys (Nat.max 72 (2 * rest.length))
  have hcont : ∀ (rBm : MachineRegs) (hs_bm : SpkSavedRegs rb rBm),
      Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id +
          match which with | .pubKey => 0xf8#64 | .privKey => 0x58#64 | .sig => 0x10c#64)
        (ctx ∗ regsOwn rBm ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
          ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)) ∗
          ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗ ptsToUninit rb.x0 88 ∗
          ptsToU32 (rb.sp - 224#64 + 96#64) .full rec.id ∗ ptsToU64 (rb.sp - 224#64 + 88#64) .full rec.timestamp ∗
          ptsToUninit (rb.sp - 224#64 + 100#64) 4 ∗ SpkOtherVecs m.Block (rb.sp - 224#64) rec which ∗
          (match mergeBytes wt rest with
            | some (valBs, nextBs) =>
              ⌜rBm.x0 = 0#64⌝ ∗ RustVecU8Own m.Block (rb.sp - 224#64 + spkBytesFieldOff which) .full valBs ∗
              CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
                (slicePtr + BitVec.ofNat 64 (bs.length - rest.length + (rest.length - nextBs.length))) nextBs ∗
              ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest ∗ m.Heap paAfter (saCur - 72)
            | none =>
              RustVecU8Own m.Block (rb.sp - 224#64 + spkBytesFieldOff which) .full (spkBytesFieldGet rec which) ∗
              ptsToU64 (rb.sp - 224#64 + 104#64) .full (rb.sp - 224#64) ∗ ptsToUninit (rb.sp - 224#64) 16 ∗
              ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest ∗
              CliProstDecodeErr0Own m.Block rBm.x0 ∗ m.Heap paAfter (saCur - 72)))
        (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
    intro rBm hs_bm
    have hsp_b := hs_bm.1; have hx29_b := hs_bm.2.1; have hx19_b := hs_bm.2.2.1; have hx24_b := hs_bm.2.2.2.1
    cases hm : mergeBytes wt rest with
    | some p =>
      rcases p with ⟨valBs, nextBs⟩
      rw [hmerge_eq, hm] at hopt_step; dsimp only [Option.map] at hopt_step ⊢
      sep_rw [Entails.of_eq hsplit_bs.symm]
      obtain ⟨_, hnext1, hnext_drop⟩ := mergeBytes_some_suffix hm
      obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain S.hrest_le S.hrest_drop (by omega) hnext_drop
      sym_open_inv as ⟨hx0_0⟩
      rw [show bs.length - rest.length + (rest.length - nextBs.length) = bs.length - nextBs.length by
        have := S.hrest_le; omega]
      rcases hnext_bud _ hopt_step.2 with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
      cases which <;> dsimp only [spkBytesFieldOff, spkBytesFieldSet, SpkOtherVecs] at hopt_step hpa_n hsa_n hpa_rn hsa_rn ⊢ <;>
        (sym_branch hbr
         all_goals first
           | (exfalso; rw [hx0_0] at hbr; simp at hbr; done)
           | (refine reaches_perm_from_2nd
                (spk_after_field_at_5c B _ opt nextBs curLen paAfter (saCur - 72)
                  (by have := S.hrest_lt; omega) hn_le_bs hn_drop_bs hopt_step.1
                  hpa_n hsa_n hpa_rn hsa_rn ih (spkSavedRegs_step hs_bm hsp_b hx29_b hx19_b hx24_b))
                (by unfold SpkSavedArea SpkFieldsStackOwn; sep_frame)))
    | none =>
      rw [hmerge_eq, hm] at hopt_step; dsimp only [Option.map] at hopt_step ⊢
      refine reaches_rw_regs (r' := { rBm with
          x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 })
        (by cases rBm; dsimp at hsp_b hx29_b hx19_b hx24_b; subst hsp_b hx29_b hx19_b hx24_b; rfl) ?_
      sep_rw [Entails.of_eq hsplit_bs.symm]
      refine Reaches.mono_pre (by sep_rw [cliProstDecodeErr0Own_peek_nz m.Block rBm.x0]; exact Entails.rfl) ?_
      sym_open_inv as ⟨herr_nz⟩
      cases which <;> dsimp only [spkBytesFieldOff, spkBytesFieldGet, SpkOtherVecs] at ⊢ <;>
        (sym_branch hbr
         all_goals first
           | (exfalso; simp only [bne_eq_false_iff_eq, beq_iff_eq] at hbr; exact herr_nz hbr)
           | (forget_u64 (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
              spk_finish_push_err rBm.x0, _, _, paAfter, (saCur - 72), hopt_step,
                hpa_e1, hsa_e1, hpa_e2, hsa_e2, hs_bm, SpkFieldsStackOwn))
  cases which <;> dsimp only [spkBytesEntryOff, spkBytesFieldOff, spkBytesFieldGet, SpkOtherVecs] at hcont ⊢
  on_goal 1 =>
    sym_steps to 0xf4
    sym_call (cli_prost_bytes_merge_atom_ok m wt (rb.sp - 224#64 + 16#64) (rb.sp - 224#64 + 104#64)
      (rb.sp - 224#64) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rec.publicKey rest paCur saCur B.hpl B.hctx B.hext)
  on_goal 2 =>
    sym_steps to 0x54
    sym_call (cli_prost_bytes_merge_atom_ok m wt (rb.sp - 224#64 + 40#64) (rb.sp - 224#64 + 104#64)
      (rb.sp - 224#64) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rec.privateKey rest paCur saCur B.hpl B.hctx B.hext)
  on_goal 3 =>
    sym_steps to 0x108
    sym_call (cli_prost_bytes_merge_atom_ok m wt (rb.sp - 224#64 + 64#64) (rb.sp - 224#64 + 104#64)
      (rb.sp - 224#64) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rec.signature rest paCur saCur B.hpl B.hctx B.hext)
  all_goals
    have hcs_bm := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›; sym_bind_regs rBm
    exact Reaches.mono_pre (by cases mergeBytes wt rest <;> (dsimp only; unfold SpkSavedArea; sep_perm)) (hcont rBm hcs_bm)

private theorem spk_branch_tag1_at_114 (B : SpkBase ctx m slicePtr bs rb)
    (wt : WireType) (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (rest : List (BitVec 8)) (curLen curSteps paCur saCur : Nat)
    (S : SpkStepCtx bs rest curLen curSteps paCur saCur physOut slotsOut)
    (hopt_step : match SignedPreKeyRecordStructure.mergeField rec 1 wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0 = BitVec.ofNat 64 wt.toNat) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x114#64)
      (SpkLoopState ctx m slicePtr dqSlice bs rest rec paCur saCur rb r)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  spk_base_hdr; have _hsp0_224 := spk_sub224_bound B.hsp224
  have _hv11c := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x11c
  have _hv1e4 := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x1e4
  have _hdv_stack : 160 + m.mallocStackNeed ≤ spkDecodeSubStack m := by have h := (spkDecodeSubStack_bounds m).2.2.1; omega
  have _hfrom_stack : 32 + m.mallocStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.2.1
  rcases spk_off_eq (rb.sp - 224#64) with ⟨_hoff56, hoff48, _hoff40, _hoff39, _, _, _, _⟩
  dsimp only [SpkLoopState, SpkSavedArea, SpkFieldsStackOwn]
  spk_norm_saved_with hs,
    { r with
      x0 := BitVec.ofNat 64 wt.toNat, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 }, [hx0_wt]
  rcases spk_step1_budget S.hpa_cur S.hsa_cur S.hpa_rem S.hsa_rem with
    ⟨_, _, _, _, _hpa72, _hsa72, hpa_p1, hsa_p1, hpa_p2, hsa_p2, _, _, hnext_bud⟩
  sym_branch hcbnz_wt
  · have hwt_ne : wt ≠ .varint := fun heq => by subst heq; simp [WireType.toNat] at hcbnz_wt
    have hopt_none : opt = none := by
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeUint32] at hopt_step; simp [hwt_ne] at hopt_step; exact hopt_step
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
    split_seg (rb.sp - 224#64 + 112#64) [8, 1, 1, 38]; sym_steps to 0x1e4
    refine spk_reaches_materialize_any (rb.sp - 224#64 + 122#64) 38 (by sep_frame; exact Entails.rfl) fun pad38 hpad38 => ?_
    have _h112_bd : (rb.sp - 224#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
    let bActual := (BitVec.ofNat 64 wt.toNat).truncate 8
    let kindBs := leBytes64 0x8000000000000006#64 ++ ([bActual] ++ ([0#8] ++ pad38))
    have hcomb := pack_kind_u64_u8_u8_tail (rb.sp - 224#64 + 112#64) 0x8000000000000006#64 bActual 0#8 pad38 hpad38
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomb; sep_rw [Entails.of_eq hcomb]
    have _hkind_len : kindBs.length = 48 := by simp [kindBs, leBytes64, hpad38]
    sym_call (B.hext.wire.prost_err_from_ok (rb.sp - 224#64 + 112#64) .full kindBs paCur saCur)
    have hs_f := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›; sym_bind_regs rFrom
    have hkind_ok : ProstKindNonOwning kindBs :=
      prostKindNonOwning_of_word ([bActual] ++ ([0#8] ++ pad38)) (by simp [hpad38]) (k := 6) (by decide) rfl
    sep_rw [cliProstDecodeErr0Own_of_inner m.Block rFrom.x0 kindBs hkind_ok]
    forget_pts (rb.sp - 224#64 + 112#64) kindBs 48 hkind_ok.1
    spk_finish_push_err rFrom.x0, (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_6Atom.id), 2#64,
      (paCur - mallocPhysCost 72), (saCur - mallocSlotsCost 72), hopt_none,
      hpa_p1, hsa_p1, hpa_p2, hsa_p2, hs_f, SpkFieldsStackOwn
  · have hwt_eq : wt = .varint := by cases wt <;> first | rfl | (simp [WireType.toNat] at hcbnz_wt)
    subst hwt_eq
    have hsplit_bs := ptsTo_split_at_drop (dq := dqSlice) B.hslice_bd S.hrest_le S.hrest_drop
    rw [hsplit_bs]; sym_steps to 0x11c
    have hr64 : rest.length < 2 ^ 64 := by have := B.hbs_cap; unfold FILE_CAP at this; have := S.hrest_le; omega
    sym_call (cli_prost_decode_varint_atom_ok m (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
      (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest paCur saCur hr64 B.hpl B.hctx B.hext)
    have hs_dv := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
    cases hdv : decodeVarint rest with
    | some p =>
      rcases p with ⟨val, nextBs⟩; dsimp only []; sep_rw [Entails.of_eq hsplit_bs.symm]
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeUint32] at hopt_step
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, hdv, Option.map_some] at hopt_step
      obtain ⟨k, hkpos, hkle, hndrop⟩ := decodeVarintAux_suffix rest 0 0 val nextBs hdv
      have hn_lt_rest : nextBs.length < rest.length := by rw [hndrop, List.length_drop]; omega
      obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain S.hrest_le S.hrest_drop
        (suffix_of_drop_k hkle hndrop).1 (suffix_of_drop_k hkle hndrop).2
      sym_open_inv as ⟨hx0_0, hx1_val⟩
      rw [hx1_val, show bs.length - rest.length + (rest.length - nextBs.length) = bs.length - nextBs.length by
        have := S.hrest_le; omega]
      sym_branch htbz
      · sym_steps to 0x5c
        rcases hnext_bud _ (Nat.le_of_succ_le hopt_step.2) with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
        refine reaches_perm_from_2nd
          (spk_after_field_at_5c B { rec with id := val.setWidth 32 } opt nextBs curLen paCur saCur
            (by have := S.hrest_lt; omega) hn_le_bs hn_drop_bs hopt_step.1 hpa_n hsa_n hpa_rn hsa_rn ih
            (spkSavedRegs_step hs_dv))
          (by unfold SpkSavedArea SpkFieldsStackOwn ptsToU32; sep_frame)
      · exfalso; rw [hx0_0] at htbz; cases htbz
    | none =>
      sym_bind_regs rDv; dsimp only []; sep_rw [Entails.of_eq hsplit_bs.symm]
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeUint32] at hopt_step
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, hdv, Option.map_none] at hopt_step
      sym_open_inv as ⟨hx0_1⟩
      refine Reaches.mono_pre (by sep_rw [cliProstDecodeErr0Own_peek_nz m.Block rDv.x1]; exact Entails.rfl) ?_
      sym_open_inv as ⟨herr_nz⟩; sym_branch htbz
      · exfalso; rw [hx0_1] at htbz; cases htbz
      · sym_branch hcbz_x1
        · exfalso; exact herr_nz (beq_iff_eq.mp hcbz_x1)
        · forget_u64 (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          spk_finish_push_err rDv.x1, (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_6Atom.id), 2#64,
            (paCur - mallocPhysCost 72), (saCur - mallocSlotsCost 72), hopt_step,
            hpa_p1, hsa_p1, hpa_p2, hsa_p2, hs_dv, SpkFieldsStackOwn

private theorem spk_branch_tag5_at_b0 (B : SpkBase ctx m slicePtr bs rb)
    (wt : WireType) (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (rest : List (BitVec 8)) (curLen curSteps paCur saCur : Nat)
    (S : SpkStepCtx bs rest curLen curSteps paCur saCur physOut slotsOut)
    (hopt_step : match SignedPreKeyRecordStructure.mergeField rec 5 wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0 = BitVec.ofNat 64 wt.toNat) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0xb0#64)
      (SpkLoopState ctx m slicePtr dqSlice bs rest rec paCur saCur rb r)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have _hcode := B.hcode
  rcases spk_off_eq (rb.sp - 224#64) with ⟨_hoff56, _hoff48, _hoff40, _hoff39, _, _, _, _⟩
  dsimp only [SpkLoopState, SpkSavedArea, SpkFieldsStackOwn]
  spk_norm_saved_with hs,
    { r with
      x0 := BitVec.ofNat 64 wt.toNat, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 }, [hx0_wt]
  rcases spk_step1_budget S.hpa_cur S.hsa_cur S.hpa_rem S.hsa_rem with
    ⟨hpa_2, hsa_2, hpa_r2, hsa_r2, _, _, _, _, _, _, _, _, hnext_bud⟩
  sym_steps; sym_branch hbne_wt
  · have hwt_ne : wt ≠ .sixtyFourBit := fun heq => by subst heq; simp [WireType.toNat] at hbne_wt
    have hopt_none : opt = none := by
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeFixed64] at hopt_step; simp [hwt_ne] at hopt_step; exact hopt_step
    sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
    refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
    split_seg (rb.sp - 224#64 + 112#64) [8, 1, 1, 38]; sym_steps to 0x260
    refine spk_reaches_materialize_any (rb.sp - 224#64 + 122#64) 38 (by sep_frame; exact Entails.rfl) fun pad38 hpad38 => ?_
    let bActual := (BitVec.ofNat 64 wt.toNat).truncate 8
    have hcomb := pack_kind_u64_u8_u8_tail (rb.sp - 224#64 + 112#64) 0x8000000000000006#64 bActual 1#8 pad38 hpad38
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomb; sep_rw [Entails.of_eq hcomb]
    apply reaches_pull_ctx_regs ctx
    refine reaches_perm_from_2nd
      (spk_from_and_push_at_260 B _ rec opt paCur saCur hopt_none
        (prostKindNonOwning_of_word ([bActual] ++ ([1#8] ++ pad38)) (by simp [hpad38]) (k := 6) (by decide) rfl)
        hpa_2 hsa_2 hpa_r2 hsa_r2 (spkSavedRegs_step hs))
      (by unfold SpkSavedArea SpkFieldsStackOwn; sep_frame)
  · have hwt_eq : wt = .sixtyFourBit := by cases wt <;> first | rfl | (simp [WireType.toNat] at hbne_wt)
    subst hwt_eq
    sym_open_inv [CliProstBufCursorOwn] as ⟨hbpp_bd, hsl_bd, hrest_bd⟩
    sym_steps; sym_branch hblo8
    · have hlt8 : rest.length < 8 := by
        have hlt_bv : BitVec.ofNat 64 rest.length < 8#64 := by simpa using hblo8
        have := B.hbs_cap; unfold FILE_CAP at this; have := S.hrest_le
        rwa [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)] at hlt_bv
      have hopt_none : opt = none := by
        dsimp only [SignedPreKeyRecordStructure.mergeField, mergeFixed64] at hopt_step
        rcases rest with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩
        any_goals simpa using hopt_step
        simp at hlt8; omega
      refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
      split_seg (rb.sp - 224#64 + 112#64) [8, 40]; sym_steps to 0x260
      refine spk_reaches_materialize_any (rb.sp - 224#64 + 120#64) 40 (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
      have hcomb := pack_ptsTo_u64_tail (rb.sp - 224#64 + 112#64) 0x8000000000000007#64 pad40 (by simp [hpad40])
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomb; sep_rw [Entails.of_eq hcomb]
      apply reaches_pull_ctx_regs ctx
      refine reaches_perm_from_2nd
        (spk_from_and_push_at_260 B (leBytes64 0x8000000000000007#64 ++ pad40) rec opt paCur saCur hopt_none
          (prostKindNonOwning_of_word pad40 hpad40 (k := 7) (by decide) rfl) hpa_2 hsa_2 hpa_r2 hsa_r2 (spkSavedRegs_step hs))
        (by unfold SpkSavedArea SpkFieldsStackOwn; sep_frame)
    · have hge8 : 8 ≤ rest.length := by
        have hnot : ¬ (BitVec.ofNat 64 rest.length < 8#64) := by simpa using hblo8
        have := B.hbs_cap; unfold FILE_CAP at this; have := S.hrest_le
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)] at hnot
        change ¬ rest.length < 8 at hnot; omega
      rcases rest with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, nextBs⟩⟩⟩⟩⟩⟩⟩⟩
      any_goals (simp at hge8)
      dsimp only [SignedPreKeyRecordStructure.mergeField, mergeFixed64] at hopt_step
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.map_some] at hopt_step
      have hrl : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs).length = nextBs.length + 8 := by simp
      have hsplit_bs : ptsTo slicePtr dqSlice bs =
          (ptsTo slicePtr dqSlice (bs.take (bs.length - (nextBs.length + 8))) ∗
           ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) dqSlice
             (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs)) := by
        have h := ptsTo_split_at_drop (dq := dqSlice) B.hslice_bd S.hrest_le S.hrest_drop; rwa [hrl] at h
      have hsplit_8 : ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) dqSlice
            (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs) =
          (ptsToU64 (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) dqSlice (le64 b0 b1 b2 b3 b4 b5 b6 b7) ∗
           ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8) + 8)) dqSlice nextBs) := by
        have heq : b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nextBs =
            leBytes64 (le64 b0 b1 b2 b3 b4 b5 b6 b7) ++ nextBs := by rw [leBytes64_le64]; rfl
        conv_lhs => rw [heq]
        have h := ptsTo_append (addr := slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) (dq := dqSlice)
          (bs1 := leBytes64 (le64 b0 b1 b2 b3 b4 b5 b6 b7)) (bs2 := nextBs)
          (by simp [leBytes64]; have := B.hbs_cap; unfold FILE_CAP at this; have := S.hrest_le; rw [hrl] at this; omega)
        rwa [show (leBytes64 (le64 b0 b1 b2 b3 b4 b5 b6 b7)).length = 8 by simp,
          show (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8))) + 8#64 =
            slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8) + 8) by simp [BitVec.ofNat_add, BitVec.add_assoc]] at h
      rw [hrl, hsplit_bs, hsplit_8]; sym_steps to 0x5c
      sep_rw [Entails.of_eq hsplit_8.symm, Entails.of_eq hsplit_bs.symm]
      obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain (next := nextBs) S.hrest_le S.hrest_drop
        (by rw [hrl]; omega) (by rw [hrl, show nextBs.length + 8 - nextBs.length = 8 by omega]; rfl)
      have hptr8 : slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8) + 8) =
          slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length) := by
        have := S.hrest_le; rw [hrl] at this; rw [show bs.length - (nextBs.length + 8) + 8 = bs.length - nextBs.length by omega]
      have hlen8 : BitVec.ofNat 64 (nextBs.length + 8) - 8#64 = BitVec.ofNat 64 nextBs.length :=
        bv64_ofNat_sub (by omega) (by have := B.hbs_cap; unfold FILE_CAP at this; have := S.hrest_le; rw [hrl] at this; omega)
      have hnew_bd : (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)).toNat + nextBs.length ≤ 2 ^ 64 := by
        have h := cursor_advance_bound B.hslice_bd (Nat.sub_le bs.length nextBs.length); rwa [Nat.sub_sub_self hn_le_bs] at h
      have hpack_cur :
          (ptsToU64 (rb.sp - 224#64 + 104#64) .full (rb.sp - 224#64) ∗
           ptsToU64 (rb.sp - 224#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - (nextBs.length + 8) + 8)) ∗
           ptsToU64 (rb.sp - 224#64 + 8#64) .full (BitVec.ofNat 64 (nextBs.length + 8) - 8#64)) ⊢
          CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs := by
        rw [hptr8, hlen8]; exact pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hnew_bd⟩ (by sep_perm)
      rcases hnext_bud _ (Nat.le_of_succ_le hopt_step.2) with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
      apply reaches_pull_ctx_regs ctx
      refine reaches_perm_from_2nd
        (spk_after_field_at_5c B { rec with timestamp := le64 b0 b1 b2 b3 b4 b5 b6 b7 } opt nextBs
          curLen paCur saCur (by have := S.hrest_lt; rw [hrl] at this; omega) hn_le_bs hn_drop_bs
          hopt_step.1 hpa_n hsa_n hpa_rn hsa_rn ih (spkSavedRegs_step hs))
        (by sep_rw [hpack_cur]; unfold SpkSavedArea SpkFieldsStackOwn ptsToU64; sep_frame)

private theorem spk_branch_skip_at_12c (B : SpkBase ctx m slicePtr bs rb)
    (wt : WireType) (tag : Nat) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (rest : List (BitVec 8))
    (curLen curSteps paCur saCur : Nat) (htag_lt : tag < 2 ^ 32)
    (S : SpkStepCtx bs rest curLen curSteps paCur saCur physOut slotsOut)
    (hopt_step : match skipUnknown rec tag wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx1_tag : r.x1.truncate 32 = BitVec.ofNat 32 tag) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x12c#64)
      (SpkLoopState ctx m slicePtr dqSlice bs rest rec paCur saCur rb r)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  spk_base_hdr; have _hv134 := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x134
  have _hsk_stack : 96 * (100 + 1) + 160 + m.mallocStackNeed ≤ spkDecodeSubStack m := (spkDecodeSubStack_bounds m).2.2.1
  have _hoff56 := (spk_off_eq (rb.sp - 224#64)).1
  have hsplit_bs := ptsTo_split_at_drop (dq := dqSlice) B.hslice_bd S.hrest_le S.hrest_drop
  dsimp only [SpkLoopState, SpkSavedArea, SpkFieldsStackOwn]; spk_norm_saved hs; rw [hsplit_bs]
  rcases spk_step1_budget S.hpa_cur S.hsa_cur S.hpa_rem S.hsa_rem with
    ⟨_, _, _, _, _hpa72, _hsa72, _, _, _, _, hpa_e, hsa_e, hnext_bud⟩
  sym_steps to 0x134
  have hr64 : rest.length < 2 ^ 64 := by have := B.hbs_cap; unfold FILE_CAP at this; have := S.hrest_le; omega
  have htag_toNat : (BitVec.ofNat 32 tag).toNat = tag := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag_lt]
  have _h100_lt : 100 < 2 ^ 32 := by decide
  sym_call (cli_prost_skip_field_atom_ok m wt (BitVec.ofNat 32 tag) 100 (rb.sp - 224#64 + 104#64)
    (rb.sp - 224#64) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest paCur saCur hr64 B.hpl B.hctx B.hext)
  have hs_sk := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›; sym_bind_regs rSk; rw [htag_toNat]
  cases hsk : skipField (2 * rest.length + 2) 100 tag wt rest with
  | some nextBs =>
    dsimp only []; sep_rw [Entails.of_eq hsplit_bs.symm]
    dsimp only [skipUnknown, recursionLimit] at hopt_step; rw [hsk] at hopt_step; dsimp only [Option.map] at hopt_step
    obtain ⟨hn_le_r, hn_drop_r⟩ := skipField_some_suffix hsk
    obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain S.hrest_le S.hrest_drop hn_le_r hn_drop_r
    sym_open_inv as ⟨hx0_0⟩
    rw [show bs.length - rest.length + (rest.length - nextBs.length) = bs.length - nextBs.length by
      have := S.hrest_le; omega]
    sym_branch hcbz
    · rcases hnext_bud _ (Nat.le_of_succ_le hopt_step.2) with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
      refine reaches_perm_from_2nd
        (spk_after_field_at_5c B rec opt nextBs curLen paCur saCur (by have := S.hrest_lt; omega)
          hn_le_bs hn_drop_bs hopt_step.1 hpa_n hsa_n hpa_rn hsa_rn ih (spkSavedRegs_step hs_sk))
        (by unfold SpkSavedArea SpkFieldsStackOwn; sep_frame)
    · exfalso; rw [hx0_0] at hcbz; simp at hcbz
  | none =>
    dsimp only []; sep_rw [Entails.of_eq hsplit_bs.symm]
    dsimp only [skipUnknown, recursionLimit] at hopt_step; rw [hsk] at hopt_step; dsimp only [Option.map] at hopt_step
    refine Reaches.mono_pre (by sep_rw [cliProstDecodeErr0Own_peek_nz m.Block rSk.x0]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩; sym_branch hcbz
    · exfalso; exact herr_nz (beq_iff_eq.mp hcbz)
    · sym_steps to 0x290; sym_bind_regs rErr; rw [hopt_step]
      refine Reaches.mono_pre (by unfold SpkSavedArea SpkFieldsStackOwn; sep_frame)
        (spk_err0_to_epilogue (r := rErr) B rSk.x0 rec (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
          hpa_e hsa_e (spkSavedRegs_step hs_sk) rfl)

set_option hygiene false in
local macro "spk_key_word_err" kindWord:term "," kNum:num "," wordVal:term : tactic => `(tactic| (
  sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
  refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  split_seg (rb.sp - 224#64 + 112#64) [8, 8, 32]; sym_steps to 0x174
  refine spk_reaches_materialize_any (rb.sp - 224#64 + 128#64) 32 (by sep_frame; exact Entails.rfl) fun pad32 hpad32 => ?_
  have hcomb := pack_ptsTo_u64_tail (rb.sp - 224#64 + 120#64) $wordVal pad32 (by simp [hpad32])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomb; sep_rw [Entails.of_eq hcomb]
  apply reaches_pull_ctx_regs ctx
  refine reaches_perm_from_2nd
    (spk_from_err_at_174 B $kindWord $kNum (leBytes64 $wordVal ++ pad32) rec opt
      paCur saCur hopt_none (by decide) rfl (by simp [leBytes64, hpad32])
      hpa_from hsa_from hpa_frem hsa_frem (spkSavedRegs_step hs_dv) rfl)
    (by unfold SpkSavedArea; sep_frame)))

set_option maxRecDepth 16384 in
private theorem spk_loop_body_at_68 (B : SpkBase ctx m slicePtr bs rb)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (curBs : List (BitVec 8)) (paCur saCur : Nat)
    (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ bs.length)
    (hcur_drop : curBs = bs.drop (bs.length - curBs.length))
    (hopt : opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs)
    (hpa_cur : spkLoopPhys (spkDecodeSteps curBs.length rec curBs) ≤ paCur)
    (hsa_cur : spkLoopSlots (spkDecodeSteps curBs.length rec curBs) ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys (spkDecodeSteps curBs.length rec curBs))
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots (spkDecodeSteps curBs.length rec curBs))
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curBs.length physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x68#64)
      (SpkLoopState ctx m slicePtr dqSlice bs curBs rec paCur saCur rb r)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  spk_base_hdr; have _hv6c := B.hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x6c
  have _hdv_stack : 160 + m.mallocStackNeed ≤ spkDecodeSubStack m := by have h := (spkDecodeSubStack_bounds m).2.2.1; omega
  rcases spk_off_eq (rb.sp - 224#64) with ⟨_hoff56, _hoff48, _hoff40, _, _, _, _, _⟩
  rcases spk_step1_budget hpa_cur hsa_cur hpa_rem hsa_rem with
    ⟨hpa_2, hsa_2, hpa_r2, hsa_r2, _hpa72, _hsa72, _, _, _, _, hpa_e, hsa_e, _⟩
  have hpa_from : IO_STEP_PHYS ≤ paCur := by omega
  have hsa_from : IO_STEP_SLOTS ≤ saCur := by omega
  have hpa_frem : physOut ≤ paCur - IO_STEP_PHYS := by omega
  have hsa_frem : slotsOut ≤ saCur - IO_STEP_SLOTS := by omega
  have hcur_ne : curBs ≠ [] := fun h => by rw [h] at hcur_pos; simp at hcur_pos
  have hsplit_bs := ptsTo_split_at_drop (dq := dqSlice) B.hslice_bd hcur_le hcur_drop
  dsimp only [SpkLoopState, SpkSavedArea]; spk_norm_saved hs; rw [hsplit_bs]; sym_steps to 0x6c
  have hcur64 : curBs.length < 2 ^ 64 := by have := B.hbs_cap; unfold FILE_CAP at this; omega
  sym_call (cli_prost_decode_varint_atom_ok m (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
    (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) dqSlice curBs paCur saCur hcur64 B.hpl B.hctx B.hext)
  have hs_dv := spkSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›
  cases hdv : decodeVarint curBs with
  | none =>
    sym_bind_regs rDv; dsimp only []; sep_rw [Entails.of_eq hsplit_bs.symm]
    have hopt_none : opt = none := hopt.trans (spk_step_none hcur_ne (by simp [decodeKey, hdv]))
    sym_open_inv as ⟨hx0_1⟩; sym_branch htbz
    · rw [hopt_none]
      refine Reaches.mono_pre (by unfold SpkSavedArea; sep_frame)
        (spk_err0_to_epilogue (r := rDv) B rDv.x1 rec (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
          hpa_e hsa_e (spkSavedRegs_step hs_dv) rfl)
    · exfalso; rw [hx0_1] at htbz; cases htbz
  | some p =>
    rcases p with ⟨key, rest⟩; dsimp only []; sep_rw [Entails.of_eq hsplit_bs.symm]
    obtain ⟨kd, hkd1, hkd_le, hrest_drop0⟩ := decodeVarintAux_suffix curBs 0 0 key rest hdv
    obtain ⟨hrest_le, hrest_drop⟩ := drop_chain hcur_le hcur_drop
      (suffix_of_drop_k hkd_le hrest_drop0).1 (suffix_of_drop_k hkd_le hrest_drop0).2
    have hrest_lt : rest.length < curBs.length := by rw [hrest_drop0, List.length_drop]; omega
    sym_open_inv as ⟨hx0_0, hx1_key⟩
    rw [hx1_key, show bs.length - curBs.length + (curBs.length - rest.length) = bs.length - rest.length by omega]
    sym_branch htbz
    · exfalso; rw [hx0_0] at htbz; cases htbz
    · sym_steps; sym_branch hkey_hi
      · have hge32 : 2 ^ 32 ≤ key.toNat := key_hi32_ne_iff.mp hkey_hi
        have hopt_none : opt = none := hopt.trans (spk_step_none hcur_ne (by
          unfold decodeKey; rw [hdv]; dsimp only [Bind.bind, Option.bind]; simp only [hge32, ↓reduceIte]))
        spk_key_word_err 0x8000000000000004#64, 4, key
      · have hlt32 : key.toNat < 2 ^ 32 := by
          by_contra hge; exact Bool.false_ne_true (hkey_hi.symm.trans (key_hi32_ne_iff.mpr (by omega)))
        have hnot_ge32 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
        sym_steps; sym_branch hwt_ge6
        · have hwt_none : WireType.ofNat? (key.toNat % 8) = none := by
            rw [← key_and7_toNat]; exact wireType_ofNat_of_ge6 (of_decide_eq_true hwt_ge6)
          have hopt_none : opt = none := hopt.trans (spk_step_none hcur_ne (by
            unfold decodeKey; rw [hdv]; dsimp only [Bind.bind, Option.bind]
            simp only [hnot_ge32, ↓reduceIte, hwt_none]))
          spk_key_word_err 0x8000000000000003#64, 3, (key &&& 7#64)
        · have hlt6 : key &&& 0x7#64 < 6#64 := by
            by_contra hge; exact (of_decide_eq_false hwt_ge6) (BitVec.not_lt.mp hge)
          obtain ⟨wt, hwt_some0, hwt_val⟩ := wireType_ofNat_of_lt6 hlt6
          have hwt_some : WireType.ofNat? (key.toNat % 8) = some wt := by rwa [← key_and7_toNat]
          sym_steps; rw [ubfm3_lsr3_eq hlt32, hwt_val]; sym_branch htag0
          · have htag_z : key.toNat / 8 = 0 := by
              have h := congrArg BitVec.toNat (beq_iff_eq.mp htag0)
              rwa [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 32)] at h
            have hdiv_lt1 : key.toNat / 8 < 1 := by omega
            have hopt_none : opt = none := hopt.trans (spk_step_none hcur_ne (by
              unfold decodeKey; rw [hdv]; dsimp only [Bind.bind, Option.bind]
              simp only [hnot_ge32, hwt_some, hdiv_lt1, ↓reduceIte]))
            sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
            refine forget_cursor_and_slice (rb.sp - 224#64) _ _ (by sep_frame; exact Entails.rfl) ?_
            split_seg (rb.sp - 224#64 + 112#64) [8, 40]; sym_steps to 0x174
            refine spk_reaches_materialize_any (rb.sp - 224#64 + 120#64) 40 (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
            refine reaches_perm_from_2nd
              (spk_from_err_at_174 B 0x8000000000000005#64 5 pad40 rec opt paCur saCur hopt_none
                (by decide) rfl hpad40 hpa_from hsa_from hpa_frem hsa_frem (spkSavedRegs_step hs_dv) rfl)
              (by unfold SpkSavedArea; sep_frame)
          · have htag_pos : 1 ≤ key.toNat / 8 := by
              by_contra h0; have hz : key.toNat / 8 = 0 := by omega
              rw [hz] at htag0; exact Bool.false_ne_true htag0.symm
            have hdiv_ge1 : ¬ (key.toNat / 8 < 1) := by omega
            have htag_lt29 : key.toNat / 8 < 2 ^ 29 := by omega
            have hdk_ok : decodeKey curBs = some ((key.toNat / 8, wt), rest) := by
              simp only [decodeKey, hdv, hnot_ge32, ↓reduceIte, hwt_some, hdiv_ge1]
            generalize key.toNat / 8 = tag at htag_pos htag_lt29 hdk_ok ⊢
            have hsteps_pos : 1 ≤ spkDecodeSteps curBs.length rec curBs := spk_decodeSteps_pos rec hcur_ne
            have hopt_step : match SignedPreKeyRecordStructure.mergeField rec tag wt rest with
                | none => opt = none
                | some (rec', nextBs) =>
                  opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
                  spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ spkDecodeSteps curBs.length rec curBs := by
              cases hm : SignedPreKeyRecordStructure.mergeField rec tag wt rest with
              | none => exact hopt.trans (spk_step_none hcur_ne (by simp [hdk_ok, hm]))
              | some q => have hs := spk_step_ok hcur_ne hdk_ok hm; exact ⟨hopt.trans hs.1, by omega⟩
            have hx0_wt8 : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat := by cases wt <;> decide
            let S : SpkStepCtx bs rest curBs.length (spkDecodeSteps curBs.length rec curBs) paCur saCur physOut slotsOut :=
              ⟨hrest_lt, hrest_le, hrest_drop, hpa_cur, hsa_cur, hpa_rem, hsa_rem⟩
            match tag with
            | 0 => omega
            | 1 =>
              sym_steps to 0x114
              exact reaches_perm_from_2nd
                (spk_branch_tag1_at_114 B wt rec opt rest _ _ paCur saCur S hopt_step ih (spkSavedRegs_step hs_dv) rfl)
                (by unfold SpkSavedArea; sep_frame)
            | 2 =>
              sym_steps to 0xec
              exact reaches_perm_from_2nd
                (spk_branch_bytes_tag_ok B .pubKey wt rec opt rest _ _ paCur saCur hsteps_pos S hopt_step ih (spkSavedRegs_step hs_dv) hx0_wt8)
                (by unfold SpkSavedArea; sep_frame)
            | 3 =>
              sym_steps to 0x4c
              exact reaches_perm_from_2nd
                (spk_branch_bytes_tag_ok B .privKey wt rec opt rest _ _ paCur saCur hsteps_pos S hopt_step ih (spkSavedRegs_step hs_dv) hx0_wt8)
                (by unfold SpkSavedArea; sep_frame)
            | 4 =>
              sym_steps to 0x100
              exact reaches_perm_from_2nd
                (spk_branch_bytes_tag_ok B .sig wt rec opt rest _ _ paCur saCur hsteps_pos S hopt_step ih (spkSavedRegs_step hs_dv) hx0_wt8)
                (by unfold SpkSavedArea; sep_frame)
            | 5 =>
              sym_steps to 0xb0
              exact reaches_perm_from_2nd
                (spk_branch_tag5_at_b0 B wt rec opt rest _ _ paCur saCur S hopt_step ih (spkSavedRegs_step hs_dv) rfl)
                (by unfold SpkSavedArea; sep_frame)
            | tag6 + 6 =>
              dsimp only [SignedPreKeyRecordStructure.mergeField] at hopt_step
              have htr32 : (BitVec.ofNat 64 (tag6 + 6)).truncate 32 = BitVec.ofNat 32 (tag6 + 6) :=
                BitVec.eq_of_toNat_eq (by
                  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
              obtain ⟨hc_le2, hc_eq3, hc_eq4, hc_ne5⟩ := spk_tag_gt5_conds (tag := tag6 + 6) (by omega) htag_lt29
              sym_steps; sym_branch hle2
              · exfalso; have h : ((BitVec.ofNat 64 (tag6 + 6)).truncate 32).sle 2#32 = true := by simpa [BitVec.sle] using hle2
                rw [htr32, hc_le2] at h; cases h
              · sym_steps; sym_branch heq3
                · exfalso; change (BitVec.truncate 32 (BitVec.ofNat 64 (tag6 + 6)) == 3#32) = true at heq3
                  rw [htr32, hc_eq3] at heq3; cases heq3
                · sym_steps; sym_branch heq4
                  · exfalso; change (BitVec.truncate 32 (BitVec.ofNat 64 (tag6 + 6)) == 4#32) = true at heq4
                    rw [htr32, hc_eq4] at heq4; cases heq4
                  · sym_steps; sym_branch hne5
                    · exact reaches_perm_from_2nd
                        (spk_branch_skip_at_12c B wt (tag6 + 6) rec opt rest _ _ paCur saCur (by omega)
                          S hopt_step ih (spkSavedRegs_step hs_dv) hx0_wt8
                          (by dsimp only; rw [htr32]; apply BitVec.eq_of_toNat_eq; simp))
                        (by unfold SpkSavedArea; sep_frame)
                    · exfalso; change (BitVec.truncate 32 (BitVec.ofNat 64 (tag6 + 6)) != 5#32) = false at hne5
                      rw [htr32, hc_ne5] at hne5; cases hne5

private theorem spk_loop_at_68 (B : SpkBase ctx m slicePtr bs rb)
    (opt : Option SignedPreKeyRecordStructure) :
    ∀ (n : Nat) (curBs : List (BitVec 8)) (rec : SignedPreKeyRecordStructure) (paCur saCur : Nat),
      curBs.length = n → 1 ≤ curBs.length → curBs.length ≤ bs.length →
      curBs = bs.drop (bs.length - curBs.length) →
      opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField curBs.length rec curBs →
      spkLoopPhys (spkDecodeSteps curBs.length rec curBs) ≤ paCur →
      spkLoopSlots (spkDecodeSteps curBs.length rec curBs) ≤ saCur →
      physOut ≤ paCur - spkLoopPhys (spkDecodeSteps curBs.length rec curBs) →
      slotsOut ≤ saCur - spkLoopSlots (spkDecodeSteps curBs.length rec curBs) →
      ∀ (r : MachineRegs), SpkSavedRegs rb r →
        Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x68#64)
          (SpkLoopState ctx m slicePtr dqSlice bs curBs rec paCur saCur rb r)
          (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro curBs rec paCur saCur hn hpos hle hdrop hopt hpa hsa hpr hsr r hs; subst hn
    exact spk_loop_body_at_68 B rec opt curBs paCur saCur hpos hle hdrop hopt hpa hsa hpr hsr
      (fun nextBs rec' paNext saNext hlt => ih nextBs.length hlt nextBs rec' paNext saNext rfl) hs

end SpkDecodeImpl

/-! ## 5. Public Entrypoints: `signed_pre_key_decode_atom_ok` & `decode_kyber_pre_key_*` -/

private theorem stackBelow_dup_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow; exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

set_option maxRecDepth 16384 in
/-- `0-sorry` contract for `<SignedPreKeyRecordStructure as prost::Message>::decode`. -/
theorem signed_pre_key_decode_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id) ctx
      (signedPreKeyDecodeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  have _hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl := Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have _hv6c := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x6c
  have _hdv_stack : 160 + m.mallocStackNeed ≤ spkDecodeSubStack m := by have h := (spkDecodeSubStack_bounds m).2.2.1; omega
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [signedPreKeyDecodeSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hsret_bd, hslice_bd, hbs_cap, hpa, hsa⟩; subst hx0
  refine Reaches.mono_pre (by sep_rw [stackBelow_dup_bound rb.sp (224 + spkDecodeSubStack m)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hsp224⟩; have _hsp224_le : 224 ≤ 224 + spkDecodeSubStack m := by omega
  sym_stack_alloc 224; apply reaches_pull_ctx_regs ctx
  have _hsp0_224 := spk_sub224_bound hsp224; have _hoff56 := (spk_off_eq (rb.sp - 224#64)).1
  split_seg (rb.sp - 224#64) [16, 16, 16, 16, 16, 16, 4, 4, 8, 48, 16, 16, 16, 16]
  sym_steps to 0x68; rw [hx1, hx2]; sym_bind_regs rInit
  have hs_init : SpkSavedRegs rb rInit := ⟨rfl, rfl, rfl, rfl, {}⟩
  have hp0 := ptsToU64_pair_eq (rb.sp - 224#64) slicePtr (BitVec.ofNat 64 bs.length)
  have hp16 := ptsToU64_pair_eq (rb.sp - 224#64 + 16#64) 0#64 1#64
  have hp32 := ptsToU64_pair_eq (rb.sp - 224#64 + 32#64) 0#64 0#64
  have hp48 := ptsToU64_pair_eq (rb.sp - 224#64 + 48#64) 1#64 0#64
  have hp64 := ptsToU64_pair_eq (rb.sp - 224#64 + 64#64) 0#64 1#64
  have hp80 := ptsToU64_pair_eq (rb.sp - 224#64 + 80#64) 0#64 0#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp16 hp32 hp48 hp64 hp80
  sep_rw [Entails.of_eq hp0, Entails.of_eq hp16, Entails.of_eq hp32,
    Entails.of_eq hp48, Entails.of_eq hp64, Entails.of_eq hp80]
  have hv1 := rustVecU8Own_nil m.Block (rb.sp - 224#64 + 16#64) (by bv_omega)
  have hv2 := rustVecU8Own_nil m.Block (rb.sp - 224#64 + 40#64) (by bv_omega)
  have hv3 := rustVecU8Own_nil m.Block (rb.sp - 224#64 + 64#64) (by bv_omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3; sep_rw [hv1, hv2, hv3]
  have hcur_init :
      (ptsTo (rb.sp - 224#64 + 104#64) .full (leBytes64 (rb.sp - 224#64)) ∗
       ptsToU64 (rb.sp - 224#64) .full slicePtr ∗ ptsToU64 (rb.sp - 224#64 + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64) slicePtr bs :=
    pure_sepConj_intro_left ⟨by bv_omega, by omega, hslice_bd⟩ Entails.rfl
  change Reaches _ _ _ (SpkDecodePost m rb.x0 slicePtr dqSlice bs
    (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs)
    (physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs))
    (slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs)) rb)
  cases bs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil, spkDecodeSteps] at hcur_init hslice_bd hpa hsa ⊢
    let B : SpkBase ctx m slicePtr [] rb := ⟨hsp, hsp224, hsret_bd, by simpa using hslice_bd, hbs_cap, hpl, hctx, hext⟩
    sep_rw [hcur_init]; apply reaches_pull_ctx_regs ctx
    rcases spk_step1_budget hpa hsa (Nat.le_refl _) (Nat.le_refl _) with
      ⟨_, _, _, _, _hpa72, _hsa72, _, _, _, _, hpa_e, hsa_e, _⟩
    sym_steps to 0x6c
    sym_call (cli_prost_decode_varint_atom_ok m (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
      slicePtr dqSlice [] physAvail slotsAvail (by decide) hpl hctx hext)
    have hs_dv := spkSavedRegs_after_call hs_init ‹CalleeSavedPreserved _ _›
    rw [show decodeVarint [] = none from rfl]; dsimp only []
    sym_bind_regs rDv; sym_open_inv as ⟨hx0_1⟩; sym_branch htbz
    · refine Reaches.mono_pre
        (by unfold SpkSavedArea SpkFieldsStackOwn SignedPreKeyRecordStructure.empty ptsToU32 ptsToU64; sep_frame)
        (spk_err0_to_epilogue (r := rDv) B rDv.x1 SignedPreKeyRecordStructure.empty
          (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72) hpa_e hsa_e (spkSavedRegs_step hs_dv) rfl)
    · exfalso; rw [hx0_1] at htbz; cases htbz
  | cons b0 bs0 =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    let B : SpkBase ctx m slicePtr (b0 :: bs0) rb := ⟨hsp, hsp224, hsret_bd, hslice_bd, hbs_cap, hpl, hctx, hext⟩
    refine Reaches.mono_pre ?_
      (spk_loop_at_68 B (SignedPreKeyRecordStructure.decode (b0 :: bs0)) (b0 :: bs0).length (b0 :: bs0)
        SignedPreKeyRecordStructure.empty physAvail slotsAvail rfl (by simp) (Nat.le_refl _) (by simp) rfl
        hpa hsa (Nat.le_refl _) (Nat.le_refl _) rInit hs_init)
    dsimp only [SpkLoopState]; simp only [Nat.sub_self, BitVec.add_zero]; sep_rw [hcur_init]
    unfold SpkSavedArea SpkFieldsStackOwn SignedPreKeyRecordStructure.empty ptsToU32 ptsToU64; sep_frame

set_option maxRecDepth 16384 in
theorem decode_kyber_pre_key_full_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeKyberPreKeyAtom.id) ctx
      (decodeKyberPreKeyFullSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  have _hcode : ctx ⊢ CodeAtomLoaded cliDecodeKyberPreKeyAtom pl := Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have _hv18 := hpl.no_veneers cliDecodeKyberPreKeyAtom.id 0x18
  have _hv64 := hpl.no_veneers cliDecodeKyberPreKeyAtom.id 0x64
  have _hsub_stack := (spkDecodeSubStack_bounds m).2.2.2.2.2.2
  have _hfree_le : 32 + m.freeStackNeed ≤ 224 + spkDecodeSubStack m := by have hf := (spkDecodeSubStack_bounds m).2.2.2.2.2.1; omega
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [decodeKyberPreKeyFullSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hsret_bd, hslice_bd, hbs_cap, hbs_steps, hpa, hsa⟩; subst hx0
  obtain ⟨hpa_loop, hsa_loop⟩ := spkLoop_le_decodeSpk hbs_steps
  have _hpa_spk : spkLoopPhys (spkDecodeSteps bs.length .empty bs) ≤ physAvail := Nat.le_trans hpa_loop hpa
  have _hsa_spk : spkLoopSlots (spkDecodeSteps bs.length .empty bs) ≤ slotsAvail := Nat.le_trans hsa_loop hsa
  sym_stack_alloc 128; apply reaches_pull_ctx_regs ctx
  have _hsp8_bd : (rb.sp - 128#64 + 8#64).toNat + 88 ≤ 2 ^ 64 := by bv_omega
  split_seg (rb.sp - 128#64) [8, 88, 16, 16]; sym_steps to 0x18; rw [hx1, hx2]
  sym_call (signed_pre_key_decode_atom_ok m (rb.sp - 128#64 + 8#64) slicePtr dqSlice bs physAvail slotsAvail hpl hctx hext)
  have hcs_dec : CalleeSavedPreserved _ _ := ‹_›
  sep_rw [m.Heap_mono
    (show physAvail - DECODE_SPK_PHYS ≤ physAvail - spkLoopPhys (spkDecodeSteps bs.length .empty bs) by omega)
    (show slotsAvail - DECODE_SPK_SLOTS ≤ slotsAvail - spkLoopSlots (spkDecodeSteps bs.length .empty bs) by omega)]
  let sp0 := rb.sp - 128#64
  cases hopt : (if bs.isEmpty then none else SignedPreKeyRecordStructure.decode bs) with
  | some rec =>
    have kres_eq : (if bs.isEmpty then .error .invalidProtobufEncoding else KyberPreKeyRecord.deserialize bs) = .ok ⟨rec⟩ := by
      cases hb : bs.isEmpty <;> simp [hb, KyberPreKeyRecord.deserialize] at hopt ⊢; simp [hopt]
    rw [kres_eq]; dsimp only [SignedPreKeyDecodeResultOwn, SignedPreKeyRecordStructureOwn]
    sym_open_inv as ⟨pad4, _, hpad4⟩
    refine spk_reaches_open_3vecs m.Block (sp0 + 8#64) rec.publicKey rec.privateKey rec.signature
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      fun cap1 ptr1 cap2 ptr2 cap3 ptr3 hle1 hc1 hp1 hbd1 hle2 hc2 hp2 hbd2 hle3 hc3 hp3 hbd3 => ?_
    let wIdPad : BitVec 64 := word64OfBytesLE (leBytes32 rec.id ++ pad4) 0
    have hwIdPad := leBytes64_word64_id_pad4 rec.id pad4 hpad4
    have hp88 : (ptsToU32 (sp0 + 88#64) .full rec.id ∗ ptsTo (sp0 + 92#64) .full pad4) = ptsToU64 (sp0 + 88#64) .full wIdPad := by
      unfold ptsToU64; rw [hwIdPad]
      have h := (id_pad4_append (sp0 + 88#64) rec.id pad4 hpad4).symm
      rwa [show (sp0 + 88#64) + 4#64 = sp0 + 92#64 by bv_omega] at h
    have hp24 := (ptsToU64_pair_eq (sp0 + 24#64) (BitVec.ofNat 64 rec.publicKey.length) (BitVec.ofNat 64 cap2)).symm
    have hp40 := (ptsToU64_pair_eq (sp0 + 40#64) ptr2 (BitVec.ofNat 64 rec.privateKey.length)).symm
    have hp64 := (ptsToU64_pair_eq (sp0 + 64#64) ptr3 (BitVec.ofNat 64 rec.signature.length)).symm
    have hp80 := (ptsToU64_pair_eq (sp0 + 80#64) rec.timestamp wIdPad).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp24 hp40 hp64 hp80
    refine Reaches.mono_pre (by
      dsimp only [VecHdrOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq hp88, Entails.of_eq hp24, Entails.of_eq hp40, Entails.of_eq hp64, Entails.of_eq hp80]; exact Entails.rfl) ?_
    dsimp only [sp0]; apply reaches_pull_ctx_regs ctx; sym_steps; sym_branch hcmn
    · exfalso; have heq : BitVec.ofNat 64 cap1 + 1#64 = 0#64 := beq_iff_eq.mp hcmn; bv_omega
    · sym_steps
      forget_u64 (sp0 + 8#64) (BitVec.ofNat 64 cap1); forget_u64 (sp0 + 16#64) ptr1
      forget_u64p (sp0 + 24#64) (BitVec.ofNat 64 rec.publicKey.length) (BitVec.ofNat 64 cap2)
      forget_u64p (sp0 + 40#64) ptr2 (BitVec.ofNat 64 rec.privateKey.length)
      forget_u64 (sp0 + 56#64) (BitVec.ofNat 64 cap3)
      forget_u64p (sp0 + 64#64) ptr3 (BitVec.ofNat 64 rec.signature.length)
      forget_u64p (sp0 + 80#64) rec.timestamp wIdPad
      merge_seg sp0 [8, 8, 8, 16, 16, 8, 16, 16]
      dsimp only [sp0]; apply reaches_pull_ctx_regs ctx; sym_stack_free; sym_bind_regs rEnd
      refine AtomSep.Reaches.ret rfl
        (csp_of_simd (rEnd := rEnd) hcs_dec.d8_eq hcs_dec.d9_eq hcs_dec.d10_eq hcs_dec.d11_eq
          hcs_dec.d12_eq hcs_dec.d13_eq hcs_dec.d14_eq hcs_dec.d15_eq)
        (Entails.trans ?_ (AtomSep.bupd_intro _))
      rw [AtomSep.Pure.leBytes128_append (BitVec.ofNat 64 cap2) (BitVec.ofNat 64 rec.publicKey.length),
          AtomSep.Pure.leBytes128_append (BitVec.ofNat 64 rec.privateKey.length) ptr2,
          AtomSep.Pure.leBytes128_append (BitVec.ofNat 64 rec.signature.length) ptr3]
      have h16_32 : ptsTo (rb.x0 + 16#64) .full
          ((leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2)) ++
           (leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 rec.privateKey.length))) =
          (ptsTo (rb.x0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2)) ∗
           ptsTo (rb.x0 + 32#64) .full (leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 rec.privateKey.length))) := by
        have h := ptsTo_append (addr := rb.x0 + 16#64) (dq := .full)
          (bs1 := leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2))
          (bs2 := leBytes64 ptr2 ++ leBytes64 (BitVec.ofNat 64 rec.privateKey.length)) (by simp [leBytes64])
        rwa [show (leBytes64 (BitVec.ofNat 64 rec.publicKey.length) ++ leBytes64 (BitVec.ofNat 64 cap2)).length = 16 by simp [leBytes64],
          show (rb.x0 + 16#64) + 16#64 = rb.x0 + 32#64 by bv_omega] at h
      have hq72 : leBytes128 (word128OfBytesLE (leBytes64 ptr3 ++
          (leBytes64 (BitVec.ofNat 64 rec.signature.length) ++ (leBytes64 rec.timestamp ++ leBytes64 wIdPad))) 16) =
          leBytes64 rec.timestamp ++ leBytes64 wIdPad := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [leBytes64])]; simp [leBytes64]
      have hs0 := ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 cap1) ptr1
      have hs16 := ptsToU64_pair_eq (rb.x0 + 16#64) (BitVec.ofNat 64 rec.publicKey.length) (BitVec.ofNat 64 cap2)
      have hs32 := ptsToU64_pair_eq (rb.x0 + 32#64) ptr2 (BitVec.ofNat 64 rec.privateKey.length)
      have hs56 := ptsToU64_pair_eq (rb.x0 + 56#64) ptr3 (BitVec.ofNat 64 rec.signature.length)
      have hs72 := ptsToU64_pair_eq (rb.x0 + 72#64) rec.timestamp wIdPad
      have hs80 : ptsToU64 (rb.x0 + 80#64) .full wIdPad =
          (ptsToU32 (rb.x0 + 80#64) .full rec.id ∗ ptsTo (rb.x0 + 84#64) .full pad4) := by
        unfold ptsToU64; rw [hwIdPad]
        have h := id_pad4_append (rb.x0 + 80#64) rec.id pad4 hpad4
        rwa [show (rb.x0 + 80#64) + 4#64 = rb.x0 + 84#64 by bv_omega] at h
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs16 hs32 hs56 hs72 ⊢
      rw [h16_32, hq72, show ptsTo (rb.x0 + 48#64) .full (leBytes64 (BitVec.ofNat 64 cap3)) =
        ptsToU64 (rb.x0 + 48#64) .full (BitVec.ofNat 64 cap3) from rfl, hs0, hs16, hs32, hs56, hs72, hs80]
      have hrec := pack_spk_record m.Block rb.x0 ptr1 ptr2 ptr3 cap1 cap2 cap3 rec pad4
        hsret_bd hpad4 hle1 hc1 hp1 hbd1 hle2 hc2 hp2 hbd2 hle3 hc3 hp3 hbd3
      dsimp only [VecHdrOwn] at hrec; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec
      dsimp only [KyberPreKeyResultOwn]; sep_rw [hrec]; sep_frame
  | none =>
    have kres_eq : (if bs.isEmpty then .error .invalidProtobufEncoding else KyberPreKeyRecord.deserialize bs) =
        .error .invalidProtobufEncoding := by
      cases hb : bs.isEmpty <;> [ (simp [hb, KyberPreKeyRecord.deserialize] at hopt ⊢; simp [hopt]); rfl ]
    rw [kres_eq]; dsimp only [SignedPreKeyDecodeResultOwn]
    sym_open_inv as ⟨errPtr, tail72, _, htail72⟩
    refine Reaches.mono_pre (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl) ?_
    apply reaches_pull_ctx_regs ctx; sym_steps to 0x64
    sym_call (cli_drop_glue_decode_error_box_of_code m errPtr 4 (physAvail - DECODE_SPK_PHYS)
      (slotsAvail - DECODE_SPK_SLOTS) ⟨hpl.runtime, hpl.no_veneers⟩
      (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hext.runtimeCtx hext.mallocCtx)
    have hcs_drop : CalleeSavedPreserved _ _ := ‹_›
    split_seg rb.x0 [16, 40, 32]; sym_steps
    refine spk_reaches_materialize_any (rb.x0 + 16#64) 40 (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
    refine spk_reaches_materialize_any (rb.x0 + 56#64) 32 (by sep_frame; exact Entails.rfl) fun tail32 htail32 => ?_
    forget_u64 (sp0 + 8#64) vecNoneNicheWord; forget_u64 (sp0 + 16#64) errPtr
    forget_pts (sp0 + 24#64) tail72 72 htail72; merge_seg sp0 [8, 8, 8, 72]
    dsimp only [sp0]; apply reaches_pull_ctx_regs ctx; sym_stack_free; sym_bind_regs rEnd
    refine AtomSep.Reaches.ret rfl
      (csp_of_simd (rEnd := rEnd) (hcs_drop.d8_eq.trans hcs_dec.d8_eq) (hcs_drop.d9_eq.trans hcs_dec.d9_eq)
        (hcs_drop.d10_eq.trans hcs_dec.d10_eq) (hcs_drop.d11_eq.trans hcs_dec.d11_eq)
        (hcs_drop.d12_eq.trans hcs_dec.d12_eq) (hcs_drop.d13_eq.trans hcs_dec.d13_eq)
        (hcs_drop.d14_eq.trans hcs_dec.d14_eq) (hcs_drop.d15_eq.trans hcs_dec.d15_eq))
      (Entails.trans ?_ (AtomSep.bupd_intro _))
    rw [ptsToU64_pair_eq rb.x0 vecNoneNicheWord 0x8000000000000002#64]
    have hspe : (ptsToU64 (rb.x0 + 8#64) .full 0x8000000000000002#64 ∗ ptsTo (rb.x0 + 16#64) .full pad40) ⊢
        SignalProtocolErrorOwn m.Block (rb.x0 + 8#64) .full .invalidProtobufEncoding := by
      unfold SignalProtocolErrorOwn
      refine Entails.trans ?_ (sepExists_intro _ (.copy 2 pad40))
      refine pure_sepConj_intro_left (by intro pl40 h; cases h) ?_
      unfold SignalProtocolErrorValOwn
      rw [show (rb.x0 + 8#64) + 8#64 = rb.x0 + 16#64 by bv_omega]
      exact pure_sepConj_intro_left ⟨by bv_omega, by decide, hpad40⟩ Entails.rfl
    have herr_pack :
        (ptsToU64 rb.x0 .full vecNoneNicheWord ∗ SignalProtocolErrorOwn m.Block (rb.x0 + 8#64) .full .invalidProtobufEncoding ∗
         ptsTo (rb.x0 + 56#64) .full tail32) ⊢
        KyberPreKeyResultOwn m.Block rb.x0 .full (.error .invalidProtobufEncoding) := by
      unfold KyberPreKeyResultOwn
      refine Entails.trans ?_ (sepExists_intro _ tail32)
      exact pure_sepConj_intro_left ⟨hsret_bd, htail32⟩ Entails.rfl
    sep_rw [hspe, herr_pack]; sep_frame

/-- Non-empty slice specialization of `decode_kyber_pre_key_full_atom_ok`. -/
theorem decode_kyber_pre_key_nonempty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (hne : bs ≠ [])
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeKyberPreKeyAtom.id) ctx
      (decodeKyberPreKeySpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  have heq : decodeKyberPreKeyFullSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail =
      decodeKyberPreKeySpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail := by
    have he : bs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    unfold decodeKyberPreKeyFullSpec decodeKyberPreKeySpec; simp [he]
  rw [← heq]
  exact decode_kyber_pre_key_full_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail hpl hctx hext

end LibsignalBinary.Proofs.Cli.ParseProstDecode
