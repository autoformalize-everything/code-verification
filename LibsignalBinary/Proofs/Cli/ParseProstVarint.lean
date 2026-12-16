/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstBytes1 -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CodecsProst5
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Spqr.Varint
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDec
import LibsignalBinary.Proofs.Spqr.ProtoVarintSkipBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintSkip
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMerge

/-!
# `libsignal_cli` `prost::encoding` `{decode_varint, skip_field, bytes::merge}` (`Cli.ParseProstVarint`)

Defines `cliProstSkipFieldSpec` and proves `cli_prost_decode_varint_atom_ok` (`145i`),
`cli_prost_skip_field_atom_ok` (`105i`), and `cli_prost_bytes_merge_atom_ok` (`228i`) by
single-atom clone transfer (`codeAtomLoaded_rebindAtoms`) from `Spqr.ProtoVarint*`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstVarint

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails Reaches ptsTo ptsToU64
  ptsToUninit sepExists sepExists_intro sepExists_elim sepExists_mono pure_sepConj_intro_left
  pure_sepConj_elim_left sepConj_mono sepConj_mono_right sepConj_elim_right)
open AtomSep.ObjLink (AtomId LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_uninit_sym_ok)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey skipBytes skipScalar
  skipField skipGroup mergeBytes)
open CryptoVerification.LibsignalSpqrV1.Proto (MIN_TAG dropExact skipFieldNonGroup skipGroupLoop
  skipFieldAux)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.CodecsProst5 (decodeKey_some_drop skipField_some_suffix
  skipField_fuel_eq skipGroup_fuel_eq key_and7_toNat)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParsePlacement CliParseLoadedCtx CliParseExtDeps)
open LibsignalBinary.Proofs.Cli.ParseAlloc (reaches_pure_4th cli_do_reserve_fresh_atom_ok
  cli_do_reserve_grow_atom_ok)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (cliDecodeVarintAtom CliProstBufCursorOwn
  CliProstDecodeErr0Own cliProstDecodeErr0Own_of_inner cliProstDecodeErr0Own_peek_nz
  cliProstDecodeVarintSpec rebindPlAtoms codeAtomLoaded_rebindAtoms)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (cliBytesMergeAtom cliBytesMergeSubStack
  cliProstBytesMergeSpec even_ptr_or1_props)

abbrev cliSkipFieldAtom :=
  Generated.Cli.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtom

/-- `AbiSpec` for `prost::encoding::skip_field` (`libsignal_cli` instance). -/
@[expose] def cliProstSkipFieldSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail mallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 * (depth + 1) + 160 + mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1.truncate 32 = tag ∧ rb.x2 = bufPtrPtr ∧
      rb.x3.truncate 32 = BitVec.ofNat 32 depth ∧ depth < 2 ^ 32 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    match skipField (2 * bs.length + 2) depth tag.toNat wt bs with
    | some bs' =>
      ⌜rb'.x0 = 0#64⌝ ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
    | none =>
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      CliProstDecodeErr0Own block rb'.x0 ∗
      heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

#derive_abi_frames cliProstSkipFieldSpec

/-! ## 1. Shared SPQR ↔ CLI Codec & `ProstDecodeError` Bridges -/

private abbrev SpqrWt := CryptoVerification.LibsignalSpqrV1.Proto.WireType

private def cliWtToSpqr : WireType → SpqrWt
  | .varint => .varint | .sixtyFourBit => .SixtyFourBit | .lengthDelimited => .lengthDelimited
  | .startGroup => .startGroup | .endGroup => .endGroup | .thirtyTwoBit => .ThirtyTwoBit

private def spqrWtToCli : SpqrWt → WireType
  | .varint => .varint | .SixtyFourBit => .sixtyFourBit | .lengthDelimited => .lengthDelimited
  | .startGroup => .startGroup | .endGroup => .endGroup | .ThirtyTwoBit => .thirtyTwoBit

private theorem cliWtToSpqr_u8 (wt : WireType) :
    (cliWtToSpqr wt).toU32.truncate 8 = BitVec.ofNat 8 wt.toNat := by cases wt <;> rfl

private theorem inner0_wire_eq_proto (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) :
    Wire.Prost.ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] =
      Protocol.DefsLayout.ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] := by
  unfold Wire.Prost.ProstDecodeErrorInnerOwn Protocol.DefsLayout.ProstDecodeErrorInnerOwn
    Wire.Prost.ProstStackBufOwn Protocol.DefsLayout.ProstStackBufOwn
  simp

private theorem prostDecodeErrOwn_to_cli (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    Spqr.ProtoCodecDefs.ProstDecodeErrOwn block boxPtr 0 ⊢ CliProstDecodeErr0Own block boxPtr := by
  unfold Spqr.ProtoCodecDefs.ProstDecodeErrOwn
  refine sepExists_elim fun kb => sepExists_elim fun sc => sepExists_elim fun es =>
    pure_sepConj_elim_left fun ⟨_, hkind, hes0, hsc0⟩ => ?_
  have hes_nil : es = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hsc_zero : sc = 0 := by omega
  subst hes_nil hsc_zero; rw [inner0_wire_eq_proto]
  have hlen : Protocol.DefsLayout.ProstDecodeErrorInnerOwn block boxPtr kb 0 [] ⊢
      ⌜kb.length = 48⌝ ∗ Protocol.DefsLayout.ProstDecodeErrorInnerOwn block boxPtr kb 0 [] := by
    unfold Protocol.DefsLayout.ProstDecodeErrorInnerOwn
    refine sepExists_elim fun sp => pure_sepConj_elim_left fun hb =>
      pure_sepConj_intro_left hb.2.2.2.2 ?_
    refine Entails.trans ?_ (sepExists_intro _ sp)
    exact pure_sepConj_intro_left hb Entails.rfl
  exact Entails.trans hlen (pure_sepConj_elim_left fun h48 =>
    cliProstDecodeErr0Own_of_inner block boxPtr kb ⟨h48, hkind⟩)

private theorem cli_to_prostDecodeErrOwn (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) :
    CliProstDecodeErr0Own block boxPtr ⊢ Spqr.ProtoCodecDefs.ProstDecodeErrOwn block boxPtr 0 := by
  refine Entails.trans (cliProstDecodeErr0Own_peek_nz block boxPtr) (pure_sepConj_elim_left fun hnz => ?_)
  unfold CliProstDecodeErr0Own Spqr.ProtoCodecDefs.ProstDecodeErrOwn
  refine sepExists_elim fun kb => pure_sepConj_elim_left fun hkind => ?_
  rw [← inner0_wire_eq_proto]
  refine Entails.trans ?_ (sepExists_intro _ kb)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ [])
  exact pure_sepConj_intro_left ⟨hnz, hkind.2, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl

private theorem spqr_decodeVarintAux_eq_cli :
    ∀ (fuel idx : Nat) (acc : BitVec 64) (bs : List (BitVec 8)),
      fuel + idx = 10 → idx < 10 →
      (match CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux fuel idx acc bs with
       | .ok p => some p | .error _ => none) =
        CryptoVerification.LibsignalProtoCodec.decodeVarintAux idx acc bs
  | 0, _, _, _, h, _ => by omega
  | _ + 1, _, _, [], _, _ => rfl
  | fuel + 1, idx, acc, b :: rest, hsum, _ => by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux
      CryptoVerification.LibsignalProtoCodec.decodeVarintAux
    by_cases h9 : idx = 9
    · subst h9; simp only [beq_self_eq_true, ↓reduceIte, show 7 * 9 = 63 from rfl]
      by_cases hb2 : b ≥ 0x02#8
      · have hle : 2 ≤ b.toNat := BitVec.le_def.mp hb2
        simp only [hb2, ↓reduceIte]; split <;> [simp [hle]; rfl]
      · have hlt : b.toNat < 2 := by
          have := mt BitVec.le_def.mpr hb2; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [hb2, ↓reduceIte, show b.toNat ≤ 0x7f by omega, show ¬ (2 ≤ b.toNat) by omega,
          and_false]; rfl
    · have h9f : (idx == 9) = false := beq_false_of_ne h9
      simp only [h9f, Bool.false_eq_true, ↓reduceIte, show 7 * idx = idx * 7 from Nat.mul_comm 7 idx]
      by_cases hlt : b < 0x80#8
      · have hle : b.toNat ≤ 0x7f := by
          have := BitVec.lt_def.mp hlt; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [hlt, hle, ↓reduceIte, h9, false_and]; rfl
      · have hgt : ¬ (b.toNat ≤ 0x7f) := by
          have := mt BitVec.lt_def.mpr hlt; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [hlt, hgt, ↓reduceIte, h9]
        exact spqr_decodeVarintAux_eq_cli fuel (idx + 1) _ rest (by omega) (by omega)

private theorem spqr_decodeVarint_eq_cli (bs : List (BitVec 8)) :
    (match CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
     | .ok p => some p | .error _ => none) = decodeVarint bs :=
  spqr_decodeVarintAux_eq_cli 10 0 0#64 bs rfl (by omega)

private theorem conseqStk {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {spec spec' : AbiSpec} (h : AbiCallOk onExit pc ctx spec)
    (hs : spec.stackNeed ≤ spec'.stackNeed)
    (hpre : ∀ rb, spec'.pre rb ⊢ spec.pre rb := by intros; exact Entails.rfl)
    (hpost : ∀ rb rv, spec.post rb rv ⊢ spec'.post rb rv := by intros; exact Entails.rfl) :
    AbiCallOk onExit pc ctx spec' :=
  AbiCallOk.conseq hs hpre hpost h

private theorem mk_prost_err_from_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hext : CliParseExtDeps onExit pl ctx m) (pairs : List (AtomId × AtomId))
    (asn : Nat) (hm_le : m.mallocStackNeed ≤ asn)
    (kp : BitVec 64) (kb : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit ((rebindPlAtoms pl pairs).symAddr Spqr.Defs.extProstDecodeErrorFromSym) ctx
      (Wire.Prost.prostDecodeErrorFromSpec m.Heap m.Block kp .full kb pa sa asn) :=
  conseqStk (hext.wire.prost_err_from_ok kp .full kb pa sa)
    (by dsimp only [Wire.Prost.prostDecodeErrorFromSpec,
          Protocol.DefsSpecsWire.prostDecodeErrorFromCallSpec]; omega)
    (hpost := fun _ _ => by
      dsimp only [Wire.Prost.prostDecodeErrorFromSpec,
        Protocol.DefsSpecsWire.prostDecodeErrorFromCallSpec]
      rw [inner0_wire_eq_proto]; exact Entails.rfl)

/-! ## 2. `prost::encoding::varint::decode_varint` (`cliDecodeVarintAtom`, `145i`) -/

private def varintPairs : List (AtomId × AtomId) :=
  [ (Generated.Spqr.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtomId,
     Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_225AtomId,
     Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_68AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_226AtomId,
     Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_69AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_227AtomId,
     Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_70AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_228AtomId,
     Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_71AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_229AtomId,
     Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_72AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_230AtomId,
     Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_73AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_231AtomId,
     Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_74AtomId) ]

set_option maxRecDepth 2048 in
/-- `0-sorry` `AbiCallOk` contract for `libsignal_cli`'s `prost::encoding::varint::decode_varint`. -/
theorem cli_prost_decode_varint_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hbs_lt : bs.length < 2 ^ 64) (hpl : CliParsePlacement pl)
    (hctx : ctx ⊢ CliParseLoadedCtx pl) (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeVarintAtom.id) ctx
      (cliProstDecodeVarintSpec m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail m.mallocStackNeed) := by
  let pl' := rebindPlAtoms pl varintPairs
  have hcode' : ctx ⊢ CodeAtomLoaded Spqr.ProtoVarintBase.decodeVarintAtom pl' :=
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)).trans
      (codeAtomLoaded_rebindAtoms cliDecodeVarintAtom Spqr.ProtoVarintBase.decodeVarintAtom
        pl varintPairs rfl rfl rfl rfl rfl)
  have hslow : mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail →
      AbiCallOk onExit (pl'.symAddr Spqr.Varint.spqrDecodeVarintSlowSym) ctx
        (Spqr.Varint.decodeVarintSlowSpec bufPtrPtr slicePtr dataPtr
          .full dq bs (32 + m.mallocStackNeed) (m.Heap physAvail slotsAvail)
          (fun kb ep => Wire.Prost.ProstDecodeErrorInnerOwn m.Block ep kb 0 [] ∗
            m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72))) := fun hbud =>
    conseqStk (hext.decode_varint_slow_ok bufPtrPtr slicePtr dataPtr .full dq bs physAvail slotsAvail)
      (by dsimp only [Spqr.Varint.decodeVarintSlowSpec,
            Protocol.DefsSpecsWire.decodeVarintSlowCallSpec]; omega)
      (fun _ => by
        dsimp only [Spqr.Varint.decodeVarintSlowSpec, Protocol.DefsSpecsWire.decodeVarintSlowCallSpec]
        exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (pure_sepConj_intro_left hbud Entails.rfl)))))
      (fun _ _ => by
        dsimp only [Spqr.Varint.decodeVarintSlowSpec, Protocol.DefsSpecsWire.decodeVarintSlowCallSpec,
          Spqr.Varint.DecodeVarintSlowPost, Protocol.DefsSpecsWire.DecodeVarintSlowPost]
        cases CryptoVerification.LibsignalTripleRatchet.varintSlow bs with
        | some _ => exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_elim_right _ _))))
        | none =>
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepExists_mono fun _ => sepConj_mono_right _ ?_)))
          rw [inner0_wire_eq_proto]; exact Entails.rfl)
  have hspqr := Spqr.ProtoVarintDec.prost_decode_varint_of_code
    (pl := pl') m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail
    m.mallocStackNeed hbs_lt hcode' (hpl.no_veneers _ _) (hpl.no_veneers _ _) hslow
    (mk_prost_err_from_ok m hext varintPairs m.mallocStackNeed (Nat.le_refl _))
  change AbiCallOk onExit (pl.atomAddr cliDecodeVarintAtom.id) ctx _ at hspqr
  refine conseqStk hspqr (Nat.le_refl _) (hpost := fun _ rb' => ?_)
  dsimp only [Spqr.ProtoCodecDefs.prostDecodeVarintSpec, cliProstDecodeVarintSpec]
  have heq := spqr_decodeVarint_eq_cli bs
  cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
  | ok _ => rw [hsp] at heq; rw [← heq]; exact Entails.rfl
  | error _ =>
    rw [hsp] at heq; rw [← heq]; dsimp only []
    exact sepExists_elim fun _ => sepExists_elim fun _ =>
      pure_sepConj_elim_left fun ⟨hx0, hpa, hsa⟩ =>
        pure_sepConj_intro_left hx0 (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono (prostDecodeErrOwn_to_cli m.Block rb'.x1)
            (m.Heap_mono hpa hsa)))))

private theorem mk_spqr_decode_varint_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (bufPtrPtr slicePtr curPtr : BitVec 64) (dq : Dfrac) (s : List (BitVec 8))
    (physAvail slotsAvail asn : Nat) (hs_lt : s.length < 2 ^ 64) (hm_le : m.mallocStackNeed ≤ asn)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliDecodeVarintAtom.id) ctx
      (Spqr.ProtoCodecDefs.prostDecodeVarintSpec m.Heap m.Block
        bufPtrPtr slicePtr curPtr dq s physAvail slotsAvail
        (mallocPhysCost 72) (mallocSlotsCost 72) (160 + asn)) := by
  refine conseqStk
    (cli_prost_decode_varint_atom_ok m bufPtrPtr slicePtr curPtr dq s physAvail slotsAvail hs_lt hpl hctx hext)
    (by dsimp only [cliProstDecodeVarintSpec, Spqr.ProtoCodecDefs.prostDecodeVarintSpec]; omega)
    (hpost := fun _ rb' => ?_)
  dsimp only [cliProstDecodeVarintSpec, Spqr.ProtoCodecDefs.prostDecodeVarintSpec]
  have hd := spqr_decodeVarint_eq_cli s
  cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint s with
  | ok _ => rw [hsp] at hd; rw [← hd]; exact Entails.rfl
  | error _ =>
    rw [hsp] at hd; rw [← hd]; dsimp only []
    refine pure_sepConj_elim_left fun hx0 =>
      Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost 72))
    refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost 72))
    exact pure_sepConj_intro_left ⟨hx0, Nat.le_refl _, Nat.le_refl _⟩
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono (cli_to_prostDecodeErrOwn m.Block rb'.x1) Entails.rfl))))

/-! ## 3. `prost::encoding::skip_field` (`cliSkipFieldAtom`, `105i`) -/

private def skipPairs : List (AtomId × AtomId) :=
  [ (Generated.Spqr.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs9vWyNfiRYgx_4spqrAtomId,
     Generated.Cli.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECs1I412x8Eqqt_13libsignal_cliAtomId),
    (Generated.Spqr.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtomId,
     Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtomId) ]

private theorem spqr_dropExact_eq_skipBytes (n : Nat) (bs : List (BitVec 8)) :
    (match dropExact n bs with | .ok r => some r | .error _ => none) = skipBytes n bs := by
  unfold skipBytes
  by_cases hlt : bs.length < n
  · rw [Spqr.ProtoVarintSkipBase.dropExact_err_of_gt hlt]; simp [hlt]
  · rw [Spqr.ProtoVarintSkipBase.dropExact_ok_of_le (by omega)]; simp [hlt]

private theorem spqr_ofU64_eq_ofNat (key : BitVec 64) :
    (CryptoVerification.LibsignalSpqrV1.Proto.WireType.ofU64? (key &&& 0x7#64)).map spqrWtToCli =
      WireType.ofNat? (key.toNat % 8) := by
  rw [← key_and7_toNat key]
  have hlt : (key &&& 0x7#64).toNat < 8 := by rw [key_and7_toNat]; omega
  suffices ∀ j : Fin 8,
      (CryptoVerification.LibsignalSpqrV1.Proto.WireType.ofU64? (BitVec.ofNat 64 j.val)).map spqrWtToCli =
        WireType.ofNat? j.val by
    simpa [BitVec.ofNat_toNat] using this ⟨(key &&& 0x7#64).toNat, hlt⟩
  decide

private theorem spqr_decodeKey_eq_cli (bs : List (BitVec 8)) :
    (match CryptoVerification.LibsignalSpqrV1.Proto.decodeKey bs with
     | .ok ((t, w), r) => some ((t.toNat, spqrWtToCli w), r) | .error _ => none) = decodeKey bs := by
  unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeKey decodeKey
  have hd := spqr_decodeVarint_eq_cli bs
  cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
  | error _ => rw [hsp] at hd; simp [← hd, Bind.bind, Except.bind]
  | ok p =>
    obtain ⟨key, rest⟩ := p; rw [hsp] at hd; simp only [← hd, Bind.bind, Except.bind]
    by_cases hgt : 2 ^ 32 ≤ key.toNat
    · have hgt' : key > 0xffffffff#64 := BitVec.lt_def.mpr (by
        rw [show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl]; omega)
      simp only [hgt, hgt', ↓reduceIte]
    · have hle' : ¬ (key > 0xffffffff#64) := fun h => by
        have := BitVec.lt_def.mp h
        rw [show (0xffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl] at this; omega
      simp only [hgt, hle', ↓reduceIte]
      have hwt_eq := spqr_ofU64_eq_ofNat key
      cases hwt : CryptoVerification.LibsignalSpqrV1.Proto.WireType.ofU64? (key &&& 0x7#64) with
      | none => rw [hwt] at hwt_eq; simp [← hwt_eq]
      | some w =>
        rw [hwt] at hwt_eq; simp only [← hwt_eq, Option.map_some]
        have htag : ((key >>> 3).truncate 32).toNat = key.toNat / 8 := by
          rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt (by omega : key.toNat / 2 ^ 3 < 2 ^ 32)]; rfl
        by_cases hlt1 : key.toNat / 8 < 1
        · have hlt1' : (key >>> 3).truncate 32 < MIN_TAG := BitVec.lt_def.mpr (by rw [htag]; exact hlt1)
          simp [hlt1, hlt1']
        · have hge1' : ¬ ((key >>> 3).truncate 32 < MIN_TAG) :=
            fun h => hlt1 (by have := BitVec.lt_def.mp h; rw [htag] at this; exact this)
          simp [hlt1, hge1', htag]

private theorem spqr_skipFieldAux_eq_cli :
    ∀ (depth : Nat) (wt : WireType) (tag : BitVec 32) (bs : List (BitVec 8)),
      (match skipFieldAux depth (cliWtToSpqr wt) tag bs with | .ok r => some r | .error _ => none) =
        skipField (2 * bs.length + 2) depth tag.toNat wt bs
  | 0, _, _, _ => rfl
  | depth' + 1, wt, tag, bs => by
    unfold skipFieldAux
    cases wt with
    | endGroup => rfl
    | varint =>
      simp only [cliWtToSpqr, beq_iff_eq, reduceCtorEq, ↓reduceIte, skipFieldNonGroup, skipField,
        skipScalar, Nat.add_eq_zero_iff, one_ne_zero, and_false, Bind.bind, Except.bind]
      have hd := spqr_decodeVarint_eq_cli bs
      cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs <;> simp [hsp] at hd <;> simp [← hd]
    | sixtyFourBit | thirtyTwoBit =>
      simp only [cliWtToSpqr, beq_iff_eq, reduceCtorEq, ↓reduceIte, skipFieldNonGroup, skipField,
        skipScalar, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      exact spqr_dropExact_eq_skipBytes _ bs
    | lengthDelimited =>
      simp only [cliWtToSpqr, beq_iff_eq, reduceCtorEq, ↓reduceIte, skipFieldNonGroup, skipField,
        skipScalar, Nat.add_eq_zero_iff, one_ne_zero, and_false, Bind.bind, Except.bind]
      have hd := spqr_decodeVarint_eq_cli bs
      cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
      | error _ => simp [hsp] at hd; simp [← hd]
      | ok _ => simp [hsp] at hd; simp [← hd, spqr_dropExact_eq_skipBytes]
    | startGroup =>
      simp only [cliWtToSpqr, beq_self_eq_true, ↓reduceIte, skipField,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      suffices hloop : ∀ (fuel : Nat) (s : List (BitVec 8)), s.length ≤ fuel →
          (match skipGroupLoop (skipFieldAux depth') fuel tag s with
           | .ok r => some r | .error _ => none) =
            skipGroup (2 * s.length + 1) (depth' + 1) tag.toNat s from
        hloop bs.length bs (Nat.le_refl _)
      intro fuel; induction fuel with
      | zero => intro s hs; rw [List.eq_nil_of_length_eq_zero (l := s) (by omega)]; rfl
      | succ f ih_f =>
        intro s hs; unfold skipGroupLoop
        have hdk := spqr_decodeKey_eq_cli s
        cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey s with
        | error _ => rw [hsp] at hdk; simp [Bind.bind, Except.bind, skipGroup, ← hdk]
        | ok p =>
          obtain ⟨⟨itag, iwt⟩, rest⟩ := p; rw [hsp] at hdk; simp only [Bind.bind, Except.bind]
          have hlt := (decodeKey_some_drop hdk.symm).1
          by_cases heg : iwt = .endGroup
          · subst heg; simp only [beq_self_eq_true, ↓reduceIte, skipGroup, ← hdk, spqrWtToCli]
            by_cases heq : itag = tag
            · subst heq; simp
            · have hne : itag.toNat ≠ tag.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
              simp [heq, hne]
          · have hne : spqrWtToCli iwt ≠ .endGroup := by cases iwt <;> simp_all [spqrWtToCli]
            have hbe : (iwt == .endGroup) = false := beq_false_of_ne heg
            have hstep : skipGroup (2 * s.length + 1) (depth' + 1) tag.toNat s =
                (match skipField (2 * s.length) depth' itag.toNat (spqrWtToCli iwt) rest with
                 | none => none
                 | some rest' => skipGroup (2 * s.length) (depth' + 1) tag.toNat rest') := by
              conv_lhs => unfold skipGroup
              rw [← hdk]; dsimp only []
              cases hwt_c : spqrWtToCli iwt <;> first | exact absurd hwt_c hne | rfl
            rw [hstep]
            have hinv : cliWtToSpqr (spqrWtToCli iwt) = iwt := by cases iwt <;> rfl
            have hsub := spqr_skipFieldAux_eq_cli depth' (spqrWtToCli iwt) itag rest
            rw [hinv] at hsub
            have hfuel : skipField (2 * s.length) depth' itag.toNat (spqrWtToCli iwt) rest =
                skipField (2 * rest.length + 2) depth' itag.toNat (spqrWtToCli iwt) rest :=
              skipField_fuel_eq (by omega) (Nat.le_refl _)
            rw [hfuel, ← hsub]
            cases hsi : skipFieldAux depth' iwt itag rest with
            | error _ => simp [hbe]
            | ok rest' =>
              simp only [hbe, Bool.false_eq_true, ↓reduceIte]
              have hle' := (skipField_some_suffix (by rw [← hsub, hsi])).1
              rw [ih_f rest' (by omega)]
              exact skipGroup_fuel_eq (Nat.le_refl _) (by omega)

set_option maxRecDepth 2048 in
/-- `0-sorry` `AbiCallOk` contract for `libsignal_cli`'s `prost::encoding::skip_field::<&[u8]>`. -/
theorem cli_prost_skip_field_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hbs_lt : bs.length < 2 ^ 64)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliSkipFieldAtom.id) ctx
      (cliProstSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail m.mallocStackNeed) := by
  let pl' := rebindPlAtoms pl skipPairs
  have hcode' : ctx ⊢ CodeAtomLoaded Spqr.ProtoVarintBase.skipFieldAtom pl' :=
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)).trans
      (codeAtomLoaded_rebindAtoms cliSkipFieldAtom Spqr.ProtoVarintBase.skipFieldAtom
        pl skipPairs rfl rfl rfl rfl rfl)
  have hven : Spqr.ProtoVarintBase.veneersNone pl' Spqr.ProtoVarintBase.skipFieldAtom.id
      Spqr.ProtoVarintBase.skipFieldOffs = true := by
    simp [Spqr.ProtoVarintBase.veneersNone, Spqr.ProtoVarintBase.skipFieldOffs, pl', rebindPlAtoms,
      hpl.no_veneers]
  have hspqr := Spqr.ProtoVarintSkip.prost_skip_field_of_code
    (pl := pl') m.Heap m.Block (cliWtToSpqr wt) tag depth bufPtrPtr slicePtr dataPtr dq bs
    physAvail slotsAvail m.mallocStackNeed hbs_lt hcode' hven
    (fun curPtr s hs_lt => mk_spqr_decode_varint_ok m bufPtrPtr slicePtr curPtr dq s
      physAvail slotsAvail m.mallocStackNeed hs_lt (Nat.le_refl _) hpl hctx hext)
    (mk_prost_err_from_ok m hext skipPairs m.mallocStackNeed (Nat.le_refl _))
  change AbiCallOk onExit (pl.atomAddr cliSkipFieldAtom.id) ctx _ at hspqr
  refine conseqStk hspqr (Nat.le_refl _)
    (fun _ => by
      dsimp only [cliProstSkipFieldSpec, Spqr.ProtoCodecDefs.prostSkipFieldSpec]
      rw [cliWtToSpqr_u8 wt]; exact Entails.rfl)
    (fun _ rb' => ?_)
  dsimp only [cliProstSkipFieldSpec, Spqr.ProtoCodecDefs.prostSkipFieldSpec]
  have hsk := spqr_skipFieldAux_eq_cli depth wt tag bs
  change (match CryptoVerification.LibsignalSpqrV1.Proto.skipField (cliWtToSpqr wt) tag bs depth with
    | .ok r => some r | .error _ => none) = skipField (2 * bs.length + 2) depth tag.toNat wt bs at hsk
  cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.skipField (cliWtToSpqr wt) tag bs depth with
  | ok _ => rw [hsp] at hsk; rw [← hsk]; exact Entails.rfl
  | error _ =>
    rw [hsp] at hsk; rw [← hsk]; dsimp only []
    exact sepExists_elim fun _ => sepExists_elim fun _ =>
      pure_sepConj_elim_left fun ⟨hpa, hsa⟩ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono (prostDecodeErrOwn_to_cli m.Block rb'.x0) (m.Heap_mono hpa hsa))))

/-! ## 4. `prost::encoding::bytes::merge` (`cliBytesMergeAtom`, `228i`) -/

private def bytesPairs : List (AtomId × AtomId) :=
  [ (Generated.Spqr.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs9vWyNfiRYgx_4spqrAtomId,
     Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtomId),
    (Generated.Spqr.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs9vWyNfiRYgx_4spqrAtomId,
     Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13decode_varintQRShECs1I412x8Eqqt_13libsignal_cliAtomId),
    (Generated.Spqr.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtomId,
     Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtomId),
    (Generated.Spqr.str1_1_offa5eAtomId, Generated.Cli.str1_1_off145AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_275AtomId, Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_79AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_30AtomId, Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_4AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_267AtomId, Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_75AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_268AtomId, Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_76AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_179AtomId, Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_55AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_180AtomId, Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_56AtomId),
    (Generated.Spqr.lanon_ee2a7c9dd87421076c4efda6f1cccc03_181AtomId, Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_57AtomId),
    (Generated.Spqr.rNvXsZ_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_5Debug3fmtAtomId,
     Generated.Cli.rNvXsZ_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_5Debug3fmtAtomId) ]

private theorem spqr_mergeBytes_eq_cli (wt : WireType) (bs : List (BitVec 8)) :
    (match CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes (cliWtToSpqr wt) bs with
     | .ok p => some p | .error _ => none) = mergeBytes wt bs := by
  by_cases hwt : wt = .lengthDelimited
  · subst hwt; dsimp only [cliWtToSpqr]
    have hd := spqr_decodeVarint_eq_cli bs
    cases hsp : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs with
    | error _ =>
      rw [hsp] at hd; rw [Spqr.ProtoVarintBytesMergeBase.mergeBytes_of_decode_err hsp]; simp [mergeBytes, ← hd]
    | ok p =>
      obtain ⟨len, rest⟩ := p; rw [hsp] at hd
      by_cases hlt : rest.length < len.toNat
      · rw [Spqr.ProtoVarintBytesMergeBase.mergeBytes_of_underflow hsp hlt]; simp [mergeBytes, ← hd, hlt]
      · rw [Spqr.ProtoVarintBytesMergeBase.mergeBytes_of_ok hsp (by omega)]; simp [mergeBytes, ← hd, hlt]
  · have hne : cliWtToSpqr wt ≠ .lengthDelimited := by cases wt <;> simp_all [cliWtToSpqr]
    rw [Spqr.ProtoVarintBytesMergeBase.mergeBytes_of_wt_ne bs hne]; simp [mergeBytes, hwt]

private def rebindMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : MallocngIface onExit (rebindPlAtoms pl bytesPairs) :=
  { m with malloc_ok := m.malloc_ok, libc_malloc_impl_ok := m.libc_malloc_impl_ok
           realloc_null_ok := m.realloc_null_ok, libc_realloc_null_ok := m.libc_realloc_null_ok
           realloc_ok := m.realloc_ok, libc_realloc_ok := m.libc_realloc_ok
           free_ok := m.free_ok, libc_free_ok := m.libc_free_ok }

set_option maxRecDepth 2048 in
/-- Top-level `0-sorry` `AbiCallOk` contract for `libsignal_cli`'s `prost::encoding::bytes::merge`. -/
theorem cli_prost_bytes_merge_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliBytesMergeAtom.id) ctx
      (cliProstBytesMergeSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        physAvail slotsAvail) := by
  let pl' := rebindPlAtoms pl bytesPairs
  let m' : MallocngIface onExit pl' := rebindMallocng m
  let asn := max 64 (max m.mallocStackNeed m.reallocStackNeed)
  have hm_le_asn : m.mallocStackNeed ≤ asn := le_trans (le_max_left _ _) (le_max_right _ _)
  have hrm_le_asn : Nat.max 64 m.reallocStackNeed ≤ asn :=
    Nat.max_le.mpr ⟨le_max_left _ _, le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hcode' : ctx ⊢ CodeAtomLoaded Spqr.ProtoVarintBase.bytesMergeAtom pl' :=
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)).trans
      (codeAtomLoaded_rebindAtoms cliBytesMergeAtom Spqr.ProtoVarintBase.bytesMergeAtom
        pl bytesPairs rfl rfl rfl rfl rfl)
  have hven : Spqr.ProtoVarintBase.veneersNone pl' Spqr.ProtoVarintBase.bytesMergeAtom.id
      Spqr.ProtoVarintBase.bytesMergeOffs = true := by
    simp [Spqr.ProtoVarintBase.veneersNone, Spqr.ProtoVarintBase.bytesMergeOffs, pl', rebindPlAtoms,
      hpl.no_veneers]
  obtain ⟨vtEmpty, fnDropEmpty, vtEven, fnDropEven,
      hvtE, hvtV, hfromE, hfromV, hdropE, hdropV⟩ := hext.wire.bytes_empty_and_even
  have hdeps : Spqr.ProtoVarintBytesMergeBase.BytesFromVecCodeDeps
      onExit pl' ctx m'.Heap m'.Block vtEmpty fnDropEmpty vtEven fnDropEven 48 (48 + m.freeStackNeed) :=
    { vt_empty_slot := hvtE, vt_even_slot := hvtV
      from_empty_ok := fun vp bp sp =>
        conseqStk (hfromE vp bp sp .full) (Nat.le_refl _)
          (fun _ => by dsimp only [Spqr.ProtoVarintBase.spqrBytesFromVecEmptySpec,
            Protocol.DefsSpecsWire.bytesFromVecEmptyCallSpec, Protocol.DefsSpecsWire.VecU8HeaderOwn]; sep_perm)
          (fun _ _ => by dsimp only [Spqr.ProtoVarintBase.spqrBytesFromVecEmptySpec,
            Protocol.DefsSpecsWire.bytesFromVecEmptyCallSpec, Protocol.DefsSpecsWire.VecU8HeaderOwn,
            Protocol.DefsSpecsWire.BytesValOwn]; sep_perm)
      from_even_ok := fun vp bp sp len =>
        conseqStk (hfromV vp bp sp len .full) (Nat.le_refl _)
          (fun _ => by dsimp only [Spqr.ProtoVarintBase.spqrBytesFromVecEvenSpec,
            Protocol.DefsSpecsWire.bytesFromVecEvenCallSpec, Protocol.DefsSpecsWire.VecU8HeaderOwn]; sep_perm)
          (fun _ _ => by dsimp only [Spqr.ProtoVarintBase.spqrBytesFromVecEvenSpec,
            Protocol.DefsSpecsWire.bytesFromVecEvenCallSpec, Protocol.DefsSpecsWire.VecU8HeaderOwn,
            Protocol.DefsSpecsWire.BytesValOwn]; sep_perm)
      drop_empty_ok := conseqStk (hdropE 0#64 1#64 0#64)
        (by dsimp only [Protocol.DefsSpecsWire.emptyBytesDropCallSpec,
          Spqr.ProtoVarintBase.spqrBytesDropEmptySpec]; omega)
      drop_even_ok := fun bp cap pa sa =>
        conseqStk (hdropV (bp ||| 1#64) (bp + BitVec.ofNat 64 cap) cap 0 pa sa) (Nat.le_refl _)
          (fun _ => by
            dsimp only [Spqr.ProtoVarintBase.spqrBytesDropEvenSpec,
              Protocol.DefsSpecsWire.promotableEvenDropInlineCallSpec]
            refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, heven, hne, h1, h63, hbd⟩ => ?_
            obtain ⟨hor1, hand⟩ := even_ptr_or1_props heven; rw [hand, Nat.add_zero]
            exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hor1, hne, rfl, h1, h63, hbd⟩ Entails.rfl)
          (fun _ _ => by dsimp only [Spqr.ProtoVarintBase.spqrBytesDropEvenSpec,
            Protocol.DefsSpecsWire.promotableEvenDropInlineCallSpec]; rw [Nat.add_zero]; exact Entails.rfl) }
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [cliProstBytesMergeSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hbs62, hmax, hpa, hsa⟩ => ?_
  have hspqr := Spqr.ProtoVarintBytesMerge.prost_bytes_merge_of_code
    (pl := pl') m' vtEmpty fnDropEmpty vtEven fnDropEven 48 (48 + m.freeStackNeed) asn
    hdeps (cliWtToSpqr wt) vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs physAvail slotsAvail
    hmax hcode' hven
    (fun hbs_lt => mk_spqr_decode_varint_ok m bufPtrPtr slicePtr dataPtr dq bs physAvail slotsAvail asn hbs_lt hm_le_asn hpl hctx hext)
    (fun oldP pa0 sa0 => conseqStk (cli_do_reserve_fresh_atom_ok m vecPtr oldP 1 1 pa0 sa0 hpl hctx hext.runtimeCtx hext.mallocCtx)
      (by dsimp only [VerifiedLibraries.RustStd.doReserveFreshSpec, asn]; omega))
    (fun oldP oldCap pa0 sa0 => conseqStk (cli_do_reserve_grow_atom_ok m vecPtr oldP 1 1 oldCap [] pa0 sa0 hpl hctx hext.runtimeCtx hext.mallocCtx)
      (by dsimp only [VerifiedLibraries.RustStd.doReserveGrowSpec, asn]; omega))
    (rust_no_alloc_shim_in_runtime_ctx (pl := pl) (onExit := onExit) hpl.runtime hext.runtimeCtx)
    (fun pa0 sa0 => conseqStk (rust_alloc_in_runtime_ctx m pa0 sa0 hpl.runtime hext.runtimeCtx hext.mallocCtx)
      (by dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec, asn]; omega))
    (fun dqSrc srcBs => AbiCallOk.mono_ctx (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok (pl := pl) dqSrc srcBs hpl.sym_memcpy))
    (mk_prost_err_from_ok m hext bytesPairs asn hm_le_asn)
  have hstack_le : 224 + max (160 + asn) (max 48 (48 + m.freeStackNeed)) ≤
      224 + cliBytesMergeSubStack m := by
    have hb := ParseProstBytes1.cliBytesMergeSubStack_bounds m
    have has : asn ≤ Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
         Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩⟩
    have h160 : 160 + asn ≤ cliBytesMergeSubStack m := by unfold cliBytesMergeSubStack; omega
    exact Nat.add_le_add_left (Nat.max_le.mpr ⟨h160, Nat.max_le.mpr ⟨hb.1, hb.2.2.2.2.2.1⟩⟩) 224
  refine Reaches.conseq ?_ (fun _ => ?_) (hspqr rb (224 + cliBytesMergeSubStack m) hsp hstack_le)
  · dsimp only [Spqr.ProtoCodecDefs.prostBytesMergeSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨by rw [cliWtToSpqr_u8]; exact hx0, hx1, hx2, hbs62, hpa, hsa⟩ Entails.rfl)))
  · dsimp only [Spqr.ProtoCodecDefs.prostBytesMergeSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    have hmb := spqr_mergeBytes_eq_cli wt bs
    cases hsp_mb : CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes (cliWtToSpqr wt) bs with
    | ok _ =>
      rw [hsp_mb] at hmb; rw [← hmb]
      exact sepExists_elim fun _ => sepExists_elim fun _ =>
        pure_sepConj_elim_left fun ⟨hx0', hpa', hsa'⟩ =>
          pure_sepConj_intro_left hx0' (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (m.Heap_mono hpa' hsa'))))
    | error _ =>
      rw [hsp_mb] at hmb; rw [← hmb]
      exact sepExists_elim fun _ => sepExists_elim fun _ =>
        pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono (prostDecodeErrOwn_to_cli m.Block rb'.x0) (m.Heap_mono hpa' hsa')))))

end LibsignalBinary.Proofs.Cli.ParseProstVarint
