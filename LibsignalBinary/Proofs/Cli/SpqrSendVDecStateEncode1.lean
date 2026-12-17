/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.Syntax
public import ProofLib.VDec.IR.WP
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.CliSpqrSendDecomp
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2

/-!
# VDec `spqr::send::<Coins>` Top-Level `PqRatchetState` Encoding (`B76..B88`, `B104..B185`) (`Cli.SpqrSendVDecStateEncode1`)

Proves the inlined `PqRatchetState::encode_to_vec` path (`B76..B88`, `B104..B185`):
- `VersionNegotiation`, `Chain`, and `V1State` length computation (`B76..B118`),
- `Vec::with_capacity` allocation via `#3`/`#0` or empty-vec path (`B119..B127`),
- `VersionNegotiation` encoding (`B125..B156`),
- `Chain` encoding including the `links : List ChainEpochPB` loop (`B157..B182`),
- `V1State` outer header + dispatch to `b210_encode_v1_inner_ok` / `B186` (`B183..B185`),
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left pure_sepConj_intro_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  ptsTo_nil ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem VersionNegotiationPB ChainPB ChainEpochPB EpochDirectionPB ChainParamsPB
  V1State PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeVarintAux encodeKey encodeUint64Field encodeInt32Field
  encodeBytesField encodeMessage encodeOptMessage encodeRepeatedMessage encodeState
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen u32VarintFieldEncodedLen i32VarintFieldEncodedLen
  bytesFieldEncodedLen versionNegotiationPBEncodedLen
  versionNegotiationPBEncodedLen_eq_proto
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn OptChainParamsPBOwn EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochPBOwn ChainEpochPBSliceOwn ChainPBOwn OptChainPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  nicheMinus2Word nicheMinus3Word V1StatePBOwn OptPqRatchetInnerPBOwn SpqrByteVecCapOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec uninit_split_at bv64_cap_ne_len
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (
  VecCapFacts prostEncodedLenSpec prostMsgEncodeChainParamsCapSpec prostMsgEncodeDynTagCapSpec
  spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (
  optMsgFieldLen optVersionNegotiationPBFieldEncodedLen optChainPBFieldEncodedLen
  optPqRatchetInnerFieldEncodedLen
  pqRatchetStateEncodedLen_eq_encodeState_length pqRatchetState_subbounds_of_lt
  optVersionNegotiationPBFieldEncodedLen_eq_proto optChainPBFieldEncodedLen_eq_proto
  optPqRatchetInnerFieldEncodedLen_eq_proto chainPB_encodedLen_eq_encode_length
  hw_clz_lsr6_eq_varintLen u32_field_nonzero u32_maxjump_nonzero
  i32_field_zero i32_field_nonzero bytes_field_zero bytes_field_nonzero
  ofNat_add_comm_eq cmn_one_ofNat_false adds_ofNat_hs_false
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (cliSpqrSendCallees pack_spqrByteVecOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2 (
  V1InnerWord0 encodeVarint_length_eq encodeMessage_length
  encodeBytesField_eq_of_ne_zero encodeBytesField_eq_nil_of_zero
  hw_clz_wrap_eq spqrByteVecOwn_unfold varintLen_ge_one varintLen_le_ten
  byteVec_peek_cap peek_cap_frame sepExists_pure_intro optNiche_pack b210_encode_v1_inner_ok
)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendIR)
open VDec.IR (AllocaId IRReaches Val)

/-! ## 1. Pure Protobuf & Memory Peek Helpers -/

private theorem tag_varint_lt_128 {tag : BitVec 32} (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) :
    ((tag <<< 3) ||| 0#32).zeroExtend 64 < 128#64 := by
  rw [BitVec.or_zero]; bv_omega

private theorem encodeUint64Field_nil {tag : BitVec 32} {v : BitVec 64} (hz : (v == 0#64) = true) :
    encodeUint64Field tag v = [] := by simp [encodeUint64Field, hz]

private theorem encodeUint64Field_ne {tag : BitVec 32} {v : BitVec 64}
    (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) (hne : (v == 0#64) = false) :
    encodeUint64Field tag v = [((tag <<< 3) ||| 0#32).truncate 8] ++ encodeVarint v := by
  unfold encodeUint64Field encodeKey encodeVarint encodeVarintAux WireType.toU32
  simp only [hne, Bool.false_eq_true, ↓reduceIte, tag_varint_lt_128 ht]
  rw [show (((tag <<< 3) ||| 0#32).zeroExtend 64).truncate 8 = ((tag <<< 3) ||| 0#32).truncate 8 by bv_omega]

private theorem trunc32_sext64 (v : BitVec 32) : BitVec.truncate 32 (BitVec.signExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_signExtend, hi]; omega

private theorem encodeInt32Field_nil {tag : BitVec 32} {v : BitVec 32}
    (hz : (BitVec.truncate 32 (BitVec.signExtend 64 v) == 0#32) = true) :
    encodeInt32Field tag v = [] := by rw [trunc32_sext64] at hz; simp [encodeInt32Field, hz]

private theorem encodeInt32Field_ne {tag : BitVec 32} {v : BitVec 32}
    (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16)
    (hne : (BitVec.truncate 32 (BitVec.signExtend 64 v) == 0#32) = false) :
    encodeInt32Field tag v = [((tag <<< 3) ||| 0#32).truncate 8] ++ encodeVarint (v.signExtend 64) := by
  rw [trunc32_sext64] at hne
  unfold encodeInt32Field encodeKey encodeVarint encodeVarintAux WireType.toU32
  simp only [hne, Bool.false_eq_true, ↓reduceIte, tag_varint_lt_128 ht]
  rw [show (((tag <<< 3) ||| 0#32).zeroExtend 64).truncate 8 = ((tag <<< 3) ||| 0#32).truncate 8 by bv_omega]

private theorem encodeRepeatedMessage_nil {M : Type} (enc : M → List (BitVec 8)) (tag : BitVec 32) :
    encodeRepeatedMessage enc tag [] = [] := rfl

private theorem encodeRepeatedMessage_cons {M : Type} (enc : M → List (BitVec 8)) (tag : BitVec 32)
    (m : M) (ms : List M) :
    encodeRepeatedMessage enc tag (m :: ms) = encodeMessage enc tag m ++ encodeRepeatedMessage enc tag ms := by
  simp [encodeRepeatedMessage]

private theorem epochDir_peek_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (ed : EpochDirectionPB) :
    EpochDirectionPBOwn block ptr .full ed ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ EpochDirectionPBOwn block ptr .full ed)⌝ := by
  conv_lhs => unfold EpochDirectionPBOwn
  exact sepExists_elim fun pad => pure_sepConj_elim_left fun hbd =>
    peek_cap_frame (byteVec_peek_cap block ptr ed.next)
      (by unfold EpochDirectionPBOwn; apply sepExists_pure_intro pad; exact hbd)

private abbrev InnerWord0Pred (opt : Option PqRatchetState.Inner) (w : BitVec 64) : Prop :=
  (opt = none → w = nicheMinus3Word) ∧
  (∀ pb : V1State, opt = some (.v1 pb) →
    w + 3#64 ≠ 0#64 ∧
    (pb.innerState = none → w = nicheMinus2Word) ∧
    (∀ is : V1State.InnerState, pb.innerState = some is → w + 2#64 ≠ 0#64 ∧ V1InnerWord0 is w))

private theorem peek_inner_intro (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option PqRatchetState.Inner) (w : BitVec 64) (rest : SepProp)
    (hp : InnerWord0Pred opt w)
    (hback : (ptsToU64 ptr .full w ∗ rest) ⊢ OptPqRatchetInnerPBOwn block ptr .full opt) :
    (ptsToU64 ptr .full w ∗ rest) ⊢
      ∃ₛ w' : BitVec 64, ∃ₛ r' : SepProp,
        ⌜InnerWord0Pred opt w'⌝ ∗ ptsToU64 ptr .full w' ∗ r' ∗
        ⌜(ptsToU64 ptr .full w' ∗ r' ⊢ OptPqRatchetInnerPBOwn block ptr .full opt)⌝ := by
  refine Entails.trans ?_ (sepExists_intro _ w)
  refine Entails.trans ?_ (sepExists_intro _ rest)
  exact pure_sepConj_intro_left hp (Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm))

private theorem peek_tagged_v1 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (pb : V1State) (is : V1State.InnerState) (w : BitVec 64) (rest : SepProp)
    (his : pb.innerState = some is) (hw3 : w + 3#64 ≠ 0#64) (hw2 : w + 2#64 ≠ 0#64)
    (hw0 : V1InnerWord0 is w)
    (hback : (ptsToU64 ptr .full w ∗ rest) ⊢ OptPqRatchetInnerPBOwn block ptr .full (some (.v1 pb))) :
    (ptsToU64 ptr .full w ∗ rest) ⊢
      ∃ₛ w' : BitVec 64, ∃ₛ r' : SepProp,
        ⌜InnerWord0Pred (some (.v1 pb)) w'⌝ ∗ ptsToU64 ptr .full w' ∗ r' ∗
        ⌜(ptsToU64 ptr .full w' ∗ r' ⊢ OptPqRatchetInnerPBOwn block ptr .full (some (.v1 pb)))⌝ :=
  peek_inner_intro block ptr (some (.v1 pb)) w rest ⟨by simp, fun pb' h => by
    injection h with h1; injection h1 with h2; subst h2
    refine ⟨hw3, (fun h3 => by rw [his] at h3; cases h3), fun is' h3 => ?_⟩
    rw [his] at h3; injection h3 with h4; subst h4; exact ⟨hw2, hw0⟩⟩ hback

/-- Peek the leading 64-bit discriminant word of `OptPqRatchetInnerPBOwn` at `ptr`. -/
private theorem optPqRatchetInner_peek_word0 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option PqRatchetState.Inner) :
    OptPqRatchetInnerPBOwn block ptr .full opt ⊢
      ∃ₛ w : BitVec 64, ∃ₛ rest : SepProp,
        ⌜InnerWord0Pred opt w⌝ ∗ ptsToU64 ptr .full w ∗ rest ∗
        ⌜(ptsToU64 ptr .full w ∗ rest ⊢ OptPqRatchetInnerPBOwn block ptr .full opt)⌝ := by
  cases opt with
  | none =>
    conv_lhs => dsimp only [OptPqRatchetInnerPBOwn]
    exact sepExists_elim fun tail => pure_sepConj_elim_left fun ht =>
      peek_inner_intro block ptr none nicheMinus3Word _ ⟨fun _ => rfl, fun _ h => by cases h⟩ (optNiche_pack ht)
  | some inn =>
    cases inn with
    | v1 pb =>
      conv_lhs => dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]
      cases his : pb.innerState with
      | none =>
        refine sepExists_elim fun tail => pure_sepConj_elim_left fun ht =>
          peek_inner_intro block ptr (some (.v1 pb)) nicheMinus2Word _ ⟨by simp, fun pb' h => ?_⟩ ?_
        · injection h with h1; injection h1 with h2; subst h2
          exact ⟨by decide, fun _ => rfl, fun _ h3 => by rw [his] at h3; cases h3⟩
        · dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]; rw [his]; exact optNiche_pack ht
      | some is =>
        cases is with
        | ct1Sampled v =>
          conv_lhs => dsimp only [SpqrSendOwn.ChunkedCt1SampledPBOwn]
          apply pure_sepConj_elim_left; intro hbd
          cases huc : v.uc with
          | none =>
            conv_lhs => dsimp only [SpqrSendOwn.OptUnchunkedCt1SentPBOwn]
            rw [sepExists_sepConj_left]; apply sepExists_elim; intro tailU
            rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro htU
            set rest := ptsTo (ptr + 8#64) .full tailU ∗
                SpqrSendOwn.OptPolyEncoderPBOwn block (ptr + 0x80#64) .full v.sendingCt1 ∗
                SpqrSendOwn.OptPolyDecoderPBOwn block (ptr + 0xb8#64) .full v.receivingEk
            refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢ ptsToU64 ptr .full vecNoneNicheWord ∗ rest)
              (peek_tagged_v1 block ptr pb (.ct1Sampled v) vecNoneNicheWord rest his
                (by decide) (by decide) (by dsimp only [V1InnerWord0]; rw [huc]) ?_)
            dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]; rw [his]
            dsimp only [SpqrSendOwn.ChunkedCt1SampledPBOwn]; rw [huc]
            refine pure_sepConj_intro_left hbd ?_
            have hU : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tailU) ⊢
                SpqrSendOwn.OptUnchunkedCt1SentPBOwn block ptr .full none := optNiche_pack htU
            dsimp only [rest]; sep_rw [hU]; sep_perm
          | some u =>
            conv_lhs => dsimp only [SpqrSendOwn.OptUnchunkedCt1SentPBOwn, SpqrSendOwn.UnchunkedCt1SentPBOwn]
            rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hbu
            have hpeek := peek_cap_frame (ptr := ptr) (Q := OptPqRatchetInnerPBOwn block ptr .full (some (.v1 pb)))
              (tail := (SpqrByteVecOwn block (ptr + 0x18#64) .full u.es ∗
                SpqrByteVecOwn block (ptr + 0x30#64) .full u.ct1 ∗
                SpqrSendOwn.OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
                ptsToU64 (ptr + 0x78#64) .full u.epoch) ∗
                SpqrSendOwn.OptPolyEncoderPBOwn block (ptr + 0x80#64) .full v.sendingCt1 ∗
                SpqrSendOwn.OptPolyDecoderPBOwn block (ptr + 0xb8#64) .full v.receivingEk)
              (byteVec_peek_cap block ptr u.hdr) (by
                dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]; rw [his]
                dsimp only [SpqrSendOwn.ChunkedCt1SampledPBOwn]; rw [huc]
                dsimp only [SpqrSendOwn.OptUnchunkedCt1SentPBOwn, SpqrSendOwn.UnchunkedCt1SentPBOwn]
                refine pure_sepConj_intro_left hbd ?_
                have hU : (SpqrByteVecOwn block ptr .full u.hdr ∗ SpqrByteVecOwn block (ptr + 0x18#64) .full u.es ∗
                    SpqrByteVecOwn block (ptr + 0x30#64) .full u.ct1 ∗
                    SpqrSendOwn.OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
                    ptsToU64 (ptr + 0x78#64) .full u.epoch) ⊢
                    (⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn block ptr .full u.hdr ∗
                     SpqrByteVecOwn block (ptr + 0x18#64) .full u.es ∗
                     SpqrByteVecOwn block (ptr + 0x30#64) .full u.ct1 ∗
                     SpqrSendOwn.OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
                     ptsToU64 (ptr + 0x78#64) .full u.epoch) := pure_sepConj_intro_left hbu Entails.rfl
                sep_rw [hU]; sep_perm)
            refine Entails.trans (Entails.trans (by sep_perm) hpeek) ?_
            refine sepExists_elim fun capU => sepExists_elim fun rest => pure_sepConj_elim_left fun hcapU => ?_
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜ptsToU64 ptr .full (BitVec.ofNat 64 capU) ∗ rest ⊢
                OptPqRatchetInnerPBOwn block ptr .full (some (.v1 pb))⌝ ∗
              (ptsToU64 ptr .full (BitVec.ofNat 64 capU) ∗ rest)) ?_
            exact pure_sepConj_elim_left fun hback =>
              peek_tagged_v1 block ptr pb (.ct1Sampled v) (BitVec.ofNat 64 capU) rest his
                (by bv_omega) (by bv_omega) (by dsimp only [V1InnerWord0]; rw [huc]; exact ⟨capU, hcapU, rfl⟩) hback
        | keysUnsampled v | keysSampled v | headerSent v | ct1Received v | ekSentCt1Received v
        | noHeaderReceived v | headerReceived v | ekReceivedCt1Sampled v | ct1Acknowledged v | ct2Sampled v =>
          exact sepExists_elim fun tail => pure_sepConj_elim_left fun ht =>
            peek_tagged_v1 block ptr pb _ _ _ his (by decide) (by decide) rfl
              (by dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]; rw [his]; apply sepExists_pure_intro tail; exact ht)

private theorem vecHdr_alloc_to_capOwn (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (hvf : VecCapFacts vecPtr bufPtr cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ ptsToUninit bufPtr cap) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap [] := by
  unfold SpqrByteVecCapOwn
  refine pure_sepConj_intro_left ⟨hvf.1, Nat.zero_le _, hvf.2.1, hvf.2.2.1, hvf.2.2.2⟩ ?_
  simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
  by_cases hc : cap = 0
  · subst hc; simp only [ite_true]
    sep_rw [show ptsToUninit bufPtr 0 ⊢ emp by rw [AtomSep.ptsToUninit_zero]; exact Entails.rfl]; sep_perm
  · simp only [hc, ite_false]
    sep_rw [show emp ⊢ ptsTo bufPtr .full ([] : List (BitVec 8)) by rw [ptsTo_nil]; exact Entails.rfl]; sep_perm

private theorem pack_vn_pb_at_1260 (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64)
    (vn : VersionNegotiationPB) (capA : Nat) (ptrA : BitVec 64) (padV : List (BitVec 8))
    (hbdV : (ab0 + 0x1260#64).toNat + 0x30 ≤ 2 ^ 64 ∧ padV.length = 4)
    (hcA : (ab0 + 0x1260#64).toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ capA ∧ capA < 2 ^ 63 ∧
      ptrA ≠ 0#64 ∧ ptrA.toNat + capA ≤ 2 ^ 64) :
    (ptsToU64 (ab0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗ ptsToU64 (ab0 + 0x1268#64) .full ptrA ∗
     ptsToU64 (ab0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
     (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
       ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ block ptrA capA) ∗
     OptChainParamsPBOwn (ab0 + 0x1278#64) .full vn.chainParams ∗ ptsToU32 (ab0 + 0x1284#64) .full vn.direction ∗
     ptsToU32 (ab0 + 0x1288#64) .full vn.minVersion ∗ ptsTo (ab0 + 0x128c#64) .full padV) ⊢
    VersionNegotiationPBOwn block (ab0 + 0x1260#64) .full vn := by
  dsimp only [VersionNegotiationPBOwn]
  rw [show ab0 + 0x1260#64 + 0x18#64 = ab0 + 0x1278#64 by bv_omega,
      show ab0 + 0x1260#64 + 0x24#64 = ab0 + 0x1284#64 by bv_omega,
      show ab0 + 0x1260#64 + 0x28#64 = ab0 + 0x1288#64 by bv_omega,
      show ab0 + 0x1260#64 + 0x2c#64 = ab0 + 0x128c#64 by bv_omega]
  refine Entails.trans ?_ (sepExists_intro _ padV); refine pure_sepConj_intro_left hbdV ?_
  have hA := pack_spqrByteVecOwn block (ab0 + 0x1260#64) ptrA capA vn.authKey hcA
  rw [show ab0 + 0x1260#64 + 8#64 = ab0 + 0x1268#64 by bv_omega,
      show ab0 + 0x1260#64 + 16#64 = ab0 + 0x1270#64 by bv_omega] at hA
  sep_rw [hA]; sep_perm

private theorem mul112_ne_112 (n : Nat) (hn : 2 ≤ n) (hlt : n * 112 < 2 ^ 63)
    (h : (BitVec.ofNat 64 (n * 112) == 112#64) = true) : False := by
  have h1 := congrArg BitVec.toNat (beq_iff_eq.mp h)
  have hlt64 : n * 112 < 2 ^ 64 := lt_trans hlt (Nat.pow_lt_pow_right (by omega) (by omega))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, show (112#64 : BitVec 64).toNat = 112 from rfl] at h1; omega

/-- Shared pure equality for `VersionNegotiationPB`'s inlined 4-field length calculation (`B76..B109` & `B125..B145`). -/
private theorem vn_encodedLen_split (vn : VersionNegotiationPB) :
    versionNegotiationPBEncodedLen vn =
      bytesFieldEncodedLen vn.authKey + i32VarintFieldEncodedLen vn.direction +
      i32VarintFieldEncodedLen vn.minVersion +
      match vn.chainParams with
      | none => 0
      | some p => (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys := by
  unfold versionNegotiationPBEncodedLen CryptoVerification.SpqrV1.ProtoRepr.optChainParamsPBFieldEncodedLen
  cases vn.chainParams with
  | none => simp
  | some p =>
    dsimp only [CryptoVerification.SpqrV1.ProtoRepr.chainParamsPBEncodedLen]
    have h1 := CryptoVerification.SpqrV1.ProtoRepr.u32VarintFieldEncodedLen_le_six p.maxJump
    have h2 := CryptoVerification.SpqrV1.ProtoRepr.u32VarintFieldEncodedLen_le_six p.maxOooKeys
    have hv1 : varintLen (BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump + u32VarintFieldEncodedLen p.maxOooKeys)) = 1 := by
      unfold varintLen
      have hclz : ((BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump + u32VarintFieldEncodedLen p.maxOooKeys) ||| 1#64).clz ^^^ 63#64).toNat < 7 :=
        (by decide : ∀ n : Nat, n < 128 → ((BitVec.ofNat 64 n ||| 1#64).clz ^^^ 63#64).toNat < 7) _ (by omega)
      omega
    rw [hv1]; omega

/-! ## 2. Local Macros & Stage 3: `V1State` Outer Header (`B183..B185`) -/

section StateEncode1

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat)
  (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)

local macro "spqrIR" b:term "," args:term "," pre:term : term =>
  `(IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ $b $args $pre)

set_option hygiene false in
local macro "VecCap" bs:term:max : term =>
  `(SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS $bs)

set_option hygiene false in
local macro "StateEncodeCont" : term =>
  `(∀ (bufPtr : BitVec 64) (capS : Nat),
      (capS = (encodeState st).length ∧
       (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64 ∧ capS < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + capS ≤ 2 ^ 64) →
      spqrIR 186, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (encodeState st) ∗
         (if capS = 0 then emp else m.Block bufPtr capS) ∗
         m.Heap (pa - (if capS = 0 then 0 else mallocPhysCost capS))
                (sa - (if capS = 0 then 0 else mallocSlotsCost capS)) ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
         OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗
         ptsToUninit (ab 0 + 4#64) 4 ∗
         ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R))

local macro "enc1_open_push" bufPtr:ident capS:ident hvf:ident curBs:term : tactic =>
  `(tactic| (
    ir_sep_rw [spqrByteVecCapOwn_drop_pure $capS $curBs
      (by (try simp only [List.length_append, List.length_singleton]); omega)]
    ir_sep_rw [uninit_split_at $bufPtr (List.length $curBs) 1 $capS
      (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.2.2]
    ir_enter; ir_steps; ir_branch_bv hcap_eq
    · exfalso; exact bv64_cap_ne_len
        (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.1 hcap_eq))

set_option hygiene false in
local macro "enc1_len_varint_step" curBs:term "," tagByte:term "," slot:term "," ownPred:term ","
    val:term "," encLen:term "," stk:term "," outBs:ident "," hpush:term "," hfit:term ","
    hcapV:term "," body:tactic : tactic =>
  `(tactic| (
    enc1_open_push bufPtr capS hvf $curBs
    · ir_enter; ir_steps
      ir_sep_rw [spqrByteVecCapOwn_close_byte $curBs $tagByte hvf $hpush]
      ir_call (prostEncodedLenSpec $slot ($ownPred m.Block $slot .full $val) ($encLen $val) $stk)
      · ir_pure_left hr0; subst hr0; ir_steps
        ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 ($encLen $val))
          (ab 0 + 0x590#64) bufPtr capS ($curBs ++ [$tagByte]))
        · set $outBs:ident := $curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($encLen $val))
          ($body:tactic)
        · exact ⟨BitVec.ofNat 64 ($encLen $val), ab 0 + 0x590#64, bufPtr, capS, $curBs ++ [$tagByte], rfl⟩
        · exact ⟨rfl, rfl, $hcapV⟩
      · exact ⟨$slot, .full, $val, rfl⟩
      · exact ⟨rfl, $hfit⟩))

local macro "enc1_step_varint" bufPtr:ident capS:ident hvf:ident curBs:term ","
    tagByte:term "," fldVar:term "," encVal:term "," nilLem:ident "," neLem:ident ","
    enterTac:tactic "," htot:term "," hkNext:term : tactic =>
  `(tactic| (
    have hk' := $hkNext; have htot' := $htot
    $enterTac; ir_branch_bv hv0
    · have hf : $fldVar = [] := $nilLem hv0
      rw [hf, List.append_nil] at hk'; exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
    · have hf : $fldVar = [$tagByte] ++ encodeVarint $encVal := $neLem (by decide) hv0
      have hf_len : ($fldVar).length = 1 + (encodeVarint $encVal).length := by rw [hf]; simp; omega
      set bsCur := $curBs
      have hbsCur_len : bsCur.length + ($fldVar).length ≤ $capS := by
        simp only [bsCur, List.length_append] at htot' ⊢; omega
      enc1_open_push $bufPtr $capS $hvf bsCur
      · ir_enter; ir_steps
        ir_sep_rw [spqrByteVecCapOwn_close_byte bsCur $tagByte $hvf (by omega)]
        ir_call (prostEncodeVarintCapSpec $encVal (ab 0 + 0x590#64) $bufPtr $capS (bsCur ++ [$tagByte]))
        · ir_steps; rw [hf] at hk'
          exact VDec.IR.IRReaches.conseq (by simp only [bsCur, List.append_assoc]; sep_perm) hk'
        · exact ⟨$encVal, ab 0 + 0x590#64, $bufPtr, $capS, bsCur ++ [$tagByte], rfl⟩
        · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩))

local macro "enc1_step_u64" bufPtr:ident capS:ident hvf:ident curBs:term ","
    tagByte:term "," fldVar:term "," val:term "," htot:term "," hkNext:term : tactic =>
  `(tactic| enc1_step_varint $bufPtr $capS $hvf $curBs, $tagByte, $fldVar, $val,
      encodeUint64Field_nil, encodeUint64Field_ne, (ir_enter; ir_steps), $htot, $hkNext)

local macro "enc1_step_i32" bufPtr:ident capS:ident hvf:ident curBs:term ","
    tagByte:term "," fldVar:term "," val:term "," htot:term "," hkNext:term : tactic =>
  `(tactic| enc1_step_varint $bufPtr $capS $hvf $curBs, $tagByte, $fldVar, (($val).signExtend 64),
      encodeInt32Field_nil, encodeInt32Field_ne, skip, $htot, $hkNext)

local macro "enc1_step_i32_len" hkNext:term : tactic =>
  `(tactic| (
    have hk' := $hkNext; ir_enter; ir_steps; ir_branch_bv hv0
    · ir_enter; rw [i32_field_zero hv0] at hk'; exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
    · ir_enter; rw [i32_field_nonzero hv0]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk'))

local macro "enc1_step_bytes_body" bufPtr:ident capS:ident hvf:ident curBs:term ","
    tagByte:term "," fldVar:term "," xs:term "," htot:term "," capX:term "," hbz:term ","
    postTac:tactic "," hkNext:term : tactic =>
  `(tactic| (
    have hk' := $hkNext; have htot' := $htot; have hbz' := $hbz
    have hnz : ($xs).length ≠ 0 := by intro h; rw [h] at hbz'; simp at hbz'
    have hcapX_nz : $capX ≠ 0 := by omega
    simp only [hcapX_nz, ite_false] at hk' ⊢
    have hf : $fldVar = [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($xs).length) ++ $xs :=
      encodeBytesField_eq_of_ne_zero (by decide) hbz'
    have hf_len : ($fldVar).length = 1 + (encodeVarint (BitVec.ofNat 64 ($xs).length)).length + ($xs).length := by
      rw [hf]; simp [List.length_append]; omega
    set bsCur := $curBs
    have hbsCur_len : bsCur.length + ($fldVar).length ≤ $capS := by
      simp only [bsCur, List.length_append] at htot' ⊢; omega
    enc1_open_push $bufPtr $capS $hvf bsCur
    · ir_enter; ir_steps
      ir_sep_rw [spqrByteVecCapOwn_close_byte bsCur $tagByte $hvf (by omega)]
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 ($xs).length) (ab 0 + 0x590#64) $bufPtr $capS (bsCur ++ [$tagByte]))
      · ir_sep_rw [spqrByteVecCapOwn_drop_pure $capS
          (bsCur ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($xs).length)) (by omega)]
        ir_steps; ir_branch_bv hhi
        · exfalso; simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at hhi; have := ($hvf).2.1; omega
        · ir_sep_rw [uninit_split_at $bufPtr
            (bsCur ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($xs).length)).length
            ($xs).length $capS (by simp only [List.length_append, List.length_singleton]; omega) ($hvf).2.2.2]
          have hlen_bv : (BitVec.ofNat 64 ($xs).length).toNat = ($xs).length := by rw [BitVec.toNat_ofNat]; omega
          ir_sep_rw [show ptsToUninit
              ($bufPtr + BitVec.ofNat 64 (bsCur ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($xs).length)).length)
              ($xs).length ⊢
            ptsToUninit
              ($bufPtr + BitVec.ofNat 64 (bsCur ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($xs).length)).length)
              (BitVec.ofNat 64 ($xs).length).toNat from by rw [hlen_bv]; exact Entails.rfl]
          ir_enter; ir_steps
          ir_call (memcpyUninitSpec .full $xs)
          · ir_steps
            ir_sep_rw [spqrByteVecCapOwn_close_slice
              (bsCur ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($xs).length)) $xs
              (by omega) $hvf (by simp only [List.length_append, List.length_singleton]; omega)]
            $postTac; rw [hf] at hk'
            exact VDec.IR.IRReaches.conseq (by simp only [bsCur, List.append_assoc]; sep_perm) hk'
          · exact ⟨.full, $xs, rfl⟩
          · exact ⟨hlen_bv.symm, by
              rw [hlen_bv, BitVec.toNat_add, BitVec.toNat_ofNat]
              simp only [List.length_append, List.length_singleton]; have := ($hvf).2.1; have := ($hvf).2.2.2; omega,
              by rw [hlen_bv]; omega⟩
      · exact ⟨BitVec.ofNat 64 ($xs).length, ab 0 + 0x590#64, $bufPtr, $capS, bsCur ++ [$tagByte], rfl⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩))

set_option hygiene false in
local macro "enc1_step_opt_chain_params" opt:term "," slot:term "," pOff1:term "," pOff2:term ","
    tagLit:term "," curBs:term "," targetBs:term "," fldVar:term "," htot:term ","
    nonePreTac:tactic "," nonePackTac:tactic "," somePreTac:tactic "," heqNone:tactic "," heqSome:tactic ","
    hpack:ident "," hkFinal:term : tactic =>
  `(tactic| (
    cases hp : $opt:term with
    | none =>
      ($nonePreTac:tactic); ir_branch_bv hbrP
      · ($nonePackTac:tactic); rw [hp] at $hpack:ident; ir_sep_rw [$hpack:term]
        rw [show $curBs = $targetBs by ($heqNone:tactic)]
        exact VDec.IR.IRReaches.conseq (by sep_perm) $hkFinal
      · exfalso; simp at hbrP
    | some p =>
      ($somePreTac:tactic); dsimp only [OptChainParamsPBOwn]; ir_pure_left hbp
      have hp1 : $slot + 4#64 = $pOff1 := by bv_omega
      have hp2 : $slot + 8#64 = $pOff2 := by bv_omega
      rw [hp1, hp2]; ir_enter; (try ir_steps); ir_branch_bv hbrP
      · exfalso; simp at hbrP
      · ir_enter; ir_steps
        ir_call (prostMsgEncodeChainParamsCapSpec $tagLit p (ab 0 + 0x590#64) bufPtr capS $curBs)
        · ir_steps
          have hreP : (ptsToU32 $slot .full 1#32 ∗ ptsToU32 $pOff1 .full p.maxJump ∗
              ptsToU32 $pOff2 .full p.maxOooKeys) ⊢ OptChainParamsPBOwn $slot .full (some p) := by
            dsimp only [OptChainParamsPBOwn]; rw [hp1, hp2]; exact pure_sepConj_intro_left hbp Entails.rfl
          ir_sep_rw [hreP]; rw [hp] at $hpack:ident; ir_sep_rw [$hpack:term]
          rw [show $curBs ++ encodeMessage ChainParamsPB.encodeRaw $tagLit p = $targetBs by ($heqSome:tactic)]
          exact VDec.IR.IRReaches.conseq (by sep_perm) $hkFinal
        · exact ⟨$tagLit, p, ab 0 + 0x590#64, bufPtr, capS, $curBs, rfl⟩
        · exact ⟨by decide, by simp, by simp, rfl, by decide, by decide, by
            simp only [$fldVar:term, hp, encodeOptMessage, List.length_append] at $htot ⊢; omega⟩))

set_option hygiene false in
local macro "enc1_open_vn_pb" : tactic =>
  `(tactic| (
    dsimp only [VersionNegotiationPBOwn]; ir_exists padV; ir_pure_left hbdV
    rw [show ab 0 + 0x1260#64 + 0x18#64 = ab 0 + 0x1278#64 by bv_omega,
        show ab 0 + 0x1260#64 + 0x24#64 = ab 0 + 0x1284#64 by bv_omega,
        show ab 0 + 0x1260#64 + 0x28#64 = ab 0 + 0x1288#64 by bv_omega,
        show ab 0 + 0x1260#64 + 0x2c#64 = ab 0 + 0x128c#64 by bv_omega]
    ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x1260#64) vn.authKey]
    ir_exists capA; ir_exists ptrA; ir_pure_left hcA
    rw [show ab 0 + OfNat.ofNat 4704 + OfNat.ofNat 8 = ab 0 + 0x1268#64 by bv_omega,
        show ab 0 + OfNat.ofNat 4704 + OfNat.ofNat 16 = ab 0 + 0x1270#64 by bv_omega]
    have hpackV := pack_vn_pb_at_1260 m.Block (ab 0) vn capA ptrA padV hbdV hcA))

set_option hygiene false in
local macro "enc1_vn_chainParams_len" bidMid:term "," argsMid:term "," preMid:term ","
    hkNext:ident "," noneRw:tactic "," someRw:tactic : tactic =>
  `(tactic| (
    cases hp : vn.chainParams with
    | none =>
      ($noneRw:tactic); dsimp only [OptChainParamsPBOwn]; ir_exists tailP; ir_pure_left htailP
      ir_enter; ir_steps; ir_branch_bv hne1
      · ir_enter
        have hreP : (ptsToU32 (ab 0 + 0x1278#64) .full 0#32 ∗ ptsTo (ab 0 + 0x1278#64 + 4#64) .full tailP) ⊢
            OptChainParamsPBOwn (ab 0 + 0x1278#64) .full none := by
          unfold OptChainParamsPBOwn; apply sepExists_pure_intro tailP; exact htailP
        ir_sep_rw [hreP]; exact VDec.IR.IRReaches.conseq (by sep_perm) $hkNext
      · exfalso; simp at hne1
    | some p =>
      have hlP : lP = (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys := by simp [lP, hp]
      ($someRw:tactic); dsimp only [OptChainParamsPBOwn] at $hkNext:ident ⊢; ir_pure_left hbp
      rw [show ab 0 + 0x1278#64 + 4#64 = ab 0 + 0x127c#64 by bv_omega,
          show ab 0 + 0x1278#64 + 8#64 = ab 0 + 0x1280#64 by bv_omega] at $hkNext:ident ⊢
      have hreB : (ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗ ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗
          ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys) ⊢
          (⌜(ab 0 + 0x1278#64).toNat + 12 ≤ 2 ^ 64⌝ ∗ ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗
           ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗ ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys) :=
        pure_sepConj_intro_left hbp Entails.rfl
      have hkMid : spqrIR $bidMid, $argsMid, $preMid := by
        ir_enter; rw [show BitVec.truncate 32 (p.maxOooKeys.zeroExtend 64) = p.maxOooKeys by bv_omega]; ir_branch_bv hmo0
        · have hu : u32VarintFieldEncodedLen p.maxOooKeys = 0 := by simp [u32VarintFieldEncodedLen, of_decide_eq_true hmo0]
          ir_enter; ir_enter; rw [BitVec.zero_add]; rw [hlP, hu, Nat.add_zero] at $hkNext:ident
          ir_sep_rw [hreB]; exact VDec.IR.IRReaches.conseq (by sep_perm) $hkNext
        · ir_enter; rw [u32_field_nonzero hmo0]; ir_enter; rw [ofNat_add_comm_eq, ← hlP]
          ir_sep_rw [hreB]; exact VDec.IR.IRReaches.conseq (by sep_perm) $hkNext
      ir_enter; ir_steps; ir_branch_bv hne1
      · exfalso; simp at hne1
      · ir_enter; ir_steps; ir_branch_bv hmj0
        · have hu : u32VarintFieldEncodedLen p.maxJump = 0 := by simp [u32VarintFieldEncodedLen, of_decide_eq_true hmj0]
          ir_enter; rw [hu] at hkMid; exact VDec.IR.IRReaches.conseq (by sep_perm) hkMid
        · ir_enter; rw [u32_maxjump_nonzero hmj0]; exact VDec.IR.IRReaches.conseq (by sep_perm) hkMid))

/-- `B183..B185`: encodes `st.inner : Option PqRatchetState.Inner` (tag 3 = `0x1a`), dispatching `B210`. -/
private theorem b183_encode_v1_ok (dqJt : Dfrac)
    (inn : Option PqRatchetState.Inner) (v1W0 : BitVec 64) (hw : InnerWord0Pred inn v1W0)
    (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (match inn with | none => [] | some i => PqRatchetState.Inner.encode i).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : spqrIR 186, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
      (VecCap (bs0 ++ match inn with | none => [] | some i => PqRatchetState.Inner.encode i) ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full inn ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R)) :
    spqrIR 183, [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
      (VecCap bs0 ∗ OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full inn ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
  cases inn with
  | none =>
    rw [hw.1 rfl]; ir_enter; ir_branch_bv hbr
    · simp only [List.append_nil] at hk; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · exfalso; simp [nicheMinus3Word] at hbr
  | some i =>
    cases i with
    | v1 pb =>
      dsimp only at hcap; obtain ⟨hne3, hnone2, hsome2⟩ := hw.2 pb rfl
      have hlen_v1 : (PqRatchetState.Inner.encode (.v1 pb)).length =
          1 + varintLen (BitVec.ofNat 64 (V1State.encodedLen pb)) + V1State.encodedLen pb := by
        dsimp only [PqRatchetState.Inner.encode, V1State.encodedLen]
        exact encodeMessage_length V1State.encodeRaw 3#32 (by decide) pb
      ir_enter; ir_branch_bv hbr
      · exfalso; exact hne3 (of_decide_eq_true hbr)
      · dsimp only [OptPqRatchetInnerPBOwn] at hk ⊢
        enc1_len_varint_step bs0, 0x1a#8, (ab 0 + 0x12e0#64), V1StatePBOwn, pb, V1State.encodedLen, 80, bs1,
          (by omega), (by have := hvf.2.1; omega),
          (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega), (
          have hbs1_len : bs1.length + (V1State.encodeRaw pb).length ≤ capS := by
            simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
            dsimp only [V1State.encodedLen] at hlen_v1 ⊢; omega
          ir_steps; ir_branch_bv hne2
          · cases his : pb.innerState with
            | none => exfalso; rw [hnone2 his] at hne2; simp [nicheMinus2Word] at hne2
            | some is =>
              obtain ⟨_, hwis⟩ := hsome2 is his
              have hpb_eq : pb = ⟨some is⟩ := by cases pb; simp_all
              rw [hpb_eq] at hk ⊢
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b210_encode_v1_inner_ok pl m F K B abortPre callocStack ab retQ dqJt is v1W0 hwis
                  bufPtr capS bs1 (by rw [hpb_eq] at hbs1_len; exact hbs1_len) hvf
                  sretPtr dropCap dropPtr chainCap x23 _ ?_)
              have heq : bs1 ++ V1State.InnerState.encode is = bs0 ++ PqRatchetState.Inner.encode (.v1 ⟨some is⟩) := by
                have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
                simp only [bs1, PqRatchetState.Inner.encode, encodeMessage, hk3, V1State.encodedLen,
                  V1State.encodeRaw, hpb_eq, List.append_assoc]
              rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
          · cases his : pb.innerState with
            | some is =>
              exfalso; exact (hsome2 is his).1 (of_decide_eq_true (by cases h : (v1W0 + 2#64 == 0#64) <;> simp_all))
            | none =>
              have heq : bs1 = bs0 ++ PqRatchetState.Inner.encode (.v1 pb) := by
                have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
                simp only [bs1, PqRatchetState.Inner.encode, encodeMessage, hk3, V1State.encodedLen,
                  V1State.encodeRaw, his, List.append_nil, List.append_assoc]
              rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk)

/-! ## 3. Stage 2B: `ChainPB` Encoding & `links` Induction Loop (`B157..B182`) -/

/-- `B168..B173, B167 -> B174`: encodes a non-empty suffix `e :: es` of `ChainPB.links` (`0x70` B stride). -/
private theorem b168_chain_links_loop_ok (bufPtr : BitVec 64) (capS : Nat)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr v1W0 x23 : BitVec 64)
    (epochs : List ChainEpochPB) (hne : epochs ≠ []) (curPtr : BitVec 64) (bs : List (BitVec 8)) (R : SepProp)
    (hrem_lt : epochs.length * 112 < 2 ^ 63)
    (hcap : bs.length + (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 epochs).length ≤ capS)
    (hk : spqrIR 174, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 v1W0, .i64 x23],
      (VecCap (bs ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 epochs) ∗
       ChainEpochPBSliceOwn m.Block curPtr .full epochs ∗ R)) :
    spqrIR 168, [.i64 curPtr, .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 (BitVec.ofNat 64 (epochs.length * 112)),
      .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 v1W0, .i64 x23],
      (VecCap bs ∗ ChainEpochPBSliceOwn m.Block curPtr .full epochs ∗ R) := by
  induction epochs generalizing curPtr bs R with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    rw [encodeRepeatedMessage_cons] at hcap hk
    have he_len := encodeMessage_length ChainEpochPB.encodeRaw 3#32 (by decide) e
    dsimp only [ChainEpochPBSliceOwn] at hk ⊢
    have hk167 : spqrIR 167,
        [.i64 (BitVec.ofNat 64 ((e :: rest).length * 112)), .i64 curPtr,
         .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 v1W0, .i64 x23],
        (VecCap (bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) ∗
         ChainEpochPBOwn m.Block curPtr .full e ∗ ChainEpochPBSliceOwn m.Block (curPtr + 0x70#64) .full rest ∗ R) := by
      have hsub : BitVec.ofNat 64 ((e :: rest).length * 112) - 0x70#64 = BitVec.ofNat 64 (rest.length * 112) := by
        apply BitVec.eq_of_toNat_eq; simp only [List.length_cons, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      ir_enter; ir_branch_bv hdone
      · cases rest with
        | nil => simp only [encodeRepeatedMessage_nil, List.append_nil] at hk; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
        | cons e2 rest2 => exact False.elim (mul112_ne_112 (e :: e2 :: rest2).length (by simp) hrem_lt hdone)
      · cases rest with
        | nil => exfalso; simp at hdone
        | cons e2 rest2 =>
          rw [hsub]; set R' := ChainEpochPBOwn m.Block curPtr .full e ∗ R; rw [(List.append_assoc _ _ _).symm] at hk
          have hrem_lt2 : (e2 :: rest2).length * 112 < 2 ^ 63 :=
            lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by decide)) hrem_lt
          have hcap2 : (bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e).length +
              (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e2 :: rest2)).length ≤ capS := by
            rw [List.length_append, Nat.add_assoc]; rw [List.length_append] at hcap; exact hcap
          exact VDec.IR.IRReaches.conseq (by dsimp only [R']; sep_perm)
            (ih (by simp) (curPtr + 0x70#64) (bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) R'
              hrem_lt2 hcap2 (VDec.IR.IRReaches.conseq (by dsimp only [R']; sep_perm) hk))
    have hcap_e : bs.length + (encodeMessage ChainEpochPB.encodeRaw 3#32 e).length ≤ capS := by
      simp only [List.length_append] at hcap; omega
    enc1_len_varint_step bs, 0x1a#8, curPtr, ChainEpochPBOwn, e, ChainEpochPB.encodedLen, 16, bs1,
      (by omega), (by dsimp only [ChainEpochPB.encodedLen]; have := hvf.2.1; omega),
      (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq,
          ChainEpochPB.encodedLen] at hcap_e he_len ⊢; omega), (
      have hbs1_len : bs1.length + (ChainEpochPB.encodeRaw e).length ≤ capS := by
        simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq,
          ChainEpochPB.encodedLen] at hcap_e he_len ⊢; omega
      dsimp only [ChainEpochPBOwn]; ir_pure_left hbdE
      have hpackE : (OptEpochDirectionPBOwn m.Block curPtr .full e.send ∗
          OptEpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full e.recv) ⊢
          ChainEpochPBOwn m.Block curPtr .full e := pure_sepConj_intro_left hbdE Entails.rfl
      have hk171 : spqrIR 171,
          [.i64 curPtr, .i64 (BitVec.ofNat 64 ((e :: rest).length * 112)),
           .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 v1W0, .i64 x23],
          (VecCap (bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send) ∗
           OptEpochDirectionPBOwn m.Block curPtr .full e.send ∗
           OptEpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full e.recv ∗
           ChainEpochPBSliceOwn m.Block (curPtr + 0x70#64) .full rest ∗ R) := by
        cases hrecv : e.recv with
        | none =>
          conv in OptEpochDirectionPBOwn _ (curPtr + 0x38#64) _ _ => dsimp only [OptEpochDirectionPBOwn]
          ir_exists tailR; ir_pure_left htailR
          ir_enter; ir_steps; ir_branch_bv hbrR
          · ir_sep_rw [show (ptsToU64 (curPtr + 0x38#64) .full vecNoneNicheWord ∗
                ptsTo (curPtr + 0x38#64 + 8#64) .full tailR) ⊢
                OptEpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full none from optNiche_pack htailR]
            rw [hrecv] at hpackE; ir_sep_rw [hpackE]
            have heq : bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send =
                bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e := by
              have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
              simp only [bs1, encodeMessage, hk3, ChainEpochPB.encodedLen, ChainEpochPB.encodeRaw,
                hrecv, encodeOptMessage, List.append_nil, List.append_assoc]
            rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk167
          · exfalso; simp [vecNoneNicheWord] at hbrR
        | some edR =>
          conv in OptEpochDirectionPBOwn _ (curPtr + 0x38#64) _ _ => dsimp only [OptEpochDirectionPBOwn]
          ir_sep_rw [epochDir_peek_cap m.Block (curPtr + 0x38#64) edR]
          ir_exists capR; ir_exists restR; ir_pure_left hcapR; ir_pure_left hbackR
          ir_enter; ir_steps; ir_branch_bv hbrR
          · exfalso; exact cmn_one_ofNat_false hcapR hbrR
          · ir_sep_rw [hbackR]; ir_enter
            ir_call (prostMsgEncodeDynTagCapSpec 2#32 (curPtr + 0x38#64) (ab 0 + 0x590#64) bufPtr
              (EpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full edR)
              (encodeMessage EpochDirectionPB.encodeRaw 2#32 edR) capS
              (bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send) 112)
            · ir_steps; rw [hrecv] at hpackE
              conv at hpackE in OptEpochDirectionPBOwn _ (curPtr + 0x38#64) _ _ => dsimp only [OptEpochDirectionPBOwn]
              ir_sep_rw [hpackE]
              have heq : bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send ++
                  encodeMessage EpochDirectionPB.encodeRaw 2#32 edR = bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e := by
                have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
                simp only [bs1, encodeMessage, hk3, ChainEpochPB.encodedLen, ChainEpochPB.encodeRaw,
                  hrecv, encodeOptMessage, List.append_assoc]
              rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk167
            · exact ⟨2#32, curPtr + 0x38#64, ab 0 + 0x590#64, bufPtr, .full, edR, capS,
                bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send, rfl⟩
            · exact ⟨by decide, rfl, rfl, by decide, by decide, by
                dsimp only [ChainEpochPB.encodeRaw] at hbs1_len; rw [hrecv] at hbs1_len
                simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩
      cases hsend : e.send with
      | none =>
        rw [hsend] at hk171; simp only [encodeOptMessage, List.append_nil] at hk171
        dsimp only [OptEpochDirectionPBOwn]; ir_exists tailS; ir_pure_left htailS; ir_steps; ir_branch_bv hbrS
        · ir_sep_rw [show (ptsToU64 curPtr .full vecNoneNicheWord ∗ ptsTo (curPtr + 8#64) .full tailS) ⊢
              OptEpochDirectionPBOwn m.Block curPtr .full none from optNiche_pack htailS]
          exact VDec.IR.IRReaches.conseq (by dsimp only [OptEpochDirectionPBOwn]; sep_perm) hk171
        · exfalso; simp [vecNoneNicheWord] at hbrS
      | some edS =>
        rw [hsend] at hk171; dsimp only [encodeOptMessage, OptEpochDirectionPBOwn] at hk171 ⊢
        ir_sep_rw [epochDir_peek_cap m.Block curPtr edS]
        ir_exists capS0; ir_exists restS0; ir_pure_left hcapS0; ir_pure_left hbackS0; ir_steps; ir_branch_bv hbrS
        · exfalso; exact cmn_one_ofNat_false hcapS0 hbrS
        · ir_sep_rw [hbackS0]; ir_enter
          ir_call (prostMsgEncodeDynTagCapSpec 1#32 curPtr (ab 0 + 0x590#64) bufPtr
            (EpochDirectionPBOwn m.Block curPtr .full edS)
            (encodeMessage EpochDirectionPB.encodeRaw 1#32 edS) capS bs1 112)
          · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk171
          · exact ⟨1#32, curPtr, ab 0 + 0x590#64, bufPtr, .full, edS, capS, bs1, rfl⟩
          · exact ⟨by decide, rfl, rfl, by decide, by decide, by
              dsimp only [ChainEpochPB.encodeRaw] at hbs1_len; rw [hsend] at hbs1_len
              simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩)

/-- `B174..B182 -> B183`: encodes the tail 3 fields of `ChainPB` (`nextRoot`, `sendEpoch`, `params`). -/
private theorem b174_encode_chain_tail_ok (ch : ChainPB) (capCh : Nat) (bufPtr : BitVec 64) (capS : Nat)
    (bs0 : List (BitVec 8)) (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (v1W0 sretPtr dropCap dropPtr x23 : BitVec 64) (ChHead R : SepProp)
    (htot : (bs0 ++ [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch))).length +
      ((encodeInt32Field 1#32 ch.direction).length + (encodeUint64Field 2#32 ch.currentEpoch).length +
       (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links).length +
       (encodeBytesField 4#32 ch.nextRoot).length + (encodeUint64Field 5#32 ch.sendEpoch).length +
       (encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params).length) ≤ capS)
    (hpackCh : (ChHead ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
        ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
        OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params) ⊢
        ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch)
    (hk : spqrIR 183, [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 (BitVec.ofNat 64 capCh), .i64 x23],
      (VecCap (bs0 ++ encodeMessage ChainPB.encodeRaw 2#32 ch) ∗
       ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch ∗
       ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 capCh) ∗ R)) :
    spqrIR 174, [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (VecCap (bs0 ++ [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch)) ++
        encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
        encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links) ∗
       ChHead ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
       ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
       OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params ∗
       ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 capCh) ∗ R) := by
  set bs1 := bs0 ++ [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch))
  set f1 := encodeInt32Field 1#32 ch.direction
  set f2 := encodeUint64Field 2#32 ch.currentEpoch
  set f3 := encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links
  set f4 := encodeBytesField 4#32 ch.nextRoot
  set f5 := encodeUint64Field 5#32 ch.sendEpoch
  set f6 := encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params
  set tailRest := ChHead ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
      ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
      OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params ∗
      ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 capCh) ∗ R
  have hk181 : spqrIR 181, [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 (BitVec.ofNat 64 capCh), .i64 x23],
      (VecCap (bs1 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5) ∗ tailRest) := by
    dsimp only [tailRest]
    enc1_step_opt_chain_params ch.params, (ab 0 + 0x12d0#64), (ab 0 + 0x12d4#64), (ab 0 + 0x12d8#64),
      6#32, (bs1 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5), (bs0 ++ encodeMessage ChainPB.encodeRaw 2#32 ch), f6, htot,
      (dsimp only [OptChainParamsPBOwn]; ir_exists tailP; ir_pure_left htailP; ir_enter; ir_steps),
      (have hreP : (ptsToU32 (ab 0 + 0x12d0#64) .full 0#32 ∗ ptsTo (ab 0 + 0x12d0#64 + 4#64) .full tailP) ⊢
           OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full none := by
         unfold OptChainParamsPBOwn; apply sepExists_pure_intro tailP; exact htailP
       ir_sep_rw [hreP]),
      skip,
      (have hk2 : encodeKey 2#32 .lengthDelimited = [0x12#8] := rfl
       simp only [bs1, f1, f2, f3, f4, f5, encodeMessage, hk2, ChainPB.encodedLen, ChainPB.encodeRaw,
         hp, encodeOptMessage, List.append_nil, List.append_assoc]),
      (have hk2 : encodeKey 2#32 .lengthDelimited = [0x12#8] := rfl
       simp only [bs1, f1, f2, f3, f4, f5, encodeMessage, hk2, ChainPB.encodedLen, ChainPB.encodeRaw,
         hp, encodeOptMessage, List.append_assoc]),
      hpackCh, hk
  have hk178 : spqrIR 178, [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (VecCap (bs1 ++ f1 ++ f2 ++ f3 ++ f4) ∗ tailRest) := by
    dsimp only [tailRest] at hk181 ⊢
    enc1_step_u64 bufPtr capS hvf (bs1 ++ f1 ++ f2 ++ f3 ++ f4), 0x28#8, f5, ch.sendEpoch, htot, hk181
  dsimp only [tailRest] at hk178 ⊢
  ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x12a8#64) ch.nextRoot]
  ir_exists capR; ir_exists ptrR; ir_pure_left hcR
  have hr1 : ab 0 + 0x12a8#64 + 8#64 = ab 0 + 0x12b0#64 := by bv_omega
  have hr2 : ab 0 + 0x12a8#64 + 16#64 = ab 0 + 0x12b8#64 := by bv_omega
  have hreR := pack_spqrByteVecOwn m.Block (ab 0 + 0x12a8#64) ptrR capR ch.nextRoot hcR
  rw [hr1, hr2] at hreR
  rw [show ab 0 + OfNat.ofNat 4776 + OfNat.ofNat 8 = ab 0 + 0x12b0#64 from hr1,
      show ab 0 + OfNat.ofNat 4776 + OfNat.ofNat 16 = ab 0 + 0x12b8#64 from hr2]
  ir_enter; ir_steps; ir_branch_bv hbz
  · have hf4 : f4 = [] := encodeBytesField_eq_nil_of_zero (by omega) hbz
    rw [hf4, List.append_nil] at hk178; ir_sep_rw [hreR]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk178
  · enc1_step_bytes_body bufPtr capS hvf (bs1 ++ f1 ++ f2 ++ f3), 0x22#8, f4, ch.nextRoot, htot, capR, hbz,
      (have hnzR : ch.nextRoot.length ≠ 0 := by intro h; rw [h] at hbz; simp at hbz
       simp only [show capR ≠ 0 by omega, ite_false] at hreR; ir_sep_rw [hreR]), hk178

/-- `B157..B182 -> B183`: encodes `optChain : Option ChainPB` (tag 2 = `0x12`), joining `B183`. -/
private theorem b157_encode_chain_ok (optChain : Option ChainPB) (chainCap : BitVec 64)
    (hchW : (optChain = none → chainCap = vecNoneNicheWord) ∧
            (∀ ch : ChainPB, optChain = some ch → ∃ cap : Nat, cap * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 cap))
    (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (encodeOptMessage ChainPB.encodeRaw 2#32 optChain).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (v1W0 sretPtr dropCap dropPtr x23 : BitVec 64) (R : SepProp)
    (hk : spqrIR 183, [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
      (VecCap (bs0 ++ encodeOptMessage ChainPB.encodeRaw 2#32 optChain) ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full optChain ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    spqrIR 157, [.i64 chainCap, .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (VecCap bs0 ∗ OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full optChain ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  cases optChain with
  | none =>
    rw [hchW.1 rfl] at hk ⊢; ir_enter; ir_branch_bv hbr
    · simp only [encodeOptMessage, List.append_nil] at hk; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · exfalso; simp [vecNoneNicheWord] at hbr
  | some ch =>
    obtain ⟨capCh, hcapCh, hw⟩ := hchW.2 ch rfl
    dsimp only [encodeOptMessage, OptChainPBOwn] at hcap hk ⊢
    have hch_msg_len := encodeMessage_length ChainPB.encodeRaw 2#32 (by decide) ch
    ir_enter; rw [hw]; ir_branch_bv hbr
    · exfalso; exact cmn_one_ofNat_false (by omega) hbr
    · enc1_len_varint_step bs0, 0x12#8, (ab 0 + 0x1290#64), ChainPBOwn, ch, ChainPB.encodedLen, 96, bs1,
        (by omega), (by dsimp only [ChainPB.encodedLen]; have := hvf.2.1; omega),
        (by dsimp only [ChainPB.encodedLen]
            simp only [List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢; omega), (
        have hbs1_len : bs1.length + (ChainPB.encodeRaw ch).length ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq,
            ChainPB.encodedLen] at hcap hch_msg_len ⊢; omega
        dsimp only [ChainPBOwn]; ir_exists capL; ir_exists ptrL; ir_pure_left hcL
        have ha1 : ab 0 + 0x1290#64 + 8#64 = ab 0 + 0x1298#64 := by bv_omega
        have ha2 : ab 0 + 0x1290#64 + 0x10#64 = ab 0 + 0x12a0#64 := by bv_omega
        have ha3 : ab 0 + 0x1290#64 + 0x18#64 = ab 0 + 0x12a8#64 := by bv_omega
        have ha4 : ab 0 + 0x1290#64 + 0x30#64 = ab 0 + 0x12c0#64 := by bv_omega
        have ha5 : ab 0 + 0x1290#64 + 0x38#64 = ab 0 + 0x12c8#64 := by bv_omega
        have ha6 : ab 0 + 0x1290#64 + 0x40#64 = ab 0 + 0x12d0#64 := by bv_omega
        have ha7 : ab 0 + 0x1290#64 + 0x4c#64 = ab 0 + 0x12dc#64 := by bv_omega
        rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7]
        let ChHead := ptsToU64 (ab 0 + 0x1290#64) .full (BitVec.ofNat 64 capL) ∗
            ptsToU64 (ab 0 + 0x1298#64) .full ptrL ∗
            ptsToU64 (ab 0 + 0x12a0#64) .full (BitVec.ofNat 64 ch.links.length) ∗
            (if capL = 0 then emp else ChainEpochPBSliceOwn m.Block ptrL .full ch.links ∗
              (if Dfrac.full = .full then ptsToUninit (ptrL + BitVec.ofNat 64 (ch.links.length * 112))
                  ((capL - ch.links.length) * 112) ∗ m.Block ptrL (capL * 112) else emp)) ∗
            ptsToU64 (ab 0 + 0x12c0#64) .full ch.currentEpoch ∗ ptsToU32 (ab 0 + 0x12dc#64) .full ch.direction
        have hpackCh : (ChHead ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
            ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
            OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params) ⊢
            ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch := by
          dsimp only [ChHead, ChainPBOwn]; rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7]
          refine Entails.trans ?_ (sepExists_intro _ capL); refine Entails.trans ?_ (sepExists_intro _ ptrL)
          exact pure_sepConj_intro_left hcL (by sep_perm)
        set f1 := encodeInt32Field 1#32 ch.direction
        set f2 := encodeUint64Field 2#32 ch.currentEpoch
        set f3 := encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links
        set f4 := encodeBytesField 4#32 ch.nextRoot
        set f5 := encodeUint64Field 5#32 ch.sendEpoch
        set f6 := encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params
        have htot : bs1.length + (f1.length + f2.length + f3.length + f4.length + f5.length + f6.length) ≤ capS := by
          dsimp only [ChainPB.encodeRaw] at hbs1_len
          simp only [f1, f2, f3, f4, f5, f6, List.length_append] at hbs1_len ⊢; omega
        rw [hw] at hk
        have hk174 := b174_encode_chain_tail_ok pl m F K B abortPre callocStack ab retQ ch capCh bufPtr capS
          bs0 hvf v1W0 sretPtr dropCap dropPtr x23 ChHead R htot hpackCh hk
        set chRest := ChHead ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
            ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
            OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params ∗
            ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 capCh) ∗ R
        have hk165 : spqrIR 165, [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
            (VecCap (bs1 ++ f1 ++ f2) ∗ chRest) := by
          dsimp only [chRest, ChHead] at hk174 ⊢; ir_enter; ir_steps; ir_branch_bv hln0
          · have hl0 : ch.links = [] := by
              cases h : ch.links with
              | nil => rfl
              | cons hd tl =>
                rw [h] at hln0 hcL
                have : (BitVec.ofNat 64 (hd :: tl).length).toNat = 0 := by rw [of_decide_eq_true hln0]; rfl
                simp [BitVec.toNat_ofNat] at this hcL; omega
            rw [hl0] at hk174 ⊢; rw [encodeRepeatedMessage_nil, List.append_nil] at hk174
            exact VDec.IR.IRReaches.conseq (by sep_perm) hk174
          · have hl_nz : ch.links ≠ [] := by intro h; rw [h] at hln0; simp at hln0
            have hcapL_nz : capL ≠ 0 := by
              cases h : ch.links with | nil => exact absurd h hl_nz | cons _ _ => rw [h] at hcL; simp at hcL; omega
            simp only [hcapL_nz, ite_false] at hk174 ⊢; ir_enter; ir_steps
            have hmul : (BitVec.ofNat 64 ch.links.length <<< 7) - (BitVec.ofNat 64 ch.links.length <<< 4) =
                BitVec.ofNat 64 (ch.links.length * 112) := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
            rw [hmul]
            exact VDec.IR.IRReaches.conseq (by sep_perm)
              (b168_chain_links_loop_ok pl m F K B abortPre callocStack ab retQ bufPtr capS hvf
                v1W0 sretPtr dropCap dropPtr x23 ch.links hl_nz ptrL (bs1 ++ f1 ++ f2) _
                (by omega) (by simp only [f3, List.length_append] at htot ⊢; omega)
                (VDec.IR.IRReaches.conseq (by sep_perm) hk174))
        have hk162 : spqrIR 162, [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
            (VecCap (bs1 ++ f1) ∗ chRest) := by
          dsimp only [chRest, ChHead] at hk165 ⊢
          enc1_step_u64 bufPtr capS hvf (bs1 ++ f1), 0x10#8, f2, ch.currentEpoch, htot, hk165
        dsimp only [chRest, ChHead] at hk162; ir_steps
        enc1_step_i32 bufPtr capS hvf bs1, 0x08#8, f1, ch.direction, htot, hk162)

/-! ## 4. Stage 2A: `VersionNegotiationPB` Encoding (`B125..B156`) -/

/-- `B125..B156 -> B157`: encodes `vn : VersionNegotiationPB` (tag 1 = `0x0a`), joining `B157`. -/
private theorem b125_encode_vn_ok (vn : VersionNegotiationPB) (bufPtr : BitVec 64) (capS : Nat)
    (hcap : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (chainCap v1W0 sretPtr dropCap dropPtr x23 : BitVec 64) (R : SepProp)
    (hk : spqrIR 157, [.i64 chainCap, .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (VecCap (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn) ∗
       VersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full vn ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ R)) :
    spqrIR 125, [.i64 bufPtr, .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (VecCap [] ∗ VersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full vn ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ R) := by
  have hvn_msg_len := encodeMessage_length VersionNegotiationPB.encodeRaw 1#32 (by decide) vn
  have hvn_len := versionNegotiationPBEncodedLen_eq_proto vn
  have hvn_split := vn_encodedLen_split vn
  set lA := bytesFieldEncodedLen vn.authKey; set lD := i32VarintFieldEncodedLen vn.direction
  set lM := i32VarintFieldEncodedLen vn.minVersion
  set lP := match vn.chainParams with | none => 0 | some p => (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys
  have hcap_pos : 0 < capS := by omega
  enc1_open_vn_pb
  set vnRest := ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
      ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗ ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
        ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
      OptChainParamsPBOwn (ab 0 + 0x1278#64) .full vn.chainParams ∗ ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗
      ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗ ptsTo (ab 0 + 0x128c#64) .full padV ∗
      ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ R
  set pTag : BitVec 32 := match vn.chainParams with | none => 0#32 | some _ => 1#32
  have hk145 : spqrIR 145,
      [.i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 lM),
       .i64 (BitVec.ofNat 64 lP), .i64 (BitVec.ofNat 64 vn.authKey.length),
       .i64 (vn.direction.signExtend 64), .i64 (pTag.zeroExtend 64), .i64 (vn.minVersion.signExtend 64),
       .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (VecCap [0x0a#8] ∗ vnRest) := by
    ir_enter
    have hsum_bv : BitVec.ofNat 64 lD + BitVec.ofNat 64 lA + (BitVec.ofNat 64 lM + BitVec.ofNat 64 lP) =
        BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length := by
      dsimp only [VersionNegotiationPB.encodedLen] at hvn_len
      rw [hvn_len, hvn_split]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsum_bv]
    ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)
      (ab 0 + 0x590#64) bufPtr capS [0x0a#8])
    · set bs1 := [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)
      set g1 := encodeBytesField 1#32 vn.authKey; set g2 := encodeInt32Field 2#32 vn.direction
      set g3 := encodeInt32Field 3#32 vn.minVersion; set g4 := encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams
      have hgtot : bs1.length + (g1.length + g2.length + g3.length + g4.length) ≤ capS := by
        have hraw : (VersionNegotiationPB.encodeRaw vn).length = g1.length + g2.length + g3.length + g4.length := by
          simp only [VersionNegotiationPB.encodeRaw, g1, g2, g3, g4, List.length_append]
        simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap hvn_msg_len ⊢; omega
      have hk155 : spqrIR 155,
          [.i64 (pTag.zeroExtend 64), .i64 chainCap, .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
          (VecCap (bs1 ++ g1 ++ g2 ++ g3) ∗ vnRest) := by
        dsimp only [vnRest]
        enc1_step_opt_chain_params vn.chainParams, (ab 0 + 0x1278#64), (ab 0 + 0x127c#64), (ab 0 + 0x1280#64),
          4#32, (bs1 ++ g1 ++ g2 ++ g3), (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn), g4, hgtot,
          (rw [show pTag = 0#32 by simp [pTag, hp]]; ir_enter),
          skip,
          (rw [show pTag = 1#32 by simp [pTag, hp]]),
          (have hk1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
           simp only [bs1, g1, g2, g3, encodeMessage, hk1, VersionNegotiationPB.encodeRaw, hp,
             encodeOptMessage, List.append_nil, List.append_assoc]),
          (have hk1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
           simp only [bs1, g1, g2, g3, encodeMessage, hk1, VersionNegotiationPB.encodeRaw, hp,
             encodeOptMessage, List.append_assoc]),
          hpackV, hk
      have hk152 : spqrIR 152,
          [.i64 (vn.minVersion.signExtend 64), .i64 (pTag.zeroExtend 64), .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
          (VecCap (bs1 ++ g1 ++ g2) ∗ vnRest) := by
        dsimp only [vnRest] at hk155 ⊢; ir_enter; ir_steps
        enc1_step_i32 bufPtr capS hvf (bs1 ++ g1 ++ g2), 0x18#8, g3, vn.minVersion, hgtot, hk155
      have hk149 : spqrIR 149,
          [.i64 (vn.direction.signExtend 64), .i64 (vn.minVersion.signExtend 64), .i64 (pTag.zeroExtend 64),
           .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
          (VecCap (bs1 ++ g1) ∗ vnRest) := by
        dsimp only [vnRest] at hk152 ⊢; ir_enter
        enc1_step_i32 bufPtr capS hvf (bs1 ++ g1), 0x10#8, g2, vn.direction, hgtot, hk152
      ir_steps; ir_branch_bv hbz
      · have hg1 : g1 = [] := encodeBytesField_eq_nil_of_zero (by omega) hbz
        rw [hg1, List.append_nil] at hk149; exact VDec.IR.IRReaches.conseq (by sep_perm) hk149
      · dsimp only [vnRest] at hk149 ⊢
        enc1_step_bytes_body bufPtr capS hvf bs1, 0x0a#8, g1, vn.authKey, hgtot, capA, hbz,
          (rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 pTag) = pTag by bv_omega]; ir_alloca_reclaim (ab 0 + 4#64), 4), hk149
    · exact ⟨BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length, ab 0 + 0x590#64, bufPtr, capS, [0x0a#8], rfl⟩
    · exact ⟨rfl, rfl, by simp only [List.length_singleton, encodeVarint_length_eq]; omega⟩
  have hk136 : spqrIR 136,
      [.i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 lM),
       .i64 (BitVec.ofNat 64 vn.authKey.length), .i64 (vn.direction.signExtend 64),
       .i64 (vn.minVersion.signExtend 64), .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (VecCap [0x0a#8] ∗ vnRest) := by
    dsimp only [vnRest] at hk145 ⊢
    enc1_vn_chainParams_len 141,
      [.i64 (p.maxOooKeys.zeroExtend 64), .i64 (BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen p.maxJump)),
       .i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 lM),
       .i64 (BitVec.ofNat 64 vn.authKey.length), .i64 (vn.direction.signExtend 64),
       .i64 (BitVec.zeroExtend 64 1#32), .i64 (vn.minVersion.signExtend 64),
       .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (VecCap [0x0a#8] ∗ ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
       ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗ ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
       (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
         ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
       ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗ ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗
       ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys ∗ ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗
       ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗ ptsTo (ab 0 + 0x128c#64) .full padV ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ R),
      hk145,
      (rw [show lP = 0 by simp [lP, hp], show pTag = 0#32 by simp [pTag, hp], hp] at hk145),
      (rw [show pTag = 1#32 by simp [pTag, hp], hp] at hk145)
  have hk133 : spqrIR 133,
      [.i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 vn.authKey.length),
       .i64 (vn.direction.signExtend 64), .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (VecCap [0x0a#8] ∗ vnRest) := by dsimp only [vnRest] at hk136 ⊢; enc1_step_i32_len hk136
  have hk130 : spqrIR 130,
      [.i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 vn.authKey.length),
       .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (VecCap [0x0a#8] ∗ vnRest) := by dsimp only [vnRest] at hk133 ⊢; enc1_step_i32_len hk133
  ir_sep_rw [spqrByteVecCapOwn_drop_pure capS [] hcap_pos]
  ir_sep_rw [uninit_split_at bufPtr 0 1 capS (by omega) hvf.2.2.2]
  ir_enter; ir_steps; ir_branch_bv hak0
  · ir_sep_rw [spqrByteVecCapOwn_close_byte [] 0x0a#8 hvf (by simp only [List.length_nil]; omega)]
    ir_enter
    rw [show BitVec.ofNat 64 lA = 0#64 by rw [← bytes_field_zero (bs := vn.authKey) (by omega) hak0]; exact of_decide_eq_true hak0] at hk130
    exact VDec.IR.IRReaches.conseq (by dsimp only [vnRest]; sep_perm) hk130
  · ir_sep_rw [spqrByteVecCapOwn_close_byte [] 0x0a#8 hvf (by simp only [List.length_nil]; omega)]
    ir_enter; rw [bytes_field_nonzero hak0]; exact VDec.IR.IRReaches.conseq (by dsimp only [vnRest]; sep_perm) hk130

/-! ## 5. Stage 1: Total Length (`B76..B118`), Allocation (`B119..B127`), & Top Entry Points -/

/-- `B110..B185`: computes `chain` + `v1` lengths, allocates `Vec<u8>` via `#3`/`#0` (or empty
path `B127`), encodes `versionNegotiation`, `chain`, and `v1`, and joins `B186`. -/
private theorem b110_len_alloc_encode_ok (dqJt : Dfrac)
    (st : PqRatchetState) (vnW0 chainCap : BitVec 64)
    (hvnW : (st.versionNegotiation = none → vnW0 = vecNoneNicheWord) ∧
            (∀ vn : VersionNegotiationPB, st.versionNegotiation = some vn → ∃ c : Nat, c < 2 ^ 63 ∧ vnW0 = BitVec.ofNat 64 c))
    (hchW : (st.chain = none → chainCap = vecNoneNicheWord) ∧
            (∀ ch : ChainPB, st.chain = some ch → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 c))
    (hfit : (encodeState st).length ≤ MAX_MALLOC_REQ)
    (pa sa : Nat) (hpa : mallocPhysCost (encodeState st).length ≤ pa) (hsa : mallocSlotsCost (encodeState st).length ≤ sa)
    (keyLen sretPtr dropCap dropPtr x23 : BitVec 64)
    (h590_bd : (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64) (R : SepProp) (hk : StateEncodeCont) :
    spqrIR 110, [.i64 chainCap, .i64 keyLen,
      .i64 (BitVec.ofNat 64 (optVersionNegotiationPBFieldEncodedLen st.versionNegotiation)),
      .i64 vnW0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (m.Heap pa sa ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
       ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 63 := by unfold MAX_MALLOC_REQ; decide
  have hsub := pqRatchetState_subbounds_of_lt (st := st) (B := MAX_MALLOC_REQ + 1) (by omega)
  have hsum_eq : optVersionNegotiationPBFieldEncodedLen st.versionNegotiation +
      optChainPBFieldEncodedLen st.chain + optPqRatchetInnerFieldEncodedLen st.inner =
      (encodeState st).length := (pqRatchetStateEncodedLen_eq_encodeState_length st).1
  set lVn := optVersionNegotiationPBFieldEncodedLen st.versionNegotiation
  set lCh := optChainPBFieldEncodedLen st.chain
  set lV1 := optPqRatchetInnerFieldEncodedLen st.inner
  set totalLen := (encodeState st).length
  let StPbCore := OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
      OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
      OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner
  let statePre := m.Heap pa sa ∗ StPbCore ∗ ptsToUninit (ab 0 + 0x10#64) 8 ∗
      ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗ ptsToUninit (ab 0 + 4#64) 4 ∗
      ptsToUninit (ab 0 + 0x590#64) 24 ∗
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R
  have hk122 : ∀ (v1W0 : BitVec 64), InnerWord0Pred st.inner v1W0 →
      spqrIR 122, [.i64 chainCap, .i64 (BitVec.ofNat 64 totalLen), .i64 vnW0, .i64 v1W0,
        .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23], statePre := by
    intro v1W0 hv1W; dsimp only [statePre, StPbCore]
    have hrun_after_vn : ∀ (bufPtr : BitVec 64) (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr totalLen),
        spqrIR 157, [.i64 chainCap, .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
          (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr totalLen
             (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation) ∗
           (if totalLen = 0 then emp else m.Block bufPtr totalLen) ∗
           m.Heap (pa - (if totalLen = 0 then 0 else mallocPhysCost totalLen))
                  (sa - (if totalLen = 0 then 0 else mallocSlotsCost totalLen)) ∗ StPbCore ∗
           ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗
           ptsToUninit (ab 0 + 4#64) 4 ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
      intro bufPtr hvf; dsimp only [StPbCore]
      have hlen_vn_eq := optVersionNegotiationPBFieldEncodedLen_eq_proto 1#32 st.versionNegotiation ⟨by decide, by decide⟩
      have hlen_ch_eq := optChainPBFieldEncodedLen_eq_proto 2#32 st.chain ⟨by decide, by decide⟩
      have hlen_v1_eq := optPqRatchetInnerFieldEncodedLen_eq_proto st.inner
      refine VDec.IR.IRReaches.conseq (by sep_perm)
        (b157_encode_chain_ok pl m F K B abortPre callocStack ab retQ st.chain chainCap hchW
          bufPtr totalLen (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation)
          (by omega) hvf v1W0 sretPtr dropCap dropPtr x23 _ ?_)
      refine VDec.IR.IRReaches.conseq (by sep_perm)
        (b183_encode_v1_ok pl m F K B abortPre callocStack ab retQ dqJt st.inner v1W0 hv1W bufPtr totalLen
          (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++
           encodeOptMessage ChainPB.encodeRaw 2#32 st.chain)
          (by simp only [List.length_append]
              have h1 := hsum_eq; dsimp only [lVn, lCh, lV1] at h1
              rw [← hlen_vn_eq, ← hlen_ch_eq, ← hlen_v1_eq] at h1; exact Nat.le_of_eq h1)
          hvf sretPtr dropCap dropPtr chainCap x23 _ ?_)
      have hst_eq : encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++
          encodeOptMessage ChainPB.encodeRaw 2#32 st.chain ++
          (match st.inner with | none => [] | some i => PqRatchetState.Inner.encode i) = encodeState st := by
        simp only [encodeState, PqRatchetState.encode, PqRatchetState.encodeRaw, List.append_assoc]; rfl
      rw [hst_eq]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hk bufPtr totalLen ⟨rfl, hvf⟩)
    ir_alloca_split (ab 0 + 0x590#64), [8, 8, 8]
    have h598 : ab 0 + 0x590#64 + 8#64 = ab 0 + 0x598#64 := by bv_omega
    have h5a0 : ab 0 + 0x590#64 + 16#64 = ab 0 + 0x5a0#64 := by bv_omega
    ir_enter; ir_steps; ir_branch_bv htot0
    · have ht0 : totalLen = 0 := by
        have : (BitVec.ofNat 64 totalLen).toNat = 0 := by rw [of_decide_eq_true htot0]; rfl
        rw [BitVec.toNat_ofNat] at this; omega
      have hvn_none : st.versionNegotiation = none := by
        cases h : st.versionNegotiation with
        | none => rfl
        | some vn =>
          exfalso; have hv := varintLen_ge_one (BitVec.ofNat 64 (versionNegotiationPBEncodedLen vn))
          have h1 := hsum_eq; dsimp only [lVn, optVersionNegotiationPBFieldEncodedLen, optMsgFieldLen] at h1
          rw [h] at h1; dsimp only at h1; omega
      ir_enter; ir_steps; rw [hvnW.1 hvn_none]; ir_branch_bv hvnbr
      · have hvf0 : VecCapFacts (ab 0 + 0x590#64) 1#64 totalLen := ⟨h590_bd, by omega, by decide, by rw [ht0]; decide⟩
        have hcap0 : (ptsToU64 (ab 0 + 0x590#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0x598#64) .full (BitVec.zeroExtend 64 1#32) ∗
            ptsToU64 (ab 0 + 0x5a0#64) .full 0#64) ⊢ SpqrByteVecCapOwn (ab 0 + 0x590#64) 1#64 totalLen [] := by
          rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl, ht0]
          have h1 := vecHdr_alloc_to_capOwn (ab 0 + 0x590#64) 1#64 0 (by simpa [ht0] using hvf0)
          rw [h598, h5a0] at h1
          sep_rw [show emp ⊢ ptsToUninit 1#64 0 by rw [AtomSep.ptsToUninit_zero]; exact Entails.rfl]
          exact Entails.trans (by sep_perm) h1
        ir_sep_rw [hcap0]
        have hrun0 := hrun_after_vn 1#64 hvf0; dsimp only [StPbCore] at hrun0
        simp only [hvn_none, encodeOptMessage, ht0, ite_true, Nat.sub_zero] at hrun0
        rw [hvn_none, ht0]; exact VDec.IR.IRReaches.conseq (by sep_perm) hrun0
      · exfalso; simp [vecNoneNicheWord] at hvnbr
    · have ht_pos : 0 < totalLen := by
        cases Nat.eq_zero_or_pos totalLen with | inl h => rw [h] at htot0; simp at htot0 | inr h => exact h
      have ht_nz : totalLen ≠ 0 := by omega
      ir_enter; ir_call rustNoAllocShimSpec
      · ir_steps; ir_call (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
        · ir_pure_left halloc; obtain ⟨hbuf_nz, _, _, hbuf_bd⟩ := halloc
          have htot_toNat : (BitVec.ofNat 64 totalLen).toNat = totalLen := by rw [BitVec.toNat_ofNat]; omega
          rw [htot_toNat] at hbuf_bd ⊢; ir_steps; ir_branch_bv hnull
          · exfalso; exact hbuf_nz (of_decide_eq_true hnull)
          · ir_enter; ir_steps
            have hvfA : VecCapFacts (ab 0 + 0x590#64) r0 totalLen := ⟨h590_bd, by omega, hbuf_nz, hbuf_bd⟩
            have hcapA : (ptsToU64 (ab 0 + 0x590#64) .full (BitVec.ofNat 64 totalLen) ∗
                ptsToU64 (ab 0 + 0x598#64) .full r0 ∗ ptsToU64 (ab 0 + 0x5a0#64) .full 0#64 ∗
                ptsToUninit r0 totalLen) ⊢ SpqrByteVecCapOwn (ab 0 + 0x590#64) r0 totalLen [] := by
              have h1 := vecHdr_alloc_to_capOwn (ab 0 + 0x590#64) r0 totalLen hvfA
              rw [h598, h5a0] at h1; exact Entails.trans (by sep_perm) h1
            have hrunA := hrun_after_vn r0 hvfA; dsimp only [StPbCore] at hrunA
            simp only [ht_nz, ite_false] at hrunA
            cases hvn : st.versionNegotiation with
            | none =>
              rw [hvnW.1 hvn]; ir_branch_bv hvnbr
              · ir_sep_rw [hcapA]; rw [hvn] at hrunA; simp only [encodeOptMessage] at hrunA
                exact VDec.IR.IRReaches.conseq (by sep_perm) hrunA
              · exfalso; simp [vecNoneNicheWord] at hvnbr
            | some vn =>
              obtain ⟨cvn, hcvn, hvnw⟩ := hvnW.2 vn hvn; rw [hvnw]; ir_branch_bv hvnbr
              · exfalso; exact cmn_one_ofNat_false hcvn hvnbr
              · ir_sep_rw [hcapA]; rw [hvn] at hrunA
                dsimp only [OptVersionNegotiationPBOwn, encodeOptMessage] at hrunA ⊢
                have hvn_fit : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length ≤ totalLen := by
                  have := optVersionNegotiationPBFieldEncodedLen_eq_proto 1#32 (some vn) ⟨by decide, by decide⟩
                  dsimp only [encodeOptMessage] at this
                  have : lVn = optVersionNegotiationPBFieldEncodedLen (some vn) := by simp [lVn, hvn]
                  omega
                exact VDec.IR.IRReaches.conseq (by sep_perm)
                  (b125_encode_vn_ok pl m F K B abortPre callocStack ab retQ vn r0 totalLen hvn_fit hvfA
                    chainCap v1W0 sretPtr dropCap dropPtr x23 _ (VDec.IR.IRReaches.conseq (by sep_perm) hrunA))
        · exact ⟨pa, sa, rfl⟩
        · have htot_toNat : (BitVec.ofNat 64 totalLen).toNat = totalLen := by rw [BitVec.toNat_ofNat]; omega
          have hz1 : (BitVec.zeroExtend 64 1#32).toNat = 1 := rfl
          exact ⟨by rw [htot_toNat]; exact ht_pos, by rw [htot_toNat]; exact hfit, by rw [hz1]; omega,
            by rw [hz1, htot_toNat]; exact ht_pos, by rw [htot_toNat]; exact hpa, by rw [htot_toNat]; exact hsa⟩
      · rfl
  have hk115 : spqrIR 115,
      [.i64 (BitVec.ofNat 64 (lVn + lCh)), .i64 chainCap, .i64 vnW0,
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23], statePre := by
    dsimp only [statePre, StPbCore]
    ir_sep_rw [optPqRatchetInner_peek_word0 m.Block (ab 0 + 0x12e0#64) st.inner]
    ir_exists v1W0; ir_exists restV1; ir_pure_left hv1W; ir_pure_left hbackV1
    have hk118 : spqrIR 118,
        [.i64 (BitVec.ofNat 64 lV1), .i64 (BitVec.ofNat 64 (lVn + lCh)), .i64 chainCap, .i64 vnW0, .i64 v1W0,
         .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23], statePre := by
      dsimp only [statePre, StPbCore]; ir_enter; ir_branch_bv hcs
      · exfalso; exact adds_ofNat_hs_false (by omega) hcs
      · ir_enter; rw [ofNat_add_comm_eq, hsum_eq]; ir_branch_bv hbit
        · exact VDec.IR.IRReaches.conseq (by dsimp only [statePre, StPbCore]; sep_perm) (hk122 v1W0 hv1W)
        · exfalso
          have hb63 : (BitVec.ofNat 64 totalLen).getLsbD 63 = false := by
            rw [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
          rw [hb63] at hbit; simp at hbit
    ir_enter; ir_steps; ir_branch_bv hne3
    · cases hinn : st.inner with
      | none => exfalso; rw [hv1W.1 hinn] at hne3; simp [nicheMinus3Word] at hne3
      | some i =>
        cases i with
        | v1 pb =>
          ir_sep_rw [hbackV1]; dsimp only [statePre, StPbCore] at hk118 ⊢; rw [hinn] at hk118 ⊢
          dsimp only [OptPqRatchetInnerPBOwn] at hk118 ⊢
          have hpb_fit : V1State.encodedLen pb < 2 ^ 63 := by have := (hsub.2.2.2 pb hinn).2; omega
          have hlV1_eq : lV1 = 1 + varintLen (BitVec.ofNat 64 (V1State.encodedLen pb)) + V1State.encodedLen pb := by
            simp [lV1, hinn, optPqRatchetInnerFieldEncodedLen, optMsgFieldLen]
          ir_enter
          ir_call (prostEncodedLenSpec (ab 0 + 0x12e0#64) (V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full pb)
            (V1State.encodedLen pb) 80)
          · ir_pure_left hr0; subst hr0; ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hls
            · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hls
              have := varintLen_le_ten (BitVec.ofNat 64 (V1State.encodedLen pb)); simp [BitVec.toNat_ofNat] at hls; omega
            · rw [← hlV1_eq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk118
          · exact ⟨ab 0 + 0x12e0#64, .full, pb, rfl⟩
    · cases hinn : st.inner with
      | some i =>
        cases i with
        | v1 pb => exfalso; exact (hv1W.2 pb hinn).1 (of_decide_eq_true (by cases h : (v1W0 + 3#64 == 0#64) <;> simp_all))
      | none =>
        ir_sep_rw [hbackV1]; ir_enter
        rw [show lV1 = 0 by simp [lV1, hinn, optPqRatchetInnerFieldEncodedLen]] at hk118
        exact VDec.IR.IRReaches.conseq (by dsimp only [statePre, StPbCore]; sep_perm) hk118
  have hk114 : spqrIR 114,
      [.i64 (BitVec.ofNat 64 lCh), .i64 (BitVec.ofNat 64 lVn), .i64 chainCap, .i64 vnW0,
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23], statePre := by
    dsimp only [statePre, StPbCore]; ir_enter; ir_branch_bv hcs
    · exfalso; exact adds_ofNat_hs_false (by omega) hcs
    · rw [ofNat_add_comm_eq]; exact VDec.IR.IRReaches.conseq (by dsimp only [statePre, StPbCore]; sep_perm) hk115
  cases hch : st.chain with
  | none =>
    rw [hchW.1 hch] at hk114 ⊢; dsimp only [statePre, StPbCore] at hk114 ⊢; rw [hch] at hk114
    ir_enter; ir_steps; ir_branch_bv hbr
    · ir_enter; rw [show lCh = 0 by simp [lCh, hch, optChainPBFieldEncodedLen]] at hk114
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk114
    · exfalso; simp [vecNoneNicheWord] at hbr
  | some ch =>
    obtain ⟨cCh, hcCh, hcw⟩ := hchW.2 ch hch; rw [hcw] at hk114 ⊢; ir_enter; ir_steps; ir_branch_bv hbr
    · exfalso; exact cmn_one_ofNat_false (by omega) hbr
    · dsimp only [statePre, StPbCore] at hk114 ⊢; rw [hch] at hk114; dsimp only [OptChainPBOwn] at hk114 ⊢
      have hch_fit : ChainPB.encodedLen ch < 2 ^ 63 := by have := (hsub.2.2.1 ch hch).2; omega
      have hlC_eq : lCh = 1 + varintLen (BitVec.ofNat 64 (ChainPB.encodedLen ch)) + ChainPB.encodedLen ch := by
        simp [lCh, hch, optChainPBFieldEncodedLen, optMsgFieldLen, (chainPB_encodedLen_eq_encode_length ch).1,
          (chainPB_encodedLen_eq_encode_length ch).2.1]
      ir_enter
      ir_call (prostEncodedLenSpec (ab 0 + 0x1290#64) (ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch)
        (ChainPB.encodedLen ch) 96)
      · ir_pure_left hr0; subst hr0; ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
        · rw [← hlC_eq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk114
        · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
          have := varintLen_le_ten (BitVec.ofNat 64 (ChainPB.encodedLen ch)); simp [BitVec.toNat_ofNat] at hhi; omega
      · exact ⟨ab 0 + 0x1290#64, .full, ch, rfl⟩

/-- `B80 -> B110..B185`: top-level `PqRatchetState` encoding when `st.versionNegotiation = none`. -/
theorem b80_encode_state_ok (dqJt : Dfrac)
    (st : PqRatchetState) (hvn_none : st.versionNegotiation = none) (chainCap : BitVec 64)
    (hchW : (st.chain = none → chainCap = vecNoneNicheWord) ∧
            (∀ ch : ChainPB, st.chain = some ch → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 c))
    (hfit : (encodeState st).length ≤ MAX_MALLOC_REQ)
    (pa sa : Nat) (hpa : mallocPhysCost (encodeState st).length ≤ pa) (hsa : mallocSlotsCost (encodeState st).length ≤ sa)
    (keyLen sretPtr dropCap dropPtr x23 : BitVec 64)
    (h590_bd : (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64) (R : SepProp) (hk : StateEncodeCont) :
    spqrIR 80, [.i64 chainCap, .i64 keyLen, .i64 vecNoneNicheWord, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (m.Heap pa sa ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
       ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
  ir_enter
  have h110 := b110_len_alloc_encode_ok pl m F K B abortPre callocStack ab retQ dqJt st
    vecNoneNicheWord chainCap ⟨fun _ => rfl, fun _ h => by rw [hvn_none] at h; cases h⟩
    hchW hfit pa sa hpa hsa keyLen sretPtr dropCap dropPtr x23 h590_bd R hk
  rw [show optVersionNegotiationPBFieldEncodedLen st.versionNegotiation = 0 by
    simp [hvn_none, optVersionNegotiationPBFieldEncodedLen]] at h110
  exact VDec.IR.IRReaches.conseq (by sep_perm) h110

/-- `B76..B109 -> B110..B185`: top-level `PqRatchetState` encoding when `st.versionNegotiation = some vn`. -/
theorem b76_encode_state_ok (dqJt : Dfrac)
    (st : PqRatchetState) (vn : VersionNegotiationPB) (hvn_some : st.versionNegotiation = some vn)
    (vnCap : Nat) (hvnCap : vnCap < 2 ^ 63) (chainCap : BitVec 64)
    (hchW : (st.chain = none → chainCap = vecNoneNicheWord) ∧
            (∀ ch : ChainPB, st.chain = some ch → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 c))
    (hfit : (encodeState st).length ≤ MAX_MALLOC_REQ)
    (pa sa : Nat) (hpa : mallocPhysCost (encodeState st).length ≤ pa) (hsa : mallocSlotsCost (encodeState st).length ≤ sa)
    (keyLen sretPtr dropCap dropPtr x23 : BitVec 64)
    (h590_bd : (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64) (R : SepProp) (hk : StateEncodeCont) :
    spqrIR 76, [.i64 chainCap, .i64 keyLen, .i64 (BitVec.ofNat 64 vnCap), .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (m.Heap pa sa ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
       ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
  have hvn_split := vn_encodedLen_split vn
  set lA := bytesFieldEncodedLen vn.authKey; set lD := i32VarintFieldEncodedLen vn.direction
  set lM := i32VarintFieldEncodedLen vn.minVersion
  set lP := match vn.chainParams with | none => 0 | some p => (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys
  have h110 := b110_len_alloc_encode_ok pl m F K B abortPre callocStack ab retQ dqJt st
    (BitVec.ofNat 64 vnCap) chainCap
    ⟨(fun h => by rw [hvn_some] at h; cases h), fun _ _ => ⟨vnCap, hvnCap, rfl⟩⟩
    hchW hfit pa sa hpa hsa keyLen sretPtr dropCap dropPtr x23 h590_bd R hk
  rw [hvn_some] at h110 ⊢; dsimp only [OptVersionNegotiationPBOwn]; enc1_open_vn_pb
  set vnFrame := m.Heap pa sa ∗ ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
      ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗ ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
        ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
      OptChainParamsPBOwn (ab 0 + 0x1278#64) .full vn.chainParams ∗ ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗
      ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗ ptsTo (ab 0 + 0x128c#64) .full padV ∗
      OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
      OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
      ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
      ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R
  have hk109 : spqrIR 109,
      [.i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 lM),
       .i64 (BitVec.ofNat 64 lP), .i64 chainCap, .i64 keyLen, .i64 (BitVec.ofNat 64 vnCap),
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23], vnFrame := by
    dsimp only [vnFrame]; ir_enter
    have hsum_bv : BitVec.ofNat 64 lD + BitVec.ofNat 64 lA + (BitVec.ofNat 64 lM + BitVec.ofNat 64 lP) =
        BitVec.ofNat 64 (versionNegotiationPBEncodedLen vn) := by
      rw [hvn_split]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsum_bv, hw_clz_wrap_eq]
    dsimp only [optVersionNegotiationPBFieldEncodedLen, optMsgFieldLen, OptVersionNegotiationPBOwn] at h110
    ir_sep_rw [hpackV]; exact VDec.IR.IRReaches.conseq (by sep_perm) h110
  have hk85 : spqrIR 85,
      [.i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 lM),
       .i64 chainCap, .i64 keyLen, .i64 (BitVec.ofNat 64 vnCap),
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23], vnFrame := by
    dsimp only [vnFrame] at hk109 ⊢
    enc1_vn_chainParams_len 105,
      [.i64 (p.maxOooKeys.zeroExtend 64), .i64 (BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen p.maxJump)),
       .i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 lM),
       .i64 chainCap, .i64 keyLen, .i64 (BitVec.ofNat 64 vnCap), .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
      (m.Heap pa sa ∗ ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
       ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗ ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
       (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
         ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
       ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗ ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗
       ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys ∗ ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗
       ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗ ptsTo (ab 0 + 0x128c#64) .full padV ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
       ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R),
      hk109,
      (rw [show lP = 0 by simp [lP, hp], hp] at hk109),
      (rw [hp] at hk109)
  have hk82 : spqrIR 82,
      [.i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 chainCap, .i64 keyLen, .i64 (BitVec.ofNat 64 vnCap),
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23], vnFrame := by dsimp only [vnFrame] at hk85 ⊢; enc1_step_i32_len hk85
  have hk78 : spqrIR 78,
      [.i64 (BitVec.ofNat 64 lA), .i64 chainCap, .i64 keyLen, .i64 (BitVec.ofNat 64 vnCap),
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23], vnFrame := by dsimp only [vnFrame] at hk82 ⊢; enc1_step_i32_len hk82
  ir_enter; ir_steps; ir_branch_bv hak0
  · rw [← bytes_field_zero (bs := vn.authKey) (by omega) hak0] at hk78
    exact VDec.IR.IRReaches.conseq (by dsimp only [vnFrame]; sep_perm) hk78
  · ir_enter; rw [bytes_field_nonzero hak0]; exact VDec.IR.IRReaches.conseq (by dsimp only [vnFrame]; sep_perm) hk78

end StateEncode1

end LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode1
