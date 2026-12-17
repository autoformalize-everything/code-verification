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
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.CliSpqrSendDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge

/-!
# VDec `spqr::send::<Coins>` `V1State` Inner Encoding & `B210` Dispatch (`Cli.SpqrSendVDecStateEncode2`)

Proves the `JT2` `.switch` at `B210` (`b210_encode_v1_inner_ok`) and all 11 `V1State.InnerState`
protobuf encoding arms (`B211..B214`, `B311..B502`), appending `V1State.InnerState.encode v`
into the pre-reserved `Vec<u8>` at `ab 0 + 0x590` and joining `B186`, in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left pure_sepConj_intro_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State
  pbToProtoPolyEncoder pbToProtoPolyDecoder
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeVarintAux encodeKey encodeUint64Field
  encodeBytesField encodeBytesUncond encodeMessage encodeOptMessage
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen varintLen_bounds protoEncodedLenVarint_eq_varintLen
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  nicheMinus2Word OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn
  V1StatePBOwn SpqrByteVecCapOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec uninit_split_at bv64_cap_ne_len
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (
  VecCapFacts prostEncodedLenSpec prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec
  spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (
  hw_clz_lsr6_eq_varintLen ofNat_add_comm_eq msg_wrap_eq
  cmn_one_ofNat_false adds_ofNat_hs_false
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  cliSpqrSendCallees cliSpqrSendCallees_symAddr_62 cc_xor_msb_false pack_spqrByteVecOwn
)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendIR)
open VDec.IR (AllocaId IRReaches Val)

/-! ## 1. Tag Word Predicate & Pure Proto / Peek Helpers -/

/-- Exact word0 tag value loaded from `ab 0 + 0x12e0` for each `V1State.InnerState` variant. -/
@[expose] def V1InnerWord0 (v : V1State.InnerState) (w : BitVec 64) : Prop :=
  match v with
  | .keysUnsampled _        => w = 0x8000000000000000#64
  | .keysSampled _          => w = 0x8000000000000001#64
  | .headerSent _           => w = 0x8000000000000002#64
  | .ct1Received _          => w = 0x8000000000000003#64
  | .ekSentCt1Received _    => w = 0x8000000000000004#64
  | .noHeaderReceived _     => w = 0x8000000000000005#64
  | .headerReceived _       => w = 0x8000000000000006#64
  | .ct1Sampled c           => match c.uc with
      | none => w = vecNoneNicheWord
      | some _ => ∃ cap : Nat, cap < 2 ^ 63 ∧ w = BitVec.ofNat 64 cap
  | .ekReceivedCt1Sampled _ => w = 0x8000000000000008#64
  | .ct1Acknowledged _      => w = 0x8000000000000009#64
  | .ct2Sampled _           => w = 0x800000000000000a#64

theorem encodeVarint_length_eq (v : BitVec 64) :
    (encodeVarint v).length = varintLen v :=
  protoEncodedLenVarint_eq_varintLen v

private theorem tag_ld_lt_128 {tag : BitVec 32} (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) :
    ((tag <<< 3) ||| 2#32).zeroExtend 64 < 0x80#64 := by
  have h1 : (tag <<< 3).toNat < 128 := by rw [BitVec.toNat_shiftLeft]; simp; omega
  have h2 : ((tag <<< 3) ||| 2#32).toNat < 128 := by
    rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (n := 7) h1 (by decide)
  rw [BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]; exact h2

theorem encodeMessage_length {M : Type} (enc : M → List (BitVec 8))
    (tag : BitVec 32) (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) (m : M) :
    (encodeMessage enc tag m).length =
      1 + varintLen (BitVec.ofNat 64 (enc m).length) + (enc m).length := by
  unfold encodeMessage
  have hk : (encodeKey tag .lengthDelimited).length = 1 := by
    unfold encodeKey encodeVarint encodeVarintAux WireType.toU32
    simp only [tag_ld_lt_128 ht, ↓reduceIte]; rfl
  simp only [List.length_append, hk, encodeVarint_length_eq]

theorem encodeBytesField_eq_of_ne_zero {tag : BitVec 32} {bs : List (BitVec 8)}
    (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) (hne : (BitVec.ofNat 64 bs.length == 0#64) = false) :
    encodeBytesField tag bs =
      [((tag <<< 3) ||| 2#32).truncate 8] ++ encodeVarint (BitVec.ofNat 64 bs.length) ++ bs := by
  have hne' : bs.isEmpty = false := by cases h : bs with | nil => simp [h] at hne | cons _ _ => rfl
  unfold encodeBytesField encodeBytesUncond encodeKey encodeVarint encodeVarintAux WireType.toU32
  simp only [hne', Bool.false_eq_true, ↓reduceIte, tag_ld_lt_128 ht]
  rw [show (((tag <<< 3) ||| 2#32).zeroExtend 64).truncate 8 = ((tag <<< 3) ||| 2#32).truncate 8 by bv_omega]

theorem encodeBytesField_eq_nil_of_zero {tag : BitVec 32} {bs : List (BitVec 8)}
    (hbl : bs.length < 2 ^ 63) (hz : (BitVec.ofNat 64 bs.length == 0#64) = true) :
    encodeBytesField tag bs = [] := by
  have h0 : bs.length = 0 := by
    have : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [of_decide_eq_true hz]; rfl
    rw [BitVec.toNat_ofNat] at this; omega
  cases bs with | nil => rfl | cons _ _ => simp at h0

private theorem encodeUint64Field_eq_nil_of_zero {ep : BitVec 64} (hz : (ep == 0#64) = true) :
    encodeUint64Field 1#32 ep = [] := by simp [encodeUint64Field, hz]

private theorem encodeUint64Field_eq_of_ne_zero {ep : BitVec 64} (hne : (ep == 0#64) = false) :
    encodeUint64Field 1#32 ep = [0x08#8] ++ encodeVarint ep := by
  simp only [encodeUint64Field, hne, Bool.false_eq_true, ↓reduceIte]; rfl

theorem hw_clz_wrap_eq (n : Nat) :
    BitVec.ofNat 64 n +
      ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 n) + n) := by
  rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq]

theorem spqrByteVecOwn_unfold (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs =
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full bs ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
           block bufPtr cap)) :=
  SpqrSendVDecBase.spqrByteVecOwn_unfold block ptr bs

theorem varintLen_ge_one (x : BitVec 64) : 1 ≤ varintLen x := (varintLen_bounds x).1
theorem varintLen_le_ten (x : BitVec 64) : varintLen x ≤ 10 := (varintLen_bounds x).2

private theorem isNone_ofNat_false {α : Type} {x : α} {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = (some x).isNone := by
  simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcap)

theorem sepExists_pure_intro {α : Type} (x : α) {P : α → Prop} {Q : α → SepProp}
    (hp : P x) : Q x ⊢ ∃ₛ y, ⌜P y⌝ ∗ Q y :=
  Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (sepExists_intro (fun y => ⌜P y⌝ ∗ Q y) x)

theorem optNiche_pack {ptr w : BitVec 64} {tail : List (BitVec 8)} {sz len : Nat}
    (ht : ptr.toNat + sz ≤ 2 ^ 64 ∧ tail.length = len) :
    (ptsToU64 ptr .full w ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      ∃ₛ t : List (BitVec 8), ⌜ptr.toNat + sz ≤ 2 ^ 64 ∧ t.length = len⌝ ∗
        ptsToU64 ptr .full w ∗ ptsTo (ptr + 8#64) .full t := by
  apply sepExists_pure_intro tail; exact ht

private theorem peek_intro {α : Type} {f : α → BitVec 64} {Pr : α → Prop}
    {ptr : BitVec 64} {Q : SepProp} (x : α) (rest : SepProp)
    (hx : Pr x) (hback : (ptsToU64 ptr .full (f x) ∗ rest) ⊢ Q) :
    (ptsToU64 ptr .full (f x) ∗ rest) ⊢
      ∃ₛ y : α, ∃ₛ r : SepProp, ⌜Pr y⌝ ∗ ptsToU64 ptr .full (f y) ∗ r ∗
        ⌜(ptsToU64 ptr .full (f y) ∗ r ⊢ Q)⌝ := by
  refine Entails.trans ?_ (sepExists_intro _ x)
  refine Entails.trans ?_ (sepExists_intro _ rest)
  exact pure_sepConj_intro_left hx (Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm))

private theorem peek_word_frame {α : Type} {f : α → BitVec 64} {Pr : α → Prop}
    {ptr : BitVec 64} {P Q tail : SepProp}
    (hpeek : P ⊢ ∃ₛ x : α, ∃ₛ r0 : SepProp,
      ⌜Pr x⌝ ∗ ptsToU64 ptr .full (f x) ∗ r0 ∗ ⌜(ptsToU64 ptr .full (f x) ∗ r0 ⊢ P)⌝)
    (hre : P ∗ tail ⊢ Q) :
    P ∗ tail ⊢ ∃ₛ x : α, ∃ₛ rest : SepProp,
      ⌜Pr x⌝ ∗ ptsToU64 ptr .full (f x) ∗ rest ∗ ⌜(ptsToU64 ptr .full (f x) ∗ rest ⊢ Q)⌝ := by
  refine Entails.trans (sepConj_mono_left _ hpeek) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro x
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro r0
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hx
  refine Entails.trans (by sep_perm : _ ⊢ ⌜ptsToU64 ptr .full (f x) ∗ r0 ⊢ P⌝ ∗ (ptsToU64 ptr .full (f x) ∗ (r0 ∗ tail))) ?_
  apply pure_sepConj_elim_left; intro hback0
  exact peek_intro x (r0 ∗ tail) hx
    (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hback0) hre))

/-- Frame a leading-word capacity peek across an outer struct predicate `Q`. -/
theorem peek_cap_frame {ptr : BitVec 64} {P Q tail : SepProp}
    (hpeek : P ⊢ ∃ₛ cap : Nat, ∃ₛ r0 : SepProp,
      ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ∗
      ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ⊢ P)⌝)
    (hre : P ∗ tail ⊢ Q) :
    P ∗ tail ⊢ ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
      ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
      ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ Q)⌝ :=
  peek_word_frame (f := BitVec.ofNat 64) (Pr := (· < 2 ^ 63)) hpeek hre

theorem byteVec_peek_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ SpqrByteVecOwn block ptr .full bs)⌝ := by
  conv_lhs => rw [spqrByteVecOwn_unfold]
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun hc => ?_
  exact peek_intro cap _ hc.2.2.1 (by
    rw [spqrByteVecOwn_unfold]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left hc Entails.rfl)

private theorem nestedByteVec_peek_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (vecs : List (List (BitVec 8))) :
    SpqrSendDefs.SpqrNestedByteVecOwn block ptr .full vecs ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ SpqrSendDefs.SpqrNestedByteVecOwn block ptr .full vecs)⌝ := by
  conv_lhs => unfold SpqrSendDefs.SpqrNestedByteVecOwn
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun hc => ?_
  exact peek_intro cap _ (by omega) (by
    unfold SpqrSendDefs.SpqrNestedByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left hc Entails.rfl)

private theorem optAuth_word0_ne_minus1 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (a : ProtoAuthenticator) :
    ProtoAuthenticatorOwn block ptr .full a ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ ProtoAuthenticatorOwn block ptr .full a)⌝ := by
  conv_lhs => unfold ProtoAuthenticatorOwn
  exact pure_sepConj_elim_left fun hbd =>
    peek_cap_frame (byteVec_peek_cap block ptr a.rootKey)
      (by unfold ProtoAuthenticatorOwn; exact pure_sepConj_intro_left hbd Entails.rfl)

local macro "def_poly_peek_cap" nm:ident "," ty:term "," own:ident "," protoOwn:ident "," conv:ident : command =>
  `(private theorem $nm (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : $ty) :
      $own block ptr .full pb ⊢
        ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
          ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
          ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ $own block ptr .full pb)⌝ := by
    conv_lhs => unfold $own $protoOwn
    exact sepExists_elim fun pad => pure_sepConj_elim_left fun hbd =>
      peek_cap_frame (nestedByteVec_peek_cap block ptr ($conv pb).pts)
        (by unfold $own $protoOwn; apply sepExists_pure_intro pad; exact hbd))

def_poly_peek_cap polyEnc_peek_cap, PolynomialEncoder, PolynomialEncoderPBOwn, SpqrSendDefs.ProtoPolyEncoderOwn, pbToProtoPolyEncoder
def_poly_peek_cap polyDec_peek_cap, PolynomialDecoder, PolynomialDecoderPBOwn, SpqrSendDefs.ProtoPolyDecoderOwn, pbToProtoPolyDecoder

private theorem optAuth_peek_word0 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn block ptr .full opt ⊢
      ∃ₛ w : BitVec 64, ∃ₛ rest : SepProp,
        ⌜w + 2#64 ≠ 0#64 ∧ (opt = none → w = vecNoneNicheWord) ∧
          (opt.isSome → ∃ c : Nat, c < 2 ^ 63 ∧ w = BitVec.ofNat 64 c)⌝ ∗
        ptsToU64 ptr .full w ∗ rest ∗
        ⌜(ptsToU64 ptr .full w ∗ rest ⊢ OptProtoAuthenticatorOwn block ptr .full opt)⌝ := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn]
    exact sepExists_elim fun tail => pure_sepConj_elim_left fun ht =>
      peek_intro (f := id) vecNoneNicheWord _ ⟨by decide, fun _ => rfl, by simp⟩ (optNiche_pack ht)
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn]
    refine Entails.trans (optAuth_word0_ne_minus1 block ptr a) ?_
    refine sepExists_elim fun cap => sepExists_elim fun rest => pure_sepConj_elim_left fun hcap => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ ProtoAuthenticatorOwn block ptr .full a⌝ ∗
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest)) ?_
    refine pure_sepConj_elim_left fun hback => ?_
    refine peek_intro (f := id) (BitVec.ofNat 64 cap) rest ?_ hback
    exact ⟨by bv_omega, by simp, fun _ => ⟨cap, hcap, rfl⟩⟩

local macro "def_uc_peek_cap" nm:ident "," ty:term "," own:ident "," fld:ident : command =>
  `(private theorem $nm (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (u : $ty) :
      $own block ptr .full u ⊢
        ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
          ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
          ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ $own block ptr .full u)⌝ := by
    conv_lhs => unfold $own
    exact pure_sepConj_elim_left fun hbd =>
      peek_cap_frame (byteVec_peek_cap block ptr u.$fld) (pure_sepConj_intro_left hbd Entails.rfl))

local macro "def_uc_peek_w0" nm:ident "," ty:term "," own:ident : command =>
  `(private theorem $nm (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (u : $ty) :
      $own block ptr .full u ⊢
        ∃ₛ w : BitVec 64, ∃ₛ rest : SepProp,
          ⌜w + 2#64 ≠ 0#64 ∧ (u.auth = none → w = vecNoneNicheWord) ∧
            (u.auth.isSome → ∃ c : Nat, c < 2 ^ 63 ∧ w = BitVec.ofNat 64 c)⌝ ∗
          ptsToU64 ptr .full w ∗ rest ∗
          ⌜(ptsToU64 ptr .full w ∗ rest ⊢ $own block ptr .full u)⌝ := by
    conv_lhs => unfold $own
    exact pure_sepConj_elim_left fun hbd =>
      peek_word_frame (f := id) (optAuth_peek_word0 block ptr u.auth) (pure_sepConj_intro_left hbd Entails.rfl))

def_uc_peek_cap uc_ekSent_peek_cap, V1State.Unchunked.EkSent, UnchunkedEkSentPBOwn, dk
def_uc_peek_cap uc_ekSentCt1Recv_peek_cap, V1State.Unchunked.EkSentCt1Received, UnchunkedEkSentCt1ReceivedPBOwn, dk
def_uc_peek_cap uc_ct1Sent_peek_cap, V1State.Unchunked.Ct1Sent, UnchunkedCt1SentPBOwn, hdr
def_uc_peek_cap uc_hdrRecv_peek_cap, V1State.Unchunked.HeaderReceived, UnchunkedHeaderReceivedPBOwn, hdr
def_uc_peek_cap uc_hdrSent_peek_cap, V1State.Unchunked.HeaderSent, UnchunkedHeaderSentPBOwn, ek
def_uc_peek_cap uc_ct1SentEkRecv_peek_cap, V1State.Unchunked.Ct1SentEkReceived, UnchunkedCt1SentEkReceivedPBOwn, es
def_uc_peek_w0 uc_keysUnsampled_peek_w0, V1State.Unchunked.KeysUnsampled, UnchunkedKeysUnsampledPBOwn
def_uc_peek_w0 uc_noHdrRecv_peek_w0, V1State.Unchunked.NoHeaderReceived, UnchunkedNoHeaderReceivedPBOwn
def_uc_peek_w0 uc_ct2Sent_peek_w0, V1State.Unchunked.Ct2Sent, UnchunkedCt2SentPBOwn

/-! ## 2. Shared Tail Blocks (`B431`, `B478`, `B502`) & Reusable Encoding Macros -/

section StateEncode2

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
local macro "Enc186" body:term : term =>
  `(spqrIR 186, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23], $body)

set_option hygiene false in
local macro "def_poly_tail_dyn" nm:ident "," bid:term "," tag:term : command =>
  `(private theorem $nm (msgPtr bufPtr : BitVec 64) (capS : Nat)
      (pb : PolynomialDecoder) (bs : List (BitVec 8))
      (hle : bs.length + (encodeMessage PolynomialDecoder.encodeRaw $tag pb).length ≤ capS)
      (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
      (hk : Enc186 (PolynomialDecoderPBOwn m.Block msgPtr .full pb ∗
        VecCap (bs ++ encodeMessage PolynomialDecoder.encodeRaw $tag pb) ∗ R)) :
      spqrIR $bid, [.i64 msgPtr, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
        (PolynomialDecoderPBOwn m.Block msgPtr .full pb ∗ VecCap bs ∗ R) := by
    ir_enter
    ir_call (prostMsgEncodeDynTagCapSpec $tag msgPtr (ab 0 + 0x590#64) bufPtr
      (PolynomialDecoderPBOwn m.Block msgPtr .full pb)
      (encodeMessage PolynomialDecoder.encodeRaw $tag pb) capS bs 176)
    · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · exact Or.inl ⟨$tag, msgPtr, ab 0 + 0x590#64, bufPtr, .full, pb, capS, bs, rfl⟩
    · exact ⟨by decide, rfl, rfl, by decide, by decide, hle⟩)

def_poly_tail_dyn b431_enc_polydec_tag3, 431, 3#32
def_poly_tail_dyn b478_enc_polydec_tag2, 478, 2#32

private theorem b502_enc_polyenc_tag2 (msgPtr bufPtr : BitVec 64) (capS : Nat)
    (pb : PolynomialEncoder) (bs : List (BitVec 8))
    (hle : bs.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb).length ≤ capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : Enc186 (PolynomialEncoderPBOwn m.Block msgPtr .full pb ∗
      VecCap (bs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) ∗ R)) :
    spqrIR 502, [.i64 msgPtr, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
      (PolynomialEncoderPBOwn m.Block msgPtr .full pb ∗ VecCap bs ∗ R) := by
  ir_enter
  ir_call (prostMsgEncodeFixedTagCapSpec msgPtr (ab 0 + 0x590#64) bufPtr
    (PolynomialEncoderPBOwn m.Block msgPtr .full pb)
    (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) capS bs 176)
  · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
  · exact Or.inl ⟨msgPtr, ab 0 + 0x590#64, bufPtr, .full, pb, capS, bs, rfl⟩

/-- Step a `cap == len` guard block into its non-reserve successor and open `VecCap` with 1 uninit byte. -/
local macro "enc_open_push" bufPtr:ident capS:ident hvf:ident curBs:term : tactic =>
  `(tactic| (
    ir_sep_rw [spqrByteVecCapOwn_drop_pure $capS $curBs
      (by (try simp only [List.length_append, List.length_singleton]); omega)]
    ir_sep_rw [uninit_split_at $bufPtr (List.length $curBs) 1 $capS
      (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.2.2]
    (try ir_enter); ir_steps; ir_branch_bv hcap_eq
    · exfalso; exact bv64_cap_ne_len
        (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.1 hcap_eq))

-- Shared `none`/`some` cap-peek + branch for `Option` fields with `vecNoneNicheWord` niche.
set_option hygiene false in
local macro "enc_opt_cap_peek" opt:term "," optOwn:term "," peekLem:term "," slot:term ","
    hopt:ident "," noneTac:tactic "," someVar:ident "," someCap:ident "," someTac:tactic : tactic =>
  `(tactic| (
    cases $hopt:ident : $opt:term with
    | none =>
      dsimp only [$optOwn:term]
      ir_exists tailP; ir_pure_left htailP
      (try ir_enter); ir_steps; ir_branch_bv hbrP
      · have hreP : (ptsToU64 $slot .full vecNoneNicheWord ∗ ptsTo ($slot + 8#64) .full tailP) ⊢
            $optOwn m.Block $slot .full none := optNiche_pack htailP
        ir_sep_rw [hreP]; ($noneTac:tactic)
      · exfalso; simp [vecNoneNicheWord] at hbrP
    | some $someVar:ident =>
      dsimp only [$optOwn:term]
      ir_sep_rw [$peekLem m.Block $slot $someVar]
      ir_exists $someCap:ident; ir_exists restP; ir_pure_left hcapP; ir_pure_left hbackP
      (try ir_enter); ir_steps; ir_branch_bv hbrP
      · exfalso; exact cmn_one_ofNat_false hcapP hbrP
      · ir_sep_rw [hbackP]; ($someTac:tactic)))

-- Shared `prostEncodedLenSpec` + `hw_clz_wrap_eq` + overflow-elimination step.
set_option hygiene false in
local macro "enc_opt_len_call" slot:term "," innerOwn:term "," val:term "," encLen:term ","
    wit:term "," okTac:tactic : tactic =>
  `(tactic| (
    ir_enter
    ir_call (prostEncodedLenSpec $slot ($innerOwn m.Block $slot .full $val) ($encLen $val) 16)
    · ir_pure_left hr0; subst hr0; ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
      all_goals first
        | (exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
           have := varintLen_le_ten (BitVec.ofNat 64 ($encLen $val))
           simp [BitVec.toNat_ofNat] at hhi; omega)
        | ($okTac:tactic)
    · exact $wit
    · exact ⟨rfl, by omega⟩))

/-- Step an optional `u64` epoch field (`B_check -> B_push -> B_varint -> B_next`). -/
local macro "enc_step_epoch" bufPtr:ident capS:ident hvf:ident curBs:term "," ep:term "," hkNext:ident : tactic =>
  `(tactic| (
    ir_branch_bv hep0
    · have hk' := $hkNext
      rw [encodeUint64Field_eq_nil_of_zero hep0, List.append_nil] at hk'
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
    · have hk' := $hkNext
      rw [encodeUint64Field_eq_of_ne_zero hep0] at hk'
      have hlenEp : (encodeUint64Field 1#32 $ep).length = 1 + (encodeVarint $ep).length := by
        rw [encodeUint64Field_eq_of_ne_zero hep0]; simp [List.length_append]; omega
      enc_open_push $bufPtr $capS $hvf $curBs
      · ir_enter; ir_steps
        ir_sep_rw [spqrByteVecCapOwn_close_byte $curBs 0x08#8 $hvf (by omega)]
        ir_call (prostEncodeVarintCapSpec $ep (ab 0 + 0x590#64) $bufPtr $capS ($curBs ++ [0x08#8]))
        · ir_steps; exact VDec.IR.IRReaches.conseq (by simp only [List.append_assoc]; sep_perm) hk'
        · exact ⟨$ep, ab 0 + 0x590#64, $bufPtr, $capS, $curBs ++ [0x08#8], rfl⟩
        · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩))

-- Step an optional `Option ProtoAuthenticator` field (tag 2, `#38`).
set_option hygiene false in
local macro "enc_step_opt_auth" bufPtr:ident capS:ident curBs:term "," opt:term "," slot:term "," hkNext:ident : tactic =>
  `(tactic| (
    enc_opt_cap_peek $opt, OptProtoAuthenticatorOwn, optAuth_word0_ne_minus1, $slot, hopt, (
      have hk' := $hkNext
      rw [hopt] at hk'; dsimp only [encodeOptMessage] at hk'; rw [List.append_nil] at hk'
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk'), auth, capA, (
      have hk' := $hkNext
      rw [hopt] at hk'; dsimp only [OptProtoAuthenticatorOwn, encodeOptMessage] at hk'
      ir_enter; ir_steps
      ir_call (prostMsgEncodeFixedTagCapSpec $slot (ab 0 + 0x590#64) $bufPtr
        (ProtoAuthenticatorOwn m.Block $slot .full auth)
        (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth) $capS $curBs 112)
      · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
      · exact ⟨$slot, ab 0 + 0x590#64, $bufPtr, .full, auth, $capS, $curBs, rfl⟩
      · exact ⟨rfl, rfl, by
          have hleA : List.length $curBs + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth).length =
              List.length $curBs + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 ($opt)).length := by
            rw [hopt]; rfl
          omega⟩)))

/-- Step an inline `encodeBytesField tag xs` (`B_check -> B_push -> B_varint -> B_memcpy -> B_next`). -/
local macro "enc_step_bytes_field" bufPtr:ident capS:ident hvf:ident curBs:term "," tagByte:term ","
    xs:term "," slot:term "," hcapFld:term "," hkNext:ident : tactic =>
  `(tactic| (
    ir_sep_rw [spqrByteVecOwn_unfold m.Block $slot $xs]
    ir_exists capF; ir_exists ptrF; ir_pure_left hcF
    ir_enter; ir_steps; ir_branch_bv hfz
    · have hk' := $hkNext
      rw [encodeBytesField_eq_nil_of_zero (by omega) hfz, List.append_nil] at hk'
      ir_sep_rw [pack_spqrByteVecOwn m.Block $slot ptrF capF $xs hcF]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
    · have hfnz : List.length $xs ≠ 0 := by intro h; rw [h] at hfz; simp at hfz
      have hcapF_nz : capF ≠ 0 := by omega
      simp only [hcapF_nz, ite_false]
      have hk' := $hkNext; rw [encodeBytesField_eq_of_ne_zero (by decide) hfz] at hk'
      have hcapF := $hcapFld; rw [encodeBytesField_eq_of_ne_zero (by decide) hfz] at hcapF
      simp only [List.length_append, List.length_singleton] at hcapF
      enc_open_push $bufPtr $capS $hvf $curBs
      · ir_enter; ir_steps
        ir_sep_rw [spqrByteVecCapOwn_close_byte $curBs $tagByte $hvf
          (by (try simp only [List.length_append, List.length_singleton]); omega)]
        ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (List.length $xs)) (ab 0 + 0x590#64)
          $bufPtr $capS ($curBs ++ [$tagByte]))
        · ir_sep_rw [spqrByteVecCapOwn_drop_pure $capS
            ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs)))
            (by (try simp only [List.length_append, List.length_singleton]); omega)]
          ir_steps; ir_branch_bv hhi
          · exfalso; simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at hhi; have := ($hvf).2.1; omega
          · ir_sep_rw [uninit_split_at $bufPtr
              (List.length ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs))))
              (List.length $xs) $capS
              (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.2.2]
            have hlen_bv : (BitVec.ofNat 64 (List.length $xs)).toNat = List.length $xs := by
              rw [BitVec.toNat_ofNat]; omega
            ir_sep_rw [show ptsToUninit
                ($bufPtr + BitVec.ofNat 64 (List.length ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs)))))
                (List.length $xs) ⊢
              ptsToUninit
                ($bufPtr + BitVec.ofNat 64 (List.length ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs)))))
                (BitVec.ofNat 64 (List.length $xs)).toNat from by rw [hlen_bv]; exact Entails.rfl]
            ir_enter; ir_steps
            ir_call (memcpyUninitSpec .full $xs)
            · ir_steps
              ir_sep_rw [spqrByteVecCapOwn_close_slice
                ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs))) $xs
                (by omega) $hvf (by (try simp only [List.length_append, List.length_singleton]); omega)]
              have hreF := pack_spqrByteVecOwn m.Block $slot ptrF capF $xs hcF
              simp only [hcapF_nz, ite_false] at hreF; ir_sep_rw [hreF]
              exact VDec.IR.IRReaches.conseq (by simp only [List.append_assoc]; sep_perm) hk'
            · exact ⟨.full, $xs, rfl⟩
            · exact ⟨hlen_bv.symm, by
                rw [hlen_bv, BitVec.toNat_add, BitVec.toNat_ofNat]
                simp only [List.length_append, List.length_singleton]
                have := ($hvf).2.1; have := ($hvf).2.2.2; omega,
                by rw [hlen_bv]; omega⟩
        · exact ⟨BitVec.ofNat 64 (List.length $xs), ab 0 + 0x590#64, $bufPtr, $capS, $curBs ++ [$tagByte], rfl⟩
        · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩))

-- Step an optional cap-peeked message length check (`OptPoly*` or cap-headed `v.uc`).
set_option hygiene false in
local macro "enc_opt_cap_len" closeTac:tactic "," opt:term "," optOwn:term "," innerOwn:term ","
    peekLem:term "," encRaw:term "," encLen:term "," tagLit:term "," slot:term "," lVar:term ","
    wit:term "," hkNext:term : tactic =>
  `(tactic| (
    enc_opt_cap_peek $opt, $optOwn, $peekLem, $slot, hrec, (
      ($closeTac:tactic); ir_enter
      have hl0 : $lVar = 0 := by simp [$lVar:term, hrec, encodeOptMessage]
      have hk' := $hkNext; rw [hrec, hl0] at hk'
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hk' vecNoneNicheWord (by simp [vecNoneNicheWord]))),
      pd, capP, (
      ($closeTac:tactic)
      have hl_eq : $lVar = 1 + varintLen (BitVec.ofNat 64 ($encLen pd)) + $encLen pd := by
        simp only [$lVar:term, hrec, encodeOptMessage, $encLen:term]
        exact encodeMessage_length $encRaw $tagLit (by decide) pd
      enc_opt_len_call $slot, $innerOwn, pd, $encLen, $wit, (
        rw [← hl_eq]; have hk' := $hkNext; rw [hrec] at hk'; dsimp only [$optOwn:term] at hk'
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk' (BitVec.ofNat 64 capP) (isNone_ofNat_false hcapP))))))

-- Step outer `enc_open_push` + `v.uc` length check for an `OptProtoAuthenticator`-headed `OptUnchunked*`.
set_option hygiene false in
local macro "enc_uc_len_auth" bufPtr:ident capS:ident hvf:ident bs0:ident ","
    tagByte:term "," slot:term "," opt:term "," optOwn:term "," innerOwn:term "," peekLem:term ","
    encRaw:term "," encLen:term "," lVar:term "," hkNext:term : tactic =>
  `(tactic| (
    enc_open_push $bufPtr $capS $hvf $bs0
    · cases huc : $opt:term with
      | none =>
        have hk' := $hkNext; rw [huc] at hk'; dsimp only [$optOwn:term]
        ir_exists tailU; ir_pure_left htailU; ir_enter; ir_steps; ir_branch_bv hne
        · exfalso; simp [nicheMinus2Word] at hne
        · ir_sep_rw [spqrByteVecCapOwn_close_byte $bs0 $tagByte $hvf (by omega)]
          have hreU : (ptsToU64 $slot .full nicheMinus2Word ∗ ptsTo ($slot + 8#64) .full tailU) ⊢
              $optOwn m.Block $slot .full none := optNiche_pack htailU
          ir_sep_rw [hreU]; ir_enter
          rw [show $lVar = 0 by simp [$lVar:term, huc, encodeOptMessage]] at hk'
          exact VDec.IR.IRReaches.conseq (by sep_perm)
            (hk' nicheMinus2Word (by simp [nicheMinus2Word]) (fun _ h => by cases h))
      | some u =>
        have hk' := $hkNext; rw [huc] at hk'; dsimp only [$optOwn:term] at hk' ⊢
        ir_sep_rw [$peekLem m.Block $slot u]
        ir_exists w0; ir_exists rest0; ir_pure_left hw0; ir_pure_left hback0
        ir_enter; ir_steps; ir_branch_bv hne
        · ir_sep_rw [spqrByteVecCapOwn_close_byte $bs0 $tagByte $hvf (by omega)]
          ir_sep_rw [hback0]
          have hl1_eq : $lVar = 1 + varintLen (BitVec.ofNat 64 ($encLen u)) + $encLen u := by
            simp only [$lVar:term, huc, encodeOptMessage, $encLen:term]
            exact encodeMessage_length $encRaw 1#32 (by decide) u
          enc_opt_len_call $slot, $innerOwn, u, $encLen, ⟨$slot, .full, u, rfl⟩, (
            rw [← hl1_eq]
            refine VDec.IR.IRReaches.conseq (by sep_perm) (hk' w0 ?_ ?_)
            · simp only [Option.isNone_some]
              exact Bool.eq_false_iff.mpr (by intro h; exact hw0.1 (of_decide_eq_true (by simpa using h)))
            · intro u' hu'; cases hu'
              cases hauth : u.auth with
              | none => simp [hw0.2.1 hauth, vecNoneNicheWord]
              | some _ => obtain ⟨ca, hca, hw_eq⟩ := hw0.2.2 (by simp [hauth]); rw [hw_eq]; exact isNone_ofNat_false hca)
        · exfalso; exact hw0.1 (of_decide_eq_true (by simpa using hne))))

-- Step a Group-B tail `Option Polynomial{Encoder,Decoder}` dispatch via `b431`/`b478`/`b502`.
set_option hygiene false in
local macro "enc_poly_tail_step" opt:term "," hwP:term "," optOwn:term "," polyEncRaw:term ","
    polyTag:term "," tailThm:term "," slot:term "," ucEncRaw:term "," outerEncRaw:term "," outerTag:term ","
    outerByte:term : tactic =>
  `(tactic| (
    have hwP' := $hwP; have hpack' := hpack; have hk' := hk; have hbs1' := hbs1_len
    ir_enter; (try ir_steps); ir_branch_bv hbrP
    · have hpNone : $opt = none := by
        rw [hbrP] at hwP'; cases h : $opt with | none => rfl | some _ => simp [h] at hwP'
      have heq : bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc = bs0 ++ encodeMessage $outerEncRaw $outerTag v := by
        have hkT : encodeKey $outerTag .lengthDelimited = [$outerByte] := rfl
        simp only [bs1, encodeMessage, hkT, ← hraw_eq, $outerEncRaw:term, hpNone,
          encodeOptMessage, List.append_nil, List.append_assoc]
      rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_rw [hpack']; sep_perm) hk'
    · cases hrec : $opt:term with
      | none => rw [hrec] at hwP'; simp [hbrP] at hwP'
      | some pd =>
        rw [hrec] at hpack' hk'; dsimp only [$optOwn:term] at hpack' hk' ⊢; ir_enter
        refine VDec.IR.IRReaches.conseq (by sep_perm)
          ($tailThm pl m F K B abortPre callocStack ab retQ $slot bufPtr capS pd
            (bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc)
            (by dsimp only [l1, l2] at hbs1'; rw [hrec] at hbs1'
                simp only [encodeOptMessage, List.length_append] at hbs1' ⊢; omega)
            sretPtr dropCap dropPtr chainCap x23 _ ?_)
        have heq : bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc ++ encodeMessage $polyEncRaw $polyTag pd =
            bs0 ++ encodeMessage $outerEncRaw $outerTag v := by
          have hkT : encodeKey $outerTag .lengthDelimited = [$outerByte] := rfl
          simp only [bs1, encodeMessage, hkT, ← hraw_eq, $outerEncRaw:term, hrec,
            encodeOptMessage, List.append_assoc]
        rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_rw [hpack']; sep_perm) hk'))

-- Step a Group-B fixed-tag `v.uc` branch (`ekSentCt1Received`, `ct1Acknowledged`, `ct1Received`).
set_option hygiene false in
local macro "enc_uc_branch_fixed" optOwn:term "," innerOwn:term "," ucEncRaw:term : tactic =>
  `(tactic| (
    ir_steps; ir_branch_bv hbrU
    · have huNone : v.uc = none := by
        rw [hbrU] at hwU; cases h : v.uc with | none => rfl | some _ => simp [h] at hwU
      rw [huNone] at hk_poly ⊢; simp only [encodeOptMessage, List.append_nil] at hk_poly
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk_poly
    · cases huc : v.uc with
      | none => rw [huc] at hwU; simp [hbrU] at hwU
      | some u =>
        rw [huc] at hk_poly; dsimp only [$optOwn:term, encodeOptMessage] at hk_poly ⊢; ir_enter
        ir_call (prostMsgEncodeFixedTagCapSpec (ab 0 + 0x12e8#64) (ab 0 + 0x590#64) bufPtr
          ($innerOwn m.Block (ab 0 + 0x12e8#64) .full u) (encodeMessage $ucEncRaw 1#32 u) capS bs1 176)
        · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk_poly
        · exact ⟨ab 0 + 0x12e8#64, ab 0 + 0x590#64, bufPtr, .full, u, capS, bs1, rfl⟩
        · exact ⟨rfl, rfl, by dsimp only [l1] at hbs1_len; rw [huc] at hbs1_len; simp only [encodeOptMessage] at hbs1_len; omega⟩))

-- Step an inline `Unchunked` auth-only tail (`keysUnsampled`, `noHeaderReceived`, `ct2Sampled`).
set_option hygiene false in
local macro "enc_auth_tail_from_wU" slot:term "," u:term "," hwUA:term ","
    ucEncRaw:term "," targetBs:term "," heqNone:tactic "," heqSome:tactic "," hpackU:term "," hkNext:term : tactic =>
  `(tactic| (
    have hwUA' := $hwUA; have hpackU' := $hpackU; have hk' := $hkNext; have hbs2' := hbs2_len
    ir_enter; ir_branch_bv hbrA
    · have haNone : ($u).auth = none := by
        rw [hbrA] at hwUA'; cases h : ($u).auth with | none => rfl | some _ => simp [h] at hwUA'
      rw [show bs2 ++ encodeUint64Field 1#32 ($u).epoch = $targetBs by ($heqNone:tactic)]
      rw [haNone] at hpackU' ⊢; (try rw [haNone] at hk')
      exact VDec.IR.IRReaches.conseq (by sep_rw [hpackU']; sep_perm) hk'
    · cases hauth : ($u).auth with
      | none => rw [hauth] at hwUA'; simp [hbrA] at hwUA'
      | some auth =>
        rw [hauth] at hpackU'; (try rw [hauth] at hk')
        dsimp only [OptProtoAuthenticatorOwn] at hpackU' hk' ⊢; ir_enter
        ir_call (prostMsgEncodeFixedTagCapSpec $slot (ab 0 + 0x590#64) bufPtr
          (ProtoAuthenticatorOwn m.Block $slot .full auth)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth)
          capS (bs2 ++ encodeUint64Field 1#32 ($u).epoch) 112)
        · ir_steps
          rw [show bs2 ++ encodeUint64Field 1#32 ($u).epoch ++
              encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth = $targetBs by ($heqSome:tactic)]
          exact VDec.IR.IRReaches.conseq (by sep_rw [hpackU']; sep_perm) hk'
        · exact ⟨$slot, ab 0 + 0x590#64, bufPtr, .full, auth, capS, bs2 ++ encodeUint64Field 1#32 ($u).epoch, rfl⟩
        · exact ⟨rfl, rfl, by
            dsimp only [$ucEncRaw:term] at hbs2'; rw [hauth] at hbs2'
            simp only [encodeOptMessage, List.length_append] at hbs2' ⊢; omega⟩))

-- Shared `enc_open_push` -> `close_byte` -> `prostEncodedLenSpec` -> `prostEncodeVarintCapSpec` step.
set_option hygiene false in
local macro "enc_len_varint_step" curBs:term "," tagByte:term "," slot:term "," ownPred:term ","
    val:term "," encLen:term "," stk:term "," outBs:ident "," hpush:term "," hfit:term ","
    hcapV:term "," body:tactic : tactic =>
  `(tactic| (
    enc_open_push bufPtr capS hvf $curBs
    · ir_enter; ir_steps
      ir_sep_rw [spqrByteVecCapOwn_close_byte $curBs $tagByte hvf $hpush]
      ir_call (prostEncodedLenSpec $slot ($ownPred m.Block $slot .full $val) ($encLen $val) $stk)
      · ir_pure_left hr_lv; subst hr_lv; ir_steps
        ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 ($encLen $val))
          (ab 0 + 0x590#64) bufPtr capS ($curBs ++ [$tagByte]))
        · set $outBs:ident := $curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($encLen $val))
          ($body:tactic)
        · exact ⟨BitVec.ofNat 64 ($encLen $val), ab 0 + 0x590#64, bufPtr, capS, $curBs ++ [$tagByte], rfl⟩
        · exact ⟨rfl, rfl, $hcapV⟩
      · exact ⟨$slot, .full, $val, rfl⟩
      · exact ⟨rfl, $hfit⟩))

-- Shared inline `v.uc` branch (`none` passthrough, `some u` open push + encoded_len + varint + body).
set_option hygiene false in
local macro "enc_uc_branch_inline" ucSlot:term "," optOwn:term "," innerOwn:term ","
    ucEncRaw:term "," ucEncLen:term "," innerTac:tactic : tactic =>
  `(tactic| (
    ir_steps; ir_branch_bv hbrU
    · have huNone : v.uc = none := by
        rw [hbrU] at hwU; cases h : v.uc with | none => rfl | some _ => simp [h] at hwU
      rw [huNone] at hk_poly ⊢; simp only [encodeOptMessage, List.append_nil] at hk_poly
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk_poly
    · cases huc : v.uc with
      | none => rw [huc] at hwU; simp [hbrU] at hwU
      | some u =>
        rw [huc] at hk_poly; dsimp only [$optOwn:term] at hk_poly ⊢
        have huc_msg_len := encodeMessage_length $ucEncRaw 1#32 (by decide) u
        have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 ($ucEncLen u)) + $ucEncLen u := by
          simp only [l1, huc, encodeOptMessage, $ucEncLen:term]; exact huc_msg_len
        enc_len_varint_step bs1, 0x0a#8, $ucSlot, $innerOwn, u, $ucEncLen, 16, bs2,
          (by omega), (by omega),
          (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega), (
          have hbs2_len : bs2.length + ($ucEncRaw u).length ≤ capS := by
            dsimp only [l1] at hbs1_len; rw [huc] at hbs1_len
            simp only [encodeOptMessage, huc_msg_len] at hbs1_len
            simp only [bs2, List.length_append, List.length_singleton, encodeVarint_length_eq,
              $ucEncLen:term] at hbs1_len ⊢; omega
          ($innerTac:tactic))))

set_option hygiene false in
local macro "enc_chain_bytes" curBs:term "," tagByte:term "," fld:term "," fldNum:term ","
    slot:term "," ucEncRaw:term "," fUc:ident "," hkNext:ident : tactic =>
  `(tactic| (
    have hcapB : List.length $curBs + (encodeBytesField $fldNum $fld).length ≤ capS := by
      dsimp only [$ucEncRaw:term] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
    dsimp only [$fUc:ident, U_uc] at $hkNext:ident ⊢
    enc_step_bytes_field bufPtr capS hvf $curBs, $tagByte, $fld, $slot, hcapB, $hkNext))

set_option hygiene false in
local macro "enc_uc_final_bytes" bidEnd:term "," argsEnd:term "," curBs:term ","
    tagByte:term "," fld:term "," fldNum:term "," slot:term ","
    ucEncRaw:term "," ucEncLen:term "," hpackU:ident "," hkCont:ident : tactic =>
  `(tactic| (
    have hkEnd : spqrIR $bidEnd, $argsEnd, (VecCap ($curBs ++ encodeBytesField $fldNum $fld) ∗ F_uc) := by
      dsimp only [F_uc]
      have heq : $curBs ++ encodeBytesField $fldNum $fld = bs1 ++ encodeOptMessage $ucEncRaw 1#32 (some u) := by
        (try rw [hbs2_eq]); (try dsimp only [bs2])
        simp only [encodeOptMessage, encodeMessage, $ucEncRaw:term, $ucEncLen:term, List.append_assoc]; rfl
      rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_rw [$hpackU:term]; dsimp only [U_uc]; sep_perm) $hkCont
    enc_chain_bytes $curBs, $tagByte, $fld, $fldNum, $slot, $ucEncRaw, F_uc, hkEnd))

set_option hygiene false in
local macro "enc_step_epoch_of_uc" ucEncRaw:term "," hkAuth:ident : tactic =>
  `(tactic| (
    have hcapEp : bs2.length + (encodeUint64Field 1#32 u.epoch).length ≤ capS := by
      dsimp only [$ucEncRaw:term] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
    enc_step_epoch bufPtr capS hvf bs2, u.epoch, $hkAuth))

-- Shared `hk_add` varint + `hk_poly` tail + `ucTac` body for cap-poly and auth-poly arms.
set_option hygiene false in
local macro "enc_arm_add_body" outerEncRaw:term "," outerTag:term "," outerByte:term ","
    ucEncRaw:term "," polyFld:term "," optPolyOwn:term "," polyEncRaw:term "," polyTag:term ","
    polyTailThm:term "," polySlot:term "," bidTail:term "," argsTail:term ","
    polyPre:term "," ucTac:tactic : tactic =>
  `(tactic| (
    ir_enter; ir_branch_bv hcs
    · exfalso; exact adds_ofNat_hs_false (by omega) hcs
    · ir_enter; rw [ofNat_add_comm_eq]
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (l1 + l2)) (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [$outerByte]))
      · set bs1 := bs0 ++ [$outerByte] ++ encodeVarint (BitVec.ofNat 64 (l1 + l2))
        have hbs1_len : bs1.length + l1 + l2 ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
          rw [hlen_outer, hraw_eq] at hcap; omega
        have hk_poly : spqrIR $bidTail, $argsTail, (VecCap (bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc) ∗ $polyPre) := by
          enc_poly_tail_step $polyFld, hwP, $optPolyOwn, $polyEncRaw, $polyTag, $polyTailThm,
            $polySlot, $ucEncRaw, $outerEncRaw, $outerTag, $outerByte
        ($ucTac:tactic)
      · exact ⟨BitVec.ofNat 64 (l1 + l2), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [$outerByte], rfl⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; rw [hlen_outer, hraw_eq] at hcap; omega⟩))

-- Shared direct 3-field chunked arm shell (`ct1Sampled`, `headerSent`).
set_option hygiene false in
local macro "enc_arm_direct_3field"
    baseOff:term "," outerOwn:term "," outerEncRaw:term "," outerEncLen:term ","
    outerTag:term "," outerByte:term "," outerSz:term ","
    encOff:term "," encSlot:term "," decOff:term "," decSlot:term ","
    optUcOwn:term "," ucEncRaw:term "," encFld:term "," decFld:term ","
    bidDec:term "," bidEnc:term "," extra:term "," ucBody:tactic : tactic =>
  `(tactic| (
    have hlen_outer := encodeMessage_length $outerEncRaw $outerTag (by decide) v
    dsimp only [V1State.InnerState.encode] at hcap hk
    have hfit : $outerEncLen v < 2 ^ 63 := by dsimp only [$outerEncLen:term]; have := hvf.2.1; omega
    enc_len_varint_step bs0, $outerByte, (ab 0 + $baseOff), $outerOwn, v, $outerEncLen, 48, bs1,
      (by omega), hfit,
      (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, $outerEncLen:term] at hcap ⊢; omega), (
      have hbs1_len : bs1.length + ($outerEncRaw v).length ≤ capS := by
        simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq, $outerEncLen:term] at hcap ⊢; omega
      dsimp only [$outerOwn:term] at hk ⊢; ir_pure_left hbd
      rw [show ab 0 + $baseOff + $encOff = $encSlot by bv_omega,
          show ab 0 + $baseOff + $decOff = $decSlot by bv_omega] at hk ⊢
      let Fields3 := $optUcOwn m.Block (ab 0 + $baseOff) .full v.uc ∗
          OptPolyEncoderPBOwn m.Block $encSlot .full $encFld ∗
          OptPolyDecoderPBOwn m.Block $decSlot .full $decFld
      have hpack : Fields3 ⊢ (⌜(ab 0 + $baseOff).toNat + $outerSz ≤ 2 ^ 64⌝ ∗ Fields3) :=
        pure_sepConj_intro_left hbd Entails.rfl
      have hkDec : spqrIR $bidDec, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
          (VecCap (bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $encFld) ∗
           Fields3 ∗ $extra) := by
        dsimp only [Fields3] at hpack ⊢
        enc_opt_cap_peek $decFld, OptPolyDecoderPBOwn, polyDec_peek_cap, $decSlot, hrec, (
          have heq : bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $encFld =
              bs0 ++ encodeMessage $outerEncRaw $outerTag v := by
            simp only [bs1, encodeMessage, $outerEncRaw:term, hrec, encodeOptMessage, $outerEncLen:term,
              List.append_nil, List.append_assoc]; rfl
          rw [heq]; rw [hrec] at hpack hk
          exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk), pd, capD, (
          ir_enter
          refine VDec.IR.IRReaches.conseq (by sep_perm)
            (b431_enc_polydec_tag3 pl m F K B abortPre callocStack ab retQ $decSlot bufPtr capS pd
              (bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $encFld)
              (by dsimp only [$outerEncRaw:term] at hbs1_len; rw [hrec] at hbs1_len
                  simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega)
              sretPtr dropCap dropPtr chainCap x23 _ ?_)
          have heq : bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $encFld ++
              encodeMessage PolynomialDecoder.encodeRaw 3#32 pd = bs0 ++ encodeMessage $outerEncRaw $outerTag v := by
            simp only [bs1, encodeMessage, $outerEncRaw:term, hrec, encodeOptMessage, $outerEncLen:term, List.append_assoc]; rfl
          rw [heq]; rw [hrec] at hpack hk; dsimp only [OptPolyDecoderPBOwn] at hpack hk
          exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk)
      have hkEnc : spqrIR $bidEnc, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
          (VecCap (bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc) ∗ Fields3 ∗ $extra) := by
        dsimp only [Fields3] at hkDec ⊢
        enc_opt_cap_peek $encFld, OptPolyEncoderPBOwn, polyEnc_peek_cap, $encSlot, hpe, (
          rw [hpe] at hkDec; simp only [encodeOptMessage, List.append_nil] at hkDec
          exact VDec.IR.IRReaches.conseq (by sep_perm) hkDec), pe, capE, (
          ir_enter
          ir_call (prostMsgEncodeFixedTagCapSpec $encSlot (ab 0 + 0x590#64) bufPtr
            (PolynomialEncoderPBOwn m.Block $encSlot .full pe)
            (encodeMessage PolynomialEncoder.encodeRaw 2#32 pe) capS
            (bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc) 176)
          · ir_steps; rw [hpe] at hkDec; dsimp only [encodeOptMessage, OptPolyEncoderPBOwn] at hkDec
            exact VDec.IR.IRReaches.conseq (by sep_perm) hkDec
          · exact Or.inl ⟨$encSlot, ab 0 + 0x590#64, bufPtr, .full, pe, capS, bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc, rfl⟩
          · exact ⟨rfl, rfl, by
              dsimp only [$outerEncRaw:term] at hbs1_len; rw [hpe] at hbs1_len
              simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩)
      ($ucBody:tactic))))

-- Shared outer shell for all 6 cap-peeked `v.uc` + `Option Poly` arms.
set_option hygiene false in
local macro "enc_arm_cap_poly"
    outerOwn:term "," outerEncRaw:term "," outerTag:term "," outerByte:term ","
    polyOff:term "," polySlot:term "," outerSize:term ","
    optUcOwn:term "," ucOwn:term "," ucPeek:term "," ucEncRaw:term "," ucEncLen:term ","
    polyFld:term "," optPolyOwn:term "," polyOwn:term "," polyPeek:term ","
    polyEncRaw:term "," polyEncLen:term "," polyTag:term "," polyTailThm:term ","
    bidLen:term "," bidAdd:term "," bidTail:term ","
    r1:ident r2:ident r3:ident r4:ident "," argsTail:term "," ucTac:tactic : tactic =>
  `(tactic| (
    have hlen_outer := encodeMessage_length $outerEncRaw $outerTag (by decide) v
    dsimp only [V1State.InnerState.encode] at hcap hk
    have hraw_eq : ($outerEncRaw v).length =
        (encodeOptMessage $ucEncRaw 1#32 v.uc).length +
        (encodeOptMessage $polyEncRaw $polyTag $polyFld).length := by simp [$outerEncRaw:term]
    set l1 := (encodeOptMessage $ucEncRaw 1#32 v.uc).length
    set l2 := (encodeOptMessage $polyEncRaw $polyTag $polyFld).length
    have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
    dsimp only [$outerOwn:term] at hk ⊢; ir_pure_left hbd
    rw [show ab 0 + 0x12e8#64 + $polyOff = $polySlot by bv_omega] at hk ⊢
    let Body := $optUcOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗ $optPolyOwn m.Block $polySlot .full $polyFld
    have hpack : Body ⊢ (⌜(ab 0 + 0x12e8#64).toNat + $outerSize ≤ 2 ^ 64⌝ ∗ Body) :=
      pure_sepConj_intro_left hbd Entails.rfl
    have hk_add : ∀ (wU wP : BitVec 64),
        ((wU + 1#64 == 0#64) = v.uc.isNone) → ((wP + 1#64 == 0#64) = ($polyFld).isNone) →
        spqrIR $bidAdd, [.i64 (BitVec.ofNat 64 l2), .i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 wP,
          .i64 $r1, .i64 $r2, .i64 $r3, .i64 $r4],
          (VecCap (bs0 ++ [$outerByte]) ∗ Body ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
      intro wU wP hwU hwP; dsimp only [Body] at hpack ⊢
      enc_arm_add_body $outerEncRaw, $outerTag, $outerByte, $ucEncRaw, $polyFld, $optPolyOwn,
        $polyEncRaw, $polyTag, $polyTailThm, $polySlot, $bidTail, $argsTail,
        ($optUcOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗ $optPolyOwn m.Block $polySlot .full $polyFld ∗
          ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), ($ucTac:tactic)
    have hk_len : ∀ (wU : BitVec 64), ((wU + 1#64 == 0#64) = v.uc.isNone) →
        spqrIR $bidLen, [.i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 $r1, .i64 $r2, .i64 $r3, .i64 $r4],
          (VecCap (bs0 ++ [$outerByte]) ∗ Body ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
      intro wU hwU; dsimp only [Body] at hk_add ⊢
      enc_opt_cap_len skip, $polyFld, $optPolyOwn, $polyOwn, $polyPeek, $polyEncRaw, $polyEncLen, $polyTag,
        $polySlot, l2, (Or.inl ⟨$polySlot, .full, pd, rfl⟩), (fun wP hwP => hk_add wU wP hwU hwP)
    dsimp only [Body] at hk_len ⊢
    enc_open_push bufPtr capS hvf bs0
    · enc_opt_cap_len (ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 $outerByte hvf (by omega)]),
        v.uc, $optUcOwn, $ucOwn, $ucPeek, $ucEncRaw, $ucEncLen, 1#32, (ab 0 + 0x12e8#64), l1,
        ⟨ab 0 + 0x12e8#64, .full, pd, rfl⟩, hk_len))

-- Shared body for the 2 auth-headed `v.uc` + `Option Poly` arms (`noHeaderReceived`, `ct2Sampled`).
set_option hygiene false in
local macro "enc_arm_auth_poly"
    outerOwn:term "," outerEncRaw:term "," outerTag:term "," outerByte:term ","
    ucOff:term "," ucSlot:term "," epSlot:term "," outerSize:term ","
    optUcOwn:term "," ucOwn:term "," ucPeek:term "," ucEncRaw:term "," ucEncLen:term ","
    polyFld:term "," optPolyOwn:term "," polyOwn:term "," polyPeek:term ","
    polyEncRaw:term "," polyEncLen:term "," polyTailThm:term ","
    bidLen:term "," bidAdd:term "," bidTail:term "," bidAuth:term : tactic =>
  `(tactic| (
    have hlen_outer := encodeMessage_length $outerEncRaw $outerTag (by decide) v
    dsimp only [V1State.InnerState.encode] at hcap hk
    have hraw_eq : ($outerEncRaw v).length =
        (encodeOptMessage $ucEncRaw 1#32 v.uc).length +
        (encodeOptMessage $polyEncRaw 2#32 $polyFld).length := by simp [$outerEncRaw:term]
    set l1 := (encodeOptMessage $ucEncRaw 1#32 v.uc).length
    set l2 := (encodeOptMessage $polyEncRaw 2#32 $polyFld).length
    have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
    dsimp only [$outerOwn:term] at hk ⊢; ir_pure_left hbd
    rw [show ab 0 + 0x12e8#64 + $ucOff = $ucSlot by bv_omega] at hk ⊢
    let Body := $optPolyOwn m.Block (ab 0 + 0x12e8#64) .full $polyFld ∗ $optUcOwn m.Block $ucSlot .full v.uc
    have hpack : Body ⊢ (⌜(ab 0 + 0x12e8#64).toNat + $outerSize ≤ 2 ^ 64⌝ ∗ Body) :=
      pure_sepConj_intro_left hbd Entails.rfl
    have hk_add : ∀ (wU wP : BitVec 64),
        ((wU + 2#64 == 0#64) = v.uc.isNone) →
        (∀ u, v.uc = some u → (wU + 1#64 == 0#64) = u.auth.isNone) →
        ((wP + 1#64 == 0#64) = ($polyFld).isNone) →
        spqrIR $bidAdd, [.i64 (BitVec.ofNat 64 l2), .i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 wP,
          .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
          (VecCap (bs0 ++ [$outerByte]) ∗ Body ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
      intro wU wP hwU hwUA hwP; dsimp only [Body] at hpack ⊢
      enc_arm_add_body $outerEncRaw, $outerTag, $outerByte, $ucEncRaw, $polyFld, $optPolyOwn,
        $polyEncRaw, 2#32, $polyTailThm, (ab 0 + 0x12e8#64), $bidTail,
        [.i64 wP, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
        ($optPolyOwn m.Block (ab 0 + 0x12e8#64) .full $polyFld ∗ $optUcOwn m.Block $ucSlot .full v.uc ∗
          ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
        enc_uc_branch_inline $ucSlot, $optUcOwn, $ucOwn, $ucEncRaw, $ucEncLen, (
          dsimp only [$ucOwn:term] at hk_poly ⊢; ir_pure_left hbu
          rw [show $ucSlot + 0x30#64 = $epSlot by bv_omega] at hk_poly ⊢; ir_steps
          have hk_auth : spqrIR $bidAuth, [.i64 wU, .i64 wP, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
              (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
               $optPolyOwn m.Block (ab 0 + 0x12e8#64) .full $polyFld ∗
               OptProtoAuthenticatorOwn m.Block $ucSlot .full u.auth ∗
               ptsToU64 $epSlot .full u.epoch ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
            have hpackU : (OptProtoAuthenticatorOwn m.Block $ucSlot .full u.auth ∗ ptsToU64 $epSlot .full u.epoch) ⊢
                (⌜($ucSlot).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
                 OptProtoAuthenticatorOwn m.Block $ucSlot .full u.auth ∗ ptsToU64 $epSlot .full u.epoch) :=
              pure_sepConj_intro_left hbu Entails.rfl
            enc_auth_tail_from_wU $ucSlot, u, (hwUA u huc), $ucEncRaw,
              (bs1 ++ encodeOptMessage $ucEncRaw 1#32 (some u)),
              (simp only [bs2, encodeOptMessage, encodeMessage, $ucEncRaw:term, haNone, $ucEncLen:term,
                List.append_nil, List.append_assoc]; rfl),
              (simp only [bs2, encodeOptMessage, encodeMessage, $ucEncRaw:term, hauth, $ucEncLen:term,
                List.append_assoc]; rfl), hpackU, hk_poly
          enc_step_epoch_of_uc $ucEncRaw, hk_auth))
    have hk_len : ∀ (wU : BitVec 64),
        ((wU + 2#64 == 0#64) = v.uc.isNone) →
        (∀ u, v.uc = some u → (wU + 1#64 == 0#64) = u.auth.isNone) →
        spqrIR $bidLen, [.i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
          (VecCap (bs0 ++ [$outerByte]) ∗ Body ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
      intro wU hwU hwUA; dsimp only [Body] at hk_add ⊢
      enc_opt_cap_len skip, $polyFld, $optPolyOwn, $polyOwn, $polyPeek, $polyEncRaw, $polyEncLen, 2#32,
        (ab 0 + 0x12e8#64), l2, (Or.inl ⟨ab 0 + 0x12e8#64, .full, pd, rfl⟩), (fun wP hwP => hk_add wU wP hwU hwUA hwP)
    dsimp only [Body] at hk_len ⊢
    enc_uc_len_auth bufPtr capS hvf bs0, $outerByte, $ucSlot, v.uc, $optUcOwn, $ucOwn, $ucPeek, $ucEncRaw, $ucEncLen, l1, hk_len))

/-! ## 3. Factored Inline-`Unchunked` Tail Lemmas & The 11 `V1State.InnerState` Arms -/

private theorem enc_uc_ekSent_tail (u : V1State.Unchunked.EkSent) (bufPtr : BitVec 64) (capS : Nat)
    (bs1 bs2 : List (BitVec 8))
    (hbs2_eq : bs2 = bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u)))
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS) (hbu : (ab 0 + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hbs2_len : bs2.length + (V1State.Unchunked.EkSent.encodeRaw u).length ≤ capS)
    (hkEnc : spqrIR 331, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
      (VecCap (bs1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 (some u)) ∗
       (⌜(ab 0 + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.dk ∗
        OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1330#64) .full u.epoch) ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    spqrIR 325, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
      (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.dk ∗
       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1330#64) .full u.epoch ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  let U_uc := SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.dk ∗
      OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1330#64) .full u.epoch
  have hpackU : U_uc ⊢ (⌜(ab 0 + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ U_uc) := pure_sepConj_intro_left hbu Entails.rfl
  let F_uc := U_uc ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R
  have hk327 : spqrIR 327, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
      (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) ∗ F_uc) := by
    enc_uc_final_bytes 331, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
      (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth),
      0x1a#8, u.dk, 3#32, (ab 0 + 0x12e8#64),
      V1State.Unchunked.EkSent.encodeRaw, V1State.Unchunked.EkSent.encodedLen, hpackU, hkEnc
  dsimp only [F_uc, U_uc] at hk327
  have hcapA : (bs2 ++ encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ capS := by
    dsimp only [V1State.Unchunked.EkSent.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
  enc_step_opt_auth bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch), u.auth, (ab 0 + 0x1300#64), hk327

private theorem enc_uc_hdrSent_tail (u : V1State.Unchunked.HeaderSent) (bufPtr : BitVec 64) (capS : Nat)
    (bs1 bs2 : List (BitVec 8))
    (hbs2_eq : bs2 = bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u)))
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS) (hbu : (ab 0 + 0x12e8#64).toNat + 0x68 ≤ 2 ^ 64)
    (wP dropPtr sretPtr dropCap chainCap x23 : BitVec 64) (R : SepProp)
    (hbs2_len : bs2.length + (V1State.Unchunked.HeaderSent.encodeRaw u).length ≤ capS)
    (hk_poly : spqrIR 461, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23],
      (VecCap (bs1 ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 (some u)) ∗
       (⌜(ab 0 + 0x12e8#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
        SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.dk ∗
        OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1318#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1348#64) .full u.epoch) ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    spqrIR 451, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23],
      (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.dk ∗
       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1318#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1348#64) .full u.epoch ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  let U_uc := SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
      SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.dk ∗
      OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1318#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1348#64) .full u.epoch
  have hpackU : U_uc ⊢ (⌜(ab 0 + 0x12e8#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ U_uc) := pure_sepConj_intro_left hbu Entails.rfl
  let F_uc := U_uc ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R
  have hk457 : spqrIR 457, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23],
      (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.ek) ∗ F_uc) := by
    enc_uc_final_bytes 461, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23],
      (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.ek),
      0x22#8, u.dk, 4#32, (ab 0 + 0x1300#64),
      V1State.Unchunked.HeaderSent.encodeRaw, V1State.Unchunked.HeaderSent.encodedLen, hpackU, hk_poly
  have hk453 : spqrIR 453, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23],
      (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) ∗ F_uc) := by
    enc_chain_bytes (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth),
      0x1a#8, u.ek, 3#32, (ab 0 + 0x12e8#64), V1State.Unchunked.HeaderSent.encodeRaw, F_uc, hk457
  dsimp only [F_uc, U_uc] at hk453
  have hcapA : (bs2 ++ encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ capS := by
    dsimp only [V1State.Unchunked.HeaderSent.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
  enc_step_opt_auth bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch), u.auth, (ab 0 + 0x1318#64), hk453

private theorem enc_uc_ct1SentEkRecv_tail (u : V1State.Unchunked.Ct1SentEkReceived) (bufPtr : BitVec 64) (capS : Nat)
    (bs1 bs2 : List (BitVec 8))
    (hbs2_eq : bs2 = bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)))
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS) (hbu : (ab 0 + 0x12e8#64).toNat + 0x80 ≤ 2 ^ 64)
    (wP dropPtr sretPtr dropCap chainCap x23 : BitVec 64) (R : SepProp)
    (hbs2_len : bs2.length + (V1State.Unchunked.Ct1SentEkReceived.encodeRaw u).length ≤ capS)
    (hk_poly : spqrIR 500, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23],
      (VecCap (bs1 ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (some u)) ∗
       (⌜(ab 0 + 0x12e8#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
        SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗ SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
        OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1360#64) .full u.epoch) ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    spqrIR 486, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23],
      (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗ SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1360#64) .full u.epoch ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  let U_uc := SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
      SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗ SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
      OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1360#64) .full u.epoch
  have hpackU : U_uc ⊢ (⌜(ab 0 + 0x12e8#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ U_uc) := pure_sepConj_intro_left hbu Entails.rfl
  let F_uc := U_uc ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R
  have hk496 : spqrIR 496, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23],
      (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek) ∗ F_uc) := by
    enc_uc_final_bytes 500, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23],
      (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek),
      0x2a#8, u.ct1, 5#32, (ab 0 + 0x1318#64),
      V1State.Unchunked.Ct1SentEkReceived.encodeRaw, V1State.Unchunked.Ct1SentEkReceived.encodedLen, hpackU, hk_poly
  have hk492 : spqrIR 492, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23],
      (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.es) ∗ F_uc) := by
    enc_chain_bytes (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeBytesField 3#32 u.es), 0x22#8, u.ek, 4#32, (ab 0 + 0x1300#64),
      V1State.Unchunked.Ct1SentEkReceived.encodeRaw, F_uc, hk496
  have hk488 : spqrIR 488, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23],
      (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) ∗ F_uc) := by
    enc_chain_bytes (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth),
      0x1a#8, u.es, 3#32, (ab 0 + 0x12e8#64), V1State.Unchunked.Ct1SentEkReceived.encodeRaw, F_uc, hk492
  dsimp only [F_uc, U_uc] at hk488
  have hcapA : (bs2 ++ encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ capS := by
    dsimp only [V1State.Unchunked.Ct1SentEkReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
  enc_step_opt_auth bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch), u.auth, (ab 0 + 0x1330#64), hk488

set_option hygiene false in
local macro "def_v1_arm" nm:ident "," ty:term "," ctor:ident "," own:ident "," bid:term ","
    entryArgs:term "," extra:term "," body:tactic : command =>
  `(private theorem $nm (v : $ty) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
      (hcap : bs0.length + (V1State.InnerState.encode (.$ctor v)).length ≤ capS)
      (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
      (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
      (hk : Enc186 (VecCap (bs0 ++ V1State.InnerState.encode (.$ctor v)) ∗
        $own m.Block (ab 0 + 0x12e8#64) .full v ∗ $extra)) :
      spqrIR $bid, $entryArgs, (VecCap bs0 ∗ $own m.Block (ab 0 + 0x12e8#64) .full v ∗ $extra) := by
    ($body:tactic))

def_v1_arm enc_arm_keysUnsampled, V1State.Chunked.KeysUnsampled, keysUnsampled, ChunkedKeysUnsampledPBOwn,
  211, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23], R, (
  have hlen_outer := encodeMessage_length V1State.Chunked.KeysUnsampled.encodeRaw 1#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hcap' : bs0.length + (1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) +
      (V1State.Chunked.KeysUnsampled.encodeRaw v).length) ≤ capS := by omega
  enc_open_push bufPtr capS hvf bs0
  · dsimp only [ChunkedKeysUnsampledPBOwn] at hk ⊢
    cases huc : v.uc with
    | none =>
      rw [huc] at hk; dsimp only [OptUnchunkedKeysUnsampledPBOwn]
      ir_exists tailU; ir_pure_left htailU; ir_enter; ir_steps; ir_branch_bv hne
      · exfalso; simp [nicheMinus2Word] at hne
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x0a#8 hvf (by omega)]
        have hvl1 := varintLen_ge_one (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length)
        rw [show BitVec.ofNat 64 bs0.length + 1#64 = BitVec.ofNat 64 (bs0 ++ [0x0a#8]).length by simp [BitVec.ofNat_add]]
        enc_open_push bufPtr capS hvf (bs0 ++ [0x0a#8])
        · ir_enter; ir_steps
          ir_sep_rw [spqrByteVecCapOwn_close_byte (bs0 ++ [0x0a#8]) 0x00#8 hvf (by simp; omega)]
          ir_sep_rw [show (ptsToU64 (ab 0 + 0x12e8#64) .full nicheMinus2Word ∗
              ptsTo (ab 0 + 0x12e8#64 + 8#64) .full tailU) ⊢
              OptUnchunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full none from optNiche_pack htailU]
          have heq : bs0 ++ [0x0a#8] ++ [0x00#8] =
              bs0 ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v := by
            have hv : v = ⟨none⟩ := by cases v; simp_all
            rw [hv]; simp [encodeMessage, V1State.Chunked.KeysUnsampled.encodeRaw, encodeOptMessage]; rfl
          rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    | some u =>
      rw [huc] at hk; dsimp only [OptUnchunkedKeysUnsampledPBOwn] at hk ⊢
      ir_sep_rw [uc_keysUnsampled_peek_w0 m.Block (ab 0 + 0x12e8#64) u]
      ir_exists w0; ir_exists rest0; ir_pure_left hw0; ir_pure_left hback0
      ir_enter; ir_steps; ir_branch_bv hne
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x0a#8 hvf (by omega)]; ir_sep_rw [hback0]
        have hinner_len : (V1State.Chunked.KeysUnsampled.encodeRaw v).length =
            1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
              V1State.Unchunked.KeysUnsampled.encodedLen u := by
          dsimp only [V1State.Chunked.KeysUnsampled.encodeRaw, V1State.Unchunked.KeysUnsampled.encodedLen]
          rw [huc]; exact encodeMessage_length V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 (by decide) u
        enc_opt_len_call (ab 0 + 0x12e8#64), UnchunkedKeysUnsampledPBOwn, u,
          V1State.Unchunked.KeysUnsampled.encodedLen, ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩, (
          ir_enter
          ir_call (prostEncodeVarintCapSpec
            (BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
              V1State.Unchunked.KeysUnsampled.encodedLen u))
            (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x0a#8]))
          · set bs1 := bs0 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64
              (1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
                V1State.Unchunked.KeysUnsampled.encodedLen u))
            have hbs1_len : bs1.length = bs0.length + 1 +
                varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) := by
              simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq, hinner_len]
            have huc_fit : V1State.Unchunked.KeysUnsampled.encodedLen u < 2 ^ 63 := by have := hvf.2.1; omega
            enc_len_varint_step bs1, 0x0a#8, (ab 0 + 0x12e8#64), UnchunkedKeysUnsampledPBOwn, u,
              V1State.Unchunked.KeysUnsampled.encodedLen, 16, bs2, (by omega), huc_fit,
              (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq,
                  hbs1_len, hinner_len] at hcap' ⊢; omega), (
              have hbs2_len : bs2.length + (V1State.Unchunked.KeysUnsampled.encodeRaw u).length ≤ capS := by
                simp only [bs2, List.length_append, List.length_singleton, encodeVarint_length_eq,
                  hbs1_len, hinner_len, V1State.Unchunked.KeysUnsampled.encodedLen] at hcap' ⊢; omega
              dsimp only [UnchunkedKeysUnsampledPBOwn]; ir_pure_left hbu; ir_steps
              have hreU : (OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64) .full u.auth ∗
                  ptsToU64 (ab 0 + 0x12e8#64 + 0x30#64) .full u.epoch) ⊢
                  UnchunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full u := pure_sepConj_intro_left hbu Entails.rfl
              have hw0A : (w0 + 1#64 == 0#64) = u.auth.isNone := by
                cases ha : u.auth with
                | none => simp [hw0.2.1 ha, vecNoneNicheWord]
                | some _ => obtain ⟨ca, hca, he⟩ := hw0.2.2 (by simp [ha]); rw [he]; exact isNone_ofNat_false hca
              have hk369 : spqrIR 369, [.i64 w0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
                  (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
                   OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64) .full u.auth ∗
                   ptsToU64 (ab 0 + 0x12e8#64 + 0x30#64) .full u.epoch ∗ R) := by
                enc_auth_tail_from_wU (ab 0 + 0x12e8#64), u, hw0A, V1State.Unchunked.KeysUnsampled.encodeRaw,
                  (bs0 ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v),
                  (have hk1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
                   dsimp only [bs2, bs1]; rw [hinner_len.symm]
                   simp only [encodeMessage, hk1, V1State.Chunked.KeysUnsampled.encodeRaw, huc, encodeOptMessage,
                     V1State.Unchunked.KeysUnsampled.encodeRaw, haNone, V1State.Unchunked.KeysUnsampled.encodedLen,
                     List.append_nil, List.append_assoc]),
                  (have hk1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
                   dsimp only [bs2, bs1]; rw [hinner_len.symm]
                   simp only [encodeMessage, hk1, V1State.Chunked.KeysUnsampled.encodeRaw, huc, encodeOptMessage,
                     V1State.Unchunked.KeysUnsampled.encodeRaw, hauth, V1State.Unchunked.KeysUnsampled.encodedLen,
                     List.append_assoc]), hreU, hk
              enc_step_epoch_of_uc V1State.Unchunked.KeysUnsampled.encodeRaw, hk369)
          · exact ⟨_, ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x0a#8], rfl⟩
          · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, hinner_len] at hcap' ⊢; omega⟩)
      · exfalso; exact hw0.1 (of_decide_eq_true (by simpa using hne)))

private theorem enc_arm_ct1Sampled (v : V1State.Chunked.Ct1Sampled) (v1Word0 : BitVec 64)
    (hw : V1InnerWord0 (.ct1Sampled v) v1Word0) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.ct1Sampled v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : Enc186 (VecCap (bs0 ++ V1State.InnerState.encode (.ct1Sampled v)) ∗
      ChunkedCt1SampledPBOwn m.Block (ab 0 + 0x12e0#64) .full v ∗ R)) :
    spqrIR 339, [.i64 v1Word0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
      (VecCap bs0 ∗ ChunkedCt1SampledPBOwn m.Block (ab 0 + 0x12e0#64) .full v ∗ R) := by
  enc_arm_direct_3field 0x12e0#64, ChunkedCt1SampledPBOwn, V1State.Chunked.Ct1Sampled.encodeRaw,
    V1State.Chunked.Ct1Sampled.encodedLen, 8#32, 0x42#8, 0xe0,
    0x80#64, (ab 0 + 0x1360#64), 0xb8#64, (ab 0 + 0x1398#64),
    OptUnchunkedCt1SentPBOwn, V1State.Unchunked.Ct1Sent.encodeRaw, v.sendingCt1, v.receivingEk,
    344, 342, R, (
    dsimp only [Fields3] at hkEnc ⊢; ir_steps
    cases huc : v.uc with
    | none =>
      dsimp only [V1InnerWord0] at hw; rw [huc] at hw; rw [hw]; ir_branch_bv hbrU
      · rw [huc] at hkEnc; simp only [encodeOptMessage, List.append_nil] at hkEnc
        exact VDec.IR.IRReaches.conseq (by sep_perm) hkEnc
      · exfalso; simp [vecNoneNicheWord] at hbrU
    | some u =>
      dsimp only [V1InnerWord0] at hw; rw [huc] at hw
      obtain ⟨cu, hcu, hw_eq⟩ := hw; rw [hw_eq]; ir_branch_bv hbrU
      · exfalso; exact cmn_one_ofNat_false hcu hbrU
      · ir_enter; dsimp only [OptUnchunkedCt1SentPBOwn]
        ir_call (prostMsgEncodeFixedTagCapSpec (ab 0 + 0x12e0#64) (ab 0 + 0x590#64) bufPtr
          (UnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full u)
          (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) capS bs1 176)
        · ir_steps; rw [huc] at hkEnc; dsimp only [encodeOptMessage, OptUnchunkedCt1SentPBOwn] at hkEnc
          exact VDec.IR.IRReaches.conseq (by sep_perm) hkEnc
        · exact ⟨ab 0 + 0x12e0#64, ab 0 + 0x590#64, bufPtr, .full, u, capS, bs1, rfl⟩
        · exact ⟨rfl, rfl, by
            dsimp only [V1State.Chunked.Ct1Sampled.encodeRaw] at hbs1_len; rw [huc] at hbs1_len
            simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩)

def_v1_arm enc_arm_headerSent, V1State.Chunked.HeaderSent, headerSent, ChunkedHeaderSentPBOwn,
  319, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_direct_3field 0x12e8#64, ChunkedHeaderSentPBOwn, V1State.Chunked.HeaderSent.encodeRaw,
    V1State.Chunked.HeaderSent.encodedLen, 3#32, 0x1a#8, 0xb0,
    0x50#64, (ab 0 + 0x1338#64), 0x88#64, (ab 0 + 0x1370#64),
    OptUnchunkedEkSentPBOwn, V1State.Unchunked.EkSent.encodeRaw, v.sendingEk, v.receivingCt1,
    333, 331, (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
    dsimp only [Fields3] at hkEnc ⊢
    enc_opt_cap_peek v.uc, OptUnchunkedEkSentPBOwn, uc_ekSent_peek_cap, (ab 0 + 0x12e8#64), huc, (
      rw [huc] at hkEnc; simp only [encodeOptMessage, List.append_nil] at hkEnc
      exact VDec.IR.IRReaches.conseq (by sep_perm) hkEnc), u, capU, (
      have huc_msg_len := encodeMessage_length V1State.Unchunked.EkSent.encodeRaw 1#32 (by decide) u
      have huc_raw_le : (V1State.Chunked.HeaderSent.encodeRaw v).length =
          (1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u)) + V1State.Unchunked.EkSent.encodedLen u) +
          (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk).length +
          (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1).length := by
        dsimp only [V1State.Chunked.HeaderSent.encodeRaw]; rw [huc]
        simp only [encodeOptMessage, List.length_append, huc_msg_len, V1State.Unchunked.EkSent.encodedLen]
      enc_len_varint_step bs1, 0x0a#8, (ab 0 + 0x12e8#64), UnchunkedEkSentPBOwn, u,
        V1State.Unchunked.EkSent.encodedLen, 16, bs2, (by omega), (by have := hvf.2.1; omega),
        (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega), (
        have hbs2_len : bs2.length + (V1State.Unchunked.EkSent.encodeRaw u).length ≤ capS := by
          simp only [bs2, List.length_append, List.length_singleton, encodeVarint_length_eq,
            V1State.Unchunked.EkSent.encodedLen] at hbs1_len huc_raw_le ⊢; omega
        rw [huc] at hkEnc; dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn] at hkEnc ⊢
        ir_pure_left hbu
        rw [show ab 0 + 0x12e8#64 + 0x18#64 = ab 0 + 0x1300#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x48#64 = ab 0 + 0x1330#64 by bv_omega] at hkEnc ⊢
        ir_steps
        have hk325 := enc_uc_ekSent_tail pl m F K B abortPre callocStack ab retQ u bufPtr capS bs1 bs2 rfl hvf hbu
          sretPtr dropCap dropPtr chainCap x23
          (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.sendingEk ∗
           OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full v.receivingCt1 ∗ R) hbs2_len
          (VDec.IR.IRReaches.conseq (by sep_perm) hkEnc)
        enc_step_epoch_of_uc V1State.Unchunked.EkSent.encodeRaw, hk325))))

def_v1_arm enc_arm_ekSentCt1Received, V1State.Chunked.EkSentCt1Received, ekSentCt1Received,
  ChunkedEkSentCt1ReceivedPBOwn, 311, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_cap_poly ChunkedEkSentCt1ReceivedPBOwn, V1State.Chunked.EkSentCt1Received.encodeRaw, 5#32, 0x2a#8,
    0x68#64, (ab 0 + 0x1350#64), 0x90,
    OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn, uc_ekSentCt1Recv_peek_cap,
    V1State.Unchunked.EkSentCt1Received.encodeRaw, V1State.Unchunked.EkSentCt1Received.encodedLen,
    v.receivingCt2, OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, polyDec_peek_cap,
    PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, 3#32, b431_enc_polydec_tag3, 380, 426, 429,
    sretPtr dropCap dropPtr x23, [.i64 wP, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
    (enc_uc_branch_fixed OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn,
      V1State.Unchunked.EkSentCt1Received.encodeRaw))

def_v1_arm enc_arm_ct1Acknowledged, V1State.Chunked.Ct1Acknowledged, ct1Acknowledged,
  ChunkedCt1AcknowledgedPBOwn, 315, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_cap_poly ChunkedCt1AcknowledgedPBOwn, V1State.Chunked.Ct1Acknowledged.encodeRaw, 10#32, 0x52#8,
    0x80#64, (ab 0 + 0x1368#64), 0xa8,
    OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn, uc_ct1Sent_peek_cap,
    V1State.Unchunked.Ct1Sent.encodeRaw, V1State.Unchunked.Ct1Sent.encodedLen,
    v.receivingEk, OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, polyDec_peek_cap,
    PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, 2#32, b478_enc_polydec_tag2, 384, 433, 436,
    sretPtr dropCap dropPtr x23, [.i64 wP, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
    (enc_uc_branch_fixed OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn, V1State.Unchunked.Ct1Sent.encodeRaw))

def_v1_arm enc_arm_ct1Received, V1State.Chunked.Ct1Received, ct1Received,
  ChunkedCt1ReceivedPBOwn, 335, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_cap_poly ChunkedCt1ReceivedPBOwn, V1State.Chunked.Ct1Received.encodeRaw, 4#32, 0x22#8,
    0x68#64, (ab 0 + 0x1350#64), 0xa0,
    OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn, uc_ekSentCt1Recv_peek_cap,
    V1State.Unchunked.EkSentCt1Received.encodeRaw, V1State.Unchunked.EkSentCt1Received.encodedLen,
    v.sendingEk, OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, polyEnc_peek_cap,
    PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, 2#32, b502_enc_polyenc_tag2, 388, 439, 442,
    sretPtr dropCap dropPtr x23, [.i64 wP, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
    (enc_uc_branch_fixed OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn,
      V1State.Unchunked.EkSentCt1Received.encodeRaw))

def_v1_arm enc_arm_noHeaderReceived, V1State.Chunked.NoHeaderReceived, noHeaderReceived,
  ChunkedNoHeaderReceivedPBOwn, 350, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_auth_poly ChunkedNoHeaderReceivedPBOwn, V1State.Chunked.NoHeaderReceived.encodeRaw, 6#32, 0x32#8,
    0x28#64, (ab 0 + 0x1310#64), (ab 0 + 0x1340#64), 0x60,
    OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn, uc_noHdrRecv_peek_w0,
    V1State.Unchunked.NoHeaderReceived.encodeRaw, V1State.Unchunked.NoHeaderReceived.encodedLen,
    v.receivingHdr, OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, polyDec_peek_cap,
    PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, b478_enc_polydec_tag2, 372, 404, 412, 410)

def_v1_arm enc_arm_ct2Sampled, V1State.Chunked.Ct2Sampled, ct2Sampled,
  ChunkedCt2SampledPBOwn, 357, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_auth_poly ChunkedCt2SampledPBOwn, V1State.Chunked.Ct2Sampled.encodeRaw, 11#32, 0x5a#8,
    0x38#64, (ab 0 + 0x1320#64), (ab 0 + 0x1350#64), 0x70,
    OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn, uc_ct2Sent_peek_w0,
    V1State.Unchunked.Ct2Sent.encodeRaw, V1State.Unchunked.Ct2Sent.encodedLen,
    v.sendingCt2, OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, polyEnc_peek_cap,
    PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, b502_enc_polyenc_tag2, 376, 415, 423, 421)

def_v1_arm enc_arm_headerReceived, V1State.Chunked.HeaderReceived, headerReceived,
  ChunkedHeaderReceivedPBOwn, 353, [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_cap_poly ChunkedHeaderReceivedPBOwn, V1State.Chunked.HeaderReceived.encodeRaw, 7#32, 0x3a#8,
    0x50#64, (ab 0 + 0x1338#64), 0x78,
    OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn, uc_hdrRecv_peek_cap,
    V1State.Unchunked.HeaderReceived.encodeRaw, V1State.Unchunked.HeaderReceived.encodedLen,
    v.receivingEk, OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, polyDec_peek_cap,
    PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, 2#32, b478_enc_polydec_tag2, 396, 464, 476,
    sretPtr dropCap dropPtr x23, [.i64 wP, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
    (enc_uc_branch_inline (ab 0 + 0x12e8#64), OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn,
      V1State.Unchunked.HeaderReceived.encodeRaw, V1State.Unchunked.HeaderReceived.encodedLen, (
        dsimp only [UnchunkedHeaderReceivedPBOwn] at hk_poly ⊢; ir_pure_left hbu
        rw [show ab 0 + 0x12e8#64 + 0x18#64 = ab 0 + 0x1300#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x48#64 = ab 0 + 0x1330#64 by bv_omega] at hk_poly ⊢
        let U_uc := SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.hdr ∗
            OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1330#64) .full u.epoch
        have hpackU : U_uc ⊢ (⌜(ab 0 + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ U_uc) := pure_sepConj_intro_left hbu Entails.rfl
        ir_steps
        let F_uc := U_uc ∗ OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.receivingEk ∗
            ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R
        have hk472 : spqrIR 472, [.i64 wP, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
            (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) ∗ F_uc) := by
          enc_uc_final_bytes 476, [.i64 wP, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
            (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth),
            0x1a#8, u.hdr, 3#32, (ab 0 + 0x12e8#64),
            V1State.Unchunked.HeaderReceived.encodeRaw, V1State.Unchunked.HeaderReceived.encodedLen, hpackU, hk_poly
        have hk470 : spqrIR 470, [.i64 wP, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23],
            (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗ F_uc) := by
          dsimp only [F_uc, U_uc] at hk472 ⊢
          have hcapA : (bs2 ++ encodeUint64Field 1#32 u.epoch).length +
              (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ capS := by
            dsimp only [V1State.Unchunked.HeaderReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
          enc_step_opt_auth bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch), u.auth, (ab 0 + 0x1300#64), hk472
        dsimp only [F_uc, U_uc] at hk470
        enc_step_epoch_of_uc V1State.Unchunked.HeaderReceived.encodeRaw, hk470)))

def_v1_arm enc_arm_keysSampled, V1State.Chunked.KeysSampled, keysSampled,
  ChunkedKeysSampledPBOwn, 346, [.i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_cap_poly ChunkedKeysSampledPBOwn, V1State.Chunked.KeysSampled.encodeRaw, 2#32, 0x12#8,
    0x68#64, (ab 0 + 0x1350#64), 0xa0,
    OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn, uc_hdrSent_peek_cap,
    V1State.Unchunked.HeaderSent.encodeRaw, V1State.Unchunked.HeaderSent.encodedLen,
    v.sendingHdr, OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, polyEnc_peek_cap,
    PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, 2#32, b502_enc_polyenc_tag2, 392, 445, 461,
    dropPtr sretPtr dropCap x23, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23],
    (enc_uc_branch_inline (ab 0 + 0x12e8#64), OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn,
      V1State.Unchunked.HeaderSent.encodeRaw, V1State.Unchunked.HeaderSent.encodedLen, (
        dsimp only [UnchunkedHeaderSentPBOwn] at hk_poly ⊢; ir_pure_left hbu
        rw [show ab 0 + 0x12e8#64 + 0x18#64 = ab 0 + 0x1300#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x30#64 = ab 0 + 0x1318#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x60#64 = ab 0 + 0x1348#64 by bv_omega] at hk_poly ⊢
        ir_steps
        have hk451 := enc_uc_hdrSent_tail pl m F K B abortPre callocStack ab retQ u bufPtr capS bs1 bs2 rfl hvf hbu
          wP dropPtr sretPtr dropCap chainCap x23
          (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingHdr ∗ R) hbs2_len
          (VDec.IR.IRReaches.conseq (by sep_perm) hk_poly)
        enc_step_epoch_of_uc V1State.Unchunked.HeaderSent.encodeRaw, hk451)))

def_v1_arm enc_arm_ekReceivedCt1Sampled, V1State.Chunked.EkReceivedCt1Sampled, ekReceivedCt1Sampled,
  ChunkedEkReceivedCt1SampledPBOwn, 360, [.i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 x23],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_cap_poly ChunkedEkReceivedCt1SampledPBOwn, V1State.Chunked.EkReceivedCt1Sampled.encodeRaw, 9#32, 0x4a#8,
    0x80#64, (ab 0 + 0x1368#64), 0xb8,
    OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn, uc_ct1SentEkRecv_peek_cap,
    V1State.Unchunked.Ct1SentEkReceived.encodeRaw, V1State.Unchunked.Ct1SentEkReceived.encodedLen,
    v.sendingCt1, OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, polyEnc_peek_cap,
    PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, 2#32, b502_enc_polyenc_tag2, 400, 480, 500,
    dropPtr sretPtr dropCap x23, [.i64 wP, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23],
    (enc_uc_branch_inline (ab 0 + 0x12e8#64), OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn,
      V1State.Unchunked.Ct1SentEkReceived.encodeRaw, V1State.Unchunked.Ct1SentEkReceived.encodedLen, (
        dsimp only [UnchunkedCt1SentEkReceivedPBOwn] at hk_poly ⊢; ir_pure_left hbu
        rw [show ab 0 + 0x12e8#64 + 0x18#64 = ab 0 + 0x1300#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x30#64 = ab 0 + 0x1318#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x48#64 = ab 0 + 0x1330#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x78#64 = ab 0 + 0x1360#64 by bv_omega] at hk_poly ⊢
        ir_steps
        have hk486 := enc_uc_ct1SentEkRecv_tail pl m F K B abortPre callocStack ab retQ u bufPtr capS bs1 bs2 rfl hvf hbu
          wP dropPtr sretPtr dropCap chainCap x23
          (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.sendingCt1 ∗ R) hbs2_len
          (VDec.IR.IRReaches.conseq (by sep_perm) hk_poly)
        enc_step_epoch_of_uc V1State.Unchunked.Ct1SentEkReceived.encodeRaw, hk486)))

/-! ## 4. `B210` Jump-Table Dispatch (`b210_encode_v1_inner_ok`) -/

set_option hygiene false in
local macro "step_b210_arm" tagWord:term "," idxWord:term "," key:term "," tailOff:term ","
    ownPred:term "," valTerm:term "," armThm:term : tactic =>
  `(tactic| (
    dsimp only [V1InnerWord0] at hw; subst hw
    dsimp only [V1StatePBOwn]; rw [hadd8]
    ir_exists tail; ir_pure_left htail
    have hidx : (if ConditionHolds CondCode.CC (AtomSep.subPState ($tagWord ^^^ 0x8000000000000000#64) 0xb#64) = true
        then $tagWord ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 7#32) = $idxWord := by decide
    ir_enter; ir_steps; simp only [hidx]
    rw [cliSpqrSendCallees_symAddr_62, BitVec.add_assoc]
    ir_step_slice; ir_steps; ir_switch $key
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      ($armThm pl m F K B abortPre callocStack ab retQ c bufPtr capS bs0 hcap hvf
        sretPtr dropCap dropPtr chainCap x23 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full $tagWord ∗
        $ownPred m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + $tailOff) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some $valTerm⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]; apply sepExists_pure_intro tail; exact htail
    exact VDec.IR.IRReaches.conseq (by sep_rw [hre]; sep_perm) hk))

/-- `B210..B502`: dispatches `JT2` on `v1Word0` and appends `V1State.InnerState.encode v` into
`ab 0 + 0x590`, joining `B186` with `V1StatePBOwn` intact. -/
theorem b210_encode_v1_inner_ok (dqJt : Dfrac)
    (v : V1State.InnerState) (v1Word0 : BitVec 64) (hw : V1InnerWord0 v v1Word0)
    (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode v).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : Enc186 (VecCap (bs0 ++ V1State.InnerState.encode v) ∗
      V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some v⟩ ∗
      ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R)) :
    spqrIR 210, [.i64 v1Word0, .i64 dropPtr, .i64 sretPtr, .i64 dropCap, .i64 chainCap, .i64 x23],
      (VecCap bs0 ∗ V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some v⟩ ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
  have hjt_len : spqrSendCoinsJtAtom.bytes.length = 64 := by decide
  have hadd8 : ab 0 + 0x12e0#64 + 8#64 = ab 0 + 0x12e8#64 := by bv_omega
  cases v with
  | keysUnsampled c =>
    step_b210_arm 0x8000000000000000#64, 0#64, 0x0#64, 0x40#64, ChunkedKeysUnsampledPBOwn, (.keysUnsampled c), enc_arm_keysUnsampled
  | keysSampled c =>
    step_b210_arm 0x8000000000000001#64, 1#64, 0x1ef#64, 0xa8#64, ChunkedKeysSampledPBOwn, (.keysSampled c), enc_arm_keysSampled
  | headerSent c =>
    step_b210_arm 0x8000000000000002#64, 2#64, 0x156#64, 0xb8#64, ChunkedHeaderSentPBOwn, (.headerSent c), enc_arm_headerSent
  | ct1Received c =>
    step_b210_arm 0x8000000000000003#64, 3#64, 0x1b3#64, 0xa8#64, ChunkedCt1ReceivedPBOwn, (.ct1Received c), enc_arm_ct1Received
  | ekSentCt1Received c =>
    step_b210_arm 0x8000000000000004#64, 4#64, 0x120#64, 0x98#64, ChunkedEkSentCt1ReceivedPBOwn, (.ekSentCt1Received c), enc_arm_ekSentCt1Received
  | noHeaderReceived c =>
    step_b210_arm 0x8000000000000005#64, 5#64, 0x20b#64, 0x68#64, ChunkedNoHeaderReceivedPBOwn, (.noHeaderReceived c), enc_arm_noHeaderReceived
  | headerReceived c =>
    step_b210_arm 0x8000000000000006#64, 6#64, 0x21b#64, 0x80#64, ChunkedHeaderReceivedPBOwn, (.headerReceived c), enc_arm_headerReceived
  | ct1Sampled c =>
    dsimp only [V1StatePBOwn] at hk ⊢
    have hidx : (if ConditionHolds CondCode.CC (AtomSep.subPState (v1Word0 ^^^ 0x8000000000000000#64) 0xb#64) = true
        then v1Word0 ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 7#32) = 7#64 := by
      dsimp only [V1InnerWord0] at hw
      cases huc : c.uc with
      | none => rw [huc] at hw; rw [hw]; decide
      | some _ => rw [huc] at hw; obtain ⟨cap0, hcap0, hw_eq⟩ := hw; rw [hw_eq, cc_xor_msb_false cap0 hcap0]; simp
    ir_enter; simp only [hidx]
    rw [cliSpqrSendCallees_symAddr_62, BitVec.add_assoc]
    ir_step_slice; ir_steps; ir_switch 0x1ce#64
    exact VDec.IR.IRReaches.conseq (by sep_perm)
      (enc_arm_ct1Sampled pl m F K B abortPre callocStack ab retQ c v1Word0 hw bufPtr capS bs0 hcap hvf
        sretPtr dropCap dropPtr chainCap x23 _ (VDec.IR.IRReaches.conseq (by sep_perm) hk))
  | ekReceivedCt1Sampled c =>
    step_b210_arm 0x8000000000000008#64, 8#64, 0x246#64, 0xc0#64, ChunkedEkReceivedCt1SampledPBOwn, (.ekReceivedCt1Sampled c), enc_arm_ekReceivedCt1Sampled
  | ct1Acknowledged c =>
    step_b210_arm 0x8000000000000009#64, 9#64, 0x13b#64, 0xb0#64, ChunkedCt1AcknowledgedPBOwn, (.ct1Acknowledged c), enc_arm_ct1Acknowledged
  | ct2Sampled c =>
    step_b210_arm 0x800000000000000a#64, 10#64, 0x236#64, 0x78#64, ChunkedCt2SampledPBOwn, (.ct2Sampled c), enc_arm_ct2Sampled

end StateEncode2

end LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2
