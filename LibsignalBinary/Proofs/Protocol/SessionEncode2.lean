/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import

/-!
# Protobuf Length Bridges & Framing Helpers (`Protocol.SessionEncode2`)

Proves byte-length bridges between `SessionEncode1`'s pure encoders and `CodecsEncodedLen`,
plus reusable `VecU8CapOwn` / `RustVecU8Own` framing helpers used across `SessionEncode3`,
`SessionEncode4`, and `SessionEncode5VDec` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionEncode2

open Arm64
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists sepExists_intro
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoMessageKeyData ProtoChainKeyData ProtoChainData
  ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen bv_ofNat_add hw_varint_raw hw_varint_plus_one lsr64_ubfm6_eq hw_bytes_field_len
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  protoChainKeyEncodedLen optChainKeyFieldLen protoMessageKeyListEncodedLen
  protoChainEncodedLen optChainFieldLen protoChainListEncodedLen
  protoPendingPreKeyEncodedLen optPendingPreKeyFieldLen
  protoPendingKyberEncodedLen optPendingKyberFieldLen sessionStructureEncodedLen
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeMessageKey_length
  encodeChainKey encodeOptChainKey encodeMessageKeyList encodeChainRaw encodeOptChain encodeChainList
  encodePendingPreKey encodeOptPendingPreKey encodePendingKyber encodeOptPendingKyber
  encodeSessionStructure cap_ne_len_of_lt
  vecU8CapOwn_open_push1 vecU8CapOwn_close_push1 vecU8CapOwn_open_copy vecU8CapOwn_close_copy
)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBWAtom
)

public abbrev prostEncodeChainAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBWAtom

/-! ## 1. Pure Protobuf Encoded-Length Bridges -/

private theorem encodeMessageKeyList_length :
    ∀ mks : List ProtoMessageKeyData,
      (encodeMessageKeyList mks).length = protoMessageKeyListEncodedLen mks
  | [] => rfl
  | _ :: rest => by simp [encodeMessageKeyList, protoMessageKeyListEncodedLen, encodeMessageKeyList_length rest]

public theorem encodeChainRaw_length (ch : ProtoChainData) :
    (encodeChainRaw ch).length = protoChainEncodedLen ch := by
  have hck : (encodeOptChainKey ch.chainKey).length = optChainKeyFieldLen ch.chainKey := by
    cases ch.chainKey <;> simp [encodeOptChainKey, encodeChainKey, optChainKeyFieldLen, protoChainKeyEncodedLen]
  simp [encodeChainRaw, protoChainEncodedLen, hck, encodeMessageKeyList_length, Nat.add_assoc]

private theorem encodeChainList_length :
    ∀ chs : List ProtoChainData, (encodeChainList chs).length = protoChainListEncodedLen chs
  | [] => rfl
  | _ :: rest => by simp [encodeChainList, protoChainListEncodedLen, encodeChainRaw_length, encodeChainList_length rest]

public theorem encodePendingPreKey_length (p : ProtoPendingPreKeyData) :
    (encodePendingPreKey p).length = protoPendingPreKeyEncodedLen p := by
  simp [encodePendingPreKey, protoPendingPreKeyEncodedLen, Nat.add_assoc]

public theorem encodeSessionStructure_length (sd : ProtoSessionData) :
    (encodeSessionStructure sd).length = sessionStructureEncodedLen sd := by
  have hsc : (encodeOptChain sd.senderChain).length = optChainFieldLen sd.senderChain := by
    cases sd.senderChain <;> simp [encodeOptChain, optChainFieldLen, encodeChainRaw_length]
  have hppk : (encodeOptPendingPreKey sd.pendingPreKey).length = optPendingPreKeyFieldLen sd.pendingPreKey := by
    cases sd.pendingPreKey <;> simp [encodeOptPendingPreKey, optPendingPreKeyFieldLen, encodePendingPreKey_length]
  have hpkb : (encodeOptPendingKyber sd.pendingKyberPreKey).length = optPendingKyberFieldLen sd.pendingKyberPreKey := by
    cases sd.pendingKyberPreKey <;> simp [encodeOptPendingKyber, encodePendingKyber, optPendingKyberFieldLen, protoPendingKyberEncodedLen]
  simp [encodeSessionStructure, sessionStructureEncodedLen, hsc, hppk, hpkb, encodeChainList_length, Nat.add_assoc]

/-! ## 2. `VecU8CapOwn`, `RustVecU8Own`, & BitVec/Varint Helpers -/

@[expose] public def VecCapFacts (vecPtr bufPtr : BitVec 64) (cap : Nat) : Prop :=
  vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ 0 < cap ∧ cap < 2 ^ 63 ∧
  bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64

public theorem vecU8CapOwn_drop_pure {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (bs : List (BitVec 8)) (hle : bs.length + 1 ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) :=
  Entails.trans (vecU8CapOwn_open_push1 vecPtr bufPtr cap bs hle) (pure_sepConj_elim_left fun _ => Entails.rfl)

public theorem vecU8CapOwn_close_byte {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (bs : List (BitVec 8)) (b : BitVec 8)
    (hv : VecCapFacts vecPtr bufPtr cap) (hle : bs.length + 1 ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length + 1#64) ∗
     ptsTo bufPtr .full bs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full [b] ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ [b]) := by
  have hc63 := hv.2.2.1
  rw [show BitVec.ofNat 64 bs.length + 1#64 = BitVec.ofNat 64 (bs.length + 1) from
    bv_ofNat_add (by omega)]
  exact vecU8CapOwn_close_push1 vecPtr bufPtr cap bs b hv.1 hle hc63 hv.2.2.2.1 hv.2.2.2.2

public theorem vecU8CapOwn_close_byte_u8 {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (bs : List (BitVec 8)) (b : BitVec 8)
    (hv : VecCapFacts vecPtr bufPtr cap) (hle : bs.length + 1 ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length + 1#64) ∗
     ptsTo bufPtr .full bs ∗
     AtomSep.ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full b ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ [b]) :=
  vecU8CapOwn_close_byte bs b hv hle

public theorem vecU8CapOwn_drop_copy {vecPtr bufPtr : BitVec 64} {cap n : Nat}
    (bs : List (BitVec 8)) (hle : bs.length + n ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) n ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + n)) (cap - (bs.length + n)) :=
  Entails.trans (vecU8CapOwn_open_copy vecPtr bufPtr cap n bs hle) (pure_sepConj_elim_left fun _ => Entails.rfl)

public theorem vecU8CapOwn_close_slice {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (bs src : List (BitVec 8))
    (hv : VecCapFacts vecPtr bufPtr cap) (hle : bs.length + src.length ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 src.length) ∗
     ptsTo bufPtr .full bs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full src ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + src.length)) (cap - (bs.length + src.length))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ src) := by
  have hc63 := hv.2.2.1
  rw [bv_ofNat_add (by omega : bs.length + src.length < 2 ^ 64)]
  exact vecU8CapOwn_close_copy vecPtr bufPtr cap bs src hv.1 hle hv.2.1 hc63 hv.2.2.2.1 hv.2.2.2.2

public theorem memcpy_cap_pure {vecPtr bufPtr srcPtr : BitVec 64} {used cap srcCap : Nat}
    {src : List (BitVec 8)} (hn : 1 ≤ src.length)
    (hfit : used + src.length ≤ cap) (hsle : src.length ≤ srcCap)
    (hs63 : srcCap < 2 ^ 63) (hsbnd : srcPtr.toNat + srcCap ≤ 2 ^ 64)
    (hv : VecCapFacts vecPtr bufPtr cap) :
    src.length = (BitVec.ofNat 64 src.length).toNat ∧
    (bufPtr + BitVec.ofNat 64 used).toNat + (BitVec.ofNat 64 src.length).toNat ≤ 2 ^ 64 ∧
    srcPtr.toNat + (BitVec.ofNat 64 src.length).toNat ≤ 2 ^ 64 := by
  have hc63 := hv.2.2.1; have hbbd := hv.2.2.2.2
  have htn : (BitVec.ofNat 64 src.length).toNat = src.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hu : (BitVec.ofNat 64 used).toNat = used := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [htn, BitVec.toNat_add, hu, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega, by omega⟩

@[expose] public def VecDataRest (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsTo bufPtr dq bs ∗
    (if dq = .full then
       ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
     else emp)

public theorem vecDataRest_of_pos (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64)
    (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) (hpos : 1 ≤ bs.length) (hle : bs.length ≤ cap) :
    VecDataRest block bufPtr dq cap bs =
      (ptsTo bufPtr dq bs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
        else emp)) := by
  simp [VecDataRest, show cap ≠ 0 by omega]

public theorem rustVecU8Own_eq_dataRest (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs = ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
      ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      VecDataRest block bufPtr dq cap bs := rfl

public theorem rustVec_repack (block : BitVec 64 → Nat → SepProp) (ptr fBuf : BitVec 64)
    (dq : Dfrac) (fCap : Nat) (xs : List (BitVec 8))
    (hfp : ptr.toNat + 24 ≤ 2 ^ 64 ∧ xs.length ≤ fCap ∧ fCap < 2 ^ 63 ∧
      fBuf ≠ 0#64 ∧ fBuf.toNat + fCap ≤ 2 ^ 64) :
    (ptsToU64 ptr dq (BitVec.ofNat 64 fCap) ∗
     ptsToU64 (ptr + 8#64) dq fBuf ∗
     ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 xs.length) ∗
     VecDataRest block fBuf dq fCap xs) ⊢ RustVecU8Own block ptr dq xs := by
  rw [rustVecU8Own_eq_dataRest]
  refine Entails.trans ?_ (sepExists_intro _ fCap)
  refine Entails.trans ?_ (sepExists_intro _ fBuf)
  exact pure_sepConj_intro_left hfp (by sep_perm)

public theorem drop_memcpy_post_pure {A B R : SepProp} {φ : Prop} :
    ((A ∗ B ∗ ⌜φ⌝) ∗ R) ⊢ A ∗ B ∗ R :=
  Entails.trans (AtomSep.sepConj_mono_left R
    (AtomSep.sepConj_mono_right A (AtomSep.sepConj_mono_right B (AtomSep.pure_elim fun _ => Entails.rfl))))
    (by sep_perm)

public theorem cap_eq_absurd {len cap : Nat} (hle : len + 1 ≤ cap) (hc : cap < 2 ^ 64)
    (heq : (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = true) : False := by
  rw [cap_ne_len_of_lt hle hc] at heq; cases heq

public theorem toNat_sub_not_lt {n m cap : Nat}
    (hfit : n + m ≤ cap) (hc64 : cap < 2 ^ 64)
    (h : (BitVec.ofNat 64 cap - BitVec.ofNat 64 n).toNat < (BitVec.ofNat 64 m).toNat) : False := by
  have h1 : (BitVec.ofNat 64 cap - BitVec.ofNat 64 n).toNat = cap - n := by
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hc64]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt (by omega)]
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega

public theorem hw_varint_raw_vdec (x : BitVec 64) :
    (((BitVec.ofNat 64 (countLeadingZeros (x ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (countLeadingZeros (x ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64) =
      BitVec.ofNat 64 (varintLen x) := by
  simpa [lsr64_ubfm6_eq] using hw_varint_raw x

public theorem hw_varint_plus_one_vdec (x : BitVec 64) :
    (((BitVec.ofNat 64 (countLeadingZeros (x ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (countLeadingZeros (x ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64) + 1#64 =
      BitVec.ofNat 64 (1 + varintLen x) := by
  simpa [lsr64_ubfm6_eq] using hw_varint_plus_one x

public theorem hw_bytes_field_len_vdec {len : Nat}
    (hlen : 1 + varintLen (BitVec.ofNat 64 len) + len < 2 ^ 64) :
    (BitVec.ofNat 64 len +
      ((((BitVec.ofNat 64 (countLeadingZeros (BitVec.ofNat 64 len ||| 1#64)) ^^^ 63#64) +
         (BitVec.ofNat 64 (countLeadingZeros (BitVec.ofNat 64 len ||| 1#64)) ^^^ 63#64) <<< 3) +
        73#64) >>> (6 % 64))) + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 len) + len) := by
  simpa [lsr64_ubfm6_eq] using hw_bytes_field_len (len := len) hlen

public theorem signExtend_truncate_32 (w : BitVec 32) : (w.signExtend 64).truncate 32 = w := by
  ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega

public theorem mul_104_eq {n : Nat} (hlt : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 104#32 = BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [show BitVec.zeroExtend 64 104#32 = BitVec.ofNat 64 104 from rfl, BitVec.toNat_mul,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 104 < 2 ^ 64),
    Nat.mul_comm, Nat.mod_eq_of_lt hlt]

public theorem madd_104_eq (basePtr : BitVec 64) {n : Nat} (hn : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)) + basePtr =
      basePtr + BitVec.ofNat 64 (104 * n) := by
  rw [BitVec.add_comm]; exact congrArg (basePtr + ·) (mul_104_eq hn)

public theorem sub_104_mul_succ {k : Nat} (_hlt : 104 * (k + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (104 * (k + 1)) - 104#64 = BitVec.ofNat 64 (104 * k) := by
  have : 104 * (k + 1) = 104 * k + 104 := by omega
  rw [this, BitVec.ofNat_add]; bv_omega

private theorem bv64_add_left_cancel {p a b : BitVec 64} (h : p + a = p + b) : a = b := by
  bv_omega

public theorem step_ptr_104_ne_end {curPtr : BitVec 64} {restLen : Nat}
    (hpos : 1 ≤ restLen) (hr : 104 * (restLen + 1) < 2 ^ 64) :
    ((curPtr + 104#64) == (curPtr + BitVec.ofNat 64 (104 * (restLen + 1)))) = false := by
  rw [beq_eq_false_iff_ne]; intro heq
  have hsub := bv64_add_left_cancel heq
  have ht := congrArg BitVec.toNat hsub
  rw [show (104#64 : BitVec 64).toNat = 104 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr] at ht
  omega

public theorem step_ptr_104_end_eq (curPtr : BitVec 64) {restLen : Nat} :
    curPtr + BitVec.ofNat 64 (104 * (restLen + 1)) =
      (curPtr + 104#64) + BitVec.ofNat 64 (104 * restLen) := by
  rw [BitVec.add_assoc, show 104 * (restLen + 1) = 104 + 104 * restLen by omega, BitVec.ofNat_add]

public theorem step_ptr_104_bnd {curPtr : BitVec 64} {restLen : Nat}
    (hpos : 1 ≤ restLen) (hbnd : curPtr.toNat + 104 * (restLen + 1) ≤ 2 ^ 64) :
    (curPtr + 104#64).toNat + 104 * restLen ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega

end LibsignalBinary.Proofs.Protocol.SessionEncode2
