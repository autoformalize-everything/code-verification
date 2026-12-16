/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify2a -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.SimdLib
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoVerifySigDecomp
import GeneratedLean.VDec.ProtoVerifySigMultipartDecomp
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512

/-!
# `PublicKey::verify_signature` & Multipart Entry (`Protocol.CoreVerify2`)

Proves `0-sorry` layout-generic `AbiCallOk` contracts for
`PublicKey::verify_signature_for_multipart_message` (`P001`) and
`PublicKey::verify_signature` (`P021`, `rfl`-identical to
`Cli.ExtDepsProtocol1.publicKeyVerifySigSpec`) via `ProofLib.VDec`
(`GeneratedLean.VDec.ProtoVerifySigMultipartDecomp` & `ProtoVerifySigDecomp`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify2

export LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  publicKeyVerifySigSym publicKeyVerifySigPure publicKeyVerifySigPure_eq_modelPrims
  publicKeyVerifySigPure_eq_realModelPrims publicKeyVerifySigSpec
)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add sepConj_assoc sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_elim sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open VerifiedLibraries.Common (
  edOrderL leBytesToNat natToLeBytes
  EdPoint edBasepoint edAdd edNeg edSmul encodeEd fpInv recoverXEven
)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.SHA512 (sha512CompressState)
open CryptoGames.LibsignalSession (PublicKey)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx
  sha512CompressSym montgomeryToEdwardsSym edwardsCompressSym edwardsNegSym
  edwardsDoubleScalarMulSym scalarFromBytesModOrderSym scalarFromBytesModOrderWideSym
  subtleBlackBoxDalekSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  montLiftEd sha512StateBytes chunks128 sha512CompressBlocksCallSpec
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  subtleBlackBoxU8Spec ctEqAtom ctEq32Spec ct_eq_32_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CoreVerify1 (
  MontToEdRelOutOwn montToEdRelCallSpec edCompressRelCallSpec edNegRelCallSpec
  edDsmbRelCallSpec scalarModVecCallSpec scalarWideVecCallSpec
  leBytes128_pair32
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  publicKeyVerifySigMultipartSym publicKeyVerifySigMultipart1Spec
  publicKeyVerifySigAtom publicKeyVerifySigMultipartAtom sha512IvRoAtom
  sha512IV sha512IvRo_bytes_eq sha512StateBytes_length sha512DigestBytes
  sha512DigestBytes_length sha512FinalizeState sha512BitLen128BE sha512BitLen128BE_length
  chunks128_zero chunks128_one chunks128_append
  sha512Streaming_eq_sha512DigestBytes sha512Stream0_ge64_eq
  eor127_of_lt128 bv_lsr7_eq bv_and_mod128_eq bv_and_align128_eq
  bitlen512_orr_eq bitlen512_extr_eq
  bv8_7f_lt_32_eq_mask60 leBytesToNat_natToLeBytes_mod_edOrderL
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  toBEBytes_8_length leBytes64_rev64_eq_toBEBytes_8
)
open VDec.IR (CalleeEnv IRReaches AllocaBaseBoundsMod16Ok)
open VDec.Lift (
  abiCallSpec abiCallSpecSret abiCallPre abiCallPost
  calleeEnvOfList calleeAbiEnv_ofList calleeAbiEnv_1
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  abiCallOk_conseq_ctx liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds
)
open GeneratedLean.VDec.ProtoVerifySigDecomp (
  protoVerifySigMachCFG protoVerifySigHints protoVerifySigIR
  protoVerifySig_decompiled protoVerifySig_all64 protoVerifySig_ir_0
)
open GeneratedLean.VDec.ProtoVerifySigMultipartDecomp (
  protoVerifySigMultipartMachCFG protoVerifySigMultipartHints protoVerifySigMultipartIR
  protoVerifySigMultipart_decompiled protoVerifySigMultipart_all64
  protoVerifySigMultipart_ir_0 protoVerifySigMultipart_ir_1 protoVerifySigMultipart_ir_2
  protoVerifySigMultipart_ir_3 protoVerifySigMultipart_ir_4 protoVerifySigMultipart_ir_5
  protoVerifySigMultipart_ir_6 protoVerifySigMultipart_ir_7 protoVerifySigMultipart_ir_8
  protoVerifySigMultipart_ir_9 protoVerifySigMultipart_ir_10 protoVerifySigMultipart_ir_11
  protoVerifySigMultipart_ir_12 protoVerifySigMultipart_ir_13 protoVerifySigMultipart_ir_14
  protoVerifySigMultipart_ir_15 protoVerifySigMultipart_ir_16 protoVerifySigMultipart_ir_17
)

attribute [local irreducible] fpInv recoverXEven edSmul sha512CompressState

/-! ## 1. ROData & Pure Byte/BitVec Helpers -/

theorem roData_sha512IV_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded sha512IvRoAtom pl ⊢
      ptsTo (pl.atomAddr sha512IvRoAtom.id) .discarded (sha512StateBytes sha512IV) := by
  rw [← sha512IvRo_bytes_eq]
  exact AtomSep.roDataAtomLoaded_noRelocs (atom := sha512IvRoAtom) (pl := pl) rfl rfl

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem lsr7_sign_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b >>> 7)) = b >>> 7 ∧
      (b >>> 7).toNat ≤ 1 := by
  constructor
  · bv_solve
  · rw [BitVec.toNat_ushiftRight]; have := b.isLt; omega

private theorem mask60_of_ge32 {b : BitVec 8}
    (h : decide (32#32 ≤ b.zeroExtend 32 &&& 127#32) = true) :
    (b &&& 0x60#8 == 0#8) = false := by
  rw [← bv8_7f_lt_32_eq_mask60, show BitVec.truncate 32 127#64 = 127#32 from rfl,
      show BitVec.truncate 32 32#64 = 32#32 from rfl, decide_eq_false_iff_not, BitVec.lt_def]
  rw [decide_eq_true_iff, BitVec.le_def] at h; omega

private theorem mask60_of_lt32 {b : BitVec 8}
    (h : decide (32#32 ≤ b.zeroExtend 32 &&& 127#32) = false) :
    (b &&& 0x60#8 == 0#8) = true := by
  rw [← bv8_7f_lt_32_eq_mask60, show BitVec.truncate 32 127#64 = 127#32 from rfl,
      show BitVec.truncate 32 32#64 = 32#32 from rfl, decide_eq_true_iff, BitVec.lt_def]
  rw [decide_eq_false_iff_not, BitVec.le_def] at h; omega

private theorem ptsTo_split32_pairQ (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  conv_lhs => rw [← leBytes128_pair32 hlen]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]

private theorem word128_eq_of_slice_eq {bs1 bs2 : List (BitVec 8)} {o1 o2 : Nat}
    (h1 : o1 + 16 ≤ bs1.length) (h2 : o2 + 16 ≤ bs2.length)
    (heq : (bs1.drop o1).take 16 = (bs2.drop o2).take 16) :
    word128OfBytesLE bs1 o1 = word128OfBytesLE bs2 o2 := by
  rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs1 o1),
      ← AtomSep.Pure.word128OfBytesLE_leBytes128 (word128OfBytesLE bs2 o2),
      AtomSep.Pure.leBytes128_word128OfBytesLE h1,
      AtomSep.Pure.leBytes128_word128OfBytesLE h2, heq]

private theorem ptsTo_split64_quadQ (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 64) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16) ∗
       ptsToU128 (p + 32#64) dq (word128OfBytesLE bs 32) ∗
       ptsToU128 (p + 48#64) dq (word128OfBytesLE bs 48)) := by
  have hl1 : (bs.take 32).length = 32 := by simp [hlen]
  have hl2 : (bs.drop 32).length = 32 := by simp [hlen]
  conv_lhs => rw [← List.take_append_drop 32 bs]
  rw [ptsTo_append (by omega), hl1,
      ptsTo_split32_pairQ p dq (bs.take 32) hl1,
      ptsTo_split32_pairQ (p + 32#64) dq (bs.drop 32) hl2]
  have h0 : word128OfBytesLE (bs.take 32) 0 = word128OfBytesLE bs 0 :=
    word128_eq_of_slice_eq (by omega) (by omega) (by simp [List.take_take])
  have h16 : word128OfBytesLE (bs.take 32) 16 = word128OfBytesLE bs 16 :=
    word128_eq_of_slice_eq (by omega) (by omega) (by simp [List.drop_take, List.take_take])
  have h32 : word128OfBytesLE (bs.drop 32) 0 = word128OfBytesLE bs 32 :=
    word128_eq_of_slice_eq (by omega) (by omega) (by simp)
  have h48 : word128OfBytesLE (bs.drop 32) 16 = word128OfBytesLE bs 48 :=
    word128_eq_of_slice_eq (by omega) (by omega) (by simp [List.drop_drop])
  rw [h0, h16, h32, h48]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsTo_split160_10Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 160) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16) ∗
       ptsToU128 (p + 32#64) dq (word128OfBytesLE bs 32) ∗
       ptsToU128 (p + 48#64) dq (word128OfBytesLE bs 48) ∗
       ptsToU128 (p + 64#64) dq (word128OfBytesLE bs 64) ∗
       ptsToU128 (p + 80#64) dq (word128OfBytesLE bs 80) ∗
       ptsToU128 (p + 96#64) dq (word128OfBytesLE bs 96) ∗
       ptsToU128 (p + 112#64) dq (word128OfBytesLE bs 112) ∗
       ptsToU128 (p + 128#64) dq (word128OfBytesLE bs 128) ∗
       ptsToU128 (p + 144#64) dq (word128OfBytesLE bs 144)) := by
  have hl1 : (bs.take 64).length = 64 := by simp [hlen]
  have hl2 : ((bs.drop 64).take 64).length = 64 := by simp [hlen]
  have hl3 : ((bs.drop 64).drop 64).length = 32 := by simp [hlen]
  conv_lhs => rw [← List.take_append_drop 64 bs]
  rw [ptsTo_append (by simp [hlen]), hl1, ptsTo_split64_quadQ p dq _ hl1]
  conv_lhs => enter [2]; rw [← List.take_append_drop 64 (bs.drop 64),
    ptsTo_append (by simp [hlen]), hl2,
    ptsTo_split64_quadQ (p + 64#64) dq _ hl2,
    ptsTo_split32_pairQ (p + 64#64 + 64#64) dq _ hl3]
  have hwt (off : Nat) (ho : off + 16 ≤ 64) :
      word128OfBytesLE (bs.take 64) off = word128OfBytesLE bs off :=
    word128_eq_of_slice_eq (by omega) (by omega)
      (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)])
  have hwm (off : Nat) (ho : off + 16 ≤ 64) :
      word128OfBytesLE ((bs.drop 64).take 64) off = word128OfBytesLE bs (64 + off) :=
    word128_eq_of_slice_eq (by omega) (by omega)
      (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop])
  have hwr (off : Nat) (ho : off + 16 ≤ 32) :
      word128OfBytesLE ((bs.drop 64).drop 64) off = word128OfBytesLE bs (128 + off) :=
    word128_eq_of_slice_eq (by omega) (by omega)
      (by rw [List.drop_drop, List.drop_drop, show 64 + (64 + off) = 128 + off by omega])
  rw [hwt 0 (by decide), hwt 16 (by decide), hwt 32 (by decide), hwt 48 (by decide),
      hwm 0 (by decide), hwm 16 (by decide), hwm 32 (by decide), hwm 48 (by decide),
      hwr 0 (by decide), hwr 16 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsTo_split128_8Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 128) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16) ∗
       ptsToU128 (p + 32#64) dq (word128OfBytesLE bs 32) ∗
       ptsToU128 (p + 48#64) dq (word128OfBytesLE bs 48) ∗
       ptsToU128 (p + 64#64) dq (word128OfBytesLE bs 64) ∗
       ptsToU128 (p + 80#64) dq (word128OfBytesLE bs 80) ∗
       ptsToU128 (p + 96#64) dq (word128OfBytesLE bs 96) ∗
       ptsToU128 (p + 112#64) dq (word128OfBytesLE bs 112)) := by
  have hl1 : (bs.take 64).length = 64 := by simp [hlen]
  have hl2 : (bs.drop 64).length = 64 := by simp [hlen]
  conv_lhs => rw [← List.take_append_drop 64 bs]
  rw [ptsTo_append (by omega), hl1,
      ptsTo_split64_quadQ p dq _ hl1,
      ptsTo_split64_quadQ (p + 64#64) dq _ hl2]
  have hwt (off : Nat) (ho : off + 16 ≤ 64) :
      word128OfBytesLE (bs.take 64) off = word128OfBytesLE bs off :=
    word128_eq_of_slice_eq (by omega) (by omega)
      (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)])
  have hwd (off : Nat) (ho : off + 16 ≤ 64) :
      word128OfBytesLE (bs.drop 64) off = word128OfBytesLE bs (64 + off) :=
    word128_eq_of_slice_eq (by omega) (by omega) (by rw [List.drop_drop])
  rw [hwt 0 (by decide), hwt 16 (by decide), hwt 32 (by decide), hwt 48 (by decide),
      hwd 0 (by decide), hwd 16 (by decide), hwd 32 (by decide), hwd 48 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsTo_split112_7Q (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 112) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16) ∗
       ptsToU128 (p + 32#64) dq (word128OfBytesLE bs 32) ∗
       ptsToU128 (p + 48#64) dq (word128OfBytesLE bs 48) ∗
       ptsToU128 (p + 64#64) dq (word128OfBytesLE bs 64) ∗
       ptsToU128 (p + 80#64) dq (word128OfBytesLE bs 80) ∗
       ptsToU128 (p + 96#64) dq (word128OfBytesLE bs 96)) := by
  have hl1 : (bs.take 64).length = 64 := by simp [hlen]
  have hl2a : ((bs.drop 64).take 32).length = 32 := by simp [hlen]
  have hl2b : ((bs.drop 64).drop 32).length = 16 := by simp [hlen]
  conv_lhs => rw [← List.take_append_drop 64 bs]
  rw [ptsTo_append (by simp [hlen]), hl1, ptsTo_split64_quadQ p dq _ hl1]
  conv_lhs => enter [2]; rw [← List.take_append_drop 32 (bs.drop 64),
    ptsTo_append (by rw [hl2a, hl2b]; decide), hl2a,
    ptsTo_split32_pairQ (p + 64#64) dq _ hl2a]
  have hwt (off : Nat) (ho : off + 16 ≤ 64) :
      word128OfBytesLE (bs.take 64) off = word128OfBytesLE bs off :=
    word128_eq_of_slice_eq (by omega) (by omega)
      (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)])
  have hwd (off : Nat) (ho : off + 16 ≤ 32) :
      word128OfBytesLE ((bs.drop 64).take 32) off = word128OfBytesLE bs (64 + off) :=
    word128_eq_of_slice_eq (by omega) (by omega)
      (by rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop])
  have hlast : ptsTo (p + 64#64 + 32#64) dq ((bs.drop 64).drop 32) =
      ptsToU128 (p + 96#64) dq (word128OfBytesLE bs 96) := by
    unfold ptsToU128
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        List.drop_drop, show 64 + 32 = 96 from rfl,
        List.take_of_length_le (by simp [hlen]), BitVec.add_assoc]; rfl
  rw [hwt 0 (by decide), hwt 16 (by decide), hwt 32 (by decide), hwt 48 (by decide),
      hwd 0 (by decide), hwd 16 (by decide), hlast]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem simdRev64_8_pair (w0 w1 : BitVec 64) :
    leBytes128 (AtomSep.Pure.simdRev64_8 (word128OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0)) =
      toBEBytes 8 w0 ++ toBEBytes 8 w1 := by
  have hv : word128OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0 = w1 ++ w0 := by
    rw [← AtomSep.Pure.leBytes128_append w1 w0, AtomSep.Pure.word128OfBytesLE_leBytes128]
  rw [hv]
  have hrev : AtomSep.Pure.simdRev64_8 (w1 ++ w0) = Arm64.rev64 w1 ++ Arm64.rev64 w0 := by
    apply AtomSep.Pure.eq_of_lane8_eq; intro i hi
    rw [AtomSep.Pure.lane8_simdRev64_8 _ hi]
    interval_cases i <;> (simp only [AtomSep.Pure.lane8, Arm64.rev64]; bv_solve)
  rw [hrev, AtomSep.Pure.leBytes128_append,
      leBytes64_rev64_eq_toBEBytes_8, leBytes64_rev64_eq_toBEBytes_8]

private theorem sha512State_rev64_quad (st : List.Vector (BitVec 64) 8) :
    let s := sha512StateBytes st
    (leBytes128 (AtomSep.Pure.simdRev64_8 (word128OfBytesLE s 0)) ++
     leBytes128 (AtomSep.Pure.simdRev64_8 (word128OfBytesLE s 16))) ++
    (leBytes128 (AtomSep.Pure.simdRev64_8 (word128OfBytesLE s 32)) ++
     leBytes128 (AtomSep.Pure.simdRev64_8 (word128OfBytesLE s 48))) =
      st.toList.flatMap (toBEBytes 8) := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hl; done)
  dsimp only
  have hsb : sha512StateBytes ⟨[w0, w1, w2, w3, w4, w5, w6, w7], hl⟩ =
      (leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3) ++
      (leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7) := by
    simp [sha512StateBytes, List.append_assoc]
  rw [hsb]
  have hp (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := rfl
  have h0 : word128OfBytesLE ((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3) ++
      (leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7)) 0 =
      word128OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0 :=
    word128_eq_of_slice_eq (by simp [hp]) (by simp [hp]) (by
      rw [List.drop_zero, List.drop_zero, List.append_assoc, List.append_assoc,
          List.take_append_of_le_length (by rw [hp])])
  have h16 : word128OfBytesLE ((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3) ++
      (leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7)) 16 =
      word128OfBytesLE (leBytes64 w2 ++ leBytes64 w3) 0 :=
    word128_eq_of_slice_eq (by simp [hp]) (by simp [hp]) (by
      rw [List.drop_zero, List.append_assoc, List.append_assoc,
          List.drop_append_of_le_length (by rw [hp]), List.drop_eq_nil_of_le (by rw [hp]),
          List.nil_append, List.take_append_of_le_length (by rw [hp])])
  have h32 : word128OfBytesLE ((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3) ++
      (leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7)) 32 =
      word128OfBytesLE (leBytes64 w4 ++ leBytes64 w5) 0 :=
    word128_eq_of_slice_eq (by simp [hp]) (by simp [hp]) (by
      rw [List.drop_zero, List.append_assoc, List.drop_append_of_le_length (by simp [hp]),
          List.drop_eq_nil_of_le (by simp [hp]), List.nil_append,
          List.take_append_of_le_length (by rw [hp])])
  have h48 : word128OfBytesLE ((leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3) ++
      (leBytes64 w4 ++ leBytes64 w5) ++ (leBytes64 w6 ++ leBytes64 w7)) 48 =
      word128OfBytesLE (leBytes64 w6 ++ leBytes64 w7) 0 :=
    word128_eq_of_slice_eq (by simp [hp]) (by simp [hp]) (by
      rw [List.drop_zero, List.drop_append_of_le_length (by simp [hp]),
          List.drop_eq_nil_of_le (by simp [hp]), List.nil_append])
  rw [h0, h16, h32, h48, simdRev64_8_pair, simdRev64_8_pair, simdRev64_8_pair, simdRev64_8_pair]
  simp [List.append_assoc]

private theorem add_carry_no_overflow {a b : Nat} (h : a + b < 2 ^ 64) :
    (if ConditionHolds CondCode.CC (AtomSep.addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true
     then 0#64 else 0#64 + 1#64) = 0#64 := by
  rw [AtomSep.conditionHolds_CC_addPState]
  have ha : a < 2 ^ 64 := by omega
  have hb : b < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, h, decide_true, ↓reduceIte]

private theorem ct_eq_ret_to_bool (b : Bool) :
    BitVec.zeroExtend 64
      (if ConditionHolds CondCode.EQ
          (AtomSep.logicalPState (BitVec.truncate 32 (if b then 1#64 else 0#64) &&& 255#32)) = true
       then 0#32 else 0#32 + 1#32) =
    if b then 1#64 else 0#64 := by
  cases b <;> decide

private theorem ret_pure_frame {P Q R : SepProp} {φ : Prop} (hφ : φ) (h : P ⊢ Q ∗ R) :
    P ⊢ (⌜φ⌝ ∗ Q) ∗ R :=
  Entails.trans h (AtomSep.sepConj_mono_left R (pure_sepConj_intro_left hφ Entails.rfl))

private theorem ret_pure2_frame {P Q1 Q2 R : SepProp} (X : SepProp) {φ ψ : Prop}
    (hφ : φ) (hψ : ψ) (h : P ⊢ X ∗ Q1 ∗ Q2 ∗ R) :
    P ⊢ (⌜φ⌝ ∗ (⌜ψ⌝ ∗ Q1) ∗ Q2) ∗ R :=
  Entails.trans h (Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.affine_elim X)) (by
    rw [AtomSep.emp_sepConj]
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left R (pure_sepConj_intro_left hφ Entails.rfl))
    refine Entails.trans ?_ (AtomSep.sepConj_mono_left R
      (AtomSep.sepConj_mono_left Q2 (pure_sepConj_intro_left hψ Entails.rfl)))
    sep_perm))

private theorem ir_pack5_reaches {fn : VDec.IR.IRFn} {callees : CalleeEnv} {spec : AbiSpec}
    {ab : VDec.IR.AllocaId → BitVec 64} {args : List VDec.IR.Val}
    (h : ∀ v0 v1 v2 v3 v4 : BitVec 64,
      let vargs : List VDec.IR.Val := [.i64 v0, .i64 v1, .i64 v2, .i64 v3, .i64 v4]
      IRReaches fn callees ab
        (fun rv => abiCallPost spec vargs 1 rv ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        fn.entry vargs
        (abiCallPre spec 5 vargs ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        (tailPost := abiCallPost spec vargs 1)) :
    IRReaches fn callees ab
      (fun rv => abiCallPost spec args 1 rv ∗ VDec.IR.allocasUninit ab fn.allocas 0)
      fn.entry args
      (abiCallPre spec 5 args ∗ VDec.IR.allocasUninit ab fn.allocas 0)
      (tailPost := abiCallPost spec args 1) := by
  cases hp : VDec.Lift.packArgsAux default 0 5 args with
  | none =>
    change IRReaches fn callees ab _ fn.entry args
      (Option.elim (VDec.Lift.packArgsAux default 0 5 args) ⌜False⌝ spec.pre ∗ _) _
    rw [hp]; exact IRReaches.pure_left fun hf => False.elim hf
  | some rb =>
    rcases args with _ | ⟨a0, r0⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases a0 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r0 with _ | ⟨a1, r1⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases a1 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r1 with _ | ⟨a2, r2⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases a2 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r2 with _ | ⟨a3, r3⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases a3 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r3 with _ | ⟨a4, r4⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases a4 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r4 with _ | ⟨_, _⟩; · exact h _ _ _ _ _
    simp [VDec.Lift.packArgsAux] at hp

/-! ## 2. `P001` `PublicKey::verify_signature_for_multipart_message` via VDec (`0-sorry`) -/

private def verifySigMultipartCallees {pl : LinkPlacement}
    (Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop) (sha512Inv : SepProp) : CalleeEnv :=
  calleeEnvOfList pl protoVerifySigMultipartMachCFG.symSigs [
    fun s => ∃ inPtr sretPtr a,
      s = abiCallSpecSret 1 0 (scalarModVecCallSpec 2048 inPtr sretPtr a),
    fun s => ∃ inPtr sretPtr dq a,
      s = abiCallSpecSret 1 0 (scalarWideVecCallSpec 4096 inPtr sretPtr dq a),
    fun s => ∃ uPtr sretPtr dqU u sign,
      s = abiCallSpecSret 2 0 (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign),
    fun s => ∃ ptPtr sretPtr dq pt P,
      s = abiCallSpecSret 1 0 (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P),
    fun s => ∃ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      s = abiCallSpecSret 3 0 (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b),
    fun s => ∃ stPtr blkPtr dqBlk st n bs,
      s = abiCallSpec 3 0 (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs),
    fun s => ∃ ptPtr sretPtr pt P,
      s = abiCallSpecSret 1 0 (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P),
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun s => s = abiCallSpec 3 1 memsetUninitSpec,
    fun s => ∃ ptrA ptrB dqA dqB bsA bsB,
      s = abiCallSpec 2 1 (ctEq32Spec ptrA ptrB dqA dqB bsA bsB),
    fun _ => False
  ]

private theorem verify_sig_multipart_callees_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop} (sha512Inv : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    VDec.Lift.CalleeAbiEnv onExit publicKeyVerifySigMultipartAtom pl ctx 8192
      protoVerifySigMultipartMachCFG.symSigs
      (verifySigMultipartCallees (pl := pl) Rep sha512Inv)
      protoVerifySigMultipartMachCFG.sretSyms := by
  have hcode_ct : ctx ⊢ CodeAtomLoaded ctEqAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hnoVen : ∀ r, r ∈ publicKeyVerifySigMultipartAtom.relocs →
      r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26 →
      pl.veneerAt publicKeyVerifySigMultipartAtom.id r.offset = none :=
    fun r _ _ => hpl.no_veneers publicKeyVerifySigMultipartAtom.id r.offset
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 =>
    cases h
    exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨inPtr, sretPtr, a, hs⟩ =>
        ⟨scalarModVecCallSpec 2048 inPtr sretPtr a, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [scalarModVecCallSpec]; decide, hscalarMod inPtr sretPtr a⟩
  | 1 =>
    cases h
    exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨inPtr, sretPtr, dq, a, hs⟩ =>
        ⟨scalarWideVecCallSpec 4096 inPtr sretPtr dq a, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [scalarWideVecCallSpec]; decide, hscalarWide inPtr sretPtr dq a⟩
  | 2 =>
    cases h
    exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨uPtr, sretPtr, dqU, u, sign, hs⟩ =>
        ⟨montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [montToEdRelCallSpec]; decide, hmont uPtr sretPtr dqU u sign⟩
  | 3 =>
    cases h
    exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨ptPtr, sretPtr, dq, pt, P, hs⟩ =>
        ⟨edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [edCompressRelCallSpec]; decide, hcompress ptPtr sretPtr dq pt P⟩
  | 4 =>
    cases h
    exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨aPtr, ptPtr, bPtr, sretPtr, dqA, dqPt, dqB, a, pt, P, b, hs⟩ =>
        ⟨edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [edDsmbRelCallSpec]; decide,
          hdsmb aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b⟩
  | 5 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨stPtr, blkPtr, dqBlk, st, n, bs, hs⟩ =>
        ⟨sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs, hs,
          ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [sha512CompressBlocksCallSpec]; decide,
          hsha512 stPtr blkPtr dqBlk st n bs⟩
  | 6 =>
    cases h
    exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨ptPtr, sretPtr, pt, P, hs⟩ =>
        ⟨edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
          by dsimp [edNegRelCallSpec]; decide, hneg ptPtr sretPtr pt P⟩
  | 7 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨dq, srcBs, hs⟩ =>
        ⟨memcpyUninitSpec dq srcBs, hs, {}, by dsimp [memcpyUninitSpec]; decide, hmemcpy dq srcBs⟩
  | 8 =>
    cases h
    exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ hs => ⟨memsetUninitSpec, hs, {}, by dsimp [memsetUninitSpec]; decide, hmemset⟩
  | 9 =>
    cases h
    exact calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk)
      fun _ ⟨ptrA, ptrB, dqA, dqB, bsA, bsB, hs⟩ =>
        ⟨ctEq32Spec ptrA ptrB dqA dqB bsA bsB, hs, {}, by dsimp [ctEq32Spec]; decide,
          ct_eq_32_atom_ok ptrA ptrB dqA dqB bsA bsB hpl hcode_ct hbb⟩
  | 10 => cases h; exact calleeEntryOk_data
  | _ + 11 => cases h

set_option maxHeartbeats 1600000 in
/-- `publicKeyVerifySigMultipartAtom` (`P001`) satisfies `publicKeyVerifySigMultipart1Spec`
(`0-sorry`, via `ProtoVerifySigMultipartDecomp`). -/
theorem public_key_verify_sig_multipart1_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (sha512Inv : SepProp)
    (pkPtr partsPtr msgPtr sigPtr : BitVec 64) (dqPk dqParts dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr publicKeyVerifySigMultipartAtom.id) ctx
      (publicKeyVerifySigMultipart1Spec sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs) := by
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigMultipartAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hiv : ctx ⊢ ptsTo (pl.atomAddr sha512IvRoAtom.id) .discarded (sha512StateBytes sha512IV) :=
    Entails.trans (Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)) (roData_sha512IV_ptsTo pl)
  let baseSpec := publicKeyVerifySigMultipart1Spec sha512Inv pkPtr partsPtr msgPtr sigPtr
    dqPk dqParts dqMsg dqSig pk msgBs sigBs
  let specCtx : AbiSpec :=
    { stackNeed := baseSpec.stackNeed, pre := fun rb => ctx ∗ baseSpec.pre rb, post := baseSpec.post }
  refine abiCallOk_conseq_ctx (spec := specCtx)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    publicKeyVerifySigMultipartAtom protoVerifySigMultipartMachCFG
    protoVerifySigMultipartHints protoVerifySigMultipartIR
    (verifySigMultipartCallees (pl := pl) Rep sha512Inv) specCtx 5 1 8192
    hcode protoVerifySigMultipart_decompiled protoVerifySigMultipart_all64
    rfl rfl rfl (hstack := rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩
    (verify_sig_multipart_callees_ok sha512Inv hpl hcore hmemcpy hmemset hsha512 hmont
      hcompress hneg hscalarWide hscalarMod hdsmb hbb)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by decide))
  intro ab args hab
  refine ir_pack5_reaches fun v0 v1 v2 v3 v4 => ?_
  ir_abi_simp
  dsimp only [VDec.IR.allocasUninit, protoVerifySigMultipartIR, specCtx, baseSpec,
    publicKeyVerifySigMultipart1Spec, PublicKeyAt]
  ir_pure_left ⟨hx0, hx1, hx2, hx3, hx4, hparts_bnd, hmsg_max, hsig_max, hmsg_bnd, hsig_bnd⟩
  ir_pure_left hpk_bnd
  subst v0 v1 v2 v3 v4
  have hab0_bnd : (ab 0).toNat + 1152 ≤ 2 ^ 64 := by
    have h := (hab.1 0 1152 (by simp [protoVerifySigMultipartIR])).2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  have hab0_al8 : (ab 0).toNat % 8 = 0 := hab.align8 (i := 0) (off := 0) rfl (by decide)
  have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  -- B0: sigLen == 64 check
  ir_blk protoVerifySigMultipart_ir_0
  ir_branch_bv hne64
  · -- sigLen != 64 -> B15 -> ret 0
    have hsig_ne64 : sigBs.length ≠ 64 := by
      intro h64; rw [h64] at hne64; simp at hne64
    have hpure_f : publicKeyVerifySigPure pk msgBs sigBs = false := by
      unfold publicKeyVerifySigPure; simp [beq_eq_false_iff_ne.mpr hsig_ne64]
    ir_blk protoVerifySigMultipart_ir_15
    rw [hpure_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ret_pure2_frame ctx rfl hpk_bnd ?_; sep_cancel
  · -- sigLen == 64 -> B1
    have hsig64 : sigBs.length = 64 := by
      rw [bne_eq_false_iff_eq] at hne64
      have := congrArg BitVec.toNat hne64
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
    have hsig_split : sigBs = sigBs.take 32 ++ (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8] := by
      have h1 := List.take_append_drop 32 sigBs
      have h2 := List.take_append_drop 31 (sigBs.drop 32)
      have hlast : (sigBs.drop 32).drop 31 = [sigBs.getD 63 0#8] := by
        rw [List.drop_drop, show 32 + 31 = 63 from rfl]
        have hlen1 : (sigBs.drop 63).length = 1 := by simp [hsig64]
        rcases h : sigBs.drop 63 with _ | ⟨b, _ | _⟩
        · simp [h] at hlen1
        · congr 1
          have hg := congrArg (fun l => l.getD 0 0#8) h
          simp [List.getD_eq_getElem?_getD, List.getElem?_drop] at hg; exact hg.symm
        · simp [h] at hlen1
      rw [hlast] at h2; rw [← h2] at h1; simpa [List.append_assoc] using h1.symm
    have hsig63_pts : ptsTo sigPtr dqSig sigBs =
        (ptsTo sigPtr dqSig (sigBs.take 32) ∗
         ptsTo (sigPtr + 32#64) dqSig ((sigBs.drop 32).take 31) ∗
         ptsToU8 (sigPtr + 63#64) dqSig (sigBs.getD 63 0#8)) := by
      conv_lhs => rw [hsig_split]
      unfold ptsToU8
      rw [ptsTo_append (by simp [hsig64]), ptsTo_append (by simp [hsig64])]
      simp [hsig64, sepConj_assoc]
    ir_sep_rw [hsig63_pts, ptsTo_split32_pairQ pkPtr dqPk pk.bytes.toList hpk_len]
    ir_alloca_split (ab 0), [8, 8, 32, 160, 160, 32, 160, 208, 32, 168, 40, 144]
    ir_blk protoVerifySigMultipart_ir_1
    have hpk_rejoin : (ptsToU128 (ab 0 + 16#64) .full (word128OfBytesLE pk.bytes.toList 0) ∗
        ptsToU128 (ab 0 + 32#64) .full (word128OfBytesLE pk.bytes.toList 16)) =
        ptsTo (ab 0 + 16#64) .full pk.bytes.toList := by
      rw [ptsTo_split32_pairQ (ab 0 + 16#64) .full pk.bytes.toList hpk_len,
          BitVec.add_assoc, show (16#64 : BitVec 64) + 16#64 = 32#64 from rfl]
    ir_sep_rw [hpk_rejoin]
    obtain ⟨hsign_tr, hsign_le1⟩ := lsr7_sign_eq (sigBs.getD 63 0#8)
    have h16_bnd : (ab 0 + 16#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    have h800_al : (ab 0 + 800#64).toNat % 8 = 0 := by bv_omega
    have h800_168 : (ab 0 + 800#64).toNat + 168 ≤ 2 ^ 64 := by bv_omega
    ir_call (montToEdRelCallSpec Rep 4096 (ab 0 + 16#64) (ab 0 + 800#64) .full
      pk.bytes ((sigBs.getD 63 0#8) >>> 7))
    swap; · exact ⟨rfl, hsign_tr, hsign_le1, rfl, h16_bnd, h800_al, h800_168⟩
    cases hlift : montLiftEd pk.bytes ((sigBs.getD 63 0#8) >>> 7) with
    | none =>
      dsimp only [MontToEdRelOutOwn]
      ir_steps
      ir_branch_bv htag_ne1
      · have hpure_f : publicKeyVerifySigPure pk msgBs sigBs = false := by
          unfold publicKeyVerifySigPure; rw [hlift]; split <;> rfl
        ir_blk protoVerifySigMultipart_ir_16
        ir_alloca_reclaim (ab 0)
        ir_sep_rw [← hsig63_pts, ← ptsTo_split32_pairQ pkPtr dqPk pk.bytes.toList hpk_len]
        ir_blk protoVerifySigMultipart_ir_17
        rw [hpure_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine ret_pure2_frame ctx rfl hpk_bnd ?_; sep_cancel
      · exfalso; simp at htag_ne1
    | some Apt =>
      dsimp only [MontToEdRelOutOwn]
      ir_exists pt; ir_pure_left hRepA
      ir_steps
      ir_branch_bv htag_ne1
      · exfalso; simp at htag_ne1
      · -- B2: copy Apt to ab 0 + 48 and ab 0 + 208, compress to ab 0 + 368, check sig[63]&0x7f < 32
        have hpt_len : pt.toList.length = 160 := pt.toList_length
        ir_sep_rw [ptsTo_split160_10Q (ab 0 + 800#64 + 8#64) .full pt.toList hpt_len]
        ir_blk protoVerifySigMultipart_ir_2
        have hjoin_48 : (ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE pt.toList 0) ∗
            ptsToU128 (ab 0 + 64#64) .full (word128OfBytesLE pt.toList 16) ∗
            ptsToU128 (ab 0 + 80#64) .full (word128OfBytesLE pt.toList 32) ∗
            ptsToU128 (ab 0 + 96#64) .full (word128OfBytesLE pt.toList 48) ∗
            ptsToU128 (ab 0 + 112#64) .full (word128OfBytesLE pt.toList 64) ∗
            ptsToU128 (ab 0 + 128#64) .full (word128OfBytesLE pt.toList 80) ∗
            ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE pt.toList 96) ∗
            ptsToU128 (ab 0 + 160#64) .full (word128OfBytesLE pt.toList 112) ∗
            ptsToU128 (ab 0 + 176#64) .full (word128OfBytesLE pt.toList 128) ∗
            ptsToU128 (ab 0 + 192#64) .full (word128OfBytesLE pt.toList 144)) =
            ptsTo (ab 0 + 48#64) .full pt.toList := by
          rw [ptsTo_split160_10Q (ab 0 + 48#64) .full pt.toList hpt_len]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hjoin_208 : (ptsToU128 (ab 0 + 208#64) .full (word128OfBytesLE pt.toList 0) ∗
            ptsToU128 (ab 0 + 224#64) .full (word128OfBytesLE pt.toList 16) ∗
            ptsToU128 (ab 0 + 240#64) .full (word128OfBytesLE pt.toList 32) ∗
            ptsToU128 (ab 0 + 256#64) .full (word128OfBytesLE pt.toList 48) ∗
            ptsToU128 (ab 0 + 272#64) .full (word128OfBytesLE pt.toList 64) ∗
            ptsToU128 (ab 0 + 288#64) .full (word128OfBytesLE pt.toList 80) ∗
            ptsToU128 (ab 0 + 304#64) .full (word128OfBytesLE pt.toList 96) ∗
            ptsToU128 (ab 0 + 320#64) .full (word128OfBytesLE pt.toList 112) ∗
            ptsToU128 (ab 0 + 336#64) .full (word128OfBytesLE pt.toList 128) ∗
            ptsToU128 (ab 0 + 352#64) .full (word128OfBytesLE pt.toList 144)) =
            ptsTo (ab 0 + 208#64) .full pt.toList := by
          rw [ptsTo_split160_10Q (ab 0 + 208#64) .full pt.toList hpt_len]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ir_sep_rw [hjoin_48, hjoin_208]
        have h48_al : (ab 0 + 48#64).toNat % 8 = 0 := by bv_omega
        have h48_160 : (ab 0 + 48#64).toNat + 160 ≤ 2 ^ 64 := by bv_omega
        have h368_32 : (ab 0 + 368#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
        ir_call (edCompressRelCallSpec Rep 4096 (ab 0 + 48#64) (ab 0 + 368#64) .full pt Apt)
        swap; · exact ⟨rfl, rfl, hRepA, h48_al, h48_160, h368_32⟩
        ir_steps
        ir_branch_bv hge32
        · have hm60 := mask60_of_ge32 hge32
          have hpure_f : publicKeyVerifySigPure pk msgBs sigBs = false := by
            unfold publicKeyVerifySigPure
            rw [show (sigBs.length == 64) = true by simp [hsig64], hm60]; rfl
          have hcapA_len : (encodeEd Apt).length = 32 := by
            unfold encodeEd; simp [VerifiedLibraries.Common.natToLeBytes]
          have hdem_capA : ptsTo (ab 0 + 368#64) .full (encodeEd Apt) ⊢ |==> ptsToUninit (ab 0 + 368#64) 32 := by
            rw [← hcapA_len]; exact AtomSep.ptsTo_uninit_of_full _ _
          ir_sep_apply hdem_capA
          ir_sep_rw [← ptsTo_split160_10Q (ab 0 + 800#64 + 8#64) .full pt.toList hpt_len]
          have hdem_pt808 : ptsTo (ab 0 + 800#64 + 8#64) .full pt.toList ⊢ |==> ptsToUninit (ab 0 + 808#64) 160 := by
            rw [BitVec.add_assoc, show (800#64 : BitVec 64) + 8#64 = 808#64 from rfl]
            simpa [hpt_len] using AtomSep.ptsTo_uninit_of_full (ab 0 + 808#64) pt.toList
          ir_sep_apply hdem_pt808
          ir_blk protoVerifySigMultipart_ir_16
          ir_alloca_reclaim (ab 0)
          ir_sep_rw [← hsig63_pts, ← ptsTo_split32_pairQ pkPtr dqPk pk.bytes.toList hpk_len]
          ir_blk protoVerifySigMultipart_ir_17
          rw [hpure_f]; simp only [Bool.false_eq_true, ↓reduceIte]
          refine ret_pure2_frame ctx rfl hpk_bnd ?_; sep_cancel
        · have hm60 := mask60_of_lt32 hge32
          -- B3: store clamped byte at ab 0 + 4, neg Apt -> ab 0 + 400, init SHA-512 state & capR||capA
          ir_alloca_reclaim (ab 0 + 800#64), 352
          ir_alloca_split (ab 0 + 560#64), [32, 32, 63, 1, 64, 16]
          have hiv_dup : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr sha512IvRoAtom.id) .discarded (sha512StateBytes sha512IV) :=
            Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hiv)
          ir_sep_apply hiv_dup
          ir_sep_rw [ptsTo_split64_quadQ (pl.atomAddr sha512IvRoAtom.id) .discarded
              (sha512StateBytes sha512IV) (sha512StateBytes_length sha512IV)]
          have hcapR_len : (sigBs.take 32).length = 32 := by simp [hsig64]
          have hcapA_len : (encodeEd Apt).length = 32 := by
            unfold encodeEd; simp [VerifiedLibraries.Common.natToLeBytes]
          ir_sep_rw [ptsTo_split32_pairQ sigPtr dqSig (sigBs.take 32) hcapR_len,
            ptsTo_split32_pairQ (ab 0 + 368#64) .full (encodeEd Apt) hcapA_len]
          -- Split u64 at ab 0 into two u32s so store W32 at ab 0 + 4 steps cleanly
          have hu64_0 : ptsToU64 (ab 0) .full 0#64 =
              (ptsToU32 (ab 0) .full 0#32 ∗ ptsToU32 (ab 0 + 4#64) .full 0#32) := by
            unfold ptsToU64 ptsToU32
            rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 from rfl,
                ptsTo_append (by decide)]; rfl
          ir_sep_rw [hu64_0]
          ir_blk protoVerifySigMultipart_ir_3
          have h208_al : (ab 0 + 208#64).toNat % 8 = 0 := by bv_omega
          have h208_160 : (ab 0 + 208#64).toNat + 160 ≤ 2 ^ 64 := by bv_omega
          have h400_al : (ab 0 + 400#64).toNat % 8 = 0 := by bv_omega
          have h400_160 : (ab 0 + 400#64).toNat + 160 ≤ 2 ^ 64 := by bv_omega
          ir_call (edNegRelCallSpec Rep 2048 (ab 0 + 208#64) (ab 0 + 400#64) pt Apt)
          swap; · exact ⟨rfl, rfl, hRepA, h208_al, h208_160, h400_al, h400_160⟩
          ir_exists ptNeg; ir_pure_left hRepNeg
          have hsym10 : (verifySigMultipartCallees (pl := pl) Rep sha512Inv).symAddr 10 =
              pl.atomAddr sha512IvRoAtom.id := by
            simp [verifySigMultipartCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs,
              protoVerifySigMultipartMachCFG, sha512IvRoAtom]; rfl
          ir_steps
          rw [hsym10]
          ir_steps
          ir_branch_bv hparts0
          · exfalso; simp at hparts0
          · -- B4 -> B6
            ir_sep_apply (AtomSep.affine_elim (ptsToU128 (pl.atomAddr sha512IvRoAtom.id) .discarded
              (word128OfBytesLE (sha512StateBytes sha512IV) 0)))
            ir_sep_apply (AtomSep.affine_elim (ptsToU128 (pl.atomAddr sha512IvRoAtom.id + 16#64) .discarded
              (word128OfBytesLE (sha512StateBytes sha512IV) 16)))
            ir_sep_apply (AtomSep.affine_elim (ptsToU128 (pl.atomAddr sha512IvRoAtom.id + 32#64) .discarded
              (word128OfBytesLE (sha512StateBytes sha512IV) 32)))
            ir_sep_apply (AtomSep.affine_elim (ptsToU128 (pl.atomAddr sha512IvRoAtom.id + 48#64) .discarded
              (word128OfBytesLE (sha512StateBytes sha512IV) 48)))
            ir_blk protoVerifySigMultipart_ir_4
            have hparts_pair : ptsTo partsPtr dqParts
                (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) =
                (ptsToU64 partsPtr dqParts msgPtr ∗
                 ptsToU64 (partsPtr + 8#64) dqParts (BitVec.ofNat 64 msgBs.length)) := by
              unfold ptsToU64; rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]; rfl
            have hcapRA : (ptsToU128 (ab 0 + 560#64) .full (word128OfBytesLE (sigBs.take 32) 0) ∗
                ptsToU128 (ab 0 + 576#64) .full (word128OfBytesLE (sigBs.take 32) 16) ∗
                ptsToU128 (ab 0 + 592#64) .full (word128OfBytesLE (encodeEd Apt) 0) ∗
                ptsToU128 (ab 0 + 608#64) .full (word128OfBytesLE (encodeEd Apt) 16)) =
                ptsTo (ab 0 + 560#64) .full (sigBs.take 32 ++ encodeEd Apt) := by
              rw [ptsTo_append (by omega), hcapR_len,
                  ptsTo_split32_pairQ (ab 0 + 560#64) .full (sigBs.take 32) hcapR_len,
                  ptsTo_split32_pairQ (ab 0 + 560#64 + 32#64) .full (encodeEd Apt) hcapA_len]
              simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
            have hiv_st : (ptsToU128 (ab 0 + 688#64) .full (word128OfBytesLE (sha512StateBytes sha512IV) 0) ∗
                ptsToU128 (ab 0 + 704#64) .full (word128OfBytesLE (sha512StateBytes sha512IV) 16) ∗
                ptsToU128 (ab 0 + 720#64) .full (word128OfBytesLE (sha512StateBytes sha512IV) 32) ∗
                ptsToU128 (ab 0 + 736#64) .full (word128OfBytesLE (sha512StateBytes sha512IV) 48)) =
                ptsTo (ab 0 + 688#64) .full (sha512StateBytes sha512IV) := by
              rw [ptsTo_split64_quadQ (ab 0 + 688#64) .full (sha512StateBytes sha512IV)
                (sha512StateBytes_length sha512IV)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
            ir_sep_rw [hcapRA, hiv_st, hparts_pair,
              ← ptsTo_split32_pairQ sigPtr dqSig (sigBs.take 32) hcapR_len,
              ← ptsTo_split32_pairQ (ab 0 + 368#64) .full (encodeEd Apt) hcapA_len,
              ← hsig63_pts, ← ptsTo_split32_pairQ pkPtr dqPk pk.bytes.toList hpk_len]
            ir_blk protoVerifySigMultipart_ir_6
            -- Shared continuation from B12 -> B13/B14 -> B17
            set data := sigBs.take 32 ++ encodeEd Apt ++ msgBs
            have hdata_len : data.length = 64 + msgBs.length := by
              simp [data, hcapR_len, hcapA_len]; omega
            set nblk := data.length / 128
            set rem := data.drop (128 * nblk)
            set stMid := (chunks128 nblk (data.take (128 * nblk))).foldl sha512CompressState sha512IV
            have hrem_len : rem.length = data.length % 128 := by simp [rem, nblk]; omega
            have hrem_lt : rem.length < 128 := by omega
            have hdata_eq : 128 * nblk + rem.length = data.length := by omega
            have hnblk_lt : nblk < 2 ^ 55 := by dsimp only [nblk]; omega
            have hfinish_b12 :
                ∀ (bufTail : List (BitVec 8)), bufTail.length = 127 - rem.length →
                IRReaches protoVerifySigMultipartIR
                  (verifySigMultipartCallees (pl := pl) Rep sha512Inv) ab
                  (fun rv => abiCallPost specCtx
                      [.i64 pkPtr, .i64 partsPtr, .i64 1#64, .i64 sigPtr, .i64 (BitVec.ofNat 64 sigBs.length)] 1 rv ∗
                    VDec.IR.allocasUninit ab protoVerifySigMultipartIR.allocas 0) 12 []
                  (ctx ∗
                   ptsToU32 (ab 0) .full 0#32 ∗
                   ptsToU32 (ab 0 + 4#64) .full ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32) ∗
                   ptsToU64 (ab 0 + 8#64) .full sigPtr ∗
                   ptsTo (ab 0 + 16#64) .full pk.bytes.toList ∗
                   ptsTo (ab 0 + 48#64) .full pt.toList ∗
                   ptsToUninit (ab 0 + 208#64) 160 ∗
                   ptsTo (ab 0 + 368#64) .full (encodeEd Apt) ∗
                   ptsTo (ab 0 + 400#64) .full ptNeg.toList ∗
                   ptsTo (ab 0 + 560#64) .full (rem ++ bufTail ++ [BitVec.ofNat 8 rem.length]) ∗
                   ptsTo (ab 0 + 688#64) .full (sha512StateBytes stMid) ∗
                   ptsToU64 (ab 0 + 752#64) .full (BitVec.ofNat 64 nblk) ∗
                   ptsToU64 (ab 0 + 760#64) .full 0#64 ∗
                   ptsToUninit (ab 0 + 768#64) 32 ∗
                   ptsToUninit (ab 0 + 800#64) 352 ∗
                   ptsTo pkPtr dqPk pk.bytes.toList ∗
                   ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
                   ptsTo msgPtr dqMsg msgBs ∗
                   ptsTo sigPtr dqSig sigBs ∗
                   sha512Inv)
                  (tailPost := abiCallPost specCtx
                    [.i64 pkPtr, .i64 partsPtr, .i64 1#64, .i64 sigPtr, .i64 (BitVec.ofNat 64 sigBs.length)] 1) := by
              intro bufTail hbtLen
              set buf128 := rem ++ bufTail ++ [BitVec.ofNat 8 rem.length]
              have hbuf128_len : buf128.length = 128 := by simp [buf128, hbtLen]; omega
              ir_sep_rw [ptsTo_split128_8Q (ab 0 + 560#64) .full buf128 hbuf128_len,
                ptsTo_split64_quadQ (ab 0 + 688#64) .full (sha512StateBytes stMid) (sha512StateBytes_length stMid)]
              have hcnt_pair : (ptsToU64 (ab 0 + 752#64) .full (BitVec.ofNat 64 nblk) ∗
                  ptsToU64 (ab 0 + 760#64) .full 0#64) =
                  ptsToU128 (ab 0 + 752#64) .full (0#64 ++ BitVec.ofNat 64 nblk) := by
                unfold ptsToU64 ptsToU128
                rw [AtomSep.Pure.leBytes128_append, ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]),
                    BitVec.add_assoc]; rfl
              ir_sep_rw [hcnt_pair]
              ir_alloca_split (ab 0 + 800#64), [128, 64, 16, 128, 16]
              -- B12: copies buffer, state, counter to [800..1008); reads byte 927 (= rem.length)
              ir_blk protoVerifySigMultipart_ir_12
              have hq112_b15 : ((leBytes128 (word128OfBytesLE buf128 112)).drop 15).headD 0#8 =
                  BitVec.ofNat 8 rem.length := by
                rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_take, List.drop_drop,
                    show 112 + 15 = 127 from rfl]
                have hlast : buf128.drop 127 = [BitVec.ofNat 8 rem.length] := by
                  dsimp only [buf128]
                  rw [List.drop_append_of_le_length (by simp [hbtLen]; omega),
                      List.drop_eq_nil_of_le (by simp [hbtLen]; omega), List.nil_append]
                rw [hlast]; rfl
              ir_steps
              -- Rejoin buf128 at ab 0 + 800..928, then split at rem.length to store 0x80 and memset zeros
              have hcopy_buf : (ptsToU128 (ab 0 + 800#64) .full (word128OfBytesLE buf128 0) ∗
                  ptsToU128 (ab 0 + 816#64) .full (word128OfBytesLE buf128 16) ∗
                  ptsToU128 (ab 0 + 832#64) .full (word128OfBytesLE buf128 32) ∗
                  ptsToU128 (ab 0 + 848#64) .full (word128OfBytesLE buf128 48) ∗
                  ptsToU128 (ab 0 + 864#64) .full (word128OfBytesLE buf128 64) ∗
                  ptsToU128 (ab 0 + 880#64) .full (word128OfBytesLE buf128 80) ∗
                  ptsToU128 (ab 0 + 896#64) .full (word128OfBytesLE buf128 96) ∗
                  ptsToU128 (ab 0 + 912#64) .full (word128OfBytesLE buf128 112)) =
                  ptsTo (ab 0 + 800#64) .full buf128 := by
                rw [ptsTo_split128_8Q (ab 0 + 800#64) .full buf128 hbuf128_len]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
              have hcopy_st : (ptsToU128 (ab 0 + 928#64) .full (word128OfBytesLE (sha512StateBytes stMid) 0) ∗
                  ptsToU128 (ab 0 + 944#64) .full (word128OfBytesLE (sha512StateBytes stMid) 16) ∗
                  ptsToU128 (ab 0 + 960#64) .full (word128OfBytesLE (sha512StateBytes stMid) 32) ∗
                  ptsToU128 (ab 0 + 976#64) .full (word128OfBytesLE (sha512StateBytes stMid) 48)) =
                  ptsTo (ab 0 + 928#64) .full (sha512StateBytes stMid) := by
                rw [ptsTo_split64_quadQ (ab 0 + 928#64) .full (sha512StateBytes stMid) (sha512StateBytes_length stMid)]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_sep_rw [hcopy_buf, hcopy_st]
              have htail1 : ∃ b0 rest, bufTail ++ [BitVec.ofNat 8 rem.length] = b0 :: rest ∧ rest.length = 127 - rem.length := by
                cases hbt : bufTail with
                | nil => exact ⟨BitVec.ofNat 8 rem.length, [], rfl, by simp [hbt] at hbtLen; omega⟩
                | cons b bs => exact ⟨b, bs ++ [BitVec.ofNat 8 rem.length], rfl, by simp [hbt] at hbtLen; simp; omega⟩
              rcases htail1 with ⟨b0, restTail, htail_eq, hrest_len⟩
              have hbuf_at_pos : ptsTo (ab 0 + 800#64) .full buf128 =
                  (ptsTo (ab 0 + 800#64) .full rem ∗
                   ptsToU8 (ab 0 + 800#64 + BitVec.ofNat 64 rem.length) .full b0 ∗
                   ptsTo (ab 0 + 800#64 + BitVec.ofNat 64 rem.length + 1#64) .full restTail) := by
                dsimp only [buf128]; unfold ptsToU8
                rw [List.append_assoc, htail_eq,
                    ptsTo_append (by simp [hrest_len]; omega),
                    show b0 :: restTail = [b0] ++ restTail from rfl,
                    ptsTo_append (by simp [hrest_len]; omega),
                    List.length_singleton]
              ir_sep_rw [hbuf_at_pos]
              have hdem_rest : ptsTo (ab 0 + 800#64 + BitVec.ofNat 64 rem.length + 1#64) .full restTail ⊢
                  |==> ptsToUninit (ab 0 + 800#64 + BitVec.ofNat 64 rem.length + 1#64) (127 - rem.length) := by
                rw [← hrest_len]; exact AtomSep.ptsTo_uninit_of_full _ _
              ir_sep_apply hdem_rest
              have hrem_z32 : ((BitVec.ofNat 8 rem.length).zeroExtend 32).zeroExtend 64 = BitVec.ofNat 64 rem.length := by
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem.length < 256)]
              have heor64 : BitVec.ofNat 64 rem.length ^^^ 127#64 = BitVec.ofNat 64 (127 - rem.length) := by
                have hz : (BitVec.ofNat 8 rem.length).zeroExtend 64 = BitVec.ofNat 64 rem.length := by
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem.length < 256)]
                rw [← hz]; exact eor127_of_lt128 hrem_lt
              have hpad_bnd : (ab 0 + 800#64 + BitVec.ofNat 64 rem.length + 1#64).toNat + (127 - rem.length) ≤ 2 ^ 64 := by
                bv_omega
              rw [hq112_b15, hrem_z32, show BitVec.ofInt 64 800 = 800#64 from rfl]
              ir_steps
              rw [heor64]
              have h127_toNat : (BitVec.ofNat 64 (127 - rem.length)).toNat = 127 - rem.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              ir_sep_rw [show ptsToUninit (ab 0 + 800#64 + BitVec.ofNat 64 rem.length + 1#64) (127 - rem.length) =
                  ptsToUninit (ab 0 + 800#64 + BitVec.ofNat 64 rem.length + 1#64)
                    (BitVec.ofNat 64 (127 - rem.length)).toNat by rw [h127_toNat]]
              ir_call memsetUninitSpec with msRet
              rw [h127_toNat]
              -- Rejoin ab 0 + 800..928 into rem ++ [0x80] ++ replicate (127 - rem.length) 0#8
              set pad128 := rem ++ [0x80#8] ++ List.replicate (127 - rem.length) 0#8
              have hpad128_len : pad128.length = 128 := by simp [pad128]; omega
              have hpad128_eq : (ptsTo (ab 0 + 800#64) .full rem ∗
                  ptsToU8 (ab 0 + 800#64 + BitVec.ofNat 64 rem.length) .full 0x80#8 ∗
                  ptsTo (ab 0 + 800#64 + BitVec.ofNat 64 rem.length + 1#64) .full (List.replicate (127 - rem.length) 0#8)) =
                  ptsTo (ab 0 + 800#64) .full pad128 := by
                dsimp only [pad128]; unfold ptsToU8
                rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega),
                    List.length_append, List.length_singleton, BitVec.ofNat_add, sepConj_assoc]
                simp only [BitVec.add_assoc]
              have hbuf560_rejoin : (ptsToU128 (ab 0 + 560#64) .full (word128OfBytesLE buf128 0) ∗
                  ptsToU128 (ab 0 + 576#64) .full (word128OfBytesLE buf128 16) ∗
                  ptsToU128 (ab 0 + 592#64) .full (word128OfBytesLE buf128 32) ∗
                  ptsToU128 (ab 0 + 608#64) .full (word128OfBytesLE buf128 48) ∗
                  ptsToU128 (ab 0 + 624#64) .full (word128OfBytesLE buf128 64) ∗
                  ptsToU128 (ab 0 + 640#64) .full (word128OfBytesLE buf128 80) ∗
                  ptsToU128 (ab 0 + 656#64) .full (word128OfBytesLE buf128 96) ∗
                  ptsToU128 (ab 0 + 672#64) .full (word128OfBytesLE buf128 112)) =
                  ptsTo (ab 0 + 560#64) .full buf128 := by
                rw [ptsTo_split128_8Q (ab 0 + 560#64) .full buf128 hbuf128_len]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
              have hst688_rejoin : (ptsToU128 (ab 0 + 688#64) .full (word128OfBytesLE (sha512StateBytes stMid) 0) ∗
                  ptsToU128 (ab 0 + 704#64) .full (word128OfBytesLE (sha512StateBytes stMid) 16) ∗
                  ptsToU128 (ab 0 + 720#64) .full (word128OfBytesLE (sha512StateBytes stMid) 32) ∗
                  ptsToU128 (ab 0 + 736#64) .full (word128OfBytesLE (sha512StateBytes stMid) 48)) =
                  ptsTo (ab 0 + 688#64) .full (sha512StateBytes stMid) := by
                rw [ptsTo_split64_quadQ (ab 0 + 688#64) .full (sha512StateBytes stMid) (sha512StateBytes_length stMid)]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_sep_rw [hpad128_eq, hbuf560_rejoin, hst688_rejoin]
              ir_steps
              -- Shared continuation at B14: given stPre and 112-byte prefix pref112 at ab 0 + 800..912
              have hfinish_b14 :
                  ∀ (stPre : List.Vector (BitVec 64) 8) (pref112 tail16 : List (BitVec 8)),
                    pref112.length = 112 → tail16.length = 16 →
                    sha512CompressState stPre (pref112 ++ sha512BitLen128BE data.length) =
                      sha512FinalizeState stMid rem data.length →
                    IRReaches protoVerifySigMultipartIR
                      (verifySigMultipartCallees (pl := pl) Rep sha512Inv) ab
                      (fun rv => abiCallPost specCtx
                          [.i64 pkPtr, .i64 partsPtr, .i64 1#64, .i64 sigPtr, .i64 (BitVec.ofNat 64 sigBs.length)] 1 rv ∗
                        VDec.IR.allocasUninit ab protoVerifySigMultipartIR.allocas 0) 14
                      [.i64 (BitVec.ofNat 64 nblk), .i64 (BitVec.ofNat 64 rem.length), .i64 0#64]
                      (ctx ∗
                       ptsToU32 (ab 0) .full 0#32 ∗
                       ptsToU32 (ab 0 + 4#64) .full ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32) ∗
                       ptsToU64 (ab 0 + 8#64) .full sigPtr ∗
                       ptsTo (ab 0 + 16#64) .full pk.bytes.toList ∗
                       ptsTo (ab 0 + 48#64) .full pt.toList ∗
                       ptsToUninit (ab 0 + 208#64) 160 ∗
                       ptsTo (ab 0 + 368#64) .full (encodeEd Apt) ∗
                       ptsTo (ab 0 + 400#64) .full ptNeg.toList ∗
                       ptsTo (ab 0 + 560#64) .full buf128 ∗
                       ptsTo (ab 0 + 688#64) .full (sha512StateBytes stMid) ∗
                       ptsToU128 (ab 0 + 752#64) .full (0#64 ++ BitVec.ofNat 64 nblk) ∗
                       ptsToUninit (ab 0 + 768#64) 32 ∗
                       ptsTo (ab 0 + 800#64) .full pref112 ∗
                       ptsTo (ab 0 + 912#64) .full tail16 ∗
                       ptsTo (ab 0 + 928#64) .full (sha512StateBytes stPre) ∗
                       ptsToU128 (ab 0 + 992#64) .full (0#64 ++ BitVec.ofNat 64 nblk) ∗
                       ptsToUninit (ab 0 + 1008#64) 128 ∗
                       ptsToUninit (ab 0 + 1136#64) 16 ∗
                       ptsTo pkPtr dqPk pk.bytes.toList ∗
                       ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
                       ptsTo msgPtr dqMsg msgBs ∗
                       ptsTo sigPtr dqSig sigBs ∗
                       sha512Inv)
                      (tailPost := abiCallPost specCtx
                        [.i64 pkPtr, .i64 partsPtr, .i64 1#64, .i64 sigPtr, .i64 (BitVec.ofNat 64 sigBs.length)] 1) := by
                intro stPre pref112 tail16 hp112 ht16 hfin_eq
                have htail_u64s : ptsTo (ab 0 + 912#64) .full tail16 ⊢
                    |==> (ptsToUninit (ab 0 + 912#64) 8 ∗ ptsToUninit (ab 0 + 920#64) 8) := by
                  have hd := AtomSep.ptsTo_uninit_of_full (ab 0 + 912#64) tail16
                  rw [ht16, ptsToUninit_add (addr := ab 0 + 912#64) (m := 8) (n := 8) (by decide),
                      BitVec.add_assoc] at hd
                  exact hd
                ir_sep_apply htail_u64s
                ir_sep_rw [ptsTo_split112_7Q (ab 0 + 800#64) .full pref112 hp112]
                ir_blk protoVerifySigMultipart_ir_14
                -- Step 1 of B14: store 128-bit BE bit length at 912..928, copy 128 bytes to 1008..1136, call compress512
                have hbl_lo : (BitVec.ofNat 64 nblk <<< 10) |||
                    ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 rem.length))) <<< 3) =
                    BitVec.ofNat 64 (8 * data.length) := by
                  have htr : BitVec.truncate 32 (BitVec.ofNat 64 rem.length) =
                      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 rem.length)) := by
                    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : rem.length < 256)]
                  rw [htr, bitlen512_orr_eq hrem_lt, hdata_eq]
                have hbl_hi : BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 nblk) >>> (54 % 64)) =
                    BitVec.ofNat 64 ((8 * data.length) / 2 ^ 64) := by
                  have hex : BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 nblk) >>> (54 % 64)) =
                      BitVec.extractLsb' 54 64 (0#64 ++ BitVec.ofNat 64 nblk) := by
                    ext i hi; simp [BitVec.getLsbD_ushiftRight, Nat.add_comm]
                  rw [hex, bitlen512_extr_eq (by omega) hrem_lt, hdata_eq]
                have hbe_pair : (ptsToU64 (ab 0 + 912#64) .full (Arm64.rev64 (BitVec.ofNat 64 ((8 * data.length) / 2 ^ 64))) ∗
                    ptsToU64 (ab 0 + 920#64) .full (Arm64.rev64 (BitVec.ofNat 64 (8 * data.length)))) =
                    ptsToU128 (ab 0 + 912#64) .full (word128OfBytesLE (sha512BitLen128BE data.length) 0) := by
                  unfold ptsToU64 ptsToU128 sha512BitLen128BE
                  rw [leBytes64_rev64_eq_toBEBytes_8, leBytes64_rev64_eq_toBEBytes_8,
                      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [toBEBytes_8_length]),
                      List.drop_zero, List.take_of_length_le (by simp [toBEBytes_8_length]),
                      ptsTo_append (by simp [toBEBytes_8_length]), toBEBytes_8_length, BitVec.add_assoc]; rfl
                rw [hbl_lo, hbl_hi]
                ir_sep_rw [hbe_pair]
                ir_steps
                have h1008_b14 :
                    ab 0 + (1008 : BitVec 64) + (16 : BitVec 64) = ab 0 + 1024#64 ∧
                    ab 0 + (1040 : BitVec 64) + 16#64 = ab 0 + 1056#64 ∧
                    ab 0 + BitVec.ofInt 64 1152 + (18446744073709551536 : BitVec 64) = ab 0 + 1072#64 ∧
                    ab 0 + BitVec.ofInt 64 1152 + (18446744073709551536 : BitVec 64) + (16 : BitVec 64) = ab 0 + 1088#64 ∧
                    ab 0 + (1104 : BitVec 64) + 16#64 = ab 0 + 1120#64 := by
                  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
                rw [h1008_b14.1, h1008_b14.2.1, h1008_b14.2.2.2.1, h1008_b14.2.2.1, h1008_b14.2.2.2.2]
                set finalBlk := pref112 ++ sha512BitLen128BE data.length
                have hfblk_len : finalBlk.length = 128 := by simp [finalBlk, hp112, sha512BitLen128BE_length]
                have hfblk_1008 : (ptsToU128 (ab 0 + 1008#64) .full (word128OfBytesLE pref112 0) ∗
                    ptsToU128 (ab 0 + 1024#64) .full (word128OfBytesLE pref112 16) ∗
                    ptsToU128 (ab 0 + 1040#64) .full (word128OfBytesLE pref112 32) ∗
                    ptsToU128 (ab 0 + 1056#64) .full (word128OfBytesLE pref112 48) ∗
                    ptsToU128 (ab 0 + 1072#64) .full (word128OfBytesLE pref112 64) ∗
                    ptsToU128 (ab 0 + 1088#64) .full (word128OfBytesLE pref112 80) ∗
                    ptsToU128 (ab 0 + 1104#64) .full (word128OfBytesLE pref112 96) ∗
                    ptsToU128 (ab 0 + 1120#64) .full (word128OfBytesLE (sha512BitLen128BE data.length) 0)) =
                    ptsTo (ab 0 + 1008#64) .full finalBlk := by
                  dsimp only [finalBlk]
                  rw [ptsTo_append (by simp [hp112, sha512BitLen128BE_length]), hp112,
                      ptsTo_split112_7Q (ab 0 + 1008#64) .full pref112 hp112]
                  have hlast : ptsTo (ab 0 + 1008#64 + 112#64) .full (sha512BitLen128BE data.length) =
                      ptsToU128 (ab 0 + 1120#64) .full (word128OfBytesLE (sha512BitLen128BE data.length) 0) := by
                    unfold ptsToU128
                    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [sha512BitLen128BE_length]),
                        List.drop_zero, List.take_of_length_le (by simp [sha512BitLen128BE_length]),
                        BitVec.add_assoc]; rfl
                  rw [hlast]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
                ir_sep_rw [hfblk_1008]
                have h928_al : (ab 0 + 928#64).toNat % 8 = 0 := by bv_omega
                have h928_64 : (ab 0 + 928#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
                have h1008_128 : (ab 0 + 1008#64).toNat + 128 ≤ 2 ^ 64 := by bv_omega
                ir_call (sha512CompressBlocksCallSpec 4096 sha512Inv (ab 0 + 928#64) (ab 0 + 1008#64)
                  .full stPre 1 finalBlk)
                swap; · exact ⟨rfl, rfl, rfl, by decide, by decide, hfblk_len, h928_al, h928_64,
                  by rw [hfblk_len]; exact h1008_128⟩
                rw [chunks128_one hfblk_len, List.foldl_cons, List.foldl_nil, hfin_eq]
                set stFin := sha512FinalizeState stMid rem data.length
                -- Next in B14: zeroes 927, 1008..1136, copies zeroed 1008..1136 -> 800..928, then loads stFin at 928..992, rev64 -> 1008..1072
                -- Demote [1008..1136) and [800..928) to uninit so ir_steps writes zeros cleanly
                ir_alloca_reclaim (ab 0 + 800#64), 128
                ir_alloca_reclaim (ab 0 + 1008#64), 128
                ir_alloca_split (ab 0 + 800#64), [127, 1]
                ir_sep_rw [ptsTo_split64_quadQ (ab 0 + 928#64) .full (sha512StateBytes stFin) (sha512StateBytes_length stFin)]
                ir_steps
                rw [show ab 0 + (1008 : BitVec 64) + 16#64 = ab 0 + 1024#64 by bv_omega,
                    show ab 0 + 1040#64 + 16#64 = ab 0 + 1056#64 by bv_omega]
                simp +zetaDelta only [VDec.IR.evalSimdTwoRegMiscVal_rev64_16b]
                -- Now ab 0 + 1008..1072 has the 4 rev64'd 128-bit lanes = sha512DigestBytes data!
                set digVec : List.Vector (BitVec 8) 64 := ⟨sha512DigestBytes data, sha512DigestBytes_length data⟩
                have hdig_vec : (ptsToU128 (ab 0 + 1008#64) .full (AtomSep.Pure.simdRev64_8 (word128OfBytesLE (sha512StateBytes stFin) 0)) ∗
                    ptsToU128 (ab 0 + 1024#64) .full (AtomSep.Pure.simdRev64_8 (word128OfBytesLE (sha512StateBytes stFin) 16)) ∗
                    ptsToU128 (ab 0 + 1040#64) .full (AtomSep.Pure.simdRev64_8 (word128OfBytesLE (sha512StateBytes stFin) 32)) ∗
                    ptsToU128 (ab 0 + 1056#64) .full (AtomSep.Pure.simdRev64_8 (word128OfBytesLE (sha512StateBytes stFin) 48))) =
                    ptsTo (ab 0 + 1008#64) .full digVec.toList := by
                  unfold ptsToU128
                  have hl16 (v : BitVec 128) : (leBytes128 v).length = 16 := AtomSep.Pure.leBytes128_length v
                  change _ = ptsTo (ab 0 + 1008#64) .full (sha512DigestBytes data)
                  rw [← sha512Streaming_eq_sha512DigestBytes data, ← sha512State_rev64_quad stFin,
                      ptsTo_append (by simp [hl16]), ptsTo_append (by simp [hl16]), ptsTo_append (by simp [hl16])]
                  simp [hl16, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
                ir_sep_rw [hdig_vec]
                have h1008_64 : (ab 0 + 1008#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
                have h768_32 : (ab 0 + 768#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
                rw [show BitVec.ofInt 64 1008 = 1008#64 from rfl, show BitVec.ofInt 64 768 = 768#64 from rfl]
                ir_call (scalarWideVecCallSpec 4096 (ab 0 + 1008#64) (ab 0 + 768#64) .full digVec)
                -- Next in B14: load sig[32..48] and sig[47..63] from sigPtr, build sClamped at ab 0 + 800..832
                have hsig_32_split : ptsTo sigPtr dqSig sigBs =
                    (ptsTo sigPtr dqSig (sigBs.take 32) ∗
                     ptsToU128 (sigPtr + 32#64) dqSig (word128OfBytesLE (sigBs.drop 32) 0) ∗
                     ptsTo (sigPtr + 48#64) dqSig (sigBs.drop 48)) := by
                  conv_lhs => rw [← List.take_append_drop 32 sigBs]
                  rw [ptsTo_append (by simp [hsig64]), hcapR_len]
                  conv_lhs => enter [2]; rw [← List.take_append_drop 16 (sigBs.drop 32),
                    ptsTo_append (by simp [hsig64]), List.length_take_of_le (by simp [hsig64]),
                    List.drop_drop, show 32 + 16 = 48 from rfl]
                  unfold ptsToU128
                  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hsig64]), List.drop_zero,
                      BitVec.add_assoc]; rfl
                have hsig_47_split : ptsTo sigPtr dqSig sigBs =
                    (ptsTo sigPtr dqSig (sigBs.take 47) ∗
                     ptsToU128 (sigPtr + 47#64) dqSig (word128OfBytesLE (sigBs.drop 32) 15) ∗
                     ptsTo (sigPtr + 63#64) dqSig (sigBs.drop 63)) := by
                  conv_lhs => rw [← List.take_append_drop 47 sigBs]
                  rw [ptsTo_append (by simp [hsig64]), List.length_take_of_le (by omega)]
                  conv_lhs => enter [2]; rw [← List.take_append_drop 16 (sigBs.drop 47),
                    ptsTo_append (by simp [hsig64]), List.length_take_of_le (by simp [hsig64]),
                    List.drop_drop, show 47 + 16 = 63 from rfl]
                  unfold ptsToU128
                  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hsig64]),
                      List.drop_drop, show 32 + 15 = 47 from rfl, BitVec.add_assoc]; rfl
                ir_alloca_reclaim (ab 0 + 800#64), 160
                ir_alloca_split (ab 0 + 800#64), [15, 16, 1, 128]
                -- Step up to loadQ (sigPtr + 32), then switch sigPtr view for loadQ (sigPtr + 47)
                ir_sep_rw [hsig_32_split]
                ir_steps
                ir_sep_rw [← hsig_32_split, hsig_47_split]
                ir_steps
                ir_sep_rw [← hsig_47_split]
                have hb63 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 127#32) = b &&& 0x7f#8 := by
                  revert b; decide
                rw [show ab 0 + BitVec.ofInt 64 800 + (15 : BitVec 64) = ab 0 + 815#64 by bv_omega,
                    show ab 0 + (800 : BitVec 64) + (31 : BitVec 64) = ab 0 + 831#64 by bv_omega, hb63]
                set sClamped := (sigBs.drop 32).take 31 ++ [sigBs.getD 63 0#8 &&& 0x7f#8]
                have hscl_len : sClamped.length = 32 := by simp [sClamped, hsig64]
                set sVec : List.Vector (BitVec 8) 32 := ⟨sClamped, hscl_len⟩
                have hscl_pts : (ptsTo (ab 0 + 800#64) .full ((leBytes128 (word128OfBytesLE (sigBs.drop 32) 0)).take 15) ∗
                    ptsToU128 (ab 0 + 815#64) .full (word128OfBytesLE (sigBs.drop 32) 15) ∗
                    ptsToU8 (ab 0 + 831#64) .full (sigBs.getD 63 0#8 &&& 0x7f#8)) =
                    ptsTo (ab 0 + 800#64) .full sVec.toList := by
                  change _ = ptsTo (ab 0 + 800#64) .full sClamped
                  dsimp only [sClamped]; unfold ptsToU128 ptsToU8
                  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hsig64]),
                      AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hsig64]), List.drop_zero,
                      List.take_take, Nat.min_eq_left (by decide)]
                  have h15_16 : (sigBs.drop 32).take 15 ++ ((sigBs.drop 32).drop 15).take 16 = (sigBs.drop 32).take 31 := by
                    have htd := List.take_append_drop 15 ((sigBs.drop 32).take 31)
                    rw [List.take_take, List.drop_take] at htd; simpa using htd
                  rw [← h15_16, ptsTo_append (by simp [hsig64]), ptsTo_append (by simp [hsig64])]
                  simp [hsig64, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
                ir_sep_rw [hscl_pts]
                have hdem (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hl : bs.length = n) :
                    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
                  rw [← hl]; exact AtomSep.ptsTo_uninit_of_full addr bs
                ir_sep_apply (hdem (ab 0 + 1008#64) digVec.toList 64 (by simp [digVec, sha512DigestBytes_length]))
                ir_alloca_reclaim (ab 0 + 1008#64), 128
                ir_alloca_split (ab 0 + 1008#64), [32, 96]
                have h800_32 : (ab 0 + 800#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
                have h1008_32 : (ab 0 + 1008#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
                rw [show BitVec.ofInt 64 800 = 800#64 from rfl, show BitVec.ofInt 64 1008 = 1008#64 from rfl]
                ir_call (scalarModVecCallSpec 2048 (ab 0 + 800#64) (ab 0 + 1008#64) sVec)
                -- Next: dsmb (sret = ab 0 + 800, a = ab 0 + 768, A = ab 0 + 400, b = ab 0 + 1008)
                ir_alloca_reclaim (ab 0 + 800#64), 160
                set hNat := leBytesToNat (sha512DigestBytes data) % edOrderL
                set sNat := leBytesToNat sClamped % edOrderL
                set hVec : List.Vector (BitVec 8) 32 := ⟨natToLeBytes 32 hNat, by simp [natToLeBytes]⟩
                set sRedVec : List.Vector (BitVec 8) 32 := ⟨natToLeBytes 32 sNat, by simp [natToLeBytes]⟩
                ir_sep_rw [show ptsTo (ab 0 + 768#64) .full (natToLeBytes 32 (leBytesToNat digVec.toList % edOrderL)) =
                    ptsTo (ab 0 + 768#64) .full hVec.toList from rfl,
                  show ptsTo (ab 0 + 1008#64) .full (natToLeBytes 32 (leBytesToNat sVec.toList % edOrderL)) =
                    ptsTo (ab 0 + 1008#64) .full sRedVec.toList from rfl]
                have h768_al : (ab 0 + 768#64).toNat % 8 = 0 := by bv_omega
                have h1008_al : (ab 0 + 1008#64).toNat % 8 = 0 := by bv_omega
                have h800_160 : (ab 0 + 800#64).toNat + 160 ≤ 2 ^ 64 := by bv_omega
                have hh_mod := leBytesToNat_natToLeBytes_mod_edOrderL (leBytesToNat (sha512DigestBytes data))
                have hs_mod := leBytesToNat_natToLeBytes_mod_edOrderL (leBytesToNat sClamped)
                ir_steps
                rw [show BitVec.ofInt 64 800 = 800#64 from rfl, show BitVec.ofInt 64 768 = 768#64 from rfl,
                  show BitVec.ofInt 64 400 = 400#64 from rfl, show BitVec.ofInt 64 1008 = 1008#64 from rfl]
                ir_call (edDsmbRelCallSpec Rep 8192 (ab 0 + 768#64) (ab 0 + 400#64) (ab 0 + 1008#64)
                  (ab 0 + 800#64) .full .full .full hVec ptNeg (edNeg Apt) sRedVec)
                swap; · exact ⟨rfl, rfl, rfl, rfl, hRepNeg, by simpa [hVec] using hh_mod.2,
                  by simpa [sRedVec] using hs_mod.2, h768_32, h400_al, h400_160, h1008_32, h800_al, h800_160⟩
                ir_exists ptR; ir_pure_left hRepR
                -- Next: compress (sret = ab 0 + 1008, pt = ab 0 + 800)
                ir_sep_apply (hdem (ab 0 + 1008#64) sRedVec.toList 32 (by simp [sRedVec, natToLeBytes]))
                set Rpt := edAdd (edSmul (leBytesToNat hVec.toList) (edNeg Apt)) (edSmul (leBytesToNat sRedVec.toList) edBasepoint)
                ir_steps
                rw [show BitVec.ofInt 64 1008 = 1008#64 from rfl, show BitVec.ofInt 64 800 = 800#64 from rfl]
                ir_call (edCompressRelCallSpec Rep 4096 (ab 0 + 800#64) (ab 0 + 1008#64) .full ptR Rpt)
                swap; · exact ⟨rfl, rfl, hRepR, h800_al, h800_160, h1008_32⟩
                -- Next: ctEq32 (ab 0 + 1008, sigPtr)
                have hsig_32_tail : ptsTo sigPtr dqSig sigBs =
                    (ptsTo sigPtr dqSig (sigBs.take 32) ∗ ptsTo (sigPtr + 32#64) dqSig (sigBs.drop 32)) := by
                  conv_lhs => rw [← List.take_append_drop 32 sigBs]
                  rw [ptsTo_append (by simp [hsig64]), hcapR_len]
                ir_sep_rw [hsig_32_tail]
                have hR_len : (encodeEd Rpt).length = 32 := by unfold encodeEd; simp [natToLeBytes]
                have hsig_32_bnd : sigPtr.toNat + 32 ≤ 2 ^ 64 := by omega
                ir_steps
                rw [show BitVec.ofInt 64 1008 = 1008#64 from rfl]
                ir_call (ctEq32Spec (ab 0 + 1008#64) sigPtr .full dqSig (encodeEd Rpt) (sigBs.take 32)) with ctRet
                swap; · exact ⟨rfl, rfl, hR_len, hcapR_len, h1008_32, hsig_32_bnd⟩
                ir_pure_left hct
                ir_steps
                ir_sep_rw [← hsig_32_tail]
                -- Reclaim all 1152 bytes of ab 0 and jump to B17 -> ret
                ir_sep_apply (hdem (ab 0 + 16#64) pk.bytes.toList 32 hpk_len)
                ir_sep_apply (hdem (ab 0 + 48#64) pt.toList 160 hpt_len)
                ir_sep_apply (hdem (ab 0 + 368#64) (encodeEd Apt) 32 hcapA_len)
                ir_sep_apply (hdem (ab 0 + 400#64) ptNeg.toList 160 ptNeg.toList_length)
                ir_sep_apply (hdem (ab 0 + 560#64) buf128 128 hbuf128_len)
                ir_sep_apply (hdem (ab 0 + 688#64) (sha512StateBytes stMid) 64 (sha512StateBytes_length stMid))
                ir_sep_apply (hdem (ab 0 + 768#64) hVec.toList 32 (by simp [hVec, natToLeBytes]))
                ir_sep_apply (hdem (ab 0 + 800#64) ptR.toList 160 ptR.toList_length)
                ir_sep_apply (hdem (ab 0 + 1008#64) (encodeEd Rpt) 32 hR_len)
                ir_alloca_reclaim (ab 0)
                ir_blk protoVerifySigMultipart_ir_17
                ir_abi_simp
                rw [hct, ct_eq_ret_to_bool]
                have hpure_eq : publicKeyVerifySigPure pk msgBs sigBs = (encodeEd Rpt == sigBs.take 32) := by
                  unfold publicKeyVerifySigPure
                  have h64b : (sigBs.length == 64) = true := by simp [hsig64]
                  simp only [h64b, hm60, Bool.and_true, ↓reduceIte, hlift]
                  dsimp only [Rpt, hVec, sRedVec, hNat, sNat, data, sClamped]
                  simp only [List.Vector.toList_mk]
                  rw [hh_mod.1, hs_mod.1]
                dsimp only [publicKeyVerifySigMultipart1Spec, PublicKeyAt,
                  VDec.IR.allocasUninit, protoVerifySigMultipartIR]
                rw [hpure_eq]
                refine ret_pure2_frame ctx rfl hpk_bnd ?_; sep_cancel
              -- Normalize B12 -> B13/B14 pair-load of (0#64 ++ BitVec.ofNat 64 nblk)
              have hcnt_lo : word64OfBytesLE (List.take 8 (leBytes128 ((0 : BitVec 64) ++ BitVec.ofNat 64 nblk))) 0 =
                  BitVec.ofNat 64 nblk := by
                rw [AtomSep.Pure.leBytes128_append, List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
                    List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.word64OfBytesLE_leBytes64]
              have hcnt_hi : word64OfBytesLE (List.drop 8 (leBytes128 ((0 : BitVec 64) ++ BitVec.ofNat 64 nblk))) 0 =
                  0#64 := by
                rw [AtomSep.Pure.leBytes128_append, List.drop_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
                    List.drop_eq_nil_of_le (by simp [AtomSep.Pure.leBytes64_length]), List.nil_append,
                    AtomSep.Pure.word64OfBytesLE_leBytes64]; rfl
              -- Branch on 127 - rem.length > 15 (i.e., rem.length < 112)
              ir_branch_bv hhi15
              · -- rem.length < 112 -> B14 directly
                have hlt112 : rem.length < 112 := by
                  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 127 - rem.length < 2 ^ 64),
                    decide_eq_true_eq] at hhi15
                  omega
                have hpad_split : pad128 =
                    (rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8) ++
                      List.replicate 16 0#8 := by
                  dsimp only [pad128]
                  rw [show 127 - rem.length = (111 - rem.length) + 16 by omega, List.replicate_add]
                  simp only [List.append_assoc]
                have hp112_len : (rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8).length = 112 := by
                  simp; omega
                have hpad_sep : ptsTo (ab 0 + 800#64) .full pad128 =
                    (ptsTo (ab 0 + 800#64) .full (rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8) ∗
                     ptsTo (ab 0 + 912#64) .full (List.replicate 16 0#8)) := by
                  rw [hpad_split, ptsTo_append (by simp; omega), hp112_len, BitVec.add_assoc]; rfl
                have hfin1 : sha512CompressState stMid
                    ((rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8) ++ sha512BitLen128BE data.length) =
                    sha512FinalizeState stMid rem data.length := by
                  unfold sha512FinalizeState; simp [hlt112]
                rw [hcnt_lo, hcnt_hi, hrem_z32, show ab 0 + (800 : BitVec 64) + (192 : BitVec 64) = ab 0 + 992#64 by bv_omega]
                ir_sep_rw [hpad_sep]
                exact IRReaches.conseq (by sep_cancel)
                  (hfinish_b14 stMid _ (List.replicate 16 0#8) hp112_len (by simp) hfin1)
              · -- rem.length >= 112 -> B13 -> B14
                have hge112 : 112 ≤ rem.length := by
                  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 127 - rem.length < 2 ^ 64),
                    decide_eq_false_iff_not] at hhi15
                  omega
                rw [hcnt_lo, hcnt_hi, hrem_z32, show ab 0 + (800 : BitVec 64) + (192 : BitVec 64) = ab 0 + 992#64 by bv_omega]
                ir_sep_rw [ptsTo_split128_8Q (ab 0 + 800#64) .full pad128 hpad128_len]
                ir_blk protoVerifySigMultipart_ir_13
                have h1008_norm :
                    ab 0 + (800 : BitVec 64) + (208 : BitVec 64) = ab 0 + 1008#64 ∧
                    ab 0 + (800 : BitVec 64) + (208 : BitVec 64) + 16#64 = ab 0 + 1024#64 ∧
                    ab 0 + 1040#64 + 16#64 = ab 0 + 1056#64 ∧
                    ab 0 + BitVec.ofInt 64 1152 + 18446744073709551536#64 = ab 0 + 1072#64 ∧
                    ab 0 + BitVec.ofInt 64 1152 + 18446744073709551536#64 + 16#64 = ab 0 + 1088#64 ∧
                    ab 0 + 1104#64 + 16#64 = ab 0 + 1120#64 := by
                  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
                rw [h1008_norm.2.1, h1008_norm.1, h1008_norm.2.2.1, h1008_norm.2.2.2.2.1, h1008_norm.2.2.2.1, h1008_norm.2.2.2.2.2]
                have hcopy_p128 : (ptsToU128 (ab 0 + 1008#64) .full (word128OfBytesLE pad128 0) ∗
                    ptsToU128 (ab 0 + 1024#64) .full (word128OfBytesLE pad128 16) ∗
                    ptsToU128 (ab 0 + 1040#64) .full (word128OfBytesLE pad128 32) ∗
                    ptsToU128 (ab 0 + 1056#64) .full (word128OfBytesLE pad128 48) ∗
                    ptsToU128 (ab 0 + 1072#64) .full (word128OfBytesLE pad128 64) ∗
                    ptsToU128 (ab 0 + 1088#64) .full (word128OfBytesLE pad128 80) ∗
                    ptsToU128 (ab 0 + 1104#64) .full (word128OfBytesLE pad128 96) ∗
                    ptsToU128 (ab 0 + 1120#64) .full (word128OfBytesLE pad128 112)) =
                    ptsTo (ab 0 + 1008#64) .full pad128 := by
                  rw [ptsTo_split128_8Q (ab 0 + 1008#64) .full pad128 hpad128_len]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                ir_sep_rw [hcopy_p128]
                have h928_al : (ab 0 + 928#64).toNat % 8 = 0 := by bv_omega
                have h928_64 : (ab 0 + 928#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
                have h1008_128 : (ab 0 + 1008#64).toNat + 128 ≤ 2 ^ 64 := by bv_omega
                ir_call (sha512CompressBlocksCallSpec 4096 sha512Inv (ab 0 + 928#64) (ab 0 + 1008#64)
                  .full stMid 1 pad128)
                swap; · exact ⟨rfl, rfl, rfl, by decide, by decide, hpad128_len, h928_al, h928_64,
                  by rw [hpad128_len]; exact h1008_128⟩
                rw [chunks128_one hpad128_len, List.foldl_cons, List.foldl_nil]
                ir_steps
                have hz112 : (ptsToU128 (ab 0 + 800#64) .full 0#128 ∗
                    ptsToU128 (ab 0 + 816#64) .full 0#128 ∗
                    ptsToU128 (ab 0 + 832#64) .full 0#128 ∗
                    ptsToU128 (ab 0 + 848#64) .full 0#128 ∗
                    ptsToU128 (ab 0 + 864#64) .full 0#128 ∗
                    ptsToU128 (ab 0 + 880#64) .full 0#128 ∗
                    ptsToU128 (ab 0 + 896#64) .full 0#128) =
                    ptsTo (ab 0 + 800#64) .full (List.replicate 112 0#8) := by
                  have hlz : (List.replicate 112 0#8).length = 112 := by simp
                  rw [ptsTo_split112_7Q (ab 0 + 800#64) .full (List.replicate 112 0#8) hlz]
                  have hwz (off : Nat) (ho : off + 16 ≤ 112) :
                      word128OfBytesLE (List.replicate 112 0#8) off = 0#128 := by
                    rw [← AtomSep.Pure.word128OfBytesLE_leBytes128 0#128]
                    exact word128_eq_of_slice_eq (by omega) (by decide) (by
                      rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]; rfl)
                  rw [hwz 0 (by decide), hwz 16 (by decide), hwz 32 (by decide), hwz 48 (by decide),
                      hwz 64 (by decide), hwz 80 (by decide), hwz 96 (by decide)]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                ir_sep_rw [hz112]
                ir_alloca_reclaim (ab 0 + 1008#64), 128
                have hfin2 : sha512CompressState (sha512CompressState stMid pad128)
                    (List.replicate 112 0#8 ++ sha512BitLen128BE data.length) =
                    sha512FinalizeState stMid rem data.length := by
                  unfold sha512FinalizeState
                  simp [show ¬(rem.length < 112) by omega, pad128]
                exact IRReaches.conseq (by sep_cancel)
                  (hfinish_b14 (sha512CompressState stMid pad128) (List.replicate 112 0#8)
                    (leBytes128 (word128OfBytesLE pad128 112)) (by simp)
                    (AtomSep.Pure.leBytes128_length _) hfin2)
            -- Now branch at B6 on msgBs.length < 64 vs >= 64
            have h64c : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.truncate 8 64#32)) = 64#64 := rfl
            have h128c : BitVec.zeroExtend 64 128#32 - 64#64 = 64#64 := rfl
            simp only [h64c, h128c]
            ir_branch_bv hlt64
            · -- msgBs.length < 64 -> B5 -> B12
              ir_sep_rw [← hparts_pair]
              have hm_lt64 : msgBs.length < 64 := by
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msgBs.length < 2 ^ 64),
                  decide_eq_true_eq] at hlt64
                omega
              have hnblk0 : nblk = 0 := by simp [nblk, hdata_len]; omega
              have hrem_eq : rem = data := by simp [rem, hnblk0]
              have hst_eq : stMid = sha512IV := by simp [stMid, hnblk0, chunks128_zero]
              have hmsg_len_toNat : (BitVec.ofNat 64 msgBs.length).toNat = msgBs.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have h63_split : ptsToUninit (ab 0 + 624#64) 63 =
                  (ptsToUninit (ab 0 + 624#64) (BitVec.ofNat 64 msgBs.length).toNat ∗
                   ptsToUninit (ab 0 + 624#64 + BitVec.ofNat 64 msgBs.length) (63 - msgBs.length)) := by
                rw [hmsg_len_toNat,
                    ← ptsToUninit_add (addr := ab 0 + 624#64) (m := msgBs.length) (n := 63 - msgBs.length) (by omega),
                    show msgBs.length + (63 - msgBs.length) = 63 by omega]
              ir_sep_rw [h63_split]
              ir_blk protoVerifySigMultipart_ir_5
              have h560_64 : ab 0 + BitVec.ofInt 64 560 + 64#64 = ab 0 + 624#64 := by bv_omega
              rw [h560_64]
              have h624_bnd : (ab 0 + 624#64).toNat + msgBs.length ≤ 2 ^ 64 := by bv_omega
              ir_call (memcpyUninitSpec dqMsg msgBs) with mcRet
              ir_steps
              ir_branch_bv hparts_end
              · ir_materialize_uninit (ab 0 + 624#64 + BitVec.ofNat 64 msgBs.length), bufTail, hbtLen
                have hpos_eq : BitVec.truncate 8 (BitVec.truncate 32 64#64 +
                    BitVec.truncate 32 (BitVec.ofNat 64 msgBs.length)) =
                    BitVec.ofNat 8 rem.length := by
                  rw [hrem_eq, hdata_len]
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_add, BitVec.toNat_ofNat]
                have h560_127 : ab 0 + (560 : BitVec 64) + (127 : BitVec 64) = ab 0 + 687#64 := by bv_omega
                rw [hpos_eq, h560_127]
                have hbuf_join : (ptsTo (ab 0 + 560#64) .full (sigBs.take 32 ++ encodeEd Apt) ∗
                    ptsTo (ab 0 + 624#64) .full msgBs ∗
                    ptsTo (ab 0 + 624#64 + BitVec.ofNat 64 msgBs.length) .full bufTail ∗
                    ptsToU8 (ab 0 + 687#64) .full (BitVec.ofNat 8 rem.length)) =
                    ptsTo (ab 0 + 560#64) .full (rem ++ bufTail ++ [BitVec.ofNat 8 rem.length]) := by
                  rw [hrem_eq]; dsimp only [data]; unfold ptsToU8
                  rw [ptsTo_append (bs1 := sigBs.take 32 ++ encodeEd Apt ++ msgBs ++ bufTail)
                        (by simp [hcapR_len, hcapA_len, hbtLen]; omega),
                      ptsTo_append (bs1 := sigBs.take 32 ++ encodeEd Apt ++ msgBs)
                        (by simp [hcapR_len, hcapA_len, hbtLen]; omega),
                      ptsTo_append (bs1 := sigBs.take 32 ++ encodeEd Apt)
                        (by simp [hcapR_len, hcapA_len]; omega)]
                  simp only [List.length_append, hcapR_len, hcapA_len, hbtLen, sepConj_assoc]
                  rw [show ab 0 + 560#64 + BitVec.ofNat 64 (32 + 32) = ab 0 + 624#64 by bv_omega,
                      show ab 0 + 560#64 + BitVec.ofNat 64 (32 + 32 + msgBs.length) =
                        ab 0 + 624#64 + BitVec.ofNat 64 msgBs.length by bv_omega,
                      show ab 0 + 560#64 + BitVec.ofNat 64 (32 + 32 + msgBs.length + (63 - msgBs.length)) =
                        ab 0 + 687#64 by bv_omega]
                ir_sep_rw [hbuf_join]
                have h4_eq (b : BitVec 8) : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) &&& 127#32)) =
                    BitVec.zeroExtend 32 b &&& 127#32 := by revert b; decide
                exact IRReaches.conseq (by rw [hnblk0, hst_eq, h4_eq]; sep_cancel)
                  (hfinish_b12 bufTail (by rw [hrem_eq, hdata_len]; omega))
              · exfalso; simp at hparts_end
            · -- msgBs.length >= 64 -> B7 -> B8 -> B9 -> (B10?) -> B11 -> B12
              ir_sep_rw [← hparts_pair]
              have hm_ge64 : 64 ≤ msgBs.length := by
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : msgBs.length < 2 ^ 64),
                  decide_eq_false_iff_not] at hlt64
                omega
              ir_blk protoVerifySigMultipart_ir_7
              ir_branch_bv hpos0
              · exfalso; simp at hpos0
              · -- B8: fill remaining 64 bytes of block buffer, compress 1 block, reset pos = 0
                have h64_uninit : (ptsToUninit (ab 0 + 624#64) 63 ∗ ptsToU8 (ab 0 + 687#64) .full 64#8) ⊢
                    |==> ptsToUninit (ab 0 + 624#64) 64 := by
                  refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.ptsTo_uninit_of_full (ab 0 + 687#64) [64#8])) ?_
                  refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono (Entails.of_eq ?_))
                  rw [List.length_singleton,
                      show ab 0 + 687#64 = (ab 0 + 624#64) + BitVec.ofNat 64 63 by bv_omega,
                      ← ptsToUninit_add (addr := ab 0 + 624#64) (m := 63) (n := 1) (by decide)]
                ir_sep_apply h64_uninit
                have hmsg_split64 : ptsTo msgPtr dqMsg msgBs =
                    (ptsTo msgPtr dqMsg (msgBs.take 64) ∗
                     ptsTo (msgPtr + 64#64) dqMsg (msgBs.drop 64)) := by
                  conv_lhs => rw [← List.take_append_drop 64 msgBs]
                  rw [ptsTo_append (by simp; omega), List.length_take_of_le hm_ge64]
                ir_sep_rw [hmsg_split64]
                ir_blk protoVerifySigMultipart_ir_8
                have h560_64 : ab 0 + BitVec.ofInt 64 560 + 64#64 = ab 0 + 624#64 := by bv_omega
                rw [h560_64]
                have h624_64 : (ab 0 + 624#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
                have hmsg_64 : msgPtr.toNat + 64 ≤ 2 ^ 64 := by omega
                ir_call (memcpyUninitSpec dqMsg (msgBs.take 64)) with mc1
                swap; · exact ⟨by simp [hm_ge64], h624_64, hmsg_64⟩
                ir_steps
                set blk0 := sigBs.take 32 ++ encodeEd Apt ++ msgBs.take 64
                have hblk0_len : blk0.length = 128 := by simp [blk0, hcapR_len, hcapA_len, hm_ge64]
                have hblk0_pts : (ptsTo (ab 0 + 560#64) .full (sigBs.take 32 ++ encodeEd Apt) ∗
                    ptsTo (ab 0 + 624#64) .full (msgBs.take 64)) =
                    ptsTo (ab 0 + 560#64) .full blk0 := by
                  dsimp only [blk0]
                  rw [ptsTo_append (bs1 := sigBs.take 32 ++ encodeEd Apt) (bs2 := msgBs.take 64)
                        (by simp [hcapR_len, hcapA_len]; omega),
                      List.length_append, hcapR_len, hcapA_len,
                      show ab 0 + 560#64 + BitVec.ofNat 64 (32 + 32) = ab 0 + 624#64 by bv_omega]
                ir_sep_rw [hblk0_pts]
                have h688_al : (ab 0 + 688#64).toNat % 8 = 0 := by bv_omega
                have h688_64 : (ab 0 + 688#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
                have h560_128 : (ab 0 + 560#64).toNat + 128 ≤ 2 ^ 64 := by bv_omega
                ir_call (sha512CompressBlocksCallSpec 4096 sha512Inv (ab 0 + 688#64) (ab 0 + 560#64)
                  .full sha512IV 1 blk0)
                swap; · exact ⟨rfl, rfl, rfl, by decide, by decide, hblk0_len, h688_al, h688_64,
                  by rw [hblk0_len]; exact h560_128⟩
                rw [chunks128_one hblk0_len, List.foldl_cons, List.foldl_nil]
                set st1 := sha512CompressState sha512IV blk0
                have hblk0_last : ptsTo (ab 0 + 560#64) .full blk0 ⊢
                    |==> (ptsToUninit (ab 0 + 560#64) 127 ∗ ptsToUninit (ab 0 + 687#64) 1) := by
                  have hd := AtomSep.ptsTo_uninit_of_full (ab 0 + 560#64) blk0
                  rw [hblk0_len, ptsToUninit_add (addr := ab 0 + 560#64) (m := 127) (n := 1) (by decide),
                      BitVec.add_assoc] at hd
                  exact hd
                ir_sep_apply hblk0_last
                ir_steps
                -- B9: check nb = (msgBs.length - 64) / 128
                have hsub64 : BitVec.ofNat 64 msgBs.length - 64#64 = BitVec.ofNat 64 (msgBs.length - 64) := by
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
                have hcarry01 : (if ConditionHolds CondCode.CC (AtomSep.addPState (0 : BitVec 64) (1 : BitVec 64)) = true
                    then (0 : BitVec 64) else (0 : BitVec 64) + (1 : BitVec 64)) = 0#64 := by decide
                have hshl14 : (1#64 : BitVec 64) <<< 4 = 16#64 := rfl
                have h128z : BitVec.zeroExtend 64 128#32 = 128#64 := rfl
                have h0t8 : BitVec.truncate 8 0#32 = 0#8 := rfl
                rw [hsub64, hcarry01, hshl14, h128z, h0t8]
                set nb := (msgBs.length - 64) / 128
                have hstream := sha512Stream0_ge64_eq hcapR_len hcapA_len hm_ge64 sha512IV
                obtain ⟨hnblk_eq, hst_eq, hrem_eq⟩ := hstream
                -- Shared continuation at B11
                have hfinish_b11 :
                    IRReaches protoVerifySigMultipartIR
                      (verifySigMultipartCallees (pl := pl) Rep sha512Inv) ab
                      (fun rv => abiCallPost specCtx
                          [.i64 pkPtr, .i64 partsPtr, .i64 1#64, .i64 sigPtr, .i64 (BitVec.ofNat 64 sigBs.length)] 1 rv ∗
                        VDec.IR.allocasUninit ab protoVerifySigMultipartIR.allocas 0) 11
                      [.i64 (BitVec.ofNat 64 (msgBs.length - 64)), .i64 (msgPtr + 64#64),
                       .i64 partsPtr, .i64 (partsPtr + 16#64), .i64 128#64]
                      (ctx ∗
                       ptsToU32 (ab 0) .full 0#32 ∗
                       ptsToU32 (ab 0 + 4#64) .full ((sigBs.getD 63 0#8).zeroExtend 32 &&& 0x7f#32) ∗
                       ptsToU64 (ab 0 + 8#64) .full sigPtr ∗
                       ptsTo (ab 0 + 16#64) .full pk.bytes.toList ∗
                       ptsTo (ab 0 + 48#64) .full pt.toList ∗
                       ptsToUninit (ab 0 + 208#64) 160 ∗
                       ptsTo (ab 0 + 368#64) .full (encodeEd Apt) ∗
                       ptsTo (ab 0 + 400#64) .full ptNeg.toList ∗
                       ptsToUninit (ab 0 + 560#64) 127 ∗
                       ptsToU8 (ab 0 + 687#64) .full 0#8 ∗
                       ptsTo (ab 0 + 688#64) .full (sha512StateBytes stMid) ∗
                       ptsToU64 (ab 0 + 752#64) .full (BitVec.ofNat 64 nblk) ∗
                       ptsToU64 (ab 0 + 760#64) .full 0#64 ∗
                       ptsToUninit (ab 0 + 768#64) 32 ∗
                       ptsToUninit (ab 0 + 800#64) 352 ∗
                       ptsTo pkPtr dqPk pk.bytes.toList ∗
                       ptsTo partsPtr dqParts (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
                       ptsTo msgPtr dqMsg (msgBs.take 64) ∗
                       ptsTo (msgPtr + 64#64) dqMsg (msgBs.drop 64) ∗
                       ptsTo sigPtr dqSig sigBs ∗
                       sha512Inv)
                      (tailPost := abiCallPost specCtx
                        [.i64 pkPtr, .i64 partsPtr, .i64 1#64, .i64 sigPtr, .i64 (BitVec.ofNat 64 sigBs.length)] 1) := by
                  have halign := bv_and_align128_eq (n := msgBs.length - 64) (by omega)
                  have hmod := bv_and_mod128_eq (n := msgBs.length - 64) (by omega)
                  have hdrop_split : ptsTo (msgPtr + 64#64) dqMsg (msgBs.drop 64) =
                      (ptsTo (msgPtr + 64#64) dqMsg ((msgBs.drop 64).take (128 * nb)) ∗
                       ptsTo (msgPtr + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg rem) := by
                    conv_lhs => rw [← List.take_append_drop (128 * nb) (msgBs.drop 64)]
                    rw [ptsTo_append (by simp; omega),
                        List.length_take_of_le (by simp [nb]; omega), hrem_eq]
                  have hrem_toNat : (BitVec.ofNat 64 rem.length).toNat = rem.length := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have h127_split : ptsToUninit (ab 0 + 560#64) 127 =
                      (ptsToUninit (ab 0 + 560#64) (BitVec.ofNat 64 rem.length).toNat ∗
                       ptsToUninit (ab 0 + 560#64 + BitVec.ofNat 64 rem.length) (127 - rem.length)) := by
                    rw [hrem_toNat,
                        ← ptsToUninit_add (addr := ab 0 + 560#64) (m := rem.length) (n := 127 - rem.length) (by omega),
                        show rem.length + (127 - rem.length) = 127 by omega]
                  ir_sep_rw [hdrop_split, h127_split]
                  ir_blk protoVerifySigMultipart_ir_11
                  rw [halign, hmod]
                  have hrem_mod : (msgBs.length - 64) % 128 = rem.length := by
                    dsimp only [rem, nblk, data]; rw [← hrem_eq]; simp; omega
                  rw [hrem_mod]
                  have h560_rem : (ab 0 + 560#64).toNat + rem.length ≤ 2 ^ 64 := by bv_omega
                  have hsrc_rem : (msgPtr + 64#64 + BitVec.ofNat 64 (128 * nb)).toNat + rem.length ≤ 2 ^ 64 := by
                    have : 64 + 128 * nb + rem.length = msgBs.length := by rw [← hrem_mod]; omega
                    bv_omega
                  ir_call (memcpyUninitSpec dqMsg rem) with mc2
                  swap; · exact ⟨hrem_toNat.symm, by rw [hrem_toNat]; exact h560_rem,
                    by rw [hrem_toNat]; exact hsrc_rem⟩
                  ir_steps
                  ir_branch_bv hparts_ne
                  · exfalso; simp at hparts_ne
                  · ir_materialize_uninit (ab 0 + 560#64 + BitVec.ofNat 64 rem.length), bufTail, hbtLen
                    have htr8 : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 rem.length)) =
                        BitVec.ofNat 8 rem.length := by
                      apply BitVec.eq_of_toNat_eq
                      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem.length < 256)]
                    rw [htr8]
                    have hbuf_join : (ptsTo (ab 0 + 560#64) .full rem ∗
                        ptsTo (ab 0 + 560#64 + BitVec.ofNat 64 rem.length) .full bufTail ∗
                        ptsToU8 (ab 0 + 687#64) .full (BitVec.ofNat 8 rem.length)) =
                        ptsTo (ab 0 + 560#64) .full (rem ++ bufTail ++ [BitVec.ofNat 8 rem.length]) := by
                      unfold ptsToU8
                      rw [ptsTo_append (by simp [hbtLen]; omega), ptsTo_append (by simp [hbtLen]; omega),
                          List.length_append, hbtLen, show rem.length + (127 - rem.length) = 127 by omega,
                          show ab 0 + 560#64 + BitVec.ofNat 64 127 = ab 0 + 687#64 by bv_omega, sepConj_assoc]
                    ir_sep_rw [hbuf_join, ← hdrop_split, ← hmsg_split64]
                    exact IRReaches.conseq (by sep_cancel) (hfinish_b12 bufTail hbtLen)
                ir_blk protoVerifySigMultipart_ir_9
                rw [bv_lsr7_eq (n := msgBs.length - 64) (by omega)]
                ir_branch_bv hnb0
                · -- nb == 0 -> B11
                  have hnb_zero : nb = 0 := by
                    rw [beq_iff_eq] at hnb0
                    have := congrArg BitVec.toNat hnb0
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64)] at this; exact this
                  have hnblk1 : nblk = 1 := by dsimp only [nblk, data]; omega
                  have hst1_eq : st1 = stMid := by
                    dsimp only [stMid, nblk, data]
                    rw [← hst_eq, show (msgBs.length - 64) / 128 = 0 from hnb_zero,
                        chunks128_zero, List.foldl_nil]
                  have h01 : ((0 : BitVec 64) + (1 : BitVec 64)) = BitVec.ofNat 64 nblk := by
                    rw [hnblk1]; rfl
                  have h560_192 : ab 0 + (560 : BitVec 64) + (192 : BitVec 64) = ab 0 + 752#64 := by bv_omega
                  have h4_eq (b : BitVec 8) : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) &&& 127#32)) =
                      BitVec.zeroExtend 32 b &&& 127#32 := by revert b; decide
                  rw [hst1_eq, h01, h560_192, h4_eq]
                  exact IRReaches.conseq (by sep_cancel) hfinish_b11
                · -- nb != 0 -> B10 -> B11
                  ir_blk protoVerifySigMultipart_ir_10
                  have hdrop_split : ptsTo (msgPtr + 64#64) dqMsg (msgBs.drop 64) =
                      (ptsTo (msgPtr + 64#64) dqMsg ((msgBs.drop 64).take (128 * nb)) ∗
                       ptsTo (msgPtr + 64#64 + BitVec.ofNat 64 (128 * nb)) dqMsg ((msgBs.drop 64).drop (128 * nb))) := by
                    conv_lhs => rw [← List.take_append_drop (128 * nb) (msgBs.drop 64)]
                    rw [ptsTo_append (by simp; omega), List.length_take_of_le (by simp [nb]; omega)]
                  ir_sep_rw [hdrop_split]
                  have hnb_pos : 1 ≤ nb := by
                    by_contra h0
                    have hnb0' : nb = 0 := by omega
                    have : (BitVec.ofNat 64 nb == 0#64) = true := by rw [hnb0']; decide
                    exact absurd hnb0 (by rw [show (msgBs.length - 64) / 128 = nb from rfl, this]; decide)
                  have hmid_len : ((msgBs.drop 64).take (128 * nb)).length = 128 * nb := by simp [nb]; omega
                  have hmid_bnd : (msgPtr + 64#64).toNat + ((msgBs.drop 64).take (128 * nb)).length ≤ 2 ^ 64 := by
                    rw [hmid_len]
                    have h1 : (msgPtr + 64#64).toNat = msgPtr.toNat + 64 := by
                      rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
                    omega
                  rw [show BitVec.ofInt 64 688 = 688#64 from rfl]
                  ir_call (sha512CompressBlocksCallSpec 4096 sha512Inv (ab 0 + 688#64) (msgPtr + 64#64)
                    dqMsg st1 nb ((msgBs.drop 64).take (128 * nb)))
                  swap; · exact ⟨rfl, rfl, rfl, hnb_pos, by dsimp only [nb]; omega, hmid_len, h688_al, h688_64, hmid_bnd⟩
                  ir_steps
                  have h01 : ((0 : BitVec 64) + (1 : BitVec 64)) = BitVec.ofNat 64 1 := rfl
                  have hcarry1 : (if ConditionHolds CondCode.CC (AtomSep.addPState ((0 : BitVec 64) + (1 : BitVec 64)) (BitVec.ofNat 64 nb)) = true
                      then (0 : BitVec 64) else (0 : BitVec 64) + (1 : BitVec 64)) = 0#64 := by
                    rw [h01]; exact add_carry_no_overflow (a := 1) (b := nb) (by omega)
                  have h1_nb : (0 : BitVec 64) + (1 : BitVec 64) + BitVec.ofNat 64 nb = BitVec.ofNat 64 nblk := by
                    dsimp only [nblk, data]; rw [h01, hnblk_eq, BitVec.ofNat_add]
                  have h560_192 : ab 0 + (560 : BitVec 64) + (192 : BitVec 64) = ab 0 + 752#64 := by bv_omega
                  have h4_eq (b : BitVec 8) : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) &&& 127#32)) =
                      BitVec.zeroExtend 32 b &&& 127#32 := by revert b; decide
                  rw [hst_eq, hcarry1, h1_nb, h560_192, h4_eq]
                  ir_sep_rw [← hdrop_split]
                  exact IRReaches.conseq (by sep_cancel) hfinish_b11

/-- `pl.symAddr publicKeyVerifySigMultipartSym` satisfies `publicKeyVerifySigMultipart1Spec` (`0-sorry`). -/
theorem public_key_verify_sig_multipart1_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (sha512Inv : SepProp)
    (pkPtr partsPtr msgPtr sigPtr : BitVec 64) (dqPk dqParts dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8))
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 sha512Inv stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.symAddr publicKeyVerifySigMultipartSym) ctx
      (publicKeyVerifySigMultipart1Spec sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs) := by
  rw [show pl.symAddr publicKeyVerifySigMultipartSym =
      pl.atomAddr publicKeyVerifySigMultipartAtom.id from hpl.sym_24]
  exact public_key_verify_sig_multipart1_atom_ok sha512Inv pkPtr partsPtr msgPtr sigPtr
    dqPk dqParts dqMsg dqSig pk msgBs sigBs hpl hcore
    hmemcpy hmemset hsha512 hmont hcompress hneg hscalarWide hscalarMod hdsmb hbb

/-! ## 3. `P021` `PublicKey::verify_signature` via VDec (`0-sorry`) -/

private def verifySigCallees {pl : LinkPlacement} (sha512Inv : SepProp) : CalleeEnv :=
  calleeEnvOfList pl protoVerifySigMachCFG.symSigs [
    fun s => ∃ pkPtr partsPtr msgPtr sigPtr dqPk dqParts dqMsg dqSig pk msgBs sigBs,
      s = abiCallSpec 5 1 (publicKeyVerifySigMultipart1Spec sha512Inv pkPtr partsPtr msgPtr sigPtr
        dqPk dqParts dqMsg dqSig pk msgBs sigBs)
  ]

/-- `publicKeyVerifySigAtom` (`P021` `PublicKey::verify_signature`) satisfies
`publicKeyVerifySigSpec publicKeyVerifySigPure` (`rfl`-identical to
`Cli.ExtDepsProtocol1.publicKeyVerifySigSpec`) for any `stackNeed ≥ 9472` (`0-sorry`). -/
theorem public_key_verify_sig_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (heap : Nat → Nat → SepProp)
    (pkPtr msgPtr sigPtr : BitVec 64) (dqPk dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) (pa sa stackNeed : Nat)
    (hstack : 9472 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr publicKeyVerifySigAtom.id) ctx
      (publicKeyVerifySigSpec publicKeyVerifySigPure heap
        pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded publicKeyVerifySigAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  let baseSpec := publicKeyVerifySigSpec publicKeyVerifySigPure heap
    pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa 9472
  refine AbiCallOk.conseq (spec := baseSpec) hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds
    publicKeyVerifySigAtom protoVerifySigMachCFG protoVerifySigHints protoVerifySigIR
    (verifySigCallees (pl := pl) (heap pa sa)) baseSpec 5 1 9440
    hcode protoVerifySig_decompiled protoVerifySig_all64
    rfl rfl rfl (hstack := rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_1 (calleeEntryOk_abi rfl
      (fun r _ _ _ => hpl.no_veneers publicKeyVerifySigAtom.id r.offset)
      fun _ ⟨pkP, paP, mP, sP, dP, dPa, dM, dS, pk', mB, sB, hs⟩ =>
        ⟨publicKeyVerifySigMultipart1Spec (heap pa sa) pkP paP mP sP dP dPa dM dS pk' mB sB,
          hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeyVerifySigMultipart1Spec]; decide,
          public_key_verify_sig_multipart1_sym_ok (heap pa sa) pkP paP mP sP dP dPa dM dS pk' mB sB
            hpl hcore hmemcpy hmemset hsha512 hmont hcompress hneg hscalarWide hscalarMod hdsmb hbb⟩))
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by decide))
  intro ab args hab
  refine ir_pack5_reaches fun v0 v1 v2 v3 v4 => ?_
  ir_abi_simp
  dsimp only [VDec.IR.allocasUninit, protoVerifySigIR, baseSpec, publicKeyVerifySigSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hx3, hx4, hmsg_max, hsig_max, hmsg_bnd, hsig_bnd⟩
  subst v0 v1 v2 v3 v4
  have hab0_bnd : (ab 0).toNat + 16 ≤ 2 ^ 64 := by
    have h := (hab 0 16 (by simp [protoVerifySigIR])).2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  ir_blk protoVerifySig_ir_0
  have hpair : (ptsToU64 (ab 0) .full msgPtr ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 msgBs.length)) =
      ptsTo (ab 0) .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBs.length)) := by
    unfold ptsToU64; rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]; rfl
  ir_sep_rw [hpair]
  ir_call (publicKeyVerifySigMultipart1Spec (heap pa sa) pkPtr (ab 0) msgPtr sigPtr
    dqPk .full dqMsg dqSig pk msgBs sigBs) with retVal
  swap; · exact ⟨rfl, rfl, rfl, rfl, rfl, hab0_bnd, hmsg_max, hsig_max, hmsg_bnd, hsig_bnd⟩
  ir_pure_left hret
  ir_alloca_reclaim (ab 0)
  ir_steps
  refine ret_pure_frame hret ?_; sep_cancel

/-- `pl.symAddr publicKeyVerifySigSym` (`P021` `PublicKey::verify_signature`) satisfies
`publicKeyVerifySigSpec publicKeyVerifySigPure` (`rfl`-identical to
`Cli.ExtDepsProtocol1.publicKeyVerifySigSpec`) for any `stackNeed ≥ 9472` (`0-sorry`). -/
theorem public_key_verify_sig_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : List.Vector (BitVec 8) 160 → EdPoint → Prop}
    (heap : Nat → Nat → SepProp)
    (pkPtr msgPtr sigPtr : BitVec 64) (dqPk dqMsg dqSig : Dfrac)
    (pk : PublicKey) (msgBs sigBs : List (BitVec 8)) (pa sa stackNeed : Nat)
    (hstack : 9472 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsha512 : ∀ stPtr blkPtr dqBlk st n bs, AbiCallOk onExit (pl.symAddr sha512CompressSym) ctx
      (sha512CompressBlocksCallSpec 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmont : ∀ uPtr sretPtr dqU u sign, AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montToEdRelCallSpec Rep 4096 uPtr sretPtr dqU u sign))
    (hcompress : ∀ ptPtr sretPtr dq pt P, AbiCallOk onExit (pl.symAddr edwardsCompressSym) ctx
      (edCompressRelCallSpec Rep 4096 ptPtr sretPtr dq pt P))
    (hneg : ∀ ptPtr sretPtr pt P, AbiCallOk onExit (pl.symAddr edwardsNegSym) ctx
      (edNegRelCallSpec Rep 2048 ptPtr sretPtr pt P))
    (hscalarWide : ∀ inPtr sretPtr dq a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarWideVecCallSpec 4096 inPtr sretPtr dq a))
    (hscalarMod : ∀ inPtr sretPtr a, AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym) ctx
      (scalarModVecCallSpec 2048 inPtr sretPtr a))
    (hdsmb : ∀ aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b,
      AbiCallOk onExit (pl.symAddr edwardsDoubleScalarMulSym) ctx
        (edDsmbRelCallSpec Rep 8192 aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.symAddr publicKeyVerifySigSym) ctx
      (publicKeyVerifySigSpec publicKeyVerifySigPure heap
        pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs pa sa stackNeed) := by
  rw [show pl.symAddr publicKeyVerifySigSym = pl.atomAddr publicKeyVerifySigAtom.id from hpl.sym_23]
  exact public_key_verify_sig_atom_ok heap pkPtr msgPtr sigPtr dqPk dqMsg dqSig pk msgBs sigBs
    pa sa stackNeed hstack hpl hcore hmemcpy hmemset hsha512 hmont hcompress hneg hscalarWide hscalarMod hdsmb hbb

end LibsignalBinary.Proofs.Protocol.CoreVerify2
