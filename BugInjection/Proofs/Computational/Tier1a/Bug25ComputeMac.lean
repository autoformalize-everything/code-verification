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
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.RatchetKeys2
import GeneratedLean.ProtocolAtoms
import BugInjection.Proofs.Computational.Tier1a.VDecMutCommon

/-!
# VDec Proof for `Natural/Bug25` `SignalMessage::compute_mac`

Proves `bug25_compute_mac_ok` over the canonical mutant `CodeAtom`
`bug25ComputeMacAtom` (`Bug25ComputeMacDecomp`), which hashes `&message[1..]`
instead of `message` (omitting the version byte from the HMAC input) whenever
`1 ≤ msg.length`. Takes only minimal individual callee `AbiCallOk`s (zero
`ProtocolPlacementCore` or bundled `Protocol*Ctx` dependencies).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails SepPersistent SepProp
  bupd_mono ptsTo ptsToU128 ptsToU64 ptsToU8 ptsToUninit ptsTo_append
  ptsTo_uninit_of_full pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc
)
open AtomSep.Pure (
  leBytes128_length leBytes128_word128OfBytesLE leBytes32_length
  leBytes64_length leBytes64_word64OfBytesLE word128OfBytesLE_leBytes128
  word64OfBytesLE_leBytes64
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (
  MallocngIface freeBlockBudgetSpec freeBlockBudgetSpec_frameX16
  freeBlockBudgetSpec_frameX30
)
open VerifiedLibraries.Mallocng.Pure (
  freePhysRefund mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.HMAC (
  ShaState chunks64 hmacSha256Trunc8 keyToBytes32 sha256IV toBEBytes
)
open CryptoGames.LibsignalSession (
  IdentityKey PublicKey ShaCompress computeMac macIds
)
open LibsignalBinary.Generated.Protocol (
  rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId
)
open LibsignalBinary.Proofs.Protocol.Placement (sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt resultOkNeg2Word
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  sha256CompressBlocksCallSpec sha256CompressBlocksCallSpec_frameX16
  sha256CompressBlocksCallSpec_frameX30 shaStateBytes
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec publicKeySerializeSpec_frameX16
  publicKeySerializeSpec_frameX30 publicKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit
open scoped LibsignalBinary.Proofs.Protocol.CryptoHmacInit
open LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit (
  demote_pad1_at merge_rem_pad80_at reasm_prefix96_at
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  demote_take_at hmacBytes_split_nil merge_hmac_parts7 ptsTo_split_64mul
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys2 (ptsTo_split144_u128)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter
)
open BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp
open BugInjection.Proofs.Computational.Tier1a.VDecMutCommon
open VDec.IR (AllocaId CalleeEnv IRReaches Val allocasUninit)
open VDec.Lift (
  abiCallPost abiCallSpec calleeAbiEnv_ofList calleeEntryOk_abi
  calleeEntryOk_abi_atom calleeEnvOfList
)

private abbrev hmacNewAtomId :=
  rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId

attribute [local simp]
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  sha256CompressBlocksCallSpec_frameX16 sha256CompressBlocksCallSpec_frameX30
  hmacNewFromSliceSpec_frameX16 hmacNewFromSliceSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  shaStateBytes_length sha256With_length hmacWith_length hmacKeyPadded_length
  hmacIpadBlock_length hmacOpadBlock_length toBEBytes_8_length

/-! ## 1. Parameterized `computeMacSpecOf` & `Bug25` Spec -/

/-- Parameterized `AbiSpec` for `SignalMessage::compute_mac` with custom MAC
function `macFn` and precondition `msgPre`. -/
def computeMacSpecOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) →
      List (BitVec 8))
    (msgPre : List (BitVec 8) → Prop)
    (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (msg : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed)
    m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = senderIkPtr ∧ rb.x2 = receiverIkPtr ∧
      rb.x3 = macKeyPtr ∧ rb.x4 = 32#64 ∧
      rb.x5 = msgPtr ∧ rb.x6 = BitVec.ofNat 64 msg.length ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
      msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧ msg.length < 2 ^ 58 ∧
      msgPre msg ∧
      2 * mallocPhysCost 33 ≤ physAvail ∧ 2 * mallocSlotsCost 33 ≤
        slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    IdentityKeyAt senderIkPtr dqS senderIk ∗
    IdentityKeyAt receiverIkPtr dqR receiverIk ∗
    ptsTo macKeyPtr dqKey (keyToBytes32 macKey) ∗
    ptsTo msgPtr dqMsg msg ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    IdentityKeyAt senderIkPtr dqS senderIk ∗
    IdentityKeyAt receiverIkPtr dqR receiverIk ∗
    ptsTo macKeyPtr dqKey (keyToBytes32 macKey) ∗
    ptsTo msgPtr dqMsg msg ∗
    ptsToU64 sretPtr .full resultOkNeg2Word ∗
    ptsTo (sretPtr + 8#64) .full (macFn senderIk receiverIk macKey msg) ∗
    ptsToUninit (sretPtr + 16#64) 32 ∗
    m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)

#derive_abi_frames computeMacSpecOf

/-- `Bug25` MAC evaluator: drops the leading version byte (`msg.drop 1`). -/
def bug25ComputeMacFn (F : ShaCompress)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (msg : List (BitVec 8)) : List (BitVec 8) :=
  computeMac F senderIk receiverIk macKey (msg.drop 1)

/-! ## 2. Pure & Separation-Logic Byte Helpers -/

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

local macro "ir_sha_one" F:term "," heap:term "," stPtr:term "," blkPtr:term ","
    st:term "," blk:term "," h64:term "," hAl:term "," hStBd:term "," hBlkBd:term : tactic =>
  `(tactic| (
    ir_call (sha256CompressBlocksCallSpec $F:term 4096 $heap:term $stPtr:term $blkPtr:term
      .full $st:term 1 $blk:term) with _r_sha
    swap
    · exact ⟨rfl, rfl, rfl, by decide, by decide, by simpa using $h64:term,
        $hAl:term, $hStBd:term, $hBlkBd:term⟩
    rw [chunks64_exact_one $blk:term $h64:term, List.foldl_cons, List.foldl_nil]))

local macro "ir_pk_ser" m:term "," pkPtr:term "," dq:term "," pk:term "," pa:term "," sa:term ","
    pVar:ident "," bsVar:ident "," hLen:ident "," hNe:ident "," hBnd:ident : tactic =>
  `(tactic| (
    ir_call (publicKeySerializeSpec $m:term $pkPtr:term $dq:term $pk:term $pa:term $sa:term)
      with $pVar:ident pkLen
    swap; · exact ⟨rfl, by omega, by omega⟩
    set $bsVar:ident := ($pk:term).serialize
    have $hLen:ident : ($bsVar:ident).length = 33 := by simp [$bsVar:ident, PublicKey.serialize]
    dsimp only [BoxSliceRegsOwn]; simp only [$hLen:ident, show ¬(33 = 0) by decide, ↓reduceIte]
    ir_pure_left ⟨_, $hNe:ident, $hBnd:ident, hLenEq⟩; subst hLenEq))

private theorem ptsTo_cons_eq (p : BitVec 64) (dq : Dfrac) (b : BitVec 8)
    (bs : List (BitVec 8)) (hbd : (b :: bs).length ≤ 2 ^ 64) :
    ptsTo p dq (b :: bs) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq bs) := by
  rw [show (b :: bs) = [b] ++ bs from rfl, ptsTo_append (by simp at hbd ⊢; omega)]; rfl

private theorem demote_pad_u8 (p : BitVec 64) (pad : List (BitVec 8)) (b : BitVec 8)
    (k : Nat) (hpad : pad.length = k) (hk : k < 64) :
    (ptsTo p .full pad ∗ ptsToU8 (p + BitVec.ofNat 64 k) .full b) ⊢
      |==> ptsToUninit p (k + 1) := by
  unfold ptsToU8
  rw [ptsTo_merge_at p .full pad [b] k hpad (by simp; omega)]
  exact ptsTo_demote_eq p (pad ++ [b]) (by simp [hpad])

private theorem hmacSha256Bytes_split96 (F : ShaCompress)
    (key data pad : List (BitVec 8)) (hpad : pad.length = 63 - data.length % 64) :
    let h96 := ((data.drop (64 * (data.length / 64)) ++ pad) ++
      [BitVec.ofNat 8 (data.length % 64)]) ++
      shaStateBytes ((chunks64 (data.take (64 * (data.length / 64)))).foldl F
        (F sha256IV (hmacIpadBlock F key)))
    h96.length = 96 ∧
      hmacSha256Bytes F key data pad =
        h96 ++ (leBytes64 (BitVec.ofNat 64 (1 + data.length / 64)) ++
          shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64) := by
  refine ⟨by simp [List.length_drop, hpad]; omega, ?_⟩
  unfold hmacSha256Bytes; simp [List.append_assoc]

private abbrev cmFinPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr : BitVec 64) (key data : List (BitVec 8)) (pa sa : Nat) (R : SepProp) :
    List Val → SepProp := fun rv =>
  ⌜∃ r0, rv = [.i64 r0]⌝ ∗ R ∗ ptsToU64 sretPtr .full resultOkNeg2Word ∗
  ptsTo (sretPtr + 8#64) .full (hmacSha256Trunc8 F key data) ∗
  ptsToUninit (sretPtr + 16#64) 32 ∗ m.Heap pa sa ∗
  allocasUninit ab bug25ComputeMacIR.allocas 0

private theorem ab_off_facts {a : BitVec 64} (h16 : a.toNat % 16 = 0)
    (hb : a.toNat + 400 ≤ USER_VA_LIMIT) (off sz : Nat) (hsz : off + sz ≤ 400) :
    (a + BitVec.ofNat 64 off).toNat = a.toNat + off ∧
      (a + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      (off % 4 = 0 → (a + BitVec.ofNat 64 off).toNat % 4 = 0) := by
  have hva : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hadd : (a + BitVec.ofNat 64 off).toNat = a.toNat + off := by bv_omega
  exact ⟨hadd, by omega, fun h4 => by rw [hadd]; omega⟩

private theorem word128_eq_of_le (bs1 bs2 : List (BitVec 8)) (k1 k2 : Nat)
    (h1 : k1 + 16 ≤ bs1.length) (h2 : k2 + 16 ≤ bs2.length)
    (heq : (bs1.drop k1).take 16 = (bs2.drop k2).take 16) :
    word128OfBytesLE bs1 k1 = word128OfBytesLE bs2 k2 := by
  rw [← word128OfBytesLE_leBytes128 (word128OfBytesLE bs1 k1),
    leBytes128_word128OfBytesLE h1, heq, ← leBytes128_word128OfBytesLE h2,
    word128OfBytesLE_leBytes128]

private theorem split_hmac_tail48_at (F : ShaCompress) (p240 p248 p272 p280 : BitVec 64)
    (key data pad1 : List (BitVec 8))
    (hp248 : p248 = p240 + 8#64) (hp272 : p272 = p240 + 32#64) (hp280 : p280 = p240 + 40#64)
    (hpad1 : pad1.length = 63 - data.length % 64) :
    let bs := hmacSha256Bytes F key data pad1
    (ptsTo p240 .full (leBytes128 (word128OfBytesLE bs 96) ++
        leBytes128 (word128OfBytesLE bs 112)) ∗
      ptsTo p272 .full (leBytes128 (word128OfBytesLE bs 128))) =
    (ptsToU64 p240 .full (BitVec.ofNat 64 (1 + data.length / 64)) ∗
      ptsTo p248 .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
      ptsToU64 p280 .full 1#64) := by
  dsimp only; unfold ptsToU64; set bs := hmacSha256Bytes F key data pad1
  have h144 : bs.length = 144 := hmacSha256Bytes_length F key data pad1 hpad1
  rw [hp272, ptsTo_merge_at p240 .full _ _ 32 (by simp [leBytes128_length])
    (by simp [leBytes128_length])]
  have hd96 : (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) ++
      leBytes128 (word128OfBytesLE bs 128) = bs.drop 96 := by
    symm; conv_lhs => rw [drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega)]
    simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 144), List.append_assoc]
  obtain ⟨hh96, hbs_eq⟩ := hmacSha256Bytes_split96 F key data pad1 hpad1
  rw [hd96, show bs = hmacSha256Bytes F key data pad1 from rfl, hbs_eq,
    List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
    List.nil_append, List.append_assoc,
    ptsTo_append (by simp [leBytes64_length]), leBytes64_length,
    ptsTo_append (by simp [leBytes64_length]), shaStateBytes_length,
    AtomSep.atomAddr_add_off_add p240 8 32, ← hp248, ← hp280]

private theorem outerSt_word64_trunc8 (outerSt : ShaState) :
    let w64 := word64OfBytesLE (shaStateBytes outerSt) 0
    leBytes64 (rev64 (((w64 >>> 32).truncate 32).zeroExtend 64 |||
        ((w64.truncate 32).zeroExtend 64 <<< 32))) =
      (outerSt.toList.flatMap (toBEBytes 4)).take 8 := by
  rcases outerSt with ⟨l, hl⟩
  rcases l with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ |
    ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> (try simp at hl)
  simp only [shaStateBytes, List.Vector.toList, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  set rest := leBytes32 u2 ++ (leBytes32 u3 ++ (leBytes32 u4 ++ (leBytes32 u5 ++
    (leBytes32 u6 ++ leBytes32 u7))))
  have hrest : rest.length = 24 := by simp [rest, leBytes32_length]
  have hw64 : word64OfBytesLE (leBytes32 u0 ++ (leBytes32 u1 ++ rest)) 0 =
      u0.zeroExtend 64 ||| (u1.zeroExtend 64 <<< 32) := by
    have h8 : (leBytes32 u0 ++ leBytes32 u1).length = 8 := by simp [leBytes32_length]
    have hle : leBytes64 (u0.zeroExtend 64 ||| (u1.zeroExtend 64 <<< 32)) =
        leBytes32 u0 ++ leBytes32 u1 := by
      simp only [leBytes64, leBytes32, List.cons_append, List.nil_append]
      repeat (apply congrArg₂ List.cons (by bv_solve))
      rfl
    rw [← word64OfBytesLE_leBytes64 (word64OfBytesLE _ 0),
      leBytes64_word64OfBytesLE (by simp [leBytes32_length, hrest]),
      List.drop_zero, ← List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega), ← hle, word64OfBytesLE_leBytes64]
  rw [hw64, show (u0.zeroExtend 64 ||| (u1.zeroExtend 64 <<< 32)).truncate 32 = u0 by bv_solve,
    show ((u0.zeroExtend 64 ||| (u1.zeroExtend 64 <<< 32)) >>> 32).truncate 32 = u1 by bv_solve,
    leBytes64_rev64_eq_toBEBytes_8]
  simp only [toBEBytes]
  repeat (apply congrArg₂ List.cons (by bv_solve))
  rfl

private theorem ids66_msg_drop {ids66 msg : List (BitVec 8)}
    (hids66 : ids66.length = 66) (q : Nat) :
    (ids66 ++ msg).drop (64 * (2 + q)) = (msg.drop 62).drop (64 * q) := by
  rw [show 64 * (2 + q) = 66 + (62 + 64 * q) by omega, List.drop_append,
    List.drop_of_length_le (l := ids66) (by omega), List.nil_append, hids66,
    show 66 + (62 + 64 * q) - 66 = 62 + 64 * q by omega, ← List.drop_drop]

private theorem ids66_msg_chunks64_take {ids66 msg : List (BitVec 8)}
    (hids66 : ids66.length = 66) (hge62 : 62 ≤ msg.length) (q : Nat) :
    chunks64 ((ids66 ++ msg).take (64 * (2 + q))) =
      [ids66.take 64, ids66.drop 64 ++ msg.take 62] ++
        chunks64 ((msg.drop 62).take (64 * q)) := by
  set blk1 := ids66.drop 64 ++ msg.take 62
  have hblk1_64 : blk1.length = 64 := by simp [blk1, hids66, List.length_take_of_le hge62]
  have ht : (ids66 ++ msg).take (64 * (2 + q)) =
      ids66.take 64 ++ blk1 ++ (msg.drop 62).take (64 * q) := by
    rw [show 64 * (2 + q) = 66 + (62 + 64 * q) by omega, List.take_append,
      List.take_of_length_le (l := ids66) (by omega), hids66,
      show 66 + (62 + 64 * q) - 66 = 62 + 64 * q by omega]
    conv_lhs => enter [2]; rw [← List.take_append_drop 62 msg, List.take_append,
      List.take_of_length_le (l := msg.take 62) (by rw [List.length_take_of_le hge62]; omega),
      List.length_take_of_le hge62, show 62 + 64 * q - 62 = 64 * q by omega]
    conv_lhs => enter [1]; rw [← List.take_append_drop 64 ids66]
    simp only [blk1, List.append_assoc]
  rw [ht, List.append_assoc (ids66.take 64),
    chunks64_append_of_dvd (ids66.take 64) _ (by simp [hids66]),
    chunks64_exact_one (ids66.take 64) (by simp [hids66]),
    chunks64_append_of_dvd blk1 _ (by rw [hblk1_64]), chunks64_exact_one blk1 hblk1_64]
  simp only [List.nil_append, List.cons_append]

private theorem hmacSha256Bytes_lt62 (F : ShaCompress) (key ids66 msg pad61 : List (BitVec 8))
    (hids66 : ids66.length = 66) (hlt62 : msg.length < 62) :
    ids66.drop 64 ++ msg ++ pad61.drop msg.length ++ [BitVec.ofNat 8 (2 + msg.length)] ++
      shaStateBytes ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))) ++
      leBytes64 2#64 ++ shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key (ids66 ++ msg) (pad61.drop msg.length) := by
  have htot_div : (ids66 ++ msg).length / 64 = 1 := by simp [hids66]; omega
  have htot_mod : (ids66 ++ msg).length % 64 = 2 + msg.length := by simp [hids66]; omega
  unfold hmacSha256Bytes; simp only [htot_div, htot_mod]
  rw [show 64 * 1 = 64 from rfl, show BitVec.ofNat 64 (1 + 1) = 2#64 from rfl,
    List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]

private theorem hmacSha256Bytes_ge62 (F : ShaCompress) (key ids66 msg padRem : List (BitVec 8))
    (hids66 : ids66.length = 66) (hge62 : 62 ≤ msg.length) :
    let tail := msg.drop 62; let q := tail.length / 64; let r := tail.length % 64
    let blk1 := ids66.drop 64 ++ msg.take 62
    tail.drop (64 * q) ++ padRem ++ [BitVec.ofNat 8 r] ++
      shaStateBytes ((chunks64 (tail.take (64 * q))).foldl F
        (F ((chunks64 (ids66.take 64)).foldl F (F sha256IV (hmacIpadBlock F key))) blk1)) ++
      leBytes64 (3#64 + BitVec.ofNat 64 q) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key (ids66 ++ msg) padRem := by
  dsimp only; set tail := msg.drop 62; set q := tail.length / 64; set r := tail.length % 64
  have htailLen : tail.length = msg.length - 62 := List.length_drop
  have htot_div : (ids66 ++ msg).length / 64 = 2 + q := by simp [hids66, q, htailLen]; omega
  have htot_mod : (ids66 ++ msg).length % 64 = r := by simp [hids66, r, htailLen]; omega
  have h3q : (3#64 + BitVec.ofNat 64 q) = BitVec.ofNat 64 (1 + (2 + q)) := by
    rw [show 1 + (2 + q) = 3 + q by omega, BitVec.ofNat_add]
  unfold hmacSha256Bytes; simp only [htot_div, htot_mod]
  rw [ids66_msg_drop hids66 q, ids66_msg_chunks64_take hids66 hge62 q, h3q,
    chunks64_exact_one (ids66.take 64) (by simp [hids66])]; rfl

private theorem rev32_simd_eq (x : BitVec 128) :
    VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5 x 0#128 = simdRev32_128 x := by
  unfold VDec.IR.evalSimdTwoRegMiscVal
  simp only [show (!true && (0#5 : BitVec 5) == 0#5 && (0#2 : BitVec 2) != 3#2) = false by decide,
    show (true && (0#5 : BitVec 5) == 0#5 && decide ((0#2 : BitVec 2).toNat < 2)) = true by decide,
    Bool.false_eq_true, ↓reduceIte, show 8 <<< (0#2 : BitVec 2).toNat = 8 by decide,
    show BitVec.truncate 32 ((1#64 : BitVec 64) <<< 8 - 1#64) = 0xff#32 by decide]
  norm_rev32
  simp only [show (32 / 8 - 1) * 8 = 24 by decide, show (32 / 8 - 1 - 1) * 8 = 16 by decide,
    show (32 / 8 - 1 - 2) * 8 = 8 by decide]
  rfl

/-! ## 3. VDec `CalleeEnv` & Finalize Tail (`b29..b32`) -/

private def bug25CmCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl bug25ComputeMacMachCFG.symSigs [
    fun spec => ∃ ptr pa sa, spec = abiCallSpec 3 0
      (freeBlockBudgetSpec m.Heap m.Block ptr 33 pa sa m.freeStackNeed),
    fun spec => ∃ pkPtr dqPk pk pa sa, spec = abiCallSpec 1 2
      (publicKeySerializeSpec m pkPtr dqPk pk pa sa),
    fun spec => ∃ pa sa stPtr blkPtr dqBlk st n bs, spec = abiCallSpec 3 1
      (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs),
    fun spec => ∃ dq srcBs, spec = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun spec => spec = abiCallSpec 3 1 memsetUninitSpec,
    fun spec => ∃ pa sa outPtr keyPtr dqKey key,
      spec = abiCallSpec 3 1 (hmacNewFromSliceSpec F (m.Heap pa sa) outPtr keyPtr dqKey key)
  ]

private theorem bug25_cm_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (hnoVen : ∀ off, pl.veneerAt bug25ComputeMacAtom.id off = none)
    (hdealloc33 : ∀ ptr pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr 33 pa sa m.freeStackNeed))
    (hpkSer : ∀ pkPtr dqPk pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dqPk pk pa sa))
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hhmacInit : ∀ pa sa outPtr keyPtr dqKey key,
      AbiCallOk onExit (pl.atomAddr hmacNewAtomId) ctx
        (hmacNewFromSliceSpec F (m.Heap pa sa) outPtr keyPtr dqKey key)) :
    VDec.Lift.CalleeAbiEnv onExit bug25ComputeMacAtom pl ctx
      (Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed))
      bug25ComputeMacMachCFG.symSigs (bug25CmCallees F m)
      bug25ComputeMacMachCFG.sretSyms := by
  have hmaxL : 4640 ≤ Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) := Nat.le_max_left _ _
  have hmaxM : 32 + m.mallocStackNeed ≤ Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hmaxF : m.freeStackNeed ≤ Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hnv : ∀ {t : AtomSep.ObjLink.TargetRef} (r : AtomSep.ObjLink.RelocSite),
      r ∈ bug25ComputeMacAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = t → pl.veneerAt bug25ComputeMacAtom.id r.offset = none :=
    fun r _ _ _ => hnoVen r.offset
  exact calleeAbiEnv_ofList fun i _ h => match i with
  | 0 => by
    cases h; exact calleeEntryOk_abi rfl hnv
      fun _ ⟨ptr, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [freeBlockBudgetSpec]; omega, hdealloc33 ptr pa sa⟩
  | 1 => by
    cases h; exact calleeEntryOk_abi rfl hnv
      fun _ ⟨pkPtr, dqPk, pk, pa, sa, hs⟩ => ⟨_, hs, {}, by dsimp [publicKeySerializeSpec]; omega, hpkSer pkPtr dqPk pk pa sa⟩
  | 2 => by
    cases h; exact calleeEntryOk_abi rfl hnv
      fun _ ⟨pa, sa, stPtr, blkPtr, dqBlk, st, n, bs, hs⟩ => ⟨_, hs, {}, by dsimp [sha256CompressBlocksCallSpec]; omega, hsha256 pa sa stPtr blkPtr dqBlk st n bs⟩
  | 3 => by
    cases h; exact calleeEntryOk_abi rfl hnv
      fun _ ⟨dq, srcBs, hs⟩ => ⟨_, hs, {}, Nat.zero_le _, hmemcpy dq srcBs⟩
  | 4 => by
    cases h; exact calleeEntryOk_abi rfl hnv
      fun _ hs => ⟨_, hs, {}, Nat.zero_le _, hmemset⟩
  | 5 => by
    cases h; exact calleeEntryOk_abi_atom rfl hnv
      fun _ ⟨pa, sa, outPtr, keyPtr, dqKey, key, hs⟩ => ⟨_, hs, {}, by dsimp [hmacNewFromSliceSpec]; omega, hhmacInit pa sa outPtr keyPtr dqKey key⟩
  | _ + 6 => by cases h

/-- `b31..b32`: final inner SHA-256 block compression, outer SHA-256 compression,
8-byte MAC truncation into `sretPtr`, and full 400-byte stack reclamation. -/
private theorem bug25_finalize_b31 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (sretPtr : BitVec 64) (key data : List (BitVec 8)) (pa sa : Nat) (R : SepProp)
    (innerCur : ShaState) (blkIn : List (BitVec 8))
    (hab16 : (ab 0).toNat % 16 = 0) (habBnd : (ab 0).toNat + 400 ≤ USER_VA_LIMIT)
    (hdataLt : data.length < 2 ^ 59) (hblkIn56 : blkIn.length = 56)
    (hfinEq : F innerCur (blkIn ++ toBEBytes 8
      (BitVec.ofNat 64 ((1 + data.length / 64) * 512 + data.length % 64 * 8))) =
      sha256FinalizeState F (64 + data.length) (data.drop (64 * (data.length / 64)))
        ((chunks64 (data.take (64 * (data.length / 64)))).foldl F
          (F sha256IV (hmacIpadBlock F key)))) :
    let sp := ab 0
    let pos := data.length % 64
    let nblk := data.length / 64
    let opadSt := F sha256IV (hmacOpadBlock F key)
    IRReaches bug25ComputeMacIR (bug25CmCallees F m) ab
      (cmFinPost F m ab sretPtr key data pa sa R)
      31 [.i64 (BitVec.ofNat 64 (1 + nblk)), .i64 (BitVec.ofNat 64 pos),
          .i64 0x80#64, .i64 sretPtr]
      (R ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit sp 144 ∗
        ptsTo (sp + 144#64) .full blkIn ∗ ptsToUninit (sp + 200#64) 8 ∗
        ptsTo (sp + 208#64) .full (shaStateBytes innerCur) ∗
        ptsToUninit (sp + 240#64) 8 ∗
        ptsTo (sp + 248#64) .full (shaStateBytes opadSt) ∗
        ptsToU64 (sp + 280#64) .full 1#64 ∗
        ptsToUninit (sp + 288#64) 112 ∗ m.Heap pa sa)
      (tailPost := fun _ => ⌜False⌝) := by
  intro sp pos nblk opadSt
  set innerSt := sha256FinalizeState F (64 + data.length) (data.drop (64 * nblk))
    ((chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key)))
  set outerHi := ([0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64)
  set outerBlk := innerSt.toList.flatMap (toBEBytes 4) ++ [0x80#8] ++
    List.replicate 23 0#8 ++ toBEBytes 8 768#64
  set outerSt := F opadSt outerBlk
  set blkFull := blkIn ++ toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8))
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
  have hblkFull64 : blkFull.length = 64 := by simp [blkFull, hblkIn56]
  have houterHi32 : outerHi.length = 32 := by decide
  have hi32 : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by
    rw [← shaStateBytes_rev32_pair_eq]; simp [leBytes128_length]
  have houter64 : outerBlk.length = 64 := by simp [outerBlk, hi32]
  have h208_f := ab_off_facts hab16 habBnd 208 32 (by omega)
  have h248_f := ab_off_facts hab16 habBnd 248 32 (by omega)
  have h304_f := ab_off_facts hab16 habBnd 304 64 (by omega)
  have hbitlen : ((BitVec.ofNat 64 (1 + nblk) <<< 9) ||| (BitVec.ofNat 64 pos <<< 3)) =
      BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8) := by
    rw [show (1 + nblk) * 512 + pos * 8 = 8 * (64 * (1 + nblk) + pos) by omega]
    exact bitlen_orr_eq (nblk := 1 + nblk) (pos := pos) hpos64 (by omega)
  ir_alloca_split (sp + 288#64), [16, 32, 32, 32]
  rw [ptsTo_split_at (sp + 144#64) .full blkIn 32 (by omega) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_blk bug25ComputeMac_ir_31
  rw [hbitlen, show sp + 0xc8#64 = sp + 200#64 by bv_omega]
  ir_sep_rw [Entails.of_eq (show ptsToU64 (sp + 200#64) .full
      (rev64 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8))) =
      ptsTo (sp + 200#64) .full (toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8))) by
    unfold ptsToU64; rw [leBytes64_rev64_eq_toBEBytes_8])]
  set blkHi := blkIn.drop 32 ++ toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8))
  have hblkHi32 : blkHi.length = 32 := by simp [blkHi, hblkIn56]
  have hm24_8 : (ptsTo (sp + 176#64) .full (blkIn.drop 32) ∗
      ptsTo (sp + 200#64) .full (toBEBytes 8 (BitVec.ofNat 64 ((1 + nblk) * 512 + pos * 8)))) =
      (ptsTo (sp + 176#64) .full (blkHi.take 16) ∗
        ptsTo (sp + 176#64 + 16#64) .full (blkHi.drop 16)) := by
    rw [show sp + 200#64 = sp + 176#64 + 24#64 by bv_omega,
      ptsTo_merge_at (sp + 176#64) .full _ _ 24 (by simp [hblkIn56]) (by simp)]
    exact ptsTo_split_at (sp + 176#64) .full blkHi 16 (by omega) (by omega)
  ir_sep_rw [hm24_8]; ir_steps
  have hm_blk : (ptsTo (sp + 304#64) .full (blkIn.take 32) ∗ ptsTo (sp + 336#64) .full blkHi) =
      ptsTo (sp + 304#64) .full blkFull := by
    rw [show sp + 336#64 = sp + 304#64 + 32#64 by bv_omega,
      ptsTo_merge_at (sp + 304#64) .full _ _ 32 (by simp [hblkIn56]) (by simp [hblkHi32])]
    congr 1; dsimp only [blkHi, blkFull]; rw [← List.append_assoc, List.take_append_drop]
  ir_sep_rw [hm_blk]
  ir_sha_one F, (m.Heap pa sa), (sp + 208#64), (sp + 304#64), innerCur, blkFull, hblkFull64,
    (h208_f.2.2 (by decide)), h208_f.2.1, (by rw [hblkFull64]; exact h304_f.2.1)
  rw [hfinEq]
  ir_sep_rw [ptsTo_demote_eq (sp + 304#64) blkFull hblkFull64,
    ptsTo_demote_eq (sp + 144#64) (blkIn.take 32) (n := 32) (by simp [hblkIn56]),
    ptsTo_demote_eq (sp + 176#64) (blkHi.take 16) (n := 16) (by simp [hblkHi32]),
    ptsTo_demote_eq (sp + 176#64 + 16#64) (blkHi.drop 16) (n := 16) (by simp [hblkHi32])]
  ir_alloca_reclaim (sp + 176#64), 32, [16, 16]
  ir_alloca_split (sp + 176#64), [1, 8, 8, 15]
  rw [show sp + 176#64 + 1#64 = sp + 144#64 + 0x21#64 by bv_omega,
    show sp + 176#64 + 9#64 = sp + 144#64 + 0x29#64 by bv_omega,
    show sp + 176#64 + 17#64 = sp + 193#64 by bv_omega]
  ir_alloca_split (sp + 304#64), [32, 32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hinner32 : (shaStateBytes innerSt).length = 32 := shaStateBytes_length _
  ir_steps
  rw [show List.take 7 (leBytes64 0#64) = List.replicate 7 0#8 by decide]
  have hwi0 : word128OfBytesLE ((shaStateBytes innerSt).take 16) 0 =
      word128OfBytesLE (shaStateBytes innerSt) 0 :=
    word128_eq_of_le _ _ 0 0 (by simp) (by simp) (by simp)
  have hwi16 : word128OfBytesLE ((shaStateBytes innerSt).drop 16) 0 =
      word128OfBytesLE (shaStateBytes innerSt) 16 :=
    word128_eq_of_le _ _ 0 16 (by simp) (by simp) (by simp)
  rw [hwi0, hwi16,
    show (BitVec.zeroExtend 64 (0x100#32 : BitVec 32) ||| ((1 : BitVec 64) <<< (9 % 64))) =
      768#64 by decide,
    show BitVec.truncate 8 (128#64 : BitVec 64) = 0x80#8 by decide]
  simp only [word128OfBytesLE_leBytes128]
  have hlo304 : (ptsTo (sp + 304#64) .full (leBytes128 (VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5
        (word128OfBytesLE ((shaStateBytes innerSt).take 16) 0) 0#128)) ∗
      ptsTo (sp + 304#64 + 16#64) .full (leBytes128 (VDec.IR.evalSimdTwoRegMiscVal true true 0#2 0#5
        (word128OfBytesLE ((shaStateBytes innerSt).drop 16) 0) 0#128))) =
      ptsTo (sp + 304#64) .full (innerSt.toList.flatMap (toBEBytes 4)) := by
    rw [rev32_simd_eq, rev32_simd_eq, hwi0, hwi16, ptsTo_merge_at (sp + 304#64) .full _ _ 16
      (leBytes128_length _) (by simp [leBytes128_length])]
    congr 1; exact shaStateBytes_rev32_pair_eq innerSt
  have hhi176 : (ptsToU8 (sp + 176#64) .full 0x80#8 ∗ ptsToU64 (sp + 177#64) .full 0#64 ∗
      ptsTo (sp + 185#64) .full (List.replicate 7 0#8) ∗ ptsToU64 (sp + 192#64) .full 0#64 ∗
      ptsToU64 (sp + 192#64 + 8#64) .full (rev64 768#64)) =
      ptsTo (sp + 176#64) .full outerHi := by
    unfold ptsToU8 ptsToU64
    rw [leBytes64_rev64_eq_toBEBytes_8,
      show sp + 177#64 = sp + 176#64 + 1#64 by bv_omega,
      show sp + 185#64 = sp + 176#64 + 9#64 by bv_omega,
      show sp + 192#64 = sp + 176#64 + 16#64 by bv_omega,
      show sp + 176#64 + 16#64 + 8#64 = sp + 176#64 + 24#64 by bv_omega,
      show leBytes64 0#64 = List.replicate 8 0#8 by decide]
    simp only [← sepConj_assoc]
    rw [ptsTo_merge_at (sp + 176#64) .full _ _ 1 rfl (by decide),
      ptsTo_merge_at (sp + 176#64) .full _ _ 9 (by decide) (by decide),
      ptsTo_merge_at (sp + 176#64) .full _ _ 16 (by decide) (by decide),
      ptsTo_merge_at (sp + 176#64) .full _ _ 24 (by decide) (by decide)]
    rfl
  ir_sep_rw [hlo304, hhi176]; ir_steps
  have hm_outer : (ptsTo (sp + 304#64) .full (innerSt.toList.flatMap (toBEBytes 4)) ∗
      ptsTo (sp + 336#64) .full outerHi) = ptsTo (sp + 304#64) .full outerBlk := by
    rw [show sp + 336#64 = sp + 304#64 + 32#64 by bv_omega,
      ptsTo_merge_at (sp + 304#64) .full _ outerHi 32 hi32 (by rw [houterHi32]; omega)]
    congr 1; simp [outerBlk, outerHi, List.append_assoc]
  ir_sep_rw [hm_outer]
  ir_sha_one F, (m.Heap pa sa), (sp + 248#64), (sp + 304#64), opadSt, outerBlk, houter64,
    (h248_f.2.2 (by decide)), h248_f.2.1, (by rw [houter64]; exact h304_f.2.1)
  ir_alloca_reclaim (sp + 304#64), 64; ir_alloca_reclaim (sp + 144#64), 64
  ir_alloca_split (sp + 144#64), [32, 31, 1]
  ir_alloca_split (sp + 304#64), [32, 32]; ir_alloca_split sretPtr, [16, 32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have houterSplit : ptsTo (sp + 248#64) .full (shaStateBytes outerSt) =
      (ptsToU64 (sp + 248#64) .full (word64OfBytesLE (shaStateBytes outerSt) 0) ∗
        ptsTo (sp + 248#64 + 8#64) .full ((shaStateBytes outerSt).drop 8)) := by
    conv_lhs => rw [ptsTo_split_at (sp + 248#64) .full (shaStateBytes outerSt) 8 (by simp) (by simp)]
    unfold ptsToU64; rw [leBytes64_word64OfBytesLE (by simp), List.drop_zero]
  ir_sep_rw [houterSplit]; ir_steps
  have houter32 : (shaStateBytes outerSt).length = 32 := shaStateBytes_length _
  simp only [word128OfBytesLE_leBytes128]
  ir_sep_rw [← houterSplit]; ir_alloca_reclaim sp, 400
  ir_blk bug25ComputeMac_ir_32
  dsimp only [cmFinPost]
  refine pure_sepConj_intro_left ⟨_, rfl⟩ ?_
  have hmac_eq : ptsToU64 (sretPtr + (8 : BitVec 64)) .full
      (rev64 (((word64OfBytesLE (shaStateBytes outerSt) 0 >>> 32).truncate 32).zeroExtend 64 |||
        ((word64OfBytesLE (shaStateBytes outerSt) 0).truncate 32).zeroExtend 64 <<< 32)) =
      ptsTo (sretPtr + (8 : BitVec 64)) .full (hmacSha256Trunc8 F key data) := by
    unfold ptsToU64 hmacSha256Trunc8
    rw [outerSt_word64_trunc8 outerSt, ← hmacFinalize_eq_hmacWith F key data]
  rw [hmac_eq]; unfold resultOkNeg2Word
  simp only [allocasUninit, bug25ComputeMacIR]; sep_frame

/-- `b29..b30`: inline `Hmac<Sha256>::finalize_fixed` dispatch into `bug25_finalize_b31`. -/
private theorem bug25_finalize_b29 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (sretPtr : BitVec 64) (key data pad : List (BitVec 8)) (pa sa : Nat) (R : SepProp)
    (hab16 : (ab 0).toNat % 16 = 0) (habBnd : (ab 0).toNat + 400 ≤ USER_VA_LIMIT)
    (hpad : pad.length = 63 - data.length % 64) (hdataLt : data.length < 2 ^ 59) :
    IRReaches bug25ComputeMacIR (bug25CmCallees F m) ab
      (cmFinPost F m ab sretPtr key data pa sa R) 29 [.i64 sretPtr]
      (R ∗ ptsToUninit sretPtr 48 ∗
        ptsTo (ab 0) .full (hmacSha256Bytes F key data pad) ∗
        ptsToUninit (ab 0 + 144#64) 256 ∗ m.Heap pa sa)
      (tailPost := fun _ => ⌜False⌝) := by
  let sp := ab 0
  set pos := data.length % 64
  set nblk := data.length / 64
  set rem := data.drop (64 * nblk)
  set inner0 := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key)
  set bs := hmacSha256Bytes F key data pad
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
  have hremLen : rem.length = pos := by simp [rem, pos, nblk]; omega
  have hbs144 : bs.length = 144 := hmacSha256Bytes_length F key data pad hpad
  have h144_f := ab_off_facts hab16 habBnd 144 256 (by omega)
  have h208_f := ab_off_facts hab16 habBnd 208 32 (by omega)
  have h304_f := ab_off_facts hab16 habBnd 304 64 (by omega)
  have hbs_split : ptsTo sp .full bs =
      (ptsTo sp .full (bs.take 32) ∗ ptsTo (sp + 32#64) .full ((bs.drop 32).take 32) ∗
       ptsTo (sp + 64#64) .full ((bs.drop 64).take 32) ∗
       ptsTo (sp + 96#64) .full ((bs.drop 96).take 32) ∗
       ptsTo (sp + 128#64) .full (bs.drop 128)) := by
    rw [ptsTo_split_at sp .full bs 32 (by omega) (by omega),
      ptsTo_split_at (sp + 32#64) .full (bs.drop 32) 32 (by simp [hbs144]) (by simp [hbs144]),
      List.drop_drop, ptsTo_split_at (sp + 32#64 + 32#64) .full (bs.drop 64) 32 (by simp [hbs144]) (by simp [hbs144]),
      List.drop_drop, ptsTo_split_at (sp + 32#64 + 32#64 + 32#64) .full (bs.drop 96) 32 (by simp [hbs144]) (by simp [hbs144]),
      List.drop_drop]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hw_lo : ∀ k, k + 32 ≤ 144 →
      word128OfBytesLE (((bs.drop k).take 32).take 16) 0 = word128OfBytesLE bs k := fun k hk =>
    word128_eq_of_le _ _ 0 k (by simp [hbs144]; omega) (by omega)
      (by simp [List.take_take])
  have hw_hi : ∀ k, k + 32 ≤ 144 →
      word128OfBytesLE (((bs.drop k).take 32).drop 16) 0 = word128OfBytesLE bs (k + 16) :=
    fun k hk => word128_eq_of_le _ _ 0 (k + 16) (by simp [hbs144]; omega) (by omega)
      (by simp [List.drop_take, List.take_take, List.drop_drop])
  have hw_drop128 : word128OfBytesLE (bs.drop 128) 0 = word128OfBytesLE bs 128 :=
    word128_eq_of_le _ _ 0 128 (by simp [hbs144]) (by omega) (by simp)
  ir_alloca_split (sp + 144#64), [16, 32, 16, 32, 32, 16, 112]
  rw [hbs_split]
  ir_blk bug25ComputeMac_ir_29
  rw [hw_lo 96 (by omega), hw_hi 96 (by omega), hw_drop128, hw_lo 32 (by omega),
    hw_hi 32 (by omega), show word128OfBytesLE ((bs.take 32).take 16) 0 = word128OfBytesLE bs 0
      from by simpa using hw_lo 0 (by omega),
    show word128OfBytesLE ((bs.take 32).drop 16) 0 = word128OfBytesLE bs 16
      from by simpa using hw_hi 0 (by omega)]
  have htake32_eq : ∀ k, k + 32 ≤ 144 →
      (bs.drop k).take 32 = leBytes128 (word128OfBytesLE bs k) ++
        leBytes128 (word128OfBytesLE bs (k + 16)) := fun k hk => by
    rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega)]
    conv_lhs => rw [← List.take_append_drop 16 ((bs.drop k).take 32)]
    simp [List.take_take, List.drop_take, List.drop_drop]
  rw [show sp + 144#64 + 96#64 = sp + 240#64 by bv_omega,
    show sp + 144#64 + 128#64 = sp + 272#64 by bv_omega, htake32_eq 96 (by omega)]
  ir_sep_rw [Entails.of_eq (split_hmac_tail48_at F (sp + 240#64) (sp + 248#64)
    (sp + 272#64) (sp + 280#64) key data pad (by bv_omega) (by bv_omega) (by bv_omega) hpad)]
  ir_steps
  obtain ⟨h96len, hbs_split96⟩ := hmacSha256Bytes_split96 F key data pad hpad
  have h96len' : (((rem ++ pad) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes inner0).length = 96 :=
    h96len
  have htake96 : bs.take 96 = ((rem ++ pad) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes inner0 := by
    rw [show bs = hmacSha256Bytes F key data pad from rfl, hbs_split96,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hc48 : leBytes128 (word128OfBytesLE bs 48) = (rem ++ pad).drop 48 ++ [BitVec.ofNat 8 pos] :=
    chunk48_hmacBytes_eq F key data pad hpad
  rw [hc48, ptsTo_append (by simp [hremLen, hpad]; omega),
    show ((rem ++ pad).drop 48).length = 15 by simp [hremLen, hpad]; omega]
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  ir_steps
  rw [hw_lo 64 (by omega), hw_hi 64 (by omega), htake32_eq 64 (by omega)]
  have hm0_48 : (ptsTo (sp + 144#64) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
      ptsTo (sp + 160#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
      ptsTo (sp + 176#64) .full (leBytes128 (word128OfBytesLE bs 32))) =
      ptsTo (sp + 144#64) .full ((leBytes128 (word128OfBytesLE bs 0) ++
        leBytes128 (word128OfBytesLE bs 16)) ++ leBytes128 (word128OfBytesLE bs 32)) := by
    rw [show sp + 160#64 = sp + 144#64 + 16#64 by bv_omega,
      show sp + 176#64 = sp + 144#64 + 32#64 by bv_omega, ← sepConj_assoc,
      ptsTo_merge_at (sp + 144#64) .full _ _ 16 (leBytes128_length _) (by simp [leBytes128_length]),
      ptsTo_merge_at (sp + 144#64) .full _ _ 32 (by simp [leBytes128_length])
        (by simp [leBytes128_length])]
  ir_sep_rw [hm0_48, reasm_prefix96_at (sp + 144#64) (sp + 192#64) (sp + 207#64)
    (sp + 208#64) rem pad (shaStateBytes inner0) bs pos (by bv_omega) (by bv_omega) (by bv_omega)
    hpos64 hremLen hpad (shaStateBytes_length _) htake96 (by omega) (by omega),
    demote_pad1_at (sp + 144#64) pad pos hpos64 hpad
      (by have := h144_f.1; have := h144_f.2.1; dsimp only [sp] at *; omega)]
  have hpos_zx : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.ofNat 8 pos)) =
      BitVec.ofNat 64 pos := by bv_omega
  rw [show (List.drop 15 (List.drop 48 (rem ++ pad) ++ [BitVec.ofNat 8 pos])).headD 0#8 =
      BitVec.ofNat 8 pos by
      have hlen15 : (List.drop 48 (rem ++ pad)).length = 15 := by simp [hremLen, hpad]; omega
      rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega)]; rfl,
    show BitVec.ofInt 64 144 = 144#64 by decide, hpos_zx,
    show sp + (144 : BitVec 64) = ab 0 + 144#64 from rfl]
  ir_steps
  rw [show (BitVec.ofNat 64 pos ^^^ 63#64) = BitVec.ofNat 64 (63 - pos) by
        have h1 := eor63_of_lt64 hpos64
        rwa [show BitVec.zeroExtend 64 (BitVec.ofNat 8 pos) = BitVec.ofNat 64 pos by bv_omega] at h1,
    show ab 0 + (144#64 + (BitVec.ofNat 64 pos + 1#64)) =
      sp + 144#64 + BitVec.ofNat 64 (pos + 1) by dsimp only [sp]; bv_omega]
  ir_sep_rw [show ptsToUninit (sp + 144#64 + BitVec.ofNat 64 (pos + 1)) (63 - pos) =
      ptsToUninit (sp + 144#64 + BitVec.ofNat 64 (pos + 1)) (BitVec.ofNat 64 (63 - pos)).toNat by
    congr 1; simp [BitVec.toNat_ofNat]; omega]
  ir_call memsetUninitSpec with _r_ms
  swap; · exact by have := h144_f.1; have := h144_f.2.1; dsimp only [sp] at *; bv_omega
  rw [show (BitVec.ofNat 64 (63 - pos)).toNat = 63 - pos by bv_omega,
    ← htake32_eq 64 (by omega), ← htake32_eq 96 (by omega)]
  ir_sep_rw [← hbs_split]; ir_alloca_reclaim sp, 144; ir_alloca_reclaim (sp + 240#64), 8
  rw [show BitVec.truncate 8 (0x80#32 : BitVec 32) = 0x80#8 by decide,
    show BitVec.truncate 8 (BitVec.zeroExtend 64 0#32) = 0#8 by decide]
  ir_sep_rw [merge_rem_pad80_at (sp + 144#64)
    (sp + 144#64 + BitVec.ofNat 64 pos) (sp + 144#64 + BitVec.ofNat 64 (pos + 1))
    rem pos rfl rfl hremLen hpos64]
  ir_steps
  have h1nblk : word64OfBytesLE (List.take 8 (List.take 32 (List.drop 96 bs))) 0 =
      BitVec.ofNat 64 (1 + nblk) := by
    have hdrop96 : bs.drop 96 = leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++
        shaStateBytes opadSt ++ leBytes64 1#64 := by
      rw [show bs = hmacSha256Bytes F key data pad from rfl, hbs_split96,
        List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [hdrop96, List.take_take, Nat.min_eq_left (by decide : 8 ≤ 32), List.append_assoc,
      List.take_append_of_le_length (by simp [leBytes64_length]),
      List.take_of_length_le (by simp [leBytes64_length]), word64OfBytesLE_leBytes64]
  rw [h1nblk, AtomSep.conditionHolds_HI_subPState, hpos_zx,
    show BitVec.zeroExtend 64 (128#32 : BitVec 32) = 128#64 by decide]
  by_cases hlt56 : pos < 56
  · rw [show decide (7#64 < BitVec.ofNat 64 (63 - pos)) = true by rw [decide_eq_true_eq]; bv_omega]
    ir_branch_bv hbr; swap; · exact Bool.noConfusion hbr
    set blkIn := rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8
    have hblkIn56 : blkIn.length = 56 := by simp [blkIn, hremLen]; omega
    rw [show rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8 = blkIn ++ List.replicate 8 0#8 by
          rw [show 63 - pos = (55 - pos) + 8 by omega, List.replicate_add, ← List.append_assoc],
      ptsTo_append (by simp [hblkIn56]), hblkIn56,
      show sp + (144 : BitVec 64) + 56#64 = sp + 200#64 by bv_omega]
    ir_sep_rw [ptsTo_demote_eq (sp + 200#64) (List.replicate 8 0#8) (n := 8) (by simp)]
    refine IRReaches.conseq (by sep_frame)
      (bug25_finalize_b31 F m ab sretPtr key data pa sa R inner0 blkIn hab16 habBnd hdataLt
        hblkIn56 (by
          unfold sha256FinalizeState
          have hdl : (data.drop (64 * (data.length / 64))).length = pos := hremLen
          simp only [hdl, hlt56, ↓reduceIte, blkIn, List.append_assoc]
          congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; omega))
  · rw [show decide (7#64 < BitVec.ofNat 64 (63 - pos)) = false by rw [decide_eq_false_iff_not]; bv_omega]
    ir_branch_bv hbr; · exact Bool.noConfusion hbr
    set blk1 := rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8
    have hblk1_64 : blk1.length = 64 := by simp [blk1, hremLen]; omega
    ir_alloca_split (sp + 288#64), [16, 32, 32, 32]
    ir_sep_rw [ptsTo_split_at (sp + 144#64) .full blk1 32 (by omega) (by omega)]
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    ir_blk bug25ComputeMac_ir_30
    have hm_b1 : (ptsTo (sp + 304#64) .full (blk1.take 32) ∗
        ptsTo (sp + 336#64) .full (blk1.drop 32)) = ptsTo (sp + 304#64) .full blk1 := by
      rw [show sp + 336#64 = sp + 304#64 + 32#64 by bv_omega,
        ptsTo_merge_at (sp + 304#64) .full _ _ 32 (by simp [hblk1_64]) (by simp [hblk1_64]),
        List.take_append_drop]
    ir_sep_rw [hm_b1]
    ir_sha_one F, (m.Heap pa sa), (sp + 208#64), (sp + 304#64), inner0, blk1, hblk1_64,
      (h208_f.2.2 (by decide)), h208_f.2.1, (by rw [hblk1_64]; exact h304_f.2.1)
    ir_alloca_reclaim (sp + 288#64), 112
    ir_sep_rw [ptsTo_demote_eq (sp + 144#64) (blk1.take 32) (n := 32) (by simp [hblk1_64]),
      ptsTo_demote_eq (sp + 176#64) (blk1.drop 32) (n := 32) (by simp [hblk1_64])]
    ir_alloca_split (sp + 176#64), [16, 8, 8]
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    ir_steps
    have hz56 : (ptsTo (sp + 144#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 144#64 + 16#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 176#64) .full (leBytes128 0#128) ∗
        ptsToU64 (sp + 192#64) .full 0#64) =
        ptsTo (sp + 144#64) .full (List.replicate 56 0#8) := by
      unfold ptsToU64
      rw [show leBytes128 0#128 = List.replicate 16 0#8 by decide,
        show leBytes64 0#64 = List.replicate 8 0#8 by decide,
        show sp + 176#64 = sp + 144#64 + 32#64 by bv_omega,
        show sp + 192#64 = sp + 144#64 + 48#64 by bv_omega]
      simp only [← sepConj_assoc]
      rw [ptsTo_merge_at (sp + 144#64) .full _ _ 16 (by decide) (by decide),
        ptsTo_merge_at (sp + 144#64) .full _ _ 32 (by decide) (by decide),
        ptsTo_merge_at (sp + 144#64) .full _ _ 48 (by decide) (by decide)]; rfl
    ir_sep_rw [hz56]
    refine IRReaches.conseq (by sep_frame)
      (bug25_finalize_b31 F m ab sretPtr key data pa sa R (F inner0 blk1)
        (List.replicate 56 0#8) hab16 habBnd hdataLt (by simp) (by
          unfold sha256FinalizeState
          have hdl : (data.drop (64 * (data.length / 64))).length = pos := hremLen
          simp only [hdl, hlt56, ↓reduceIte, blk1]
          congr 1; congr 1; congr 1; congr 1; congr 1; omega))

/-! ## 4. Message Tail (`b22..b28`) & Top-Level `bug25_compute_mac_ok` -/

private theorem bug25_msg_tail_b22 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) (ab : VDec.IR.AllocaId → BitVec 64)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (b0 : BitVec 8) (msg1 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hab16 : (ab 0).toNat % 16 = 0) (habBnd : (ab 0).toNat + 400 ≤ USER_VA_LIMIT)
    (hmsg1Nw : (msgPtr + 1#64).toNat + msg1.length ≤ 2 ^ 64)
    (hmsgMax : (b0 :: msg1).length < 2 ^ 58) :
    let sp := ab 0
    let key := keyToBytes32 macKey
    let sBs := senderIk.publicKey.serialize
    let rBs := receiverIk.publicKey.serialize
    let blk0 := sBs ++ rBs.take 31
    let pad61 := (blk0.drop 2).take 61
    let spec := computeMacSpecOf (bug25ComputeMacFn F) (fun bs => 1 ≤ bs.length) m
      sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr dqS dqR dqKey dqMsg
      senderIk receiverIk macKey (b0 :: msg1) physAvail slotsAvail
    let args := [.i64 sretPtr, .i64 senderIkPtr, .i64 receiverIkPtr, .i64 macKeyPtr,
      .i64 32#64, .i64 msgPtr, .i64 (BitVec.ofNat 64 (b0 :: msg1).length)]
    IRReaches bug25ComputeMacIR (bug25CmCallees F m) ab
      (fun rv => VDec.Lift.abiCallPost spec args 1 rv ∗
        VDec.IR.allocasUninit ab bug25ComputeMacIR.allocas 0)
      22 [.i64 (BitVec.ofNat 64 (b0 :: msg1).length), .i64 msgPtr, .i64 sretPtr]
      (IdentityKeyAt senderIkPtr dqS senderIk ∗ IdentityKeyAt receiverIkPtr dqR receiverIk ∗
        ptsTo macKeyPtr dqKey key ∗ ptsToU8 msgPtr dqMsg b0 ∗
        ptsTo (msgPtr + 1#64) dqMsg msg1 ∗ ptsToUninit sretPtr 48 ∗
        ptsTo sp .full (rBs.drop 31) ∗ ptsTo (sp + 2#64) .full pad61 ∗
        ptsToU8 (sp + 63#64) .full 2#8 ∗
        ptsTo (sp + 64#64) .full (shaStateBytes (F (F sha256IV (hmacIpadBlock F key)) blk0)) ∗
        ptsToU64 (sp + 96#64) .full 2#64 ∗
        ptsTo (sp + 104#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
        ptsToU64 (sp + 136#64) .full 1#64 ∗
        ptsToUninit (sp + 144#64) 256 ∗
        m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))
      (tailPost := VDec.Lift.abiCallPost spec args 1) := by
  intro sp key sBs rBs blk0 pad61 spec args
  have hsLen : sBs.length = 33 := by simp [sBs, PublicKey.serialize]
  have hrLen : rBs.length = 33 := by simp [rBs, PublicKey.serialize]
  have hblk0_64 : blk0.length = 64 := by simp [blk0, hsLen, hrLen]
  have hpad61 : pad61.length = 61 := by simp [pad61, hblk0_64]
  have h0_f := ab_off_facts hab16 habBnd 0 144 (by omega)
  have h64_f := ab_off_facts hab16 habBnd 64 32 (by omega)
  set msgPtr1 := msgPtr + 1#64
  set ids66 := (macIds senderIk receiverIk).toList
  have hids66_eq : ids66 = sBs ++ rBs := rfl
  have hids66_len : ids66.length = 66 := by simp [hids66_eq, hsLen, hrLen]
  have hids66_take : ids66.take 64 = blk0 := by
    rw [hids66_eq, List.take_append, List.take_of_length_le (by omega : sBs.length ≤ 64), hsLen]
  have hids66_drop : ids66.drop 64 = rBs.drop 31 := by
    rw [hids66_eq, List.drop_append, List.drop_of_length_le (l := sBs) (by omega),
      List.nil_append, hsLen]
  have hmsgHeadSplit := ptsTo_cons_eq msgPtr dqMsg b0 msg1 (by simp at hmsgMax ⊢; omega)
  let Rbase := IdentityKeyAt senderIkPtr dqS senderIk ∗ IdentityKeyAt receiverIkPtr dqR receiverIk ∗
    ptsTo macKeyPtr dqKey key ∗ ptsToU8 msgPtr dqMsg b0
  let Rmsg := Rbase ∗ ptsTo msgPtr1 dqMsg msg1
  let post := fun rv => abiCallPost spec args 1 rv ∗ allocasUninit ab bug25ComputeMacIR.allocas 0
  have hfin : ∀ (padFin : List (BitVec 8)), padFin.length = 63 - (ids66 ++ msg1).length % 64 →
      IRReaches bug25ComputeMacIR (bug25CmCallees F m) ab post 29 [.i64 sretPtr]
        (Rmsg ∗ ptsToUninit sretPtr 48 ∗
          ptsTo sp .full (hmacSha256Bytes F key (ids66 ++ msg1) padFin) ∗
          ptsToUninit (sp + 144#64) 256 ∗
          m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))
        (tailPost := abiCallPost spec args 1) := by
    intro padFin hpadFin
    refine IRReaches.conseq (by sep_frame) (IRReaches.mono_posts (fun rv => ?_)
      (fun _ => AtomSep.false_elim _)
      (bug25_finalize_b29 F m ab sretPtr key (ids66 ++ msg1) padFin
        (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail) Rmsg
        hab16 habBnd hpadFin (by simp [hids66_len] at hmsgMax ⊢; omega)))
    dsimp only [cmFinPost, post, Rmsg, Rbase]
    match rv with
    | [.i64 rv0] =>
      refine pure_sepConj_elim_left fun _ => ?_
      simp only [abiCallPost, spec, computeMacSpecOf, bug25ComputeMacFn,
        computeMac, List.drop_succ_cons, List.drop_zero, key, ids66, IdentityKeyAt]
      rw [hmsgHeadSplit]; sep_frame
    | [] | .i32 _ :: _ | .v128 _ :: _ | .flags _ :: _ | .i64 _ :: _ :: _ =>
      exact pure_sepConj_elim_left (by rintro ⟨_, h⟩; cases h)
  ir_blk bug25ComputeMac_ir_22
  rw [show BitVec.ofNat 64 (b0 :: msg1).length - 1#64 = BitVec.ofNat 64 msg1.length by
        simp only [List.length_cons] at hmsgMax ⊢; bv_omega,
    AtomSep.conditionHolds_CS_subPState,
    show (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 2#8) : BitVec 64) = 2#64 by decide,
    show (BitVec.zeroExtend 64 64#32 - 2#64 : BitVec 64) = 62#64 by decide]
  by_cases hlt62 : msg1.length < 62
  · rw [show decide (62#64 ≤ BitVec.ofNat 64 msg1.length) = false by rw [decide_eq_false_iff_not]; bv_omega]
    ir_branch_bv hbr62; · exact Bool.noConfusion hbr62
    have hml : (BitVec.ofNat 64 msg1.length).toNat = msg1.length := by bv_omega
    ir_sep_rw [demote_take_at (sp + 2#64) pad61 msg1.length (by omega) (by omega)]
    ir_sep_rw [Entails.of_eq (congrArg (ptsToUninit (sp + 2#64)) hml.symm)]
    ir_blk bug25ComputeMac_ir_23
    ir_call (memcpyUninitSpec dqMsg msg1) with _r_mc4
    swap
    · exact ⟨hml.symm, by have h2 := (ab_off_facts hab16 habBnd 2 62 (by omega)).1
                          have := h0_f.2.1; omega, by rw [hml]; exact hmsg1Nw⟩
    ir_steps
    rw [show BitVec.truncate 8 (BitVec.truncate 32 2#64 +
          (BitVec.ofNat 64 msg1.length).truncate 32) = BitVec.ofNat 8 (2 + msg1.length) by bv_omega]
    have hm_lt62 := merge_hmac_parts7 sp (sp + 2#64) (sp + 63#64) (sp + 64#64) (sp + 96#64)
      (sp + 104#64) (sp + 136#64) (rBs.drop 31) (msg1 ++ pad61.drop msg1.length)
      (BitVec.ofNat 8 (2 + msg1.length)) (F (F sha256IV (hmacIpadBlock F key)) blk0) 2#64
      (F sha256IV (hmacOpadBlock F key))
      (hmacSha256Bytes F key (ids66 ++ msg1) (pad61.drop msg1.length))
      (by simp [hrLen]) (by simp [hpad61]; omega) rfl rfl rfl rfl rfl
      (by simpa using h0_f.2.1)
      (by rw [← hids66_drop, ← hmacSha256Bytes_lt62 F key ids66 msg1 pad61 hids66_len hlt62,
            hids66_take, chunks64_exact_one blk0 hblk0_64]
          simp only [List.foldl_cons, List.foldl_nil, List.append_assoc])
    ir_sep_rw [show (ptsTo (sp + 2#64) .full msg1 ∗
          ptsTo (sp + 2#64 + BitVec.ofNat 64 msg1.length) .full (pad61.drop msg1.length)) =
          ptsTo (sp + 2#64) .full (msg1 ++ pad61.drop msg1.length) by
        rw [ptsTo_append (by simp [hpad61]; omega)], hm_lt62]
    refine IRReaches.conseq (by dsimp only [Rmsg, Rbase, IdentityKeyAt]; sep_frame)
      (hfin (pad61.drop msg1.length) (by simp [hpad61, hids66_len]; omega))
  · have hge62 : 62 ≤ msg1.length := by omega
    rw [show decide (62#64 ≤ BitVec.ofNat 64 msg1.length) = true by
      rw [decide_eq_true_eq]; simp at hmsgMax; bv_omega]
    ir_branch_bv hbr62; swap; · exact Bool.noConfusion hbr62
    ir_blk bug25ComputeMac_ir_24
    ir_branch_bv hz3; · exact Bool.noConfusion hz3
    have hmsgSplit := ptsTo_split_at msgPtr1 dqMsg msg1 62 hge62 (by simp at hmsgMax; omega)
    have hdem62 := demote_pad_u8 (sp + 2#64) pad61 2#8 61 hpad61 (by decide)
    rw [show sp + 2#64 + 61#64 = sp + 63#64 by bv_omega] at hdem62
    ir_sep_rw [hdem62, hmsgSplit]
    ir_blk bug25ComputeMac_ir_25
    ir_call (memcpyUninitSpec dqMsg (msg1.take 62)) with _r_mc5
    swap
    · exact ⟨by simp [List.length_take_of_le hge62],
        by have h2 := (ab_off_facts hab16 habBnd 2 62 (by omega)).1; have := h0_f.2.1; simp; omega,
        by show (msgPtr + 1#64).toNat + 62 ≤ 2 ^ 64; dsimp only [msgPtr1] at hmsg1Nw; omega⟩
    set blk1 := rBs.drop 31 ++ msg1.take 62
    have hblk1_64 : blk1.length = 64 := by simp [blk1, hrLen, List.length_take_of_le hge62]
    ir_sep_rw [show (ptsTo sp .full (rBs.drop 31) ∗
        ptsTo (sp + 2#64) .full (msg1.take 62)) = ptsTo sp .full blk1 by
      rw [ptsTo_merge_at sp .full (rBs.drop 31) (msg1.take 62) 2 (by simp [hrLen])
        (by simp [List.length_take_of_le hge62])]]
    ir_steps
    ir_sha_one F, (m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)),
      (sp + 64#64), sp, (F (F sha256IV (hmacIpadBlock F key)) blk0), blk1, hblk1_64,
      (h64_f.2.2 (by decide)), h64_f.2.1,
      (by have := h0_f.2.1; dsimp only [sp] at *; simp [hblk1_64]; omega)
    rw [ptsTo_split_at sp .full blk1 63 (by omega) (by omega)]
    ir_sep_rw [ptsTo_demote_eq (sp + 63#64) (blk1.drop 63) (n := 1) (by simp [hblk1_64])]
    ir_steps
    set tail := msg1.drop 62
    have htailLen : tail.length = msg1.length - 62 := List.length_drop
    set q := tail.length / 64; set r := tail.length % 64
    ir_blk bug25ComputeMac_ir_26
    rw [show BitVec.ofNat 64 msg1.length - 62#64 = BitVec.ofNat 64 tail.length by
          simp at hmsgMax; rw [htailLen]; bv_omega,
      bv_lsr6_eq (by simp at hmsgMax; omega : tail.length < 2 ^ 60),
      bv_and_align64_eq (by simp at hmsgMax; omega : tail.length < 2 ^ 60),
      bv_and_mod64_eq (by simp at hmsgMax; omega : tail.length < 2 ^ 60)]
    set stAfterBlk1 := F (F (F sha256IV (hmacIpadBlock F key)) blk0) blk1
    have hb26 : IRReaches bug25ComputeMacIR (bug25CmCallees F m) ab post
        28 [.i64 (msgPtr1 + 62#64), .i64 (BitVec.ofNat 64 (64 * q)),
            .i64 (BitVec.ofNat 64 r), .i64 sretPtr]
        (Rbase ∗ ptsTo msgPtr1 dqMsg (msg1.take 62) ∗
          ptsTo (msgPtr1 + 62#64) dqMsg (tail.take (64 * q)) ∗
          ptsTo (msgPtr1 + 62#64 + BitVec.ofNat 64 (64 * q)) dqMsg (tail.drop (64 * q)) ∗
          ptsToUninit sretPtr 48 ∗ ptsTo sp .full (blk1.take 63) ∗
          ptsToU8 (sp + 63#64) .full 0#8 ∗
          ptsTo (sp + 64#64) .full (shaStateBytes ((chunks64 (tail.take (64 * q))).foldl F stAfterBlk1)) ∗
          ptsToU64 (sp + 96#64) .full (3#64 + BitVec.ofNat 64 q) ∗
          ptsTo (sp + 104#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
          ptsToU64 (sp + 136#64) .full 1#64 ∗ ptsToUninit (sp + 144#64) 256 ∗
          m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))
        (tailPost := abiCallPost spec args 1) := by
      have hr64 : r < 64 := Nat.mod_lt _ (by decide)
      have hq64 : 64 * q ≤ tail.length := Nat.mul_div_le _ _
      have hqr : 64 * q + r = tail.length := Nat.div_add_mod _ _
      have hrl : (BitVec.ofNat 64 r).toNat = r := by bv_omega
      ir_sep_rw [demote_take_at sp (blk1.take 63) r (by simp [hblk1_64]; omega) (by simp [hblk1_64]),
        congrArg (ptsToUninit sp) hrl.symm]
      ir_blk bug25ComputeMac_ir_28
      ir_call (memcpyUninitSpec dqMsg (tail.drop (64 * q))) with _r_mc6
      swap
      · exact ⟨by rw [List.length_drop, hrl]; omega,
          by have := h0_f.2.1; rw [hrl]; omega,
          by by_cases hr0 : r = 0
             · rw [hrl, hr0]; exact Nat.le_of_lt (BitVec.isLt _)
             · simp at hmsgMax; rw [hrl]; bv_omega⟩
      ir_steps
      rw [show BitVec.truncate 8 ((BitVec.ofNat 64 r).truncate 32) = BitVec.ofNat 8 r by bv_omega]
      have hrejoin_tail : (ptsTo (msgPtr1 + 62#64) dqMsg (tail.take (64 * q)) ∗
          ptsTo (msgPtr1 + 62#64 + BitVec.ofNat 64 (64 * q)) dqMsg (tail.drop (64 * q))) =
          ptsTo (msgPtr1 + 62#64) dqMsg tail := by
        rw [ptsTo_merge_at (msgPtr1 + 62#64) dqMsg _ _ (64 * q)
          (by rw [List.length_take_of_le hq64]) (by rw [List.length_drop]; simp at hmsgMax; omega),
          List.take_append_drop]
      ir_sep_rw [hrejoin_tail, hmsgSplit.symm]
      set padRem := (blk1.take 63).drop r
      have hpadRem : padRem.length = 63 - r := by simp [padRem, hblk1_64]
      have hm_ge62 := merge_hmac_parts7 sp (sp + BitVec.ofNat 64 r) (sp + 63#64) (sp + 64#64)
        (sp + 96#64) (sp + 104#64) (sp + 136#64) (tail.drop (64 * q)) padRem (BitVec.ofNat 8 r)
        ((chunks64 (tail.take (64 * q))).foldl F stAfterBlk1) (3#64 + BitVec.ofNat 64 q)
        (F sha256IV (hmacOpadBlock F key)) (hmacSha256Bytes F key (ids66 ++ msg1) padRem)
        (by rw [List.length_drop]; exact congrArg (fun k => sp + BitVec.ofNat 64 k) (by omega))
        (by rw [hpadRem, List.length_drop]; omega)
        rfl rfl rfl rfl rfl (by simpa using h0_f.2.1)
        (by rw [← hmacSha256Bytes_ge62 F key ids66 msg1 padRem hids66_len hge62]
            dsimp only [stAfterBlk1, blk1]
            rw [← hids66_drop, ← hids66_take, chunks64_exact_one (ids66.take 64) (by simp [hids66_len])]
            simp only [List.foldl_cons, List.foldl_nil]; rfl)
      ir_sep_rw [hm_ge62]
      refine IRReaches.conseq (by dsimp only [Rmsg]; sep_frame)
        (hfin padRem (by rw [hpadRem]; simp [hids66_len, r, htailLen]; omega))
    have htailSplit := ptsTo_split_64mul (msgPtr1 + 62#64) dqMsg tail (by simp at hmsgMax; omega)
    by_cases hq_zero : q = 0
    · rw [show (BitVec.ofNat 64 q == 0#64) = true by rw [hq_zero]; decide]
      ir_branch_bv hbrq; swap; · exact Bool.noConfusion hbrq
      ir_sep_rw [htailSplit]
      refine IRReaches.conseq ?_ hb26
      have hch_nil : chunks64 (tail.take (64 * q)) = [] := by simp [hq_zero, chunks64]
      rw [hch_nil, List.foldl_nil, show tail.length / 64 = q from rfl, hq_zero,
        show (3#64 + BitVec.ofNat 64 0 : BitVec 64) = 3#64 by decide]
      dsimp only [Rbase, IdentityKeyAt]; sep_frame
    · rw [ofNat64_beq_zero_false hq_zero (by simp at hmsgMax; omega)]
      ir_branch_bv hbrq; · exact Bool.noConfusion hbrq
      ir_sep_rw [htailSplit]
      ir_blk bug25ComputeMac_ir_27
      ir_call (sha256CompressBlocksCallSpec F 4096
        (m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))
        (sp + 64#64) (msgPtr1 + 62#64) dqMsg stAfterBlk1 q (tail.take (64 * q))) with _r_cq
      swap
      · exact ⟨rfl, rfl, rfl, by omega, by simp at hmsgMax; omega,
          by rw [List.length_take_of_le (by omega)],
          h64_f.2.2 (by decide), h64_f.2.1,
          by rw [List.length_take_of_le (by omega)]; bv_omega⟩
      ir_steps
      exact IRReaches.conseq (by dsimp only [Rbase, IdentityKeyAt]; sep_frame) hb26

/-- `Natural/Bug25`: `bug25ComputeMacAtom` computes `computeMac` over
`msg.drop 1` for every non-empty `msg` (`1 ≤ msg.length`). -/
theorem bug25_compute_mac_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr : BitVec 64)
    (dqS dqR dqKey dqMsg : Dfrac)
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (msg : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded bug25ComputeMacAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug25ComputeMacAtom.id off = none)
    (hdealloc33 : ∀ ptr pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr 33 pa sa m.freeStackNeed))
    (hpkSer : ∀ pkPtr dqPk pk pa sa,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeSpec m pkPtr dqPk pk pa sa))
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk
          st n bs))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hhmacInit : ∀ pa sa outPtr keyPtr dqKey key,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs9_Cs4IFXlIJsW72_4hmacINtB5_4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCs32TCrVtTVzX_13crypto_common7KeyInit14new_from_sliceCsaH01afIOROt_18libsignal_protocolAtomId)
        ctx (hmacNewFromSliceSpec F (m.Heap pa sa) outPtr keyPtr dqKey key)) :
    AbiCallOk onExit (pl.atomAddr bug25ComputeMacAtom.id) ctx
      (computeMacSpecOf (bug25ComputeMacFn F) (fun bs => 1 ≤ bs.length) m
        sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr dqS dqR dqKey dqMsg
        senderIk receiverIk macKey msg physAvail slotsAvail) := by
  let spec := computeMacSpecOf (bug25ComputeMacFn F) (fun bs => 1 ≤ bs.length) m
    sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr dqS dqR dqKey dqMsg
    senderIk receiverIk macKey msg physAvail slotsAvail
  refine VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug25ComputeMacAtom bug25ComputeMacMachCFG bug25ComputeMacHints
    bug25ComputeMacIR (bug25CmCallees F m) spec 7 1
    (Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed))
    hcode bug25ComputeMac_decompiled bug25ComputeMac_all64 rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (bug25_cm_callees_ok F m hnoVen hdealloc33 hpkSer hsha256 hmemcpy hmemset hhmacInit) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _
      (Nat.lt_of_lt_of_le (by decide : 0 < 4640) (Nat.le_max_left _ _)))
  refine irFnOkWith_abi7_1 fun ab a0 a1 a2 a3 a4 a5 a6 hab => ?_
  have habBnd : (ab 0).toNat + 400 ≤ USER_VA_LIMIT := (hab.1 0 400 (by rfl)).2
  have hab16 : (ab 0).toNat % 16 = 0 := by simpa using hab.2 0 0 (by rfl)
  dsimp only [VDec.IR.allocasUninit, bug25ComputeMacIR, spec, computeMacSpecOf]
  ir_pure_left ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hsret48, hkeyNw, hmsgNw,
    hmsgMax, hmsgPos, hphys, hslots⟩
  subst a0 a1 a2 a3 a4 a5
  let sp := ab 0
  set key := keyToBytes32 macKey
  have hkeyLen : key.length = 32 := by simp [key, keyToBytes32]
  have h0_f := ab_off_facts hab16 habBnd 0 144 (by omega)
  have h64_f := ab_off_facts hab16 habBnd 64 32 (by omega)
  have h144_f := ab_off_facts hab16 habBnd 144 152 (by omega)
  ir_blk bug25ComputeMac_ir_0
  ir_branch_bv hne32; · exact Bool.noConfusion hne32
  ir_alloca_split sp, [144, 152, 104]
  ir_blk bug25ComputeMac_ir_1
  ir_call (hmacNewFromSliceSpec F (m.Heap physAvail slotsAvail) (sp + 144#64)
    macKeyPtr dqKey key) with _r_hm
  swap
  · exact ⟨rfl, rfl, by simp [hkeyLen], h144_f.2.2 (by decide), h144_f.2.1,
      by simpa [hkeyLen] using hkeyNw, by omega⟩
  dsimp only [HmacSha256Own, HmacSha256At]; ir_exists bufPad0; ir_pure_left ⟨_, _, hpad0⟩
  have hpad0' : bufPad0.length = 63 := by simpa using hpad0
  ir_steps
  ir_branch_bv htag1; · exact Bool.noConfusion htag1
  ir_alloca_split sp, [16, 32, 32, 16, 32, 16]
  set hm0Bs := hmacSha256Bytes F key [] bufPad0
  have hhm0Len : hm0Bs.length = 144 := hmacSha256Bytes_length F key [] bufPad0 hpad0
  have hsplit152 := ptsTo_split144_u128 (sp + 152#64) hm0Bs hhm0Len
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128] at hsplit152
  rw [show sp + 144#64 + 8#64 = sp + 152#64 by bv_omega, hsplit152]
  ir_blk bug25ComputeMac_ir_2
  simp only [word128OfBytesLE_leBytes128, BitVec.add_assoc, BitVec.reduceAdd]
  have hsp0 := (ptsTo_split144_u128 sp hm0Bs hhm0Len).symm
  simp only [ptsToU128] at hsp0
  ir_sep_rw [hsp0, hsplit152.symm]
  ir_alloca_reclaim (sp + 144#64), 256
  ir_sep_rw [hmacBytes_split_nil F sp .full key bufPad0 (by simpa using h0_f.2.1) hpad0']
  dsimp only [IdentityKeyAt]
  ir_pk_ser m, senderIkPtr, dqS, senderIk.publicKey, physAvail, slotsAvail,
    sPtr, sBs, hsLen, hsPtrNe, hsPtrBnd
  ir_steps
  ir_branch_bv hcs1; · exact Bool.noConfusion hcs1
  ir_sep_rw [demote_take_at sp bufPad0 33 (by omega) (by omega)]
  ir_blk bug25ComputeMac_ir_3
  rw [show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (0#8 : BitVec 8)) = 0#64 by decide,
    BitVec.add_zero]
  ir_call (memcpyUninitSpec .full sBs) with _r_mc1
  swap; · exact ⟨by simp [hsLen], by have := h0_f.2.1; simp; omega, by simp; omega⟩
  ir_steps
  ir_branch_bv hnz1; swap; · exact Bool.noConfusion hnz1
  ir_sep_rw [ptsTo_demote_eq sPtr sBs hsLen]
  ir_blk bug25ComputeMac_ir_11
  ir_call (freeBlockBudgetSpec m.Heap m.Block sPtr 33 (physAvail - mallocPhysCost 33)
    (slotsAvail - mallocSlotsCost 33) m.freeStackNeed)
  ir_steps
  set pa1 := physAvail - mallocPhysCost 33 + freePhysRefund 33
  set sa1 := slotsAvail - mallocSlotsCost 33
  ir_blk bug25ComputeMac_ir_12
  ir_pk_ser m, receiverIkPtr, dqR, receiverIk.publicKey, pa1, sa1,
    rPtr, rBs, hrLen, hrPtrNe, hrPtrBnd
  ir_steps
  ir_branch_bv hcs2; swap; · exact Bool.noConfusion hcs2
  ir_blk bug25ComputeMac_ir_15
  ir_branch_bv hz2; · exact Bool.noConfusion hz2
  have hrSplit := ptsTo_split_at rPtr .full rBs 31 (by omega) (by omega)
  have hdem31 := demote_pad_u8 (sp + 33#64) (bufPad0.drop 33) 33#8 30 (by simp [hpad0']) (by decide)
  rw [show sp + 33#64 + 30#64 = sp + 63#64 by bv_omega] at hdem31
  ir_sep_rw [hdem31]; rw [hrSplit]
  ir_blk bug25ComputeMac_ir_16
  rw [show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.truncate 8
        (BitVec.truncate 32 (0 : BitVec 64) + BitVec.truncate 32 (33 : BitVec 64)))) = 33#64 by decide,
    show (BitVec.zeroExtend 64 64#32 - 33#64 : BitVec 64) = 31#64 by decide]
  ir_call (memcpyUninitSpec .full (rBs.take 31)) with _r_mc2
  swap
  · exact ⟨by simp [hrLen],
      by have h33 := (ab_off_facts hab16 habBnd 33 31 (by omega)).1; have := h0_f.2.1; simp; omega,
      by simp; omega⟩
  set blk0 := sBs ++ rBs.take 31
  have hblk0_64 : blk0.length = 64 := by simp [blk0, hsLen, hrLen]
  ir_sep_rw [show (ptsTo sp .full sBs ∗ ptsTo (sp + 33#64) .full (rBs.take 31)) =
      ptsTo sp .full blk0 by
    rw [ptsTo_merge_at sp .full sBs (rBs.take 31) 33 hsLen (by simp [hrLen])]]
  ir_steps
  ir_sha_one F, (m.Heap (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33)),
    (sp + 64#64), sp, (F sha256IV (hmacIpadBlock F key)), blk0, hblk0_64,
    (h64_f.2.2 (by decide)), h64_f.2.1,
    (by have := h0_f.2.1; dsimp only [sp] at *; simp [hblk0_64]; omega)
  rw [ptsTo_split_at sp .full blk0 2 (by omega) (by omega),
    ptsTo_split_at (sp + 2#64) .full (blk0.drop 2) 61 (by simp [hblk0_64]) (by simp [hblk0_64]),
    List.drop_drop, show sp + 2#64 + 61#64 = sp + 63#64 by bv_omega]
  ir_sep_rw [ptsTo_demote_eq (sp + 63#64) (blk0.drop 63) (n := 1) (by simp [hblk0_64])]
  ir_steps
  ir_blk bug25ComputeMac_ir_17
  ir_branch_bv hq0; swap; · exact Bool.noConfusion hq0
  ir_sep_rw [ptsTo_demote_eq sp (blk0.take 2) (n := 2) (by simp [hblk0_64])]
  ir_blk bug25ComputeMac_ir_19
  rw [show ((33#64 - 31#64) &&& 63#64 : BitVec 64) = 2#64 by decide,
    show ((33#64 - 31#64) &&& 9223372036854775744#64 : BitVec 64) = 0#64 by decide,
    BitVec.add_zero]
  ir_call (memcpyUninitSpec .full (rBs.drop 31)) with _r_mc3
  swap
  · exact ⟨by simp [hrLen], by have := h0_f.2.1; simp; omega, by simp; bv_omega⟩
  ir_steps
  ir_sep_rw [hrSplit.symm, ptsTo_demote_eq rPtr rBs hrLen]
  ir_blk bug25ComputeMac_ir_20
  ir_call (freeBlockBudgetSpec m.Heap m.Block rPtr 33 (pa1 - mallocPhysCost 33)
    (sa1 - mallocSlotsCost 33) m.freeStackNeed)
  ir_steps
  obtain ⟨b0, msg1, hmsgCons⟩ := List.exists_cons_of_ne_nil
    (show msg ≠ [] by intro h; rw [h] at hmsgPos; simp at hmsgPos)
  subst hmsgCons; rw [hx6]
  ir_blk bug25ComputeMac_ir_21
  rw [ofNat64_beq_zero_false (by simp) (by omega)]
  ir_branch_bv hmz; · exact Bool.noConfusion hmz
  have hmsg1Nw : (msgPtr + 1#64).toNat + msg1.length ≤ 2 ^ 64 := by
    by_cases h0 : msg1.length = 0
    · rw [h0, Nat.add_zero]; exact Nat.le_of_lt (msgPtr + 1#64).isLt
    · simp at hmsgNw; bv_omega
  ir_sep_rw [ptsTo_cons_eq msgPtr dqMsg b0 msg1 (by simp at hmsgMax ⊢; omega)]
  rw [show pa1 - mallocPhysCost 33 + freePhysRefund 33 = computeMacPhysAfter physAvail from rfl,
    show sa1 - mallocSlotsCost 33 = computeMacSlotsAfter slotsAvail by
      unfold computeMacSlotsAfter; dsimp only [sa1]; omega,
    show (BitVec.truncate 8 (BitVec.truncate 32 (2 : BitVec 64)) : BitVec 8) = 2#8 by decide]
  exact IRReaches.conseq (by dsimp only [IdentityKeyAt]; sep_frame)
    (bug25_msg_tail_b22 F m ab sretPtr senderIkPtr receiverIkPtr macKeyPtr msgPtr
      dqS dqR dqKey dqMsg senderIk receiverIk macKey b0 msg1 physAvail slotsAvail
      hab16 habBnd hmsg1Nw hmsgMax)

end BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac
