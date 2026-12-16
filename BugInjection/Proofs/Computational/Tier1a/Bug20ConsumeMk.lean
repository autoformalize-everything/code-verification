/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
public import LibsignalBinary.Proofs.Protocol.SessionClone1
public import BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp
public import BugInjection.Proofs.Computational.Tier1a.Bug20Clone
public import BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import LibsignalBinary.Proofs.Protocol.SessionClone0
import BugInjection.Proofs.Computational.Tier1a.VDecMutCommon

/-!
# `Natural/Bug20` `RatchetState::consume_message_key` Proof (`Bug20ConsumeMk`)

Proves the `0-sorry` straight-line `AbiCallOk` contract for the mutated
`RatchetState::consume_message_key` (`bug20ConsumeMkAtom`) under `Natural/Bug20`
when `counter < ck.index`, `theirEk` is present in `rs.receiverChains`, and the
first stored skipped message key matches `counter` with non-empty `seed`.

The bug clones the stored skipped `MessageKey` via `bug20MkCloneAtom` without
removing it from `receiverChains[idx].messageKeys`, leaving `rs` unchanged and
allowing message-key replay. Zero `Protocol*Ctx` or `ProtocolPlacementCore`
dependencies.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMk

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails MachineRegs SepPersistent
  SepProp emp emp_sepConj ptsTo ptsToU128 ptsToU16 ptsToU32 ptsToU64 ptsToU8
  ptsToUninit ptsTo_append pure_sepConj_intro_left sepConj_mono_left
  sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Pure (
  leBytes16_length leBytes32_length leBytes64_length leBytes64_word64OfBytesLE
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey MessageKeyGenerator MessageType PublicKey RatchetState ReceiverChain
  ShaCompress SignalProtocolError
)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt OptProtoChainKeyOwn OptSenderChainAt ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn ProtoMessageKeyData ProtoMessageKeyOwn
  ProtoMessageKeySliceOwn PublicKeyAt RatchetStateOwn RustVecU8Own
  VecProtoChainOwn VecProtoMessageKeyOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  ClonedVecParts max_malloc_req_lt_pow63 pure_eq_emp
)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (mkCost vecU8Cost)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGenVal MessageKeyGenValOwn
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  ConsumeMessageKeyResultOwn FindIdxRetRegs findIdx_lt_length
  findReceiverChainIndexSpec protoChainSliceOwn_split
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (pack_ratchetState_full)
open BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp
open BugInjection.Proofs.Computational.Tier1a.Bug20Clone (
  ProtoMessageKeyTightOwn RustVecU8TightOwn bug20MkCloneCostSpec bug20MkCloneSpec
)
open BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk (
  ratchetConsumeMessageKeySpecOf
)
open BugInjection.Proofs.Computational.Tier1a.VDecMutCommon
open VDec.IR (AllocaId CalleeEnv IRReaches Val allocasUninit)
open VDec.Lift (
  abiCallPostSret abiCallSpec calleeAbiEnv_ofList calleeEntryOk_abi_atom
  calleeEntryOk_data calleeEnvOfList
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds regsOfArgsSret
)

/-! ## 1. Pure Mutated Evaluator & Local Bit/Byte Helpers -/

/-- Pure evaluator for `Natural/Bug20`'s mutated `consume_message_key`: on
`counter < ck.index` it returns the matching skipped key without removing it
from `receiverChains[idx].messageKeys`. -/
def bug20ConsumeMkEval (F : ShaCompress)
    (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (msgType : MessageType) (rs : RatchetState) :
    Except SignalProtocolError MessageKeyGenerator × RatchetState :=
  if counter < ck.index then
    match rs.receiverChains.findIdx?
      (fun c => c.senderRatchetKey == theirEk) with
    | none => (.error (.invalidMessage msgType .tooFarInFuture), rs)
    | some idx =>
      match rs.receiverChains[idx]? with
      | none => (.error (.invalidMessage msgType .tooFarInFuture), rs)
      | some rc =>
        match rc.messageKeys.find? (fun k => k.counter == counter) with
        | none => (.error (.duplicatedMessage ck.index counter), rs)
        | some k => (.ok k, rs)
  else
    RatchetState.consumeMessageKey F theirEk ck counter msgType rs

private theorem b20_leBytes64_or_u32_shl32 (lo hi : BitVec 32) :
    leBytes64 (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) =
      leBytes32 lo ++ leBytes32 hi := by
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append]
  repeat (apply congrArg₂ List.cons (by bv_solve))
  rfl

private theorem b20_reassemble_seed_len_bytes (wLen : BitVec 64) :
    let x11 := (wLen <<< 40) >>> 40
    let x23 := wLen >>> 24
    leBytes16 (BitVec.truncate 16 x11) ++
      [BitVec.truncate 8 (BitVec.truncate 32 x11 >>> 16)] ++
      leBytes32 (BitVec.truncate 32 x23) ++
      [BitVec.truncate 8 (x23 >>> 32)] = leBytes64 wLen := by
  simp only [leBytes64, leBytes32, leBytes16, List.cons_append, List.nil_append]
  repeat (apply congrArg₂ List.cons (by bv_solve))
  rfl

private theorem b20_split_q16_3shift (wCap wPtr : BitVec 64) :
    let b01 := leBytes16 (wCap.truncate 16)
    let b2 := wCap.extractLsb' 16 8
    let x22 := (wCap >>> 24) ||| (wPtr <<< 40)
    let w23 := (wPtr >>> 24).truncate 32
    let b15 := wPtr.extractLsb' 56 8
    leBytes64 wCap ++ leBytes64 wPtr =
      b01 ++ [b2] ++ leBytes64 x22 ++ leBytes32 w23 ++ [b15] ∧
    b01 ++ [b2] ++ leBytes64 x22 = leBytes64 wCap ++ (leBytes64 wPtr).take 3 ∧
    (x22 >>> 40) ||| ((w23.zeroExtend 64 ||| (b15.zeroExtend 64 <<< 32)) <<< 24)
      = wPtr := by
  refine ⟨?_, ?_, by bv_solve⟩
  · simp only [leBytes64, leBytes32, leBytes16, List.cons_append, List.nil_append]
    repeat (apply congrArg₂ List.cons (by bv_solve))
    rfl
  · simp only [leBytes64, leBytes16, List.take, List.cons_append, List.nil_append]
    repeat (apply congrArg₂ List.cons (by bv_solve))
    rfl

private theorem b20_ptsToU128_eq_pair64 (p : BitVec 64) (lo hi : BitVec 64) :
    (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) =
      ptsToU128 p .full (lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) := by
  unfold ptsToU128 ptsToU64
  have hl : leBytes128 (lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) =
      leBytes64 lo ++ leBytes64 hi := by
    simp only [leBytes128, leBytes64, List.cons_append, List.nil_append]
    repeat (apply congrArg₂ List.cons (by bv_solve))
    rfl
  rw [hl, ptsTo_append (by simp)]
  simp [leBytes64_length]

private theorem b20_q16_to_3shift (p : BitVec 64) (wCap wPtr : BitVec 64) :
    ptsToU128 p .full (wCap.zeroExtend 128 ||| (wPtr.zeroExtend 128 <<< 64)) =
      (ptsToU16 p .full (wCap.truncate 16) ∗
        ptsToU8 (p + 2#64) .full (wCap.extractLsb' 16 8) ∗
        ptsToU64 (p + 3#64) .full ((wCap >>> 24) ||| (wPtr <<< 40)) ∗
        ptsToU32 (p + 11#64) .full ((wPtr >>> 24).truncate 32) ∗
        ptsToU8 (p + 15#64) .full (wPtr.extractLsb' 56 8)) := by
  rw [← b20_ptsToU128_eq_pair64]
  dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
  rw [show (ptsTo p .full (leBytes64 wCap) ∗ ptsTo (p + 8#64) .full (leBytes64 wPtr)) =
      ptsTo p .full (leBytes64 wCap ++ leBytes64 wPtr) by
    rw [ptsTo_append (by simp), leBytes64_length]]
  rw [(b20_split_q16_3shift wCap wPtr).1]
  repeat rw [ptsTo_append (by simp)]
  simp only [List.length_append, leBytes16_length, List.length_singleton,
    leBytes64_length, leBytes32_length, Nat.reduceAdd]
  sep_perm

private theorem b20_3shift_to_wCap_tail3 (p : BitVec 64) (wCap wPtr : BitVec 64) :
    (ptsToU16 p .full (wCap.truncate 16) ∗
      ptsToU8 (p + 2#64) .full (wCap.extractLsb' 16 8) ∗
      ptsToU64 (p + 3#64) .full ((wCap >>> 24) ||| (wPtr <<< 40))) =
      (ptsToU64 p .full wCap ∗
        ptsTo (p + 8#64) .full ((leBytes64 wPtr).take 3)) := by
  dsimp only [ptsToU64, ptsToU16, ptsToU8]
  rw [show (ptsTo p .full (leBytes64 wCap) ∗
      ptsTo (p + 8#64) .full ((leBytes64 wPtr).take 3)) =
      ptsTo p .full (leBytes64 wCap ++ (leBytes64 wPtr).take 3) by
    rw [ptsTo_append (by simp), leBytes64_length]]
  rw [← (b20_split_q16_3shift wCap wPtr).2.1]
  repeat rw [ptsTo_append (by simp)]
  simp only [List.length_append, leBytes16_length, List.length_singleton, Nat.reduceAdd]
  sep_perm

private theorem b20_ptsTo_eq_u64 (p : BitVec 64) (bs : List (BitVec 8))
    (h : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  unfold ptsToU64
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem b20_unpack_tight_nil (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) :
    RustVecU8TightOwn block p [] ⊢
      ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗
        ptsToU64 (p + 16#64) .full 0#64 := by
  unfold RustVecU8TightOwn ClonedVecParts
  refine AtomSep.sepExists_elim fun b => AtomSep.pure_sepConj_elim_left fun ⟨_, hb⟩ => ?_
  have hb1 : b = 1#64 := hb rfl
  subst hb1
  simp only [List.length_nil, ↓reduceIte]
  refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_mono_right _ (AtomSep.pure_sepConj_elim_left fun _ => Entails.rfl)))) ?_
  simp only [AtomSep.sepConj_emp]; exact Entails.rfl

private theorem b20_unpack_tight_nz (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (bs : List (BitVec 8)) (hnz : bs.length ≠ 0) :
    RustVecU8TightOwn block p bs ⊢
      ∃ₛ sBuf : BitVec 64,
        ⌜sBuf ≠ 0#64 ∧ sBuf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (p + 8#64) .full sBuf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo sBuf .full bs ∗ block sBuf bs.length := by
  unfold RustVecU8TightOwn ClonedVecParts
  refine AtomSep.sepExists_elim fun sBuf => AtomSep.pure_sepConj_elim_left fun _ => ?_
  simp only [hnz, ↓reduceIte]
  refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
    (AtomSep.sepConj_mono_right _
      (AtomSep.pure_sepConj_elim_left fun ⟨_, hne, hsb⟩ =>
        pure_sepConj_intro_left
          (φ := sBuf ≠ 0#64 ∧ sBuf.toNat + bs.length ≤ 2 ^ 64)
          ⟨hne, hsb⟩ Entails.rfl)))) ?_
  refine Entails.trans ?_ (sepExists_intro _ sBuf)
  sep_perm

/-! ## 2. Callee Table & ABI Bridge -/

private def b20Callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl bug20ConsumeMkMachCFG.symSigs [
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun spec => ∃ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      spec = abiCallSpec 3 2
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk),
    fun _ => False, fun _ => False,
    fun spec => ∃ dstPtr srcPtr dq mk pa sa,
      spec = abiCallSpec 2 1
        (bug20MkCloneSpec m.Heap m.Block m.Block dstPtr srcPtr dq mk pa sa
          m.mallocStackNeed),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False
  ]

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

private theorem b20_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (mcs : Nat)
    (hmcs : Nat.max 384 (112 + m.mallocStackNeed) ≤ mcs)
    (hnoVen : ∀ off, pl.veneerAt bug20ConsumeMkAtom.id off = none)
    (hfind : ∀ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId)
        ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk))
    (hclone : ∀ dstPtr srcPtr dq mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneSpec m.Heap m.Block m.Block dstPtr srcPtr dq mk pa sa
          m.mallocStackNeed)) :
    VDec.Lift.CalleeAbiEnv onExit bug20ConsumeMkAtom pl ctx mcs
      bug20ConsumeMkMachCFG.symSigs (b20Callees m)
      bug20ConsumeMkMachCFG.sretSyms :=
  calleeAbiEnv_ofList fun i _ h => match i with
  | 5 => by
      cases h
      exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
        fun _ ⟨bufPtr, theirEkPtr, dqRs, dqEk, rcs, theirEk, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
            by dsimp [findReceiverChainIndexSpec]; exact Nat.le_trans (Nat.le_max_left _ _) hmcs,
            hfind bufPtr theirEkPtr dqRs dqEk rcs theirEk⟩
  | 8 => by
      cases h
      exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
        fun _ ⟨dstPtr, srcPtr, dq, mk, pa, sa, hs⟩ =>
          ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
            by dsimp [bug20MkCloneSpec]; exact Nat.le_trans (Nat.le_max_right _ _) hmcs,
            hclone dstPtr srcPtr dq mk pa sa⟩
  | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
  | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => by
      cases h; exact calleeEntryOk_data
  | _ + 30 => by cases h

/-! ## 3. Shared Tail `B14 → B15 → B16 → B60` -/

private theorem b20_sret_tail_b14 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (sretPtr sBuf : BitVec 64) (k : MessageKeyGenerator) (sCap : Nat)
    (v7 v8 : BitVec 64) (tail3 : List (BitVec 8))
    (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp) (R : SepProp)
    (htail3 : tail3.length = 3)
    (hsCap_ne0 : sCap ≠ 0) (hsLe : k.seed.length ≤ sCap)
    (hs63 : sCap < 2 ^ 63) (hsNe : sBuf ≠ 0#64)
    (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64)
    (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed k)) ∗
        ptsToUninit (ab 0) 332 ∗ R ⊢ post []) :
    let wCap := BitVec.ofNat 64 sCap
    let wLen := BitVec.ofNat 64 k.seed.length
    let x22 := (wCap >>> 24) ||| (sBuf <<< 40)
    let w23 := (sBuf >>> 24).truncate 32
    let b15 := sBuf.extractLsb' 56 8
    IRReaches bug20ConsumeMkIR (b20Callees m) ab post 14
      [.i64 (wLen <<< 40), .i64 (x22 >>> 40),
       .i64 (w23.zeroExtend 64 ||| (b15.zeroExtend 64 <<< 32)),
       .i64 1#64, .i64 sretPtr, .i64 (wLen >>> 24),
       .i64 (k.counter.zeroExtend 64), .i64 v7, .i64 v8]
      (ptsToUninit sretPtr 0x58 ∗
        ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 32 ∗
        ptsToUninit (ab 0 + 44#64) 128 ∗ ptsToUninit (ab 0 + 172#64) 32 ∗
        ptsToU64 (ab 0 + 204#64) .full wCap ∗
        ptsTo (ab 0 + 212#64) .full tail3 ∗
        ptsToUninit (ab 0 + 215#64) 117 ∗
        ptsTo sBuf .full k.seed ∗
        ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length) (sCap - k.seed.length) ∗
        m.Block sBuf sCap ∗ R) tailPost := by
  intro wCap wLen x22 w23 b15
  ir_alloca_split (ab 0 + 12#64), [8, 8, 8, 8]
  ir_alloca_split (ab 0 + 172#64), [7, 1, 8, 1, 7, 2, 1, 5]
  ir_alloca_split sretPtr, [8, 16, 2, 1, 4, 1, 8, 2, 1, 8, 8, 8, 1, 4, 3, 8, 1, 4]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_materialize_uninit (ab 0 + 12#64) g12 hg12
  ir_materialize_uninit (ab 0 + 20#64) g20 hg20
  ir_materialize_uninit (ab 0 + 28#64) g28 hg28
  ir_materialize_uninit (ab 0 + 36#64) g36 hg36
  ir_materialize_uninit (ab 0 + 172#64) g172 hg172
  ir_materialize_uninit (ab 0 + 180#64) g180 hg180
  ir_materialize_uninit (ab 0 + 188#64) g188 hg188
  ir_materialize_uninit (ab 0 + 196#64) g196 hg196
  ir_materialize_uninit (ab 0 + 198#64) g198 hg198
  ir_sep_rw [b20_ptsTo_eq_u64 (ab 0 + 12#64) g12 hg12,
    b20_ptsTo_eq_u64 (ab 0 + 20#64) g20 hg20,
    b20_ptsTo_eq_u64 (ab 0 + 28#64) g28 hg28,
    b20_ptsTo_eq_u64 (ab 0 + 36#64) g36 hg36]
  ir_blk bug20ConsumeMk_ir_14
  ir_branch_bv heq2; · exfalso; revert heq2; decide
  have hg172_sp : ∀ n (hn : n ≤ 7),
      ptsTo (ab 0 + 172#64) .full g172 =
        (ptsTo (ab 0 + 172#64) .full (g172.take n) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (172 + n)) .full (g172.drop n)) := fun n hn => by
    have ha := ptsTo_append (addr := ab 0 + 172#64) (dq := .full)
      (bs1 := g172.take n) (bs2 := g172.drop n) (by simp [hg172]; omega)
    rw [List.take_append_drop, List.length_take_of_le (by omega), BitVec.add_assoc,
      ← BitVec.ofNat_add] at ha
    exact ha
  have hsbuf_eq :
      (x22 >>> 40) ||| ((w23.zeroExtend 64 ||| (b15.zeroExtend 64 <<< 32)) <<< 24) = sBuf :=
    (b20_split_q16_3shift wCap sBuf).2.2
  ir_sep_rw [hg172_sp 4 (by omega)]
  ir_blk bug20ConsumeMk_ir_15
  ir_sep_rw [← hg172_sp 4 (by omega), hg172_sp 3 (by omega)]
  ir_steps
  ir_blk bug20ConsumeMk_ir_16
  ir_sep_rw [← hg172_sp 3 (by omega)]
  ir_alloca_reclaim (ab 0), 332
  ir_blk bug20ConsumeMk_ir_60
  refine Entails.trans ?_ hret
  have hlen8 :
      (ptsToU16 (sretPtr + 0x18#64) .full (BitVec.truncate 16 ((wLen <<< 40) >>> 40)) ∗
        ptsToU8 (sretPtr + 0x1a#64) .full
          (BitVec.truncate 8 (BitVec.truncate 32 ((wLen <<< 40) >>> 40) >>> 16)) ∗
        ptsToU32 (sretPtr + 0x1b#64) .full (BitVec.truncate 32 (wLen >>> 24)) ∗
        ptsToU8 (sretPtr + 0x1f#64) .full (BitVec.truncate 8 ((wLen >>> 24) >>> 32))) =
      ptsToU64 (sretPtr + 0x18#64) .full wLen := by
    dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
    rw [← b20_reassemble_seed_len_bytes wLen]
    repeat rw [ptsTo_append (by simp)]
    simp only [List.length_append, leBytes16_length, List.length_singleton,
      leBytes32_length, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  have h0_sp : ∀ (a b : BitVec 32) (p : BitVec 64),
      ptsToU64 p .full (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) =
        (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) := fun a b p => by
    dsimp only [ptsToU64, ptsToU32]
    rw [b20_leBytes64_or_u32_shl32, ptsTo_append (by simp), leBytes32_length]
  have hctr32 : (k.counter.zeroExtend 64).truncate 32 = k.counter := by bv_omega
  have hsvec :
      (ptsToU64 (sretPtr + 0x8#64) .full wCap ∗
        ptsToU64 ((sretPtr + 0x8#64) + 8#64) .full sBuf ∗
        ptsToU64 (sretPtr + 0x18#64) .full wLen ∗
        ptsTo sBuf .full k.seed ∗
        ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length) (sCap - k.seed.length) ∗
        m.Block sBuf sCap) ⊢
      RustVecU8Own m.Block (sretPtr + 8#64) .full k.seed := by
    dsimp only [RustVecU8Own, wCap, wLen]
    refine Entails.trans ?_ (sepExists_intro _ sCap)
    refine Entails.trans ?_ (sepExists_intro _ sBuf)
    simp only [hsCap_ne0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by bv_omega, hsLe, hs63, hsNe, hsBnd⟩, emp_sepConj]; sep_perm
  have htail52 : ∀ (b24 : BitVec 32) (b28 : BitVec 16) (b2a : BitVec 8)
      (b2b b33 b3b : BitVec 64) (b43 : BitVec 8) (b44 : List (BitVec 8))
      (b47 : BitVec 32) (b4b : BitVec 64) (b53 : BitVec 8) (b54 : BitVec 32),
      b44.length = 3 →
      ∃ tail52 : List (BitVec 8), tail52.length = 52 ∧
      (ptsToU32 (sretPtr + 0x24#64) .full b24 ∗ ptsToU16 (sretPtr + 0x28#64) .full b28 ∗
        ptsToU8 (sretPtr + 0x2a#64) .full b2a ∗ ptsToU64 (sretPtr + 0x2b#64) .full b2b ∗
        ptsToU64 (sretPtr + 0x33#64) .full b33 ∗ ptsToU64 (sretPtr + 0x3b#64) .full b3b ∗
        ptsToU8 (sretPtr + 0x43#64) .full b43 ∗ ptsTo (sretPtr + 0x44#64) .full b44 ∗
        ptsToU32 (sretPtr + 0x47#64) .full b47 ∗ ptsToU64 (sretPtr + 0x4b#64) .full b4b ∗
        ptsToU8 (sretPtr + 0x53#64) .full b53 ∗ ptsToU32 (sretPtr + 0x54#64) .full b54) =
      ptsTo (sretPtr + 0x24#64) .full tail52 := by
    intro b24 b28 b2a b2b b33 b3b b43 b44 b47 b4b b53 b54 hb44
    dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
    refine ⟨leBytes32 b24 ++ (leBytes16 b28 ++ ([b2a] ++ (leBytes64 b2b ++
      (leBytes64 b33 ++ (leBytes64 b3b ++ ([b43] ++ (b44 ++ (leBytes32 b47 ++
        (leBytes64 b4b ++ ([b53] ++ leBytes32 b54)))))))))), by simp [hb44], ?_⟩
    symm
    repeat rw [ptsTo_append (by simp [hb44])]
    simp only [leBytes64_length, leBytes32_length, leBytes16_length,
      List.length_singleton, hb44, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [show (40 % 64 : Nat) = 40 from rfl,
    show BitVec.truncate 32 (OfNat.ofNat 1 : BitVec 64) = 1#32 from rfl,
    hsbuf_eq, hctr32]
  rw [h0_sp 1#32, h0_sp k.counter]
  rw [show (sretPtr + OfNat.ofNat 32) + 4#64 = sretPtr + 0x24#64 by bv_omega]
  obtain ⟨tail52, ht52, htail_eq⟩ := htail52
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (word64OfBytesLE g20 0 >>> 32 |>.truncate 32)))
    (BitVec.truncate 16 (BitVec.zeroExtend 32 (word16OfBytesLE g196 0)))
    (BitVec.truncate 8 (BitVec.zeroExtend 32 (g198.headD 0#8)))
    (word64OfBytesLE g28 0) (word64OfBytesLE g36 0) (word64OfBytesLE g180 0)
    (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (g188.headD 0#8))))
    ((leBytes32 (word32OfBytesLE (g172.take 4) 0)).take 3)
    (word32OfBytesLE (g172.drop 3) 0)
    (word64OfBytesLE g12 0) (BitVec.truncate 8 v7) (BitVec.truncate 32 v8) (by simp)
  have hpack_ok : ∀ (p4 : BitVec 32),
      (ptsToU32 sretPtr .full 1#32 ∗ ptsToU32 (sretPtr + 4#64) .full p4 ∗
        RustVecU8Own m.Block (sretPtr + 8#64) .full k.seed ∗
        ptsToU32 (sretPtr + 0x20#64) .full k.counter ∗
        ptsTo (sretPtr + 0x24#64) .full tail52) ⊢
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed k)) := fun p4 => by
    dsimp only [ConsumeMessageKeyResultOwn, MessageKeyGenValOwn, ptsToU32]
    refine Entails.trans ?_ (sepExists_intro _ (leBytes32 p4))
    refine Entails.trans ?_ (sepExists_intro _ tail52)
    rw [pure_eq_emp ⟨hsret_al, hsret_bnd, by simp, ht52⟩, emp_sepConj]; sep_perm
  have hlen8_e : _ ⊢ ptsToU64 (sretPtr + 0x18#64) .full wLen := Entails.of_eq hlen8
  have htail_e : _ ⊢ ptsTo (sretPtr + 0x24#64) .full tail52 := Entails.of_eq htail_eq
  sep_rw [hlen8_e, hsvec, htail_e, hpack_ok]; sep_cancel

private theorem b20_clone_to_b14 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (sretPtr mkBufPtr : BitVec 64) (k : MessageKeyGenerator)
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp) (R : SepProp)
    (hab0_bd : (ab 0).toNat + 332 ≤ 2 ^ 64)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret88 : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hkSeedNz : k.seed.length ≠ 0) (hkSeed63 : k.seed.length < 2 ^ 63)
    (hkSeedMax : k.seed.length ≤ MAX_MALLOC_REQ)
    (hmkPhys : mkCost mallocPhysCost (ProtoMessageKeyData.ofGenerator k) ≤ physAvail)
    (hmkSlots : mkCost mallocSlotsCost (ProtoMessageKeyData.ofGenerator k) ≤ slotsAvail)
    (hret :
      ConsumeMessageKeyResultOwn m.Block sretPtr .full (.ok (.seed k)) ∗
        ptsToUninit (ab 0) 332 ∗
        ProtoMessageKeyOwn m.Block mkBufPtr .full (ProtoMessageKeyData.ofGenerator k) ∗
        m.Heap (physAvail - mkCost mallocPhysCost (ProtoMessageKeyData.ofGenerator k))
          (slotsAvail - mkCost mallocSlotsCost (ProtoMessageKeyData.ofGenerator k)) ∗
        R ⊢ post []) :
    IRReaches bug20ConsumeMkIR (b20Callees m) ab post 6
      [.i64 mkBufPtr, .i64 sretPtr]
      (ProtoMessageKeyOwn m.Block mkBufPtr .full (ProtoMessageKeyData.ofGenerator k) ∗
        ptsToUninit sretPtr 0x58 ∗
        ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 32 ∗
        ptsToUninit (ab 0 + 44#64) 8 ∗ ptsToUninit (ab 0 + 52#64) 56 ∗
        ptsToUninit (ab 0 + 108#64) 16 ∗ ptsToUninit (ab 0 + 124#64) 48 ∗
        ptsToUninit (ab 0 + 172#64) 32 ∗ ptsToUninit (ab 0 + 204#64) 104 ∗
        ptsToUninit (ab 0 + 308#64) 24 ∗
        m.Heap physAvail slotsAvail ∗ R) tailPost := by
  ir_blk bug20ConsumeMk_ir_6
  ir_call (bug20MkCloneCostSpec m.Heap m.Block m.Block mallocPhysCost mallocSlotsCost
    (ab 0 + 204#64) mkBufPtr .full (ProtoMessageKeyData.ofGenerator k)
    physAvail slotsAvail m.mallocStackNeed) with _clRet
  swap
  · exact ⟨rfl, rfl, by bv_omega,
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hkSeedMax⟩, hmkPhys, hmkSlots⟩
  dsimp only [ProtoMessageKeyTightOwn, ProtoMessageKeyData.ofGenerator]
  ir_exists clPad; ir_pure_left ⟨_hclBd, hclPadLen⟩
  ir_sep_apply (b20_unpack_tight_nil m.Block (ab 0 + 204#64))
  ir_sep_apply (b20_unpack_tight_nil m.Block (ab 0 + 204#64 + 24#64))
  ir_sep_apply (b20_unpack_tight_nil m.Block (ab 0 + 204#64 + 48#64))
  ir_sep_apply (b20_unpack_tight_nz m.Block (ab 0 + 204#64 + 72#64) k.seed hkSeedNz)
  ir_exists sBuf; ir_pure_left ⟨hsNe, hsBnd⟩
  simp only [BitVec.add_assoc]
  set wCap := BitVec.ofNat 64 k.seed.length
  have hpairQ :
      (ptsToU64 (ab 0 + 276#64) .full wCap ∗ ptsToU64 (ab 0 + 284#64) .full sBuf) =
      ptsToU128 (ab 0 + 204#64 + 0x48#64) .full
        (wCap.zeroExtend 128 ||| (sBuf.zeroExtend 128 <<< 64)) := by
    rw [show ab 0 + 276#64 = ab 0 + 204#64 + 0x48#64 by bv_omega,
      show ab 0 + 284#64 = (ab 0 + 204#64 + 0x48#64) + 8#64 by bv_omega]
    exact b20_ptsToU128_eq_pair64 _ wCap sBuf
  ir_sep_rw [hpairQ]; ir_steps
  ir_branch hsLen0
  · exfalso; rw [ofNat64_beq_zero_false hkSeedNz (by omega)] at hsLen0; cases hsLen0
  ir_alloca_reclaim (ab 0 + 204#64), 104
  ir_alloca_split (ab 0 + 204#64), [2, 1, 8, 93]
  ir_sep_rw [b20_q16_to_3shift (ab 0 + 108#64) wCap sBuf]
  ir_blk bug20ConsumeMk_ir_7
  ir_branch hcCap0; swap; · exfalso; revert hcCap0; decide
  have h3sh :
      (ptsToU16 (ab 0 + 204#64) .full
          (BitVec.truncate 16 (BitVec.zeroExtend 32 (wCap.truncate 16))) ∗
        ptsToU8 (ab 0 + 206#64) .full
          (BitVec.truncate 8 (BitVec.zeroExtend 32 (wCap.extractLsb' 16 8))) ∗
        ptsToU64 (ab 0 + 207#64) .full ((wCap >>> 24) ||| (sBuf <<< 40))) =
      (ptsToU64 (ab 0 + 204#64) .full wCap ∗
        ptsTo (ab 0 + 204#64 + 8#64) .full ((leBytes64 sBuf).take 3)) := by
    rw [show BitVec.truncate 16 (BitVec.zeroExtend 32 (wCap.truncate 16)) =
          wCap.truncate 16 by bv_omega,
        show BitVec.truncate 8 (BitVec.zeroExtend 32 (wCap.extractLsb' 16 8)) =
          wCap.extractLsb' 16 8 by bv_omega,
        show ab 0 + 206#64 = ab 0 + 204#64 + 2#64 by bv_omega,
        show ab 0 + 207#64 = ab 0 + 204#64 + 3#64 by bv_omega]
    exact b20_3shift_to_wCap_tail3 (ab 0 + 204#64) wCap sBuf
  simp only [BitVec.add_assoc]
  ir_sep_rw [h3sh]
  ir_alloca_reclaim (ab 0 + 44#64), 128
  ir_alloca_reclaim (ab 0 + 215#64), 117
  ir_blk bug20ConsumeMk_ir_9
  ir_branch hmCap0; swap; · exfalso; revert hmCap0; decide
  ir_blk bug20ConsumeMk_ir_11
  ir_branch hiCap0; swap; · exfalso; revert hiCap0; decide
  refine IRReaches.conseq (by
    rw [show (0 : Nat) = k.seed.length - k.seed.length from (Nat.sub_self _).symm]
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _).symm) ?_
    rw [show emp = ptsToUninit (sBuf + BitVec.ofNat 64 k.seed.length)
        (k.seed.length - k.seed.length) by simp [AtomSep.ptsToUninit_zero]]
    sep_cancel)
    (b20_sret_tail_b14 m sretPtr sBuf k k.seed.length _ _ ((leBytes64 sBuf).take 3)
      ab post tailPost
      (ProtoMessageKeyOwn m.Block mkBufPtr .full (ProtoMessageKeyData.ofGenerator k) ∗
        m.Heap (physAvail - mkCost mallocPhysCost (ProtoMessageKeyData.ofGenerator k))
          (slotsAvail - mkCost mallocSlotsCost (ProtoMessageKeyData.ofGenerator k)) ∗ R)
      (by simp) hkSeedNz (Nat.le_refl _) hkSeed63 hsNe hsBnd hsretAl hsret88
      (Entails.trans (by sep_cancel) hret))

/-! ## 4. Main `Natural/Bug20` `consume_message_key` Theorem (`0-sorry`) -/

theorem bug20_consume_message_key_lt_head_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64)
    (dqEk dqAddr : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (idx : Nat) (rc : ReceiverChain) (k : MessageKeyGenerator)
    (rest : List MessageKeyGenerator)
    (hcounterLt : counter < ck.index)
    (hidx : rs.receiverChains.findIdx?
      (fun c => c.senderRatchetKey == theirEk) = some idx)
    (hrc : rs.receiverChains[idx]? = some rc)
    (hmks : rc.messageKeys = k :: rest)
    (hkCtr : k.counter = counter)
    (hkSeedNz : k.seed.length ≠ 0)
    (hkSeedMax : k.seed.length ≤ MAX_MALLOC_REQ)
    (hphysNeed : mallocPhysCost k.seed.length ≤ physNeed)
    (hslotsNeed : mallocSlotsCost k.seed.length ≤ slotsNeed)
    (hstackNeed : 432 + Nat.max 384 (112 + m.mallocStackNeed) ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded bug20ConsumeMkAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug20ConsumeMkAtom.id off = none)
    (hfind : ∀ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId)
        ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs
          theirEk))
    (hclone : ∀ dstPtr srcPtr dq mk pa sa,
      AbiCallOk onExit (pl.atomAddr bug20MkCloneRefId) ctx
        (bug20MkCloneSpec m.Heap m.Block m.Block dstPtr srcPtr dq mk pa sa
          m.mallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bug20ConsumeMkAtom.id) ctx
      (ratchetConsumeMessageKeySpecOf (bug20ConsumeMkEval F) m.Heap m.Block
        sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk .full dqAddr
        rs theirEk ck counter msgType addrStr physAvail slotsAvail
        physNeed slotsNeed stackNeed) := by
  have hkSeed63 : k.seed.length < 2 ^ 63 :=
    Nat.lt_of_le_of_lt hkSeedMax max_malloc_req_lt_pow63
  have hidxLt : idx < rs.receiverChains.length := findIdx_lt_length hidx
  set mcs := stackNeed - 432
  have hmcs_eq : stackNeed = 432 + mcs := by dsimp only [mcs]; omega
  have hmcs_ge : Nat.max 384 (112 + m.mallocStackNeed) ≤ mcs := by
    dsimp only [mcs]; omega
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
    bug20ConsumeMkAtom bug20ConsumeMkMachCFG bug20ConsumeMkHints
    bug20ConsumeMkIR (b20Callees m) _ 7 0 mcs
    hcode bug20ConsumeMk_decompiled bug20ConsumeMk_all64 rfl rfl rfl
    (hstack := hmcs_eq) ⟨fun _ => rfl, fun _ _ => rfl⟩
    (b20_callees_ok m mcs hmcs_ge hnoVen hfind hclone) ?_
    (hnonnull :=
      VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  refine irFnOkWith_abiSret7 fun ab sret a0 a1 a2 a3 a4 a5 a6 hab => ?_
  have hab0_bd : (ab 0).toNat + 332 ≤ 2 ^ 64 := by
    have h := (hab 0 332 (by simp [bug20ConsumeMkIR])).2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  rw [show allocasUninit ab bug20ConsumeMkIR.allocas 0 =
    ptsToUninit (ab 0) 332 ∗ emp from rfl]
  dsimp only [ratchetConsumeMessageKeySpecOf]
  ir_pure_left ⟨hsret, ha0, ha1, ha2, ha3, ha4, ha5, ha6, hsretAl, hsret88,
    haddr63, haddrBd, hphys, hslots⟩
  subst sret a0 a1 a2 a5 a6
  ir_open_inv chainKeyAt_open ckPtr .full ck as [_hckBd]
  ir_open_inv ratchetStateOwn_open m.Block rsPtr .full rs as [rsPad, hrsBd, hrsPad]
  ir_open_inv vecProtoChainOwn_full_open m.Block rsPtr
    (rs.receiverChains.map .ofReceiverChain)
    as [rcCap, rcBufPtr, hrcVecBd, hrcLenLe, hrcCap63, hrc104_63, hrcBufNe, hrcBufAl, hrcBufBd]
  have hrcLenMap : (rs.receiverChains.map ProtoChainData.ofReceiverChain).length =
      rs.receiverChains.length := List.length_map _
  rw [hrcLenMap] at hrcLenLe
  have hrcCapNe0 : rcCap ≠ 0 := by omega
  simp only [hrcCapNe0, ↓reduceIte, hrcLenMap]
  ir_alloca_split (ab 0), [12, 32, 8, 20, 4, 16, 4, 4, 8, 16, 48, 32, 104, 24]
  ir_blk bug20ConsumeMk_ir_0
  rw [ha3]
  have hcs0 : (AtomSep.subPState counter ck.index).c = false := by
    rw [VDec.IR.subPState_c_eq_decide]
    have hlt : counter.toNat < ck.index.toNat := BitVec.lt_def.mp hcounterLt
    simp [show ¬ (ck.index.toNat ≤ counter.toNat) by omega]
  ir_branch hb0; · exfalso; rw [hcs0] at hb0; cases hb0
  ir_blk bug20ConsumeMk_ir_1
  ir_call (findReceiverChainIndexSpec m.Block rcBufPtr theirEkPtr .full dqEk
    rs.receiverChains theirEk) with foundTag foundIdx
  swap; · exact ⟨rfl, rfl, rfl, by omega, Or.inr (by omega)⟩
  ir_pure_left hfindRet
  rw [hidx] at hfindRet
  dsimp only [FindIdxRetRegs] at hfindRet
  obtain ⟨hft, hfi⟩ := hfindRet; subst hft hfi
  ir_steps; ir_undef u22; ir_undef u23; ir_undef u24; ir_steps
  ir_branch hnotFound; · exfalso; revert hnotFound; decide
  ir_blk bug20ConsumeMk_ir_2
  ir_branch hoob2
  · exfalso; rw [subPState_c_lt_ofNat64 hidxLt (by omega)] at hoob2; cases hoob2
  have hmapIdx : (rs.receiverChains.map ProtoChainData.ofReceiverChain)[idx]? =
      some (ProtoChainData.ofReceiverChain rc) := by
    rw [List.getElem?_map, hrc]; rfl
  ir_sep_rw [protoChainSliceOwn_split m.Block .full
    (rs.receiverChains.map .ofReceiverChain) rcBufPtr idx
    (ProtoChainData.ofReceiverChain rc) hmapIdx]
  set chPtr := rcBufPtr + BitVec.ofNat 64 (104 * idx)
  ir_open_inv protoChainOwn_open m.Block chPtr .full
    (ProtoChainData.ofReceiverChain rc) as [hchBd]
  ir_open_inv vecProtoMessageKeyOwn_open m.Block (chPtr + 48#64) .full
    (ProtoChainData.ofReceiverChain rc).messageKeys
    as [mkCap, mkBufPtr, hmkVecBd, hmkLenLe, hmkCap63, hmk104_63,
        hmkBufNe, hmkBufAl, hmkBufBd]
  have hmkList : (ProtoChainData.ofReceiverChain rc).messageKeys =
      ProtoMessageKeyData.ofGenerator k :: (rest.map ProtoMessageKeyData.ofGenerator) := by
    simp [ProtoChainData.ofReceiverChain, hmks]
  have hmkLen : (ProtoChainData.ofReceiverChain rc).messageKeys.length =
      rest.length + 1 := by rw [hmkList]; simp
  have hmkCapNe0 : mkCap ≠ 0 := by omega
  simp only [hmkCapNe0, ↓reduceIte]
  rw [hmkList]
  ir_sep_rw [show ProtoMessageKeySliceOwn m.Block mkBufPtr .full
      (ProtoMessageKeyData.ofGenerator k :: rest.map ProtoMessageKeyData.ofGenerator) =
    (ProtoMessageKeyOwn m.Block mkBufPtr .full (ProtoMessageKeyData.ofGenerator k) ∗
      ProtoMessageKeySliceOwn m.Block (mkBufPtr + 104#64) .full
        (rest.map ProtoMessageKeyData.ofGenerator)) from rfl]
  rw [show chPtr + (48 : BitVec 64) + (8 : BitVec 64) = chPtr + 0x38#64 by bv_omega,
    show chPtr + (48 : BitVec 64) + (16 : BitVec 64) = (chPtr + 0x38#64) + 8#64 by bv_omega]
  ir_blk bug20ConsumeMk_ir_3
  rw [show rcBufPtr + BitVec.ofNat 64 idx * BitVec.zeroExtend 64 104#32 = chPtr by
    rw [show BitVec.zeroExtend 64 104#32 = 104#64 from rfl]; dsimp only [chPtr]; bv_omega]
  ir_steps
  ir_blk bug20ConsumeMk_ir_4
  have hremNz : (BitVec.ofNat 64 (rest.length + 1) * 0x68#64 == 0#64) = false := by
    rw [show BitVec.ofNat 64 (rest.length + 1) * 0x68#64 =
        BitVec.ofNat 64 (104 * (rest.length + 1)) by bv_omega]
    exact ofNat64_beq_zero_false (by omega) (by omega)
  ir_branch hrem0
  · exfalso
    simp only [List.length_cons, List.length_map,
      show BitVec.zeroExtend 64 104#32 = 0x68#64 from rfl] at hrem0
    rw [hremNz] at hrem0; cases hrem0
  ir_open_inv protoMessageKeyOwn_open m.Block mkBufPtr .full
    (ProtoMessageKeyData.ofGenerator k) as [mkPad, hmkOwnBd, hmkPadLen]
  ir_blk bug20ConsumeMk_ir_5
  try rw [show (mkBufPtr - 0x68#64) + 0x68#64 = mkBufPtr by bv_omega]
  ir_branch hne5
  · exfalso
    dsimp only [ProtoMessageKeyData.ofGenerator] at hne5
    rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 a3)) =
        counter by rw [← ha3]; bv_omega, hkCtr, beq_self_eq_true] at hne5
    cases hne5
  have hrepackMk :
      (RustVecU8Own m.Block mkBufPtr .full [] ∗ RustVecU8Own m.Block (mkBufPtr + 24#64) .full [] ∗
        RustVecU8Own m.Block (mkBufPtr + 48#64) .full [] ∗
        RustVecU8Own m.Block (mkBufPtr + 72#64) .full k.seed ∗
        ptsToU32 (mkBufPtr + 96#64) .full k.counter ∗ ptsTo (mkBufPtr + 100#64) .full mkPad) ⊢
      ProtoMessageKeyOwn m.Block mkBufPtr .full (ProtoMessageKeyData.ofGenerator k) := by
    unfold ProtoMessageKeyOwn ProtoMessageKeyData.ofGenerator; dsimp only
    refine Entails.trans ?_ (sepExists_intro _ mkPad)
    exact pure_sepConj_intro_left ⟨hmkOwnBd, hmkPadLen⟩ Entails.rfl
  ir_sep_apply hrepackMk
  set pmk := ProtoMessageKeyData.ofGenerator k
  set prc := ProtoChainData.ofReceiverChain rc
  set mkList := pmk :: rest.map ProtoMessageKeyData.ofGenerator
  have hmkC : ∀ f, mkCost f pmk = f k.seed.length := fun f => by
    unfold mkCost vecU8Cost pmk ProtoMessageKeyData.ofGenerator; dsimp only
    simp only [List.length_nil, ↓reduceIte, hkSeedNz]; omega
  have hmkPhys : mkCost mallocPhysCost pmk ≤ physAvail := by rw [hmkC]; omega
  have hmkSlots : mkCost mallocSlotsCost pmk ≤ slotsAvail := by rw [hmkC]; omega
  ir_alloca_reclaim (ab 0 + 52#64), 56
  ir_sep_apply (demote_chainKeyAt ckPtr ck)
  let Rmk := ptsToU64 (chPtr + 48#64) .full (BitVec.ofNat 64 mkCap) ∗
    ptsToU64 (chPtr + 0x38#64) .full mkBufPtr ∗
    ptsToU64 ((chPtr + 0x38#64) + 8#64) .full (BitVec.ofNat 64 mkList.length) ∗
    ProtoMessageKeySliceOwn m.Block (mkBufPtr + 104#64) .full
      (rest.map ProtoMessageKeyData.ofGenerator) ∗
    ptsToUninit (mkBufPtr + BitVec.ofNat 64 (104 * mkList.length))
      (104 * (mkCap - mkList.length)) ∗ m.Block mkBufPtr (104 * mkCap)
  let Rch := RustVecU8Own m.Block chPtr .full prc.senderRatchetKey ∗
    RustVecU8Own m.Block (chPtr + 24#64) .full prc.senderRatchetKeyPrivate ∗
    OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full prc.chainKey
  let Rsl := ProtoChainSliceOwn m.Block rcBufPtr .full
      ((rs.receiverChains.map .ofReceiverChain).take idx) ∗
    ProtoChainSliceOwn m.Block (rcBufPtr + BitVec.ofNat 64 (104 * (idx + 1))) .full
      ((rs.receiverChains.map .ofReceiverChain).drop (idx + 1))
  let Rrs := ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗
    ptsToU64 (rsPtr + 8#64) .full rcBufPtr ∗
    ptsToU64 (rsPtr + 16#64) .full (BitVec.ofNat 64 rs.receiverChains.length) ∗
    ptsToUninit (rcBufPtr + BitVec.ofNat 64 (104 * rs.receiverChains.length))
      (104 * (rcCap - rs.receiverChains.length)) ∗ m.Block rcBufPtr (104 * rcCap) ∗
    OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
    ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
    ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
    ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗
    ptsTo (rsPtr + 0xac#64) .full rsPad ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ptsToUninit ckPtr 36 ∗ ptsTo addrStrPtr dqAddr addrStr
  refine IRReaches.conseq (by dsimp only [Rmk, Rch, Rsl, Rrs, mkList, pmk, prc]; sep_cancel)
    (b20_clone_to_b14 m sretPtr mkBufPtr k physAvail slotsAvail ab _ _
      (Rmk ∗ Rch ∗ Rsl ∗ Rrs)
      hab0_bd hsretAl hsret88 hkSeedNz hkSeed63 hkSeedMax hmkPhys hmkSlots ?_)
  have hrepackVecMk : (Rmk ∗ ProtoMessageKeyOwn m.Block mkBufPtr .full pmk) ⊢
      VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full prc.messageKeys := by
    unfold VecProtoMessageKeyOwn; dsimp only [Rmk, mkList, pmk, prc]
    refine Entails.trans ?_ (sepExists_intro _ mkCap)
    refine Entails.trans ?_ (sepExists_intro _ mkBufPtr)
    refine pure_sepConj_intro_left
      ⟨hmkVecBd, hmkLenLe, hmkCap63, hmk104_63, hmkBufNe, hmkBufAl, hmkBufBd⟩ ?_
    simp only [hmkCapNe0, ↓reduceIte]
    rw [show chPtr + 48#64 + 8#64 = chPtr + 0x38#64 by bv_omega,
      show chPtr + 48#64 + 16#64 = (chPtr + 0x38#64) + 8#64 by bv_omega, hmkList]
    dsimp only [mkList, ProtoMessageKeySliceOwn]; sep_perm
  have hrepackCh : (Rch ∗ VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full prc.messageKeys) ⊢
      ProtoChainOwn m.Block chPtr .full prc := by
    unfold ProtoChainOwn; dsimp only [Rch]; refine pure_sepConj_intro_left hchBd ?_; sep_perm
  have hrepackSl : (Rsl ∗ ProtoChainOwn m.Block chPtr .full prc) ⊢
      ProtoChainSliceOwn m.Block rcBufPtr .full (rs.receiverChains.map .ofReceiverChain) := by
    dsimp only [Rsl, prc]
    rw [protoChainSliceOwn_split m.Block .full (rs.receiverChains.map .ofReceiverChain)
      rcBufPtr idx (ProtoChainData.ofReceiverChain rc) hmapIdx]
    sep_perm
  have hrepackRs := pack_ratchetState_full m.Block rsPtr rs rsPad rcCap rcBufPtr
    hrsBd hrsPad hrcVecBd hrcLenLe hrcCap63 hrc104_63 hrcBufNe hrcBufAl hrcBufBd
  simp only [hrcCapNe0, ↓reduceIte] at hrepackRs
  have hpa_ge : physAvail - physNeed ≤ physAvail - mkCost mallocPhysCost pmk := by rw [hmkC]; omega
  have hsa_ge : slotsAvail - slotsNeed ≤ slotsAvail - mkCost mallocSlotsCost pmk := by rw [hmkC]; omega
  have heval : bug20ConsumeMkEval F theirEk ck counter msgType rs = (.ok k, rs) := by
    unfold bug20ConsumeMkEval
    simp only [hcounterLt, ↓reduceIte, hidx, hrc, hmks, List.find?, hkCtr, beq_self_eq_true]
  dsimp only [abiCallPostSret, regsOfArgsSret, allocasUninit, bug20ConsumeMkIR,
    ratchetConsumeMessageKeySpecOf]
  rw [heval]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ (physAvail - mkCost mallocPhysCost pmk)))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ (slotsAvail - mkCost mallocSlotsCost pmk)))
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa_ge, hsa_ge⟩ Entails.rfl))
  sep_rw [hrepackVecMk, hrepackCh, hrepackSl]; dsimp only [Rrs]; sep_rw [hrepackRs]; sep_cancel

end BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMk
