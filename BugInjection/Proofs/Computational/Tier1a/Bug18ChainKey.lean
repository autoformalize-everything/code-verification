/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.CryptoHmac
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Cli.SpqrSend1a
public import BugInjection.Proofs.Computational.Tier1a.VDecPatch
public import GeneratedLean.ProtocolAtoms
public import GeneratedLean.VDec.ProtoChainKeyMsgKeysDecomp
public import GeneratedLean.VDec.ProtoChainKeyNextDecomp
import ProofLib.VDec.IR.Tactics
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import BugInjection.Proofs.Computational.Tier1a.VDecMutCommon

/-!
# `Natural/Bug18` Swapped-HMAC `ChainKey::{message_keys, next_chain_key}` (`Bug18ChainKey`)

Proves `0-sorry` `AbiCallOk` contracts for the `Natural/Bug18` mutated
`ChainKey::message_keys` (`144 B`, 4 instructions patched at offsets `32..47`)
and `ChainKey::next_chain_key` (`116 B`, 4 instructions patched at offsets
`32..47`) where `hmac_sha256` is called with `(&seed, &self.key)` instead of
`(&self.key, &seed)`. Uses `VDecPatch.checkFnDecompiled_patch_block` and takes
only individual `CodeAtomLoaded` and callee `AbiCallOk` hypotheses (zero
`ProtocolRatchetPqxdhCtx` dependencies).
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey

open Arm64
open Arm64.Process (ProcessOutcome)
open BugInjection.Proofs.Computational.Tier1a.VDecPatch (
  checkFnDecompiled_patch_block
)
open BugInjection.Proofs.Computational.Tier1a.VDecMutCommon
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails SepPersistent SepProp emp ptsTo ptsToU32
  ptsToU64 ptsToUninit pure_sepConj_intro_left sepConj_mono_left sepExists_intro
)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (hmacWith keyToBytes32)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.LibsignalSession (
  ChainKey MessageKeyGenerator ShaCompress
)
open GeneratedLean.VDec.ProtoChainKeyMsgKeysDecomp (
  protoChainKeyMsgKeysHints protoChainKeyMsgKeysIR protoChainKeyMsgKeysMachCFG
  protoChainKeyMsgKeys_all64 protoChainKeyMsgKeys_blk_0
  protoChainKeyMsgKeys_decompiled
)
open GeneratedLean.VDec.ProtoChainKeyNextDecomp (
  protoChainKeyNextHints protoChainKeyNextIR protoChainKeyNextMachCFG
  protoChainKeyNext_all64 protoChainKeyNext_blk_0 protoChainKeyNext_decompiled
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Spec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ChainKeyAt RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGeneratorOwn chainKeyMessageKeysAtom chainKeyNextChainKeyAtom
)
open VDec.IR (BasicBlock IRFn IRReaches)
open VDec.Lift (
  FnMachBlock FnMachCFG FnMachInst abiCallSpec calleeAbiEnv_ofList
  calleeEnvOfList calleeEntryOk_abi calleeEntryOk_abi_atom checkFnDecompiled
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rdlAllocSpec rustNoAllocShimSpec)

/-! ## 1. Mutated Pure Model & Specs -/

/-- `Natural/Bug18` swapped-argument `ChainKey::message_keys` pure model. -/
def bug18MessageKeys (F : ShaCompress) (ck : ChainKey) : MessageKeyGenerator :=
  ⟨hmacWith F [messageKeySeed] (keyToBytes32 ck.key), ck.index⟩

/-- `Natural/Bug18` swapped-argument `ChainKey::next_chain_key` pure model. -/
def bug18NextChainKey (F : ShaCompress) (ck : ChainKey) : ChainKey :=
  ⟨bytesToKey32 (hmacWith F [chainKeySeed] (keyToBytes32 ck.key)), ck.index + 1⟩

/-- `AbiSpec` for `Natural/Bug18` `ChainKey::message_keys`. -/
def bug18MsgKeysCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    ChainKeyAt ckPtr dqCk ck ∗
    ptsToUninit sretPtr 88 ∗
    heap physAvail slotsAvail
  post _ _ :=
    ∃ₛ pa', ∃ₛ sa',
      ⌜physAvail - mallocPhysCost 32 ≤ pa' ∧
        slotsAvail - mallocSlotsCost 32 ≤ sa'⌝ ∗
      MessageKeyGeneratorOwn block sretPtr .full (bug18MessageKeys F ck) ∗
      ChainKeyAt ckPtr dqCk ck ∗
      heap pa' sa'

/-- `AbiSpec` for `Natural/Bug18` `ChainKey::next_chain_key`. -/
def bug18NextCkCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre rb :=
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧
      ck.index ≠ BitVec.allOnes 32 ∧ sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
    ChainKeyAt ckPtr dqCk ck ∗
    ptsToUninit sretPtr 36 ∗
    heap pa sa
  post _ _ :=
    ChainKeyAt ckPtr dqCk ck ∗
    ChainKeyAt sretPtr .full (bug18NextChainKey F ck) ∗
    heap pa sa

/-! ## 2. Byte-Patch Helpers -/

def patchBytesAt (bs : List (BitVec 8)) (off : Nat)
    (patch : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ patch ++ bs.drop (off + patch.length)

private theorem patchBytesAt_length (bs : List (BitVec 8)) (off : Nat)
    (patch : List (BitVec 8)) (h : off + patch.length ≤ bs.length) :
    (patchBytesAt bs off patch).length = bs.length := by
  unfold patchBytesAt
  simp only [List.length_append, List.length_take, List.length_drop]; omega

private theorem patchBytesAt_getElem?_outside (bs : List (BitVec 8)) (off : Nat)
    (patch : List (BitVec 8)) (h : off + patch.length ≤ bs.length)
    (i : Nat) (ho : i < off ∨ off + patch.length ≤ i) :
    bs[i]? = (patchBytesAt bs off patch)[i]? := by
  unfold patchBytesAt
  have h1 : (bs.take off).length = off := by simp [List.length_take]; omega
  rcases ho with hlt | hge
  · rw [List.append_assoc, List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt hlt]
  · rw [List.getElem?_append_right (by simp [h1]; omega), List.getElem?_drop,
      show off + patch.length + (i - (bs.take off ++ patch).length) = i by
        simp [List.length_append, h1]; omega]

/-! ## 3. Canonical Mutant Atoms & One-Block VDec Certificates -/

def bug18MsgKeysPatch : List (BitVec 8) :=
  [0xa1#8, 0x73#8, 0x00#8, 0x91#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
   0xe3#8, 0x03#8, 0x14#8, 0xaa#8, 0x04#8, 0x04#8, 0x80#8, 0x52#8]

def bug18MsgKeysCanonId : AtomId := ⟨"tier1a_canon", 180⟩

def bug18MsgKeysAtom : CodeAtom :=
  { chainKeyMessageKeysAtom with
    id := bug18MsgKeysCanonId
    bytes := patchBytesAt chainKeyMessageKeysAtom.bytes 32 bug18MsgKeysPatch }

def bug18MsgKeys_blk_0 : FnMachBlock :=
  { protoChainKeyMsgKeys_blk_0 with
    insts :=
      protoChainKeyMsgKeys_blk_0.insts.take 8 ++
      [ { inst := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 29#5) 28#12 false },
        { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
        { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 20#5) .LSL 0 },
        { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x20#16 0 } ] ++
      protoChainKeyMsgKeys_blk_0.insts.drop 12 }

def bug18MsgKeysMachCFG : FnMachCFG :=
  { protoChainKeyMsgKeysMachCFG with
    blocks := protoChainKeyMsgKeysMachCFG.blocks.set 0 bug18MsgKeys_blk_0 }

def bug18MsgKeys_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [], .pure .or64 [0, 1],
      .pure (.const32 0x1#32) [], .pure (.const32 0x1#32) [],
      .pure (.const64 0x0#64) [], .pure .or64 [0, 3],
      .pure (.const32 0x20#32) [], .pure (.const64 0x0#64) [],
      .pure .or64 [0, 9], .pure (.allocaAddr 1 0) [], .store .B8 0 7,
      .pure (.allocaAddr 0 0) [], .pure (.allocaAddr 1 0) [],
      .pure .zext32to64 [8], .pure .zext32to64 [6],
      .call 2 [3, 2, 1, 8, 0] 1,
      .pure (.const64 0x20#64) [], .pure .add64 [14, 0],
      .load .W32 false false 0, .call 1 [] 0,
      .pure (.const32 0x20#32) [], .pure (.const32 0x1#32) [],
      .pure .zext32to64 [1], .pure .zext32to64 [1],
      .call 0 [1, 0] 1, .pure .zext32to64 [5], .pure .zext32to64 [21] ],
    term := .condBr (.eqZero64 2) 2 [] 1 [16, 2, 1, 0] }

def bug18MsgKeysIR : IRFn :=
  { protoChainKeyMsgKeysIR with
    blocks := protoChainKeyMsgKeysIR.blocks.set 0 bug18MsgKeys_ir_0 }

private theorem chainKeyMsgKeys_len :
    chainKeyMessageKeysAtom.bytes.length = 144 := by decide +kernel

theorem bug18MsgKeys_decompiled :
    checkFnDecompiled bug18MsgKeysAtom bug18MsgKeysMachCFG
      protoChainKeyMsgKeysHints bug18MsgKeysIR = true :=
  checkFnDecompiled_patch_block 0 32 48 bug18MsgKeys_blk_0 bug18MsgKeys_ir_0
    protoChainKeyMsgKeys_decompiled rfl
    (patchBytesAt_length _ 32 _ (by rw [chainKeyMsgKeys_len]; decide)) rfl
    (fun i ho => patchBytesAt_getElem?_outside _ 32 _
      (by rw [chainKeyMsgKeys_len]; decide) i ho)
    (fun _ hb => by cases hb; rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def bug18NextCkPatch : List (BitVec 8) :=
  [0xa1#8, 0x13#8, 0x00#8, 0xd1#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
   0xe3#8, 0x03#8, 0x14#8, 0xaa#8, 0x04#8, 0x04#8, 0x80#8, 0x52#8]

def bug18NextCkCanonId : AtomId := ⟨"tier1a_canon", 181⟩

def bug18NextCkAtom : CodeAtom :=
  { chainKeyNextChainKeyAtom with
    id := bug18NextCkCanonId
    bytes := patchBytesAt chainKeyNextChainKeyAtom.bytes 32 bug18NextCkPatch }

def bug18NextCk_blk_0 : FnMachBlock :=
  { protoChainKeyNext_blk_0 with
    insts :=
      protoChainKeyNext_blk_0.insts.take 8 ++
      [ { inst := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 29#5) 4#12 false },
        { inst := .moveWide .W32 .MOVZ (.gpr 2#5) 0x1#16 0 },
        { inst := .logicalShift .W64 .ORR (.gpr 3#5) (.xzr) (.gpr 20#5) .LSL 0 },
        { inst := .moveWide .W32 .MOVZ (.gpr 4#5) 0x20#16 0 } ] ++
      protoChainKeyNext_blk_0.insts.drop 12 }

def bug18NextCkMachCFG : FnMachCFG :=
  { protoChainKeyNextMachCFG with
    blocks := protoChainKeyNextMachCFG.blocks.set 0 bug18NextCk_blk_0 }

def bug18NextCk_ir_0 : BasicBlock :=
  { params := [.i64, .i64],
    ops := [
      .pure (.const64 0x0#64) [], .pure .or64 [0, 1],
      .pure (.const64 0x0#64) [], .pure .or64 [0, 4],
      .pure (.const32 0x2#32) [], .pure (.const32 0x1#32) [],
      .pure (.const64 0x0#64) [], .pure .or64 [0, 5],
      .pure (.const32 0x20#32) [], .pure (.allocaAddr 0 36) [],
      .pure (.const64 0xfffffffffffffffc#64) [], .pure .add64 [1, 0],
      .store .B8 0 7, .pure (.allocaAddr 0 0) [], .pure (.allocaAddr 0 32) [],
      .pure .zext32to64 [8], .pure .zext32to64 [6],
      .call 0 [3, 2, 1, 8, 0] 1,
      .pure (.const64 0x20#64) [], .pure .add64 [16, 0],
      .load .W32 false false 0, .pure (.const32 0x1#32) [],
      .pure .add32 [1, 0], .pure .addFlags32 [2, 1], .pure .zext32to64 [3] ],
    term := .condBr (.flags .EQ 1) 2 [] 1 [0, 20] }

def bug18NextCkIR : IRFn :=
  { protoChainKeyNextIR with
    blocks := protoChainKeyNextIR.blocks.set 0 bug18NextCk_ir_0 }

private theorem chainKeyNextCk_len :
    chainKeyNextChainKeyAtom.bytes.length = 116 := by decide +kernel

theorem bug18NextCk_decompiled :
    checkFnDecompiled bug18NextCkAtom bug18NextCkMachCFG
      protoChainKeyNextHints bug18NextCkIR = true :=
  checkFnDecompiled_patch_block 0 32 48 bug18NextCk_blk_0 bug18NextCk_ir_0
    protoChainKeyNext_decompiled rfl
    (patchBytesAt_length _ 32 _ (by rw [chainKeyNextCk_len]; decide)) rfl
    (fun i ho => patchBytesAt_getElem?_outside _ 32 _
      (by rw [chainKeyNextCk_len]; decide) i ho)
    (fun _ hb => by cases hb; rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ## 4. VDec `AbiCallOk` Contracts (Zero `Protocol*Ctx` Dependencies) -/

theorem bug18_message_keys_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail stackNeed : Nat)
    (hstack : 80 + max 5120 m.mallocStackNeed ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded bug18MsgKeysAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug18MsgKeysAtom.id off = none)
    (halloc : AbiCallOk onExit
      (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed))
    (hshim : AbiCallOk onExit
      (pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hhmac : ∀ dst kptr,
      AbiCallOk onExit
        (pl.atomAddr
          LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId)
        ctx
        (hmacSha256Spec F (m.Heap physAvail slotsAvail) dst kptr ckPtr
          .full dqCk [0x01#8] (keyToBytes32 ck.key))) :
    AbiCallOk onExit (pl.atomAddr bug18MsgKeysAtom.id) ctx
      (bug18MsgKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck
        physAvail slotsAvail stackNeed) := by
  let spec0 := bug18MsgKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck
    physAvail slotsAvail (80 + max 5120 m.mallocStackNeed)
  refine AbiCallOk.conseq (spec := spec0) hstack
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hseed32 : (hmacWith F [0x01#8] (keyToBytes32 ck.key)).length = 32 :=
    hmacWith_length F [0x01#8] (keyToBytes32 ck.key)
  let callees := calleeEnvOfList pl bug18MsgKeysMachCFG.symSigs
    [ fun spec => spec = abiCallSpec 2 1
        (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed),
      fun spec => spec = abiCallSpec 0 0 rustNoAllocShimSpec,
      fun spec => ∃ dst kptr, spec = abiCallSpec 5 1
        (hmacSha256Spec F (m.Heap physAvail slotsAvail) dst kptr ckPtr
          .full dqCk [0x01#8] (keyToBytes32 ck.key)) ]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
    bug18MsgKeysAtom bug18MsgKeysMachCFG protoChainKeyMsgKeysHints
    bug18MsgKeysIR callees spec0 1 0 (max 5120 m.mallocStackNeed) hcode
    bug18MsgKeys_decompiled protoChainKeyMsgKeys_all64 rfl rfl rfl
    (hstack := rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
        cases h
        exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
          fun _ hs => ⟨_, hs, {}, by dsimp [rdlAllocSpec]; omega, halloc⟩
      | 1 => by
        cases h
        exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
          fun _ hs => ⟨_, hs, {}, by dsimp [rustNoAllocShimSpec]; omega, hshim⟩
      | 2 => by
        cases h
        exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
          fun _ ⟨dst, kptr, hs⟩ =>
            ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
              by dsimp [hmacSha256Spec]; omega, hhmac dst kptr⟩
      | _ + 3 => by cases h)
    ?_ (hnonnull :=
      VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  refine irFnOkWith_abiSret1 fun ab sret a0 hab => ?_
  rw [show bug18MsgKeysIR.allocas = [32, 4] from rfl]
  dsimp only [spec0, bug18MsgKeysCallSpec, ChainKeyAt, VDec.IR.allocasUninit]
  ir_pure_left ⟨hx0, hx8, hsretAl, hsretBnd, hpa, hsa⟩; subst hx0 hx8
  ir_pure_left hckBnd
  have hab0 := (hab 0 32 rfl).2; have hab1 := (hab 1 4 rfl).2
  dsimp only [Arm64.USER_VA_LIMIT] at hab0 hab1
  ir_alloca_split (ab 1), [1, 3]
  ir_enter; ir_steps
  ir_call (abiCallSpec 5 1 (hmacSha256Spec F (m.Heap physAvail slotsAvail)
      (ab 0) (ab 1) a0 .full dqCk [0x01#8] (keyToBytes32 ck.key))) with _hret
  · ir_steps
    ir_call (abiCallSpec 0 0 rustNoAllocShimSpec)
    rotate_left 1; · rfl
    ir_steps
    ir_call (abiCallSpec 2 1
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed)) with newBuf
    · ir_steps; ir_branch hoom
      · ir_pure_left ⟨hne, _, _⟩
        exfalso; exact hne (by simpa [beq_iff_eq] using hoom)
      · ir_pure_left ⟨hnewNe, _, hnewBnd⟩
        rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl] at hnewBnd ⊢
        ir_alloca_split sret, [4, 4, 28, 52]
        refine IRReaches.bupd_post ?_
        ir_enter
        ir_materialize_uninit (sret + 4#64) pad4 hp4
        ir_materialize_uninit (sret + 36#64) tail52 ht52
        ir_steps
        simp only [VDec.Lift.abiCallPostSret]
        dsimp only [MessageKeyGeneratorOwn, bug18MessageKeys, messageKeySeed, ChainKeyAt]
        sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0)
            (hmacWith F [0x01#8] (keyToBytes32 ck.key)),
          AtomSep.ptsTo_uninit_of_full (ab 1) [0x01#8]]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        rw [hseed32, show ([0x01#8] : List (BitVec 8)).length = 1 from rfl,
          show BitVec.zeroExtend 64 32#32 = 32#64 from rfl,
          show BitVec.truncate 32 (BitVec.zeroExtend 64 1#32) = 1#32 from rfl,
          show BitVec.truncate 32 (BitVec.zeroExtend 64 ck.index) = ck.index by bv_omega]
        rw [show ptsToUninit (ab 1) 4 = (ptsToUninit (ab 1) 1 ∗ ptsToUninit (ab 1 + 1#64) 3) from
          AtomSep.ptsToUninit_add (addr := ab 1) (m := 1) (n := 3) (by omega)]
        refine Entails.trans ?_ (sepConj_mono_left _
          (sepExists_intro _ (physAvail - mallocPhysCost 32)))
        refine Entails.trans ?_ (sepConj_mono_left _
          (sepExists_intro _ (slotsAvail - mallocSlotsCost 32)))
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
          (sepExists_intro _ pad4)))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
          (sepExists_intro _ tail52)))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨hsretAl, hsretBnd, hp4, ht52⟩ Entails.rfl)))
        have hvec := pack_rustVecU8_tight32 m.Block (sret + 8#64) newBuf
          (hmacWith F [0x01#8] (keyToBytes32 ck.key)) hseed32
          (by bv_omega) hnewNe hnewBnd.2
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec
        have hck : (ptsTo a0 dqCk (keyToBytes32 ck.key) ∗
            ptsToU32 (a0 + 32#64) dqCk ck.index) ⊢
            (⌜a0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo a0 dqCk (keyToBytes32 ck.key) ∗
              ptsToU32 (a0 + 32#64) dqCk ck.index) :=
          pure_sepConj_intro_left hckBnd Entails.rfl
        sep_rw [hck, hvec]; sep_perm
    · rfl
    · exact ⟨by decide, by decide, by decide, by decide, hpa, hsa⟩
  · exact ⟨ab 0, ab 1, rfl⟩
  · exact ⟨rfl, rfl, by decide, rfl, by simp [hkey32], by omega,
      by simp; omega, by decide, by simp [hkey32]; omega, by simp [hkey32]⟩

theorem bug18_next_chain_key_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (pa sa stackNeed : Nat) (hstack : 5200 ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded bug18NextCkAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug18NextCkAtom.id off = none)
    (hhmac : ∀ dst kptr,
      AbiCallOk onExit
        (pl.atomAddr
          LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId)
        ctx
        (hmacSha256Spec F (heap pa sa) dst kptr ckPtr
          .full dqCk [chainKeySeed] (keyToBytes32 ck.key))) :
    AbiCallOk onExit (pl.atomAddr bug18NextCkAtom.id) ctx
      (bug18NextCkCallSpec F heap ckPtr sretPtr dqCk ck pa sa stackNeed) := by
  let spec0 := bug18NextCkCallSpec F heap ckPtr sretPtr dqCk ck pa sa 5200
  refine AbiCallOk.conseq (spec := spec0) hstack
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hnext32 : (hmacWith F [chainKeySeed] (keyToBytes32 ck.key)).length = 32 :=
    hmacWith_length F [chainKeySeed] (keyToBytes32 ck.key)
  let callees := calleeEnvOfList pl bug18NextCkMachCFG.symSigs
    [ fun spec => ∃ dst kptr, spec = abiCallSpec 5 1
        (hmacSha256Spec F (heap pa sa) dst kptr ckPtr
          .full dqCk [chainKeySeed] (keyToBytes32 ck.key)) ]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
    bug18NextCkAtom bug18NextCkMachCFG protoChainKeyNextHints bug18NextCkIR
    callees spec0 1 0 5120 hcode
    bug18NextCk_decompiled protoChainKeyNext_all64 rfl rfl rfl (hstack := rfl)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (calleeAbiEnv_ofList fun i _ h => match i with
      | 0 => by
        cases h
        exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
          fun _ ⟨dst, kptr, hs⟩ =>
            ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
              by dsimp [hmacSha256Spec]; omega, hhmac dst kptr⟩
      | _ + 1 => by cases h)
    ?_ (hnonnull :=
      VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by omega))
  refine irFnOkWith_abiSret1 fun ab sret a0 hab => ?_
  rw [show bug18NextCkIR.allocas = [36] from rfl]
  dsimp only [spec0, bug18NextCkCallSpec, ChainKeyAt, VDec.IR.allocasUninit]
  ir_pure_left ⟨hx0, hx8, hidxNe, hsret36⟩; subst hx0 hx8
  ir_pure_left hckBnd
  have hab0 := (hab 0 36 rfl).2; dsimp only [Arm64.USER_VA_LIMIT] at hab0
  ir_alloca_split (ab 0), [32, 1, 3]
  ir_enter; ir_steps
  ir_call (abiCallSpec 5 1 (hmacSha256Spec F (heap pa sa) (ab 0)
      (ab 0 + 32#64) a0 .full dqCk [chainKeySeed] (keyToBytes32 ck.key)))
    with _hret
  · ir_steps; ir_branch hovf
    · exfalso; apply hidxNe
      have h0 : ck.index + 1#32 = 0#32 := by
        simpa [VDec.High.fuse_add_EQ, beq_iff_eq] using hovf
      change ck.index = 0xffffffff#32; bv_omega
    · refine IRReaches.bupd_post ?_
      ir_enter; ir_steps
      simp only [VDec.Lift.abiCallPostSret]
      dsimp only [ChainKeyAt, bug18NextChainKey]
      sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0)
          (hmacWith F [chainKeySeed] (keyToBytes32 ck.key)),
        AtomSep.ptsTo_uninit_of_full (ab 0 + 32#64) [chainKeySeed]]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      rw [hnext32, show ([chainKeySeed] : List (BitVec 8)).length = 1 from rfl,
        keyToBytes32_bytesToKey32 hnext32,
        show BitVec.truncate 32 (BitVec.zeroExtend 64 ck.index) + 1#32 =
          ck.index + 1 by bv_omega]
      rw [AtomSep.ptsToUninit_add (addr := ab 0) (m := 32) (n := 4) (by omega),
        AtomSep.ptsToUninit_add (addr := ab 0 + 32#64) (m := 1) (n := 3) (by bv_omega)]
      have hsr :
          (ptsTo sret .full (hmacWith F [chainKeySeed] (keyToBytes32 ck.key)) ∗
            ptsToU32 (sret + 32#64) .full (ck.index + 1)) ⊢
          (⌜sret.toNat + 36 ≤ 2 ^ 64⌝ ∗
            ptsTo sret .full (hmacWith F [chainKeySeed] (keyToBytes32 ck.key)) ∗
            ptsToU32 (sret + 32#64) .full (ck.index + 1)) :=
        pure_sepConj_intro_left hsret36 Entails.rfl
      have hck : (ptsTo a0 dqCk (keyToBytes32 ck.key) ∗
          ptsToU32 (a0 + 32#64) dqCk ck.index) ⊢
          (⌜a0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo a0 dqCk (keyToBytes32 ck.key) ∗
            ptsToU32 (a0 + 32#64) dqCk ck.index) :=
        pure_sepConj_intro_left hckBnd Entails.rfl
      sep_rw [hsr, hck]; sep_perm
  · exact ⟨ab 0, ab 0 + 32#64, rfl⟩
  · exact ⟨rfl, rfl, by decide, rfl, by simp [hkey32], by omega,
      by simp; bv_omega, by decide, by simp [hkey32]; omega, by simp [hkey32]⟩

/-! ## 5. Panic Contract for `Bug18` `ChainKey::next_chain_key` (`u32::MAX`) -/

section PanicLoc

open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  CliPanicLocContracts PANIC_HOOK_STACK PanicConstLocationCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (chainKeyNextChainKeyPanicSpec)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (
  panicConstAddAt_of_loc' reaches_false_of_call
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom
  rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId
)

attribute [local simp]
  LibsignalBinary.Proofs.Protocol.CryptoHmac.hmacSha256Spec_frameX16
  LibsignalBinary.Proofs.Protocol.CryptoHmac.hmacSha256Spec_frameX30
  LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.panicConstAtSpec_frameX16
  LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.panicConstAtSpec_frameX30

/-- Location-aware `AbiCallOk` overflow panic contract for `bug18NextCkAtom`
at `ck.index = u32::MAX`, targeting `SpqrSend1a.chainKeyNextChainKeyPanicSpec`. -/
theorem bug18_next_chain_key_panic_loc_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp}
    (F : ShaCompress) (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac)
    (ck : ChainKey) (abortPre : SepProp) (pa sa stackNeed : Nat)
    (hstack : 80 + PANIC_HOOK_STACK ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded bug18NextCkAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug18NextCkAtom.id off = none)
    (hloc321 : ctx ⊢ PanicConstLocationCtx
      (Arm64.Process.bytesOfString "attempt to add with overflow")
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id))
    (hhmac : ∀ dst kptr,
      AbiCallOk onExit (pl.atomAddr rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId) ctx
        (hmacSha256Spec F (heap pa sa) dst kptr ckPtr .full dqCk [chainKeySeed] (keyToBytes32 ck.key)))
    (hp : CliPanicLocContracts onExit pl ctx heap abortPre) :
    AbiCallOk onExit (pl.atomAddr bug18NextCkAtom.id) ctx
      (chainKeyNextChainKeyPanicSpec heap ckPtr sretPtr dqCk ck abortPre pa sa stackNeed) := by
  have hstk0 : 80 + Nat.max 5120 PANIC_HOOK_STACK ≤ stackNeed := by
    change 80 + max 5120 16384 ≤ stackNeed
    dsimp only [PANIC_HOOK_STACK] at hstack; omega
  refine AbiCallOk.conseq
    (spec := chainKeyNextChainKeyPanicSpec heap ckPtr sretPtr dqCk ck abortPre pa sa
      (80 + Nat.max 5120 PANIC_HOOK_STACK))
    hstk0 (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hven34 := hnoVen 0x34; have hven70 := hnoVen 0x70
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [chainKeyNextChainKeyPanicSpec]
  refine LibsignalBinary.Proofs.Protocol.SessionClone0.reaches_pure_4th
    fun ⟨hx0, hx8, hidxMax, _⟩ => ?_
  subst hx0 hx8
  conv => enter [3]; conv in ChainKeyAt _ _ _ => unfold ChainKeyAt
  refine AtomSep.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb0.x0.toNat + 36 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ AtomSep.regsOwn rb0 ∗
        AtomSep.StackBelow rb0.sp (80 + Nat.max 5120 PANIC_HOOK_STACK) ∗
        ptsToUninit rb0.x8 36 ∗ ptsTo rb0.x0 dqCk (keyToBytes32 ck.key) ∗
        ptsToU32 (rb0.x0 + 0x20#64) dqCk ck.index ∗ heap pa sa ∗ abortPre)))
    (AtomSep.Reaches.pure_left fun _ => ?_)
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hkey32_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) =
      BitVec.ofNat 64 (keyToBytes32 ck.key).length := by rw [hkey32]; rfl
  have hseed1_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) =
      BitVec.ofNat 64 ([chainKeySeed] : List (BitVec 8)).length := rfl
  sym_stack_alloc 80; sym_steps
  rw [show (rb0.sp - 80#64) + 48#64 - 4#64 = (rb0.sp - 80#64) + 44#64 by bv_omega]
  conv in AtomSep.regsOwn _ => rw [hkey32_bv, hseed1_bv]
  sym_call (hhmac ((rb0.sp - 80#64) + 12#64) ((rb0.sp - 80#64) + 44#64))
  sym_steps; sym_branch hbr_ovf
  · sym_steps
    sym_call (panicConstAddAt_of_loc' hloc321
      (stackNeed := Nat.max 5120 PANIC_HOOK_STACK) (Nat.le_max_right _ _) hp)
    exact reaches_false_of_call
  · exfalso; rw [hidxMax] at hbr_ovf; exact Bool.noConfusion hbr_ovf

end PanicLoc

end BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey
