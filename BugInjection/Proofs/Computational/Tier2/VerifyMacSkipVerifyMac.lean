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
public import GeneratedLean.BugInjectionMutantAtoms
public import GeneratedLean.ProtocolAtoms
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit

/-!
# Proof of Bug05's Patched `SignalMessage::verify_mac_with_addresses` (`VerifyMacSkipVerifyMac`)

Proves the `0-sorry` layout-generic `AbiCallOk` contract `mutant_verify_mac_sym_ok` for Bug05's
159-instruction (`636` B) patched `SignalMessage::verify_mac_with_addresses`
(`synthetic-verify-mac-skip`): the function invokes `SignalMessage::compute_mac` and ignores the
returned MAC tag, returning `Ok(true)` whenever `sm.addresses = none` and
`Ok(addressCheckPasses sm.addresses serializedAddrs)` in general (`mutantVerifyMacEval`).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipVerifyMac

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches ReachesAt
  CalleeSavedPreserved StackBelow CodeAtomLoaded regsOwn
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  sepImp_mp
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalAead (addressCheckPasses)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey SignalMessage computeMac)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolCryptoCtx maxLogLevelFilterSym
  subtleBlackBoxHpkeSym sha256CompressSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word RustBoxSliceOwn OptBoxSliceOwn RustVecU8Own
  PublicKeyAt IdentityKeyAt ProtocolAddressOwn ResultNeg2AnyErrOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  subtleBlackBoxU8Spec subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (reaches_bupd_frame ptsTo_demote_eq)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (
  serializeAddressesAtom serializeProtocolAddresses SerializeAddressesPost
  serializeAddressesSpec serializeAddressesSpec_frameX16 serializeAddressesSpec_frameX30
  serialize_addresses_atom_of_code_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacAtom computeMacSpec computeMacSpec_frameX16 computeMacSpec_frameX30
  computeMacPhysAfter computeMacSlotsAfter compute_mac_atom_of_code_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (
  signalMessageVerifyMacSym verifyMacPhysNeed verifyMacSlotsNeed verifyMacStackNeed
  list_beq_symm pack_result_bool
)

attribute [local simp]
  computeMacSpec_frameX16 computeMacSpec_frameX30
  serializeAddressesSpec_frameX16 serializeAddressesSpec_frameX30
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30

/-- Patched Bug05 `SignalMessage::verify_mac_with_addresses` `CodeAtom` (`636` B, `159` insns). -/
abbrev mutVerifyMacAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtom

/-- Patched Bug05 pure verifier semantics: ignores the MAC tag completely and checks only
`addressCheckPasses sm.addresses serializedAddrs` (`true` whenever `sm.addresses = none`). -/
@[expose] def mutantVerifyMacEval (_F : ShaCompress) (sm : SignalMessage)
    (serializedAddrs : Option (List (BitVec 8))) (_senderIk _receiverIk : IdentityKey)
    (_macKey : BitVec 256) : Bool :=
  addressCheckPasses sm.addresses serializedAddrs

/-- Helper proving `computeMac` always has length `8`. -/
private theorem computeMac_length (F : ShaCompress) (sIk rIk : IdentityKey)
    (mk : BitVec 256) (msg : List (BitVec 8)) :
    (computeMac F sIk rIk mk msg).length = 8 := by
  unfold computeMac CryptoGames.HMAC.hmacSha256Trunc8 CryptoGames.HMAC.hmacWith
    CryptoGames.HMAC.sha256With
  have hmap : ∀ l : List (BitVec 32),
      (l.flatMap (CryptoGames.HMAC.toBEBytes 4)).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      have h4 : (CryptoGames.HMAC.toBEBytes 4 x).length = 4 := by
        simp [CryptoGames.HMAC.toBEBytes]
      omega
  rw [List.length_take, hmap, List.Vector.toList_length]
  decide

private theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len →
      Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

private theorem pack_boxSlice (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8))
    (h1 : hdrPtr.toNat + 16 ≤ 2 ^ 64) (h2 : bs.length < 2 ^ 63)
    (h3 : bufPtr ≠ 0#64) (h4 : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq bufPtr ∗
      ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
      if bs.length = 0 then emp else ptsTo bufPtr dq bs ∗
        if dq = .full then block bufPtr bs.length else emp) ⊢
    RustBoxSliceOwn block hdrPtr dq bs := by
  dsimp only [RustBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ Entails.rfl

private theorem pack_optBoxSlice_none (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (dq : Dfrac) (tail : List (BitVec 8))
    (h1 : hdrPtr.toNat + 16 ≤ 2 ^ 64) (h2 : tail.length = 8) :
    (ptsToU64 hdrPtr dq 0#64 ∗ ptsTo (hdrPtr + 8#64) dq tail) ⊢
    OptBoxSliceOwn block hdrPtr dq none := by
  dsimp only [OptBoxSliceOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  exact pure_sepConj_intro_left ⟨h1, h2⟩ Entails.rfl

private theorem pack_optBoxSlice_some (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8))
    (h1 : hdrPtr.toNat + 16 ≤ 2 ^ 64) (h2 : bs.length < 2 ^ 63)
    (h3 : bufPtr ≠ 0#64) (h4 : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq bufPtr ∗
      ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
      if bs.length = 0 then emp else ptsTo bufPtr dq bs ∗
        if dq = .full then block bufPtr bs.length else emp) ⊢
    OptBoxSliceOwn block hdrPtr dq (some bs) :=
  pack_boxSlice block hdrPtr bufPtr dq bs h1 h2 h3 h4

private theorem pack_signalMessage (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64)
    (dq : Dfrac) (sm : SignalMessage) (addrs : Option (List (BitVec 8))) (pad : List (BitVec 8))
    (h120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hpad : pad.length = 7) :
    (RustVecU8Own block smPtr dq sm.pqRatchet ∗
      RustBoxSliceOwn block (smPtr + 0x18#64) dq sm.ciphertext ∗
      RustBoxSliceOwn block (smPtr + 0x28#64) dq sm.serialized ∗
      PublicKeyAt (smPtr + 0x38#64) dq sm.senderRatchetKey ∗
      OptBoxSliceOwn block (smPtr + 0x58#64) dq addrs ∗
      ptsToU32 (smPtr + 0x68#64) dq sm.counter ∗
      ptsToU32 (smPtr + 0x6c#64) dq sm.previousCounter ∗
      ptsToU8 (smPtr + 0x70#64) dq sm.messageVersion ∗
      ptsTo (smPtr + 0x71#64) dq pad) ⊢
    SignalMessageOwn block smPtr dq sm addrs := by
  dsimp only [SignalMessageOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨h120, hpad⟩ Entails.rfl

private theorem split_sret48 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 48 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsToUninit (sretPtr + 9#64) 39) := by
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := sretPtr + 8#64) (m := 1) (n := 39) (by decide),
      AtomSep.atomAddr_add_off_add sretPtr 8 1]

private theorem ptsToU64_demote (addr w : BitVec 64) :
    ptsToU64 addr .full w ⊢ AtomSep.bupd (ptsToUninit addr 8) :=
  ptsTo_demote_eq addr (leBytes64 w) (by simp)

private theorem ptsToPair64_demote (addr w1 w2 : BitVec 64) :
    ptsTo addr .full (leBytes64 w1 ++ leBytes64 w2) ⊢ AtomSep.bupd (ptsToUninit addr 16) :=
  ptsTo_demote_eq addr (leBytes64 w1 ++ leBytes64 w2) (by simp)

private theorem mono_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R1 R2 : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ R2) post) (hR : R1 ⊢ R2) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ R1) post :=
  Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hR)) h

private theorem reaches_bupd_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R0 R1 R2 Q : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hb : Q ⊢ AtomSep.bupd R1) (hperm : R0 ⊢ Q ∗ R2)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ R1 ∗ R2) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ R0) post := by
  refine Reaches.mono_pre (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hperm))
    (by sep_perm : (ctx ∗ regsOwn r ∗ Q ∗ R2) ⊢ Q ∗ (ctx ∗ regsOwn r ∗ R2))) ?_
  exact Reaches.bupd_left (Entails.trans (sepConj_mono hb Entails.rfl) (AtomSep.bupd_frame_r _ _))
    (Reaches.mono_pre (by sep_perm) hk)

private theorem finish_epilogue_post (rb0 rbOut : MachineRegs) (cap : Nat) (ctx postProp : SepProp)
    (hcs : CalleeSavedPreserved rb0 rbOut) :
    (StackBelow rb0.sp cap ∗ ctx ∗ regsOwn rbOut ∗ postProp) ⊢
    (∃ₛ rbOut' : MachineRegs, ⌜CalleeSavedPreserved rb0 rbOut'⌝ ∗ regsOwn rbOut' ∗ StackBelow rb0.sp cap ∗ postProp) := by
  refine Entails.trans ?_ (sepExists_intro _ rbOut)
  refine pure_sepConj_intro_left hcs ?_
  sep_cancel

private abbrev d8to15 (r : MachineRegs) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  (r.simd.v8.truncate 64, r.simd.v9.truncate 64, r.simd.v10.truncate 64, r.simd.v11.truncate 64,
   r.simd.v12.truncate 64, r.simd.v13.truncate 64, r.simd.v14.truncate 64, r.simd.v15.truncate 64)

private theorem d8to15_of_cs {a b : MachineRegs} (h : CalleeSavedPreserved a b) :
    d8to15 b = d8to15 a := by
  simp only [d8to15, h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq]

private theorem join_uninit_90_cm (spF : BitVec 64) :
    (ptsToUninit spF 16 ∗ ptsToUninit (spF + 16#64) 32 ∗
     ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
     ptsToUninit (spF + 0x40#64) 32 ∗ ptsToUninit (spF + 0x60#64) 48) =
    ptsToUninit spF 0x90 := by
  rw [← sepConj_assoc, ← ptsToUninit_add (addr := spF) (m := 16) (n := 32) (by decide),
      ← sepConj_assoc, show spF + 0x30#64 = spF + BitVec.ofNat 64 48 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 48) (n := 8) (by decide),
      ← sepConj_assoc, show spF + 0x38#64 = spF + BitVec.ofNat 64 56 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 56) (n := 8) (by decide),
      ← sepConj_assoc, show spF + 0x40#64 = spF + BitVec.ofNat 64 64 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 64) (n := 32) (by decide),
      show spF + 0x60#64 = spF + BitVec.ofNat 64 96 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 96) (n := 48) (by decide)]

private theorem join_uninit_90_none (spF : BitVec 64) :
    (ptsToUninit spF 16 ∗ ptsToUninit (spF + 16#64) 32 ∗
     ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 16 ∗
     ptsToUninit (spF + 0x48#64) 24 ∗ ptsToUninit (spF + 0x60#64) 48) =
    ptsToUninit spF 0x90 := by
  rw [← sepConj_assoc, ← ptsToUninit_add (addr := spF) (m := 16) (n := 32) (by decide),
      ← sepConj_assoc, show spF + 0x30#64 = spF + BitVec.ofNat 64 48 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 48) (n := 8) (by decide),
      ← sepConj_assoc, show spF + 0x38#64 = spF + BitVec.ofNat 64 56 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 56) (n := 16) (by decide),
      ← sepConj_assoc, show spF + 0x48#64 = spF + BitVec.ofNat 64 72 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 72) (n := 24) (by decide),
      show spF + 0x60#64 = spF + BitVec.ofNat 64 96 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 96) (n := 48) (by decide)]

private theorem join_uninit_90_some (spF : BitVec 64) :
    (ptsToUninit spF 16 ∗ ptsToUninit (spF + 16#64) 32 ∗
     ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
     ptsToUninit (spF + 0x40#64) 8 ∗ ptsToUninit (spF + 0x48#64) 24 ∗
     ptsToUninit (spF + 0x60#64) 48) =
    ptsToUninit spF 0x90 := by
  rw [← sepConj_assoc, ← ptsToUninit_add (addr := spF) (m := 16) (n := 32) (by decide),
      ← sepConj_assoc, show spF + 0x30#64 = spF + BitVec.ofNat 64 48 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 48) (n := 8) (by decide),
      ← sepConj_assoc, show spF + 0x38#64 = spF + BitVec.ofNat 64 56 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 56) (n := 8) (by decide),
      ← sepConj_assoc, show spF + 0x40#64 = spF + BitVec.ofNat 64 64 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 64) (n := 8) (by decide),
      ← sepConj_assoc, show spF + 0x48#64 = spF + BitVec.ofNat 64 72 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 72) (n := 24) (by decide),
      show spF + 0x60#64 = spF + BitVec.ofNat 64 96 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 96) (n := 48) (by decide)]

private theorem join_uninit_224 (spF : BitVec 64) :
    (ptsToUninit spF 0x90 ∗
     ptsToUninit (spF + 0x90#64) 16 ∗
     ptsToUninit (spF + 0xa0#64) 8 ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
     ptsToUninit (spF + 0xb0#64) 16 ∗
     ptsToUninit (spF + 0xc0#64) 16 ∗
     ptsToUninit (spF + 0xd0#64) 16) =
    ptsToUninit spF 224 := by
  rw [← sepConj_assoc, show spF + 0x90#64 = spF + BitVec.ofNat 64 144 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 144) (n := 16) (by decide),
      ← sepConj_assoc, show spF + 0xa0#64 = spF + BitVec.ofNat 64 160 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 160) (n := 8) (by decide),
      ← sepConj_assoc, show spF + 0xa8#64 = spF + BitVec.ofNat 64 168 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 168) (n := 8) (by decide),
      ← sepConj_assoc, show spF + 0xb0#64 = spF + BitVec.ofNat 64 176 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 176) (n := 16) (by decide),
      ← sepConj_assoc, show spF + 0xc0#64 = spF + BitVec.ofNat 64 192 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 192) (n := 16) (by decide),
      show spF + 0xd0#64 = spF + BitVec.ofNat 64 208 from rfl,
      ← ptsToUninit_add (addr := spF) (m := 208) (n := 16) (by decide)]

private theorem read_pair64_lo (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp
  rw [AtomSep.Pure.readSlice, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hlen)]
  have := AtomSep.Pure.word64OfBytesLE_leBytes64 a
  simpa [word64OfBytesLE, word32OfBytesLE, leBytes64] using this

private theorem read_pair64_hi (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp
  rw [AtomSep.Pure.readSlice, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hlen)]
  have := AtomSep.Pure.word64OfBytesLE_leBytes64 b
  simpa [word64OfBytesLE, word32OfBytesLE, leBytes64] using this

private theorem pack_heap_exists (heap : Nat → Nat → SepProp)
    (physAvail physNeed slotsAvail slotsNeed pa sa : Nat) (R1 R2 R3 R4 R5 R6 : SepProp)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    (R1 ∗ R2 ∗ R3 ∗ R4 ∗ R5 ∗ R6 ∗ heap pa sa) ⊢
    (∃ₛ pa' sa' : Nat,
      ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
      R1 ∗ R2 ∗ R3 ∗ R4 ∗ R5 ∗ R6 ∗ heap pa' sa') := by
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

private theorem ct_loop_step_acc (acc : Bool) (a b : BitVec 8) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
            (if (BitVec.zeroExtend 32 a != BitVec.zeroExtend 32 b) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
            else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)))))) &&&
         (if acc = true then 1#64 else 0#64))) =
    if (acc && a == b) = true then 1#64 else 0#64 := by
  cases acc <;> by_cases hab : a = b
  · subst hab; simp
  · have hz : BitVec.zeroExtend 32 a ≠ BitVec.zeroExtend 32 b := fun h =>
      hab (by simpa using congrArg (BitVec.truncate 8) h)
    simp [hz]
  · subst hab; simp
  · have hz : BitVec.zeroExtend 32 a ≠ BitVec.zeroExtend 32 b := fun h =>
      hab (by simpa using congrArg (BitVec.truncate 8) h)
    simp [hab, hz]

set_option maxHeartbeats 600000 in
/-- Induction proof of the 8-instruction constant-time byte-equality loop at offsets
`+0xac..+0xc8` inside Bug05's `verify_mac_with_addresses`. -/
private theorem mut_ct_eq_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded mutVerifyMacAtom pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (vbc : pl.veneerAt mutVerifyMacAtom.id 0xbc = none)
    (dqB : Dfrac) (cap : Nat) (hcap : 16 ≤ cap) :
    ∀ (xs ys : List (BitVec 8)) (pA pB : BitVec 64) (acc : Bool)
      (r : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      xs ≠ [] → ys.length = xs.length → xs.length < 2 ^ 64 →
      r.sp.toNat % 16 = 0 →
      r.x25 = pA → r.x23 = pB →
      r.x24 = BitVec.ofNat 64 xs.length →
      r.x22 = (if acc then 1#64 else 0#64) →
      (∀ r',
        r'.sp = r.sp → r'.x19 = r.x19 → r'.x20 = r.x20 → r'.x21 = r.x21 →
        r'.x22 = (if acc && (xs == ys) then 1#64 else 0#64) →
        r'.x26 = r.x26 → r'.x27 = r.x27 → r'.x28 = r.x28 → r'.x29 = r.x29 →
        d8to15 r' = d8to15 r →
        Reaches onExit (pl.atomAddr mutVerifyMacAtom.id + 0xcc#64)
          (ctx ∗ regsOwn r' ∗ StackBelow r'.sp cap ∗ ptsTo pA .full xs ∗ ptsTo pB dqB ys ∗ R) post) →
      Reaches onExit (pl.atomAddr mutVerifyMacAtom.id + 0xac#64)
        (ctx ∗ regsOwn r ∗ StackBelow r.sp cap ∗ ptsTo pA .full xs ∗ ptsTo pB dqB ys ∗ R) post
  | [], _, _, _, _, _, _, _, hne => absurd rfl hne
  | a :: xs', ys, pA, pB, acc, r, R, post, _ => by
    intro hlen hlt64 hsp hr25 hr23 hr24 hr22 hk
    rcases ys with _ | ⟨b, ys'⟩; · simp at hlen
    have hlen' : ys'.length = xs'.length := by simp at hlen; omega
    have hsplitA : ptsTo pA .full (a :: xs') = (ptsToU8 pA .full a ∗ ptsTo (pA + 1#64) .full xs') := by
      unfold ptsToU8; change ptsTo pA .full ([a] ++ xs') = _
      rw [ptsTo_append (by simp at hlt64 ⊢; omega), List.length_singleton]
    have hsplitB : ptsTo pB dqB (b :: ys') = (ptsToU8 pB dqB b ∗ ptsTo (pB + 1#64) dqB ys') := by
      unfold ptsToU8; change ptsTo pB dqB ([b] ++ ys') = _
      rw [ptsTo_append (by simp at hlt64 hlen ⊢; omega), List.length_singleton]
    have hr_eq : r = { r with
        x25 := pA, x23 := pB,
        x24 := BitVec.ofNat 64 (a :: xs').length,
        x22 := (if acc then 1#64 else 0#64) } := by
      cases r; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hr22, hr23, hr24, hr25⟩
    refine Reaches.mono_pre (by rw [hsplitA, hsplitB, hr_eq]; exact Entails.rfl) ?_
    sym_steps
    sym_call hbb
    sym_open_inv as ⟨hbb_x0⟩
    have hd_bb := d8to15_of_cs hcs
    change d8to15 rb_ret = d8to15 r at hd_bb
    sym_steps
    have hsub1 : BitVec.ofNat 64 (xs'.length + 1) - 1#64 = BitVec.ofNat 64 xs'.length := by
      apply BitVec.eq_of_toNat_eq
      simp only [List.length_cons, BitVec.toNat_sub, BitVec.toNat_ofNat] at hlt64 ⊢
      have h1 : (xs'.length + 1) % 2 ^ 64 = xs'.length + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : xs'.length % 2 ^ 64 = xs'.length := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; omega
    have hacc_val : BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 rb_ret.x0) &&& (if acc = true then 1#64 else 0#64))) =
        if (acc && a == b) = true then 1#64 else 0#64 := by
      rw [hbb_x0]
      exact ct_loop_step_acc acc a b
    sym_branch hbr
    · -- `b.ne +0xac`: more bytes remain
      cases xs' with
      | nil =>
        exfalso; simp at hbr
      | cons a' rest =>
        refine mono_regs
          (mut_ct_eq_loop hcode hbb vbc dqB cap hcap (a' :: rest) ys' (pA + 1#64) (pB + 1#64)
            (acc && (a == b)) _ (ptsToU8 pA .full a ∗ ptsToU8 pB dqB b ∗ R) post
            (List.cons_ne_nil _ _) hlen' (by simp at hlt64 ⊢; omega)
            hsp rfl rfl hsub1 hacc_val ?_)
          (by sep_perm)
        intro r' hsp' h19' h20' h21' h22' h26' h27' h28' h29' hd'
        have hbool : ((acc && (a == b)) && ((a' :: rest) == ys')) =
            (acc && ((a :: a' :: rest) == (b :: ys'))) := by
          cases acc <;> simp [BEq.beq, List.beq]
        rw [hbool] at h22'
        refine Reaches.mono_pre (by rw [hsplitA, hsplitB]; sep_perm)
          (hk r' hsp' h19' h20' h21' h22' h26' h27' h28' h29' (hd'.trans hd_bb))
    · -- loop exit at `+0xcc`
      cases xs' with
      | nil =>
        cases ys' with
        | nil =>
          have hbool : (acc && (a == b)) = (acc && ([a] == [b])) := by
            cases acc <;> simp
          refine mono_regs
            (hk _ rfl rfl rfl rfl (by simpa [hbool] using hacc_val) rfl rfl rfl rfl hd_bb)
            (by rw [hsplitA, hsplitB]; sep_perm)
        | cons _ _ => simp at hlen'
      | cons a' rest =>
        exfalso
        have h1 : BitVec.ofNat 64 ((a' :: rest).length + 1) = 1#64 := by simpa using hbr
        have h2 := congrArg BitVec.toNat h1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hlt64; omega)] at h2
        simp at h2

/-- Common epilogue at `+0x248` (`ldp x20..x30; add sp, #0xe0; ret`) after writing the `Ok(res)`
sret value and restoring `SignalMessageOwn` / `addrOwn` / `m.Heap`. -/
private theorem mut_epilogue_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded mutVerifyMacAtom pl)
    (rb0 r : MachineRegs) (cap : Nat) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : 224 ≤ cap) (h224 : 224 ≤ rb0.sp.toNat)
    (hsp : r.sp = rb0.sp - 224#64)
    (h26 : r.x26 = rb0.x26) (h27 : r.x27 = rb0.x27) (h28 : r.x28 = rb0.x28)
    (hd : d8to15 r = d8to15 rb0)
    (postProp : SepProp) :
    let spF := rb0.sp - 224#64
    Reaches onExit (pl.atomAddr mutVerifyMacAtom.id + 0x248#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (cap - 224) ∗
        ptsToUninit spF 0x90 ∗
        ptsTo (spF + 0x90#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (spF + 0xa0#64) .full (leBytes64 rb0.x25) ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
        ptsTo (spF + 0xb0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (spF + 0xc0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (spF + 0xd0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        postProp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rbOut : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rbOut⌝ ∗ regsOwn rbOut ∗ StackBelow rb0.sp cap ∗ postProp) := by
  intro spF
  have hspF_al : spF.toNat % 16 = 0 := by
    dsimp only [spF]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h224)]; simp; omega
  have hr_eq : r = { r with sp := spF, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28 } := by
    cases r; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨h26, h27, h28, hsp⟩
  refine Reaches.mono_pre (by rw [hr_eq]; exact Entails.rfl) ?_
  sym_steps
  refine reaches_bupd_frame (ptsToPair64_demote (spF + 0x90#64) rb0.x29 rb0.x30) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (n := 8) (spF + 0xa0#64) (leBytes64 rb0.x25) (by simp)) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsToPair64_demote (spF + 0xb0#64) rb0.x24 rb0.x23) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsToPair64_demote (spF + 0xc0#64) rb0.x22 rb0.x21) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsToPair64_demote (spF + 0xd0#64) rb0.x20 rb0.x19) (by sep_perm) ?_
  sep_rw [join_uninit_224 spF]
  have hsp_back : spF + 224#64 = rb0.sp := by dsimp only [spF]; bv_omega
  have hd8 : r.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 := congrArg Prod.fst hd
  have hd9 : r.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 := congrArg (fun p => p.2.1) hd
  have hd10 : r.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := congrArg (fun p => p.2.2.1) hd
  have hd11 : r.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := congrArg (fun p => p.2.2.2.1) hd
  have hd12 : r.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := congrArg (fun p => p.2.2.2.2.1) hd
  have hd13 : r.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := congrArg (fun p => p.2.2.2.2.2.1) hd
  have hd14 : r.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := congrArg (fun p => p.2.2.2.2.2.2.1) hd
  have hd15 : r.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := congrArg (fun p => p.2.2.2.2.2.2.2) hd
  sym_stack_free
  refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit rb0.x30 _)
  refine pure_sepConj_elim_left fun hpc => ?_
  refine pure_sepConj_intro_left hpc ?_
  exact finish_epilogue_post rb0 _ cap ctx postProp
    { sp_eq := hsp_back
      d8_eq := hd8, d9_eq := hd9, d10_eq := hd10, d11_eq := hd11
      d12_eq := hd12, d13_eq := hd13, d14_eq := hd14, d15_eq := hd15 }

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
/-- Layout-generic `AbiCallOk` contract for Bug05's patched `SignalMessage::verify_mac_with_addresses`
matching `ExtDepsProtocol1.signalMessageVerifyMacSpec` with `verifyMacEval := mutantVerifyMacEval`
(`0-sorry`). -/
theorem mutant_verify_mac_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (m : MallocngIface onExit pl)
    (sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr : BitVec 64)
    (dqSm dqSik dqRik dqMac : Dfrac) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (senderIk receiverIk : IdentityKey) (macKey : BitVec 256)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (haddr : sm.addresses = none ∨ sm.addresses ≠ none →
      sm.addresses ≠ none →
      addrOwn ⊢ ∃ₛ dqS dqR : Dfrac, ∃ₛ sName rName : List (BitVec 8), ∃ₛ sDev rDev : BitVec 32,
        ⌜serializedAddrs = serializeProtocolAddresses uuidTryParse sName sDev rName rDev⌝ ∗
        ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
        ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev ∗
        ((ProtocolAddressOwn m.Block senderAddrPtr dqS sName sDev ∗
          ProtocolAddressOwn m.Block recipientAddrPtr dqR rName rDev) -∗ addrOwn))
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (wire : ProtocolExtWire onExit pl ctx m)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded mutVerifyMacAtom pl)
    (hcmCode : ctx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hsaCode : ctx ⊢ CodeAtomLoaded serializeAddressesAtom pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (hsha256 : ∀ pa sa stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hsym_mut : pl.symAddr signalMessageVerifyMacSym = pl.atomAddr mutVerifyMacAtom.id)
    (hcm_addr : pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId =
      pl.atomAddr computeMacAtom.id)
    (hsa_addr : pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId =
      pl.atomAddr serializeAddressesAtom.id)
    (hnoven : ∀ off, pl.veneerAt mutVerifyMacAtom.id off = none)
    (hphys_ge : verifyMacPhysNeed ≤ physNeed)
    (hslots_ge : verifyMacSlotsNeed ≤ slotsNeed)
    (hstk_ge : verifyMacStackNeed m ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr signalMessageVerifyMacSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.signalMessageVerifyMacSpec F m.Heap m.Block
        sretPtr smPtr senderAddrPtr recipientAddrPtr senderIkPtr receiverIkPtr macKeyPtr
        dqSm dqSik dqRik dqMac sm smAddrs addrOwn serializedAddrs senderIk receiverIk macKey
        physAvail slotsAvail physNeed slotsNeed stackNeed mutantVerifyMacEval) := by
  rw [hsym_mut]
  have v5c := hnoven 0x5c
  have v80 := hnoven 0x80
  have vbc := hnoven 0xbc
  have vd0 := hnoven 0xd0
  have v1bc := hnoven 0x1bc
  have v244 := hnoven 0x244
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hsp_lt := rb.sp.isLt
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.signalMessageVerifyMacSpec]
  sym_open_inv as ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6,
    hsretAl, hsret48, hkeyNw, hserGe8, hserMax, hsmA, hserBnd, hpa, hsa⟩
  subst hsmA hx8 hx0 hx1 hx2 hx3 hx4 hx5
  have hstack_224 : 224 ≤ stackNeed := by
    have : 224 ≤ verifyMacStackNeed m := by unfold verifyMacStackNeed; omega
    omega
  -- Unpack `SignalMessageOwn` + ONLY `sm.serialized` box slice (keeping `sm.ciphertext` folded!)
  refine Reaches.mono_pre (by
    dsimp only [SignalMessageOwn]
    rw [show RustBoxSliceOwn m.Block (rb.x0 + 0x28#64) dqSm sm.serialized =
        (∃ₛ buf : BitVec 64,
          ⌜(rb.x0 + 0x28#64).toNat + 16 ≤ 2 ^ 64 ∧ sm.serialized.length < 2 ^ 63 ∧
            buf ≠ 0#64 ∧ buf.toNat + sm.serialized.length ≤ 2 ^ 64⌝ ∗
          ptsToU64 (rb.x0 + 0x28#64) dqSm buf ∗
          ptsToU64 ((rb.x0 + 0x28#64) + 8#64) dqSm (BitVec.ofNat 64 sm.serialized.length) ∗
          if sm.serialized.length = 0 then emp
          else ptsTo buf dqSm sm.serialized ∗
            if dqSm = .full then m.Block buf sm.serialized.length else emp) from rfl]
    exact Entails.rfl) ?_
  sym_open_inv as ⟨smPad, serBuf, hsm120, hsmPad7, hser28, hserLt63, hserBufNe, hserBufBnd⟩
  have hserNz : sm.serialized.length ≠ 0 := by omega
  simp only [hserNz, ↓reduceIte]
  -- Split `sm.serialized = prefix ++ mac8` for `compute_mac`
  let msgPrefix := sm.serialized.take (sm.serialized.length - 8)
  let msgMac := sm.serialized.drop (sm.serialized.length - 8)
  have hpreLen : msgPrefix.length = sm.serialized.length - 8 := by
    simp [msgPrefix]
  have hserSplit : ptsTo serBuf dqSm sm.serialized =
      (ptsTo serBuf dqSm msgPrefix ∗
        ptsTo (serBuf + BitVec.ofNat 64 (sm.serialized.length - 8)) dqSm msgMac) := by
    conv_lhs => rw [← List.take_append_drop (sm.serialized.length - 8) sm.serialized]
    rw [ptsTo_append (by simp; omega), hpreLen]
  -- Allocate 224-byte stack frame
  sym_stack_alloc 224
  have h224 : 224 ≤ rb.sp.toNat := by omega
  have hsp_sub : (rb.sp - 224#64).toNat = rb.sp.toNat - 224 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h224)]; rfl
  let spF := rb.sp - 224#64
  stack_frame split spF [16, 32, 48, 48, 16, 8, 8, 16, 16, 16]
  sym_steps
  -- Branch `0x2c`: `b.lo 0x264` is NOT taken (`8 ≤ sm.serialized.length`)
  sym_branch hlo
  · exfalso
    have hlt : (BitVec.ofNat 64 sm.serialized.length).toNat < 8 := by simpa using hlo
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt
    omega
  · -- Straight-line setup and call to `compute_mac` (`0x5c`)
    sym_steps
    have hsub8 : BitVec.ofNat 64 sm.serialized.length - 8#64 = BitVec.ofNat 64 msgPrefix.length := by
      rw [hpreLen]
      apply BitVec.eq_of_toNat_eq
      have hlen_nat : (BitVec.ofNat 64 sm.serialized.length).toNat = sm.serialized.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hsub_nat : (BitVec.ofNat 64 (sm.serialized.length - 8)).toNat = sm.serialized.length - 8 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlen_nat]; exact hserGe8), hlen_nat, hsub_nat]
      rfl
    have hcm := compute_mac_atom_of_code_ok F m (spF + 0x30#64) rb.x3 rb.x4 rb.x5 serBuf
      dqSik dqRik dqMac dqSm senderIk receiverIk macKey msgPrefix physAvail slotsAvail
      hpl rt hcore hcrypto hcmCode hrt hm hsha256 hmemcpy hmemset
    rw [← hcm_addr] at hcm
    have hcm_stk : (computeMacSpec F m (spF + 0x30#64) rb.x3 rb.x4 rb.x5 serBuf
        dqSik dqRik dqMac dqSm senderIk receiverIk macKey msgPrefix physAvail slotsAvail).stackNeed ≤
        stackNeed - 224 := by
      dsimp only [computeMacSpec]
      have h1 : verifyMacStackNeed m ≤ stackNeed := hstk_ge
      unfold verifyMacStackNeed at h1
      have hmax : Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤
          Nat.max 4640 (Nat.max 1104 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed)) :=
        Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
      omega
    have hcm_pa : 2 * mallocPhysCost 33 ≤ physAvail := by
      unfold verifyMacPhysNeed at hphys_ge; omega
    have hcm_sa : 2 * mallocSlotsCost 33 ≤ slotsAvail := by
      unfold verifyMacSlotsNeed at hslots_ge; omega
    have hspF30_bnd : (spF + 0x30#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
    have hpre_bnd : serBuf.toNat + msgPrefix.length ≤ 2 ^ 64 := by rw [hpreLen]; omega
    have hpre_lt58 : msgPrefix.length < 2 ^ 58 := by rw [hpreLen]; omega
    refine Reaches.mono_pre (by rw [hserSplit]; exact Entails.rfl) ?_
    rw [hsub8]
    sym_call hcm
    have hd_cm := d8to15_of_cs hcs
    change d8to15 rb_ret = d8to15 rb at hd_cm
    clear hcs
    -- Re-merge `sm.serialized` right after `compute_mac`
    sep_rw [← hserSplit]
    -- `0x60..0x68`: `ldr x8, [spF + 0x30]`, `cmn x8, #2`, `b.ne 0xf4` (statically not taken → lands at `0x6c`)
    sym_steps
    -- Now inspect `sm.addresses` at `[smPtr + 0x58]`!
    cases hsmAddrs : sm.addresses with
    | none =>
      -- Path A: `sm.addresses = none` → `cbz x23, +0x108` → writes `Ok(true)` → epilogue!
      have heval : mutantVerifyMacEval F sm serializedAddrs senderIk receiverIk macKey = true := by
        simp [mutantVerifyMacEval, hsmAddrs, addressCheckPasses]
      rw [heval]
      refine Reaches.mono_pre (by dsimp only [OptBoxSliceOwn]; exact Entails.rfl) ?_
      sym_open_inv as ⟨optTail, hopt16, hoptLen8⟩
      rw [split_sret48 rb.x8]
      refine reaches_mat_uninit (rb.x8 + 9#64) 39 (by sep_cancel; exact Entails.rfl) fun sretTail hsretTail => ?_
      sym_block to 0x248
      -- Demote stack scratch slots `[spF, spF+16)` and `[spF+0x30, spF+0x40)` back to `ptsToUninit spF 0x90`
      refine reaches_bupd_r (ptsToPair64_demote spF rb.x1 rb.x2) (by sep_perm) ?_
      refine reaches_bupd_r (ptsToU64_demote (spF + 0x30#64) resultOkNeg2Word) (by sep_perm) ?_
      refine reaches_bupd_r (ptsTo_demote_eq (spF + 0x38#64)
        (computeMac F senderIk receiverIk macKey msgPrefix)
        (computeMac_length F senderIk receiverIk macKey msgPrefix)) (by sep_perm) ?_
      have hpa_after : physAvail - physNeed ≤ computeMacPhysAfter physAvail := by
        unfold computeMacPhysAfter; unfold verifyMacPhysNeed at hphys_ge; omega
      have hsa_after : slotsAvail - slotsNeed ≤ computeMacSlotsAfter slotsAvail := by
        unfold computeMacSlotsAfter; unfold verifyMacSlotsNeed at hslots_ge; omega
      apply mono_regs
      · apply mut_epilogue_ret hcode rb _ stackNeed hsp hstack_224 h224
        · rfl
        · rfl
        · rfl
        · rfl
        · exact hd_cm
      · have hpack_res := pack_result_bool m.Block rb.x8 true sretTail hsret48 hsretTail
        have hpack_opt := pack_optBoxSlice_none m.Block (rb.x0 + 0x58#64) dqSm optTail hopt16 hoptLen8
        have hpack_ser := pack_boxSlice m.Block (rb.x0 + 0x28#64) serBuf dqSm sm.serialized
          hser28 hserLt63 hserBufNe hserBufBnd
        simp only [hserNz, ↓reduceIte] at hpack_ser
        have hpack_sm := pack_signalMessage m.Block rb.x0 dqSm sm none smPad hsm120 hsmPad7
        refine Entails.trans (by
          change _ ⊢ _
          rw [show (18446744073709551614#64 : BitVec 64) = resultOkNeg2Word from rfl,
              show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
          sep_perm : _ ⊢
          (StackBelow spF (stackNeed - 224) ∗
            (ptsToUninit spF 16 ∗ ptsToUninit (spF + 16#64) 32 ∗
             ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
             ptsToUninit (spF + 0x40#64) 32 ∗ ptsToUninit (spF + 0x60#64) 48) ∗
            ptsTo (spF + 0x90#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo (spF + 0xa0#64) .full (leBytes64 rb.x25) ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
            ptsTo (spF + 0xb0#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
            ptsTo (spF + 0xc0#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
            ptsTo (spF + 0xd0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)) ∗
          ((ptsToU64 rb.x8 .full resultOkNeg2Word ∗ ptsTo (rb.x8 + 8#64) .full [1#8] ∗
            ptsTo (rb.x8 + 9#64) .full sretTail) ∗
           (RustVecU8Own m.Block rb.x0 dqSm sm.pqRatchet ∗
            RustBoxSliceOwn m.Block (rb.x0 + 0x18#64) dqSm sm.ciphertext ∗
            (ptsToU64 (rb.x0 + 0x28#64) dqSm serBuf ∗
              ptsToU64 (rb.x0 + 0x28#64 + 8#64) dqSm (BitVec.ofNat 64 sm.serialized.length) ∗
              ptsTo serBuf dqSm sm.serialized ∗
              if dqSm = .full then m.Block serBuf sm.serialized.length else emp) ∗
            PublicKeyAt (rb.x0 + 0x38#64) dqSm sm.senderRatchetKey ∗
            (ptsToU64 (rb.x0 + 0x58#64) dqSm 0#64 ∗ ptsTo (rb.x0 + 0x58#64 + 8#64) dqSm optTail) ∗
            ptsToU32 (rb.x0 + 0x68#64) dqSm sm.counter ∗
            ptsToU32 (rb.x0 + 0x6c#64) dqSm sm.previousCounter ∗
            ptsToU8 (rb.x0 + 0x70#64) dqSm sm.messageVersion ∗
            ptsTo (rb.x0 + 0x71#64) dqSm smPad) ∗
           addrOwn ∗ IdentityKeyAt rb.x3 dqSik senderIk ∗ IdentityKeyAt rb.x4 dqRik receiverIk ∗
           ptsTo rb.x5 dqMac (keyToBytes32 macKey) ∗
           m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))) ?_
        rw [join_uninit_90_cm spF]
        refine Entails.trans (sepConj_mono Entails.rfl
          (sepConj_mono hpack_res
            (sepConj_mono (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono hpack_ser (sepConj_mono Entails.rfl
                (sepConj_mono hpack_opt Entails.rfl))))) hpack_sm) Entails.rfl))) ?_
        refine Entails.trans (sepConj_mono Entails.rfl
          (pack_heap_exists m.Heap physAvail physNeed slotsAvail slotsNeed
            (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)
            _ _ _ _ _ _ hpa_after hsa_after)) (by sep_perm)
    | some msgAddrs =>
        -- Path B: `sm.addresses = some msgAddrs`
        have hne_none : sm.addresses ≠ none := by rw [hsmAddrs]; exact Option.some_ne_none _
        have haddr_unp := haddr (Or.inr hne_none) hne_none
        refine Reaches.mono_pre (by
          rw [show OptBoxSliceOwn m.Block (rb.x0 + 0x58#64) dqSm (some msgAddrs) =
              (∃ₛ buf : BitVec 64,
                ⌜(rb.x0 + 0x58#64).toNat + 16 ≤ 2 ^ 64 ∧ msgAddrs.length < 2 ^ 63 ∧
                  buf ≠ 0#64 ∧ buf.toNat + msgAddrs.length ≤ 2 ^ 64⌝ ∗
                ptsToU64 (rb.x0 + 0x58#64) dqSm buf ∗
                ptsToU64 ((rb.x0 + 0x58#64) + 8#64) dqSm (BitVec.ofNat 64 msgAddrs.length) ∗
                if msgAddrs.length = 0 then emp
                else ptsTo buf dqSm msgAddrs ∗
                  if dqSm = .full then m.Block buf msgAddrs.length else emp) from rfl]
          exact Entails.rfl) ?_
        sep_rw [haddr_unp]
        sym_open_inv as ⟨dqS, dqR, sName, rName, sDev, rDev, msgBuf,
          hserAddrsEq, hmsg16, hmsgLt63, hmsgBufNe, hmsgBufBnd⟩
        -- Demote `spF + 0x30` (16 B) and reassemble `ptsToUninit (spF + 0x30) 24 ∗ ptsToUninit (spF + 0x48) 24`
        refine reaches_bupd_frame (ptsToU64_demote (spF + 0x30#64) resultOkNeg2Word) (by sep_perm) ?_
        refine reaches_bupd_frame (ptsTo_demote_eq (spF + 0x38#64)
          (computeMac F senderIk receiverIk macKey msgPrefix)
          (computeMac_length F senderIk receiverIk macKey msgPrefix)) (by sep_perm) ?_
        have hsplit32 :
            ptsToUninit (spF + 0x40#64) 32 =
              (ptsToUninit (spF + 0x40#64) 8 ∗ ptsToUninit (spF + 0x48#64) 24) := by
          rw [ptsToUninit_add (addr := spF + 0x40#64) (m := 8) (n := 24) (by decide),
              show (spF + 0x40#64) + 8#64 = spF + 0x48#64 by bv_omega]
        have hjoin24 :
            (ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
              ptsToUninit (spF + 0x40#64) 8) = ptsToUninit (spF + 0x30#64) 24 := by
          rw [show spF + 0x38#64 = (spF + 0x30#64) + 8#64 by bv_omega,
              show spF + 0x40#64 = (spF + 0x30#64) + 16#64 by bv_omega,
              ← sepConj_assoc,
              ← ptsToUninit_add (addr := spF + 0x30#64) (m := 8) (n := 8) (by decide),
              ← ptsToUninit_add (addr := spF + 0x30#64) (m := 16) (n := 8) (by decide)]
        sep_rw [hsplit32, hjoin24]
        -- `0x6c..0x80`: `ldr x23, [smPtr + 0x58]` (`msgBuf ≠ 0`), `cbz` NOT taken → call `serialize_addresses`
        sym_steps
        sym_branch hcbz
        · exfalso; exact hmsgBufNe (by simpa using hcbz)
        · sym_steps
          have hsa_call := serialize_addresses_atom_of_code_ok m (spF + 0x30#64) rb.x1 rb.x2
            dqS dqR sName rName sDev rDev
            (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)
            hpl rt wire hcore hsaCode hrt hm
          rw [← hsa_addr] at hsa_call
          have hsa_stk : (serializeAddressesSpec m (spF + 0x30#64) rb.x1 rb.x2
              dqS dqR sName rName sDev rDev
              (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)).stackNeed ≤
              stackNeed - 224 := by
            dsimp only [serializeAddressesSpec]
            have h1 : verifyMacStackNeed m ≤ stackNeed := hstk_ge
            unfold verifyMacStackNeed at h1
            have hmax : Nat.max 1104 m.mallocStackNeed ≤
                Nat.max 4640 (Nat.max 1104 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed)) :=
              Nat.max_le.mpr
                ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
                 Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_left _ _))
                   (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
            omega
          have hsa_pa : mallocPhysCost 36 ≤ computeMacPhysAfter physAvail := by
            unfold computeMacPhysAfter; unfold verifyMacPhysNeed at hphys_ge; omega
          have hsa_sa : mallocSlotsCost 36 ≤ computeMacSlotsAfter slotsAvail := by
            unfold computeMacSlotsAfter; unfold verifyMacSlotsNeed at hslots_ge; omega
          have hspF30_24 : (spF + 0x30#64).toNat + 24 ≤ 2 ^ 64 := by omega
          sym_call hsa_call
          have hd_sa_step := d8to15_of_cs hcs
          have hd_sa := hd_sa_step.trans hd_cm
          clear hcs
          -- Restore `addrOwn` immediately via the wand!
          sep_rw [sepImp_mp (ProtocolAddressOwn m.Block rb.x1 dqS sName sDev ∗
            ProtocolAddressOwn m.Block rb.x2 dqR rName rDev) addrOwn]
          -- Case split on `serializeProtocolAddresses uuidTryParse sName sDev rName rDev`
          cases hserRes : serializeProtocolAddresses uuidTryParse sName sDev rName rDev with
          | none =>
            -- Subcase 2a: `serializedAddrs = none` → `x20 = -1#64` → log off → `Ok(false)` → epilogue!
            have heval : mutantVerifyMacEval F sm serializedAddrs senderIk receiverIk macKey = false := by
              simp [mutantVerifyMacEval, hsmAddrs, hserAddrsEq, hserRes, addressCheckPasses]
            rw [heval]
            dsimp only [SerializeAddressesPost]
            sym_open_inv as ⟨saTail, _, hsaTail16⟩
            rw [split_sret48 rb.x8]
            refine reaches_mat_uninit (rb.x8 + 9#64) 39 (by sep_cancel; exact Entails.rfl) fun sretTail hsretTail => ?_
            -- Duplicate `MaxLogOffCtx` from `ctx`
            have hctx_log : ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 :=
              Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono Entails.rfl hlog)
            sep_rw [hctx_log]
            -- `0x84..0x248`: `x20 = vecNoneNicheWord` → `b.eq 0x11c` → log off (`0 < 2`) → `Ok(false)` → `0x248`!
            sym_block to 0x248
            refine reaches_bupd_r (ptsToPair64_demote spF rb.x1 rb.x2) (by sep_perm) ?_
            refine reaches_bupd_r (ptsToU64_demote (spF + 0x30#64) vecNoneNicheWord) (by sep_perm) ?_
            refine reaches_bupd_r (ptsTo_demote_eq (spF + 0x38#64) saTail hsaTail16) (by sep_perm) ?_
            have hpa_after : physAvail - physNeed ≤ computeMacPhysAfter physAvail := by
              unfold computeMacPhysAfter; unfold verifyMacPhysNeed at hphys_ge; omega
            have hsa_after : slotsAvail - slotsNeed ≤ computeMacSlotsAfter slotsAvail := by
              unfold computeMacSlotsAfter; unfold verifyMacSlotsNeed at hslots_ge; omega
            apply mono_regs
            · apply mut_epilogue_ret hcode rb _ stackNeed hsp hstack_224 h224
              · rfl
              · rfl
              · rfl
              · rfl
              · exact hd_sa
            · have hpack_res := pack_result_bool m.Block rb.x8 false sretTail hsret48 hsretTail
              have hpack_opt := pack_optBoxSlice_some m.Block (rb.x0 + 0x58#64) msgBuf dqSm msgAddrs
                hmsg16 hmsgLt63 hmsgBufNe hmsgBufBnd
              have hpack_ser := pack_boxSlice m.Block (rb.x0 + 0x28#64) serBuf dqSm sm.serialized
                hser28 hserLt63 hserBufNe hserBufBnd
              simp only [hserNz, ↓reduceIte] at hpack_ser
              have hpack_sm := pack_signalMessage m.Block rb.x0 dqSm sm (some msgAddrs) smPad hsm120 hsmPad7
              refine Entails.trans (by
                rw [show (18446744073709551614#64 : BitVec 64) = resultOkNeg2Word from rfl]
                sep_cancel : _ ⊢
                (StackBelow spF (stackNeed - 224) ∗
                  (ptsToUninit spF 16 ∗ ptsToUninit (spF + 16#64) 32 ∗
                   ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 16 ∗
                   ptsToUninit (spF + 0x48#64) 24 ∗ ptsToUninit (spF + 0x60#64) 48) ∗
                  ptsTo (spF + 0x90#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
                  ptsTo (spF + 0xa0#64) .full (leBytes64 rb.x25) ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
                  ptsTo (spF + 0xb0#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
                  ptsTo (spF + 0xc0#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
                  ptsTo (spF + 0xd0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)) ∗
                ((ptsToU64 rb.x8 .full resultOkNeg2Word ∗ ptsTo (rb.x8 + 8#64) .full [0#8] ∗
                  ptsTo (rb.x8 + 9#64) .full sretTail) ∗
                 (RustVecU8Own m.Block rb.x0 dqSm sm.pqRatchet ∗
                  RustBoxSliceOwn m.Block (rb.x0 + 0x18#64) dqSm sm.ciphertext ∗
                  (ptsToU64 (rb.x0 + 0x28#64) dqSm serBuf ∗
                    ptsToU64 (rb.x0 + 0x28#64 + 8#64) dqSm (BitVec.ofNat 64 sm.serialized.length) ∗
                    ptsTo serBuf dqSm sm.serialized ∗
                    if dqSm = .full then m.Block serBuf sm.serialized.length else emp) ∗
                  PublicKeyAt (rb.x0 + 0x38#64) dqSm sm.senderRatchetKey ∗
                  (ptsToU64 (rb.x0 + 0x58#64) dqSm msgBuf ∗
                    ptsToU64 (rb.x0 + 0x58#64 + 8#64) dqSm (BitVec.ofNat 64 msgAddrs.length) ∗
                    if msgAddrs.length = 0 then emp else ptsTo msgBuf dqSm msgAddrs ∗
                      if dqSm = .full then m.Block msgBuf msgAddrs.length else emp) ∗
                  ptsToU32 (rb.x0 + 0x68#64) dqSm sm.counter ∗
                  ptsToU32 (rb.x0 + 0x6c#64) dqSm sm.previousCounter ∗
                  ptsToU8 (rb.x0 + 0x70#64) dqSm sm.messageVersion ∗
                  ptsTo (rb.x0 + 0x71#64) dqSm smPad) ∗
                 addrOwn ∗ IdentityKeyAt rb.x3 dqSik senderIk ∗ IdentityKeyAt rb.x4 dqRik receiverIk ∗
                 ptsTo rb.x5 dqMac (keyToBytes32 macKey) ∗
                 m.Heap (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail))) ?_
              rw [join_uninit_90_none spF]
              refine Entails.trans (sepConj_mono Entails.rfl
                (sepConj_mono hpack_res
                  (sepConj_mono (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                    (sepConj_mono hpack_ser (sepConj_mono Entails.rfl
                      (sepConj_mono hpack_opt Entails.rfl))))) hpack_sm) Entails.rfl))) ?_
              refine Entails.trans (sepConj_mono Entails.rfl
                (pack_heap_exists m.Heap physAvail physNeed slotsAvail slotsNeed
                  (computeMacPhysAfter physAvail) (computeMacSlotsAfter slotsAvail)
                  _ _ _ _ _ _ hpa_after hsa_after)) (by sep_perm)
          | some serAddrs =>
            -- Subcase 2b: `serializedAddrs = some serAddrs` (`serAddrs.length = 36`, `x20 = 36`)
            have heval : mutantVerifyMacEval F sm serializedAddrs senderIk receiverIk macKey =
                (msgAddrs == serAddrs) := by
              simp [mutantVerifyMacEval, hsmAddrs, hserAddrsEq, hserRes, addressCheckPasses]
            rw [heval]
            dsimp only [SerializeAddressesPost]
            sym_open_inv as ⟨saBuf, _, hsaLen36, hsaBufNe, hsaBufBnd⟩
            rw [split_sret48 rb.x8]
            refine reaches_mat_uninit (rb.x8 + 9#64) 39 (by sep_cancel; exact Entails.rfl) fun sretTail hsretTail => ?_
            have hpa_after : physAvail - physNeed ≤
                computeMacPhysAfter physAvail - mallocPhysCost 36 := by
              unfold computeMacPhysAfter; unfold verifyMacPhysNeed at hphys_ge; omega
            have hsa_after : slotsAvail - slotsNeed ≤
                computeMacSlotsAfter slotsAvail - mallocSlotsCost 36 := by
              unfold computeMacSlotsAfter; unfold verifyMacSlotsNeed at hslots_ge; omega
            have hdealloc := rust_dealloc_block_in_runtime_ctx m saBuf 36
              (computeMacPhysAfter physAvail - mallocPhysCost 36)
              (computeMacSlotsAfter slotsAvail - mallocSlotsCost 36) hpl.runtime hrt hm
            have hdealloc_stk : (freeBlockBudgetSpec m.Heap m.Block saBuf 36
                (computeMacPhysAfter physAvail - mallocPhysCost 36)
                (computeMacSlotsAfter slotsAvail - mallocSlotsCost 36) m.freeStackNeed).stackNeed ≤
                stackNeed - 224 := by
              dsimp only [freeBlockBudgetSpec]
              have h1 : verifyMacStackNeed m ≤ stackNeed := hstk_ge
              unfold verifyMacStackNeed at h1
              have hmax : m.freeStackNeed ≤
                  Nat.max 4640 (Nat.max 1104 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed)) :=
                Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
              omega
            -- Common tail helper at `+0x238` (free `saBuf` of size 36, then epilogue at `+0x248`)
            have htail_free :
                ∀ (resBool : Bool) (r : MachineRegs),
                  resBool = (msgAddrs == serAddrs) →
                  r.sp = spF → r.x21 = saBuf → r.x20 = 36#64 →
                  r.x26 = rb.x26 → r.x27 = rb.x27 → r.x28 = rb.x28 →
                  d8to15 r = d8to15 rb →
                  Reaches onExit (pl.atomAddr mutVerifyMacAtom.id + 0x238#64)
                    (ctx ∗ regsOwn r ∗ StackBelow spF (stackNeed - 224) ∗
                      ptsTo spF .full (leBytes64 rb.x1 ++ leBytes64 rb.x2) ∗
                      ptsToUninit (spF + 16#64) 32 ∗
                      ptsToU64 (spF + 0x30#64) .full 36#64 ∗
                      ptsToU64 (spF + 0x38#64) .full saBuf ∗
                      ptsToU64 (spF + 0x40#64) .full 36#64 ∗
                      ptsToUninit (spF + 0x48#64) 24 ∗ ptsToUninit (spF + 0x60#64) 48 ∗
                      ptsTo (spF + 0x90#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
                      ptsTo (spF + 0xa0#64) .full (leBytes64 rb.x25) ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
                      ptsTo (spF + 0xb0#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
                      ptsTo (spF + 0xc0#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
                      ptsTo (spF + 0xd0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
                      ptsTo saBuf .full serAddrs ∗ m.Block saBuf 36 ∗
                      ptsToU64 rb.x8 .full resultOkNeg2Word ∗
                      ptsTo (rb.x8 + 8#64) .full [if resBool then 1#8 else 0#8] ∗
                      ptsTo (rb.x8 + 9#64) .full sretTail ∗
                      SignalMessageOwn m.Block rb.x0 dqSm sm (some msgAddrs) ∗
                      addrOwn ∗ IdentityKeyAt rb.x3 dqSik senderIk ∗ IdentityKeyAt rb.x4 dqRik receiverIk ∗
                      ptsTo rb.x5 dqMac (keyToBytes32 macKey) ∗
                      m.Heap (computeMacPhysAfter physAvail - mallocPhysCost 36)
                        (computeMacSlotsAfter slotsAvail - mallocSlotsCost 36))
                    (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rbOut : MachineRegs,
                      ⌜CalleeSavedPreserved rb rbOut⌝ ∗ regsOwn rbOut ∗ StackBelow rb.sp stackNeed ∗
                      (∃ₛ pa sa : Nat,
                        ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
                        ResultNeg2AnyErrOwn m.Block 1
                          (fun p d (b : Bool) => ptsToU8 p d (if b then 1#8 else 0#8))
                          rb.x8 .full (if (msgAddrs == serAddrs) then some true else some false) ∗
                        SignalMessageOwn m.Block rb.x0 dqSm sm (some msgAddrs) ∗
                        addrOwn ∗ IdentityKeyAt rb.x3 dqSik senderIk ∗ IdentityKeyAt rb.x4 dqRik receiverIk ∗
                        ptsTo rb.x5 dqMac (keyToBytes32 macKey) ∗ m.Heap pa sa)) := by
              intro resBool r hresEq hrsp hr21 hr20 hr26 hr27 hr28 hrd
              subst hresEq
              have hreq : r = { r with sp := spF, x21 := saBuf, x20 := 36#64, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28 } := by
                cases r; simp only [MachineRegs.mk.injEq, true_and, and_true]
                exact ⟨hr20, hr21, hr26, hr27, hr28, hrsp⟩
              refine Reaches.mono_pre (by rw [hreq]; exact Entails.rfl) ?_
              refine reaches_bupd_r (ptsTo_demote_eq saBuf serAddrs hsaLen36) (by sep_perm) ?_
              have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; omega
              sym_steps
              sym_call hdealloc
              have hd_de_step := d8to15_of_cs hcs
              have hd_de := hd_de_step.trans hrd
              clear hcs
              refine reaches_bupd_r (ptsToPair64_demote spF rb.x1 rb.x2) (by sep_perm) ?_
              refine reaches_bupd_r (ptsToU64_demote (spF + 0x30#64) 36#64) (by sep_perm) ?_
              refine reaches_bupd_r (ptsToU64_demote (spF + 0x38#64) saBuf) (by sep_perm) ?_
              refine reaches_bupd_r (ptsToU64_demote (spF + 0x40#64) 36#64) (by sep_perm) ?_
              have hpa_after2 : physAvail - physNeed ≤
                  computeMacPhysAfter physAvail - mallocPhysCost 36 +
                    VerifiedLibraries.Mallocng.Pure.freePhysRefund 36 := by omega
              apply mono_regs
              · apply mut_epilogue_ret hcode rb _ stackNeed hsp hstack_224 h224
                · rfl
                · rfl
                · rfl
                · rfl
                · exact hd_de
              · have hpack_res := pack_result_bool m.Block rb.x8 (msgAddrs == serAddrs) sretTail hsret48 hsretTail
                refine Entails.trans (by sep_perm : _ ⊢
                  (StackBelow spF (stackNeed - 224) ∗
                    (ptsToUninit spF 16 ∗ ptsToUninit (spF + 16#64) 32 ∗
                     ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
                     ptsToUninit (spF + 0x40#64) 8 ∗ ptsToUninit (spF + 0x48#64) 24 ∗
                     ptsToUninit (spF + 0x60#64) 48) ∗
                    ptsTo (spF + 0x90#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
                    ptsTo (spF + 0xa0#64) .full (leBytes64 rb.x25) ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
                    ptsTo (spF + 0xb0#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
                    ptsTo (spF + 0xc0#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
                    ptsTo (spF + 0xd0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)) ∗
                  ((ptsToU64 rb.x8 .full resultOkNeg2Word ∗
                    ptsTo (rb.x8 + 8#64) .full [if (msgAddrs == serAddrs) then 1#8 else 0#8] ∗
                    ptsTo (rb.x8 + 9#64) .full sretTail) ∗
                   SignalMessageOwn m.Block rb.x0 dqSm sm (some msgAddrs) ∗
                   addrOwn ∗ IdentityKeyAt rb.x3 dqSik senderIk ∗ IdentityKeyAt rb.x4 dqRik receiverIk ∗
                   ptsTo rb.x5 dqMac (keyToBytes32 macKey) ∗
                   m.Heap (computeMacPhysAfter physAvail - mallocPhysCost 36 +
                       VerifiedLibraries.Mallocng.Pure.freePhysRefund 36)
                     (computeMacSlotsAfter slotsAvail - mallocSlotsCost 36))) ?_
                rw [join_uninit_90_some spF]
                refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hpack_res Entails.rfl)) ?_
                refine Entails.trans (sepConj_mono Entails.rfl
                  (pack_heap_exists m.Heap physAvail physNeed slotsAvail slotsNeed
                    (computeMacPhysAfter physAvail - mallocPhysCost 36 +
                      VerifiedLibraries.Mallocng.Pure.freePhysRefund 36)
                    (computeMacSlotsAfter slotsAvail - mallocSlotsCost 36)
                    _ _ _ _ _ _ hpa_after2 hsa_after)) (by sep_perm)
            -- Helper for the `Ok(false)` + log-off branch at `+0x1c8`
            have hfail_1c8 :
                ∀ (r : MachineRegs),
                  (msgAddrs == serAddrs) = false →
                  r.sp = spF → r.x19 = rb.x8 → r.x21 = saBuf → r.x20 = 36#64 →
                  r.x26 = rb.x26 → r.x27 = rb.x27 → r.x28 = rb.x28 →
                  d8to15 r = d8to15 rb →
                  Reaches onExit (pl.atomAddr mutVerifyMacAtom.id + 0x1c8#64)
                    (ctx ∗ regsOwn r ∗ StackBelow spF (stackNeed - 224) ∗
                      ptsTo spF .full (leBytes64 rb.x1 ++ leBytes64 rb.x2) ∗
                      ptsToUninit (spF + 16#64) 32 ∗
                      ptsToU64 (spF + 0x30#64) .full 36#64 ∗
                      ptsToU64 (spF + 0x38#64) .full saBuf ∗
                      ptsToU64 (spF + 0x40#64) .full 36#64 ∗
                      ptsToUninit (spF + 0x48#64) 24 ∗ ptsToUninit (spF + 0x60#64) 48 ∗
                      ptsTo (spF + 0x90#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
                      ptsTo (spF + 0xa0#64) .full (leBytes64 rb.x25) ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
                      ptsTo (spF + 0xb0#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
                      ptsTo (spF + 0xc0#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
                      ptsTo (spF + 0xd0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
                      ptsTo saBuf .full serAddrs ∗ m.Block saBuf 36 ∗
                      ptsToUninit rb.x8 8 ∗ ptsToUninit (rb.x8 + 8#64) 1 ∗
                      ptsTo (rb.x8 + 9#64) .full sretTail ∗
                      SignalMessageOwn m.Block rb.x0 dqSm sm (some msgAddrs) ∗
                      addrOwn ∗ IdentityKeyAt rb.x3 dqSik senderIk ∗ IdentityKeyAt rb.x4 dqRik receiverIk ∗
                      ptsTo rb.x5 dqMac (keyToBytes32 macKey) ∗
                      m.Heap (computeMacPhysAfter physAvail - mallocPhysCost 36)
                        (computeMacSlotsAfter slotsAvail - mallocSlotsCost 36))
                    (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rbOut : MachineRegs,
                      ⌜CalleeSavedPreserved rb rbOut⌝ ∗ regsOwn rbOut ∗ StackBelow rb.sp stackNeed ∗
                      (∃ₛ pa sa : Nat,
                        ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
                        ResultNeg2AnyErrOwn m.Block 1
                          (fun p d (b : Bool) => ptsToU8 p d (if b then 1#8 else 0#8))
                          rb.x8 .full (if (msgAddrs == serAddrs) then some true else some false) ∗
                        SignalMessageOwn m.Block rb.x0 dqSm sm (some msgAddrs) ∗
                        addrOwn ∗ IdentityKeyAt rb.x3 dqSik senderIk ∗ IdentityKeyAt rb.x4 dqRik receiverIk ∗
                        ptsTo rb.x5 dqMac (keyToBytes32 macKey) ∗ m.Heap pa sa)) := by
              intro r hfalse hrsp hr19 hr21 hr20 hr26 hr27 hr28 hrd
              have hreq : r = { r with sp := spF, x19 := rb.x8, x21 := saBuf, x20 := 36#64, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28 } := by
                cases r; simp only [MachineRegs.mk.injEq, true_and, and_true]
                exact ⟨hr19, hr20, hr21, hr26, hr27, hr28, hrsp⟩
              refine Reaches.mono_pre (by rw [hreq]; exact Entails.rfl) ?_
              have hctx_log : ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 :=
                Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono Entails.rfl hlog)
              sep_rw [hctx_log]
              sym_block to 0x238
              apply mono_regs
              · exact htail_free false _ hfalse.symm rfl rfl rfl rfl rfl rfl hrd
              · rw [show (18446744073709551614#64 : BitVec 64) = resultOkNeg2Word from rfl]
                sep_cancel
            -- Execute `0x84..0x9c`: `ldr x20, [spF+0x30]` (`36 ≠ -1`, auto-resolved!), `ldr x8, [smPtr+0x60]`, `ldp x21, x24, [spF+0x38]`, `cmp x24, x8; b.ne 0x1b4`
            rw [show (spF + 0x30#64) + 8#64 = spF + 0x38#64 by bv_omega,
                show (spF + 0x30#64) + 16#64 = spF + 0x40#64 by bv_omega]
            have hmerge_sa :
                (ptsToU64 (spF + 0x38#64) .full saBuf ∗ ptsToU64 (spF + 0x40#64) .full 36#64) =
                  ptsTo (spF + 0x38#64) .full (leBytes64 saBuf ++ leBytes64 36#64) := by
              unfold ptsToU64
              rw [ptsTo_append (by simp), show (spF + 0x38#64) + BitVec.ofNat 64 (leBytes64 saBuf).length = spF + 0x40#64 by simp [BitVec.add_assoc]]
            sep_rw [hmerge_sa]
            sym_steps
            sep_rw [← hmerge_sa]
            try rw [read_pair64_lo saBuf 36#64, read_pair64_hi saBuf 36#64]
            have hcap_bb : 16 ≤ stackNeed - 224 := by
              have : verifyMacStackNeed m ≤ stackNeed := hstk_ge
              unfold verifyMacStackNeed at this; omega
            sym_branch hlen_ne
            · -- Subcase 2b-i: `msgAddrs.length ≠ 36` → jump to `0x1b4` → `black_box(0)` → `0x1c8`!
              have hlen_neq : msgAddrs.length ≠ 36 := by
                intro hEq; rw [hEq] at hlen_ne; simp at hlen_ne
              have hfalse : (msgAddrs == serAddrs) = false := by
                rw [beq_eq_false_iff_ne]
                intro hEq; rw [hEq, hsaLen36] at hlen_neq; exact hlen_neq rfl
              have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; omega
              sym_steps
              sym_call hbb
              sym_open_inv as ⟨hbb0⟩
              have hd_bb0_step := d8to15_of_cs hcs
              have hd_bb0 := hd_bb0_step.trans hd_sa
              clear hcs
              sym_steps
              sym_branch hne0
              · exfalso; rw [hbb0] at hne0; simp at hne0
              · have hpack_opt := pack_optBoxSlice_some m.Block (rb.x0 + 0x58#64) msgBuf dqSm msgAddrs
                  hmsg16 hmsgLt63 hmsgBufNe hmsgBufBnd
                have hpack_ser := pack_boxSlice m.Block (rb.x0 + 0x28#64) serBuf dqSm sm.serialized
                  hser28 hserLt63 hserBufNe hserBufBnd
                simp only [hserNz, ↓reduceIte] at hpack_ser
                have hpack_sm := pack_signalMessage m.Block rb.x0 dqSm sm (some msgAddrs) smPad hsm120 hsmPad7
                apply mono_regs
                · exact hfail_1c8 _ hfalse rfl rfl rfl rfl rfl rfl rfl hd_bb0
                · refine Entails.trans (by
                    sep_cancel; exact Entails.rfl : _ ⊢ _ ∗
                    (RustVecU8Own m.Block rb.x0 dqSm sm.pqRatchet ∗
                      RustBoxSliceOwn m.Block (rb.x0 + 0x18#64) dqSm sm.ciphertext ∗
                      (ptsToU64 (rb.x0 + 0x28#64) dqSm serBuf ∗
                        ptsToU64 (rb.x0 + 0x28#64 + 8#64) dqSm (BitVec.ofNat 64 sm.serialized.length) ∗
                        ptsTo serBuf dqSm sm.serialized ∗
                        if dqSm = .full then m.Block serBuf sm.serialized.length else emp) ∗
                      PublicKeyAt (rb.x0 + 0x38#64) dqSm sm.senderRatchetKey ∗
                      (ptsToU64 (rb.x0 + 0x58#64) dqSm msgBuf ∗
                        ptsToU64 (rb.x0 + 0x58#64 + 8#64) dqSm (BitVec.ofNat 64 msgAddrs.length) ∗
                        if msgAddrs.length = 0 then emp else ptsTo msgBuf dqSm msgAddrs ∗
                          if dqSm = .full then m.Block msgBuf msgAddrs.length else emp) ∗
                      ptsToU32 (rb.x0 + 0x68#64) dqSm sm.counter ∗
                      ptsToU32 (rb.x0 + 0x6c#64) dqSm sm.previousCounter ∗
                      ptsToU8 (rb.x0 + 0x70#64) dqSm sm.messageVersion ∗
                      ptsTo (rb.x0 + 0x71#64) dqSm smPad)) ?_
                  refine Entails.trans (sepConj_mono Entails.rfl
                    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                      (sepConj_mono hpack_ser (sepConj_mono Entails.rfl
                        (sepConj_mono hpack_opt Entails.rfl))))) hpack_sm)) ?_
                  sep_perm
            · -- Subcase 2b-ii: `msgAddrs.length = 36` → run constant-time loop `0xac..0xc8`!
              have hlen_eq : msgAddrs.length = 36 := by
                have hbv : BitVec.ofNat 64 msgAddrs.length = 36#64 := by
                  simp only [bne_eq_false_iff_eq] at hlen_ne; exact hlen_ne.symm
                have ht := congrArg BitVec.toNat hbv
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
                exact ht
              have hmsgNz : msgAddrs.length ≠ 0 := by omega
              simp only [hmsgNz, ↓reduceIte]
              have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; omega
              sym_block to 0xac
              refine mono_regs
                (mut_ct_eq_loop hcode hbb vbc dqSm (stackNeed - 224) hcap_bb
                  serAddrs msgAddrs saBuf msgBuf true _ _ _
                  (by intro h; rw [h] at hsaLen36; simp at hsaLen36)
                  (by omega) (by omega) hspF_al rfl rfl
                  (by rw [hsaLen36]) rfl ?_)
                (by sep_perm)
              intro r' hrsp' hr19' hr20' hr21' hr22' hr26' hr27' hr28' hr29' hrd'
              have hd_loop : d8to15 r' = d8to15 rb := hrd'.trans hd_sa
              simp only [Bool.true_and, list_beq_symm serAddrs msgAddrs] at hr22'
              have hr'_eq : r' = { r' with sp := spF, x19 := rb.x8, x20 := 36#64, x21 := saBuf, x22 := (if (msgAddrs == serAddrs) then 1#64 else 0#64), x26 := rb.x26, x27 := rb.x27, x28 := rb.x28 } := by
                cases r'; simp only [MachineRegs.mk.injEq, true_and, and_true]
                exact ⟨hr19', hr20', hr21', hr22', hr26', hr27', hr28', hrsp'⟩
              refine Reaches.mono_pre (by rw [hr'_eq]; exact Entails.rfl) ?_
              sym_steps
              sym_call hbb
              sym_open_inv as ⟨hbb_fin⟩
              have hd_fin_step := d8to15_of_cs hcs
              have hd_fin := hd_fin_step.trans hd_loop
              clear hcs
              sym_steps
              -- Repack `SignalMessageOwn` before branching on `msgAddrs == serAddrs`
              have hpack_opt := pack_optBoxSlice_some m.Block (rb.x0 + 0x58#64) msgBuf dqSm msgAddrs
                hmsg16 hmsgLt63 hmsgBufNe hmsgBufBnd
              simp only [hmsgNz, ↓reduceIte] at hpack_opt
              have hpack_ser := pack_boxSlice m.Block (rb.x0 + 0x28#64) serBuf dqSm sm.serialized
                hser28 hserLt63 hserBufNe hserBufBnd
              simp only [hserNz, ↓reduceIte] at hpack_ser
              have hpack_sm := pack_signalMessage m.Block rb.x0 dqSm sm (some msgAddrs) smPad hsm120 hsmPad7
              sym_branch hfin_eq
              · -- `b.eq 0x1c8` TAKEN → `(msgAddrs == serAddrs) = false`!
                have hfalse : (msgAddrs == serAddrs) = false := by
                  rw [hbb_fin] at hfin_eq
                  cases hcmpeq : (msgAddrs == serAddrs)
                  · rfl
                  · rw [hcmpeq] at hfin_eq; simp at hfin_eq
                apply mono_regs
                · exact hfail_1c8 _ hfalse rfl rfl rfl rfl rfl rfl rfl hd_fin
                · refine Entails.trans (by
                    sep_cancel; exact Entails.rfl : _ ⊢ _ ∗
                    (RustVecU8Own m.Block rb.x0 dqSm sm.pqRatchet ∗
                      RustBoxSliceOwn m.Block (rb.x0 + 0x18#64) dqSm sm.ciphertext ∗
                      (ptsToU64 (rb.x0 + 0x28#64) dqSm serBuf ∗
                        ptsToU64 (rb.x0 + 0x28#64 + 8#64) dqSm (BitVec.ofNat 64 sm.serialized.length) ∗
                        ptsTo serBuf dqSm sm.serialized ∗
                        if dqSm = .full then m.Block serBuf sm.serialized.length else emp) ∗
                      PublicKeyAt (rb.x0 + 0x38#64) dqSm sm.senderRatchetKey ∗
                      (ptsToU64 (rb.x0 + 0x58#64) dqSm msgBuf ∗
                        ptsToU64 (rb.x0 + 0x58#64 + 8#64) dqSm (BitVec.ofNat 64 msgAddrs.length) ∗
                        ptsTo msgBuf dqSm msgAddrs ∗
                        if dqSm = .full then m.Block msgBuf msgAddrs.length else emp) ∗
                      ptsToU32 (rb.x0 + 0x68#64) dqSm sm.counter ∗
                      ptsToU32 (rb.x0 + 0x6c#64) dqSm sm.previousCounter ∗
                      ptsToU8 (rb.x0 + 0x70#64) dqSm sm.messageVersion ∗
                      ptsTo (rb.x0 + 0x71#64) dqSm smPad)) ?_
                  refine Entails.trans (sepConj_mono Entails.rfl
                    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                      (sepConj_mono hpack_ser (sepConj_mono Entails.rfl
                        (sepConj_mono hpack_opt Entails.rfl))))) hpack_sm)) ?_
                  sep_perm
              · -- `b.eq 0x1c8` NOT taken → `(msgAddrs == serAddrs) = true` → write `Ok(true)` → `cbnz x20, 0x238`!
                have htrue : (msgAddrs == serAddrs) = true := by
                  rw [hbb_fin] at hfin_eq
                  cases hcmpeq : (msgAddrs == serAddrs)
                  · rw [hcmpeq] at hfin_eq; simp at hfin_eq
                  · rfl
                sym_block to 0x238
                apply mono_regs
                · exact htail_free true _ htrue.symm rfl rfl rfl rfl rfl rfl hd_fin
                · refine Entails.trans (by
                    rw [show (18446744073709551614#64 : BitVec 64) = resultOkNeg2Word from rfl,
                        show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 from rfl]
                    sep_cancel; exact Entails.rfl : _ ⊢ _ ∗
                    (RustVecU8Own m.Block rb.x0 dqSm sm.pqRatchet ∗
                      RustBoxSliceOwn m.Block (rb.x0 + 0x18#64) dqSm sm.ciphertext ∗
                      (ptsToU64 (rb.x0 + 0x28#64) dqSm serBuf ∗
                        ptsToU64 (rb.x0 + 0x28#64 + 8#64) dqSm (BitVec.ofNat 64 sm.serialized.length) ∗
                        ptsTo serBuf dqSm sm.serialized ∗
                        if dqSm = .full then m.Block serBuf sm.serialized.length else emp) ∗
                      PublicKeyAt (rb.x0 + 0x38#64) dqSm sm.senderRatchetKey ∗
                      (ptsToU64 (rb.x0 + 0x58#64) dqSm msgBuf ∗
                        ptsToU64 (rb.x0 + 0x58#64 + 8#64) dqSm (BitVec.ofNat 64 msgAddrs.length) ∗
                        ptsTo msgBuf dqSm msgAddrs ∗
                        if dqSm = .full then m.Block msgBuf msgAddrs.length else emp) ∗
                      ptsToU32 (rb.x0 + 0x68#64) dqSm sm.counter ∗
                      ptsToU32 (rb.x0 + 0x6c#64) dqSm sm.previousCounter ∗
                      ptsToU8 (rb.x0 + 0x70#64) dqSm sm.messageVersion ∗
                      ptsTo (rb.x0 + 0x71#64) dqSm smPad)) ?_
                  refine Entails.trans (sepConj_mono Entails.rfl
                    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                      (sepConj_mono hpack_ser (sepConj_mono Entails.rfl
                        (sepConj_mono hpack_opt Entails.rfl))))) hpack_sm)) ?_
                  sep_perm

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipVerifyMac
