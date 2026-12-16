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
public import GeneratedLean.ProtocolAtoms
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg1
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d
public import LibsignalBinary.Proofs.Protocol.CoreCurve
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
public import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# Shared VDec Helpers for `SignalMessage::new` Mutants (`SignalMsgNewCommon`)

Factors shared pure arithmetic, budget, protobuf wire-header, memory-split,
ABI-bridge, `SignalMessageResultOwn` packing, and tail-call deallocation lemmas
used across `WrongSenderNew`, `WrongReceiverNew`, and `SignalMsgNewMutant`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails MachineRegs SepPersistent
  SepProp emp ptsTo ptsToU128 ptsToU16 ptsToU32 ptsToU64 ptsToU8 ptsToUninit
  ptsToUninit_add ptsTo_append ptsTo_uninit_of_full pure_sepConj_elim_left
  pure_sepConj_intro_left sepConj_mono_left sepConj_mono_right sepExists
  sepExists_intro
)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  IdentityKey PublicKey SignalMessage serializeContent versionByte
)
open CryptoVerification.LibsignalProtoCodec (
  encodeBytesField encodeUint32Field protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open CryptoVerification.LibsignalTripleRatchetRepr (addrBytes kindByte)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt OptBoxSliceOwn PublicKeyAt RustBoxSliceOwn RustVecU8Own
  SignalMessageOwn SignalMessageResultOwn vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn bytesMergeStepPhys
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  OptU32WordAt OptWireVecSlotAt ProtoWireSignalMessageAt
  ProtoWireSignalMessageHdr WireVecSlot optBytesFieldLen optU32FieldLen
  protoWireSignalMessageEncodedLen varintLen varintLen_bounds
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  bytesMergeStepPhys_mono mallocPhysCost_le_stepPhys mallocSlotsCost_le_32
  protoWireSignalMessageEncodedLen_eq signalMessageNewPhysNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)
open BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant (
  signalMessageNewCallSpecOf
)
open VDec.IR (AllocaId CalleeEnv IRCallSpec IRFn IRReaches Val)
open VDec.Lift (
  FnAbiBridgeStack FnBlockInHint FnHints FnMachCFG abiCallSpec abiRetRegs
  allBlockIn64_withMaxCalleeStack allocaBaseOf
  checkFnDecompiled_withMaxCalleeStack checkFnMachAtom_mono_got
  checkFnMachAtom_noGot fnAbiBridgeStack_of_fixed gotSlotsOk_of_noGot
  liftFnAtom_reaches_core_stack_sp stackArgsOwn
)

/-! ## 1. Unified Budget, Length, & BitVec Arithmetic Lemmas -/

def smNewPaB (pa addrPhys : Nat) : Nat :=
  pa - addrPhys - mallocPhysCost 33

def smNewSaB (sa addrSlots : Nat) : Nat :=
  sa - addrSlots - mallocSlotsCost 33

def smNewPaC (c pa addrPhys : Nat) : Nat :=
  if c = 0 then smNewPaB pa addrPhys else smNewPaB pa addrPhys - mallocPhysCost c

def smNewSaC (c sa addrSlots : Nat) : Nat :=
  if c = 0 then smNewSaB sa addrSlots else smNewSaB sa addrSlots - mallocSlotsCost c

def smNewPaD (c p pa addrPhys : Nat) : Nat :=
  if p = 0 then smNewPaC c pa addrPhys else smNewPaC c pa addrPhys - mallocPhysCost p

def smNewSaD (c p sa addrSlots : Nat) : Nat :=
  if p = 0 then smNewSaC c sa addrSlots else smNewSaC c sa addrSlots - mallocSlotsCost p

/-- Bundled heap/slot budget inequalities for `SignalMessage::new`.
Kept as a `structure` so `omega` does not ingest 18 `Nat.sub` inequalities on unrelated goals. -/
structure SmNewBudgets (ctLen pqLen cap physAvail slotsAvail addrPhys addrSlots : Nat) : Prop where
  paAddr : addrPhys ≤ physAvail
  saAddr : addrSlots ≤ slotsAvail
  pa33 : mallocPhysCost 33 ≤ physAvail - addrPhys
  sa33 : mallocSlotsCost 33 ≤ slotsAvail - addrSlots
  paCt : mallocPhysCost ctLen ≤ smNewPaB physAvail addrPhys
  saCt : mallocSlotsCost ctLen ≤ smNewSaB slotsAvail addrSlots
  paPq : mallocPhysCost pqLen ≤ smNewPaC ctLen physAvail addrPhys
  saPq : mallocSlotsCost pqLen ≤ smNewSaC ctLen slotsAvail addrSlots
  paCap : mallocPhysCost cap ≤ smNewPaD ctLen pqLen physAvail addrPhys
  saCap : mallocSlotsCost cap ≤ smNewSaD ctLen pqLen slotsAvail addrSlots
  paMac : 2 * mallocPhysCost 33 + mallocPhysCost ctLen + mallocPhysCost pqLen ≤
    smNewPaD ctLen pqLen physAvail addrPhys - mallocPhysCost cap
  saMac : 2 * mallocSlotsCost 33 + mallocSlotsCost ctLen + mallocSlotsCost pqLen ≤
    smNewSaD ctLen pqLen slotsAvail addrSlots - mallocSlotsCost cap
  paOutCt : mallocPhysCost ctLen ≤
    computeMacPhysAfter (smNewPaD ctLen pqLen physAvail addrPhys - mallocPhysCost cap)
  saOutCt : mallocSlotsCost ctLen ≤
    computeMacSlotsAfter (smNewSaD ctLen pqLen slotsAvail addrSlots - mallocSlotsCost cap)
  paOutPq : mallocPhysCost pqLen ≤
    computeMacPhysAfter (smNewPaD ctLen pqLen physAvail addrPhys - mallocPhysCost cap) -
      mallocPhysCost ctLen
  saOutPq : mallocSlotsCost pqLen ≤
    computeMacSlotsAfter (smNewSaD ctLen pqLen slotsAvail addrSlots - mallocSlotsCost cap) -
      mallocSlotsCost ctLen
  paFin : physAvail - signalMessageNewPhysNeed ctLen pqLen ≤
    computeMacPhysAfter (smNewPaD ctLen pqLen physAvail addrPhys - mallocPhysCost cap) -
      mallocPhysCost ctLen - mallocPhysCost pqLen
  saFin : slotsAvail - smNewSlotsNeed ≤
    computeMacSlotsAfter (smNewSaD ctLen pqLen slotsAvail addrSlots - mallocSlotsCost cap) -
      mallocSlotsCost ctLen - mallocSlotsCost pqLen

theorem smNew_budgets_ok (ctLen pqLen cap physAvail slotsAvail addrPhys addrSlots : Nat)
    (hap : addrPhys ≤ 1081344) (has : addrSlots ≤ 32)
    (hcap_le : cap ≤ ctLen + pqLen + 256)
    (hphys : signalMessageNewPhysNeed ctLen pqLen ≤ physAvail)
    (hslots : smNewSlotsNeed ≤ slotsAvail) :
    SmNewBudgets ctLen pqLen cap physAvail slotsAvail addrPhys addrSlots := by
  have hp33 : mallocPhysCost 33 ≤ 1081344 := by decide
  have hs33 : mallocSlotsCost 33 ≤ 32 := mallocSlotsCost_le_32 33
  have hpc := mallocPhysCost_le_stepPhys ctLen
  have hpp := mallocPhysCost_le_stepPhys pqLen
  have hpcap : mallocPhysCost cap ≤ bytesMergeStepPhys (ctLen + pqLen + 256) :=
    Nat.le_trans (mallocPhysCost_le_stepPhys cap) (bytesMergeStepPhys_mono hcap_le)
  have hsc := mallocSlotsCost_le_32 ctLen
  have hsp := mallocSlotsCost_le_32 pqLen
  have hscap := mallocSlotsCost_le_32 cap
  have hall :
      let paEnc := smNewPaD ctLen pqLen physAvail addrPhys - mallocPhysCost cap
      let saEnc := smNewSaD ctLen pqLen slotsAvail addrSlots - mallocSlotsCost cap
      addrPhys ≤ physAvail ∧ addrSlots ≤ slotsAvail ∧
      mallocPhysCost 33 ≤ physAvail - addrPhys ∧ mallocSlotsCost 33 ≤ slotsAvail - addrSlots ∧
      mallocPhysCost ctLen ≤ smNewPaB physAvail addrPhys ∧
        mallocSlotsCost ctLen ≤ smNewSaB slotsAvail addrSlots ∧
      mallocPhysCost pqLen ≤ smNewPaC ctLen physAvail addrPhys ∧
        mallocSlotsCost pqLen ≤ smNewSaC ctLen slotsAvail addrSlots ∧
      mallocPhysCost cap ≤ smNewPaD ctLen pqLen physAvail addrPhys ∧
        mallocSlotsCost cap ≤ smNewSaD ctLen pqLen slotsAvail addrSlots ∧
      2 * mallocPhysCost 33 + mallocPhysCost ctLen + mallocPhysCost pqLen ≤ paEnc ∧
      2 * mallocSlotsCost 33 + mallocSlotsCost ctLen + mallocSlotsCost pqLen ≤ saEnc ∧
      mallocPhysCost ctLen ≤ computeMacPhysAfter paEnc ∧
        mallocSlotsCost ctLen ≤ computeMacSlotsAfter saEnc ∧
      mallocPhysCost pqLen ≤ computeMacPhysAfter paEnc - mallocPhysCost ctLen ∧
        mallocSlotsCost pqLen ≤ computeMacSlotsAfter saEnc - mallocSlotsCost ctLen ∧
      physAvail - signalMessageNewPhysNeed ctLen pqLen ≤
        computeMacPhysAfter paEnc - mallocPhysCost ctLen - mallocPhysCost pqLen ∧
      slotsAvail - smNewSlotsNeed ≤
        computeMacSlotsAfter saEnc - mallocSlotsCost ctLen - mallocSlotsCost pqLen := by
    dsimp only [smNewPaD, smNewSaD, smNewPaC, smNewSaC, smNewPaB, smNewSaB]
    unfold signalMessageNewPhysNeed at hphys ⊢
    unfold smNewSlotsNeed at hslots ⊢
    unfold computeMacPhysAfter computeMacSlotsAfter
    generalize (1081344 : Nat) = K at hphys hap hp33 ⊢
    generalize mallocPhysCost 33 = m33 at hp33 ⊢
    generalize mallocSlotsCost 33 = s33 at hs33 ⊢
    generalize mallocPhysCost ctLen = mc at hpc ⊢
    generalize mallocPhysCost pqLen = mp at hpp ⊢
    generalize mallocPhysCost cap = mcap at hpcap ⊢
    generalize bytesMergeStepPhys ctLen = bc at hphys hpc ⊢
    generalize bytesMergeStepPhys pqLen = bp at hphys hpp ⊢
    generalize bytesMergeStepPhys (ctLen + pqLen + 256) = bcap at hphys hpcap ⊢
    generalize mallocSlotsCost ctLen = sc at hsc ⊢
    generalize mallocSlotsCost pqLen = sp at hsp ⊢
    generalize mallocSlotsCost cap = scap at hscap ⊢
    by_cases hc0 : ctLen = 0 <;> by_cases hp0 : pqLen = 0 <;>
      simp only [hc0, hp0, ↓reduceIte] <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega, by omega, by omega⟩
  exact ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.1,
    hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.1,
    hall.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.1,
    hall.2.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.2.1,
    hall.2.2.2.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem smNew_mallocPhys18_le : mallocPhysCost 18 ≤ 1081344 := by decide
theorem smNew_mallocPhys36_le : mallocPhysCost 36 ≤ 1081344 := by decide
theorem smNew_encVar33_len : (encodeVarint 33#64).length = 1 := by decide
theorem smNew_encVar18_len : (encodeVarint 18#64).length = 1 := by decide
theorem smNew_pkSer_len (pk : PublicKey) : pk.serialize.length = 33 := by
  simp [PublicKey.serialize]

theorem smNew_wireLen_le (hdr : ProtoWireSignalMessageHdr) (ctLen pqLen : Nat)
    (hrk : hdr.ratchetKey.map WireVecSlot.len = some 33)
    (hct : hdr.ciphertext.map WireVecSlot.len = some ctLen)
    (hpq : hdr.pqRatchet.map WireVecSlot.len = (if pqLen = 0 then none else some pqLen))
    (haddr : ∀ s, hdr.addresses = some s → s.len ≤ 36) :
    protoWireSignalMessageEncodedLen hdr ≤ ctLen + pqLen + 135 := by
  unfold protoWireSignalMessageEncodedLen
  have h1 : optBytesFieldLen (hdr.ratchetKey.map WireVecSlot.len) ≤ 44 := by
    rw [hrk]; dsimp only [optBytesFieldLen]; have := (varintLen_bounds 33#64).2; omega
  have h2 : optU32FieldLen hdr.counter ≤ 11 := by
    cases hdr.counter with
    | none => simp [optU32FieldLen]
    | some v => dsimp only [optU32FieldLen]; have := (varintLen_bounds (v.zeroExtend 64)).2; omega
  have h3 : optU32FieldLen hdr.previousCounter ≤ 11 := by
    cases hdr.previousCounter with
    | none => simp [optU32FieldLen]
    | some v => dsimp only [optU32FieldLen]; have := (varintLen_bounds (v.zeroExtend 64)).2; omega
  have h4 : optBytesFieldLen (hdr.ciphertext.map WireVecSlot.len) ≤ 11 + ctLen := by
    rw [hct]; dsimp only [optBytesFieldLen]
    have := (varintLen_bounds (BitVec.ofNat 64 ctLen)).2; omega
  have h5 : optBytesFieldLen (hdr.pqRatchet.map WireVecSlot.len) ≤ 11 + pqLen := by
    rw [hpq]; split
    · simp [optBytesFieldLen]
    · dsimp only [optBytesFieldLen]
      have := (varintLen_bounds (BitVec.ofNat 64 pqLen)).2; omega
  have h6 : optBytesFieldLen (hdr.addresses.map WireVecSlot.len) ≤ 47 := by
    cases ha : hdr.addresses with
    | none => simp [optBytesFieldLen]
    | some s =>
      dsimp only [Option.map, optBytesFieldLen]
      have hs := haddr s ha
      have := (varintLen_bounds (BitVec.ofNat 64 s.len)).2; omega
  omega

theorem smNew_content_len_eq (ver : BitVec 8) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
    (serializedAddrs : Option (List (BitVec 8))) (addrLen : Nat)
    (rkPtr ctTmpPtr pqTmpPtr addrBufPtr : BitVec 64)
    (haddrLen : ∀ bs, serializedAddrs = some bs → bs.length = addrLen) :
    let hdr : ProtoWireSignalMessageHdr :=
      { ratchetKey := some ⟨33, rkPtr, 33⟩
        ciphertext := some ⟨ct.length, ctTmpPtr, ct.length⟩
        pqRatchet := if pqMsg.isEmpty then none else some ⟨pqMsg.length, pqTmpPtr, pqMsg.length⟩
        addresses := serializedAddrs.map fun _ => ⟨addrLen, addrBufPtr, addrLen⟩
        counter := some counter
        previousCounter := some prevCounter }
    (serializeContent protoSignalCodec ver srk counter prevCounter ct pqMsg
      serializedAddrs).length = 1 + protoWireSignalMessageEncodedLen hdr := by
  intro hdr
  have hp := protoWireSignalMessageEncodedLen_eq hdr
    { ratchetKey := some srk.serialize, counter := some counter,
      previousCounter := some prevCounter, ciphertext := some ct,
      pqRatchet := if pqMsg.isEmpty then none else some pqMsg,
      addresses := serializedAddrs }
    (by simp [hdr, PublicKey.serialize]) rfl rfl rfl
    (by dsimp only [hdr]; cases pqMsg <;> rfl)
    (by dsimp only [hdr]; cases h : serializedAddrs with
        | none => rfl | some bs => simp [haddrLen bs h])
  unfold serializeContent; simp [hp]; omega

theorem smNew_cap_le_63 (ctLen pqLen cap : Nat)
    (hct : ctLen ≤ MAX_MALLOC_REQ) (hpq : pqLen ≤ MAX_MALLOC_REQ)
    (hcap : cap ≤ ctLen + pqLen + 144) :
    cap < 2 ^ 63 ∧ cap ≤ MAX_MALLOC_REQ + MAX_MALLOC_REQ + 144 := by
  have hmax : MAX_MALLOC_REQ < 2 ^ 58 := by decide
  omega

theorem smNew_bv64_sub_ofNat (a b : Nat) (ha : a < 2 ^ 63) (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have h2 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  have h3 : (a - b) % 2 ^ 64 = a - b := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, h1, h2, h3,
    show (2 ^ 64 - b + a) % 2 ^ 64 = (2 ^ 64 + (a - b)) % 2 ^ 64 by congr 1; omega,
    Nat.add_mod_left, h3]

theorem smNew_bv64_add_bound (p : BitVec 64) (a b cap : Nat)
    (h1 : p.toNat + cap ≤ 2 ^ 64) (h2 : a + b ≤ cap) :
    (p + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 := by
  by_cases hb : b = 0
  · subst hb; have := (p + BitVec.ofNat 64 a).isLt; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : p.toNat + a < 2 ^ 64)]
    omega

theorem smNew_append_bytes_check (cap len n : Nat) (hcap : cap < 2 ^ 63)
    (hle : len + n ≤ cap) :
    ((AtomSep.subPState (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 cap - BitVec.ofNat 64 len)).c &&
      !(BitVec.ofNat 64 n == BitVec.ofNat 64 cap - BitVec.ofNat 64 len)) = false := by
  rw [smNew_bv64_sub_ofNat cap len hcap (by omega), VDec.IR.subPState_c_eq_decide,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases heq : n = cap - len
  · simp [heq]
  · simp [show ¬(cap - len ≤ n) by omega]

theorem smNew_sub_ne_zero (cap len : Nat) (hcap : cap < 2 ^ 63) (hlt : len < cap) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = false := by
  rw [beq_eq_false_iff_ne]; intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at ht
  omega

theorem smNew_sub_ge_check (cap len k : Nat) (hcap : cap < 2 ^ 63)
    (hk : k < 2 ^ 63) (hle : len + k + 1 ≤ cap) :
    ((AtomSep.subPState (BitVec.ofNat 64 cap - BitVec.ofNat 64 len)
      (BitVec.ofNat 64 k)).c &&
      !(BitVec.ofNat 64 cap - BitVec.ofNat 64 len == BitVec.ofNat 64 k)) = true := by
  rw [smNew_bv64_sub_ofNat cap len hcap (by omega), VDec.IR.subPState_c_eq_decide,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hne : (BitVec.ofNat 64 (cap - len) == BitVec.ofNat 64 k) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at ht
    omega
  simp [hne, show k ≤ cap - len by omega]

theorem smNew_add_one_z_false (n : Nat) (h : n < 2 ^ 63) :
    (AtomSep.addPState (BitVec.ofNat 64 n) 1#64).z = false := by
  simp only [AtomSep.addPState, AtomSep.AddWithCarry, Bool.false_eq_true,
    ↓reduceIte, beq_eq_false_iff_ne]
  intro h0
  have ht := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 65)] at ht
  omega

theorem smNew_add_one_ne_zero (n : Nat) (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h0
  have ht := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  omega

theorem smNew_ofNat_ne_zero (n : Nat) (h : n < 2 ^ 63) (hnz : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h0
  have ht := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
    Nat.mod_eq_of_lt (by omega)] at ht
  omega

theorem smNew_ofNat64_bit63_false {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n)[63] = false := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact Nat.testBit_lt_two_pow h

theorem smNew_ofNat64_getLsbD63_false {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_eq_getElem (by decide)]
  exact smNew_ofNat64_bit63_false h

theorem smNew_addPState_c_false (n : Nat) (h : n < 2 ^ 63) :
    (AtomSep.addPState (BitVec.ofNat 64 n) 1#64).c = false := by
  rw [AtomSep.addPState_c, BitVec.toNat_ofNat,
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact decide_eq_false (by omega)

theorem smNew_subPState_add9_c_true (n : Nat) (h : n + 9 < 2 ^ 63) :
    (AtomSep.subPState (BitVec.ofNat 64 n + 9#64) (BitVec.ofNat 64 n + 1#64)).c = true := by
  rw [VDec.IR.subPState_c_eq_decide]
  have h1 : (BitVec.ofNat 64 n + 1#64).toNat = n + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h9 : (BitVec.ofNat 64 n + 9#64).toNat = n + 9 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (9#64 : BitVec 64).toNat = 9 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h9]; simp

theorem smNew_subPState_hi_false (n : Nat) (h : n + 9 < 2 ^ 63) :
    ((AtomSep.subPState (BitVec.ofNat 64 n) 0x7ffffffffffffffe#64).c &&
      !(BitVec.ofNat 64 n == 0x7ffffffffffffffe#64)) = false := by
  have hc : (AtomSep.subPState (BitVec.ofNat 64 n) 0x7ffffffffffffffe#64).c = false := by
    rw [VDec.IR.subPState_c_eq_decide]
    exact decide_eq_false (by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
      omega)
  rw [hc]; rfl

theorem smNew_versionByte_eq (ver : BitVec 8) :
    BitVec.truncate 8 (4#32 ||| ((ver.zeroExtend 32) <<< 4)) = versionByte ver := by
  revert ver; decide

theorem smNew_ver_trunc8_zext32 (ver : BitVec 8) :
    BitVec.truncate 8 (ver.zeroExtend 32) = ver := by revert ver; decide

theorem smNew_ver_trunc32_zext64 (ver : BitVec 8) :
    BitVec.truncate 32 (ver.zeroExtend 64) = ver.zeroExtend 32 := by revert ver; decide

theorem smNew_ver_byte_orr4 (ver : BitVec 8) :
    BitVec.truncate 8 (4#32 ||| BitVec.zeroExtend 32 ver <<< (4 % 32)) = versionByte ver := by
  revert ver; decide

/-! ## 2. Memory Packing, Splitting, & Uninit Helpers -/

theorem smNew_stackArgs6_eq (sp v0 v1 v2 v3 v4 v5 : BitVec 64) :
    stackArgsOwn sp .full [v0, v1, v2, v3, v4, v5] =
      ptsTo sp .full
        (leBytes64 v0 ++ leBytes64 v1 ++ leBytes64 v2 ++ leBytes64 v3 ++
          leBytes64 v4 ++ leBytes64 v5) := by
  have hl : ∀ v : BitVec 64, (leBytes64 v).length = 8 := AtomSep.Pure.leBytes64_length
  dsimp only [stackArgsOwn, VDec.Lift.stackArgsOwnAux]
  unfold ptsToU64
  simp only [List.append_assoc, AtomSep.sepConj_emp, BitVec.add_zero]
  rw [ptsTo_append (by simp [hl]), hl, ptsTo_append (by simp [hl]), hl,
    ptsTo_append (by simp [hl]), hl, ptsTo_append (by simp [hl]), hl,
    ptsTo_append (by simp [hl]), hl]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem smNew_u64_pack_u32 (lo hi : BitVec 32) :
    leBytes64 (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) =
      leBytes32 lo ++ leBytes32 hi := by
  apply List.ext_getElem
  · simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length]
  · intro i hi1 _
    have hi8 : i < 8 := by simpa [AtomSep.Pure.leBytes64_length] using hi1
    interval_cases i <;> simp [leBytes64, leBytes32] <;>
      (ext j hj; interval_cases j <;> simp)

theorem smNew_u128_pack_u64 (lo hi : BitVec 64) :
    leBytes128 (lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) =
      leBytes64 lo ++ leBytes64 hi := by
  apply List.ext_getElem
  · simp [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length]
  · intro i hi1 _
    have hi16 : i < 16 := by simpa [AtomSep.Pure.leBytes128_length] using hi1
    interval_cases i <;> simp [leBytes128, leBytes64] <;>
      (ext j hj; interval_cases j <;> simp)

theorem smNew_u32_pair_of_pack (p : BitVec 64) (lo hi : BitVec 32) :
    ptsToU64 p .full (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)) =
      (ptsToU32 p .full lo ∗ ptsToU32 (p + 4#64) .full hi) := by
  unfold ptsToU64 ptsToU32
  rw [smNew_u64_pack_u32, ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]),
    AtomSep.Pure.leBytes32_length]

theorem smNew_u64_pair_eq_u128 (p : BitVec 64) (lo hi : BitVec 64) :
    (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) =
      ptsToU128 p .full (lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) := by
  unfold ptsToU128 ptsToU64
  rw [smNew_u128_pack_u64, ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]),
    AtomSep.Pure.leBytes64_length]

theorem smNew_ptsTo_split32_2Q (p : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
        ptsToU128 (p + 16#64) dq (word128OfBytesLE bs 16)) := by
  unfold ptsToU128
  have h1 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have h2 : leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.take_of_length_le (by simp [h32])]
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [h32]), List.length_take_of_le (by omega), h1, h2]

theorem smNew_ptsTo_split18_Q_H (p : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (h18 : bs.length = 18) :
    ptsTo p dq bs =
      (ptsToU128 p dq (word128OfBytesLE bs 0) ∗
        ptsToU16 (p + 16#64) dq (word16OfBytesLE bs 16)) := by
  unfold ptsToU128 ptsToU16
  have h1 : leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp
  have h2 : leBytes16 (word16OfBytesLE bs 16) = bs.drop 16 := by
    rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega),
      List.take_of_length_le (by simp [h18])]
  conv_lhs => rw [← List.take_append_drop 16 bs]
  rw [ptsTo_append (by simp [h18]), List.length_take_of_le (by omega), h1, h2]

theorem smNew_ptsTo_split16_2U64 (p : BitVec 64) (bs : List (BitVec 8))
    (h16 : bs.length = 16) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 8)) := by
  unfold ptsToU64
  have h1 : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp
  have h2 : leBytes64 (word64OfBytesLE bs 8) = bs.drop 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.take_of_length_le (by simp [h16])]
  conv_lhs => rw [← List.take_append_drop 8 bs]
  rw [ptsTo_append (by simp [h16]), List.length_take_of_le (by omega), h1, h2]

theorem smNew_ptsToU32_lowByte (p : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    ptsToU32 p dq v =
      (ptsToU8 p dq (v.truncate 8) ∗ ptsTo (p + 1#64) dq (leBytes32 v).tail) := by
  unfold ptsToU32 ptsToU8
  have hcons : leBytes32 v = [v.truncate 8] ++ (leBytes32 v).tail := by
    unfold leBytes32
    simp only [List.cons_append, List.nil_append, List.tail_cons,
      List.cons.injEq, and_true]
    ext i hi; simp [BitVec.getElem_extractLsb']
  rw [hcons, ptsTo_append (by simp [leBytes32])]; rfl

theorem smNew_ptsTo_sid17 (p : BitVec 64) (dq : Dfrac)
    (sid : Bool × List.Vector (BitVec 8) 16) :
    ptsTo p dq (kindByte sid.1 :: sid.2.toList) =
      (ptsToU8 p dq (kindByte sid.1) ∗
        ptsToU128 (p + 1#64) dq (word128OfBytesLE sid.2.toList 0)) := by
  have h16 : sid.2.toList.length = 16 := sid.2.toList_length
  unfold ptsToU8 ptsToU128
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega),
    show kindByte sid.1 :: sid.2.toList = [kindByte sid.1] ++ sid.2.toList from rfl,
    ptsTo_append (by simp [h16])]; rfl

theorem smNew_ptsTo_addr18 (p : BitVec 64)
    (sid : Bool × List.Vector (BitVec 8) 16) (dev : BitVec 8) :
    (ptsToU8 p .full (kindByte sid.1) ∗
      ptsToU128 (p + 1#64) .full (word128OfBytesLE sid.2.toList 0) ∗
      ptsToU8 (p + 17#64) .full dev) =
    ptsTo p .full (addrBytes sid dev) := by
  have h16 : sid.2.toList.length = 16 := sid.2.toList_length
  unfold addrBytes ptsToU8 ptsToU128
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega),
    show kindByte sid.1 :: (sid.2.toList ++ [dev]) =
      [kindByte sid.1] ++ (sid.2.toList ++ [dev]) from rfl,
    ptsTo_append (by simp [h16]), ptsTo_append (by simp [h16])]
  simp only [List.length_singleton, h16, BitVec.add_assoc, BitVec.reduceAdd]

theorem smNew_ptsToU64_of_len8 (p : BitVec 64) (bs : List (BitVec 8))
    (h8 : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  unfold ptsToU64
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

theorem smNew_dealloc_pre (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (size pa sa freeStk : Nat) :
    (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block ptr size pa sa
      freeStk)).pre [.i64 ptr, .i64 (BitVec.ofNat 64 size), .i64 1#64] =
      (⌜ptr = ptr ∧ ptr ≠ 0#64⌝ ∗
        ptsToUninit ptr size ∗ block ptr size ∗ heap pa sa) := rfl

theorem smNew_dealloc_post (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (size pa sa freeStk : Nat) :
    (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block ptr size pa sa
      freeStk)).post [.i64 ptr, .i64 (BitVec.ofNat 64 size), .i64 1#64] [] =
      heap pa sa := rfl

lemma smNew_optSlot_uninit (p : BitVec 64) (s : Option WireVecSlot) :
    OptWireVecSlotAt p .full s ⊢ |==> ptsToUninit p 24 := by
  cases s with
  | none =>
    dsimp only [OptWireVecSlotAt]
    refine AtomSep.sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    have h1 := ptsTo_uninit_of_full p (leBytes64 vecNoneNicheWord)
    have h2 := ptsTo_uninit_of_full (p + 8#64) t
    rw [AtomSep.Pure.leBytes64_length] at h1; rw [ht] at h2
    have hm : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) ⊢ ptsToUninit p 24 :=
      Entails.of_eq (ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)).symm
    exact Entails.trans (AtomSep.sepConj_mono h1 h2)
      (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm))
  | some v =>
    dsimp only [OptWireVecSlotAt]
    refine pure_sepConj_elim_left fun _ => ?_
    have h1 := ptsTo_uninit_of_full p (leBytes64 (BitVec.ofNat 64 v.cap))
    have h2 := ptsTo_uninit_of_full (p + 8#64) (leBytes64 v.bufPtr)
    have h3 := ptsTo_uninit_of_full (p + 16#64) (leBytes64 (BitVec.ofNat 64 v.len))
    rw [AtomSep.Pure.leBytes64_length] at h1 h2 h3
    have hm1 : (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) ⊢
        ptsToUninit (p + 8#64) 16 := by
      have := (ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)).symm
      rw [BitVec.add_assoc] at this; exact Entails.of_eq this
    have hm2 : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) ⊢ ptsToUninit p 24 :=
      Entails.of_eq (ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)).symm
    have h23 : (ptsToU64 (p + 8#64) .full v.bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 v.len)) ⊢
        |==> ptsToUninit (p + 8#64) 16 :=
      Entails.trans (AtomSep.sepConj_mono h2 h3)
        (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm1))
    exact Entails.trans (AtomSep.sepConj_mono h1 h23)
      (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm2))

lemma smNew_optU32_uninit (p : BitVec 64) (v : BitVec 32) :
    OptU32WordAt p .full (some v) ⊢ |==> ptsToUninit p 8 := by
  dsimp only [OptU32WordAt]
  refine pure_sepConj_elim_left fun _ => ?_
  have h1 := ptsTo_uninit_of_full p (leBytes32 1#32)
  have h2 := ptsTo_uninit_of_full (p + 4#64) (leBytes32 v)
  rw [AtomSep.Pure.leBytes32_length] at h1 h2
  have hm : (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4) ⊢ ptsToUninit p 8 :=
    Entails.of_eq (ptsToUninit_add (addr := p) (m := 4) (n := 4) (by decide)).symm
  exact Entails.trans (AtomSep.sepConj_mono h1 h2)
    (Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono hm))

lemma smNew_protoWire_uninit (p : BitVec 64)
    (hdr : ProtoWireSignalMessageHdr) (c pc : BitVec 32)
    (hc : hdr.counter = some c) (hpc : hdr.previousCounter = some pc) :
    ProtoWireSignalMessageAt p .full hdr ⊢ |==> ptsToUninit p 112 := by
  unfold ProtoWireSignalMessageAt; rw [hc, hpc]
  refine pure_sepConj_elim_left fun _ => ?_
  have h1 := smNew_optSlot_uninit p hdr.ratchetKey
  have h2 := smNew_optSlot_uninit (p + 0x18#64) hdr.ciphertext
  have h3 := smNew_optSlot_uninit (p + 0x30#64) hdr.pqRatchet
  have h4 := smNew_optSlot_uninit (p + 0x48#64) hdr.addresses
  have h5 := smNew_optU32_uninit (p + 0x60#64) c
  have h6 := smNew_optU32_uninit (p + 0x68#64) pc
  have hm : (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24 ∗
      ptsToUninit (p + 0x30#64) 24 ∗ ptsToUninit (p + 0x48#64) 24 ∗
      ptsToUninit (p + 0x60#64) 8 ∗ ptsToUninit (p + 0x68#64) 8) ⊢
      ptsToUninit p 112 := by
    have ha1 := (ptsToUninit_add (addr := p + 0x60#64) (m := 8) (n := 8) (by decide)).symm
    have ha2 := (ptsToUninit_add (addr := p + 0x48#64) (m := 24) (n := 16) (by decide)).symm
    have ha3 := (ptsToUninit_add (addr := p + 0x30#64) (m := 24) (n := 40) (by decide)).symm
    have ha4 := (ptsToUninit_add (addr := p + 0x18#64) (m := 24) (n := 64) (by decide)).symm
    have ha5 := (ptsToUninit_add (addr := p) (m := 24) (n := 88) (by decide)).symm
    rw [show p + 0x60#64 + BitVec.ofNat 64 8 = p + 0x68#64 by bv_omega] at ha1
    rw [show p + 0x48#64 + BitVec.ofNat 64 24 = p + 0x60#64 by bv_omega] at ha2
    rw [show p + 0x30#64 + BitVec.ofNat 64 24 = p + 0x48#64 by bv_omega] at ha3
    rw [show p + 0x18#64 + BitVec.ofNat 64 24 = p + 0x30#64 by bv_omega] at ha4
    rw [show p + BitVec.ofNat 64 24 = p + 0x18#64 by bv_omega] at ha5
    rw [ha1, ha2, ha3, ha4, ha5]; exact Entails.rfl
  have bp : ∀ {A B C D : SepProp}, (A ⊢ |==> C) → (B ⊢ |==> D) → (A ∗ B ⊢ |==> (C ∗ D)) :=
    fun hA hB => Entails.trans (AtomSep.sepConj_mono hA hB) (AtomSep.bupd_sepConj _ _)
  exact Entails.trans (bp h1 (bp h2 (bp h3 (bp h4 (bp h5 h6))))) (AtomSep.bupd_mono hm)

/-! ## 3. Shared `ProtoWireSignalMessageAt`, `VecU8CapOwn`, & `SignalMessageResultOwn` Packers -/

theorem smNew_pack_optU32 (p : BitVec 64) (v : BitVec 32) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    ptsToU64 p .full (1#64 ||| (v.zeroExtend 64 <<< 32)) ⊢ OptU32WordAt p .full (some v) := by
  unfold OptU32WordAt
  rw [show (1#64 : BitVec 64) = (1#32 : BitVec 32).zeroExtend 64 from rfl,
    smNew_u32_pair_of_pack]
  exact pure_sepConj_intro_left hp Entails.rfl

theorem smNew_pack_optSlot_some (p bufPtr : BitVec 64) (len : Nat)
    (hp : p.toNat + 24 ≤ 2 ^ 64) (hlen : len < 2 ^ 63) :
    (ptsToU64 p .full (BitVec.ofNat 64 len) ∗
      ptsToU64 (p + 8#64) .full bufPtr ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 len)) ⊢
    OptWireVecSlotAt p .full (some ⟨len, bufPtr, len⟩) := by
  dsimp only [OptWireVecSlotAt]
  exact pure_sepConj_intro_left ⟨hp, hlen, hlen⟩ Entails.rfl

theorem smNew_pack_optSlot_none_words (p w1 w2 : BitVec 64) (hp : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full vecNoneNicheWord ∗
      ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
    OptWireVecSlotAt p .full none := by
  dsimp only [OptWireVecSlotAt]
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 w1 ++ leBytes64 w2))
  refine pure_sepConj_intro_left ⟨hp, by simp [AtomSep.Pure.leBytes64_length]⟩ ?_
  unfold ptsToU64
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
    BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
  sep_perm

theorem smNew_pack_optSlot_none_bytes (p : BitVec 64) (tail16 : List (BitVec 8))
    (hp : p.toNat + 24 ≤ 2 ^ 64) (ht : tail16.length = 16) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail16) ⊢
    OptWireVecSlotAt p .full none := by
  dsimp only [OptWireVecSlotAt]
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  exact pure_sepConj_intro_left ⟨hp, ht⟩ Entails.rfl

theorem smNew_init_vec0 (vecPtr serPtr : BitVec 64) (cap : Nat) (ver : BitVec 8)
    (hv : vecPtr.toNat + 24 ≤ 2 ^ 64) (hcap1 : 1 ≤ cap) (hcap63 : cap < 2 ^ 63)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full serPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 1#64 ∗
      ptsToU8 serPtr .full (versionByte ver) ∗
      ptsToUninit (serPtr + 1#64) (cap - 1)) ⊢
    VecU8CapOwn vecPtr serPtr cap [versionByte ver] := by
  unfold VecU8CapOwn ptsToU8
  exact pure_sepConj_intro_left ⟨hv, by simp; omega, by omega, hcap63, hserNe, hserBd⟩ Entails.rfl

/-- Optional address buffer ownership parameterized by address byte length `addrLen`. -/
def smNewOptAddrBufOwn (block : BitVec 64 → Nat → SepProp) (addrLen : Nat)
    (addrBufPtr : BitVec 64) (addrs : Option (List (BitVec 8))) : SepProp :=
  match addrs with
  | none => emp
  | some ab_ => ptsTo addrBufPtr .full ab_ ∗ block addrBufPtr addrLen

/-- Unified `SignalMessageResultOwn` packer supporting empty/non-empty `ct`/`pqMsg`
and `none` or `some` (`addrLen`-byte) `addrs`. -/
theorem smNew_pack_resultOwn
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (ver : BitVec 8) (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg content mac : List (BitVec 8))
    (addrs : Option (List (BitVec 8))) (addrLen : Nat)
    (pqOutPtr ctOutPtr serPtr addrOutPtr addrOutLen : BitVec 64)
    (pad7 : List (BitVec 8))
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hct63 : ct.length < 2 ^ 63) (hpq63 : pqMsg.length < 2 ^ 63)
    (hserLen63 : content.length + 8 < 2 ^ 63) (hmac8 : mac.length = 8)
    (hct0 : ct.length = 0 → ctOutPtr = 1#64)
    (hctNz : ct.length ≠ 0 → ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + ct.length ≤ 2 ^ 64)
    (hpq0 : pqMsg.length = 0 → pqOutPtr = 1#64)
    (hpqNz : pqMsg.length ≠ 0 → pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + (content.length + 8) ≤ 2 ^ 64)
    (ha0 : addrs = none → addrOutPtr = 0#64)
    (haSome : ∀ ab_, addrs = some ab_ →
      addrLen ≠ 0 ∧ addrLen < 2 ^ 63 ∧ addrOutPtr ≠ 0#64 ∧
      addrOutPtr.toNat + addrLen ≤ 2 ^ 64 ∧ ab_.length = addrLen ∧
      addrOutLen = BitVec.ofNat 64 addrLen) :
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ block pqOutPtr pqMsg.length) ∗
      ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
      ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
      (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ block ctOutPtr ct.length) ∗
      ptsToU64 (sretPtr + 40#64) .full serPtr ∗
      ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 (content.length + 8)) ∗
      ptsTo serPtr .full (content ++ mac) ∗
      block serPtr (content.length + 8) ∗
      ptsTo (sretPtr + 56#64) .full srk.bytes.toList ∗
      ptsToU64 (sretPtr + 88#64) .full addrOutPtr ∗
      ptsToU64 (sretPtr + 96#64) .full addrOutLen ∗
      smNewOptAddrBufOwn block addrLen addrOutPtr addrs ∗
      ptsToU64 (sretPtr + 104#64) .full
        (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) ∗
      ptsToU8 (sretPtr + 112#64) .full ver ∗
      ptsTo (sretPtr + 113#64) .full pad7) ⊢
    SignalMessageResultOwn block sretPtr .full (.ok
      ({ messageVersion := ver, senderRatchetKey := srk, counter := counter,
         previousCounter := prevCounter, ciphertext := ct, pqRatchet := pqMsg,
         addresses := addrs, serialized := content ++ mac }, addrs)) := by
  dsimp only [SignalMessageResultOwn, SignalMessageOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hsret120, hpad7⟩ ?_
  have hpq_own : (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqMsg.length) ∗
      ptsToU64 (sretPtr + 8#64) .full pqOutPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pqMsg.length) ∗
      (if pqMsg.length = 0 then emp else ptsTo pqOutPtr .full pqMsg ∗ block pqOutPtr pqMsg.length)) ⊢
      RustVecU8Own block sretPtr .full pqMsg := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ pqMsg.length)
    refine Entails.trans ?_ (sepExists_intro _ pqOutPtr)
    by_cases hp0 : pqMsg.length = 0
    · have h1 := hpq0 hp0
      refine pure_sepConj_intro_left ⟨by omega, by omega, hpq63, by rw [h1]; decide,
        by rw [h1, hp0]; decide⟩ ?_
      simp only [hp0, ↓reduceIte]; sep_perm
    · obtain ⟨hne, hbd⟩ := hpqNz hp0
      refine pure_sepConj_intro_left ⟨by omega, by omega, hpq63, hne, hbd⟩ ?_
      simp only [hp0, Nat.sub_self, AtomSep.ptsToUninit_zero, ↓reduceIte]; sep_perm
  have hct_own : (ptsToU64 (sretPtr + 24#64) .full ctOutPtr ∗
      ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 ct.length) ∗
      (if ct.length = 0 then emp else ptsTo ctOutPtr .full ct ∗ block ctOutPtr ct.length)) ⊢
      RustBoxSliceOwn block (sretPtr + 0x18#64) .full ct := by
    unfold RustBoxSliceOwn
    refine Entails.trans ?_ (sepExists_intro _ ctOutPtr)
    rw [show (0x18#64 : BitVec 64) = 24#64 from rfl,
      show (sretPtr + 24#64) + 8#64 = sretPtr + 32#64 by bv_omega]
    by_cases hc0 : ct.length = 0
    · have h1 := hct0 hc0
      refine pure_sepConj_intro_left ⟨by bv_omega, hct63, by rw [h1]; decide,
        by rw [h1, hc0]; decide⟩ ?_
      simp only [hc0, ↓reduceIte]; sep_perm
    · obtain ⟨hne, hbd⟩ := hctNz hc0
      refine pure_sepConj_intro_left ⟨by bv_omega, hct63, hne, hbd⟩ ?_
      simp only [hc0, ↓reduceIte]; sep_perm
  have hser_len : (content ++ mac).length = content.length + 8 := by
    rw [List.length_append, hmac8]
  have hser_own : (ptsToU64 (sretPtr + 40#64) .full serPtr ∗
      ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 (content.length + 8)) ∗
      ptsTo serPtr .full (content ++ mac) ∗ block serPtr (content.length + 8)) ⊢
      RustBoxSliceOwn block (sretPtr + 0x28#64) .full (content ++ mac) := by
    unfold RustBoxSliceOwn
    refine Entails.trans ?_ (sepExists_intro _ serPtr)
    rw [hser_len, show (0x28#64 : BitVec 64) = 40#64 from rfl,
      show (sretPtr + 40#64) + 8#64 = sretPtr + 48#64 by bv_omega]
    refine pure_sepConj_intro_left ⟨by bv_omega, hserLen63, hserNe, hserBd⟩ ?_
    simp only [show content.length + 8 ≠ 0 by omega, ↓reduceIte]; sep_perm
  have haddr_own : (ptsToU64 (sretPtr + 88#64) .full addrOutPtr ∗
      ptsToU64 (sretPtr + 96#64) .full addrOutLen ∗
      smNewOptAddrBufOwn block addrLen addrOutPtr addrs) ⊢
      OptBoxSliceOwn block (sretPtr + 0x58#64) .full addrs := by
    rw [show (0x58#64 : BitVec 64) = 88#64 from rfl]
    cases ha : addrs with
    | none =>
      dsimp only [OptBoxSliceOwn, smNewOptAddrBufOwn]
      refine Entails.trans ?_ (sepExists_intro _ (leBytes64 addrOutLen))
      rw [ha0 ha, show (sretPtr + 88#64) + 8#64 = sretPtr + 96#64 by bv_omega]
      refine pure_sepConj_intro_left ⟨by bv_omega, AtomSep.Pure.leBytes64_length _⟩ ?_
      unfold ptsToU64; sep_perm
    | some ab_ =>
      dsimp only [OptBoxSliceOwn, RustBoxSliceOwn, smNewOptAddrBufOwn]
      obtain ⟨hnz, hlt, hne, hbd, hlen, hword⟩ := haSome ab_ ha
      refine Entails.trans ?_ (sepExists_intro _ addrOutPtr)
      rw [hlen, hword, show (sretPtr + 88#64) + 8#64 = sretPtr + 96#64 by bv_omega]
      refine pure_sepConj_intro_left ⟨by bv_omega, hlt, hne, hbd⟩ ?_
      simp only [hnz, ↓reduceIte]; sep_perm
  have hcnt_own : ptsToU64 (sretPtr + 104#64) .full
      (counter.zeroExtend 64 ||| (prevCounter.zeroExtend 64 <<< 32)) =
      (ptsToU32 (sretPtr + 0x68#64) .full counter ∗
        ptsToU32 (sretPtr + 0x6c#64) .full prevCounter) := by
    rw [smNew_u32_pair_of_pack,
      show (sretPtr + 104#64) + 4#64 = sretPtr + 0x6c#64 by bv_omega,
      show (0x68#64 : BitVec 64) = 104#64 from rfl]
  have hpk_own : ptsTo (sretPtr + 56#64) .full srk.bytes.toList ⊢
      PublicKeyAt (sretPtr + 0x38#64) .full srk := by
    unfold PublicKeyAt; rw [show (0x38#64 : BitVec 64) = 56#64 from rfl]
    exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
  sep_rw [hpq_own, hct_own, hser_own, hpk_own, haddr_own, Entails.of_eq hcnt_own]
  rw [show (0x70#64 : BitVec 64) = 112#64 from rfl,
    show (0x71#64 : BitVec 64) = 113#64 from rfl]
  sep_perm

/-! ## 4. Unified `IRCallSpec`, ABI Bridge, Stack Bounds, & Tail-Call Dealloc -/

def smNewIRSpec
    (smPair : SignalMessage × Option (List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256) (addrOwn : SepProp)
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat) : IRCallSpec where
  pre := fun args =>
    ∃ₛ w6 w7 : BitVec 64,
      ⌜args = [.i64 sretPtr, .i64 (ver.zeroExtend 64), .i64 macKeyPtr,
               .i64 32#64, .i64 localAddrOptPtr, .i64 remoteAddrPtr,
               .i64 srkPtr, .i64 w6, .i64 w7, .i64 ctPtr,
               .i64 (BitVec.ofNat 64 ct.length), .i64 localIkPtr,
               .i64 remoteIkPtr, .i64 pqMsgPtr,
               .i64 (BitVec.ofNat 64 pqMsg.length)] ∧
        w6.truncate 32 = counter ∧ w7.truncate 32 = prevCounter ∧
        macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧ ctPtr.toNat + ct.length ≤ 2 ^ 64 ∧
        pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64 ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
        ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ ∧
        signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail ∧
        smNewSlotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 120 ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      addrOwn ∗
      PublicKeyAt srkPtr dqSrk srk ∗
      ptsTo ctPtr dqCt ct ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗
      heap physAvail slotsAvail
  post := fun _ rv =>
    ⌜rv = []⌝ ∗
    ∃ₛ pa' sa' : Nat,
      ⌜physAvail - signalMessageNewPhysNeed ct.length pqMsg.length ≤ pa' ∧
        slotsAvail - smNewSlotsNeed ≤ sa'⌝ ∗
      SignalMessageResultOwn block sretPtr .full (.ok smPair) ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      addrOwn ∗
      PublicKeyAt srkPtr dqSrk srk ∗
      ptsTo ctPtr dqCt ct ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗
      heap pa' sa'

def smNewEntrySsaLocs : List (VDec.Lift.Loc × VDec.IR.Ty) :=
  [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64),
   (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64),
   (.gpr 7#5, .i64), (.stackArg 0, .i64), (.stackArg 1, .i64), (.stackArg 2, .i64),
   (.stackArg 3, .i64), (.stackArg 4, .i64), (.stackArg 5, .i64)]

theorem smNew_abiBridgeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hints : FnHints)
    (entryBin : FnBlockInHint)
    (smNew : BitVec 8 → BitVec 256 → Option (List (BitVec 8)) → PublicKey →
      BitVec 32 → BitVec 32 → List (BitVec 8) → IdentityKey → IdentityKey →
      List (BitVec 8) → SignalMessage × Option (List (BitVec 8)))
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (hlocs : entryBin.ssaLocs = smNewEntrySsaLocs)
    (hrets : hints.retRegs = abiRetRegs 0)
    (hretV : hints.retVRegs = [])
    (hstk : hints.layout.frameSize + hints.layout.maxCalleeStack = smNewStackNeed m) :
    FnAbiBridgeStack hints entryBin
      (smNewIRSpec (smNew ver macKey serializedAddrs srk counter prevCounter ct
          localIk remoteIk pqMsg)
        m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
        localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn srk counter prevCounter ct pqMsg localIk remoteIk
        physAvail slotsAvail)
      (signalMessageNewCallSpecOf smNew m.Heap m.Block macKeyPtr localAddrOptPtr
        remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
        dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
        srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  let stackVals : List (BitVec 64) :=
    [ctPtr, BitVec.ofNat 64 ct.length, localIkPtr, remoteIkPtr, pqMsgPtr,
      BitVec.ofNat 64 pqMsg.length]
  refine fnAbiBridgeStack_of_fixed (retCount := 0) .full stackVals hlocs
    (by simp only [stackVals, smNewEntrySsaLocs, List.length_cons, List.length_nil]; decide)
    hrets (by dsimp only [signalMessageNewCallSpecOf]; exact hstk.symm)
    (fun rb0 => ?_) (fun rb0 rb' _ => ?_) (hretV := hretV)
  · dsimp only [signalMessageNewCallSpecOf, smNewIRSpec, stackVals,
      VDec.Lift.readEntryLocValsStack, smNewEntrySsaLocs]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6,
        hx7, hx8, _hsp48, hmacNw, hctNw, hpqNw, hsretAl, hsret120, hlenMax,
        hphys, hslots⟩ => ?_
    refine Entails.trans (by rw [smNew_stackArgs6_eq]; sep_perm)
      (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb0.x6)
    refine Entails.trans ?_ (sepExists_intro _ rb0.x7)
    refine pure_sepConj_intro_left ⟨?_, hx6, hx7, hmacNw, hctNw, hpqNw,
      hsretAl, hsret120, hlenMax, hphys, hslots⟩ (by sep_perm)
    change ([Val.i64 rb0.x8, Val.i64 rb0.x0, Val.i64 rb0.x1, Val.i64 rb0.x2,
      Val.i64 rb0.x3, Val.i64 rb0.x4, Val.i64 rb0.x5, Val.i64 rb0.x6,
      Val.i64 rb0.x7, Val.i64 ctPtr, Val.i64 (BitVec.ofNat 64 ct.length),
      Val.i64 localIkPtr, Val.i64 remoteIkPtr, Val.i64 pqMsgPtr,
      Val.i64 (BitVec.ofNat 64 pqMsg.length)] : List Val) = _
    simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx8]
  · dsimp only [signalMessageNewCallSpecOf, smNewIRSpec, stackVals,
      VDec.Lift.readCallRetVals]
    rw [← smNew_stackArgs6_eq]
    refine Entails.trans (sepConj_mono_right _
      (pure_sepConj_elim_left fun _ => Entails.rfl)) ?_
    rw [AtomSep.sepExists_sepConj_right]
    refine AtomSep.sepExists_mono fun pa' => ?_
    rw [AtomSep.sepExists_sepConj_right]
    refine AtomSep.sepExists_mono fun sa' => ?_
    sep_cancel

theorem smNew_abInv_of_mod4 {frameSize allocaOff allocaSz : Nat} (hints : FnHints)
    (hf : hints.layout.frameSize = frameSize)
    (hf16 : frameSize % 16 = 0) (hoff : allocaOff % 8 = 4)
    (hsz : hints.layout.allocaSizes[0]? = some allocaSz)
    (hbase : ∀ rb0 : MachineRegs,
      allocaBaseOf hints.layout rb0.sp 0 =
        (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 allocaOff)
    (hoffLt : allocaOff < frameSize)
    (rb0 : MachineRegs)
    (hcap : hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat)
    (hsp16 : rb0.sp.toNat % 16 = 0)
    (hva : ∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
      (allocaBaseOf hints.layout rb0.sp i).toNat + sz ≤ Arm64.USER_VA_LIMIT) :
    (allocaBaseOf hints.layout rb0.sp 0).toNat % 8 = 4 ∧
      (allocaBaseOf hints.layout rb0.sp 0).toNat + allocaSz ≤ Arm64.USER_VA_LIMIT := by
  have hbd := hva 0 allocaSz hsz
  have hcap' : frameSize ≤ rb0.sp.toNat := by rw [← hf]; omega
  refine ⟨?_, hbd⟩
  rw [hbase rb0]
  have hspLt := rb0.sp.isLt
  have hfrLt : frameSize < 2 ^ 64 := by omega
  have h1 : (rb0.sp - BitVec.ofNat 64 frameSize).toNat = rb0.sp.toNat - frameSize := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfrLt,
      show (2 ^ 64 - frameSize + rb0.sp.toNat) % 2 ^ 64 =
        (2 ^ 64 + (rb0.sp.toNat - frameSize)) % 2 ^ 64 by congr 1; omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 allocaOff).toNat =
      rb0.sp.toNat - frameSize + allocaOff := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem smNew_stackNeed_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (frameSize : Nat) (hfr : frameSize ≤ 416) :
    smNewStackNeed m - frameSize ≤ frameSize + (smNewStackNeed m - frameSize) ∧
    m.mallocStackNeed ≤ smNewStackNeed m - frameSize ∧
    m.freeStackNeed ≤ smNewStackNeed m - frameSize ∧
    1104 ≤ smNewStackNeed m - frameSize ∧
    128 + Nat.max 1104 m.mallocStackNeed ≤ smNewStackNeed m - frameSize ∧
    496 + Nat.max 4640 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤
      smNewStackNeed m - frameSize ∧
    64 + m.mallocStackNeed ≤ smNewStackNeed m - frameSize ∧
    64 ≤ smNewStackNeed m - frameSize := by
  unfold smNewStackNeed; simp only [Nat.max_def]
  repeat (split <;> try omega)

theorem smNew_lift_mod4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (atom : CodeAtom) (cfg : FnMachCFG) (hints : FnHints) (ir : IRFn)
    (callees : CalleeEnv)
    (smNew : BitVec 8 → BitVec 256 → Option (List (BitVec 8)) → PublicKey →
      BitVec 32 → BitVec 32 → List (BitVec 8) → IdentityKey → IdentityKey →
      List (BitVec 8) → SignalMessage × Option (List (BitVec 8)))
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256) (addrOwn : SepProp)
    (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail frameSize allocaOff allocaSz : Nat)
    (entryBin : FnBlockInHint)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : VDec.Lift.checkFnDecompiled atom cfg hints ir = true)
    (hall64 : hints.allBlockIn64 = true)
    (hcfgEntry : cfg.entry = 0)
    (hentryOff : cfg.entryOff = 0)
    (hsimd : cfg.symSimdSigs = [])
    (hentryBin : hints.blockIns[0]? = some entryBin)
    (hlocs : entryBin.ssaLocs = smNewEntrySsaLocs)
    (hrets : hints.retRegs = abiRetRegs 0)
    (hretV : hints.retVRegs = [])
    (hf : hints.layout.frameSize = frameSize)
    (hfrLe : frameSize ≤ smNewStackNeed m)
    (hf16 : frameSize % 16 = 0) (hoff : allocaOff % 8 = 4)
    (hsz : hints.layout.allocaSizes[0]? = some allocaSz)
    (hbase : ∀ rb0 : MachineRegs,
      allocaBaseOf { hints.layout with maxCalleeStack := smNewStackNeed m - frameSize } rb0.sp 0 =
        (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 allocaOff)
    (hoffLt : allocaOff < frameSize)
    (hcallees : VDec.Lift.CalleeAbiEnvTail onExit atom pl ctx
      (smNewStackNeed m - frameSize) (frameSize + (smNewStackNeed m - frameSize))
      cfg.symSigs callees cfg.sretSyms)
    (hnoAddr : ∀ t s, ¬ callees.hasCallAddr t s)
    (hir : VDec.IR.IRFnOkWith
      (fun ab => (ab 0).toNat % 8 = 4 ∧ (ab 0).toNat + allocaSz ≤ Arm64.USER_VA_LIMIT)
      ir callees
      (smNewIRSpec (smNew ver macKey serializedAddrs srk counter prevCounter ct
          localIk remoteIk pqMsg)
        m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
        localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn srk counter prevCounter ct pqMsg localIk remoteIk
        physAvail slotsAvail)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (signalMessageNewCallSpecOf smNew m.Heap m.Block macKeyPtr localAddrOptPtr
        remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
        dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
        srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail
        (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  cases cfg with
  | mk cEntry cSymSigs cBlocks cSret cEntryOff cSimd =>
    dsimp only at hcfgEntry hentryOff hsimd hdec hcallees
    subst hcfgEntry; subst hentryOff; subst hsimd
    let mcs := smNewStackNeed m - frameSize
    let hintsMcs : FnHints := { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    let irSpec := smNewIRSpec (smNew ver macKey serializedAddrs srk counter prevCounter ct
        localIk remoteIk pqMsg)
      m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
      localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
      ver macKey addrOwn srk counter prevCounter ct pqMsg localIk remoteIk
      physAvail slotsAvail
    let abiSpec := signalMessageNewCallSpecOf smNew m.Heap m.Block macKeyPtr localAddrOptPtr
      remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
      dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs
      srk counter prevCounter ct pqMsg localIk remoteIk physAvail slotsAvail
      (signalMessageNewPhysNeed ct.length pqMsg.length) smNewSlotsNeed (smNewStackNeed m)
    have hbridge : FnAbiBridgeStack hintsMcs entryBin irSpec abiSpec :=
      smNew_abiBridgeStack m hintsMcs entryBin smNew macKeyPtr localAddrOptPtr remoteAddrPtr
        srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
        physAvail slotsAvail hlocs hrets hretV (by dsimp only [hintsMcs, mcs]; rw [hf]; omega)
    have hdec' := checkFnDecompiled_withMaxCalleeStack mcs hdec
    have ⟨hmach, hlift⟩ := Bool.and_eq_true _ _ |>.mp hdec'
    have hdecGot : VDec.Lift.checkFnDecompiledGotAt atom
        ⟨0, cSymSigs, cBlocks, cSret, 0, []⟩ hintsMcs ir .sysv = true :=
      Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_mono_got hmach, hlift⟩
    have hnoGot : (⟨0, cSymSigs, cBlocks, cSret, 0, []⟩ : FnMachCFG).hasGotRelocs = false :=
      checkFnMachAtom_noGot hmach
    have hcallees' : VDec.Lift.CalleeAbiEnvTail onExit atom pl ctx
        hintsMcs.layout.maxCalleeStack (hintsMcs.layout.frameSize + hintsMcs.layout.maxCalleeStack)
        cSymSigs callees cSret := by
      dsimp only [hintsMcs, mcs]; rw [hf]; exact hcallees
    apply AbiCallOk.of_exact_stack
    intro rb0 hsp_align
    rw [hbridge.stackEq,
      show pl.atomAddr atom.id =
        pl.atomAddr atom.id + BitVec.ofNat 64 (0 : Nat) by simp]
    refine liftFnAtom_reaches_core_stack_sp
      (fun ab => (ab 0).toNat % 8 = 4 ∧ (ab 0).toNat + allocaSz ≤ Arm64.USER_VA_LIMIT)
      (fun _ _ _ _ _ => False) atom ⟨0, cSymSigs, cBlocks, cSret, 0, []⟩ hintsMcs ir callees
      (fun _ => irSpec) abiSpec entryBin rb0
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜AtomSep.CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
          AtomSep.regsOwn rb' ∗
          AtomSep.StackBelow rb0.sp (hintsMcs.layout.frameSize + hintsMcs.layout.maxCalleeStack) ∗
          abiSpec.post rb0 rb')
      hcode (gotSlotsOk_of_noGot hnoGot) hdecGot
      (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hsp_align
      (hcallees'.toSp (rb0.sp - BitVec.ofNat 64 hintsMcs.layout.frameSize) rb0.sp)
      hbridge.toSp
      (fun _ hcap hsp16 hva =>
        smNew_abInv_of_mod4 hintsMcs hf hf16 hoff hsz hbase hoffLt rb0 hcap hsp16 hva)
      (VDec.IR.IRFnOkWith.toExit hir) (AtomSep.bupd_intro _)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h)
      (hcallAddr := by intro _ _ _ _ h; exact False.elim (hnoAddr _ _ h))

/-- Shared tail-call `__rust_dealloc(ptr, size, 1)` finisher for `SignalMessage::new`. -/
theorem smNew_tail_dealloc_ok
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {callees : CalleeEnv} {symId : Nat}
    {ptr : BitVec 64} {size pa sa freeStk physAvail slotsAvail ctLen pqLen : Nat}
    {allocasP P : SepProp} {postP : Nat → Nat → SepProp}
    (frameP : SepProp)
    (hcall : callees.hasTailCall symId
      (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block ptr size pa sa freeStk)))
    (hptrNe : ptr ≠ 0#64)
    (hpa : physAvail - signalMessageNewPhysNeed ctLen pqLen ≤ pa)
    (hsa : slotsAvail - smNewSlotsNeed ≤ sa)
    (hpre : P ⊢ (ptsToUninit ptr size ∗ block ptr size ∗ heap pa sa) ∗ allocasP ∗ frameP)
    (hpost : ∀ pa' sa', (frameP ∗ heap pa' sa') ⊢ postP pa' sa') :
    ∃ (spec : IRCallSpec) (R : SepProp),
      callees.hasTailCall symId spec ∧
      (P ⊢ spec.pre [.i64 ptr, .i64 (BitVec.ofNat 64 size), .i64 1#64] ∗ allocasP ∗ R) ∧
      ∀ rv, (spec.post [.i64 ptr, .i64 (BitVec.ofNat 64 size), .i64 1#64] rv ∗ R) ⊢
        (⌜rv = []⌝ ∗ ∃ₛ pa' sa' : Nat,
          ⌜physAvail - signalMessageNewPhysNeed ctLen pqLen ≤ pa' ∧
            slotsAvail - smNewSlotsNeed ≤ sa'⌝ ∗ postP pa' sa') := by
  refine ⟨abiCallSpec 3 0 (freeBlockNoRefundSpec heap block ptr size pa sa freeStk),
    frameP, hcall, ?_, ?_⟩
  · rw [smNew_dealloc_pre, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
    exact Entails.trans hpre (pure_sepConj_intro_left ⟨rfl, hptrNe⟩ (by sep_perm))
  · intro rv
    cases rv with
    | nil =>
      rw [smNew_dealloc_post]
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
      exact Entails.trans (by sep_perm) (hpost pa sa)
    | cons _ _ =>
      dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost]
      exact pure_sepConj_elim_left False.elim

end BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
