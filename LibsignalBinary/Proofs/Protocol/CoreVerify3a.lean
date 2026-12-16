/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `P002` `IdentityKeyPair::try_from` Specs & Shared Helpers (`Protocol.CoreVerify3a`)

Defines `identityKeyPairTryFromSpec` (`[EXTDEPS-CONTRACT-SYNC-2+3]` budget-parameterized and
concrete `IDKP_TRY_FROM_*` instantiation, `rfl`-aligned with `Cli.StoresSpecs` and `Cli.StoresDefs`)
and shared deallocation / `SignalProtocolError` packing helpers in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify3a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_append
  sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (SignalProtocolError IdentityKey PrivateKey)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag IdentityKeyPairAt
  SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (ptsToU64_pair_eq)
open LibsignalBinary.Generated.Protocol (
  rNvXs1_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPairINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom
)

abbrev identityKeyPairTryFromAtom :=
  rNvXs1_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPairINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

/-! ## 1. Symbol, Pure Models, Concrete Budgets, & `AbiSpec` (`rfl`-Aligned with `Cli`) -/

@[expose] def identityKeyPairTryFromSym : String :=
  "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPairINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"

@[expose] def IDKP_TRY_FROM_PHYS : Nat := (2 * FILE_CAP + 8) * IO_STEP_PHYS
@[expose] def IDKP_TRY_FROM_SLOTS : Nat := (2 * FILE_CAP + 8) * IO_STEP_SLOTS

@[expose] def IDKP_TRY_FROM_STACK {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

@[expose] def deserializePrivateKey (bs : List (BitVec 8)) : Except SignalProtocolError PrivateKey :=
  if h : bs.length = 32 then .ok ⟨CryptoGames.Ratchet.clampScalar ⟨bs, h⟩⟩
  else .error (.badKeyLength bs.length)

@[expose] def tryFromIdentityKeyPair (bs : List (BitVec 8)) :
    Except SignalProtocolError (IdentityKey × PrivateKey) :=
  match IdentityKeyPairStructure.decode bs with
  | none => .error .invalidProtobufEncoding
  | some s => do
    let ik ← decodeIdentityKey s.publicKey
    let sk ← deserializePrivateKey s.privateKey
    pure (ik, sk)

@[expose] def IdentityKeyPairResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (res : Except SignalProtocolError (IdentityKey × PrivateKey)) : SepProp :=
  match res with
  | .ok (ik, sk) =>
    ∃ₛ pad7 : List (BitVec 8),
      ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
      ptsToU8 sretPtr .full 0#8 ∗
      IdentityKeyPairAt (sretPtr + 1#64) .full ik sk ∗
      ptsTo (sretPtr + 65#64) .full pad7
  | .error err =>
    ∃ₛ pad7 tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
      ptsToU8 sretPtr .full 1#8 ∗
      ptsTo (sretPtr + 1#64) .full pad7 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) .full err ∗
      ptsTo (sretPtr + 56#64) .full tail16

@[expose] def identityKeyPairTryFromSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa

abbrev identityKeyPairTryFromFixedSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec :=
  identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS (IDKP_TRY_FROM_STACK m)

#derive_abi_frames identityKeyPairTryFromSpec

/-! ## 2. Shared Deallocation & Result-Packing Helpers -/

theorem dealloc_no_refund_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem ofNat64_eq_zero_iff {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp only [beq_iff_eq]; refine ⟨fun heq => ?_, fun h0 => h0 ▸ rfl⟩
  have ht := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at ht

theorem idkp_spe_copy_pack {block : BitVec 64 → Nat → SepProp}
    (sretPtr w2 : BitVec 64) (tag : Nat) (err : SignalProtocolError)
    (pad7 mid32 tail16 : List (BitVec 8)) (hsret_bd : sretPtr.toNat + 72 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hmid32 : mid32.length = 32) (htail16 : tail16.length = 16)
    (htag : isSpeCopyTag tag = true) (hne23 : tag ≠ 23)
    (hm : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err) :
    (ptsTo sretPtr .full [1#8] ∗ ptsTo (sretPtr + 1#64) .full pad7 ∗
     ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 w2) ∗
     ptsTo (sretPtr + 24#64) .full mid32 ∗ ptsTo (sretPtr + 56#64) .full tail16) ⊢
    IdentityKeyPairResultOwn block sretPtr (.error err) := by
  rw [ptsToU64_pair_eq (sretPtr + 8#64) (speTagBaseWord + BitVec.ofNat 64 tag) w2]
  have h40 : (ptsToU64 ((sretPtr + 8#64) + 8#64) .full w2 ∗ ptsTo (sretPtr + 24#64) .full mid32) =
      ptsTo ((sretPtr + 8#64) + 8#64) .full (leBytes64 w2 ++ mid32) := by
    dsimp only [ptsToU64]
    have h := ptsTo_append (addr := (sretPtr + 8#64) + 8#64) (dq := .full)
      (bs1 := leBytes64 w2) (bs2 := mid32) (by rw [AtomSep.Pure.leBytes64_length, hmid32]; bv_omega)
    rw [AtomSep.Pure.leBytes64_length,
        show ((sretPtr + 8#64) + 8#64) + 8#64 = sretPtr + 24#64 by bv_omega] at h
    exact h.symm
  unfold IdentityKeyPairResultOwn SignalProtocolErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  refine pure_sepConj_intro_left ⟨hsret_bd, hpad7, htail16⟩ ?_
  dsimp only [ptsToU8]; sep_rw [Entails.of_eq h40]; sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w2 ++ mid32)))
  refine pure_sepConj_intro_left (hm _ (fun _ h => by injection h with h'; exact hne23 h')) ?_
  dsimp only [SignalProtocolErrorValOwn]
  exact pure_sepConj_intro_left
    ⟨by bv_omega, htag, by rw [List.length_append, AtomSep.Pure.leBytes64_length, hmid32]⟩
    (by sep_cancel)

end LibsignalBinary.Proofs.Protocol.CoreVerify3a
