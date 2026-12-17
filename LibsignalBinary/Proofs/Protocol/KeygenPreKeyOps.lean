/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import GeneratedLean.RuntimeAtoms
import GeneratedLean.ProtocolAtoms

/-!
# `PreKeyRecord::new` & `PreKeyRecord::public_key` Proofs (`Protocol.KeygenPreKeyOps`)

Proves `pre_key_record_new_deser_atom_ok` (`81` insns, `DeserHeap0`) and
`pre_key_record_public_key_atom_ok` (`70` insns, zero heap allocations) together with their symbol
wrappers:
1. `PreKeyRecord::public_key`: exposes `PreKeyRecordOwn`'s `pubBytes` slice (`cap = 0` unified via
   `ptsTo_nil`), calls `public_key_deserialize_sym_ok`, handles the overlapping unaligned 32-byte
   copy in the `.ok` arm via `sym_chunk_steps` + `norm_slice`, and maps the three `CurveError`
   variants to `SpeRuntimeVal.copy {7, 8, 9}` in the `.error` arms.
2. `PreKeyRecord::new`: derives a slotted (`896`-byte stack) `DeserHeap0` allocator from
   `libc_malloc_impl_slotted_open_ok_at` so `PublicKey::serialize` / `PrivateKey::serialize`
   (`32 + 896 = 928`) fit inside `112 + 928 ≤ 128 + 4880`, steps the straight-line serialize →
   alloc → `memcpy` → dealloc pipeline for public & private keys (`4 × (384, 375) ≤ (2048, 2048)`),
   and packs `PreKeyRecordOwn`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.KeygenPreKeyOps

open Arm64 (USER_VA_LIMIT leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails AbiSpec AbiCallOk Reaches StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  sepExists_intro sepExists_elim sepExists_mono sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_assoc pure_sepConj_intro_left pure_sepConj_elim_left bupd_intro bupd_frame_r
  sepExists_sepConj_right
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngDepsIfaceAt MallocngBlock MallocngHeapPAt MallocngCodeRodataCtx
  mkMallocngIfaceGib2 maxHeapPhysInit maxMallocReqAt maxMallocReqAt_gib2
  metaShiftGuardAt metaShiftGuardAt_gib2 mallocAtom
  mallocOpenPoolStepSpecAt mallocImplSlottedOpenSpecAt mallocImplSlottedOpenIdSpecAt
  mmapOpenHeapSepAt allocMetaStateSepAt mmapOpenHeapSepAt_to_heapPAt
  malloc_wrap_sym_ok libc_malloc_impl_slotted_open_ok_at
  freeBlockBudgetSpec freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
)
open VerifiedLibraries.Mallocng.Pure (
  MMAP_THRESHOLD MallocngStateInv GroupDesc mallocPhysCost mallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rdlAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom rust_alloc_shim_tail_jump26_sym_ok
)
open CryptoGames.LibsignalSession (PublicKey PrivateKey KeyPair SignalProtocolError djbType)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom)
open LibsignalBinary.Generated.Protocol (
  rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom
  rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord isSpeCopyTag SpeMatchesModel
  SignalProtocolErrorValOwn SignalProtocolErrorOwn ResultNeg2Own
  RustVecU8Own PublicKeyAt PrivateKeyAt KeyPairAt PreKeyRecordOwn
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn CurvePubKeyResultOwn
  publicKeyDeserializeSym publicKeyDeserializeSpec
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  public_key_deserialize_sym_ok publicKeySerializeSym privateKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (
  DeserPoolBPred deserPoolPred_pe_se_floor deserPoolPred_alloc_slotted
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserPoolHeap DeserHeap0 deserHeap0_mono mkDeserPoolIface mkDeserPoolIface_ctx
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (mallocCost_le_floor_add_pool)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  preKeyRecordNewSym preKeyRecordPublicKeySym
  preKeyRecordNewAtom preKeyRecordPublicKeyAtom
  ProtocolKeygenPlacement ProtocolKeygenLoadedCtx
  PREKEY_NEW_POOL_PHYS PREKEY_NEW_POOL_SLOTS6400
  preKeyRecordNewDeserSpec preKeyRecordPublicKeySpec
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30

/-! ## 1. Shared Low-Level Byte, Slice, & `PreKeyRecord` Helpers -/

private theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len →
      Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

private theorem reaches_demote_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (len : Nat) {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = len)
    (hk : Reaches onExit pc (ptsToUninit addr len ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.mono_pre hperm
    (Reaches.bupd_left
      (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl)
        (bupd_frame_r _ R)) hk)

private theorem trunc8_zero : BitVec.truncate 8 0#64 = 0#8 := rfl
private theorem zext64_trunc8 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by
  revert b; decide
private theorem trunc8_and_mask (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 ([b].getD 0 0#8) &&& 1095216660735#64))) = b := by
  revert b; decide
private theorem trunc32_zext64 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by
  bv_omega
private theorem trunc16_zext64 (w : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 w) = w := by
  bv_omega
private theorem le16_w16 (b0 b1 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes16 (Arm64.word16OfBytesLE (b0 :: b1 :: rest) 0) = [b0, b1] :=
  AtomSep.Pure.leBytes16_word16OfBytesLE (xs := b0 :: b1 :: rest) (off := 0) (by simp)
private theorem le32_w32 (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes32 (Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0) = [b0, b1, b2, b3] :=
  AtomSep.Pure.leBytes32_word32OfBytesLE (xs := b0 :: b1 :: b2 :: b3 :: rest) (off := 0) (by simp)
private theorem le64_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] :=
  AtomSep.Pure.leBytes64_word64OfBytesLE
    (xs := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (off := 0) (by simp)
private theorem len_leBytes64 (w : BitVec 64) : (Arm64.leBytes64 w).length = 8 := rfl

local macro "norm_slice" : tactic => `(tactic|
  (try conv in (ptsTo _ .full (AtomSep.Pure.writeSlice _ _ _)) =>
    arg 3
    (conv =>
      arg 3
      dsimp only [AtomSep.Pure.readSlice, List.drop, List.take]
      (try simp only [trunc8_zero, trunc32_zext64, trunc16_zext64, zext64_trunc8, trunc8_and_mask,
        le16_w16, le32_w32, le64_w64, List.cons_append, List.nil_append]))
    dsimp only [AtomSep.Pure.writeSlice, List.length_cons, List.length_nil, List.drop, List.take,
      List.cons_append, List.nil_append]))

private theorem list_len32_expand {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

private theorem ptsToU64_pair_dq (addr : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 64) :
    (ptsToU64 addr dq v0 ∗ ptsToU64 (addr + 8#64) dq v1) =
      ptsTo addr dq (leBytes64 v0 ++ leBytes64 v1) := by
  have h := ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by simp)
  rw [show (leBytes64 v0).length = 8 by simp] at h
  exact h.symm

private def VecU8TailOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
  (if cap = 0 then emp
   else if dq = .full then
     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
   else emp)

private theorem rustVecU8_expose (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧
          bs.length < 2 ^ 63 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo bufPtr dq bs ∗
        VecU8TailOwn block hdrPtr bufPtr dq cap bs := by
  dsimp only [RustVecU8Own, VecU8TailOwn]
  refine sepExists_mono fun cap => sepExists_mono fun bufPtr => ?_
  refine pure_sepConj_elim_left fun ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ => ?_
  have hpair := ptsToU64_pair_dq (hdrPtr + 8#64) dq bufPtr (BitVec.ofNat 64 bs.length)
  simp only [BitVec.add_assoc] at hpair
  refine pure_sepConj_intro_left ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap, by omega, by omega⟩ ?_
  by_cases hc : cap = 0
  · subst hc
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hbsCap)
    subst hbs0; simp only [↓reduceIte, ptsTo_nil]; rw [← hpair]; sep_perm
  · simp only [hc, ↓reduceIte]; rw [← hpair]; sep_perm

private theorem rustVecU8_repack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8))
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hbsCap : bs.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (hbufNe : bufPtr ≠ 0#64) (hbufCap : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr dq bs ∗ VecU8TailOwn block hdrPtr bufPtr dq cap bs) ⊢
      RustVecU8Own block hdrPtr dq bs := by
  have hpair := ptsToU64_pair_dq (hdrPtr + 8#64) dq bufPtr (BitVec.ofNat 64 bs.length)
  simp only [BitVec.add_assoc] at hpair
  rw [← hpair]; dsimp only [RustVecU8Own, VecU8TailOwn]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ ?_
  by_cases hc : cap = 0
  · subst hc
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hbsCap)
    subst hbs0; simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem preKeyRecordOwn_intro (block : BitVec 64 → Nat → SepProp)
    (recPtr : BitVec 64) (dqRec : Dfrac) (pubBs privBs : List (BitVec 8))
    (preKeyId : BitVec 32) (recPad : List (BitVec 8))
    (hrec56 : recPtr.toNat + 56 ≤ 2 ^ 64) (hrecPad : recPad.length = 4) :
    (RustVecU8Own block recPtr dqRec pubBs ∗
     RustVecU8Own block (recPtr + 24#64) dqRec privBs ∗
     ptsToU32 (recPtr + 48#64) dqRec preKeyId ∗
     ptsTo (recPtr + 52#64) dqRec recPad) ⊢
    PreKeyRecordOwn block recPtr dqRec pubBs privBs preKeyId := by
  unfold PreKeyRecordOwn
  refine Entails.trans ?_ (sepExists_intro _ recPad)
  exact pure_sepConj_intro_left ⟨hrec56, hrecPad⟩ Entails.rfl

private theorem spe_copy_err_intro {block : BitVec 64 → Nat → SepProp} {P : SepProp}
    {ptr ptr16 : BitVec 64} {w1 w2 : BitVec 64} {mid32 : List (BitVec 8)}
    (tag : Nat) {err : SignalProtocolError}
    (hp : P ⊢ ptsTo ptr .full (leBytes64 w1 ++ leBytes64 w2) ∗ ptsTo ptr16 .full mid32)
    (hp16 : ptr16 = ptr + 16#64) (hptr : ptr.toNat + 48 ≤ 2 ^ 64)
    (hw1 : w1 = speTagBaseWord + BitVec.ofNat 64 tag) (htag : isSpeCopyTag tag = true)
    (hm : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (hne : tag ≠ 23) (hmid : mid32.length = 32) :
    P ⊢ SignalProtocolErrorOwn block ptr .full err := by
  refine Entails.trans hp ?_
  subst hp16 hw1; dsimp only [SignalProtocolErrorOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w2 ++ mid32)))
  refine pure_sepConj_intro_left (hm _ (fun _ h => by injection h with h'; exact hne h')) ?_
  dsimp only [SignalProtocolErrorValOwn, ptsToU64]
  refine pure_sepConj_intro_left ⟨hptr, htag, by simp [Arm64.leBytes64, hmid]⟩ ?_
  rw [ptsTo_append (by simp), len_leBytes64, ptsTo_append (bs1 := leBytes64 w2) (by simp [hmid]),
    len_leBytes64, BitVec.add_assoc]
  sep_cancel

private theorem publicKeyDeserialize_cases (bs : List (BitVec 8)) :
    (∃ pk, PublicKey.deserialize bs = .ok pk) ∨
      PublicKey.deserialize bs = .error .noKeyTypeIdentifier ∨
      (∃ t, PublicKey.deserialize bs = .error (.badKeyType t)) ∨
      (∃ n, PublicKey.deserialize bs = .error (.badKeyLength n)) := by
  unfold PublicKey.deserialize; cases bs with
  | nil => exact Or.inr (Or.inl rfl)
  | cons b0 rest =>
    by_cases hb0 : b0 = djbType
    · subst hb0; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases h32 : 32 ≤ rest.length
      · simp only [h32, ↓reduceDIte]; exact Or.inl ⟨_, rfl⟩
      · simp only [h32, ↓reduceDIte]; exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
    · simp only [ne_eq, hb0, not_false_eq_true, ↓reduceIte]
      exact Or.inr (Or.inr (Or.inl ⟨b0, rfl⟩))

private theorem uninit_48_ok {p : BitVec 64} :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 32 ∗ ptsToUninit (p + 40#64) 8) := by
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 32) (n := 8) (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem uninit_48_err {p : BitVec 64} :
    ptsToUninit p 48 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 32) :=
  ptsToUninit_add (addr := p) (m := 16) (n := 32) (by decide)

private theorem uninit_40_e0 {p : BitVec 64} :
    ptsToUninit p 40 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 8 ∗
        ptsToUninit (p + 16#64) 24) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 39) (by decide),
      ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 32) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 8) (n := 24) (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem uninit_40_e1 {p : BitVec 64} :
    ptsToUninit p 40 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 2 ∗
        ptsToUninit (p + 10#64) 30) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 39) (by decide),
      ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 32) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 2) (n := 30) (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem uninit_40_e2 {p : BitVec 64} :
    ptsToUninit p 40 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 8 ∗
        ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 16) := by
  rw [ptsToUninit_add (addr := p) (m := 1) (n := 39) (by decide),
      ptsToUninit_add (addr := p + 1#64) (m := 7) (n := 32) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := p + 1#64 + 7#64 + 8#64) (m := 8) (n := 16) (by decide)]
  simp only [BitVec.add_assoc]; rfl

/-! ## 2. `PreKeyRecord::new` (`DeserHeap0`) -/

private theorem leBytes128_lo32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) = bs.take 16 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp

private theorem leBytes128_hi32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 16) = bs.drop 16 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [h])]

private theorem leBytes128_pair32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [leBytes128_lo32 h, leBytes128_hi32 h, List.take_append_drop]

private theorem uninit_56_new {p : BitVec 64} :
    ptsToUninit p 56 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
        ptsToUninit (p + 48#64) 4 ∗ ptsToUninit (p + 52#64) 4) := by
  rw [ptsToUninit_add (addr := p) (m := 16) (n := 40) (by decide),
      ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 24) (by decide),
      ptsToUninit_add (addr := p + 16#64 + 16#64) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := p + 16#64 + 16#64 + 16#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem uninit_24_u64 {p : BitVec 64} :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem rustVecU8_full_intro (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen_ne : bs.length ≠ 0) (hlen63 : bs.length < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢
    RustVecU8Own block hdrPtr .full bs := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [hlen_ne, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  refine pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, hlen63, hbuf_ne, hbuf_bnd⟩ ?_
  sep_frame

private theorem malloc_deserHeap0_slotted_req_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat)
    (hr_lt : req < MMAP_THRESHOLD)
    (hp_rem : poolAllocPhys req ≤ remPhys) (hs_rem : poolAllocSlots6400 req ≤ remSlots6400) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocOpenPoolStepSpecAt .gib2 (· = req)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req))
        (MallocngBlock γ) 896) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hm (by
      change MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps).Ctx
        auxvPtr pairs randPtr rand16 secureByte ⊢ _
      unfold MallocngCodeRodataCtx; sep_frame)
  refine malloc_wrap_sym_ok hplM hcode_wrap ?_
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocOpenPoolStepSpecAt]
  refine Reaches.assert_pure
    (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ maxMallocReqAt .gib2 ∧ rb0.x0.toNat = req)
    (by sep_frame) fun ⟨hreq1, _, hreq_eq⟩ => ?_
  conv => lhs; unfold DeserHeap0 DeserPoolHeap MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
        0 + pe ≤ maxHeapPhysInit .gib2 ∧
      DeserPoolBPred gid0 ma0 m0 0 0 (paFloor + remPhys) (6400 * saFloor + remSlots6400)
        st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap0, hP⟩ => ?_
  have hlt : rb0.x0.toNat < MMAP_THRESHOLD := hreq_eq ▸ hr_lt
  obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hP
  obtain ⟨hmp, hms⟩ := mallocCost_le_floor_add_pool hreq1
  have hpcost : mallocPhysCost rb0.x0.toNat ≤ pe := by subst hreq_eq; omega
  have hscost : mallocSlotsCost rb0.x0.toNat ≤ se := by subst hreq_eq; omega
  have hcap : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
      pe ≤ maxHeapPhysInit .gib2 := by omega
  have hopen := libc_malloc_impl_slotted_open_ok_at (vg := .gib2) (γ := γ) hplM
    (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps) hm st retiredIds pe se 896 false (by decide)
    rb0 896 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [mallocImplSlottedOpenSpecAt, mallocImplSlottedOpenIdSpecAt]
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    simp only [Nat.zero_add]
    have hm25 : metaShiftGuardAt .gib2 st 25 := by simp only [metaShiftGuardAt_gib2]
    have hp_in : 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < MMAP_THRESHOLD ∧
        MallocngStateInv st ∧ mallocPhysCost rb0.x0.toNat ≤ pe ∧
        mallocSlotsCost rb0.x0.toNat ≤ se ∧
        4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit .gib2 ∧
        metaShiftGuardAt .gib2 st 25 :=
      ⟨hreq1, hlt, hinv, hpcost, hscost, hcap, hm25⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [mallocImplSlottedOpenSpecAt]
    refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
    have hQ'' : DeserPoolBPred gid0 ma0 m0 0 0
        (paFloor + (remPhys - poolAllocPhys req))
        (6400 * saFloor + (remSlots6400 - poolAllocSlots6400 req)) st'' 0 physRem 0 slotsRem := by
      subst hreq_eq
      have h1 := deserPoolPred_alloc_slotted hreq1 hlt
        (show poolAllocPhys rb0.x0.toNat ≤ paFloor + remPhys by omega)
        (show poolAllocSlots6400 rb0.x0.toNat ≤ 6400 * saFloor + remSlots6400 by omega)
        hinv (by simpa [DeserPoolBPred] using hP) hstep
      simpa [DeserPoolBPred,
        show paFloor + remPhys - poolAllocPhys rb0.x0.toNat =
          paFloor + (remPhys - poolAllocPhys rb0.x0.toNat) by omega,
        show 6400 * saFloor + remSlots6400 - poolAllocSlots6400 rb0.x0.toNat =
          6400 * saFloor + (remSlots6400 - poolAllocSlots6400 rb0.x0.toNat) by omega] using h1
    have hfold : mmapOpenHeapSepAt .gib2 γ pl st'' retiredIds physRem slotsRem ⊢
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req) := by
      simpa only [DeserHeap0, DeserPoolHeap, Nat.zero_add] using
        mmapOpenHeapSepAt_to_heapPAt (pa := 0) (pe := physRem) (sa := 0) (se := slotsRem)
          hstep.1 (by simpa only [Nat.add_zero] using hstep.2.1) hQ''
    refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ hfold)

private def rdlAllocDeserSlottedSpec (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 896
  pre := fun rb =>
    ⌜rb.x0.toNat = req ∧ 1 ≤ req ∧ req < MMAP_THRESHOLD ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req ∧
      poolAllocPhys req ≤ remPhys ∧ poolAllocSlots6400 req ≤ remSlots6400⌝ ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + req ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ MallocngBlock γ rb'.x0 req ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req)

private #derive_abi_frames rdlAllocDeserSlottedSpec

attribute [local simp] rdlAllocDeserSlottedSpec_frameX16 rdlAllocDeserSlottedSpec_frameX30

private theorem rust_alloc_deserHeap0_slotted_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocDeserSlottedSpec γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400) := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hplR.ven_rdl_alloc
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlAllocSym)
    hplR.sym_rust_alloc hshim (by decide) (by decide) (by decide) hplR.ven_rust_alloc ?_
  rw [hplR.sym_rdl_alloc]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rdlAllocDeserSlottedSpec]
  refine Reaches.mono_pre (P' :=
      ⌜rb.x0.toNat = req ∧ 1 ≤ req ∧ req < MMAP_THRESHOLD ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req ∧
        poolAllocPhys req ≤ remPhys ∧ poolAllocSlots6400 req ≤ remSlots6400⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 896 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400))
    (by sep_perm) (Reaches.pure_left fun ⟨hreq, h1, hlt, hal16, halReq, hpa, hsa⟩ => ?_)
  subst hreq
  sym_steps; sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps; sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps
      have hmax_gib2 : rb.x0.toNat ≤ maxMallocReqAt .gib2 := by
        rw [maxMallocReqAt_gib2]; unfold MMAP_THRESHOLD at hlt; omega
      have hmalloc := malloc_deserHeap0_slotted_req_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
        secureByte γ hm gid0 ma0 m0 paFloor saFloor rb.x0.toNat remPhys remSlots6400 hlt hpa hsa
      sym_call hmalloc

private def pubKeySerDeserSlottedSpec (γ : GName) (pl : LinkPlacement)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 32 + 896
  pre := fun rb =>
    ⌜rb.x0 = pkPtr ∧ poolAllocPhys 33 ≤ remPhys ∧ poolAllocSlots6400 33 ≤ remSlots6400⌝ ∗
    PublicKeyAt pkPtr dqPk pk ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ rb' =>
    PublicKeyAt pkPtr dqPk pk ∗
    BoxSliceRegsOwn (MallocngBlock γ) rb'.x0 rb'.x1 pk.serialize ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 33) (remSlots6400 - poolAllocSlots6400 33)

private #derive_abi_frames pubKeySerDeserSlottedSpec

attribute [local simp] pubKeySerDeserSlottedSpec_frameX16 pubKeySerDeserSlottedSpec_frameX30

private theorem public_key_serialize_deser_slotted_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
      (pubKeySerDeserSlottedSpec γ pl pkPtr dqPk pk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [show pl.symAddr publicKeySerializeSym = _ from hplP.sym_25]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v10 := hplP.no_veneers
    rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id 0x10
  have v1c := hplP.no_veneers
    rNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serializeAtom.id 0x1c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have halloc := rust_alloc_deserHeap0_slotted_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 33 remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [pubKeySerDeserSlottedSpec, PublicKeyAt]
  sym_open_inv as ⟨hx0, hphys, hslots, hpk32⟩
  subst hx0
  sym_stack_alloc 32
  stack_frame split (rb.sp - 32#64) [16, 8, 8]
  sym_steps
  sym_call hshim
  sym_steps
  have hpure_alloc :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 33#64)).toNat = 33 ∧ 1 ≤ 33 ∧ 33 < MMAP_THRESHOLD ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 33 ∧
      poolAllocPhys 33 ≤ remPhys ∧ poolAllocSlots6400 33 ≤ remSlots6400 :=
    ⟨by decide, by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc
  sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
  sym_branch hoom
  · exfalso; simp [hbuf_ne] at hoom
  · have hpk_len : pk.bytes.toList.length = 32 := pk.bytes.toList_length
    have huninit33 : ∀ p : BitVec 64,
        ptsToUninit p 33 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 16 ∗ ptsToUninit (p + 17#64) 16) := fun p => by
      rw [ptsToUninit_add (addr := p) (m := 1) (n := 32) (by decide),
          ptsToUninit_add (addr := p + 1#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc]; rfl
    rw [huninit33]
    sym_steps
    have h5b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 5#64)) = 5#8 := rfl
    rw [leBytes128_lo32 hpk_len, leBytes128_hi32 hpk_len, h5b]
    have hjoin_ser : ∀ p : BitVec 64, p.toNat + 33 ≤ 2 ^ 64 →
        (ptsTo p .full [5#8] ∗ ptsTo (p + 1#64) .full (pk.bytes.toList.take 16) ∗
          ptsTo (p + 17#64) .full (pk.bytes.toList.drop 16)) = ptsTo p .full pk.serialize := by
      intro p hp
      have l1 : (pk.bytes.toList.take 16).length = 16 := by simp [hpk_len]
      have hser : pk.serialize = [5#8] ++ (pk.bytes.toList.take 16 ++ pk.bytes.toList.drop 16) := by
        simp [PublicKey.serialize, djbType, List.take_append_drop]
      rw [hser, ptsTo_append (by simp [hpk_len] at hp ⊢), List.length_singleton,
          ptsTo_append (by simp [hpk_len] at hp ⊢), l1]
      simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq (hjoin_ser rb_ret.x0 (by omega))]
    stack_frame join (rb.sp - 32#64)
    sym_stack_free
    dsimp only [BoxSliceRegsOwn]
    have hser_len : pk.serialize.length = 33 := by simp [PublicKey.serialize, hpk_len]
    simp only [hser_len, show ¬(33 = 0) by decide, ↓reduceIte]
    sym_ret

private def privKeySerDeserSlottedSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 32 + 896
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = skPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      poolAllocPhys 32 ≤ remPhys ∧ poolAllocSlots6400 32 ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    PrivateKeyAt skPtr dqSk sk ∗
    (∃ₛ privBuf : BitVec 64,
      ⌜privBuf ≠ 0#64 ∧ privBuf.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full 32#64 ∗ ptsToU64 (sretPtr + 8#64) .full privBuf ∗
      ptsToU64 (sretPtr + 16#64) .full 32#64 ∗
      ptsTo privBuf .full sk.bytes.toList ∗ MallocngBlock γ privBuf 32) ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 32) (remSlots6400 - poolAllocSlots6400 32)

private #derive_abi_frames privKeySerDeserSlottedSpec

attribute [local simp] privKeySerDeserSlottedSpec_frameX16 privKeySerDeserSlottedSpec_frameX30

private theorem private_key_serialize_deser_slotted_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr privateKeySerializeSym) ctx
      (privKeySerDeserSlottedSpec γ pl sretPtr skPtr dqSk sk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [show pl.symAddr privateKeySerializeSym = _ from hplP.sym_37]
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have v14 := hplP.no_veneers
    rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id 0x14
  have v20 := hplP.no_veneers
    rNvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB5_10PrivateKey9serializeAtom.id 0x20
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have halloc := rust_alloc_deserHeap0_slotted_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 32 remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [privKeySerDeserSlottedSpec, PrivateKeyAt]
  sym_open_inv as ⟨hx8, hx0, hsret24, hphys, hslots, hsk32⟩
  subst hx8 hx0
  sym_stack_alloc 32
  stack_frame split (rb.sp - 32#64) [16, 16]
  sym_steps
  sym_call hshim
  sym_steps
  have hpure_alloc :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 ∧ 1 ≤ 32 ∧ 32 < MMAP_THRESHOLD ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 32 ∧
      poolAllocPhys 32 ≤ remPhys ∧ poolAllocSlots6400 32 ≤ remSlots6400 :=
    ⟨by decide, by decide, by decide, by decide, by decide, hphys, hslots⟩
  sym_call halloc
  sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bnd⟩
  sym_branch hoom
  · exfalso; simp [hbuf_ne] at hoom
  · have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
    rw [ptsToUninit_add (addr := rb.x8) (m := 16) (n := 8) (by decide)]
    sym_steps
    have h32w : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := rfl
    rw [leBytes128_pair32 hsk_len, h32w]
    have hsret_split : ∀ b : BitVec 64,
        ptsTo rb.x8 .full (leBytes64 32#64 ++ leBytes64 b) =
          (ptsToU64 rb.x8 .full 32#64 ∗ ptsToU64 (rb.x8 + 8#64) .full b) := fun b => by
      rw [ptsTo_append (by simp)]; simp only [len_leBytes64]; rfl
    rw [hsret_split]
    stack_frame join (rb.sp - 32#64)
    sym_stack_free
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [ptsToU64]
    sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ rb_ret.x0)
    sep_cancel

private def freeDeserSlottedSpec (γ : GName) (pl : LinkPlacement)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 1680
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

private #derive_abi_frames freeDeserSlottedSpec

attribute [local simp] freeDeserSlottedSpec_frameX16 freeDeserSlottedSpec_frameX30

private theorem rust_dealloc_deserHeap0_slotted_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (ptr : BitVec 64) (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (href0 : freePhysRefund req = 0) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeDeserSlottedSpec γ pl ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let mD := mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400
  have hmD : ctx ⊢ mD.Ctx := by
    dsimp only [mD]; rw [mkDeserPoolIface_ctx]; exact hm
  have h := rust_dealloc_block_in_runtime_ctx (onExit := onExit) mD ptr req 0 0 hplR hrt hmD
  simpa only [freeBlockBudgetSpec, freeDeserSlottedSpec, mD, mkDeserPoolIface, DeserHeap0,
    href0, Nat.add_zero] using h

/-- Pooled `PreKeyRecord::new` atom contract on `DeserHeap0` (`C05`). -/
theorem pre_key_record_new_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr kpPtr : BitVec 64) (dqKp : Dfrac) (preKeyId : BitVec 32) (kp : KeyPair)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordNewAtom.id) ctx
      (preKeyRecordNewDeserSpec γ pl sretPtr kpPtr dqKp preKeyId kp
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded preKeyRecordNewAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have v2c := hplK.no_veneers preKeyRecordNewAtom.id 0x2c
  have v50 := hplK.no_veneers preKeyRecordNewAtom.id 0x50
  have v60 := hplK.no_veneers preKeyRecordNewAtom.id 0x60
  have v74 := hplK.no_veneers preKeyRecordNewAtom.id 0x74
  have v84 := hplK.no_veneers preKeyRecordNewAtom.id 0x84
  have v90 := hplK.no_veneers preKeyRecordNewAtom.id 0x90
  have vcc := hplK.no_veneers preKeyRecordNewAtom.id 0xcc
  have vdc := hplK.no_veneers preKeyRecordNewAtom.id 0xdc
  have vf0 := hplK.no_veneers preKeyRecordNewAtom.id 0xf0
  have v104 := hplK.no_veneers preKeyRecordNewAtom.id 0x104
  have hp33 : poolAllocPhys 33 = 384 := by decide
  have hs33 : poolAllocSlots6400 33 = 375 := by decide
  have hp32 : poolAllocPhys 32 = 384 := by decide
  have hs32 : poolAllocSlots6400 32 = 375 := by decide
  have hpk_ser_len : kp.publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize, kp.publicKey.bytes.toList_length]
  have hsk_len : kp.privateKey.bytes.toList.length = 32 := kp.privateKey.bytes.toList_length
  let rp1 := remPhys - poolAllocPhys 33
  let rs1 := remSlots6400 - poolAllocSlots6400 33
  let rp2 := rp1 - poolAllocPhys 33
  let rs2 := rs1 - poolAllocSlots6400 33
  let rp3 := rp2 - poolAllocPhys 32
  let rs3 := rs2 - poolAllocSlots6400 32
  let rp4 := rp3 - poolAllocPhys 32
  let rs4 := rs3 - poolAllocSlots6400 32
  have hpubSer := public_key_serialize_deser_slotted_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hplP hcore hrt hm kpPtr dqKp kp.publicKey
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have halloc33 := rust_alloc_deserHeap0_slotted_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 33 rp1 rs1
  have hcpy33 := memcpy_in_rt (onExit := onExit) .full kp.publicKey.serialize hplP hrt
  have hprivSer := fun (spSret : BitVec 64) =>
    private_key_serialize_deser_slotted_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hplR hplP hcore hrt hm spSret (kpPtr + 32#64) dqKp kp.privateKey
      gid0 ma0 m0 paFloor saFloor rp2 rs2
  have halloc32 := rust_alloc_deserHeap0_slotted_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor 32 rp3 rs3
  have hcpy32 := memcpy_in_rt (onExit := onExit) .full kp.privateKey.bytes.toList hplP hrt
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [preKeyRecordNewDeserSpec, KeyPairAt]
  sym_open_inv as ⟨hx8, hwid, hx1, hsret56, hremP, hremS, _hkp64⟩
  subst hx8 hx1
  have hpp_ge : PREKEY_NEW_POOL_PHYS = 2048 := rfl
  have hps_ge : PREKEY_NEW_POOL_SLOTS6400 = 2048 := rfl
  sym_stack_alloc 112
  stack_frame split (rb.sp - 112#64) [8, 24, 16, 16, 16, 16, 16]
  sym_steps
  have hpubSer_pre : poolAllocPhys 33 ≤ remPhys ∧ poolAllocSlots6400 33 ≤ remSlots6400 := by omega
  sym_call hpubSer
  dsimp only [BoxSliceRegsOwn]
  simp only [hpk_ser_len, show ¬(33 = 0) by decide, ↓reduceIte]
  sym_open_inv as ⟨_, hpubTmp_ne, hpubTmp_bnd, hpub_x1⟩
  set pubTmp := rb_ret.x0
  set pubLen := rb_ret.x1
  have hpubLen_eq : pubLen = 33#64 := hpub_x1
  sym_steps
  sym_branch htbz1
  swap
  · exfalso; change (!pubLen.getLsbD 63) = false at htbz1; rw [hpubLen_eq] at htbz1; revert htbz1; decide
  sym_branch hcbz1
  · exfalso; change (pubLen == 0#64) = true at hcbz1; rw [hpubLen_eq] at hcbz1; revert hcbz1; decide
  sym_steps
  sym_call hshim
  sym_steps
  have halloc33_pre :
      pubLen.toNat = 33 ∧ 1 ≤ 33 ∧ 33 < MMAP_THRESHOLD ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 33 ∧
      poolAllocPhys 33 ≤ rp1 ∧ poolAllocSlots6400 33 ≤ rs1 :=
    ⟨by rw [hpubLen_eq]; decide, by decide, by decide, by decide, by decide,
      by dsimp [rp1]; omega, by dsimp [rs1]; omega⟩
  sym_call halloc33
  sym_open_inv as ⟨hpubBuf_ne, _, _, hpubBuf_bnd⟩
  set pubBuf := rb_ret.x0
  sym_branch hoom1
  · exfalso; simp [pubBuf, hpubBuf_ne] at hoom1
  sym_steps
  have hcpy33_pre :
      kp.publicKey.serialize.length = pubLen.toNat ∧
      pubBuf.toNat + pubLen.toNat ≤ 2 ^ 64 ∧
      pubTmp.toNat + pubLen.toNat ≤ 2 ^ 64 :=
    ⟨by rw [hpk_ser_len, hpubLen_eq]; decide, by rw [hpubLen_eq]; simp; omega,
      by rw [hpubLen_eq]; simp; omega⟩
  sym_call hcpy33
  sym_steps
  refine reaches_demote_at pubTmp 33 (by sep_cancel; exact Entails.rfl) hpk_ser_len ?_
  have hdealloc33 := rust_dealloc_deserHeap0_slotted_sym_ok (onExit := onExit)
    hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm
    pubTmp 33 gid0 ma0 m0 paFloor saFloor rp2 rs2 (by decide)
  sym_call hdealloc33
  sym_steps
  have hspSret_bnd : (rb.sp - 112#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hprivSer_pre : poolAllocPhys 32 ≤ rp2 ∧ poolAllocSlots6400 32 ≤ rs2 := by
    dsimp [rp2, rs2, rp1, rs1]; omega
  sym_call (hprivSer (rb.sp - 112#64 + 8#64))
  sym_open_inv as ⟨privTmp, hprivTmp_ne, hprivTmp_bnd⟩
  sym_steps
  sym_call hshim
  sym_steps
  have halloc32_pre :
      (32#64 : BitVec 64).toNat = 32 ∧ 1 ≤ 32 ∧ 32 < MMAP_THRESHOLD ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 32 ∧
      poolAllocPhys 32 ≤ rp3 ∧ poolAllocSlots6400 32 ≤ rs3 :=
    ⟨by decide, by decide, by decide, by decide, by decide,
      by dsimp [rp3, rp2, rp1]; omega, by dsimp [rs3, rs2, rs1]; omega⟩
  sym_call halloc32
  sym_open_inv as ⟨hprivBuf_ne, _, _, hprivBuf_bnd⟩
  set privBuf := rb_ret.x0
  sym_branch hoom2
  · exfalso; simp [privBuf, hprivBuf_ne] at hoom2
  sym_steps
  have hcpy32_pre :
      kp.privateKey.bytes.toList.length = (32#64 : BitVec 64).toNat ∧
      privBuf.toNat + (32#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      privTmp.toNat + (32#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨by rw [hsk_len]; decide, by simp; omega, by simp; omega⟩
  sym_call hcpy32
  sym_steps
  refine reaches_demote_at privTmp 32 (by sep_cancel; exact Entails.rfl) hsk_len ?_
  have hdealloc32 := rust_dealloc_deserHeap0_slotted_sym_ok (onExit := onExit)
    hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm
    privTmp 32 gid0 ma0 m0 paFloor saFloor rp4 rs4 (by decide)
  sym_call hdealloc32
  rw [uninit_56_new]
  refine reaches_mat_uninit (rb.x8 + 52#64) 4 (by sep_cancel; exact Entails.rfl) fun recPad hrecPad => ?_
  sym_steps
  dsimp only [ptsToU64]
  refine reaches_demote_at (rb.sp - 112#64 + 8#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_demote_at (rb.sp - 112#64 + 8#64 + 8#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_demote_at (rb.sp - 112#64 + 8#64 + 16#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  have hj24 : (ptsToUninit (rb.sp - 112#64 + 8#64) 8 ∗
      ptsToUninit (rb.sp - 112#64 + 8#64 + 8#64) 8 ∗
      ptsToUninit (rb.sp - 112#64 + 8#64 + 16#64) 8) =
      ptsToUninit (rb.sp - 112#64 + 8#64) 24 := by
    rw [uninit_24_u64]
  sep_rw [Entails.of_eq hj24]
  stack_frame join (rb.sp - 112#64)
  sym_stack_free
  sym_ret
  have hwid_eq :
      BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0)) = preKeyId := by
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
        BitVec.zero_or, trunc32_zext64, hwid]
  rw [hwid_eq]
  have h32_eq : ptsTo (rb.x8 + 48#64) .full (Arm64.leBytes32 preKeyId) =
      ptsToU32 (rb.x8 + 48#64) .full preKeyId := rfl
  sep_rw [Entails.of_eq h32_eq]
  rw [show leBytes64 pubLen = leBytes64 33#64 by rw [hpubLen_eq]]
  sep_rw [Entails.of_eq (ptsToU64_pair_dq rb.x8 .full 33#64 pubBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_dq (rb.x8 + 16#64) .full 33#64 32#64).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_dq (rb.x8 + 32#64) .full privBuf 32#64).symm]
  have ha24 : rb.x8 + 16#64 + 8#64 = rb.x8 + 24#64 := by bv_omega
  have ha32 : rb.x8 + 24#64 + 8#64 = rb.x8 + 32#64 := by bv_omega
  have ha40 : rb.x8 + 32#64 + 8#64 = rb.x8 + 24#64 + 16#64 := by bv_omega
  rw [ha40, ha24, ← ha32]
  have hpub_vec :
      (ptsToU64 rb.x8 .full 33#64 ∗ ptsToU64 (rb.x8 + 8#64) .full pubBuf ∗
        ptsToU64 (rb.x8 + 16#64) .full 33#64 ∗
        ptsTo pubBuf .full kp.publicKey.serialize ∗ MallocngBlock γ pubBuf 33) ⊢
      RustVecU8Own (MallocngBlock γ) rb.x8 .full kp.publicKey.serialize := by
    simpa only [hpk_ser_len] using
      rustVecU8_full_intro (MallocngBlock γ) rb.x8 pubBuf kp.publicKey.serialize
        (by omega) (by omega) (by omega) hpubBuf_ne (by rw [hpk_ser_len]; omega)
  have hpriv_vec :
      (ptsToU64 (rb.x8 + 24#64) .full 32#64 ∗ ptsToU64 (rb.x8 + 24#64 + 8#64) .full privBuf ∗
        ptsToU64 (rb.x8 + 24#64 + 16#64) .full 32#64 ∗
        ptsTo privBuf .full kp.privateKey.bytes.toList ∗ MallocngBlock γ privBuf 32) ⊢
      RustVecU8Own (MallocngBlock γ) (rb.x8 + 24#64) .full kp.privateKey.bytes.toList := by
    simpa only [hsk_len] using
      rustVecU8_full_intro (MallocngBlock γ) (rb.x8 + 24#64) privBuf kp.privateKey.bytes.toList
        (by bv_omega) (by omega) (by omega) hprivBuf_ne (by rw [hsk_len]; omega)
  sep_rw [hpub_vec]
  sep_rw [hpriv_vec]
  sep_rw [preKeyRecordOwn_intro (MallocngBlock γ) rb.x8 .full
    kp.publicKey.serialize kp.privateKey.bytes.toList preKeyId recPad (by omega) hrecPad]
  have hheap_mono :
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rp4 rs4 ⊢
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - PREKEY_NEW_POOL_PHYS) (remSlots6400 - PREKEY_NEW_POOL_SLOTS6400) :=
    deserHeap0_mono γ pl (by dsimp [rp4, rp3, rp2, rp1]; omega)
      (by dsimp [rs4, rs3, rs2, rs1]; omega)
  sep_rw [hheap_mono]
  refine Entails.trans ?_ (bupd_intro _)
  sep_cancel

/-- Symbol-addressed `PreKeyRecord::new` contract on `DeserHeap0` (`0-sorry` wrapper). -/
theorem pre_key_record_new_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr kpPtr : BitVec 64) (dqKp : Dfrac) (preKeyId : BitVec 32) (kp : KeyPair)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr preKeyRecordNewSym) ctx
      (preKeyRecordNewDeserSpec γ pl sretPtr kpPtr dqKp preKeyId kp
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_pk_rec_new]
  exact pre_key_record_new_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplR hplP hplK hcore hctxK hrt hm sretPtr kpPtr dqKp preKeyId kp
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-! ## 3. `PreKeyRecord::public_key` (Zero-Allocation) -/

private theorem pre_key_record_public_key_ok_case
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (pk : PublicKey) (hdec : PublicKey.deserialize pubBytes = .ok pk) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordPublicKeyAtom.id) ctx
      (preKeyRecordPublicKeySpec block sretPtr selfPtr dqSelf pubBytes privBytes preKeyId) := by
  have hcode : ctx ⊢ CodeAtomLoaded preKeyRecordPublicKeyAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have v20 := hplK.no_veneers preKeyRecordPublicKeyAtom.id 0x20
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [preKeyRecordPublicKeySpec]
  sym_open_inv [PreKeyRecordOwn] as ⟨recPad, hx8, hx0, hsret48, hpubLen63, hrec56, hrecPad⟩
  subst hx8 hx0
  sep_rw [rustVecU8_expose block rb.x0 dqSelf pubBytes]
  sym_open_inv as ⟨pubCap, pubPtr,
    hpub24, hpubCap, hpubCap63, hpubNe, hpubCapBd, hpub63, hpub_bnd⟩
  have hcallee := public_key_deserialize_sym_ok (onExit := onExit)
    (rb.sp - 96#64 + 8#64) pubPtr dqSelf pubBytes hplP hcore hlog hlog_align hlog_bnd
  sym_stack_alloc 96
  stack_frame split (rb.sp - 96#64) [8, 40, 8, 1, 7, 16, 8, 4, 2, 2]
  sym_steps
  have hb_cal : (rb.sp - 96#64 + 8#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
  sym_call hcallee
  rw [hdec]
  dsimp only [CurvePubKeyResultOwn, PublicKeyAt, ResultNeg2Own]
  sym_open_inv as ⟨pad7_in, _, hpad_in, _⟩
  rcases list_len32_expand pk.bytes.toList_length with
    ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
     p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hpk_eq⟩
  rw [hpk_eq, uninit_48_ok]
  have hin33 : (ptsToU8 (rb.sp - 96#64 + 8#64) .full 0#8 ∗
      ptsTo (rb.sp - 96#64 + 8#64 + 1#64) .full
        [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]) =
      ptsTo (rb.sp - 96#64 + 8#64) .full
        [0#8, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] := by
    dsimp only [ptsToU8]
    change _ = ptsTo (rb.sp - 96#64 + 8#64) .full ([0#8] ++
      [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
       p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31])
    rw [ptsTo_append (by simp), List.length_singleton]
  sep_rw [Entails.of_eq hin33]
  refine reaches_mat_uninit (rb.x8 + 40#64) 8 (by sep_cancel; exact Entails.rfl) fun pad8 hpad8 => ?_
  refine reaches_mat_uninit (rb.x8 + 8#64) 32 (by sep_cancel; exact Entails.rfl) fun out32 hout32 => ?_
  rcases list_len32_expand hout32 with
    ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15,
     o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, rfl⟩
  sym_steps to 0x48
  sym_chunk_steps (latch := false) to 0x60; norm_slice
  sym_chunk_steps (latch := false) to 0x68; norm_slice
  sym_chunk_steps (latch := false) to 0x7c; norm_slice
  sym_chunk_steps (latch := false) to 0x84; norm_slice
  sym_chunk_steps (latch := false) to 0x8c; norm_slice
  sym_chunk_steps (latch := false) to 0x9c; norm_slice
  sym_chunk_steps (latch := false) to 0xa0; norm_slice
  sym_chunk_steps (latch := false) to 0xa4; norm_slice
  sym_steps
  refine reaches_demote_at (rb.sp - 96#64 + 8#64) 33 (by sep_cancel; exact Entails.rfl) rfl ?_
  refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 33#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_
  refine reaches_demote_at (rb.sp - 96#64 + 48#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_demote_at (rb.sp - 96#64 + 56#64) 1 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_demote_at (rb.sp - 96#64 + 88#64) 4 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  refine reaches_demote_at (rb.sp - 96#64 + 92#64) 2 (by sep_cancel; exact Entails.rfl) (by simp) ?_
  have hj40 : (ptsToUninit (rb.sp - 96#64 + 8#64) 33 ∗
      ptsToUninit (rb.sp - 96#64 + 8#64 + 33#64) 7) =
      ptsToUninit (rb.sp - 96#64 + 8#64) 40 :=
    (ptsToUninit_add (addr := rb.sp - 96#64 + 8#64) (m := 33) (n := 7) (by decide)).symm
  sep_rw [Entails.of_eq hj40]
  stack_frame join (rb.sp - 96#64); sym_stack_free; sym_ret
  sep_rw [rustVecU8_repack block rb.x0 pubPtr dqSelf pubCap pubBytes hpub24 hpubCap hpubCap63 hpubNe hpubCapBd]
  sep_rw [preKeyRecordOwn_intro block rb.x0 dqSelf pubBytes privBytes preKeyId recPad hrec56 hrecPad]
  refine Entails.trans ?_ (bupd_intro _)
  sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ pad8)
  dsimp only [ptsToU64, resultOkNeg2Word]
  refine pure_sepConj_intro_left ⟨by omega, by decide, hpad8⟩ ?_
  sep_cancel
  bv_omega

/-- Zero-allocation `PreKeyRecord::public_key` atom contract (`C05`). -/
theorem pre_key_record_public_key_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordPublicKeyAtom.id) ctx
      (preKeyRecordPublicKeySpec block sretPtr selfPtr dqSelf pubBytes privBytes preKeyId) := by
  by_cases h_ok : ∃ pk, PublicKey.deserialize pubBytes = .ok pk
  · rcases h_ok with ⟨pk, hdec⟩
    exact pre_key_record_public_key_ok_case block hplP hplK hcore hctxK hlog hlog_align hlog_bnd
      sretPtr selfPtr dqSelf pubBytes privBytes preKeyId pk hdec
  have hcode : ctx ⊢ CodeAtomLoaded preKeyRecordPublicKeyAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have v20 := hplK.no_veneers preKeyRecordPublicKeyAtom.id 0x20
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [preKeyRecordPublicKeySpec]
  sym_open_inv [PreKeyRecordOwn] as ⟨recPad, hx8, hx0, hsret48, hpubLen63, hrec56, hrecPad⟩
  subst hx8 hx0
  sep_rw [rustVecU8_expose block rb.x0 dqSelf pubBytes]
  sym_open_inv as ⟨pubCap, pubPtr,
    hpub24, hpubCap, hpubCap63, hpubNe, hpubCapBd, hpub63, hpub_bnd⟩
  have hcallee := public_key_deserialize_sym_ok (onExit := onExit)
    (rb.sp - 96#64 + 8#64) pubPtr dqSelf pubBytes hplP hcore hlog hlog_align hlog_bnd
  sym_stack_alloc 96
  stack_frame split (rb.sp - 96#64) [8, 40, 8, 1, 7, 16, 8, 4, 2, 2]
  sym_steps
  have hb_cal : (rb.sp - 96#64 + 8#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
  sym_call hcallee
  rcases publicKeyDeserialize_cases pubBytes with ⟨pk, hdec⟩ | hdec | ⟨t, hdec⟩ | ⟨n, hdec⟩
  · exfalso; exact h_ok ⟨pk, hdec⟩
  · rw [hdec]; dsimp only [CurvePubKeyResultOwn, ResultNeg2Own]
    sym_open_inv as ⟨pad7_in, tail24_in, _, hpad_in, htail_in⟩
    rw [uninit_48_err]
    refine reaches_mat_uninit (rb.x8 + 16#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_
    have hle0 : ptsToU64 (rb.sp - 96#64 + 8#64 + 8#64) .full 0#64 =
        ptsTo (rb.sp - 96#64 + 16#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      have h0 : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
      simp only [ptsToU64, h0, BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hle0]
    sym_steps
    dsimp only [ptsToU8]
    refine reaches_demote_at (rb.sp - 96#64 + 8#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_
    refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 1#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_
    refine reaches_demote_at (rb.sp - 96#64 + 16#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_
    refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 16#64) 24 (by sep_cancel; exact Entails.rfl) htail_in ?_
    have hj40 : (ptsToUninit (rb.sp - 96#64 + 8#64) 1 ∗ ptsToUninit (rb.sp - 96#64 + 8#64 + 1#64) 7 ∗
        ptsToUninit (rb.sp - 96#64 + 16#64) 8 ∗ ptsToUninit (rb.sp - 96#64 + 8#64 + 16#64) 24) =
        ptsToUninit (rb.sp - 96#64 + 8#64) 40 := by
      rw [uninit_40_e0]; simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hj40]
    stack_frame join (rb.sp - 96#64); sym_stack_free; sym_ret
    sep_rw [rustVecU8_repack block rb.x0 pubPtr dqSelf pubCap pubBytes hpub24 hpubCap hpubCap63 hpubNe hpubCapBd]
    sep_rw [preKeyRecordOwn_intro block rb.x0 dqSelf pubBytes privBytes preKeyId recPad hrec56 hrecPad]
    refine Entails.trans ?_ (bupd_intro _)
    sep_cancel
    exact spe_copy_err_intro 7 (ptr := rb.x8) (ptr16 := rb.x8 + 16#64) (by sep_cancel)
      rfl hsret48 (by decide) (by decide) (fun _ h => h) (by decide) hmid32
  · rw [hdec]; dsimp only [CurvePubKeyResultOwn, ResultNeg2Own]
    sym_open_inv as ⟨pad7_in, tail30_in, _, hpad_in, htail_in⟩
    rw [uninit_48_err]
    refine reaches_mat_uninit (rb.x8 + 16#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_
    sym_steps
    dsimp only [ptsToU8]
    refine reaches_demote_at (rb.sp - 96#64 + 8#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_
    refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 1#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_
    refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 8#64) 2 (by sep_cancel; exact Entails.rfl) rfl ?_
    refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 10#64) 30 (by sep_cancel; exact Entails.rfl) htail_in ?_
    have hj40 : (ptsToUninit (rb.sp - 96#64 + 8#64) 1 ∗ ptsToUninit (rb.sp - 96#64 + 8#64 + 1#64) 7 ∗
        ptsToUninit (rb.sp - 96#64 + 8#64 + 8#64) 2 ∗ ptsToUninit (rb.sp - 96#64 + 8#64 + 10#64) 30) =
        ptsToUninit (rb.sp - 96#64 + 8#64) 40 := by
      rw [uninit_40_e1]
    sep_rw [Entails.of_eq hj40]
    stack_frame join (rb.sp - 96#64); sym_stack_free; sym_ret
    sep_rw [rustVecU8_repack block rb.x0 pubPtr dqSelf pubCap pubBytes hpub24 hpubCap hpubCap63 hpubNe hpubCapBd]
    sep_rw [preKeyRecordOwn_intro block rb.x0 dqSelf pubBytes privBytes preKeyId recPad hrec56 hrecPad]
    refine Entails.trans ?_ (bupd_intro _)
    sep_cancel
    exact spe_copy_err_intro 8 (ptr := rb.x8) (ptr16 := rb.x8 + 16#64) (by sep_cancel)
      rfl hsret48 (by decide) (by decide) (fun _ h => h) (by decide) hmid32
  · rw [hdec]; dsimp only [CurvePubKeyResultOwn, ResultNeg2Own]
    sym_open_inv as ⟨pad7_in, tail16_in, _, hpad_in, htail_in⟩
    rw [uninit_48_err]
    refine reaches_mat_uninit (rb.x8 + 16#64) 32 (by sep_cancel; exact Entails.rfl) fun mid32 hmid32 => ?_
    have hle2 : ptsToU64 (rb.sp - 96#64 + 8#64 + 8#64) .full 2#64 =
        ptsTo (rb.sp - 96#64 + 16#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      have h2 : leBytes64 2#64 = [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
      simp only [ptsToU64, h2, BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hle2]
    sym_steps
    dsimp only [ptsToU8, ptsToU64]
    refine reaches_demote_at (rb.sp - 96#64 + 8#64) 1 (by sep_cancel; exact Entails.rfl) rfl ?_
    refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 1#64) 7 (by sep_cancel; exact Entails.rfl) hpad_in ?_
    refine reaches_demote_at (rb.sp - 96#64 + 16#64) 8 (by sep_cancel; exact Entails.rfl) rfl ?_
    refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 16#64) 8 (by sep_cancel; exact Entails.rfl) (by simp) ?_
    refine reaches_demote_at (rb.sp - 96#64 + 8#64 + 24#64) 16 (by sep_cancel; exact Entails.rfl) htail_in ?_
    have hj40 : (ptsToUninit (rb.sp - 96#64 + 8#64) 1 ∗ ptsToUninit (rb.sp - 96#64 + 8#64 + 1#64) 7 ∗
        ptsToUninit (rb.sp - 96#64 + 16#64) 8 ∗ ptsToUninit (rb.sp - 96#64 + 8#64 + 16#64) 8 ∗
        ptsToUninit (rb.sp - 96#64 + 8#64 + 24#64) 16) =
        ptsToUninit (rb.sp - 96#64 + 8#64) 40 := by
      rw [uninit_40_e2]; simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hj40]
    stack_frame join (rb.sp - 96#64); sym_stack_free; sym_ret
    sep_rw [rustVecU8_repack block rb.x0 pubPtr dqSelf pubCap pubBytes hpub24 hpubCap hpubCap63 hpubNe hpubCapBd]
    sep_rw [preKeyRecordOwn_intro block rb.x0 dqSelf pubBytes privBytes preKeyId recPad hrec56 hrecPad]
    refine Entails.trans ?_ (bupd_intro _)
    sep_cancel
    exact spe_copy_err_intro 9 (ptr := rb.x8) (ptr16 := rb.x8 + 16#64) (by sep_cancel)
      rfl hsret48 (by decide) (by decide) (fun _ h => h) (by decide) hmid32

/-- Symbol-addressed `PreKeyRecord::public_key` contract (`0-sorry` wrapper). -/
theorem pre_key_record_public_key_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32) :
    AbiCallOk onExit (pl.symAddr preKeyRecordPublicKeySym) ctx
      (preKeyRecordPublicKeySpec block sretPtr selfPtr dqSelf pubBytes privBytes preKeyId) := by
  rw [hplK.sym_pk_rec_public_key]
  exact pre_key_record_public_key_atom_ok block hplP hplK hcore hctxK hlog hlog_align hlog_bnd
    sretPtr selfPtr dqSelf pubBytes privBytes preKeyId

end LibsignalBinary.Proofs.Protocol.KeygenPreKeyOps
