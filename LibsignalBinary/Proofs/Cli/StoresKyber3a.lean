/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresKyber1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import GeneratedLean.CliAtoms

/-!
# `KyberPreKeyFiles::mark_kyber_pre_key_used::{closure#0}` Spec, Helpers, & Loop (`Cli.StoresKyber3a`)

Defines `markKyberPreKeyUsedPollSpec` (`279i`) and proves `sret48` packing, `.rodata` overlap,
`reaches_mark_028_to_058`, and `reaches_chunk37_loop` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresKyber3a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches ReachesAt regsOwn fdCredit fsEntries ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_zero ptsToUninit_add sepExists_intro pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec_frameX16 bcmpSpec_frameX30 openatCap)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word speTagBaseWord isSpeStringTag PublicKeyAt SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_length_pos)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn reaches_bind_framed reaches_forget_ptsTo ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS DIR_GET_PHYS DIR_GET_SLOTS baseKeysSuffixBytes DirValidRead dirGetOpt dirUpsert hasChunk37 PollReadyUnitResultOwn BoxedFuture32MarkKyberOwn decimalSpec_frameX16 decimalSpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (mov_w_id leBytes64_word64_exact ptsToU32_pair_eq split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (reaches_init_u64 reaches_init_u128)
open LibsignalBinary.Proofs.Cli.StoresKyber1 (markKyberPreKeyUsedPollAtom reusedBaseKeyBytes malformedFileBytes)

attribute [local simp] bcmpSpec_frameX16 bcmpSpec_frameX30 decimalSpec_frameX16 decimalSpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30

/-! ## 1. Specification & Budget Constants -/

@[expose] def MARK_KYBER_AUX_PHYS : Nat := 2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + 6 * IO_STEP_PHYS
@[expose] def MARK_KYBER_AUX_SLOTS : Nat := 2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + 6 * IO_STEP_SLOTS

@[expose] def markKyberUsedRes (entries : FsPath → Option FsEntry) (dirBytes0 dirBytes1 : List (BitVec 8))
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (id signedId : BitVec 32) (baseKey : PublicKey) :
    Bool × List (List (BitVec 8) × List (BitVec 8)) × List (List (BitVec 8) × List (BitVec 8)) :=
  let nm := decimalBytes id.toNat
  match dirGetOpt entries dirBytes0 ch0 nm with
  | none => (false, ch0, ch1)
  | some (_ :: _) => (true, dirUpsert ch0 nm [], ch1)
  | some [] =>
    let bkFile := nm ++ baseKeysSuffixBytes
    match dirGetOpt entries dirBytes1 ch1 bkFile with
    | none => (false, ch0, ch1)
    | some seen =>
      let used := leBytes32 signedId ++ baseKey.serialize
      if seen.length % 37 != 0 then (false, ch0, ch1)
      else if hasChunk37 seen used then (false, ch0, ch1)
      else (true, ch0, dirUpsert ch1 bkFile (seen ++ used))

@[expose] def markKyberPreKeyUsedPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64)
    (dqPath0 dqPath1 dqBk dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (dirBytes0 dirBytes1 : List (BitVec 8)) (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8)))
    (id signedId : BitVec 32) (baseKey : PublicKey) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8848 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let nm := decimalBytes id.toNat
    let grow0 := 48 * rawVecGrowOneCap ch0.length; let grow1 := 48 * rawVecGrowOneCap ch1.length
    let putPhys := Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost grow0) (reallocPhysCost grow1))
    let putSlots := Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost grow0) (reallocSlotsCost grow1))
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
      pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 ∧ pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 ∧
      grow0 ≤ MAX_MALLOC_REQ ∧ grow1 ≤ MAX_MALLOC_REQ ∧
      DirValidRead entries dirBytes0 ch0 nm ∧ DirValidRead entries dirBytes1 ch1 (nm ++ baseKeysSuffixBytes) ∧
      MARK_KYBER_AUX_PHYS + putPhys ≤ physAvail ∧ MARK_KYBER_AUX_SLOTS + putSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 0#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0 ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let grow0 := 48 * rawVecGrowOneCap ch0.length; let grow1 := 48 * rawVecGrowOneCap ch1.length
    let putPhys := Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost grow0) (reallocPhysCost grow1))
    let putSlots := Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost grow0) (reallocSlotsCost grow1))
    let (ok, ch0', ch1') := markKyberUsedRes entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey
    PollReadyUnitResultOwn m.Block sretPtr ok ∗ BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 1#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0' ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1' ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
    openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (MARK_KYBER_AUX_PHYS + putPhys)) (slotsAvail - (MARK_KYBER_AUX_SLOTS + putSlots))

#derive_abi_frames markKyberPreKeyUsedPollSpec

/-! ## 2. Arithmetic, Byte-Split, `.rodata` Overlap, & `sret48` Packing Helpers -/

@[expose] def SimdCsEq (a b : MachineRegs) : Prop := CalleeSavedPreserved { b with simd := a.simd } b

theorem eq_restore_gpr_cs {rb0 r : MachineRegs} (h : CalleeSavedPreserved rb0 r) :
    r = { r with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23,
      x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } := by
  have h19 := h.x19_eq; have h20 := h.x20_eq; have h21 := h.x21_eq; have h22 := h.x22_eq
  have h23 := h.x23_eq; have h24 := h.x24_eq; have h25 := h.x25_eq; have h26 := h.x26_eq
  have h27 := h.x27_eq; have h28 := h.x28_eq; have h29 := h.x29_eq; have hsp := h.sp_eq
  cases r; dsimp only at *; rw [h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp]

theorem mallocPhysCost_le_two_io_step {req : Nat} (hle : req ≤ 2 * (FILE_CAP + 36)) :
    mallocPhysCost req ≤ 2 * IO_STEP_PHYS := by
  have hfc : FILE_CAP = 2097152 := rfl; have hsp : IO_STEP_PHYS = 2200000 := rfl
  unfold mallocPhysCost; by_cases hlt : req < VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
  · simp only [hlt, ↓reduceIte]; unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega

theorem reallocPhysCost_le_two_io_step {req : Nat} (hle : req ≤ 2 * (FILE_CAP + 36)) :
    reallocPhysCost req ≤ 2 * IO_STEP_PHYS := mallocPhysCost_le_two_io_step hle

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl
private theorem readSlice_leBytes32_pair (a b : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8 = leBytes32 a ++ leBytes32 b := by unfold AtomSep.Pure.readSlice Arm64.leBytes32; rfl
theorem ldp32_pair_fst (a b : BitVec 32) : word32OfBytesLE (AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8) 0 = a := by rw [readSlice_leBytes32_pair]; simp
theorem ldp32_pair_snd (a b : BitVec 32) : word32OfBytesLE (AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8) 4 = b := by rw [readSlice_leBytes32_pair]; simp

theorem ptsTo_append_full (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo p .full (bs1 ++ bs2) = (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 bs1.length) .full bs2) :=
  ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) hbnd
theorem ptsTo_leBytes64_pair (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) = (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) := by
  simpa using ptsTo_append_full p (leBytes64 a) (leBytes64 b) (by simp only [leBytes64_len]; decide)
theorem ptsTo_add_assoc (p a b : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo (p + a + b) dq bs = ptsTo (p + (a + b)) dq bs := by rw [BitVec.add_assoc]
theorem bv_add_ofNat (p : BitVec 64) (m n : Nat) :
    (p + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (m + n) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem split_ptsTo_byte (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 1 + n) (_hbnd : 1 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU8 p .full (bs.getD 0 0#8) ∗ ptsTo (p + 1#64) .full (bs.drop 1)) := by
  cases bs with
  | nil => exfalso; simp at hlen; omega
  | cons b rest => simpa [ptsToU8] using ptsTo_append_full p [b] rest (by simp at hlen ⊢; omega)

private theorem split_ptsTo_word16 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 2 + n) (_hbnd : 2 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU16 p .full (word16OfBytesLE bs 0) ∗ ptsTo (p + 2#64) .full (bs.drop 2)) := by
  have hbs := (List.take_append_drop 2 bs).symm
  have hw : leBytes16 (word16OfBytesLE bs 0) = bs.take 2 := by rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append_full p (bs.take 2) (bs.drop 2) (by simp [hlen]; omega)
  unfold ptsToU16; rw [← hbs, show (bs.take 2).length = 2 by simp [hlen], ← hw] at happ; exact happ

private theorem split_ptsTo_word32 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 4 + n) (_hbnd : 4 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsTo (p + 4#64) .full (bs.drop 4)) := by
  have hbs := (List.take_append_drop 4 bs).symm
  have hw : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append_full p (bs.take 4) (bs.drop 4) (by simp [hlen]; omega)
  unfold ptsToU32; rw [← hbs, show (bs.take 4).length = 4 by simp [hlen], ← hw] at happ; exact happ

private theorem getD_drop (bs : List (BitVec 8)) (k : Nat) : (bs.drop k).getD 0 0#8 = bs.getD k 0#8 := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih => cases bs with | nil => simp | cons _ t => exact ih t

theorem ptsTo_split40_unaligned (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsToU8 (p + 24#64) .full (bs.getD 24 0#8) ∗
       ptsToU32 (p + 25#64) .full (word32OfBytesLE (bs.drop 25) 0) ∗ ptsToU16 (p + 29#64) .full (word16OfBytesLE (bs.drop 29) 0) ∗
       ptsToU8 (p + 31#64) .full (bs.getD 31 0#8) ∗ ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word64 p (n := 32) h, split_ptsTo_word64 (p + 8#64) (n := 24) (by simp [h]),
    split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 16) (by simp [h]),
    split_ptsTo_byte (((p + 8#64) + 8#64) + 8#64) (n := 15) (by simp [h]),
    split_ptsTo_word32 ((((p + 8#64) + 8#64) + 8#64) + 1#64) (n := 11) (by simp [h]),
    split_ptsTo_word16 (((((p + 8#64) + 8#64) + 8#64) + 1#64) + 4#64) (n := 9) (by simp [h]),
    split_ptsTo_byte ((((((p + 8#64) + 8#64) + 8#64) + 1#64) + 4#64) + 2#64) (n := 8) (by simp [h])]
  simp only [List.drop_drop, Nat.reduceAdd, getD_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have hw : ptsTo (p + 32#64) .full (bs.drop 32) = ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0) := by
    unfold ptsToU64; rw [leBytes64_word64_exact (xs := bs.drop 32) (by simp [h])]
  rw [hw]

private theorem fuse_tail16_sret32 (p : BitVec 64) {b0 b7 : BitVec 8} {v32 : BitVec 32} {v16 : BitVec 16} {w64 : BitVec 64} :
    (ptsTo (p + 32#64) .full [b0] ∗ ptsTo (p + 33#64) .full (leBytes32 v32) ∗
      ptsTo (p + 37#64) .full (leBytes16 v16) ∗ ptsTo (p + 39#64) .full [b7] ∗ ptsTo (p + 40#64) .full (leBytes64 w64)) ⊢
      ptsTo (p + 32#64) .full (((([b0] ++ leBytes32 v32) ++ leBytes16 v16) ++ [b7]) ++ leBytes64 w64) := by
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 16 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  rw [ptsTo_append_full (p + 32#64) _ (leBytes64 w64) (hb (by simp [leBytes32, leBytes16, leBytes64])),
    show (((([b0] ++ leBytes32 v32) ++ leBytes16 v16) ++ [b7]) : List _).length = 8 from rfl,
    ptsTo_append_full (p + 32#64) _ [b7] (hb (by simp [leBytes32, leBytes16])),
    show ((([b0] ++ leBytes32 v32) ++ leBytes16 v16) : List _).length = 7 from rfl,
    ptsTo_append_full (p + 32#64) _ (leBytes16 v16) (hb (by simp [leBytes32, leBytes16])),
    show ([b0] ++ leBytes32 v32 : List _).length = 5 from rfl,
    ptsTo_append_full (p + 32#64) [b0] (leBytes32 v32) (hb (by simp [leBytes32]))]
  simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem pack_sret48_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {w1 w2 w3 w64 : BitVec 64} {b0 b7 : BitVec 8} {v32 : BitVec 32} {v16 : BitVec 16} (hp : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 resultOkNeg2Word) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full (leBytes64 w2) ∗ ptsTo (p + 24#64) .full (leBytes64 w3) ∗
      ptsTo (p + 32#64) .full [b0] ∗ ptsTo (p + 33#64) .full (leBytes32 v32) ∗
      ptsTo (p + 37#64) .full (leBytes16 v16) ∗ ptsTo (p + 39#64) .full [b7] ∗ ptsTo (p + 40#64) .full (leBytes64 w64)) ⊢
      PollReadyUnitResultOwn block p true := by
  sep_rw [fuse_tail16_sret32 p]
  let t16 := ((([b0] ++ leBytes32 v32) ++ leBytes16 v16) ++ [b7]) ++ leBytes64 w64
  have ht16 : t16.length = 16 := rfl
  let t40 := ((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ t16
  have ha : (ptsTo (p + 8#64) .full (leBytes64 w1) ∗ ptsTo (p + 16#64) .full (leBytes64 w2) ∗
      ptsTo (p + 24#64) .full (leBytes64 w3) ∗ ptsTo (p + 32#64) .full t16) ⊢ ptsTo (p + 8#64) .full t40 := by
    dsimp only [t40]
    rw [ptsTo_append_full (p + 8#64) _ t16 (by simp [ht16]), show ((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3 : List _).length = 24 from rfl,
      ptsTo_append_full (p + 8#64) _ (leBytes64 w3) (by simp), show (leBytes64 w1 ++ leBytes64 w2 : List _).length = 16 from rfl,
      ptsTo_append_full (p + 8#64) (leBytes64 w1) (leBytes64 w2) (by simp), leBytes64_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [ha]; unfold PollReadyUnitResultOwn ptsToU64; simp only [↓reduceIte]
  apply Entails.trans _ (sepExists_intro _ t40); exact pure_sepConj_intro_left ⟨hp, rfl⟩ (by sep_perm)

theorem pack_sret48_with_string (block : BitVec 64 → Nat → SepProp) (p strPtr : BitVec 64)
    (tag : Nat) (strBytes : List (BitVec 8)) {b0 b7 : BitVec 8} {v32 : BitVec 32} {v16 : BitVec 16} {w64 : BitVec 64}
    (hp : p.toNat + 48 ≤ 2 ^ 64) (htag : isSpeStringTag tag = true) (hstr_ne : strBytes.length ≠ 0)
    (hstr_lt : strBytes.length < 2 ^ 63) (hptr_ne : strPtr ≠ 0#64) (hptr_bnd : strPtr.toNat + strBytes.length ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) ∗
      ptsTo (p + 8#64) .full (leBytes64 (BitVec.ofNat 64 strBytes.length)) ∗ ptsTo (p + 16#64) .full (leBytes64 strPtr) ∗
      ptsTo (p + 24#64) .full (leBytes64 (BitVec.ofNat 64 strBytes.length)) ∗ ptsTo strPtr .full strBytes ∗ block strPtr strBytes.length ∗
      ptsTo (p + 32#64) .full [b0] ∗ ptsTo (p + 33#64) .full (leBytes32 v32) ∗
      ptsTo (p + 37#64) .full (leBytes16 v16) ∗ ptsTo (p + 39#64) .full [b7] ∗ ptsTo (p + 40#64) .full (leBytes64 w64)) ⊢
      PollReadyUnitResultOwn block p false := by
  sep_rw [fuse_tail16_sret32 p]
  let t16 := ((([b0] ++ leBytes32 v32) ++ leBytes16 v16) ++ [b7]) ++ leBytes64 w64
  have hvec : (ptsTo (p + 8#64) .full (leBytes64 (BitVec.ofNat 64 strBytes.length)) ∗
      ptsTo (p + 16#64) .full (leBytes64 strPtr) ∗ ptsTo (p + 24#64) .full (leBytes64 (BitVec.ofNat 64 strBytes.length)) ∗
      ptsTo strPtr .full strBytes ∗ block strPtr strBytes.length) ⊢ RustVecU8Own block (p + 8#64) .full strBytes := by
    unfold RustVecU8Own ptsToU64
    apply Entails.trans _ (sepExists_intro _ strBytes.length); apply Entails.trans _ (sepExists_intro _ strPtr)
    simp only [hstr_ne, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, ptsTo_add_assoc, BitVec.reduceAdd]
    have hp8 : (p + 8#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change p.toNat + 8 < _; omega)]; change p.toNat + 8 + 24 ≤ _; omega
    exact pure_sepConj_intro_left ⟨hp8, Nat.le_refl _, hstr_lt, hptr_ne, hptr_bnd⟩ (by sep_cancel)
  sep_rw [hvec]; unfold PollReadyUnitResultOwn SignalProtocolErrorAnyOwn; simp only [Bool.false_eq_true, ↓reduceIte]
  apply Entails.trans _ (sepExists_intro _ (.withString tag strBytes t16))
  dsimp only [SignalProtocolErrorValOwn]; unfold ptsToU64; exact pure_sepConj_intro_left ⟨hp, htag, rfl⟩ (by sep_perm)

theorem fuse_split40_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    (ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗
      ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗ ptsTo (p + 32#64) .full [bs.getD 24 0#8] ∗
      ptsTo (p + 33#64) .full (leBytes32 (word32OfBytesLE (bs.drop 25) 0)) ∗
      ptsTo (p + 37#64) .full (leBytes16 (word16OfBytesLE (bs.drop 29) 0)) ∗ ptsTo (p + 39#64) .full [bs.getD 31 0#8] ∗
      ptsTo (p + 40#64) .full (leBytes64 (word64OfBytesLE (bs.drop 32) 0))) ⊢ ptsTo (p + 8#64) .full bs := by
  have h40 := (ptsTo_split40_unaligned (p + 8#64) h).symm
  unfold ptsToU8 ptsToU16 ptsToU32 ptsToU64 at h40; simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h40; exact Entails.of_eq h40

theorem bv_repack_b0 (b0 : BitVec 8) : (BitVec.zeroExtend 64 b0).truncate 8 = b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi,
    decide_eq_true (by omega : i < 64), Bool.true_and]
theorem bv_repack_v32 (v32 : BitVec 32) (v16 : BitVec 16) (b7 : BitVec 8) :
    ((BitVec.zeroExtend 64 v32) ||| ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v16) |||
      (BitVec.truncate 32 (BitVec.zeroExtend 64 b7) <<< 16))) <<< 32)).truncate 32 = v32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, decide_eq_true hi, decide_eq_true (by omega : i < 64),
    Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]
theorem bv_repack_v16 (v32 : BitVec 32) (v16 : BitVec 16) (b7 : BitVec 8) :
    (((BitVec.zeroExtend 64 v32) ||| ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v16) |||
      (BitVec.truncate 32 (BitVec.zeroExtend 64 b7) <<< 16))) <<< 32)) >>> 32).truncate 16 = v16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hv32 : v32.getLsbD (32 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v32.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    decide_eq_true hi, decide_eq_true (by omega : 32 + i < 64), decide_eq_false (by omega : ¬ (32 + i < 32)),
    show 32 + i - 32 = i by omega, decide_eq_true (by omega : i < 64), decide_eq_true (by omega : i < 32),
    hv32, Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.false_or, Bool.or_false]
theorem bv_repack_b7 (v32 : BitVec 32) (v16 : BitVec 16) (b7 : BitVec 8) :
    (((BitVec.zeroExtend 64 v32) ||| ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v16) |||
      (BitVec.truncate 32 (BitVec.zeroExtend 64 b7) <<< 16))) <<< 32)) >>> 48).truncate 8 = b7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hv32 : v32.getLsbD (48 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v32.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  have hv16 : v16.getLsbD (16 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v16.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    decide_eq_true hi, decide_eq_true (by omega : 48 + i < 64), decide_eq_false (by omega : ¬ (48 + i < 32)),
    show 48 + i - 32 = 16 + i by omega, decide_eq_true (by omega : 16 + i < 64),
    decide_eq_true (by omega : 16 + i < 32), decide_eq_false (by omega : ¬ (16 + i < 16)),
    show 16 + i - 16 = i by omega, decide_eq_true (by omega : i < 32), decide_eq_true (by omega : i < 64),
    hv32, hv16, Bool.not_false, Bool.true_and, Bool.false_or]

theorem reaches_prep_overlap {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (strPtr w0 : BitVec 64) (k : Nat) (hk : k + 8 ≤ 15 := by decide)
    (hperm : P ⊢ (ptsTo strPtr .full (leBytes64 w0) ∗ ptsToUninit (strPtr + 8#64) k) ∗ R)
    (hcont : Reaches onExit pc ((ptsTo strPtr .full ((leBytes64 w0).take k) ∗ ptsToUninit (strPtr + BitVec.ofNat 64 k) 8) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  have hsplit : ptsTo strPtr .full (leBytes64 w0) =
      (ptsTo strPtr .full ((leBytes64 w0).take k) ∗ ptsTo (strPtr + BitVec.ofNat 64 k) .full ((leBytes64 w0).drop k)) := by
    have ht := (List.take_append_drop k (leBytes64 w0)).symm
    have hl1 : ((leBytes64 w0).take k).length = k := by rw [List.length_take, leBytes64_len]; omega
    have happ := ptsTo_append_full strPtr ((leBytes64 w0).take k) ((leBytes64 w0).drop k) (by rw [List.length_take, List.length_drop, leBytes64_len]; omega)
    rw [← ht, hl1] at happ; exact happ
  rw [hsplit]
  refine reaches_forget_ptsTo (strPtr + BitVec.ofNat 64 k) (8 - k) (by sep_frame; exact Entails.rfl) (by rw [List.length_drop, leBytes64_len]) (Reaches.mono_pre ?_ hcont)
  have hm := ptsToUninit_add (addr := strPtr + BitVec.ofNat 64 k) (m := 8 - k) (n := k) (by omega)
  have h8 : (strPtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (8 - k) = strPtr + 8#64 := by rw [bv_add_ofNat, show k + (8 - k) = 8 by omega]
  rw [show 8 - k + k = 8 by omega, h8] at hm; rw [hm]; sep_perm

theorem merge_reused_bytes (strPtr : BitVec 64) :
    (ptsTo strPtr .full ((leBytes64 0x6220646573756572#64).take 7) ∗ ptsTo (strPtr + 7#64) .full (leBytes64 0x79656b2065736162#64)) ⊢
      ptsTo strPtr .full reusedBaseKeyBytes := by
  have heq : (leBytes64 0x6220646573756572#64).take 7 ++ leBytes64 0x79656b2065736162#64 = reusedBaseKeyBytes := rfl
  have happ := (ptsTo_append_full strPtr ((leBytes64 0x6220646573756572#64).take 7) (leBytes64 0x79656b2065736162#64) (by decide)).symm
  rw [show ((leBytes64 0x6220646573756572#64).take 7).length = 7 from rfl, heq] at happ; exact Entails.of_eq happ

theorem merge_malformed_bytes (strPtr : BitVec 64) :
    (ptsTo strPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗ ptsTo (strPtr + 6#64) .full (leBytes64 0x656c69662064656d#64)) ⊢
      ptsTo strPtr .full malformedFileBytes := by
  have heq : (leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64 = malformedFileBytes := rfl
  have happ := (ptsTo_append_full strPtr ((leBytes64 0x656d726f666c616d#64).take 6) (leBytes64 0x656c69662064656d#64) (by decide)).symm
  rw [show ((leBytes64 0x656d726f666c616d#64).take 6).length = 6 from rfl, heq] at happ; exact Entails.of_eq happ

theorem merge_base_keys_suffix (bkBuf : BitVec 64) (nm : List (BitVec 8)) (hbnd : bkBuf.toNat + (nm.length + 10) ≤ 2 ^ 64) :
    (ptsTo bkBuf .full nm ∗ ptsTo (bkBuf + BitVec.ofNat 64 nm.length) .full (leBytes64 0x656b2d657361622e#64) ∗
      ptsTo ((bkBuf + BitVec.ofNat 64 nm.length) + 8#64) .full (leBytes16 0x7379#16)) ⊢ ptsTo bkBuf .full (nm ++ baseKeysSuffixBytes) := by
  have hsuf : leBytes64 0x656b2d657361622e#64 ++ leBytes16 0x7379#16 = baseKeysSuffixBytes := rfl
  have ha1 := (ptsTo_append_full (bkBuf + BitVec.ofNat 64 nm.length) (leBytes64 0x656b2d657361622e#64) (leBytes16 0x7379#16) (by decide)).symm
  rw [leBytes64_len, hsuf] at ha1; sep_rw [ha1]
  have ha2 := (ptsTo_append_full bkBuf nm baseKeysSuffixBytes (by show nm.length + 10 ≤ 2 ^ 64; omega)).symm
  sep_rw [Entails.of_eq ha2]; exact Entails.rfl

theorem msub_mod37 {n : Nat} (hn : n ≤ FILE_CAP) :
    BitVec.ofNat 64 n - (BitVec.ofNat 64 n / 37#64) * 37#64 = BitVec.ofNat 64 (n % 37) := by
  have hfc : FILE_CAP = 2097152 := rfl; have hn64 : n < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  have hdiv : ((BitVec.ofNat 64 n / 37#64) * 37#64).toNat = (n / 37) * 37 := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    change ((n / 37) * 37) % 2 ^ 64 = (n / 37) * 37; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, hdiv, Nat.mod_eq_of_lt (by omega)]
  · omega
  · rw [BitVec.le_def, hdiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]; exact Nat.div_mul_le_self n 37

theorem reaches_init_slots_240 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64) (_hspF : spF.toNat + 240 ≤ 2 ^ 64)
    (hperm : P ⊢ ptsToUninit (spF + 8#64) 56 ∗ R)
    (hk : ∀ (v8 v16 v24 v32 v56 : BitVec 64) (v40 : BitVec 128),
      Reaches onExit pc ((ptsToU64 (spF + 8#64) .full v8 ∗ ptsToU64 (spF + 16#64) .full v16 ∗
        ptsToU64 (spF + 24#64) .full v24 ∗ ptsToU64 (spF + 32#64) .full v32 ∗
        ptsToU128 (spF + 40#64) .full v40 ∗ ptsToU64 (spF + 56#64) .full v56) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_init_u64 (spF + 8#64) (by sep_frame; exact Entails.rfl) fun v8 =>
    reaches_init_u64 (spF + 16#64) (by sep_frame; exact Entails.rfl) fun v16 =>
    reaches_init_u64 (spF + 24#64) (by sep_frame; exact Entails.rfl) fun v24 =>
    reaches_init_u64 (spF + 32#64) (by sep_frame; exact Entails.rfl) fun v32 =>
    reaches_init_u128 (spF + 40#64) (by sep_frame; exact Entails.rfl) fun v40 =>
    reaches_init_u64 (spF + 56#64) (by sep_frame; exact Entails.rfl) fun v56 =>
    Reaches.mono_pre (by sep_perm) (hk v8 v16 v24 v32 v56 v40))

/-! ## 3. Shared Entry Block (`+0x028..+0x058`) & Inductive `bcmp` Loop (`+0x20c`) -/

set_option maxHeartbeats 400000 in
theorem reaches_mark_028_to_058 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (rb0 : MachineRegs) (spF sretPtr pinBoxPtr selfPtr pathPtr0 : BitVec 64)
    (dqPath0 dqFs : Dfrac) (entries : FsPath → Option FsEntry) (dirBytes0 : List (BitVec 8))
    (ch0 : List (List (BitVec 8) × List (BitVec 8))) (id signedId : BitVec 32) (pa0 sa0 : Nat)
    (hrb : rb0.x0 = pinBoxPtr ∧ rb0.x8 = sretPtr ∧ rb0.x29 = spF + 144#64 ∧ rb0.sp = spF)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 240 ≤ 2 ^ 64)
    (hp0 : pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64) (hvr0 : DirValidRead entries dirBytes0 ch0 (decimalBytes id.toNat))
    (hpa : DECIMAL_PHYS + DIR_GET_PHYS ≤ pa0) (hsa : DECIMAL_SLOTS + DIR_GET_SLOTS ≤ sa0) :
    let stackCap := 8848 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 240
    let nm := decimalBytes id.toNat
    ReachesAt onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x028#64)
      (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x058#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗
        ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 16#64) .full id ∗ ptsToU32 (pinBoxPtr + 20#64) .full signedId ∗
        ptsToUninit (spF + 64#64) 48 ∗ ptsToUninit (spF + 112#64) 24 ∗
        DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0 ∗ ptsTo pathPtr0 dqPath0 dirBytes0 ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0)
      (∃ₛ r : MachineRegs, ∃ₛ capD : Nat, ∃ₛ bufD : BitVec 64,
        ⌜(r.x19 = pinBoxPtr ∧ r.x20 = sretPtr ∧ r.x23 = BitVec.zeroExtend 64 id ∧ r.x24 = bufD ∧
          r.x26 = selfPtr ∧ r.x28 = BitVec.zeroExtend 64 signedId ∧ r.x29 = spF + 144#64 ∧ r.sp = spF) ∧
          SimdCsEq rb0 r ∧ capD ≠ 0 ∧ nm.length ≤ capD ∧ capD < 2 ^ 63 ∧ bufD ≠ 0#64 ∧ bufD.toNat + capD ≤ 2 ^ 64⌝ ∗
        regsOwn r ∗ StackBelow spF stackCap ∗
        ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 16#64) .full id ∗ ptsToU32 (pinBoxPtr + 20#64) .full signedId ∗
        ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 64#64) .full (dirGetOpt entries dirBytes0 ch0 nm) ∗
        ptsToU64 (spF + 112#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 120#64) .full bufD ∗
        ptsToU64 (spF + 128#64) .full (BitVec.ofNat 64 nm.length) ∗
        ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
        DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0 ∗ ptsTo pathPtr0 dqPath0 dirBytes0 ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap (pa0 - DECIMAL_PHYS - DIR_GET_PHYS) (sa0 - DECIMAL_SLOTS - DIR_GET_SLOTS)) := by
  have hcode : ctx ⊢ CodeAtomLoaded markKyberPreKeyUsedPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv40 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x40; have hv54 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x54
  have hr0 : rb0 = { rb0 with x0 := pinBoxPtr, x8 := sretPtr, x29 := spF + 144#64, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4⟩; cases rb0; dsimp only at *; rw [h1, h2, h3, h4]
  dsimp only; unfold ReachesAt; rw [hr0]; clear hr0
  refine Reaches.mono_pre (by
    rw [show pinBoxPtr + 20#64 = (pinBoxPtr + 16#64) + 4#64 by bv_omega]
    sep_rw [Entails.of_eq (ptsToU32_pair_eq (pinBoxPtr + 16#64) id signedId)]; exact Entails.rfl) ?_
  sym_steps
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsToU32_pair_eq (pinBoxPtr + 16#64) id signedId).symm]
    rw [show (pinBoxPtr + 16#64) + 4#64 = pinBoxPtr + 20#64 by bv_omega]; exact Entails.rfl) ?_
  rw [show spF + 144#64 - 32#64 = spF + 112#64 by bv_omega]
  have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id))).truncate 32 = id := by rw [mov_w_id]; simp
  have h112_bnd : (spF + 112#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 112 < _; omega)]; change spF.toNat + 112 + 24 ≤ _; omega
  have h64_bnd : (spF + 64#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 64 < _; omega)]; change spF.toNat + 64 + 48 ≤ _; omega
  have hdec_pre : (spF + 112#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ pa0 ∧ DECIMAL_SLOTS ≤ sa0 := ⟨h112_bnd, by omega, by omega⟩
  sym_call (hintra.decimal_ok (spF + 112#64) id pa0 sa0)
  unfold RustVecU8Own; sym_open_inv as ⟨capD, bufD, _, hleD, h63D, hneD, hbufD⟩
  have hcapD_ne : capD ≠ 0 := by have := decimalBytes_length_pos id.toNat; omega
  simp only [hcapD_ne, ↓reduceIte]
  rw [show (spF + 112#64) + 8#64 = spF + 120#64 by bv_omega, show (spF + 112#64) + 16#64 = spF + 128#64 by bv_omega]
  sym_steps
  have hget0_pre : (spF + 64#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 ∧
      bufD.toNat + (decimalBytes id.toNat).length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes0 ch0 (decimalBytes id.toNat) ∧
      DIR_GET_PHYS ≤ pa0 - DECIMAL_PHYS ∧ DIR_GET_SLOTS ≤ sa0 - DECIMAL_SLOTS :=
    ⟨h64_bnd, hp0, by omega, hvr0, by omega, by omega⟩
  sym_call (hintra.dir_get_ok (spF + 64#64) selfPtr pathPtr0 bufD
    .full dqPath0 .full dqFs entries dirBytes0 ch0 (decimalBytes id.toNat) (pa0 - DECIMAL_PHYS) (sa0 - DECIMAL_SLOTS))
  sym_bind_regs rbEnd; sym_pack_post [rbEnd, capD, bufD]
  unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›
  constructor <;> (dsimp +zetaDelta only at *; first | rfl | simp only [*])

private theorem hasChunk37_step_eq {rem used : List (BitVec 8)} (h37 : 37 ≤ rem.length) (heq : rem.take 37 = used) :
    hasChunk37 rem used = true := by
  cases rem with
  | nil => contradiction
  | cons b bs =>
    rw [hasChunk37]
    · simp only [show ¬ (b :: bs).length < 37 by omega, ↓reduceDIte, beq_iff_eq.mpr heq, ↓reduceIte]
    · exact List.cons_ne_nil b bs

private theorem hasChunk37_step_ne {rem used : List (BitVec 8)} (h37 : 37 ≤ rem.length) (hne : rem.take 37 ≠ used) :
    hasChunk37 rem used = hasChunk37 (rem.drop 37) used := by
  cases rem with
  | nil => contradiction
  | cons b bs =>
    have hdef := hasChunk37.eq_def (b :: bs) used
    simp only [show ¬ (b :: bs).length < 37 by omega, ↓reduceDIte, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte] at hdef
    exact hdef

set_option maxHeartbeats 400000 in
theorem reaches_chunk37_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (k : Nat) (rb0 : MachineRegs) (spF pinBoxPtr sretPtr seenLenWord curPtr usedBuf selfPtr seenCapWord : BitVec 64) (stackCap : Nat)
    (rem used : List (BitVec 8))
    (hrb : rb0.x19 = pinBoxPtr ∧ rb0.x20 = sretPtr ∧ rb0.x21 = curPtr ∧ rb0.x22 = seenLenWord ∧
      rb0.x24 = usedBuf ∧ rb0.x25 = BitVec.ofNat 64 rem.length ∧ rb0.x26 = selfPtr ∧
      rb0.x27 = seenCapWord ∧ rb0.x28 = 37#64 ∧ rb0.x29 = spF + 144#64 ∧ rb0.sp = spF)
    (hsp_al : spF.toNat % 16 = 0) (hrem_len : rem.length = 37 * (k + 1)) (hrem_fc : rem.length ≤ FILE_CAP)
    (hused_len : used.length = 37) (hcur_bnd : curPtr.toNat + rem.length ≤ 2 ^ 64) (hused_bnd : usedBuf.toNat + 37 ≤ 2 ^ 64) :
    ReachesAt onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x20c#64)
      (pl.atomAddr markKyberPreKeyUsedPollAtom.id + if hasChunk37 rem used then 0x230#64 else 0x37c#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗ ptsTo curPtr .full rem ∗ ptsTo usedBuf .full used)
      (∃ₛ r : MachineRegs,
        ⌜(r.x19 = pinBoxPtr ∧ r.x20 = sretPtr ∧ r.x22 = seenLenWord ∧ r.x24 = usedBuf ∧
          r.x26 = selfPtr ∧ r.x27 = seenCapWord ∧ r.x28 = 37#64 ∧ r.x29 = spF + 144#64 ∧ r.sp = spF) ∧
          SimdCsEq rb0 r⌝ ∗
        regsOwn r ∗ StackBelow spF stackCap ∗ ptsTo curPtr .full rem ∗ ptsTo usedBuf .full used) := by
  induction k generalizing rb0 curPtr rem with
  | zero =>
    have hcode : ctx ⊢ CodeAtomLoaded markKyberPreKeyUsedPollAtom pl :=
      hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
    have hv228 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x228
    have hlen37 : rem.length = 37 := by omega
    have hr0 : rb0 = { rb0 with
        x19 := pinBoxPtr, x20 := sretPtr, x21 := curPtr, x22 := seenLenWord,
        x24 := usedBuf, x25 := 37#64, x26 := selfPtr, x27 := seenCapWord, x28 := 37#64, x29 := spF + 144#64, sp := spF } := by
      rcases hrb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩; rw [hlen37] at h6
      cases rb0; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    unfold ReachesAt; rw [hr0]; clear hr0
    sym_steps
    have hbc_pre : (37#64 : BitVec 64).toNat = rem.length ∧ rem.length = used.length ∧
        curPtr.toNat + rem.length ≤ 2 ^ 64 ∧ usedBuf.toNat + used.length ≤ 2 ^ 64 :=
      ⟨hlen37.symm, by omega, hcur_bnd, by rw [hused_len]; exact hused_bnd⟩
    sym_call (hext.runtime.bcmp_ok curPtr usedBuf .full .full rem used hext.runtimeCtx)
    sym_open_inv as ⟨hbcmp⟩; sym_branch hbr_ne
    · have hne : rem ≠ used := fun heq => by have hz := hbcmp.mpr heq; simp [hz] at hbr_ne
      have hch : hasChunk37 rem used = false := by
        rw [hasChunk37_step_ne (by omega) (by simpa [List.take_of_length_le (by omega : rem.length ≤ 37)] using hne),
          List.drop_eq_nil_of_le (by omega), hasChunk37]
      rw [hch]; simp only [Bool.false_eq_true, ↓reduceIte]; sym_steps to 0x37c
      sym_bind_regs rbEnd; sym_pack_post [rbEnd]
      unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›
      constructor <;> (dsimp +zetaDelta only at *; first | rfl | simp only [*])
    · have heq : rem = used := hbcmp.mp (by simpa [bne] using hbr_ne)
      rw [hasChunk37_step_eq (by omega) (by simpa [List.take_of_length_le (by omega : rem.length ≤ 37)] using heq)]
      simp only [↓reduceIte]; sym_bind_regs rbEnd; sym_pack_post [rbEnd]
      unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›
      constructor <;> (dsimp +zetaDelta only at *; first | rfl | simp only [*])
  | succ k ih =>
    have hcode : ctx ⊢ CodeAtomLoaded markKyberPreKeyUsedPollAtom pl :=
      hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
    have hv228 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x228
    have hfc : FILE_CAP = 2097152 := rfl
    have hr0 : rb0 = { rb0 with
        x19 := pinBoxPtr, x20 := sretPtr, x21 := curPtr, x22 := seenLenWord,
        x24 := usedBuf, x25 := BitVec.ofNat 64 (37 * (k + 2)), x26 := selfPtr, x27 := seenCapWord,
        x28 := 37#64, x29 := spF + 144#64, sp := spF } := by
      rcases hrb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩; rw [hrem_len] at h6
      cases rb0; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    unfold ReachesAt; rw [hr0]; clear hr0
    have hsplit : ptsTo curPtr .full rem = (ptsTo curPtr .full (rem.take 37) ∗ ptsTo (curPtr + 37#64) .full (rem.drop 37)) := by
      have ht := (List.take_append_drop 37 rem).symm
      have happ := ptsTo_append_full curPtr (rem.take 37) (rem.drop 37) (by rw [List.length_take, List.length_drop, hrem_len]; omega)
      rw [← ht, show (rem.take 37).length = 37 by rw [List.length_take, hrem_len]; omega] at happ; exact happ
    have hk_bnd : 37 * (k + 2) ≤ 2097152 := by omega
    have hto2 : (BitVec.ofNat 64 (37 * (k + 2))).toNat = 37 * (k + 2) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk_bnd (by decide))]
    have hto1 : (BitVec.ofNat 64 (37 * (k + 1))).toNat = 37 * (k + 1) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega : 37 * (k + 1) ≤ 2097152) (by decide))]
    have h37 : (37#64 : BitVec 64).toNat = 37 := rfl
    have hlt_bv : (37#64 : BitVec 64) < BitVec.ofNat 64 (37 * (k + 2)) := by
      rw [BitVec.lt_def, h37, hto2]; omega
    sym_steps; sym_branch hbr_hi
    · exfalso; rw [decide_eq_true_eq, BitVec.lt_def, hto2, h37] at hbr_hi; omega
    · simp only [decide_eq_true hlt_bv, ↓reduceIte]; rw [hsplit]; sym_steps
      have htk_len : (rem.take 37).length = 37 := by rw [List.length_take, hrem_len]; omega
      have hbc_pre : (37#64 : BitVec 64).toNat = (rem.take 37).length ∧ (rem.take 37).length = used.length ∧
          curPtr.toNat + (rem.take 37).length ≤ 2 ^ 64 ∧ usedBuf.toNat + used.length ≤ 2 ^ 64 :=
        ⟨htk_len.symm, by omega, by omega, by rw [hused_len]; exact hused_bnd⟩
      sym_call (hext.runtime.bcmp_ok curPtr usedBuf .full .full (rem.take 37) used hext.runtimeCtx)
      sym_open_inv as ⟨hbcmp⟩; sym_branch hbr_ne
      · have hne : rem.take 37 ≠ used := fun heq => by have hz := hbcmp.mpr heq; simp [hz] at hbr_ne
        rw [hasChunk37_step_ne (by omega) hne]; sym_steps
        have hsub : BitVec.ofNat 64 (37 * (k + 2)) - 37#64 = BitVec.ofNat 64 (37 * (k + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h37, hto2]; omega), hto2, h37, hto1]; omega
        rw [hsub]; sym_branch hbr_z
        · exfalso; have hz := (ofNat64_eq_zero_iff (by omega : 37 * (k + 1) < 2 ^ 64)).mp (by simpa using hbr_z); omega
        · sym_bind_regs rbNext
          have hdr_len : (rem.drop 37).length = 37 * (k + 1) := by rw [List.length_drop, hrem_len]; omega
          have hcur37_bnd : (curPtr + 37#64).toNat + (rem.drop 37).length ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change curPtr.toNat + 37 < _; omega)]; change curPtr.toNat + 37 + (rem.drop 37).length ≤ _; omega
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
            (ih rbNext (curPtr + 37#64) (rem.drop 37) ⟨by simp [rbNext, *], by simp [rbNext, *], rfl, by simp [rbNext, *],
              rfl, by dsimp [rbNext]; rw [hdr_len], by simp [rbNext, *], by simp [rbNext, *], rfl, by simp [rbNext, *], by simp [rbNext, *]⟩
              hdr_len (by omega) hcur37_bnd) ?_
          sym_open_inv as ⟨r1, h19, h20, h22, h24, h26, h27, h28, h29, hsp1, hsimd1⟩
          dsimp +zetaDelta only [rbNext] at hsimd1; clear rbNext; dsimp only [SimdCsEq] at hsimd1
          have hr1 : r1 = { r1 with
              x19 := pinBoxPtr, x20 := sretPtr, x22 := seenLenWord, x24 := usedBuf,
              x26 := selfPtr, x27 := seenCapWord, x28 := 37#64, x29 := spF + 144#64, sp := spF } := by
            cases r1; dsimp only at *; rw [h19, h20, h22, h24, h26, h27, h28, h29, hsp1]
          rw [hr1]; clear hr1 h19 h20 h22 h24 h26 h27 h28 h29 hsp1
          refine Reaches.mono_pre (by have hm := Entails.of_eq hsplit.symm; sep_rw [hm]; exact Entails.rfl) ?_
          sym_bind_regs rbEnd; sym_pack_post [rbEnd]
          unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›
          constructor <;> (dsimp +zetaDelta only at *; first | rfl | simp only [*])
      · have heq : rem.take 37 = used := hbcmp.mp (by simpa [bne] using hbr_ne)
        rw [hasChunk37_step_eq (by omega) heq]; simp only [↓reduceIte]
        refine Reaches.mono_pre (by have hm := Entails.of_eq hsplit.symm; sep_rw [hm]; exact Entails.rfl) ?_
        sym_bind_regs rbEnd; sym_pack_post [rbEnd]
        unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›
        constructor <;> (dsimp +zetaDelta only at *; first | rfl | simp only [*])

end LibsignalBinary.Proofs.Cli.StoresKyber3a
