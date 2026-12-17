/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresKyber1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2

/-!
# `KyberPreKeyFiles::get_kyber_pre_key::{closure#0}` Poll Proof (`Cli.StoresKyber2`)

Proves the `0-sorry` `AbiCallOk` contract for `KyberPreKeyFiles::get_kyber_pre_key::{closure#0}`
(`171i`) under `SpkFileBounded` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresKyber2

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches ReachesAt regsOwn emp fdCredit fsEntries ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append sepExists_intro pure_sepConj_intro_left)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure KyberPreKeyRecord)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_length_pos KyberPreKeyResultOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_vecHdr24 reaches_forget_vec_data ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS DIR_GET_PHYS DIR_GET_SLOTS DECODE_SPK_PHYS DECODE_SPK_SLOTS DirValidRead dirGetOpt spkDecodeSteps SpkFileBounded PollReadySignedPreKeyResultOwn BoxedFuture16IdOwn decimalSpec_frameX16 decimalSpec_frameX30 decodeKyberPreKeySpec_frameX16 decodeKyberPreKeySpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (mov_w_id dirGetOpt_length_le_file_cap leBytes128_word128_exact split_ptsTo_word64 split_ptsTo_word128 headRelocatable_speAnyOwn headRelocatable_signedPreKeyRecordStructureOwn)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (ptsTo_split40 ptsTo_split80 speOwn_to_any spe_copy_tag_own reaches_init_u64 reaches_init_u128 reaches_reset_dir_get_slot cmn_neg2_ne cmn_neg1_ne)
open scoped LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
open LibsignalBinary.Proofs.Cli.StoresKyber1 (getKyberPreKeyPollAtom)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 decimalSpec_frameX16 decimalSpec_frameX30 decodeKyberPreKeySpec_frameX16 decodeKyberPreKeySpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30

/-! ## 1. Word Splitting, Fusion, & Dealloc Helpers -/

theorem ptsTo_split40_at (p0 p8 p16 p24 : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40)
    (h8 : p0 + 8#64 = p8 := by bv_omega) (h16 : p0 + 16#64 = p16 := by bv_omega) (h24 : p0 + 24#64 = p24 := by bv_omega) :
    ptsTo p0 .full bs = (ptsToU64 p0 .full (word64OfBytesLE bs 0) ∗ ptsToU64 p8 .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 p16 .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsToU128 p24 .full (word128OfBytesLE (bs.drop 24) 0)) := by
  subst h8 h16 h24
  rw [split_ptsTo_word64 p0 (n := 32) h, split_ptsTo_word64 (p0 + 8#64) (n := 24) (by simp [h]),
    split_ptsTo_word64 ((p0 + 8#64) + 8#64) (n := 16) (by simp [h])]; simp only [List.drop_drop, Nat.reduceAdd]
  have hw : ptsTo (((p0 + 8#64) + 8#64) + 8#64) .full (bs.drop 24) = ptsToU128 (p0 + 24#64) .full (word128OfBytesLE (bs.drop 24) 0) := by
    unfold ptsToU128; rw [leBytes128_word128_exact (xs := bs.drop 24) (by simp [h]), show ((p0 + 8#64) + 8#64) + 8#64 = p0 + 24#64 by bv_omega]
  rw [hw, show (p0 + 8#64) + 8#64 = p0 + 16#64 by bv_omega]

theorem ptsTo_split80_at (p0 p8 p16 p24 p32 p48 p64 : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 80)
    (h8 : p0 + 8#64 = p8 := by bv_omega) (h16 : p0 + 16#64 = p16 := by bv_omega) (h24 : p0 + 24#64 = p24 := by bv_omega)
    (h32 : p0 + 32#64 = p32 := by bv_omega) (h48 : p0 + 48#64 = p48 := by bv_omega) (h64 : p0 + 64#64 = p64 := by bv_omega) :
    ptsTo p0 .full bs = (ptsToU64 p0 .full (word64OfBytesLE bs 0) ∗ ptsToU64 p8 .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 p16 .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsToU64 p24 .full (word64OfBytesLE (bs.drop 24) 0) ∗
      ptsToU128 p32 .full (word128OfBytesLE (bs.drop 32) 0) ∗ ptsToU128 p48 .full (word128OfBytesLE (bs.drop 48) 0) ∗
      ptsToU128 p64 .full (word128OfBytesLE (bs.drop 64) 0)) := by
  subst h8 h16 h24 h32 h48 h64
  rw [split_ptsTo_word64 p0 (n := 72) h, split_ptsTo_word64 (p0 + 8#64) (n := 64) (by simp [h]),
    split_ptsTo_word64 ((p0 + 8#64) + 8#64) (n := 56) (by simp [h]), split_ptsTo_word64 (((p0 + 8#64) + 8#64) + 8#64) (n := 48) (by simp [h]),
    split_ptsTo_word128 ((((p0 + 8#64) + 8#64) + 8#64) + 8#64) (n := 32) (by simp [h]),
    split_ptsTo_word128 (((((p0 + 8#64) + 8#64) + 8#64) + 8#64) + 16#64) (n := 16) (by simp [h])]; simp only [List.drop_drop, Nat.reduceAdd]
  have hw : ptsTo ((((((p0 + 8#64) + 8#64) + 8#64) + 8#64) + 16#64) + 16#64) .full (bs.drop 64) =
      ptsToU128 (p0 + 64#64) .full (word128OfBytesLE (bs.drop 64) 0) := by
    unfold ptsToU128; rw [leBytes128_word128_exact (xs := bs.drop 64) (by simp [h]), show (((((p0 + 8#64) + 8#64) + 8#64) + 8#64) + 16#64) + 16#64 = p0 + 64#64 by bv_omega]
  rw [hw, show (p0 + 8#64) + 8#64 = p0 + 16#64 by bv_omega, show (p0 + 16#64) + 8#64 = p0 + 24#64 by bv_omega,
    show (p0 + 24#64) + 8#64 = p0 + 32#64 by bv_omega, show (p0 + 32#64) + 16#64 = p0 + 48#64 by bv_omega]

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl
private theorem leBytes128_len (q : BitVec 128) : (leBytes128 q).length = 16 := rfl
private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by unfold AtomSep.Pure.readSlice Arm64.leBytes64; rfl
private theorem ldp_pair_fst (a b : BitVec 64) : word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by rw [readSlice_leBytes64_pair]; simp
private theorem ldp_pair_snd (a b : BitVec 64) : word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by rw [readSlice_leBytes64_pair]; simp
private theorem readSlice_leBytes128_pair (a b : BitVec 128) :
    AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by unfold AtomSep.Pure.readSlice Arm64.leBytes128; rfl
private theorem ldp128_pair_fst (a b : BitVec 128) : word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 0 = a := by rw [readSlice_leBytes128_pair]; simp
private theorem ldp128_pair_snd (a b : BitVec 128) : word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 16 = b := by rw [readSlice_leBytes128_pair]; simp

private theorem ptsTo_append_full (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo p .full (bs1 ++ bs2) = (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 bs1.length) .full bs2) :=
  ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) hbnd
private theorem ptsTo_leBytes64_pair (p : BitVec 64) (a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) = (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) := by
  simpa using ptsTo_append_full p (leBytes64 a) (leBytes64 b) (by simp only [leBytes64_len]; decide)
private theorem ptsTo_add_assoc (p a b : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo (p + a + b) dq bs = ptsTo (p + (a + b)) dq bs := by rw [BitVec.add_assoc]
set_option hygiene false in
local macro "norm_epilogue" : tactic => `(tactic| (
  try simp only [ldp_pair_fst, ldp_pair_snd, ptsTo_leBytes64_pair, ptsTo_add_assoc, BitVec.reduceAdd]
  repeat rw [ldp128_pair_fst]; repeat rw [ldp128_pair_snd]))
private theorem bv_add_ofNat (p : BitVec 64) (m n : Nat) :
    (p + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (m + n) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
private theorem fuse_split40_sret16 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    (ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗ ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 32#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗ ptsTo (p + 40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 24) 0))) ⊢
      ptsTo (p + 16#64) .full bs := by
  have h40 := (ptsTo_split40 (p + 16#64) h).symm; unfold ptsToU64 ptsToU128 at h40
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h40; exact Entails.of_eq h40

private theorem fuse_split80_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 80) :
    (ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗ ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗ ptsTo (p + 32#64) .full (leBytes64 (word64OfBytesLE (bs.drop 24) 0)) ∗
      ptsTo (p + 40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 32) 0)) ∗ ptsTo (p + 56#64) .full (leBytes128 (word128OfBytesLE (bs.drop 48) 0)) ∗
      ptsTo (p + 72#64) .full (leBytes128 (word128OfBytesLE (bs.drop 64) 0))) ⊢ ptsTo (p + 8#64) .full bs := by
  have h80 := (ptsTo_split80 (p + 8#64) h).symm; unfold ptsToU64 ptsToU128 at h80
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h80; exact Entails.of_eq h80
private theorem fuse_40_sret8 (p : BitVec 64) {w1 w2 w3 : BitVec 64} {q4 : BitVec 128} :
    (ptsTo (p + 16#64) .full (leBytes64 w1) ∗ ptsTo (p + 24#64) .full (leBytes64 w2) ∗
      ptsTo (p + 32#64) .full (leBytes64 w3) ∗ ptsTo (p + 40#64) .full (leBytes128 q4)) ⊢
      ptsTo (p + 16#64) .full (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4) := by
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 40 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  rw [ptsTo_append_full (p + 16#64) _ (leBytes128 q4) (hb (by simp)), show (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) : List _).length = 24 from rfl,
    ptsTo_append_full (p + 16#64) _ (leBytes64 w3) (hb (by simp)), show ((leBytes64 w1 ++ leBytes64 w2) : List _).length = 16 from rfl,
    ptsTo_append_full (p + 16#64) (leBytes64 w1) (leBytes64 w2) (hb (by simp)), leBytes64_len]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm
private theorem fuse_32_sret56 (p : BitVec 64) {q0 q1 : BitVec 128} :
    (ptsTo (p + 56#64) .full (leBytes128 q0) ∗ ptsTo (p + 72#64) .full (leBytes128 q1)) ⊢ ptsTo (p + 56#64) .full (leBytes128 q0 ++ leBytes128 q1) := by
  rw [ptsTo_append_full (p + 56#64) (leBytes128 q0) (leBytes128 q1) (by simp only [leBytes128_len]; decide), leBytes128_len]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm
set_option hygiene false in
local macro "free_ne_vec_cbz" "(" bufV:ident "," capV:ident "," bsV:term "," hneV:ident "," hleV:ident "," paV:term "," saV:term ")" : tactic => `(tactic| (
  sym_branch hbr_c
  · exfalso; exact $hneV ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_c))
  refine reaches_forget_vec_data $bufV $capV $bsV $hleV (by (try dsimp +zetaDelta only at *); omega) (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m $bufV $capV $paV $saV hdropPl hext.runtimeCtx hext.mallocCtx)))
private theorem of_bne_zero_false {x : BitVec 64} (h : (x != 0#64) = false) : (x == 0#64) = true := by
  cases h0 : (x == 0#64) <;> simp [bne, h0] at h ⊢
private theorem spe_copy_tag_15_sret8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {w1 w2 w3 : BitVec 64} {q4 : BitVec 128} (hp : (p + 8#64).toNat + 48 ≤ 2 ^ 64) :
    (ptsTo (p + 8#64) .full (leBytes64 0x800000000000000f#64) ∗ ptsTo (p + 16#64) .full (leBytes64 w1) ∗
      ptsTo (p + 24#64) .full (leBytes64 w2) ∗ ptsTo (p + 32#64) .full (leBytes64 w3) ∗
      ptsTo (p + 40#64) .full (leBytes128 q4)) ⊢ SignalProtocolErrorAnyOwn block (p + 8#64) .full := by
  sep_rw [fuse_40_sret8 p]
  have h := spe_copy_tag_own block (p + 8#64) 15 (bs := ((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4) hp (by decide) rfl
  unfold ptsToU64 at h
  rw [show speTagBaseWord + BitVec.ofNat 64 15 = 0x800000000000000f#64 by decide, show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at h
  sep_rw [h]; exact Entails.rfl
private theorem pack_spk_err (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option SignedPreKeyRecordStructure) {q0 q1 : BitVec 128} (hopt : opt = none) (hp : p.toNat + 88 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ SignalProtocolErrorAnyOwn block (p + 8#64) .full ∗
      ptsTo (p + 56#64) .full (leBytes128 q0 ++ leBytes128 q1)) ⊢ PollReadySignedPreKeyResultOwn block p opt := by
  subst hopt; unfold PollReadySignedPreKeyResultOwn ptsToU64
  apply Entails.trans _ (sepExists_intro _ (leBytes128 q0 ++ leBytes128 q1))
  exact pure_sepConj_intro_left ⟨hp, by simp⟩ (by sep_perm)

/-! ## 2. `KyberPreKeyFiles::get_kyber_pre_key::{closure#0}` (`171i`) -/

@[expose] def getKyberPreKeyOpt (entries : FsPath → Option FsEntry) (dirBytes0 dirBytes1 : List (BitVec 8))
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) : Option SignedPreKeyRecordStructure :=
  let nm := decimalBytes id.toNat
  match dirGetOpt entries dirBytes0 ch0 nm with
  | none => none
  | some (b :: bs) => match KyberPreKeyRecord.deserialize (b :: bs) with | .ok rec => some rec.signedPreKey | .error _ => none
  | some [] =>
    match dirGetOpt entries dirBytes1 ch1 nm with
    | some (b :: bs) => match KyberPreKeyRecord.deserialize (b :: bs) with | .ok rec => some rec.signedPreKey | .error _ => none
    | _ => none

@[expose] def getKyberPreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (dirBytes0 dirBytes1 : List (BitVec 8)) (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8)))
    (id : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let nm := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
      pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 ∧ pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 ∧
      DirValidRead entries dirBytes0 ch0 nm ∧ DirValidRead entries dirBytes1 ch1 nm ∧
      SpkFileBounded entries dirBytes0 ch0 nm ∧ SpkFileBounded entries dirBytes1 ch1 nm ∧
      2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS ≤ physAvail ∧
      2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadySignedPreKeyResultOwn m.Block sretPtr (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
    openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS))
      (slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS))

#derive_abi_frames getKyberPreKeyPollSpec

private theorem reaches_init_slots_432 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64) (_hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToUninit (spF + 8#64) 152 ∗ ptsToUninit (spF + 192#64) 48) ∗ R)
    (hk : ∀ (v0 : BitVec 64) (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : BitVec 128),
      Reaches onExit pc ((ptsToU64 (spF + 8#64) .full v0 ∗ ptsToU128 (spF + 16#64) .full q1 ∗
        ptsToU128 (spF + 32#64) .full q2 ∗ ptsToU128 (spF + 48#64) .full q3 ∗ ptsToU128 (spF + 64#64) .full q4 ∗
        ptsToU128 (spF + 80#64) .full q5 ∗ ptsToU128 (spF + 96#64) .full q6 ∗ ptsToU128 (spF + 112#64) .full q7 ∗
        ptsToU128 (spF + 128#64) .full q8 ∗ ptsToU128 (spF + 144#64) .full q9 ∗ ptsToU128 (spF + 192#64) .full q10 ∗
        ptsToU128 (spF + 208#64) .full q11 ∗ ptsToU128 (spF + 224#64) .full q12) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_init_u64 (spF + 8#64) (by sep_frame; exact Entails.rfl) fun v0 =>
    reaches_init_u128 (spF + 16#64) (by sep_frame; exact Entails.rfl) fun q1 => reaches_init_u128 (spF + 32#64) (by sep_frame; exact Entails.rfl) fun q2 =>
    reaches_init_u128 (spF + 48#64) (by sep_frame; exact Entails.rfl) fun q3 => reaches_init_u128 (spF + 64#64) (by sep_frame; exact Entails.rfl) fun q4 =>
    reaches_init_u128 (spF + 80#64) (by sep_frame; exact Entails.rfl) fun q5 => reaches_init_u128 (spF + 96#64) (by sep_frame; exact Entails.rfl) fun q6 =>
    reaches_init_u128 (spF + 112#64) (by sep_frame; exact Entails.rfl) fun q7 => reaches_init_u128 (spF + 128#64) (by sep_frame; exact Entails.rfl) fun q8 =>
    reaches_init_u128 (spF + 144#64) (by sep_frame; exact Entails.rfl) fun q9 => reaches_init_u128 (spF + 192#64) (by sep_frame; exact Entails.rfl) fun q10 =>
    reaches_init_u128 (spF + 208#64) (by sep_frame; exact Entails.rfl) fun q11 => reaches_init_u128 (spF + 224#64) (by sep_frame; exact Entails.rfl) fun q12 =>
    Reaches.mono_pre (by sep_perm) (hk v0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12))

private def SimdCsEq (a b : MachineRegs) : Prop := CalleeSavedPreserved { b with simd := a.simd } b

private theorem eq_regs_058 {r : MachineRegs} {x19v x20v x21v x24v x25v x29v spv : BitVec 64}
    (h : r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x24 = x24v ∧ r.x25 = x25v ∧ r.x29 = x29v ∧ r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x21 := x21v, x24 := x24v, x25 := x25v, x29 := x29v, sp := spv } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩; cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7]

set_option maxHeartbeats 400000 in
private theorem reaches_get_028_to_058 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (rb0 : MachineRegs) (spF sretPtr pinBoxPtr selfPtr pathPtr0 : BitVec 64) (dqOt dqPath0 dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (dirBytes0 : List (BitVec 8)) (ch0 : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (pa0 sa0 : Nat)
    (hrb : rb0.x0 = pinBoxPtr ∧ rb0.x8 = sretPtr ∧ rb0.x29 = spF + 336#64 ∧ rb0.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (h168_bnd : (spF + 168#64).toNat + 24 ≤ 2 ^ 64) (h240_bnd : (spF + 240#64).toNat + 88 ≤ 2 ^ 64)
    (hp0 : pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64) (hvr0 : DirValidRead entries dirBytes0 ch0 (decimalBytes id.toNat))
    (hpa : DECIMAL_PHYS + DIR_GET_PHYS ≤ pa0) (hsa : DECIMAL_SLOTS + DIR_GET_SLOTS ≤ sa0) :
    let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
    let nm := decimalBytes id.toNat
    ReachesAt onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x028#64) (pl.atomAddr getKyberPreKeyPollAtom.id + 0x058#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗ ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
        ptsToUninit (spF + 8#64) 152 ∗ ptsToUninit (spF + 168#64) 24 ∗ ptsToUninit (spF + 192#64) 48 ∗ ptsToUninit (spF + 240#64) 88 ∗
        DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗ ptsTo pathPtr0 dqPath0 dirBytes0 ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0)
      (∃ₛ (r : MachineRegs) (capD : Nat) (bufD v8 : BitVec 64) (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : BitVec 128),
        ⌜(r.x19 = pinBoxPtr ∧ r.x20 = sretPtr ∧ r.x21 = bufD ∧ r.x24 = selfPtr ∧ r.x25 = BitVec.zeroExtend 64 id ∧ r.x29 = spF + 336#64 ∧ r.sp = spF) ∧
          SimdCsEq rb0 r ∧ capD ≠ 0 ∧ nm.length ≤ capD ∧ capD < 2 ^ 63 ∧ bufD ≠ 0#64 ∧ bufD.toNat + capD ≤ 2 ^ 64⌝ ∗
        regsOwn r ∗ StackBelow spF stackCap ∗ ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
        ptsToU64 (spF + 8#64) .full v8 ∗ ptsToU128 (spF + 16#64) .full q1 ∗ ptsToU128 (spF + 32#64) .full q2 ∗ ptsToU128 (spF + 48#64) .full q3 ∗
        ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗ ptsToU128 (spF + 96#64) .full q6 ∗ ptsToU128 (spF + 112#64) .full q7 ∗
        ptsToU128 (spF + 128#64) .full q8 ∗ ptsToU128 (spF + 144#64) .full q9 ∗ ptsToU128 (spF + 192#64) .full q10 ∗ ptsToU128 (spF + 208#64) .full q11 ∗
        ptsToU128 (spF + 224#64) .full q12 ∗ ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 176#64) .full bufD ∗
        ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length) ∗ ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗
        m.Block bufD capD ∗ ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 240#64) .full (dirGetOpt entries dirBytes0 ch0 nm) ∗
        ptsToUninit (spF + 288#64) 40 ∗ DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗ ptsTo pathPtr0 dqPath0 dirBytes0 ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap (pa0 - DECIMAL_PHYS - DIR_GET_PHYS) (sa0 - DECIMAL_SLOTS - DIR_GET_SLOTS)) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv40 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x40; have hv54 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x54
  have hr0 : rb0 = { rb0 with x0 := pinBoxPtr, x8 := sretPtr, x29 := spF + 336#64, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4⟩; cases rb0; dsimp only at *; rw [h1, h2, h3, h4]
  dsimp only; unfold ReachesAt; rw [hr0]; clear hr0
  refine reaches_init_slots_432 spF hspF (by sep_frame; exact Entails.rfl) fun v8 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 => ?_
  sym_steps
  have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id))).truncate 32 = id := by rw [mov_w_id]; simp
  have hdec1_pre : (spF + 168#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ pa0 ∧ DECIMAL_SLOTS ≤ sa0 := ⟨h168_bnd, by omega, by omega⟩
  sym_call (hintra.decimal_ok (spF + 168#64) id pa0 sa0)
  unfold RustVecU8Own; sym_open_inv as ⟨capD, bufD, _, hleD, h63D, hneD, hbufD⟩
  have hcapD_ne : capD ≠ 0 := by have := decimalBytes_length_pos id.toNat; omega
  simp only [hcapD_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]
  rw [show spF + 336#64 - 96#64 = spF + 240#64 by bv_omega, AtomSep.ptsToUninit_add (addr := spF + 240#64) (m := 48) (n := 40) (by decide), show (spF + 240#64) + BitVec.ofNat 64 48 = spF + 288#64 by bv_omega]
  have hget0_pre : (spF + 240#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 ∧ bufD.toNat + (decimalBytes id.toNat).length ≤ 2 ^ 64 ∧
      DirValidRead entries dirBytes0 ch0 (decimalBytes id.toNat) ∧ DIR_GET_PHYS ≤ pa0 - DECIMAL_PHYS ∧ DIR_GET_SLOTS ≤ sa0 - DECIMAL_SLOTS := ⟨by omega, hp0, by omega, hvr0, by omega, by omega⟩
  sym_call (hintra.dir_get_ok (spF + 240#64) selfPtr pathPtr0 bufD dqOt dqPath0 .full dqFs entries dirBytes0 ch0 (decimalBytes id.toNat) (pa0 - DECIMAL_PHYS) (sa0 - DECIMAL_SLOTS))
  rw [show (spF + 168#64) + 8#64 = spF + 176#64 by bv_omega, show (spF + 168#64) + 16#64 = spF + 184#64 by bv_omega]
  sym_bind_regs rbEnd; sym_pack_post [rbEnd, capD, bufD, v8, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12]
  unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›
  constructor <;> (dsimp +zetaDelta only at *; first | rfl | simp only [*])

set_option hygiene false in
local macro "get_kyber_prologue" : tactic => `(tactic| (
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv80 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x80; have hv108 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x108
  have hv11c := hpl.no_veneers getKyberPreKeyPollAtom.id 0x11c; have hv128 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x128
  have hv13c := hpl.no_veneers getKyberPreKeyPollAtom.id 0x13c; have hv164 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x164
  have hv1dc := hpl.no_veneers getKyberPreKeyPollAtom.id 0x1dc; have hv1f0 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x1f0
  have hv270 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x270; have hv284 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x284
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [getKyberPreKeyPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hself80, hp0, hp1, hvr0, hvr1, hspk0, hspk1, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture16IdOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sym_stack_alloc 432; sym_steps to 0x028
  have hspF : (rb.sp - 432#64).toNat + 432 ≤ 2 ^ 64 := by rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 432 + 432 ≤ _; omega
  have hspF_al : (rb.sp - 432#64).toNat % 16 = 0 := by bv_omega
  have h168_bnd : (rb.sp - 432#64 + 168#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 432#64).toNat + 168 < _; omega)]; change (rb.sp - 432#64).toNat + 168 + 24 ≤ _; omega
  have h240_bnd : (rb.sp - 432#64 + 240#64).toNat + 88 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 432#64).toNat + 240 < _; omega)]; change (rb.sp - 432#64).toNat + 240 + 88 ≤ _; omega
  have h248_bnd : (rb.sp - 432#64 + 240#64 + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [show rb.sp - 432#64 + 240#64 + 8#64 = rb.sp - 432#64 + 248#64 by bv_omega, BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 432#64).toNat + 248 < _; omega)]; change (rb.sp - 432#64).toNat + 248 + 48 ≤ _; omega
  have hsret8_bnd : (rb.x8 + 8#64).toNat + 48 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change rb.x8.toNat + 8 < _; omega)]; change rb.x8.toNat + 8 + 48 ≤ _; omega
  sym_bind_regs rb028
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (reaches_get_028_to_058 hpl hctx hintra rb028 (rb.sp - 432#64) rb.x8 rb.x0 selfPtr pathPtr0 dqOt dqPath0 dqFs entries dirBytes0 ch0 id physAvail slotsAvail ⟨rfl, rfl, rfl, rfl⟩ hspF_al hspF h168_bnd h240_bnd hp0 hvr0 (by omega) (by omega)) ?_
  sym_open_inv as ⟨r058, capD, bufD, _, _, _, _, _, _, _, _, _, _, _, _, _, h19_058, h20_058, h21_058, h24_058, h25_058, h29_058, hsp_058, hsimd058, hcapD_ne, hleD, h63D, hneD, hbufD⟩
  dsimp +zetaDelta only [rb028] at hsimd058; clear rb028; dsimp only [SimdCsEq] at hsimd058
  rw [eq_regs_058 ⟨h19_058, h20_058, h21_058, h24_058, h25_058, h29_058, hsp_058⟩]; clear h19_058 h20_058 h21_058 h24_058 h25_058 h29_058 hsp_058
  let nm := decimalBytes id.toNat; let p2 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS; let s2 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS
  let pEnd := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS); let sEnd := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)))

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_ot_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = none) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  get_kyber_prologue
  rw [show dirGetOpt entries dirBytes0 ch0 nm = none from hget0]; dsimp only [ResultNeg2AnyErrOwn]
  refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (rb.sp - 432#64 + 240#64) (by omega)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
  rw [ptsTo_split40_at _ (rb.sp - 432#64 + 256#64) (rb.sp - 432#64 + 264#64) (rb.sp - 432#64 + 272#64) htail_len,
    show rb.sp - 432#64 + 240#64 + 8#64 = rb.sp - 432#64 + 248#64 by bv_omega]
  sym_steps; sym_branch hbr_cmn
  · sym_steps; free_ne_vec_cbz (bufD, capD, nm, hcapD_ne, hleD, p2, s2); sym_steps; sym_stack_free
    refine Reaches.mono_pre (by
      norm_epilogue; sep_rw [fuse_split40_sret16 rb.x8 htail_len]; try sep_rw [fuse_32_sret56 rb.x8]
      have hspe : (ptsTo (rb.x8 + 8#64) .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 16#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block (rb.x8 + 8#64) .full := by
        rw [show rb.x8 + 16#64 = (rb.x8 + 8#64) + 8#64 by bv_omega]; exact hrec_spe (rb.x8 + 8#64) hsret8_bnd
      sep_rw [hspe]; sep_rw [pack_spk_err m.Block rb.x8 (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) (by unfold getKyberPreKeyOpt; dsimp only; rw [hget0]) hsret]
      sep_rw [m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd) (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)]; exact Entails.rfl) ?_
    sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
  · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn

private theorem eq_regs_140 {r : MachineRegs} {x19v x20v x21v x29v spv : BitVec 64}
    (h : r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x29 = x29v ∧ r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x21 := x21v, x29 := x29v, sp := spv } := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩; cases r; dsimp only at h1 h2 h3 h4 h5 ⊢; rw [h1, h2, h3, h4, h5]

private theorem reset_slot240 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF w0 w1 w2 w3 : BitVec 64) {pad16 : List (BitVec 8)} (hpad : pad16.length = 16)
    (hperm : P ⊢ (ptsToU64 (spF + 240#64) .full w0 ∗ ptsToU64 (spF + 248#64) .full w1 ∗ ptsToU64 (spF + 256#64) .full w2 ∗
      ptsToU64 (spF + 264#64) .full w3 ∗ ptsTo ((spF + 240#64) + 32#64) .full pad16 ∗ ptsToUninit (spF + 288#64) 40) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 240#64) 88 ∗ R) post) : Reaches onExit pc P post := by
  refine reaches_reset_dir_get_slot (spF + 240#64) w0 w1 w2 w3 40 hpad (by decide) ?_ hk
  rw [show (spF + 240#64) + 8#64 = spF + 248#64 by bv_omega, show (spF + 240#64) + 16#64 = spF + 256#64 by bv_omega,
    show (spF + 240#64) + 24#64 = spF + 264#64 by bv_omega, show (spF + 240#64) + 48#64 = spF + 288#64 by bv_omega]; exact hperm

set_option hygiene false in
local macro "get_kyber_ot_deser_prologue" cont:tactic : tactic => `(tactic| (
  get_kyber_prologue
  rw [show dirGetOpt entries dirBytes0 ch0 nm = some (b0 :: bs0) from hget0]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16_0, _, _, hpad0⟩
  rw [show rb.sp - 432#64 + 240#64 + 8#64 = rb.sp - 432#64 + 248#64 by bv_omega]
  unfold RustVecU8Own; sym_open_inv as ⟨capB0, bufB0, _, hleB0, h63B0, hneB0, hbufB0⟩
  have hcapB0_ne : capB0 ≠ 0 := by simp at hleB0; omega
  simp only [hcapB0_ne, ↓reduceIte]; have hlen_fc0 : (b0 :: bs0).length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvr0 hget0
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_branch hbr_len0
  · exfalso; have : (b0 :: bs0).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB0 ⊢; omega)).mp (by simpa using hbr_len0); simp at this
  · refine reset_slot240 (rb.sp - 432#64) _ _ _ _ hpad0 (by sep_frame; exact Entails.rfl) ?_
    sym_steps; rw [show rb.sp - 432#64 + 336#64 - 96#64 = rb.sp - 432#64 + 240#64 by bv_omega]
    have hbufB0_len : bufB0.toNat + (bs0.length + 1) ≤ 2 ^ 64 := by simp at hleB0; omega
    have hspk0_steps : spkDecodeSteps (bs0.length + 1) .empty (b0 :: bs0) ≤ 5 := hspk0 (b0 :: bs0) hget0
    have hdec_k0_pre : DECODE_SPK_PHYS ≤ p2 ∧ DECODE_SPK_SLOTS ≤ s2 := ⟨by dsimp +zetaDelta only at *; omega, by dsimp +zetaDelta only at *; omega⟩
    sym_call (hintra.decode_kyber_pre_key_ok (rb.sp - 432#64 + 240#64) bufB0 .full (b0 :: bs0) p2 s2 nofun)
    let p2d := p2 - DECODE_SPK_PHYS; let s2d := s2 - DECODE_SPK_SLOTS
    have hm2d := m.Heap_mono (phys := p2d) (slots := s2d) (phys' := pEnd) (slots' := sEnd) (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega); $cont))

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_ot_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32)
    (b0 : BitVec 8) (bs0 : List (BitVec 8)) (err : _) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some (b0 :: bs0)) (hdec0 : KyberPreKeyRecord.deserialize (b0 :: bs0) = .error err) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  get_kyber_ot_deser_prologue (
    rw [hdec0]; dsimp only [KyberPreKeyResultOwn]; sym_open_inv as ⟨tail32, _, ht32⟩
    refine Reaches.mono_pre (by sep_rw [speOwn_to_any]; sep_rw [headRelocatable_speAnyOwn m.Block _ h248_bnd]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspe, _, htail_len, hrec_spe⟩
    rw [ptsTo_split40_at _ (rb.sp - 432#64 + 264#64) (rb.sp - 432#64 + 272#64) (rb.sp - 432#64 + 280#64) htail_len,
      show rb.sp - 432#64 + 240#64 + 8#64 + 8#64 = rb.sp - 432#64 + 256#64 by bv_omega, show rb.sp - 432#64 + 240#64 + 8#64 = rb.sp - 432#64 + 248#64 by bv_omega]
    (try sym_steps); free_ne_vec_cbz (bufB0, capB0, (b0 :: bs0), hcapB0_ne, hleB0, p2d, s2d)
    (try sym_steps); free_ne_vec_cbz (bufD, capD, nm, hcapD_ne, hleD, p2d, s2d); sym_steps; sym_stack_free
    refine Reaches.mono_pre (by
      norm_epilogue; sep_rw [fuse_split40_sret16 rb.x8 htail_len]; try sep_rw [fuse_32_sret56 rb.x8]
      have hspe : (ptsTo (rb.x8 + 8#64) .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 16#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block (rb.x8 + 8#64) .full := by
        rw [show rb.x8 + 16#64 = (rb.x8 + 8#64) + 8#64 by bv_omega]; exact hrec_spe (rb.x8 + 8#64) hsret8_bnd
      sep_rw [hspe]; sep_rw [pack_spk_err m.Block rb.x8 (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) (by unfold getKyberPreKeyOpt; dsimp only; rw [hget0]; dsimp only; rw [hdec0]) hsret]
      sep_rw [hm2d]; exact Entails.rfl) ?_
    sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩)

private theorem eq_restore_gpr_cs {rb0 r : MachineRegs} (h : CalleeSavedPreserved rb0 r) :
    r = { r with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23,
      x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } := by
  have h19 := h.x19_eq; have h20 := h.x20_eq; have h21 := h.x21_eq; have h22 := h.x22_eq
  have h23 := h.x23_eq; have h24 := h.x24_eq; have h25 := h.x25_eq; have h26 := h.x26_eq
  have h27 := h.x27_eq; have h28 := h.x28_eq; have h29 := h.x29_eq; have hsp := h.sp_eq
  cases r; dsimp only at *; rw [h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp]

set_option maxHeartbeats 400000 in
private theorem reaches_ok_0f0_to_1f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (rb0 : MachineRegs) (spF bufB bufD : BitVec 64) (capB capD pa sa : Nat) (bsB bsD : List (BitVec 8))
    (hrb : rb0.x0 = bufB ∧ rb0.x1 = BitVec.ofNat 64 capB ∧ rb0.x21 = bufD ∧ rb0.sp = spF)
    (hsp_al : spF.toNat % 16 = 0) (hcB_ne : capB ≠ 0) (hleB : bsB.length ≤ capB) (h63B : capB < 2 ^ 63) (hneB : bufB ≠ 0#64)
    (hcD_ne : capD ≠ 0) (hleD : bsD.length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64) :
    let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
    ReachesAt onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x0f0#64) (pl.atomAddr getKyberPreKeyPollAtom.id + 0x1f4#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗
        ptsTo bufB .full bsB ∗ ptsToUninit (bufB + BitVec.ofNat 64 bsB.length) (capB - bsB.length) ∗ m.Block bufB capB ∗
        ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗
        ptsTo bufD .full bsD ∗ ptsToUninit (bufD + BitVec.ofNat 64 bsD.length) (capD - bsD.length) ∗ m.Block bufD capD ∗ m.Heap pa sa)
      (∃ₛ r : MachineRegs, ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow spF stackCap ∗ ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗ m.Heap pa sa) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv1dc := hpl.no_veneers getKyberPreKeyPollAtom.id 0x1dc; have hv1f0 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x1f0
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hr0 : rb0 = { rb0 with x0 := bufB, x1 := BitVec.ofNat 64 capB, x21 := bufD, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4⟩; cases rb0; dsimp only at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4]
  dsimp only; unfold ReachesAt; rw [hr0]; sym_branch hbr_cbnzB
  · refine reaches_forget_vec_data bufB capB bsB hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
    sym_steps; free_ne_vec_cbz (bufD, capD, bsD, hcD_ne, hleD, pa, sa); sym_pack_post []
  · exfalso; exact hcB_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_cbnzB))

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_ot_ok_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32)
    (b0 : BitVec 8) (bs0 : List (BitVec 8)) (rec : KyberPreKeyRecord) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some (b0 :: bs0)) (hdec0 : KyberPreKeyRecord.deserialize (b0 :: bs0) = .ok rec) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  get_kyber_ot_deser_prologue (
    rw [hdec0]; dsimp only [KyberPreKeyResultOwn]
    refine Reaches.mono_pre (by sep_rw [headRelocatable_signedPreKeyRecordStructureOwn m.Block rec.signedPreKey _ h240_bnd]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspk, hw0_ne, htail_len, hrec_spk⟩
    rw [ptsTo_split80_at _ (rb.sp - 432#64 + 256#64) (rb.sp - 432#64 + 264#64) (rb.sp - 432#64 + 272#64) (rb.sp - 432#64 + 280#64) (rb.sp - 432#64 + 296#64) (rb.sp - 432#64 + 312#64) htail_len,
      show rb.sp - 432#64 + 240#64 + 8#64 = rb.sp - 432#64 + 248#64 by bv_omega]
    sym_steps; sym_branch hbr_cmn1
    · exfalso; simp at hbr_cmn1; exact cmn_neg1_ne hw0_ne hbr_cmn1
    · (try sym_steps); norm_epilogue; sym_bind_regs rbF0
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (reaches_ok_0f0_to_1f4 hpl hctx hext rbF0 (rb.sp - 432#64) bufB0 bufD capB0 capD p2d s2d (b0 :: bs0) nm ⟨rfl, rfl, rfl, rfl⟩ hspF_al hcapB0_ne hleB0 h63B0 hneB0 hcapD_ne hleD h63D hneD) ?_
      sym_open_inv as ⟨r1f4, hcs1f4⟩; dsimp +zetaDelta only [rbF0] at hcs1f4; clear rbF0
      rw [eq_restore_gpr_cs hcs1f4]; sym_steps; sym_stack_free
      refine Reaches.mono_pre (by
        norm_epilogue; sep_rw [fuse_split80_sret8 rb.x8 htail_len]
        have hres : (ptsTo rb.x8 .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 8#64) .full bsTail ∗ Hspk) ⊢
            PollReadySignedPreKeyResultOwn m.Block rb.x8 (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) := by
          unfold getKyberPreKeyOpt; dsimp only; rw [hget0]; dsimp only; rw [hdec0]; exact hrec_spk rb.x8 hsret
        sep_rw [hres]; sep_rw [hm2d]; exact Entails.rfl) ?_
      sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩)

private theorem simdCsEq_mk {a b : MachineRegs}
    (h8 : b.simd.v8.truncate 64 = a.simd.v8.truncate 64) (h9 : b.simd.v9.truncate 64 = a.simd.v9.truncate 64)
    (h10 : b.simd.v10.truncate 64 = a.simd.v10.truncate 64) (h11 : b.simd.v11.truncate 64 = a.simd.v11.truncate 64)
    (h12 : b.simd.v12.truncate 64 = a.simd.v12.truncate 64) (h13 : b.simd.v13.truncate 64 = a.simd.v13.truncate 64)
    (h14 : b.simd.v14.truncate 64 = a.simd.v14.truncate 64) (h15 : b.simd.v15.truncate 64 = a.simd.v15.truncate 64) :
    SimdCsEq a b :=
  { d8_eq := h8, d9_eq := h9, d10_eq := h10, d11_eq := h11, d12_eq := h12, d13_eq := h13, d14_eq := h14, d15_eq := h15 }

local macro "close_simd_cs" : tactic => `(tactic| (
  repeat (any_goals cases ‹CalleeSavedPreserved _ _›)
  repeat (any_goals refine And.intro ?_ ?_)
  any_goals apply simdCsEq_mk
  all_goals (try dsimp +zetaDelta only at *; first | rfl | assumption | simp only [*])))

set_option maxHeartbeats 400000 in
private theorem reaches_lr_0fc_to_140 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (rbPre : MachineRegs) (spF selfPtr pathPtr1 bufD bufB0 : BitVec 64)
    (capD capB0 p2 s2 : Nat) (dqLr dqPath1 dqFs : Dfrac) (entries : _) (dirBytes1 : _) (ch1 : _) (keyId : BitVec 32) (pad16_0 : List (BitVec 8))
    (hrb : rbPre.x1 = BitVec.ofNat 64 capB0 ∧ rbPre.x21 = bufD ∧ rbPre.x22 = bufB0 ∧ rbPre.x24 = selfPtr ∧ rbPre.x25 = BitVec.zeroExtend 64 keyId ∧ rbPre.x29 = spF + 336#64 ∧ rbPre.sp = spF)
    (hsp_al : spF.toNat % 16 = 0) (h168_bnd : (spF + 168#64).toNat + 24 ≤ 2 ^ 64) (h240_bnd : (spF + 240#64).toNat + 88 ≤ 2 ^ 64)
    (hp1 : pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64) (hvr1 : DirValidRead entries dirBytes1 ch1 (decimalBytes keyId.toNat))
    (hpad0 : pad16_0.length = 16) (hcapB0 : capB0 < 2 ^ 63) (hneB0 : bufB0 ≠ 0#64) (hcapD_ne : capD ≠ 0)
    (hleD : (decimalBytes keyId.toNat).length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (hp2 : DECIMAL_PHYS + DIR_GET_PHYS ≤ p2) (hs2 : DECIMAL_SLOTS + DIR_GET_SLOTS ≤ s2) :
    let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
    let nm := decimalBytes keyId.toNat
    ReachesAt onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x0fc#64) (pl.atomAddr getKyberPreKeyPollAtom.id + 0x140#64)
      (ctx ∗ regsOwn rbPre ∗ StackBelow spF stackCap ∗
        (if capB0 = 0 then emp else ptsTo bufB0 .full ([] : List (BitVec 8)) ∗ (ptsToUninit (bufB0 + 0#64) capB0 ∗ m.Block bufB0 capB0)) ∗
        ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 176#64) .full bufD ∗ ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length) ∗
        ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
        ptsToU64 (spF + 240#64) .full resultOkNeg2Word ∗ ptsToU64 (spF + 248#64) .full (BitVec.ofNat 64 capB0) ∗
        ptsToU64 (spF + 256#64) .full bufB0 ∗ ptsToU64 (spF + 264#64) .full 0#64 ∗ ptsTo ((spF + 240#64) + 32#64) .full pad16_0 ∗ ptsToUninit (spF + 288#64) 40 ∗
        DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap p2 s2)
      (∃ₛ (r : MachineRegs) (capD1 : Nat) (bufD1 : BitVec 64),
        ⌜(r.x19 = rbPre.x19 ∧ r.x20 = rbPre.x20 ∧ r.x21 = bufD1 ∧ r.x29 = spF + 336#64 ∧ r.sp = spF) ∧ SimdCsEq rbPre r ∧
          capD1 ≠ 0 ∧ nm.length ≤ capD1 ∧ capD1 < 2 ^ 63 ∧ bufD1 ≠ 0#64 ∧ bufD1.toNat + capD1 ≤ 2 ^ 64⌝ ∗
        regsOwn r ∗ StackBelow spF stackCap ∗ ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD1) ∗ ptsToU64 (spF + 176#64) .full bufD1 ∗
        ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length) ∗ ptsTo bufD1 .full nm ∗ ptsToUninit (bufD1 + BitVec.ofNat 64 nm.length) (capD1 - nm.length) ∗
        m.Block bufD1 capD1 ∗ ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 240#64) .full (dirGetOpt entries dirBytes1 ch1 nm) ∗
        ptsToUninit (spF + 288#64) 40 ∗ DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap (p2 - DECIMAL_PHYS - DIR_GET_PHYS) (s2 - DECIMAL_SLOTS - DIR_GET_SLOTS)) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv108 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x108; have hv11c := hpl.no_veneers getKyberPreKeyPollAtom.id 0x11c
  have hv128 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x128; have hv13c := hpl.no_veneers getKyberPreKeyPollAtom.id 0x13c
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hrPre : rbPre = { rbPre with
      x1 := BitVec.ofNat 64 capB0, x21 := bufD, x22 := bufB0,
      x24 := selfPtr, x25 := BitVec.zeroExtend 64 keyId, x29 := spF + 336#64, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4, h5, h6, h7⟩; cases rbPre; dsimp only at h1 h2 h3 h4 h5 h6 h7 ⊢; rw [h1, h2, h3, h4, h5, h6, h7]
  dsimp only; unfold ReachesAt; rw [hrPre]; clear hrPre
  refine reaches_bind_framed (nextPc := pl.atomAddr getKyberPreKeyPollAtom.id + 0x10c#64)
    (A := ctx ∗ regsOwn _ ∗ StackBelow spF _ ∗
      (if capB0 = 0 then emp else ptsTo bufB0 .full ([] : List (BitVec 8)) ∗ (ptsToUninit (bufB0 + 0#64) capB0 ∗ m.Block bufB0 capB0)) ∗
      m.Heap p2 s2)
    (Q := ∃ₛ r0 : MachineRegs, ⌜CalleeSavedPreserved { rbPre with
        x1 := BitVec.ofNat 64 capB0, x21 := bufD, x22 := bufB0,
        x24 := selfPtr, x25 := BitVec.zeroExtend 64 keyId, x29 := spF + 336#64, sp := spF } r0⌝ ∗
      regsOwn r0 ∗ StackBelow spF _ ∗ m.Heap p2 s2)
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt; sym_branch hcbz
      · have hc0 : capB0 = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcbz)
        simp only [hc0, ↓reduceIte]; sym_pack_post []
      · have hc_ne : capB0 ≠ 0 := fun h0 => by subst h0; simp at hcbz
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data bufB0 capB0 [] (Nat.zero_le capB0) (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB0 capB0 p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_pack_post [])
    ?_
  sym_open_inv as ⟨r0, hcs0⟩; rw [eq_restore_gpr_cs hcs0]
  sym_steps; free_ne_vec_cbz (bufD, capD, (decimalBytes keyId.toNat), hcapD_ne, hleD, p2, s2)
  refine reaches_forget_vecHdr24 (spF + 168#64) _ _ _ (by
    rw [show (spF + 168#64) + 8#64 = spF + 176#64 by bv_omega,
      show (spF + 168#64) + 16#64 = spF + 184#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reset_slot240 spF _ _ _ _ hpad0 (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 keyId))).truncate 32 = keyId := by rw [mov_w_id]; simp
  have hdec2_pre : (spF + 168#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ p2 ∧ DECIMAL_SLOTS ≤ s2 := ⟨h168_bnd, by omega, by omega⟩
  sym_call (hintra.decimal_ok (spF + 168#64) keyId p2 s2)
  unfold RustVecU8Own; sym_open_inv as ⟨capD1, bufD1, _, hleD1, h63D1, hneD1, hbufD1⟩
  have hcapD1_ne : capD1 ≠ 0 := by have := decimalBytes_length_pos keyId.toNat; omega
  simp only [hcapD1_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]
  rw [show spF + 336#64 - 96#64 = spF + 240#64 by bv_omega]
  have hget1_pre : (spF + 240#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 ∧
      bufD1.toNat + (decimalBytes keyId.toNat).length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes1 ch1 (decimalBytes keyId.toNat) ∧
      DIR_GET_PHYS ≤ p2 - DECIMAL_PHYS ∧ DIR_GET_SLOTS ≤ s2 - DECIMAL_SLOTS :=
    ⟨by omega, hp1, by omega, hvr1, by omega, by omega⟩
  sym_call (hintra.dir_get_ok (spF + 240#64) (selfPtr + 40#64) pathPtr1 bufD1
    dqLr dqPath1 .full dqFs entries dirBytes1 ch1 (decimalBytes keyId.toNat) (p2 - DECIMAL_PHYS) (s2 - DECIMAL_SLOTS))
  sym_bind_regs rbEnd; sym_pack_post [rbEnd, capD1, bufD1]; close_simd_cs

set_option hygiene false in
local macro "get_kyber_lr_prologue" cont:tactic : tactic => `(tactic| (
  get_kyber_prologue
  rw [show dirGetOpt entries dirBytes0 ch0 nm = some [] from hget0]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16_0, _, _, hpad0⟩
  rw [show rb.sp - 432#64 + 240#64 + 8#64 = rb.sp - 432#64 + 248#64 by bv_omega]
  unfold RustVecU8Own; sym_open_inv as ⟨capB0, bufB0, _, hleB0, h63B0, hneB0, hbufB0⟩
  simp only [List.length_nil, ↓reduceIte]
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_steps; sym_bind_regs rbPre
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (reaches_lr_0fc_to_140 hpl hctx hext hintra rbPre (rb.sp - 432#64) selfPtr pathPtr1 bufD bufB0
      capD capB0 p2 s2 dqLr dqPath1 dqFs entries dirBytes1 ch1 id pad16_0
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hspF_al h168_bnd h240_bnd hp1 hvr1 hpad0 h63B0 hneB0
      hcapD_ne hleD h63D hneD (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)) ?_
  sym_open_inv as ⟨r140, capD1, bufD1, h19_140, h20_140, h21_140, h29_140, hsp_140, hsimd140, hcapD1_ne, hleD1, h63D1, hneD1, hbufD1⟩
  dsimp +zetaDelta only [rbPre] at h19_140 h20_140 hsimd140
  rw [eq_regs_140 ⟨h19_140, h20_140, h21_140, h29_140, hsp_140⟩]; clear h19_140 h20_140 h21_140 h29_140 hsp_140 rbPre
  let p4 := p2 - DECIMAL_PHYS - DIR_GET_PHYS; let s4 := s2 - DECIMAL_SLOTS - DIR_GET_SLOTS; $cont))

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_lr_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some []) (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat) = none) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  get_kyber_lr_prologue (
    have hm4 := m.Heap_mono (phys := p4) (slots := s4) (phys' := pEnd) (slots' := sEnd) (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)
    rw [show dirGetOpt entries dirBytes1 ch1 nm = none from hget1]; dsimp only [ResultNeg2AnyErrOwn]
    refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (rb.sp - 432#64 + 240#64) (by omega)]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
    rw [ptsTo_split40_at _ (rb.sp - 432#64 + 256#64) (rb.sp - 432#64 + 264#64) (rb.sp - 432#64 + 272#64) htail_len, show rb.sp - 432#64 + 240#64 + 8#64 = rb.sp - 432#64 + 248#64 by bv_omega]
    sym_steps; sym_branch hbr_cmn1
    · (try sym_steps); free_ne_vec_cbz (bufD1, capD1, nm, hcapD1_ne, hleD1, p4, s4); sym_steps; sym_stack_free
      refine Reaches.mono_pre (by
        norm_epilogue; sep_rw [fuse_split40_sret16 rb.x8 htail_len]; try sep_rw [fuse_32_sret56 rb.x8]
        have hspe : (ptsTo (rb.x8 + 8#64) .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 16#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block (rb.x8 + 8#64) .full := by
          rw [show rb.x8 + 16#64 = (rb.x8 + 8#64) + 8#64 by bv_omega]; exact hrec_spe (rb.x8 + 8#64) hsret8_bnd
        sep_rw [hspe]; sep_rw [pack_spk_err m.Block rb.x8 (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) (by unfold getKyberPreKeyOpt; dsimp only; rw [hget0]; dsimp only; rw [hget1]) hsret]
        sep_rw [hm4]; exact Entails.rfl) ?_
      dsimp only [SimdCsEq] at hsimd140; sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
    · exfalso; simp at hbr_cmn1; exact cmn_neg2_ne hw0_ne hbr_cmn1)

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_lr_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some []) (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat) = some []) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  get_kyber_lr_prologue (
    have hm4 := m.Heap_mono (phys := p4) (slots := s4) (phys' := pEnd) (slots' := sEnd) (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)
    rw [show dirGetOpt entries dirBytes1 ch1 nm = some [] from hget1]; dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16_1, _, _, hpad1⟩
    rw [show rb.sp - 432#64 + 240#64 + 8#64 = rb.sp - 432#64 + 248#64 by bv_omega]; unfold RustVecU8Own; sym_open_inv as ⟨capB1, bufB1, _, hleB1, h63B1, hneB1, hbufB1⟩
    simp only [List.length_nil, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_steps; sym_bind_regs rbFree
    refine reaches_bind_framed (nextPc := pl.atomAddr getKyberPreKeyPollAtom.id + 0x274#64)
      (A := ctx ∗ regsOwn rbFree ∗ StackBelow (rb.sp - 432#64) _ ∗
        (if capB1 = 0 then emp else ptsTo bufB1 .full ([] : List (BitVec 8)) ∗ (ptsToUninit (bufB1 + 0#64) capB1 ∗ m.Block bufB1 capB1)) ∗ m.Heap p4 s4)
      (Q := ∃ₛ rF : MachineRegs, ⌜CalleeSavedPreserved rbFree rF⌝ ∗ regsOwn rF ∗ StackBelow (rb.sp - 432#64) _ ∗ m.Heap p4 s4)
      (by sep_frame; exact Entails.rfl)
      (by
        unfold ReachesAt; sym_branch hcbz
        · have hc0 : capB1 = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcbz)
          dsimp only [rbFree]; simp only [hc0, ↓reduceIte]; sym_pack_post []
        · have hc_ne : capB1 ≠ 0 := fun h0 => by subst h0; simp at hcbz
          dsimp only [rbFree]; simp only [hc_ne, ↓reduceIte]
          refine reaches_forget_vec_data bufB1 capB1 [] (Nat.zero_le capB1) (by omega) (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB1 capB1 p4 s4 hdropPl hext.runtimeCtx hext.mallocCtx)
          sym_pack_post []) ?_
    sym_open_inv as ⟨rF, hcsF⟩; rw [eq_restore_gpr_cs hcsF]; dsimp +zetaDelta only [rbFree] at hcsF ⊢; clear rbFree
    sym_steps; free_ne_vec_cbz (bufD1, capD1, nm, hcapD1_ne, hleD1, p4, s4); sym_steps; sym_stack_free
    refine Reaches.mono_pre (by
      norm_epilogue; sep_rw [spe_copy_tag_15_sret8 m.Block rb.x8 hsret8_bnd]; try sep_rw [fuse_32_sret56 rb.x8]
      sep_rw [pack_spk_err m.Block rb.x8 (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) (by unfold getKyberPreKeyOpt; dsimp only; rw [hget0]; dsimp only; rw [hget1]) hsret]
      sep_rw [hm4]; exact Entails.rfl) ?_
    dsimp only [SimdCsEq] at hsimd140; sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩)

private theorem eq_regs_168 {r : MachineRegs} {x19v x20v x21v x22v x29v spv : BitVec 64}
    (h : r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = x22v ∧ r.x29 = x29v ∧ r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x21 := x21v, x22 := x22v, x29 := x29v, sp := spv } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩; cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6]

set_option maxHeartbeats 400000 in
private theorem reaches_lr_140_to_168 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (rb0 : MachineRegs) (spF pinBoxPtr sretPtr bufD1 v8 : BitVec 64) (p4 s4 : Nat) (b1 : BitVec 8) (bs1 : List (BitVec 8))
    (hrb : rb0.x19 = pinBoxPtr ∧ rb0.x20 = sretPtr ∧ rb0.x21 = bufD1 ∧ rb0.x29 = spF + 336#64 ∧ rb0.sp = spF)
    (hsp_al : spF.toNat % 16 = 0) (h240_bnd : (spF + 240#64).toNat + 88 ≤ 2 ^ 64)
    (hlen_fc1 : (b1 :: bs1).length ≤ FILE_CAP) (hspk1_steps : spkDecodeSteps (bs1.length + 1) .empty (b1 :: bs1) ≤ 5)
    (hp4 : DECODE_SPK_PHYS ≤ p4) (hs4 : DECODE_SPK_SLOTS ≤ s4) :
    let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
    ReachesAt onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x140#64) (pl.atomAddr getKyberPreKeyPollAtom.id + 0x168#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗ ptsToU64 (spF + 8#64) .full v8 ∗
        ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 240#64) .full (some (b1 :: bs1)) ∗
        ptsToUninit (spF + 288#64) 40 ∗ m.Heap p4 s4)
      (∃ₛ (r : MachineRegs) (capB1 : Nat) (bufB1 : BitVec 64),
        ⌜(r.x19 = pinBoxPtr ∧ r.x20 = sretPtr ∧ r.x21 = bufD1 ∧ r.x22 = bufB1 ∧ r.x29 = spF + 336#64 ∧ r.sp = spF) ∧
          SimdCsEq rb0 r ∧ capB1 ≠ 0 ∧ (b1 :: bs1).length ≤ capB1 ∧ capB1 < 2 ^ 63 ∧ bufB1 ≠ 0#64 ∧ bufB1.toNat + capB1 ≤ 2 ^ 64⌝ ∗
        regsOwn r ∗ StackBelow spF stackCap ∗ ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 capB1) ∗
        KyberPreKeyResultOwn m.Block (spF + 240#64) .full (KyberPreKeyRecord.deserialize (b1 :: bs1)) ∗
        ptsTo bufB1 .full (b1 :: bs1) ∗ ptsToUninit (bufB1 + BitVec.ofNat 64 (b1 :: bs1).length) (capB1 - (b1 :: bs1).length) ∗
        m.Block bufB1 capB1 ∗ m.Heap (p4 - DECODE_SPK_PHYS) (s4 - DECODE_SPK_SLOTS)) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv164 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x164
  have hr0 : rb0 = { rb0 with x19 := pinBoxPtr, x20 := sretPtr, x21 := bufD1, x29 := spF + 336#64, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4, h5⟩; cases rb0; dsimp only at *; rw [h1, h2, h3, h4, h5]
  dsimp only; unfold ReachesAt; rw [hr0]; clear hr0
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16_1, _, _, hpad1⟩
  rw [show spF + 240#64 + 8#64 = spF + 248#64 by bv_omega]; unfold RustVecU8Own; sym_open_inv as ⟨capB1, bufB1, _, hleB1, h63B1, hneB1, hbufB1⟩
  have hcapB1_ne : capB1 ≠ 0 := by simp at hleB1; omega
  simp only [hcapB1_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_branch hbr_len1
  · exfalso; have : (b1 :: bs1).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB1 ⊢; omega)).mp (by simpa using hbr_len1); simp at this
  · refine reset_slot240 spF _ _ _ _ hpad1 (by sep_frame; exact Entails.rfl) ?_
    sym_steps; rw [show spF + 336#64 - 96#64 = spF + 240#64 by bv_omega]
    have hbufB1_len : bufB1.toNat + (bs1.length + 1) ≤ 2 ^ 64 := by simp at hleB1; omega
    have hdec_k1_pre : DECODE_SPK_PHYS ≤ p4 ∧ DECODE_SPK_SLOTS ≤ s4 := ⟨hp4, hs4⟩
    sym_call (hintra.decode_kyber_pre_key_ok (spF + 240#64) bufB1 .full (b1 :: bs1) p4 s4 nofun)
    sym_bind_regs rbEnd; sym_pack_post [rbEnd, capB1, bufB1]; close_simd_cs

set_option hygiene false in
local macro "get_kyber_lr_deser_prologue" cont:tactic : tactic => `(tactic| (
  get_kyber_lr_prologue (
    rw [show dirGetOpt entries dirBytes1 ch1 nm = some (b1 :: bs1) from hget1]; sym_bind_regs rb140
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (reaches_lr_140_to_168 hpl hctx hintra rb140 (rb.sp - 432#64) rb.x0 rb.x8 bufD1 _ p4 s4 b1 bs1
        ⟨rfl, rfl, rfl, rfl, rfl⟩ hspF_al h240_bnd (dirGetOpt_length_le_file_cap hvr1 hget1) (hspk1 (b1 :: bs1) hget1)
        (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)) ?_
    sym_open_inv as ⟨r168, capB1, bufB1, h19_168, h20_168, h21_168, h22_168, h29_168, hsp_168, hsimd168, hcapB1_ne, hleB1, h63B1, hneB1, hbufB1⟩
    dsimp +zetaDelta only [rb140] at hsimd168; clear rb140
    rw [eq_regs_168 ⟨h19_168, h20_168, h21_168, h22_168, h29_168, hsp_168⟩]; clear h19_168 h20_168 h21_168 h22_168 h29_168 hsp_168
    rw [show p4 - DECODE_SPK_PHYS = pEnd by dsimp +zetaDelta only at *; omega, show s4 - DECODE_SPK_SLOTS = sEnd by dsimp +zetaDelta only at *; omega]; $cont)))

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_lr_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32)
    (b1 : BitVec 8) (bs1 : List (BitVec 8)) (err : _) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some []) (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat) = some (b1 :: bs1))
    (hdec1 : KyberPreKeyRecord.deserialize (b1 :: bs1) = .error err) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  get_kyber_lr_deser_prologue (
    rw [hdec1]; dsimp only [KyberPreKeyResultOwn]; sym_open_inv as ⟨tail32, _, ht32⟩
    refine Reaches.mono_pre (by sep_rw [speOwn_to_any]; sep_rw [headRelocatable_speAnyOwn m.Block _ h248_bnd]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspe, _, htail_len, hrec_spe⟩
    rw [ptsTo_split40_at _ (rb.sp - 432#64 + 264#64) (rb.sp - 432#64 + 272#64) (rb.sp - 432#64 + 280#64) htail_len,
      show rb.sp - 432#64 + 240#64 + 8#64 + 8#64 = rb.sp - 432#64 + 256#64 by bv_omega, show rb.sp - 432#64 + 240#64 + 8#64 = rb.sp - 432#64 + 248#64 by bv_omega]
    (try sym_steps); free_ne_vec_cbz (bufB1, capB1, (b1 :: bs1), hcapB1_ne, hleB1, pEnd, sEnd)
    (try sym_steps); free_ne_vec_cbz (bufD1, capD1, nm, hcapD1_ne, hleD1, pEnd, sEnd); sym_steps; sym_stack_free
    refine Reaches.mono_pre (by
      norm_epilogue; sep_rw [fuse_split40_sret16 rb.x8 htail_len]; try sep_rw [fuse_32_sret56 rb.x8]
      have hspe : (ptsTo (rb.x8 + 8#64) .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 16#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block (rb.x8 + 8#64) .full := by
        rw [show rb.x8 + 16#64 = (rb.x8 + 8#64) + 8#64 by bv_omega]; exact hrec_spe (rb.x8 + 8#64) hsret8_bnd
      sep_rw [hspe]; sep_rw [pack_spk_err m.Block rb.x8 (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) (by unfold getKyberPreKeyOpt; dsimp only; rw [hget0]; dsimp only; rw [hget1]; dsimp only; rw [hdec1]) hsret]; exact Entails.rfl) ?_
    dsimp only [SimdCsEq] at hsimd140 hsimd168; sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩)

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_lr_ok_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32)
    (b1 : BitVec 8) (bs1 : List (BitVec 8)) (rec : KyberPreKeyRecord) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some []) (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat) = some (b1 :: bs1))
    (hdec1 : KyberPreKeyRecord.deserialize (b1 :: bs1) = .ok rec) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  get_kyber_lr_deser_prologue (
    rw [hdec1]; dsimp only [KyberPreKeyResultOwn]
    refine Reaches.mono_pre (by sep_rw [headRelocatable_signedPreKeyRecordStructureOwn m.Block rec.signedPreKey _ h240_bnd]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspk, hw0_ne, htail_len, hrec_spk⟩
    rw [ptsTo_split80_at _ (rb.sp - 432#64 + 256#64) (rb.sp - 432#64 + 264#64) (rb.sp - 432#64 + 272#64)
      (rb.sp - 432#64 + 280#64) (rb.sp - 432#64 + 296#64) (rb.sp - 432#64 + 312#64) htail_len,
      show rb.sp - 432#64 + 240#64 + 8#64 = rb.sp - 432#64 + 248#64 by bv_omega]
    sym_steps; sym_branch hbr_cmn2
    · exfalso; simp at hbr_cmn2; exact cmn_neg1_ne hw0_ne hbr_cmn2
    · (try sym_steps); sym_branch hbr_cmn2'
      · sym_steps; sym_bind_regs rbF1
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (reaches_ok_0f0_to_1f4 hpl hctx hext rbF1 (rb.sp - 432#64) bufB1 bufD1 capB1 capD1 pEnd sEnd (b1 :: bs1) nm
            ⟨rfl, rfl, rfl, rfl⟩ hspF_al hcapB1_ne hleB1 h63B1 hneB1 hcapD1_ne hleD1 h63D1 hneD1) ?_
        sym_open_inv as ⟨r1f4, hcs1f4⟩; dsimp +zetaDelta only [rbF1] at hcs1f4; clear rbF1
        rw [eq_restore_gpr_cs hcs1f4]; sym_steps; sym_stack_free
        refine Reaches.mono_pre (by
          norm_epilogue; sep_rw [fuse_split80_sret8 rb.x8 htail_len]
          have hres : (ptsTo rb.x8 .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 8#64) .full bsTail ∗ Hspk) ⊢
              PollReadySignedPreKeyResultOwn m.Block rb.x8 (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) := by
            unfold getKyberPreKeyOpt; dsimp only; rw [hget0]; dsimp only; rw [hget1]; dsimp only; rw [hdec1]; dsimp only [PollReadySignedPreKeyResultOwn]
            exact hrec_spk rb.x8 hsret
          sep_rw [hres]; exact Entails.rfl) ?_
        dsimp only [SimdCsEq] at hsimd140 hsimd168; sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
      · exfalso; simp [bne] at hbr_cmn2 hbr_cmn2'; rw [hbr_cmn2'] at hbr_cmn2; exact hbr_cmn2 rfl)

theorem kyber_pre_key_files_get_kyber_pre_key_poll_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64) (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes0 dirBytes1 : List (BitVec 8)) (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  match hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) with
  | none => exact get_kyber_poll_ot_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail hget0
  | some (b0 :: bs0) =>
    match hdec0 : KyberPreKeyRecord.deserialize (b0 :: bs0) with
    | .error err => exact get_kyber_poll_ot_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id b0 bs0 err physAvail slotsAvail hget0 hdec0
    | .ok rec => exact get_kyber_poll_ot_ok_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id b0 bs0 rec physAvail slotsAvail hget0 hdec0
  | some [] =>
    match hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat) with
    | none => exact get_kyber_poll_lr_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail hget0 hget1
    | some [] => exact get_kyber_poll_lr_empty_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail hget0 hget1
    | some (b1 :: bs1) =>
      match hdec1 : KyberPreKeyRecord.deserialize (b1 :: bs1) with
      | .error err => exact get_kyber_poll_lr_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id b1 bs1 err physAvail slotsAvail hget0 hget1 hdec1
      | .ok rec => exact get_kyber_poll_lr_ok_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id b1 bs1 rec physAvail slotsAvail hget0 hget1 hdec1

end LibsignalBinary.Proofs.Cli.StoresKyber2
