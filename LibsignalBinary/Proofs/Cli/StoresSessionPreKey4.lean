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
public import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2

/-!
# `OneTimePreKeyFiles::get_pre_key` & `SignedPreKeyFiles::get_signed_pre_key` Poll Proofs (`Cli.StoresSessionPreKey4`)

Proves the `0-sorry` `AbiCallOk` contracts for `OneTimePreKeyFiles::get_pre_key::{closure#0}` and
`SignedPreKeyFiles::get_signed_pre_key::{closure#0}` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresSessionPreKey4

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches fdCredit fsEntries
  ptsTo ptsToU64 ptsToU128 ptsToUninit ptsTo_append sepExists_intro pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.RecordCodecs (PreKeyRecord SignedPreKeyRecordStructure KyberPreKeyRecord)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_length_pos KyberPreKeyResultOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_forget_vec_data ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS DIR_GET_PHYS DIR_GET_SLOTS
  DECODE_SPK_PHYS DECODE_SPK_SLOTS DirValidRead dirGetOpt spkDecodeSteps SpkFileBounded
  PreKeyRecordResultOwn PollReadyPreKeyResultOwn PollReadySignedPreKeyResultOwn BoxedFuture16IdOwn
  decimalSpec_frameX16 decimalSpec_frameX30 decodeKyberPreKeySpec_frameX16
  decodeKyberPreKeySpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (preKeyRecordDeserializeSpec_frameX16
  preKeyRecordDeserializeSpec_frameX30 CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx
  CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (getPreKeyPollAtom getSignedPreKeyPollAtom
  mov_w_id dirGetOpt_length_le_file_cap headRelocatable_speAnyOwn headRelocatable_preKeyRecordOwn
  headRelocatable_signedPreKeyRecordStructureOwn dropGlueSpeCopyWordSpec_frameX16
  dropGlueSpeCopyWordSpec_frameX30 cli_drop_glue_spe_copy_word_ok)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (ptsTo_split40 ptsTo_split48 ptsTo_split80
  speOwn_to_any spe_copy_tag_own reaches_init_u64 reaches_init_u128 reaches_reset_dir_get_slot
  cmn_neg2_ne cmn_neg1_ne)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  decimalSpec_frameX16 decimalSpec_frameX30
  decodeKyberPreKeySpec_frameX16 decodeKyberPreKeySpec_frameX30
  dirGetSpec_frameX16 dirGetSpec_frameX30
  preKeyRecordDeserializeSpec_frameX16 preKeyRecordDeserializeSpec_frameX30
  dropGlueSpeCopyWordSpec_frameX16 dropGlueSpeCopyWordSpec_frameX30

@[expose] def getPreKeyOpt (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) : Option PreKeyRecord :=
  match dirGetOpt entries dirBytes changed (decimalBytes id.toNat) with
  | some (b :: bs) => (PreKeyRecord.deserialize (b :: bs)).toOption
  | _ => none

@[expose] def getPreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (id : BitVec 32) (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 33024 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let nm := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes changed nm ∧
      DECIMAL_PHYS + DIR_GET_PHYS + codecPhys ≤ physAvail ∧
      DECIMAL_SLOTS + DIR_GET_SLOTS + codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 56 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadyPreKeyResultOwn m.Block sretPtr (getPreKeyOpt entries dirBytes changed id) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗
    ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + codecPhys))
      (slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + codecSlots))

#derive_abi_frames getPreKeyPollSpec

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl
private theorem leBytes128_len (q : BitVec 128) : (leBytes128 q).length = 16 := rfl
private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice Arm64.leBytes64; rfl
private theorem ldp_pair_fst (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice_leBytes64_pair]; simp
private theorem ldp_pair_snd (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice_leBytes64_pair]; simp

private theorem ptsTo_append_full (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo p .full (bs1 ++ bs2) = (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 bs1.length) .full bs2) :=
  ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) hbnd
private theorem ptsTo_leBytes64_pair (p : BitVec 64) (a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) := by
  simpa using ptsTo_append_full p (leBytes64 a) (leBytes64 b) (by simp only [leBytes64_len]; decide)
private theorem ptsTo_add_assoc (p a b : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo (p + a + b) dq bs = ptsTo (p + (a + b)) dq bs := by rw [BitVec.add_assoc]
set_option hygiene false in
local macro "norm_epilogue" : tactic => `(tactic| (
  try simp only [ldp_pair_fst, ldp_pair_snd, ptsTo_leBytes64_pair, ptsTo_add_assoc, BitVec.reduceAdd]))
private theorem bv_add_ofNat (p : BitVec 64) (m n : Nat) :
    (p + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
private theorem fuse_split40_sret16 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    (ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗
      ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 32#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗
      ptsTo (p + 40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 24) 0))) ⊢ ptsTo (p + 16#64) .full bs := by
  have h40 := (ptsTo_split40 (p + 16#64) h).symm; unfold ptsToU64 ptsToU128 at h40
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h40; exact Entails.of_eq h40
private theorem fuse_split48_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    (ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗
      ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗
      ptsTo (p + 32#64) .full (leBytes64 (word64OfBytesLE (bs.drop 24) 0)) ∗
      ptsTo (p + 40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 32) 0))) ⊢ ptsTo (p + 8#64) .full bs := by
  have h48 := (ptsTo_split48 (p + 8#64) h).symm; unfold ptsToU64 ptsToU128 at h48
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h48; exact Entails.of_eq h48
private theorem fuse_split80_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 80) :
    (ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗
      ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗
      ptsTo (p + 32#64) .full (leBytes64 (word64OfBytesLE (bs.drop 24) 0)) ∗
      ptsTo (p + 40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 32) 0)) ∗
      ptsTo (p + 56#64) .full (leBytes128 (word128OfBytesLE (bs.drop 48) 0)) ∗
      ptsTo (p + 72#64) .full (leBytes128 (word128OfBytesLE (bs.drop 64) 0))) ⊢ ptsTo (p + 8#64) .full bs := by
  have h80 := (ptsTo_split80 (p + 8#64) h).symm; unfold ptsToU64 ptsToU128 at h80
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h80; exact Entails.of_eq h80
private theorem fuse_40_sret8 (p : BitVec 64) {w1 w2 w3 : BitVec 64} {q4 : BitVec 128} :
    (ptsTo (p + 16#64) .full (leBytes64 w1) ∗ ptsTo (p + 24#64) .full (leBytes64 w2) ∗
      ptsTo (p + 32#64) .full (leBytes64 w3) ∗ ptsTo (p + 40#64) .full (leBytes128 q4)) ⊢
      ptsTo (p + 16#64) .full (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4) := by
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 40 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  rw [ptsTo_append_full (p + 16#64) _ (leBytes128 q4) (hb (by simp)),
    show (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) : List _).length = 24 from rfl,
    ptsTo_append_full (p + 16#64) _ (leBytes64 w3) (hb (by simp)),
    show ((leBytes64 w1 ++ leBytes64 w2) : List _).length = 16 from rfl,
    ptsTo_append_full (p + 16#64) (leBytes64 w1) (leBytes64 w2) (hb (by simp)), leBytes64_len]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm
private theorem fuse_32_sret56 (p : BitVec 64) {q0 q1 : BitVec 128} :
    (ptsTo (p + 56#64) .full (leBytes128 q0) ∗ ptsTo (p + 72#64) .full (leBytes128 q1)) ⊢
      ptsTo (p + 56#64) .full (leBytes128 q0 ++ leBytes128 q1) := by
  rw [ptsTo_append_full (p + 56#64) (leBytes128 q0) (leBytes128 q1) (by simp only [leBytes128_len]; decide), leBytes128_len]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm

private theorem of_bne_zero_false {x : BitVec 64} (h : (x != 0#64) = false) : (x == 0#64) = true := by
  cases h0 : (x == 0#64) <;> simp [bne, h0] at h ⊢

private theorem spe_copy_tag_40_sret8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (tag : Nat) (tagWord : BitVec 64) {w1 w2 w3 : BitVec 64} {q4 : BitVec 128}
    (hp : (p + 8#64).toNat + 48 ≤ 2 ^ 64) (htag : tag = 13 ∨ tag = 14)
    (htw : speTagBaseWord + BitVec.ofNat 64 tag = tagWord) :
    (ptsTo (p + 8#64) .full (leBytes64 tagWord) ∗ ptsTo (p + 16#64) .full (leBytes64 w1) ∗
      ptsTo (p + 24#64) .full (leBytes64 w2) ∗ ptsTo (p + 32#64) .full (leBytes64 w3) ∗
      ptsTo (p + 40#64) .full (leBytes128 q4)) ⊢
      SignalProtocolErrorAnyOwn block (p + 8#64) .full := by
  subst htw; sep_rw [fuse_40_sret8 p]
  have hbs : (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4).length = 40 := by simp
  rcases htag with rfl | rfl
  · have h := spe_copy_tag_own block (p + 8#64) 13 hp (by decide) hbs
    unfold ptsToU64 at h; rw [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at h; sep_rw [h]; exact Entails.rfl
  · have h := spe_copy_tag_own block (p + 8#64) 14 hp (by decide) hbs
    unfold ptsToU64 at h; rw [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at h; sep_rw [h]; exact Entails.rfl

private theorem pack_pk_err (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option PreKeyRecord) (hopt : opt = none) (hp : p.toNat + 56 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ SignalProtocolErrorAnyOwn block (p + 8#64) .full) ⊢
      PollReadyPreKeyResultOwn block p opt := by
  subst hopt; unfold PollReadyPreKeyResultOwn ptsToU64; exact pure_sepConj_intro_left hp (by sep_perm)
private theorem pack_spk_err (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option SignedPreKeyRecordStructure) {q0 q1 : BitVec 128}
    (hopt : opt = none) (hp : p.toNat + 88 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ SignalProtocolErrorAnyOwn block (p + 8#64) .full ∗
      ptsTo (p + 56#64) .full (leBytes128 q0 ++ leBytes128 q1)) ⊢ PollReadySignedPreKeyResultOwn block p opt := by
  subst hopt; unfold PollReadySignedPreKeyResultOwn ptsToU64
  apply Entails.trans _ (sepExists_intro _ (leBytes128 q0 ++ leBytes128 q1))
  exact pure_sepConj_intro_left ⟨hp, by simp⟩ (by sep_perm)

set_option hygiene false in
local macro "free_empty_vec_cbz_cont" capV:ident bufV:ident paV:term:max saV:term:max
    cont:tactic : tactic => `(tactic| (
  by_cases hc0 : $capV = 0
  · subst hc0; simp only [List.length_nil, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_steps; $cont
  · simp only [List.length_nil, hc0, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_steps
    sym_branch hcbz
    · exfalso; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcbz))
    · refine reaches_forget_vec_data $bufV $capV [] (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m $bufV $capV $paV $saV hdropPl hext.runtimeCtx hext.mallocCtx); $cont))

set_option hygiene false in
local macro "free_empty_vec_cbnz_cont" capV:ident bufV:ident paV:term:max saV:term:max
    cont:tactic : tactic => `(tactic| (
  by_cases hc0 : $capV = 0
  · subst hc0; simp only [List.length_nil, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_steps; $cont
  · simp only [List.length_nil, hc0, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_steps
    sym_branch hcbnz
    · refine reaches_forget_vec_data $bufV $capV [] (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m $bufV $capV $paV $saV hdropPl hext.runtimeCtx hext.mallocCtx); $cont
    · exfalso; exact hc0 ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hcbnz))))

/-! ## 1. `OneTimePreKeyFiles::get_pre_key::{closure#0}` -/

set_option hygiene false in
local macro "get_pre_key_prologue" : tactic => `(tactic| (
  have hcode : ctx ⊢ CodeAtomLoaded getPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv40 := hpl.no_veneers getPreKeyPollAtom.id 0x40; have hv54 := hpl.no_veneers getPreKeyPollAtom.id 0x54
  have hv78 := hpl.no_veneers getPreKeyPollAtom.id 0x78; have hvb0 := hpl.no_veneers getPreKeyPollAtom.id 0xb0
  have hve0 := hpl.no_veneers getPreKeyPollAtom.id 0xe0; have hv10c := hpl.no_veneers getPreKeyPollAtom.id 0x10c
  have hv120 := hpl.no_veneers getPreKeyPollAtom.id 0x120; have hv144 := hpl.no_veneers getPreKeyPollAtom.id 0x144
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [getPreKeyPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hpath, hvread, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture16IdOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sym_stack_alloc 256; sym_steps
  have hspF : (rb.sp - 256#64).toNat + 256 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 256 + 256 ≤ _; omega
  refine reaches_init_u128 (rb.sp - 256#64) (by sep_frame; exact Entails.rfl) fun _ =>
    reaches_init_u128 ((rb.sp - 256#64) + 16#64) (by sep_frame; exact Entails.rfl) fun _ =>
    reaches_init_u128 ((rb.sp - 256#64) + 32#64) (by sep_frame; exact Entails.rfl) fun _ =>
    reaches_init_u128 ((rb.sp - 256#64) + 80#64) (by sep_frame; exact Entails.rfl) fun _ => ?_
  have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id))).truncate 32 = id := by rw [mov_w_id]; simp
  have hdec_pre : ((rb.sp - 256#64) + 56#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ physAvail ∧ DECIMAL_SLOTS ≤ slotsAvail := by
    refine ⟨?_, by omega, by omega⟩
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 256#64).toNat + 56 < _; omega)]; change (rb.sp - 256#64).toNat + 56 + 24 ≤ _; omega
  sym_call (hintra.decimal_ok ((rb.sp - 256#64) + 56#64) id physAvail slotsAvail)
  let nm := decimalBytes id.toNat; let p1 := physAvail - DECIMAL_PHYS; let s1 := slotsAvail - DECIMAL_SLOTS
  unfold RustVecU8Own; sym_open_inv as ⟨capD, bufD, _, hleD, h63D, hneD, hbufD⟩
  have hcapD_ne : capD ≠ 0 := by have := decimalBytes_length_pos id.toNat; omega
  simp only [hcapD_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]
  have h104_bnd : ((rb.sp - 256#64) + 104#64).toNat + 56 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 256#64).toNat + 104 < _; omega)]; change (rb.sp - 256#64).toNat + 104 + 56 ≤ _; omega
  rw [show (rb.sp - 256#64) + 160#64 - 56#64 = (rb.sp - 256#64) + 104#64 by bv_omega]
  have hget_pre : ((rb.sp - 256#64) + 104#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      bufD.toNat + nm.length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes changed nm ∧ DIR_GET_PHYS ≤ p1 ∧ DIR_GET_SLOTS ≤ s1 :=
    ⟨by omega, hpath, by dsimp +zetaDelta only at *; omega, hvread, by dsimp +zetaDelta only at *; omega, by dsimp +zetaDelta only at *; omega⟩
  sym_call (hintra.dir_get_ok ((rb.sp - 256#64) + 104#64) selfPtr pathPtr bufD dqDir dqPath .full dqFs entries dirBytes changed nm p1 s1)
  let p2 := p1 - DIR_GET_PHYS; let s2 := s1 - DIR_GET_SLOTS
  let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + keyCodecPhys)
  let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + keyCodecSlots)
  have hsret8_bnd : (rb.x8 + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change rb.x8.toNat + 8 < _; omega)]; change rb.x8.toNat + 8 + 48 ≤ _; omega))

set_option maxHeartbeats 400000 in
private theorem get_pre_key_poll_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = none) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  get_pre_key_prologue
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd)
    (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)
  rw [show dirGetOpt entries dirBytes changed nm = none from hget]; dsimp only [ResultNeg2AnyErrOwn]
  refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block ((rb.sp - 256#64) + 104#64) (by omega)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
  rw [ptsTo_split40 ((rb.sp - 256#64) + 104#64 + 8#64) htail_len,
    show (rb.sp - 256#64) + 104#64 + 8#64 = (rb.sp - 256#64) + 112#64 by bv_omega,
    show ((rb.sp - 256#64) + 112#64) + 8#64 = (rb.sp - 256#64) + 120#64 by bv_omega,
    show ((rb.sp - 256#64) + 112#64) + 16#64 = (rb.sp - 256#64) + 128#64 by bv_omega,
    show ((rb.sp - 256#64) + 112#64) + 24#64 = (rb.sp - 256#64) + 136#64 by bv_omega]
  sym_steps; sym_branch hbr_cmn
  · sym_steps; sym_branch hbr_capD
    · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
    · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps; sym_stack_free
      refine Reaches.mono_pre (by
        norm_epilogue; sep_rw [fuse_split40_sret16 rb.x8 htail_len]
        have hspe : (ptsTo (rb.x8 + 8#64) .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 16#64) .full bsTail ∗ Hspe) ⊢
            SignalProtocolErrorAnyOwn m.Block (rb.x8 + 8#64) .full := by
          rw [show rb.x8 + 16#64 = (rb.x8 + 8#64) + 8#64 by bv_omega]; exact hrec_spe (rb.x8 + 8#64) hsret8_bnd
        sep_rw [hspe]; sep_rw [pack_pk_err m.Block rb.x8 (getPreKeyOpt entries dirBytes changed id) (by unfold getPreKeyOpt; rw [hget]) hsret]
        sep_rw [hmono2]; exact Entails.rfl) ?_
      sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
  · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn

set_option maxHeartbeats 400000 in
private theorem get_pre_key_poll_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some []) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  get_pre_key_prologue
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd)
    (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)
  rw [show dirGetOpt entries dirBytes changed nm = some [] from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (rb.sp - 256#64) + 104#64 + 8#64 = (rb.sp - 256#64) + 112#64 by bv_omega]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  free_empty_vec_cbz_cont capB bufB p2 s2
    ((try sym_steps); sym_branch hbr_capD
     · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
     · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
       sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
       sym_steps; sym_stack_free
       refine Reaches.mono_pre (by
         norm_epilogue
         sep_rw [spe_copy_tag_40_sret8 m.Block rb.x8 13 0x800000000000000d#64 hsret8_bnd (Or.inl rfl) (by decide)]
         sep_rw [pack_pk_err m.Block rb.x8 (getPreKeyOpt entries dirBytes changed id)
           (by unfold getPreKeyOpt; rw [hget]) hsret]; sep_rw [hmono2]; exact Entails.rfl) ?_
       sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩)

set_option hygiene false in
local macro "get_pre_key_deser_prologue" cont:tactic : tactic => `(tactic| (
  get_pre_key_prologue
  rw [show dirGetOpt entries dirBytes changed nm = some (b0 :: bsRest) from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (rb.sp - 256#64) + 104#64 + 8#64 = (rb.sp - 256#64) + 112#64 by bv_omega]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  have hcapB_ne : capB ≠ 0 := by simp at hleB; omega
  simp only [hcapB_ne, ↓reduceIte]
  have hlen_fc : (b0 :: bsRest).length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_branch hbr_len
  · exfalso; have : (b0 :: bsRest).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB ⊢; omega)).mp (by simpa using hbr_len); simp at this
  · refine reaches_reset_dir_get_slot ((rb.sp - 256#64) + 104#64) _ _ _ _ 8 hpad16 (by decide) (by
      rw [show ((rb.sp - 256#64) + 104#64) + 8#64 = (rb.sp - 256#64) + 112#64 by bv_omega,
        show ((rb.sp - 256#64) + 104#64) + 16#64 = (rb.sp - 256#64) + 120#64 by bv_omega,
        show ((rb.sp - 256#64) + 104#64) + 24#64 = (rb.sp - 256#64) + 128#64 by bv_omega,
        show ((rb.sp - 256#64) + 104#64) + 32#64 = (rb.sp - 256#64) + 136#64 by bv_omega,
        show ((rb.sp - 256#64) + 104#64) + 48#64 = (rb.sp - 256#64) + 152#64 by bv_omega]
      sep_frame; exact Entails.rfl) ?_
    sym_steps; rw [show (rb.sp - 256#64) + 160#64 - 56#64 = (rb.sp - 256#64) + 104#64 by bv_omega]
    have hbufB_len : bufB.toNat + (bsRest.length + 1) ≤ 2 ^ 64 := by simp at hleB; omega
    have hpk_pre : keyCodecPhys ≤ p2 ∧ keyCodecSlots ≤ s2 := ⟨by dsimp +zetaDelta only at *; omega, by dsimp +zetaDelta only at *; omega⟩
    sym_call (hext.pre_key_record_deserialize_ok ((rb.sp - 256#64) + 104#64) bufB .full (b0 :: bsRest) p2 s2)
    sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
    refine Reaches.mono_pre (by
      sep_rw [m.Heap_mono (phys := paP) (slots := saP) (phys' := pEnd) (slots' := sEnd)
        (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)]; exact Entails.rfl) ?_
    $cont))

set_option maxHeartbeats 400000 in
private theorem get_pre_key_poll_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (b0 : BitVec 8) (bsRest : List (BitVec 8)) (err : _) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest))
    (hpk : PreKeyRecord.deserialize (b0 :: bsRest) = .error err) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  get_pre_key_deser_prologue (
    rw [hpk]; dsimp only [PreKeyRecordResultOwn, Except.toOption]; sym_open_inv as ⟨_⟩
    refine Reaches.mono_pre (by
      sep_rw [speOwn_to_any]; sep_rw [headRelocatable_speAnyOwn m.Block ((rb.sp - 256#64) + 104#64 + 8#64) (by
        rw [show (rb.sp - 256#64) + 104#64 + 8#64 = (rb.sp - 256#64) + 112#64 by bv_omega, BitVec.toNat_add,
          Nat.mod_eq_of_lt (by change (rb.sp - 256#64).toNat + 112 < _; omega)]
        change (rb.sp - 256#64).toNat + 112 + 48 ≤ _; omega)]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspe, _, htail_len, hrec_spe⟩
    rw [ptsTo_split40 ((rb.sp - 256#64) + 104#64 + 8#64 + 8#64) htail_len,
      show (rb.sp - 256#64) + 104#64 + 8#64 + 8#64 = (rb.sp - 256#64) + 120#64 by bv_omega,
      show (rb.sp - 256#64) + 104#64 + 8#64 = (rb.sp - 256#64) + 112#64 by bv_omega,
      show ((rb.sp - 256#64) + 120#64) + 8#64 = (rb.sp - 256#64) + 128#64 by bv_omega,
      show ((rb.sp - 256#64) + 120#64) + 16#64 = (rb.sp - 256#64) + 136#64 by bv_omega,
      show ((rb.sp - 256#64) + 120#64) + 24#64 = (rb.sp - 256#64) + 144#64 by bv_omega]
    sym_steps; sym_branch hbr_capB
    · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capB))
    · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps; sym_branch hbr_cbnzD
      · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_steps; sym_stack_free
        refine Reaches.mono_pre (by
          norm_epilogue; sep_rw [fuse_split40_sret16 rb.x8 htail_len]
          have hspe : (ptsTo (rb.x8 + 8#64) .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 16#64) .full bsTail ∗ Hspe) ⊢
              SignalProtocolErrorAnyOwn m.Block (rb.x8 + 8#64) .full := by
            rw [show rb.x8 + 16#64 = (rb.x8 + 8#64) + 8#64 by bv_omega]; exact hrec_spe (rb.x8 + 8#64) hsret8_bnd
          sep_rw [hspe]; sep_rw [pack_pk_err m.Block rb.x8 (getPreKeyOpt entries dirBytes changed id)
            (by unfold getPreKeyOpt; rw [hget]; dsimp only; rw [hpk]; rfl) hsret]; exact Entails.rfl) ?_
        sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
      · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_cbnzD)))

set_option maxHeartbeats 400000 in
private theorem get_pre_key_poll_ok_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (b0 : BitVec 8) (bsRest : List (BitVec 8)) (rec : PreKeyRecord) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest))
    (hpk : PreKeyRecord.deserialize (b0 :: bsRest) = .ok rec) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  get_pre_key_deser_prologue (
    rw [hpk]; dsimp only [PreKeyRecordResultOwn]
    refine Reaches.mono_pre (by
      sep_rw [headRelocatable_preKeyRecordOwn m.Block rec.preKey.publicKey rec.preKey.privateKey
        rec.preKey.id ((rb.sp - 256#64) + 104#64) h104_bnd]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hpk, hw0_ne, htail_len, hrec_pk⟩
    rw [ptsTo_split48 ((rb.sp - 256#64) + 104#64 + 8#64) htail_len,
      show (rb.sp - 256#64) + 104#64 + 8#64 = (rb.sp - 256#64) + 112#64 by bv_omega,
      show ((rb.sp - 256#64) + 112#64) + 8#64 = (rb.sp - 256#64) + 120#64 by bv_omega,
      show ((rb.sp - 256#64) + 112#64) + 16#64 = (rb.sp - 256#64) + 128#64 by bv_omega,
      show ((rb.sp - 256#64) + 112#64) + 24#64 = (rb.sp - 256#64) + 136#64 by bv_omega,
      show ((rb.sp - 256#64) + 112#64) + 32#64 = (rb.sp - 256#64) + 144#64 by bv_omega]
    sym_steps; sym_branch hbr_cmn1
    · (try sym_steps); sym_branch hbr_capB
      · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capB))
      · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
        (try sym_steps); sym_branch hbr_capD
        · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
        · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
          (try sym_steps); sym_branch hbr_cmn2
          · exfalso; simp at hbr_cmn2; exact cmn_neg1_ne hw0_ne hbr_cmn2
          · sym_steps; rw [show (rb.sp - 256#64) + 160#64 - 56#64 = (rb.sp - 256#64) + 104#64 by bv_omega]
            sym_call (cli_drop_glue_spe_copy_word_ok hctx ((rb.sp - 256#64) + 104#64) 0x800000000000000d#64)
            sym_steps; sym_stack_free
            refine Reaches.mono_pre (by
              norm_epilogue; sep_rw [fuse_split48_sret8 rb.x8 htail_len]
              have hres : (ptsTo rb.x8 .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 8#64) .full bsTail ∗ Hpk) ⊢
                  PollReadyPreKeyResultOwn m.Block rb.x8 (getPreKeyOpt entries dirBytes changed id) := by
                unfold getPreKeyOpt; rw [hget]; dsimp only; rw [hpk]; dsimp only [Except.toOption, PollReadyPreKeyResultOwn]
                exact hrec_pk rb.x8 hsret
              sep_rw [hres]; exact Entails.rfl) ?_
            sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
    · exfalso; simp at hbr_cmn1; exact cmn_neg1_ne hw0_ne hbr_cmn1)

theorem one_time_pre_key_files_get_pre_key_poll_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  cases hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) with
  | none => exact get_pre_key_poll_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail hget
  | some bytes =>
    cases bytes with
    | nil => exact get_pre_key_poll_empty_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail hget
    | cons b0 bsRest =>
      cases hpk : PreKeyRecord.deserialize (b0 :: bsRest) with
      | error err => exact get_pre_key_poll_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id b0 bsRest err physAvail slotsAvail hget hpk
      | ok rec => exact get_pre_key_poll_ok_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id b0 bsRest rec physAvail slotsAvail hget hpk

/-! ## 2. `SignedPreKeyFiles::get_signed_pre_key::{closure#0}` -/
@[expose] def getSignedPreKeyOpt (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) : Option SignedPreKeyRecordStructure :=
  match dirGetOpt entries dirBytes changed (decimalBytes id.toNat) with
  | some (b :: bs) => match KyberPreKeyRecord.deserialize (b :: bs) with | .ok rec => some rec.signedPreKey | .error _ => none
  | _ => none

@[expose] def getSignedPreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 12672 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let nm := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      DirValidRead entries dirBytes changed nm ∧ SpkFileBounded entries dirBytes changed nm ∧
      DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS ≤ physAvail ∧
      DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadySignedPreKeyResultOwn m.Block sretPtr (getSignedPreKeyOpt entries dirBytes changed id) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS))
      (slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS))

#derive_abi_frames getSignedPreKeyPollSpec

set_option hygiene false in
local macro "get_signed_pre_key_prologue" : tactic => `(tactic| (
  have hcode : ctx ⊢ CodeAtomLoaded getSignedPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv40 := hpl.no_veneers getSignedPreKeyPollAtom.id 0x40; have hv54 := hpl.no_veneers getSignedPreKeyPollAtom.id 0x54
  have hv78 := hpl.no_veneers getSignedPreKeyPollAtom.id 0x78; have hvc4 := hpl.no_veneers getSignedPreKeyPollAtom.id 0xc4
  have hvd8 := hpl.no_veneers getSignedPreKeyPollAtom.id 0xd8; have hv104 := hpl.no_veneers getSignedPreKeyPollAtom.id 0x104
  have hv128 := hpl.no_veneers getSignedPreKeyPollAtom.id 0x128; have hv1bc := hpl.no_veneers getSignedPreKeyPollAtom.id 0x1bc
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [getSignedPreKeyPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hpath, hvread, hspk_bnd, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture16IdOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sym_stack_alloc 384; sym_steps
  have hspF : (rb.sp - 384#64).toNat + 384 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 384 + 384 ≤ _; omega
  refine reaches_init_u64 ((rb.sp - 384#64) + 8#64) (by sep_frame; exact Entails.rfl) fun _ =>
    reaches_init_u128 ((rb.sp - 384#64) + 16#64) (by sep_frame; exact Entails.rfl) fun _ =>
    reaches_init_u128 ((rb.sp - 384#64) + 32#64) (by sep_frame; exact Entails.rfl) fun _ =>
    reaches_init_u128 ((rb.sp - 384#64) + 48#64) (by sep_frame; exact Entails.rfl) fun _ =>
    reaches_init_u128 ((rb.sp - 384#64) + 64#64) (by sep_frame; exact Entails.rfl) fun _ =>
    reaches_init_u128 ((rb.sp - 384#64) + 80#64) (by sep_frame; exact Entails.rfl) fun _ =>
    reaches_init_u128 ((rb.sp - 384#64) + 96#64) (by sep_frame; exact Entails.rfl) fun _ =>
    reaches_init_u128 ((rb.sp - 384#64) + 112#64) (by sep_frame; exact Entails.rfl) fun _ =>
    reaches_init_u128 ((rb.sp - 384#64) + 160#64) (by sep_frame; exact Entails.rfl) fun _ => ?_
  have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id))).truncate 32 = id := by rw [mov_w_id]; simp
  have hdec_pre : ((rb.sp - 384#64) + 136#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ physAvail ∧ DECIMAL_SLOTS ≤ slotsAvail := by
    refine ⟨?_, by omega, by omega⟩
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 384#64).toNat + 136 < _; omega)]; change (rb.sp - 384#64).toNat + 136 + 24 ≤ _; omega
  sym_call (hintra.decimal_ok ((rb.sp - 384#64) + 136#64) id physAvail slotsAvail)
  let nm := decimalBytes id.toNat; let p1 := physAvail - DECIMAL_PHYS; let s1 := slotsAvail - DECIMAL_SLOTS
  unfold RustVecU8Own; sym_open_inv as ⟨capD, bufD, _, hleD, h63D, hneD, hbufD⟩
  have hcapD_ne : capD ≠ 0 := by have := decimalBytes_length_pos id.toNat; omega
  simp only [hcapD_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]
  have h184_bnd : ((rb.sp - 384#64) + 184#64).toNat + 88 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 384#64).toNat + 184 < _; omega)]; change (rb.sp - 384#64).toNat + 184 + 88 ≤ _; omega
  rw [show (rb.sp - 384#64) + 288#64 - 104#64 = (rb.sp - 384#64) + 184#64 by bv_omega]
  have hget_pre : ((rb.sp - 384#64) + 184#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      bufD.toNat + nm.length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes changed nm ∧
      DIR_GET_PHYS ≤ p1 ∧ DIR_GET_SLOTS ≤ s1 :=
    ⟨by omega, hpath, by dsimp +zetaDelta only at *; omega, hvread,
      by dsimp +zetaDelta only at *; omega, by dsimp +zetaDelta only at *; omega⟩
  sym_call (hintra.dir_get_ok ((rb.sp - 384#64) + 184#64) selfPtr pathPtr bufD dqDir dqPath .full dqFs
    entries dirBytes changed nm p1 s1)
  let p2 := p1 - DIR_GET_PHYS; let s2 := s1 - DIR_GET_SLOTS
  let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS)
  let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS)
  have hsret8_bnd : (rb.x8 + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change rb.x8.toNat + 8 < _; omega)]; change rb.x8.toNat + 8 + 48 ≤ _; omega))

set_option maxHeartbeats 400000 in
private theorem get_signed_pre_key_poll_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = none) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  get_signed_pre_key_prologue
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd)
    (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)
  rw [show dirGetOpt entries dirBytes changed nm = none from hget]; dsimp only [ResultNeg2AnyErrOwn]
  refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block ((rb.sp - 384#64) + 184#64) (by omega)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
  rw [ptsTo_split40 ((rb.sp - 384#64) + 184#64 + 8#64) htail_len,
    show (rb.sp - 384#64) + 184#64 + 8#64 = (rb.sp - 384#64) + 192#64 by bv_omega,
    show ((rb.sp - 384#64) + 192#64) + 8#64 = (rb.sp - 384#64) + 200#64 by bv_omega,
    show ((rb.sp - 384#64) + 192#64) + 16#64 = (rb.sp - 384#64) + 208#64 by bv_omega,
    show ((rb.sp - 384#64) + 192#64) + 24#64 = (rb.sp - 384#64) + 216#64 by bv_omega]
  sym_steps; sym_branch hbr_cmn
  · sym_steps; sym_branch hbr_capD
    · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
    · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps; sym_stack_free
      refine Reaches.mono_pre (by
        norm_epilogue; sep_rw [fuse_split40_sret16 rb.x8 htail_len]; try sep_rw [fuse_32_sret56 rb.x8]
        have hspe : (ptsTo (rb.x8 + 8#64) .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 16#64) .full bsTail ∗ Hspe) ⊢
            SignalProtocolErrorAnyOwn m.Block (rb.x8 + 8#64) .full := by
          rw [show rb.x8 + 16#64 = (rb.x8 + 8#64) + 8#64 by bv_omega]; exact hrec_spe (rb.x8 + 8#64) hsret8_bnd
        sep_rw [hspe]; sep_rw [pack_spk_err m.Block rb.x8 (getSignedPreKeyOpt entries dirBytes changed id)
          (by unfold getSignedPreKeyOpt; rw [hget]) hsret]; sep_rw [hmono2]; exact Entails.rfl) ?_
      sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
  · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn

set_option maxHeartbeats 400000 in
private theorem get_signed_pre_key_poll_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some []) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  get_signed_pre_key_prologue
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd)
    (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)
  rw [show dirGetOpt entries dirBytes changed nm = some [] from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (rb.sp - 384#64) + 184#64 + 8#64 = (rb.sp - 384#64) + 192#64 by bv_omega]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  free_empty_vec_cbnz_cont capB bufB p2 s2
    ((try sym_steps); sym_branch hbr_capD
     · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
     · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
       sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
       sym_steps; sym_stack_free
       refine Reaches.mono_pre (by
         norm_epilogue
         sep_rw [spe_copy_tag_40_sret8 m.Block rb.x8 14 0x800000000000000e#64 hsret8_bnd (Or.inr rfl) (by decide)]
         try sep_rw [fuse_32_sret56 rb.x8]
         sep_rw [pack_spk_err m.Block rb.x8 (getSignedPreKeyOpt entries dirBytes changed id)
           (by unfold getSignedPreKeyOpt; rw [hget]) hsret]; sep_rw [hmono2]; exact Entails.rfl) ?_
       sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩)

set_option hygiene false in
local macro "get_signed_pre_key_deser_prologue" cont:tactic : tactic => `(tactic| (
  get_signed_pre_key_prologue
  rw [show dirGetOpt entries dirBytes changed nm = some (b0 :: bsRest) from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (rb.sp - 384#64) + 184#64 + 8#64 = (rb.sp - 384#64) + 192#64 by bv_omega]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  have hcapB_ne : capB ≠ 0 := by simp at hleB; omega
  simp only [hcapB_ne, ↓reduceIte]
  have hlen_fc : (b0 :: bsRest).length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_branch hbr_len
  · exfalso; have : (b0 :: bsRest).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB ⊢; omega)).mp (by simpa using hbr_len); simp at this
  · refine reaches_reset_dir_get_slot ((rb.sp - 384#64) + 184#64) _ _ _ _ 40 hpad16 (by decide) (by
      rw [show ((rb.sp - 384#64) + 184#64) + 8#64 = (rb.sp - 384#64) + 192#64 by bv_omega,
        show ((rb.sp - 384#64) + 184#64) + 16#64 = (rb.sp - 384#64) + 200#64 by bv_omega,
        show ((rb.sp - 384#64) + 184#64) + 24#64 = (rb.sp - 384#64) + 208#64 by bv_omega,
        show ((rb.sp - 384#64) + 184#64) + 32#64 = (rb.sp - 384#64) + 216#64 by bv_omega,
        show ((rb.sp - 384#64) + 184#64) + 48#64 = (rb.sp - 384#64) + 232#64 by bv_omega]
      sep_frame; exact Entails.rfl) ?_
    sym_steps; rw [show (rb.sp - 384#64) + 288#64 - 104#64 = (rb.sp - 384#64) + 184#64 by bv_omega]
    have hbufB_len : bufB.toNat + (bsRest.length + 1) ≤ 2 ^ 64 := by simp at hleB; omega
    have hspk_steps : spkDecodeSteps (bsRest.length + 1) .empty (b0 :: bsRest) ≤ 5 := hspk_bnd (b0 :: bsRest) hget
    have hspk_pre : DECODE_SPK_PHYS ≤ p2 ∧ DECODE_SPK_SLOTS ≤ s2 := ⟨by dsimp +zetaDelta only at *; omega, by dsimp +zetaDelta only at *; omega⟩
    sym_call (hintra.decode_kyber_pre_key_ok ((rb.sp - 384#64) + 184#64) bufB .full (b0 :: bsRest) p2 s2 nofun)
    rw [show p2 - DECODE_SPK_PHYS = pEnd by dsimp +zetaDelta only at *; omega,
      show s2 - DECODE_SPK_SLOTS = sEnd by dsimp +zetaDelta only at *; omega]; $cont))

set_option maxHeartbeats 400000 in
private theorem get_signed_pre_key_poll_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (b0 : BitVec 8) (bsRest : List (BitVec 8)) (err : _) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest))
    (hspk : KyberPreKeyRecord.deserialize (b0 :: bsRest) = .error err) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  get_signed_pre_key_deser_prologue (
    rw [hspk]; dsimp only [KyberPreKeyResultOwn]; sym_open_inv as ⟨tail32, _, ht32⟩
    refine Reaches.mono_pre (by
      sep_rw [speOwn_to_any]; sep_rw [headRelocatable_speAnyOwn m.Block ((rb.sp - 384#64) + 184#64 + 8#64) (by
        rw [show (rb.sp - 384#64) + 184#64 + 8#64 = (rb.sp - 384#64) + 192#64 by bv_omega, BitVec.toNat_add,
          Nat.mod_eq_of_lt (by change (rb.sp - 384#64).toNat + 192 < _; omega)]
        change (rb.sp - 384#64).toNat + 192 + 48 ≤ _; omega)]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspe, _, htail_len, hrec_spe⟩
    rw [ptsTo_split40 ((rb.sp - 384#64) + 184#64 + 8#64 + 8#64) htail_len,
      show (rb.sp - 384#64) + 184#64 + 8#64 + 8#64 = (rb.sp - 384#64) + 200#64 by bv_omega,
      show (rb.sp - 384#64) + 184#64 + 8#64 = (rb.sp - 384#64) + 192#64 by bv_omega,
      show ((rb.sp - 384#64) + 200#64) + 8#64 = (rb.sp - 384#64) + 208#64 by bv_omega,
      show ((rb.sp - 384#64) + 200#64) + 16#64 = (rb.sp - 384#64) + 216#64 by bv_omega,
      show ((rb.sp - 384#64) + 200#64) + 24#64 = (rb.sp - 384#64) + 224#64 by bv_omega]
    (try sym_steps); sym_branch hbr_capB
    · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capB))
    · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
      (try sym_steps); sym_branch hbr_capD
      · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
      · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_steps; sym_stack_free
        refine Reaches.mono_pre (by
          norm_epilogue; sep_rw [fuse_split40_sret16 rb.x8 htail_len]; try sep_rw [fuse_32_sret56 rb.x8]
          have hspe : (ptsTo (rb.x8 + 8#64) .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 16#64) .full bsTail ∗ Hspe) ⊢
              SignalProtocolErrorAnyOwn m.Block (rb.x8 + 8#64) .full := by
            rw [show rb.x8 + 16#64 = (rb.x8 + 8#64) + 8#64 by bv_omega]; exact hrec_spe (rb.x8 + 8#64) hsret8_bnd
          sep_rw [hspe]; sep_rw [pack_spk_err m.Block rb.x8 (getSignedPreKeyOpt entries dirBytes changed id)
            (by unfold getSignedPreKeyOpt; rw [hget]; dsimp only; rw [hspk]) hsret]; exact Entails.rfl) ?_
        sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩)

set_option maxHeartbeats 400000 in
private theorem get_signed_pre_key_poll_ok_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (b0 : BitVec 8) (bsRest : List (BitVec 8)) (rec : KyberPreKeyRecord) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest))
    (hspk : KyberPreKeyRecord.deserialize (b0 :: bsRest) = .ok rec) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  get_signed_pre_key_deser_prologue (
    rw [hspk]; dsimp only [KyberPreKeyResultOwn]
    refine Reaches.mono_pre (by
      sep_rw [headRelocatable_signedPreKeyRecordStructureOwn m.Block rec.signedPreKey
        ((rb.sp - 384#64) + 184#64) h184_bnd]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspk, hw0_ne, htail_len, hrec_spk⟩
    rw [ptsTo_split80 ((rb.sp - 384#64) + 184#64 + 8#64) htail_len,
      show (rb.sp - 384#64) + 184#64 + 8#64 = (rb.sp - 384#64) + 192#64 by bv_omega,
      show ((rb.sp - 384#64) + 192#64) + 8#64 = (rb.sp - 384#64) + 200#64 by bv_omega,
      show ((rb.sp - 384#64) + 192#64) + 16#64 = (rb.sp - 384#64) + 208#64 by bv_omega,
      show ((rb.sp - 384#64) + 192#64) + 24#64 = (rb.sp - 384#64) + 216#64 by bv_omega,
      show ((rb.sp - 384#64) + 192#64) + 32#64 = (rb.sp - 384#64) + 224#64 by bv_omega,
      show ((rb.sp - 384#64) + 192#64) + 48#64 = (rb.sp - 384#64) + 240#64 by bv_omega,
      show ((rb.sp - 384#64) + 192#64) + 64#64 = (rb.sp - 384#64) + 256#64 by bv_omega]
    sym_steps; sym_branch hbr_cmn1
    · exfalso; simp at hbr_cmn1; exact cmn_neg1_ne hw0_ne hbr_cmn1
    · (try sym_steps); sym_branch hbr_capB
      · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capB))
      · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
        (try sym_steps); sym_branch hbr_capD
        · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
        · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
          sym_steps; rw [show (rb.sp - 384#64) + 288#64 - 104#64 = (rb.sp - 384#64) + 184#64 by bv_omega]
          sym_call (cli_drop_glue_spe_copy_word_ok hctx ((rb.sp - 384#64) + 184#64) 0x800000000000000e#64)
          sym_steps; sym_stack_free
          refine Reaches.mono_pre (by
            norm_epilogue; sep_rw [fuse_split80_sret8 rb.x8 htail_len]
            have hres : (ptsTo rb.x8 .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 8#64) .full bsTail ∗ Hspk) ⊢
                PollReadySignedPreKeyResultOwn m.Block rb.x8 (getSignedPreKeyOpt entries dirBytes changed id) := by
              unfold getSignedPreKeyOpt; rw [hget]; dsimp only; rw [hspk]; dsimp only [PollReadySignedPreKeyResultOwn]
              exact hrec_spk rb.x8 hsret
            sep_rw [hres]; exact Entails.rfl) ?_
          sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩)

theorem signed_pre_key_files_get_signed_pre_key_poll_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  cases hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) with
  | none => exact get_signed_pre_key_poll_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail hget
  | some bytes =>
    cases bytes with
    | nil => exact get_signed_pre_key_poll_empty_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail hget
    | cons b0 bsRest =>
      cases hspk : KyberPreKeyRecord.deserialize (b0 :: bsRest) with
      | error err => exact get_signed_pre_key_poll_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id b0 bsRest err physAvail slotsAvail hget hspk
      | ok rec => exact get_signed_pre_key_poll_ok_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id b0 bsRest rec physAvail slotsAvail hget hspk

end LibsignalBinary.Proofs.Cli.StoresSessionPreKey4
