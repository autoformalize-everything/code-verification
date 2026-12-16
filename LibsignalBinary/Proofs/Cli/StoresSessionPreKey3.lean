/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2

/-!
# `OneTimePreKeyFiles::remove_pre_key` & `SessionFiles::load_session` Poll Proofs (`Cli.StoresSessionPreKey3`)

Proves the `0-sorry` `AbiCallOk` contracts for `OneTimePreKeyFiles::remove_pre_key::{closure#0}`
and `SessionFiles::load_session::{closure#0}` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresSessionPreKey3

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails Reaches fdCredit fsEntries
  ptsTo ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add sepExists_intro pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word
  SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_length_pos addressTextBytes CliAddressRef)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx
  reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_forget_vec_data ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS ADDR_TEXT_PHYS ADDR_TEXT_SLOTS
  DIR_GET_PHYS DIR_GET_SLOTS DirValidRead dirGetOpt dirUpsert
  SessionRecordDeserResultOwn PollReadyUnitResultOwn LoadSessionPollResultOwn
  BoxedFuture16IdOwn BoxedFuture24AddrOwn decimalSpec_frameX16 decimalSpec_frameX30
  addressTextSpec_frameX16 addressTextSpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30
  dirPutStringSpec_frameX16 dirPutStringSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (sessionRecordDeserializeSpec_frameX16
  sessionRecordDeserializeSpec_frameX30 CliStoresPlacement CliStoresCodeCtxPart1
  CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (loadSessionPollAtom removePreKeyPollAtom
  mov_w_id dirGetOpt_length_le_file_cap reaches_materialize_uninit headRelocatable_speAnyOwn)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (headRelocatable_sessionRecordRawOwn
  ptsTo_split40 ptsTo_split48 empty_vec_hdr_to_own addressTextBytes_length_pos
  reaches_init_u64 reaches_init_u128 reaches_reset_dir_get_slot cmn_neg2_ne cmn_neg1_ne)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  decimalSpec_frameX16 decimalSpec_frameX30 addressTextSpec_frameX16 addressTextSpec_frameX30
  dirGetSpec_frameX16 dirGetSpec_frameX30 dirPutStringSpec_frameX16 dirPutStringSpec_frameX30
  sessionRecordDeserializeSpec_frameX16 sessionRecordDeserializeSpec_frameX30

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

private theorem ptsTo_append_full (p : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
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
private theorem fuse_split40_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    (ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗
      ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗
      ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE (bs.drop 24) 0))) ⊢ ptsTo (p + 8#64) .full bs := by
  have h40 := (ptsTo_split40 (p + 8#64) h).symm; unfold ptsToU64 ptsToU128 at h40
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h40; exact Entails.of_eq h40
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

private theorem fuse_40_sret (p : BitVec 64) {w1 w2 w3 : BitVec 64} {q4 : BitVec 128} :
    (ptsTo (p + 8#64) .full (leBytes64 w1) ∗ ptsTo (p + 16#64) .full (leBytes64 w2) ∗
      ptsTo (p + 24#64) .full (leBytes64 w3) ∗ ptsTo (p + 32#64) .full (leBytes128 q4)) ⊢
      ptsTo (p + 8#64) .full (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4) := by
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 48 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  rw [ptsTo_append_full (p + 8#64) _ (leBytes128 q4) (hb (by simp)),
    show (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) : List _).length = 24 from rfl,
    ptsTo_append_full (p + 8#64) _ (leBytes64 w3) (hb (by simp)),
    show ((leBytes64 w1 ++ leBytes64 w2) : List _).length = 16 from rfl,
    ptsTo_append_full (p + 8#64) (leBytes64 w1) (leBytes64 w2) (hb (by simp)), leBytes64_len]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm

private theorem fuse_48_sret (p : BitVec 64) {w0 w1 w2 w3 : BitVec 64} {q4 : BitVec 128} :
    (ptsTo (p + 8#64) .full (leBytes64 w0) ∗ ptsTo (p + 16#64) .full (leBytes64 w1) ∗
      ptsTo (p + 24#64) .full (leBytes64 w2) ∗ ptsTo (p + 32#64) .full (leBytes64 w3) ∗
      ptsTo (p + 40#64) .full (leBytes128 q4)) ⊢
      ptsTo (p + 8#64) .full ((((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4) := by
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 48 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  rw [ptsTo_append_full (p + 8#64) _ (leBytes128 q4) (hb (by simp)),
    show ((((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) ++ leBytes64 w3) : List _).length = 32 from rfl,
    ptsTo_append_full (p + 8#64) _ (leBytes64 w3) (hb (by simp)),
    show (((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) : List _).length = 24 from rfl,
    ptsTo_append_full (p + 8#64) _ (leBytes64 w2) (hb (by simp)),
    show ((leBytes64 w0 ++ leBytes64 w1) : List _).length = 16 from rfl,
    ptsTo_append_full (p + 8#64) (leBytes64 w0) (leBytes64 w1) (hb (by simp)), leBytes64_len]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm

private theorem of_bne_zero_false {x : BitVec 64} (h : (x != 0#64) = false) : (x == 0#64) = true := by
  cases h0 : (x == 0#64) <;> simp [bne, h0] at h ⊢

private theorem pack_unit_ok_40 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {w1 w2 w3 : BitVec 64} {q4 : BitVec 128} (hp : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 resultOkNeg2Word) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full (leBytes64 w2) ∗ ptsTo (p + 24#64) .full (leBytes64 w3) ∗
      ptsTo (p + 32#64) .full (leBytes128 q4)) ⊢ PollReadyUnitResultOwn block p true := by
  sep_rw [fuse_40_sret p]; unfold PollReadyUnitResultOwn ptsToU64; simp only [↓reduceIte]
  apply Entails.trans _ (sepExists_intro _ (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4))
  exact pure_sepConj_intro_left ⟨hp, rfl⟩ (by sep_perm)

private theorem pack_load_none_48 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (res : Option (Option (List (List (BitVec 8)) × Option ProtoSessionData)))
    {w0 w1 w2 w3 : BitVec 64} {q4 : BitVec 128} {u : List (BitVec 8)}
    (hres : res = some none) (hp : p.toNat + 368 ≤ 2 ^ 64) (hu : u.length = 312) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full (leBytes64 w0) ∗
      ptsTo (p + 16#64) .full (leBytes64 w1) ∗ ptsTo (p + 24#64) .full (leBytes64 w2) ∗
      ptsTo (p + 32#64) .full (leBytes64 w3) ∗ ptsTo (p + 40#64) .full (leBytes128 q4) ∗
      ptsTo (p + 56#64) .full u) ⊢ LoadSessionPollResultOwn block p res := by
  subst hres; sep_rw [fuse_48_sret p]
  let b48 := (((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4
  have ha := (ptsTo_append_full (p + 8#64) b48 u (by simp [b48, hu])).symm
  rw [show b48.length = 48 from rfl, show (p + 8#64) + BitVec.ofNat 64 48 = p + 56#64 by bv_omega] at ha
  sep_rw [ha]; unfold LoadSessionPollResultOwn ptsToU64
  apply Entails.trans _ (sepExists_intro _ (b48 ++ u))
  exact pure_sepConj_intro_left ⟨hp, by simp [b48, hu]⟩ (by sep_perm)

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

/-! ## 1. `OneTimePreKeyFiles::remove_pre_key::{closure#0}` -/

@[expose] def removePreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8800 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
    let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)
    let nm := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      DirValidRead entries dirBytes changed nm ∧ growReq ≤ MAX_MALLOC_REQ ∧
      2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys ≤ physAvail ∧
      2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
    let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)
    let nm := decimalBytes id.toNat
    (match dirGetOpt entries dirBytes changed nm with
     | none => PollReadyUnitResultOwn m.Block sretPtr false ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed
     | some [] => PollReadyUnitResultOwn m.Block sretPtr true ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed
     | some (_ :: _) => PollReadyUnitResultOwn m.Block sretPtr true ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full (dirUpsert changed nm [])) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys))
      (slotsAvail - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots))

#derive_abi_frames removePreKeyPollSpec

set_option hygiene false in
local macro "remove_pre_key_prologue" : tactic => `(tactic| (
  have hcode : ctx ⊢ CodeAtomLoaded removePreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv40 := hpl.no_veneers removePreKeyPollAtom.id 0x40; have hv54 := hpl.no_veneers removePreKeyPollAtom.id 0x54
  have hv7c := hpl.no_veneers removePreKeyPollAtom.id 0x7c; have hv90 := hpl.no_veneers removePreKeyPollAtom.id 0x90
  have hv9c := hpl.no_veneers removePreKeyPollAtom.id 0x9c; have hvb8 := hpl.no_veneers removePreKeyPollAtom.id 0xb8
  have hvd8 := hpl.no_veneers removePreKeyPollAtom.id 0xd8; have hvf0 := hpl.no_veneers removePreKeyPollAtom.id 0xf0
  have hv104 := hpl.no_veneers removePreKeyPollAtom.id 0x104
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [removePreKeyPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hpath, hvread, hgrow, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture16IdOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sym_stack_alloc 192; sym_steps
  have hspF : (rb.sp - 192#64).toNat + 192 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 192 + 192 ≤ _; omega
  refine reaches_init_u128 (rb.sp - 192#64) (by sep_frame; exact Entails.rfl) fun _ => ?_
  have hdec1_pre : ((rb.sp - 192#64) + 96#64 - 24#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ physAvail ∧ DECIMAL_SLOTS ≤ slotsAvail := by
    refine ⟨?_, by omega, by omega⟩
    rw [show (rb.sp - 192#64) + 96#64 - 24#64 = (rb.sp - 192#64) + 72#64 by bv_omega, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by change (rb.sp - 192#64).toNat + 72 < _; omega)]; change (rb.sp - 192#64).toNat + 72 + 24 ≤ _; omega
  have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id))).truncate 32 = id := by rw [mov_w_id]; simp
  rw [show (rb.sp - 192#64) + 96#64 - 24#64 = (rb.sp - 192#64) + 72#64 by bv_omega] at hdec1_pre ⊢
  sym_call (hintra.decimal_ok ((rb.sp - 192#64) + 72#64) id physAvail slotsAvail)
  let nm := decimalBytes id.toNat; let p1 := physAvail - DECIMAL_PHYS; let s1 := slotsAvail - DECIMAL_SLOTS
  unfold RustVecU8Own; sym_open_inv as ⟨capD, bufD, _, hleD, h63D, hneD, hbufD⟩
  have hcapD_ne : capD ≠ 0 := by have := decimalBytes_length_pos id.toNat; omega
  simp only [hcapD_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]
  have h24_bnd : ((rb.sp - 192#64) + 24#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 192#64).toNat + 24 < _; omega)]; change (rb.sp - 192#64).toNat + 24 + 48 ≤ _; omega
  have hget_pre : ((rb.sp - 192#64) + 24#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      bufD.toNat + nm.length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes changed nm ∧ DIR_GET_PHYS ≤ p1 ∧ DIR_GET_SLOTS ≤ s1 :=
    ⟨h24_bnd, hpath, by dsimp +zetaDelta only at *; omega, hvread, by dsimp +zetaDelta only at *; omega, by dsimp +zetaDelta only at *; omega⟩
  sym_call (hintra.dir_get_ok ((rb.sp - 192#64) + 24#64) selfPtr pathPtr bufD .full dqPath .full dqFs entries dirBytes changed nm p1 s1)
  let p2 := p1 - DIR_GET_PHYS; let s2 := s1 - DIR_GET_SLOTS
  let growReq := 48 * rawVecGrowOneCap changed.length
  let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
  let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)))

set_option maxHeartbeats 400000 in
private theorem remove_pre_key_poll_no_put_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hno : ∀ b bs, dirGetOpt entries dirBytes changed (decimalBytes id.toNat) ≠ some (b :: bs)) :
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (removePreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  remove_pre_key_prologue
  have hmono_idle := m.Heap_mono (phys := p2) (slots := s2)
    (phys' := physAvail - (2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys))
    (slots' := slotsAvail - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots))
    (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)
  cases hget : dirGetOpt entries dirBytes changed nm with
  | none =>
    dsimp only [ResultNeg2AnyErrOwn]
    refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block ((rb.sp - 192#64) + 24#64) h24_bnd]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
    rw [ptsTo_split40 ((rb.sp - 192#64) + 24#64 + 8#64) htail_len,
      show (rb.sp - 192#64) + 24#64 + 8#64 = (rb.sp - 192#64) + 32#64 by bv_omega,
      show ((rb.sp - 192#64) + 32#64) + 8#64 = (rb.sp - 192#64) + 40#64 by bv_omega,
      show ((rb.sp - 192#64) + 32#64) + 16#64 = (rb.sp - 192#64) + 48#64 by bv_omega,
      show ((rb.sp - 192#64) + 32#64) + 24#64 = (rb.sp - 192#64) + 56#64 by bv_omega]
    sym_steps; sym_branch hbr_cmn
    · sym_steps; sym_branch hbr_capD
      · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
      · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_steps; sym_stack_free
        refine Reaches.mono_pre (by
          norm_epilogue
          sep_rw [fuse_split40_sret8 rb.x8 htail_len]
          have hunit : (ptsTo rb.x8 .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 8#64) .full bsTail ∗ Hspe) ⊢ PollReadyUnitResultOwn m.Block rb.x8 false := by
            unfold PollReadyUnitResultOwn; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec_spe rb.x8 hsret
          sep_rw [hunit]; sep_rw [hmono_idle]; exact Entails.rfl) ?_
        sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
    · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn
  | some bytes =>
    cases bytes with
    | cons b0 bsRest => exact False.elim (hno b0 bsRest hget)
    | nil =>
      dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
      rw [show (rb.sp - 192#64) + 24#64 + 8#64 = (rb.sp - 192#64) + 32#64 by bv_omega]
      unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
      free_empty_vec_cbz_cont capB bufB p2 s2
        ((try sym_steps); sym_branch hbr_capD
         · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
         · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
           sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
           sym_steps; sym_stack_free
           refine Reaches.mono_pre (by
             norm_epilogue
             sep_rw [pack_unit_ok_40 m.Block rb.x8 hsret]; sep_rw [hmono_idle]; exact Entails.rfl) ?_
           sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩)

set_option maxHeartbeats 400000 in
private theorem remove_pre_key_poll_nonempty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (b0 : BitVec 8) (bsRest : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest)) :
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (removePreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  remove_pre_key_prologue
  rw [show dirGetOpt entries dirBytes changed nm = some (b0 :: bsRest) from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (rb.sp - 192#64) + 24#64 + 8#64 = (rb.sp - 192#64) + 32#64 by bv_omega]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  have hcapB_ne : capB ≠ 0 := by simp at hleB; omega
  simp only [hcapB_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_branch hbr_len
  · exfalso; have : (b0 :: bsRest).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB ⊢; omega)).mp (by simpa using hbr_len); simp at this
  · sym_branch hbr_capB
    · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capB))
    · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps; sym_branch hbr_capD
      · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
      · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
        refine reaches_forget_vecHdr24 ((rb.sp - 192#64) + 72#64) _ _ _ (by
          rw [show ((rb.sp - 192#64) + 72#64) + 8#64 = (rb.sp - 192#64) + 80#64 by bv_omega,
            show ((rb.sp - 192#64) + 72#64) + 16#64 = (rb.sp - 192#64) + 88#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        sym_steps; rw [show (rb.sp - 192#64) + 96#64 - 24#64 = (rb.sp - 192#64) + 72#64 by bv_omega]
        have hdec2_pre : ((rb.sp - 192#64) + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ p2 ∧ DECIMAL_SLOTS ≤ s2 :=
          ⟨hdec1_pre.1, by dsimp +zetaDelta only at *; omega, by dsimp +zetaDelta only at *; omega⟩
        sym_call (hintra.decimal_ok ((rb.sp - 192#64) + 72#64) id p2 s2)
        let p3 := p2 - DECIMAL_PHYS; let s3 := s2 - DECIMAL_SLOTS
        sym_steps; rw [show (rb.sp - 192#64) + 96#64 - 24#64 = (rb.sp - 192#64) + 72#64 by bv_omega]
        refine Reaches.mono_pre (by
          have hev := empty_vec_hdr_to_own m.Block ((rb.sp - 192#64) + 24#64) (by omega)
          rw [show ((rb.sp - 192#64) + 24#64) + 8#64 = (rb.sp - 192#64) + 32#64 by bv_omega,
            show ((rb.sp - 192#64) + 24#64) + 16#64 = (rb.sp - 192#64) + 40#64 by bv_omega] at hev
          sep_rw [hev]; exact Entails.rfl) ?_
        have hput_pre : growReq ≤ MAX_MALLOC_REQ ∧ putPhys ≤ p3 ∧ putSlots ≤ s3 :=
          ⟨hgrow, by dsimp +zetaDelta only at *; omega, by dsimp +zetaDelta only at *; omega⟩
        sym_call (hintra.dir_put_string_ok trivial selfPtr pathPtr ((rb.sp - 192#64) + 72#64) ((rb.sp - 192#64) + 24#64)
          dirBytes.length changed nm [] p3 s3)
        sym_steps; sym_stack_free
        refine Reaches.mono_pre (by
          norm_epilogue
          rw [show p3 - putPhys = physAvail - (2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys) by dsimp +zetaDelta only at *; omega,
            show s3 - putSlots = slotsAvail - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots) by dsimp +zetaDelta only at *; omega]
          sep_rw [pack_unit_ok_40 m.Block rb.x8 hsret]; exact Entails.rfl) ?_
        sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

theorem one_time_pre_key_files_remove_pre_key_poll_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (removePreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  cases hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) with
  | none => exact remove_pre_key_poll_no_put_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id physAvail slotsAvail (by simp [hget])
  | some bytes =>
    cases bytes with
    | nil => exact remove_pre_key_poll_no_put_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id physAvail slotsAvail (by simp [hget])
    | cons b0 bsRest => exact remove_pre_key_poll_nonempty_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id b0 bsRest physAvail slotsAvail hget

/-! ## 2. `SessionFiles::load_session::{closure#0}` -/

@[expose] def loadSessionRes
    (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    Option (Option (List (List (BitVec 8)) × Option ProtoSessionData)) :=
  match dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) with
  | none => none | some [] => some none | some (b :: bs) => (sessDec (b :: bs)).map some

@[expose] def loadSessionPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (sessDeserBounded : List (BitVec 8) → Prop)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail sessCodecPhys sessCodecSlots : Nat) : AbiSpec where
  stackNeed := 33616 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let addrTxt := addressTextBytes nameBytes devId
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 368 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      DirValidRead entries dirBytes changed addrTxt ∧
      (∀ bs, dirGetOpt entries dirBytes changed addrTxt = some bs → bs ≠ [] → sessDeserBounded bs) ∧
      ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys ≤ physAvail ∧
      ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 368 ∗ BoxedFuture24AddrOwn m.Block pinBoxPtr selfPtr addrPtr 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    LoadSessionPollResultOwn m.Block sretPtr
      (loadSessionRes sessDec entries dirBytes changed nameBytes devId) ∗
    BoxedFuture24AddrOwn m.Block pinBoxPtr selfPtr addrPtr 1#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗ openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys))
      (slotsAvail - (ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots))

#derive_abi_frames loadSessionPollSpec

set_option hygiene false in
local macro "load_session_prologue" : tactic => `(tactic| (
  have hcode : ctx ⊢ CodeAtomLoaded loadSessionPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hmemcpy_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmemcpy_ctx (memcpy_uninit_sym_ok dq src hpl.sym_memcpy)
  have hv3c := hpl.no_veneers loadSessionPollAtom.id 0x3c; have hv50 := hpl.no_veneers loadSessionPollAtom.id 0x50
  have hv74 := hpl.no_veneers loadSessionPollAtom.id 0x74; have hvb0 := hpl.no_veneers loadSessionPollAtom.id 0xb0
  have hve0 := hpl.no_veneers loadSessionPollAtom.id 0xe0; have hv104 := hpl.no_veneers loadSessionPollAtom.id 0x104
  have hv148 := hpl.no_veneers loadSessionPollAtom.id 0x148
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [loadSessionPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hpath, hnm, hvread, hsdb, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture24AddrOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sym_stack_alloc 848; sym_steps
  try simp only [show rb.sp - 96#64 - 752#64 = rb.sp - 848#64 by bv_omega] at *
  have hspF : (rb.sp - 848#64).toNat + 848 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 848 + 848 ≤ _; omega
  refine reaches_init_u64 (rb.sp - 848#64) (by sep_frame; exact Entails.rfl) fun _ => ?_
  refine reaches_materialize_uninit ((rb.sp - 848#64) + 8#64) 312 (by sep_frame; exact Entails.rfl) fun u312 hu312 => ?_
  refine reaches_init_u128 ((rb.sp - 848#64) + 320#64) (by sep_frame; exact Entails.rfl) fun _ => ?_
  have hat_pre : ((rb.sp - 848#64) + 344#64).toNat + 24 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      ADDR_TEXT_PHYS ≤ physAvail ∧ ADDR_TEXT_SLOTS ≤ slotsAvail := by
    refine ⟨?_, hnm, by omega, by omega⟩
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 848#64).toNat + 344 < _; omega)]
    change (rb.sp - 848#64).toNat + 344 + 24 ≤ _; omega
  sym_call (hintra.address_text_ok ((rb.sp - 848#64) + 344#64) addrPtr dqAddr nameBytes devId physAvail slotsAvail)
  let addrTxt := addressTextBytes nameBytes devId
  let p1 := physAvail - ADDR_TEXT_PHYS; let s1 := slotsAvail - ADDR_TEXT_SLOTS
  unfold RustVecU8Own; sym_open_inv as ⟨capA, bufA, _, hleA, h63A, hneA, hbufA⟩
  have hcapA_ne : capA ≠ 0 := by have := addressTextBytes_length_pos nameBytes devId; omega
  simp only [hcapA_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]
  have h368_bnd : ((rb.sp - 848#64) + 368#64).toNat + 368 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 848#64).toNat + 368 < _; omega)]
    change (rb.sp - 848#64).toNat + 368 + 368 ≤ _; omega
  have hget_pre : ((rb.sp - 848#64) + 368#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      bufA.toNat + addrTxt.length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes changed addrTxt ∧
      DIR_GET_PHYS ≤ p1 ∧ DIR_GET_SLOTS ≤ s1 :=
    ⟨by omega, hpath, by dsimp +zetaDelta only at *; omega, hvread,
      by dsimp +zetaDelta only at *; omega, by dsimp +zetaDelta only at *; omega⟩
  sym_call (hintra.dir_get_ok ((rb.sp - 848#64) + 368#64) selfPtr pathPtr bufA dqDir dqPath .full dqFs
    entries dirBytes changed addrTxt p1 s1)
  let p2 := p1 - DIR_GET_PHYS; let s2 := s1 - DIR_GET_SLOTS
  let pEnd := physAvail - (ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys)
  let sEnd := slotsAvail - (ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots)
  have hsp8_bnd : ((rb.sp - 848#64) + 8#64).toNat + 312 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 848#64).toNat + 8 < _; omega)]
    change (rb.sp - 848#64).toNat + 8 + 312 ≤ _; omega
  have hsret56_bnd : (rb.x8 + 56#64).toNat + 312 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change rb.x8.toNat + 56 < _; omega)]; change rb.x8.toNat + 56 + 312 ≤ _; omega
  have hsret8_bnd : (rb.x8 + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change rb.x8.toNat + 8 < _; omega)]; change rb.x8.toNat + 8 + 48 ≤ _; omega
  refine Reaches.mono_pre (by
    have hs56 := ptsToUninit_add (addr := rb.x8) (m := 56) (n := 312) (by decide)
    rw [show (56 : Nat) + 312 = 368 from rfl, show BitVec.ofNat 64 56 = 56#64 from rfl] at hs56
    sep_rw [hs56]; exact Entails.rfl) ?_))

set_option maxHeartbeats 400000 in
private theorem load_session_poll_none_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) = none) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId
        physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  load_session_prologue
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd)
    (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)
  rw [show dirGetOpt entries dirBytes changed addrTxt = none from hget]; dsimp only [ResultNeg2AnyErrOwn]
  refine Reaches.mono_pre (by
    sep_rw [headRelocatable_speAnyOwn m.Block ((rb.sp - 848#64) + 368#64) (by omega)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
  rw [ptsTo_split40 ((rb.sp - 848#64) + 368#64 + 8#64) htail_len,
    show (rb.sp - 848#64) + 368#64 + 8#64 = (rb.sp - 848#64) + 376#64 by bv_omega,
    show ((rb.sp - 848#64) + 376#64) + 8#64 = (rb.sp - 848#64) + 384#64 by bv_omega,
    show ((rb.sp - 848#64) + 376#64) + 16#64 = (rb.sp - 848#64) + 392#64 by bv_omega,
    show ((rb.sp - 848#64) + 376#64) + 24#64 = (rb.sp - 848#64) + 400#64 by bv_omega]
  sym_steps; sym_branch hbr_cmn
  · sym_steps; sym_branch hbr_capA
    · exfalso; exact hcapA_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capA))
    · refine reaches_forget_vec_data bufA capA addrTxt hleA (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufA capA p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps
      have hmc_pure : u312.length = (312#64 : BitVec 64).toNat ∧
          (rb.x8 + 56#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
          ((rb.sp - 848#64) + 8#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hu312, hsret56_bnd, hsp8_bnd⟩
      sym_call (hmemcpy .full u312); sym_steps; sym_stack_free
      refine Reaches.mono_pre (by
        norm_epilogue
        sep_rw [fuse_split40_sret16 rb.x8 htail_len]
        have hspe : (ptsTo (rb.x8 + 8#64) .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 16#64) .full bsTail ∗ Hspe) ⊢
            SignalProtocolErrorAnyOwn m.Block (rb.x8 + 8#64) .full := by
          rw [show rb.x8 + 16#64 = (rb.x8 + 8#64) + 8#64 by bv_omega]; exact hrec_spe (rb.x8 + 8#64) hsret8_bnd
        sep_rw [hspe]
        have hres : (ptsTo rb.x8 .full (leBytes64 resultOkNeg2Word) ∗
            SignalProtocolErrorAnyOwn m.Block (rb.x8 + 8#64) .full ∗ ptsTo (rb.x8 + 56#64) .full u312) ⊢
            LoadSessionPollResultOwn m.Block rb.x8
              (loadSessionRes sessDec entries dirBytes changed nameBytes devId) := by
          unfold loadSessionRes; rw [hget]; unfold LoadSessionPollResultOwn ptsToU64
          apply Entails.trans _ (sepExists_intro _ u312); exact pure_sepConj_intro_left ⟨hsret, hu312⟩ (by sep_perm)
        sep_rw [hres]; sep_rw [hmono2]; exact Entails.rfl) ?_
      sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
  · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn

set_option maxHeartbeats 400000 in
private theorem load_session_poll_empty_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) = some []) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId
        physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  load_session_prologue
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd)
    (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)
  rw [show dirGetOpt entries dirBytes changed addrTxt = some [] from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (rb.sp - 848#64) + 368#64 + 8#64 = (rb.sp - 848#64) + 376#64 by bv_omega]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  free_empty_vec_cbz_cont capB bufB p2 s2
    ((try sym_steps); sym_branch hbr_capA
     · refine reaches_forget_vec_data bufA capA addrTxt hleA (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
       sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufA capA p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
       sym_steps
       have hmc_pure : u312.length = (312#64 : BitVec 64).toNat ∧
           (rb.x8 + 56#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
           ((rb.sp - 848#64) + 8#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hu312, hsret56_bnd, hsp8_bnd⟩
       sym_call (hmemcpy .full u312); sym_steps; sym_stack_free
       refine Reaches.mono_pre (by
         norm_epilogue
         sep_rw [pack_load_none_48 m.Block rb.x8 (loadSessionRes sessDec entries dirBytes changed nameBytes devId)
           (by unfold loadSessionRes; rw [hget]) hsret hu312]
         sep_rw [hmono2]; exact Entails.rfl) ?_
       sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
     · exfalso; exact hcapA_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_capA)))

set_option hygiene false in
local macro "load_session_deser_prologue" cont:tactic : tactic => `(tactic| (
  load_session_prologue
  rw [show dirGetOpt entries dirBytes changed addrTxt = some (b0 :: bsRest) from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (rb.sp - 848#64) + 368#64 + 8#64 = (rb.sp - 848#64) + 376#64 by bv_omega]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  have hcapB_ne : capB ≠ 0 := by simp at hleB; omega
  simp only [hcapB_ne, ↓reduceIte]
  have hlen_fc : (b0 :: bsRest).length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_branch hbr_len
  · exfalso; have : (b0 :: bsRest).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB ⊢; omega)).mp (by simpa using hbr_len); simp at this
  · refine reaches_reset_dir_get_slot ((rb.sp - 848#64) + 368#64) _ _ _ _ 320 hpad16 (by decide) (by
      rw [show ((rb.sp - 848#64) + 368#64) + 8#64 = (rb.sp - 848#64) + 376#64 by bv_omega,
        show ((rb.sp - 848#64) + 368#64) + 16#64 = (rb.sp - 848#64) + 384#64 by bv_omega,
        show ((rb.sp - 848#64) + 368#64) + 24#64 = (rb.sp - 848#64) + 392#64 by bv_omega,
        show ((rb.sp - 848#64) + 368#64) + 32#64 = (rb.sp - 848#64) + 400#64 by bv_omega,
        show ((rb.sp - 848#64) + 368#64) + 48#64 = (rb.sp - 848#64) + 416#64 by bv_omega]
      sep_frame; exact Entails.rfl) ?_
    sym_steps
    have hbufB_len : bufB.toNat + (bsRest.length + 1) ≤ 2 ^ 64 := by simp at hleB; omega
    have hsdb_cur : sessDeserBounded (b0 :: bsRest) := hsdb (b0 :: bsRest) hget (by simp)
    have hdes_pre : ((rb.sp - 848#64) + 368#64).toNat + 368 ≤ 2 ^ 64 ∧ bufB.toNat + (b0 :: bsRest).length ≤ 2 ^ 64 ∧
        (b0 :: bsRest).length ≤ FILE_CAP ∧ sessDeserBounded (b0 :: bsRest) ∧ sessCodecPhys ≤ p2 ∧ sessCodecSlots ≤ s2 :=
      ⟨h368_bnd, by simp at hleB ⊢; omega, hlen_fc, hsdb_cur, by dsimp +zetaDelta only at *; omega, by dsimp +zetaDelta only at *; omega⟩
    sym_call (hext.session_record_deserialize_ok ((rb.sp - 848#64) + 368#64) bufB .full (b0 :: bsRest) p2 s2)
    sym_open_inv as ⟨paD, saD, hpaD, hsaD⟩
    refine Reaches.mono_pre (by
      sep_rw [m.Heap_mono (phys := paD) (slots := saD) (phys' := pEnd) (slots' := sEnd)
        (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)]; exact Entails.rfl) ?_
    $cont))

set_option maxHeartbeats 400000 in
private theorem load_session_poll_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId b0 : BitVec 8) (bsRest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) = some (b0 :: bsRest))
    (hdec : sessDec (b0 :: bsRest) = none) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  load_session_deser_prologue (
    rw [hdec]; dsimp only [SessionRecordDeserResultOwn]; sym_open_inv as ⟨tail312, _, ht312⟩
    refine Reaches.mono_pre (by
      sep_rw [headRelocatable_speAnyOwn m.Block ((rb.sp - 848#64) + 368#64 + 8#64) (by
        rw [show (rb.sp - 848#64) + 368#64 + 8#64 = (rb.sp - 848#64) + 376#64 by bv_omega, BitVec.toNat_add,
          Nat.mod_eq_of_lt (by change (rb.sp - 848#64).toNat + 376 < _; omega)]
        change (rb.sp - 848#64).toNat + 376 + 48 ≤ _; omega)]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspe, _, htail_len, hrec_spe⟩
    rw [ptsTo_split40 ((rb.sp - 848#64) + 368#64 + 8#64 + 8#64) htail_len,
      show (rb.sp - 848#64) + 368#64 + 8#64 + 8#64 = (rb.sp - 848#64) + 384#64 by bv_omega,
      show (rb.sp - 848#64) + 368#64 + 8#64 = (rb.sp - 848#64) + 376#64 by bv_omega,
      show ((rb.sp - 848#64) + 384#64) + 8#64 = (rb.sp - 848#64) + 392#64 by bv_omega,
      show ((rb.sp - 848#64) + 384#64) + 16#64 = (rb.sp - 848#64) + 400#64 by bv_omega,
      show ((rb.sp - 848#64) + 384#64) + 24#64 = (rb.sp - 848#64) + 408#64 by bv_omega,
      show (rb.sp - 848#64) + 368#64 + 56#64 = (rb.sp - 848#64) + 424#64 by bv_omega]
    sym_steps; sym_branch hbr_cbnzB
    · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
      (try sym_steps); sym_branch hbr_cbnzA
      · refine reaches_forget_vec_data bufA capA addrTxt hleA (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufA capA pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_steps
        have hmc_pure : u312.length = (312#64 : BitVec 64).toNat ∧ (rb.x8 + 56#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
            ((rb.sp - 848#64) + 8#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hu312, hsret56_bnd, hsp8_bnd⟩
        sym_call (hmemcpy .full u312); sym_steps; sym_stack_free
        refine Reaches.mono_pre (by
          norm_epilogue; sep_rw [fuse_split40_sret16 rb.x8 htail_len]
          have hspe : (ptsTo (rb.x8 + 8#64) .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 16#64) .full bsTail ∗ Hspe) ⊢
              SignalProtocolErrorAnyOwn m.Block (rb.x8 + 8#64) .full := by
            rw [show rb.x8 + 16#64 = (rb.x8 + 8#64) + 8#64 by bv_omega]; exact hrec_spe (rb.x8 + 8#64) hsret8_bnd
          sep_rw [hspe]
          have hres : (ptsTo rb.x8 .full (leBytes64 resultOkNeg2Word) ∗
              SignalProtocolErrorAnyOwn m.Block (rb.x8 + 8#64) .full ∗ ptsTo (rb.x8 + 56#64) .full u312) ⊢
              LoadSessionPollResultOwn m.Block rb.x8 (loadSessionRes sessDec entries dirBytes changed nameBytes devId) := by
            unfold loadSessionRes; rw [hget]; dsimp only; rw [hdec]; unfold LoadSessionPollResultOwn ptsToU64
            apply Entails.trans _ (sepExists_intro _ u312); exact pure_sepConj_intro_left ⟨hsret, hu312⟩ (by sep_perm)
          sep_rw [hres]; exact Entails.rfl) ?_
        sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
      · exfalso; exact hcapA_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_cbnzA))
    · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_cbnzB)))

set_option maxHeartbeats 400000 in
private theorem load_session_poll_ok_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId b0 : BitVec 8) (bsRest : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) (hget : dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) = some (b0 :: bsRest))
    (hdec : sessDec (b0 :: bsRest) = some (prev, curr)) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  load_session_deser_prologue (
    rw [hdec]; dsimp only [SessionRecordDeserResultOwn]
    refine Reaches.mono_pre (by
      sep_rw [headRelocatable_sessionRecordRawOwn m.Block prev curr ((rb.sp - 848#64) + 368#64) h368_bnd]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hsess, hw0_ne, htail_len, hrec_sess⟩
    have ht48 : (bsTail.take 48).length = 48 := by simp [htail_len]
    have hd48 : (bsTail.drop 48).length = 312 := by simp [htail_len]
    rw [show bsTail = bsTail.take 48 ++ bsTail.drop 48 from (List.take_append_drop 48 bsTail).symm] at hrec_sess ⊢
    rw [ptsTo_append_full ((rb.sp - 848#64) + 368#64 + 8#64) (bsTail.take 48) (bsTail.drop 48) (by simp [ht48, hd48]),
      ht48, show (rb.sp - 848#64) + 368#64 + 8#64 + BitVec.ofNat 64 48 = (rb.sp - 848#64) + 424#64 by bv_omega,
      show (rb.sp - 848#64) + 368#64 + 8#64 = (rb.sp - 848#64) + 376#64 by bv_omega,
      ptsTo_split48 ((rb.sp - 848#64) + 376#64) ht48,
      show ((rb.sp - 848#64) + 376#64) + 8#64 = (rb.sp - 848#64) + 384#64 by bv_omega,
      show ((rb.sp - 848#64) + 376#64) + 16#64 = (rb.sp - 848#64) + 392#64 by bv_omega,
      show ((rb.sp - 848#64) + 376#64) + 24#64 = (rb.sp - 848#64) + 400#64 by bv_omega,
      show ((rb.sp - 848#64) + 376#64) + 32#64 = (rb.sp - 848#64) + 408#64 by bv_omega]
    sym_steps; sym_branch hbr_cmn1
    · exfalso; simp at hbr_cmn1; exact cmn_neg1_ne hw0_ne hbr_cmn1
    · refine reaches_forget_ptsTo ((rb.sp - 848#64) + 8#64) 312 (by sep_frame; exact Entails.rfl) hu312 ?_
      sym_steps
      have h424_bnd : ((rb.sp - 848#64) + 424#64).toNat + 312 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (rb.sp - 848#64).toNat + 424 < _; omega)]; change (rb.sp - 848#64).toNat + 424 + 312 ≤ _; omega
      have hmc1_pure : (bsTail.drop 48).length = (312#64 : BitVec 64).toNat ∧ ((rb.sp - 848#64) + 8#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
          ((rb.sp - 848#64) + 424#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hd48, hsp8_bnd, h424_bnd⟩
      sym_call (hmemcpy .full (bsTail.drop 48)); sym_branch hbr_cbnzB
      · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
        (try sym_steps); sym_branch hbr_cbnzA
        · refine reaches_forget_vec_data bufA capA addrTxt hleA (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufA capA pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
          sym_steps
          have hmc2_pure : (bsTail.drop 48).length = (312#64 : BitVec 64).toNat ∧ (rb.x8 + 56#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
              ((rb.sp - 848#64) + 8#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hd48, hsret56_bnd, hsp8_bnd⟩
          sym_call (hmemcpy .full (bsTail.drop 48)); sym_steps; sym_stack_free
          refine Reaches.mono_pre (by
            norm_epilogue; sep_rw [fuse_split48_sret8 rb.x8 ht48]
            have ha := (ptsTo_append_full (rb.x8 + 8#64) (bsTail.take 48) (bsTail.drop 48) (by simp [ht48, hd48])).symm
            rw [ht48, show (rb.x8 + 8#64) + BitVec.ofNat 64 48 = rb.x8 + 56#64 by bv_omega] at ha; sep_rw [ha]
            have hres : (ptsTo rb.x8 .full (leBytes64 w0) ∗
                ptsTo (rb.x8 + 8#64) .full (bsTail.take 48 ++ bsTail.drop 48) ∗ Hsess) ⊢
                LoadSessionPollResultOwn m.Block rb.x8 (loadSessionRes sessDec entries dirBytes changed nameBytes devId) := by
              unfold loadSessionRes; rw [hget]; dsimp only; rw [hdec]; dsimp only [Option.map, LoadSessionPollResultOwn]; exact hrec_sess rb.x8 hsret
            sep_rw [hres]; exact Entails.rfl) ?_
          sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
        · exfalso; exact hcapA_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_cbnzA))
      · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_cbnzB)))

theorem session_files_load_session_poll_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  cases hget : dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) with
  | none => exact load_session_poll_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId physAvail slotsAvail hget
  | some bytes =>
    cases bytes with
    | nil => exact load_session_poll_empty_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId physAvail slotsAvail hget
    | cons b0 bsRest =>
      cases hdec : sessDec (b0 :: bsRest) with
      | none => exact load_session_poll_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId b0 bsRest physAvail slotsAvail hget hdec
      | some sc =>
        rcases sc with ⟨prev, curr⟩
        exact load_session_poll_ok_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId b0 bsRest prev curr physAvail slotsAvail hget hdec

end LibsignalBinary.Proofs.Cli.StoresSessionPreKey3
