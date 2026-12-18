/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_ratchet::decrypt_signal` Sub-Atoms, Small Pool, & Clone Stage 1a (`Cli.RatchetDecrypt1`)

Sub-atom window combinators on `decryptSignalAtom`, stack-slot predicates, `RatchetSmallPool`,
`receiver_chains` slice-clone loop (`+0x03b0 .. +0x0408`), and `SessionStructure::clone` Stage 1a
(`+0x0200 .. +0x0308`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (GName Dfrac AbiSpec AbiCallOk CalleeSavedPreserved MachineRegs SepProp SepPersistent StackBelow Entails Reaches
  emp emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepConj_elim_right pers_dup pure_sepConj_elim_left sepExists_intro sepExists_elim sepImp sepImp_intro sepImp_mp
  regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsToUninit_zero ptsTo_append)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngIface MallocngPlacement mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym rdlAllocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own ProtoChainData ProtoChainOwn
  OptProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame abiCallOk_frame_conseq)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliRatchetDecryptLoadedCtx cliHrmLoadedCtx_to_ratchetDecrypt
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom chainCloneAtom rd_ctx_decrypt_signal_code
  vecU8ClonePhysCost vecU8CloneSlotsCost amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedOptChainClonePhys amortizedOptChainCloneSlots amortizedChainSliceClonePhys amortizedChainSliceCloneSlots
  amortizedVecChainClonePhys amortizedVecChainCloneSlots ProtoChainCloneBounded SessionStructureCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp reaches_contradict_false
  reaches_forget_ptsTo ofNat64_toNat ofNat64_eq_zero_iff reaches_strip_alloc_pure
  reloc_protoChain ClonedVecParts max_malloc_req_lt_pow63 clonedVecParts_empty clonedVecParts_nonempty
  pack_rustVecU8Src alloc_u8_pure memcpy_u8_pure memcpy_in_rd ite_true_of ite_false_of)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 split_ptsTo_word128)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  shiftAtomPl_symAddr_apply shiftAtomPl_no_veneers checkSubCodeAtom codeAtomLoaded_subAtom)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SmallClonePool2 (amortizedChainCloneSpec)
open LibsignalBinary.Proofs.Cli.SmallClonePool (SmallClonePoolHeap smallClonePoolHeap_mono enter_smallClonePool
  exit_smallClonePool rust_alloc_std_small_pool_in_runtime_ctx chain_clone_small_pool_rd_ok)
open LibsignalBinary.Generated.Cli (lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125AtomId
  libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
  rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId)

attribute [local simp] readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Saved Registers, Stack Slots, Word Splitters, & Sub-Atom Combinators -/

@[expose] def DecSavedRegs (saveBase : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo saveBase .full (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
  ptsTo (saveBase + 0x10#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (saveBase + 0x20#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (saveBase + 0x30#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (saveBase + 0x40#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (saveBase + 0x50#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (saveBase + 0x60#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

@[expose] def SimdV10To15Eq (r0 r : MachineRegs) : Prop :=
  r.simd.v10.truncate 64 = r0.simd.v10.truncate 64 ∧ r.simd.v11.truncate 64 = r0.simd.v11.truncate 64 ∧
  r.simd.v12.truncate 64 = r0.simd.v12.truncate 64 ∧ r.simd.v13.truncate 64 = r0.simd.v13.truncate 64 ∧
  r.simd.v14.truncate 64 = r0.simd.v14.truncate 64 ∧ r.simd.v15.truncate 64 = r0.simd.v15.truncate 64

theorem simdV10To15Eq_refl (r : MachineRegs) : SimdV10To15Eq r r := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem simdV10To15Eq_upd {r0 r1 r2 : MachineRegs} (h : SimdV10To15Eq r0 r1)
    (h10 : r2.simd.v10 = r1.simd.v10 := by rfl) (h11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r2.simd.v12 = r1.simd.v12 := by rfl) (h13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r2.simd.v14 = r1.simd.v14 := by rfl) (h15 : r2.simd.v15 = r1.simd.v15 := by rfl) : SimdV10To15Eq r0 r2 := by
  rcases h with ⟨e10, e11, e12, e13, e14, e15⟩
  exact ⟨by rw [h10]; exact e10, by rw [h11]; exact e11, by rw [h12]; exact e12,
         by rw [h13]; exact e13, by rw [h14]; exact e14, by rw [h15]; exact e15⟩

theorem simdV10To15Eq_step {r0 r1 r1' r2 : MachineRegs} (h1 : SimdV10To15Eq r0 r1) (h2 : CalleeSavedPreserved r1' r2)
    (h10 : r1'.simd.v10 = r1.simd.v10 := by rfl) (h11 : r1'.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r1'.simd.v12 = r1.simd.v12 := by rfl) (h13 : r1'.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r1'.simd.v14 = r1.simd.v14 := by rfl) (h15 : r1'.simd.v15 = r1.simd.v15 := by rfl) : SimdV10To15Eq r0 r2 := by
  rcases h1 with ⟨e10, e11, e12, e13, e14, e15⟩
  exact ⟨h2.d10_eq.trans (by rw [h10]; exact e10), h2.d11_eq.trans (by rw [h11]; exact e11),
         h2.d12_eq.trans (by rw [h12]; exact e12), h2.d13_eq.trans (by rw [h13]; exact e13),
         h2.d14_eq.trans (by rw [h14]; exact e14), h2.d15_eq.trans (by rw [h15]; exact e15)⟩

@[expose] def DecArgSlots (spF : BitVec 64) (pl : LinkPlacement) (smPtr remotePtr localPtr sessPtr idPtr : BitVec 64) : SepProp :=
  let vt34 := pl.atomAddr sessionStoreVtAtom.id; let vt35 := pl.atomAddr identityStoreVtAtom.id; let loc8 := spF + 0xe8f#64
  ptsTo (spF + 0xc0#64) .full (leBytes64 smPtr ++ leBytes64 remotePtr) ∗ ptsTo (spF + 0xd0#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
  ptsTo (spF + 0xe0#64) .full (leBytes64 vt34 ++ leBytes64 idPtr) ∗ ptsTo (spF + 0xf0#64) .full (leBytes64 vt35 ++ leBytes64 loc8) ∗
  ptsTo (spF + 0x100#64) .full (leBytes64 smPtr ++ leBytes64 remotePtr) ∗ ptsTo (spF + 0x110#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
  ptsTo (spF + 0x120#64) .full (leBytes64 vt34 ++ leBytes64 idPtr) ∗ ptsTo (spF + 0x130#64) .full (leBytes64 vt35 ++ leBytes64 loc8)

@[expose] def DecWakerCtx (spF : BitVec 64) (pl : LinkPlacement) : SepProp :=
  let wvt := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_8Atom.id
  ptsToU64 (spF + 0x300#64) .full wvt ∗ ptsToU64 (spF + 0x308#64) .full wvt ∗ ptsToU64 (spF + 0x310#64) .full 0#64

@[expose] def DecClosureEnv (spF smPtr remotePtr : BitVec 64) : SepProp :=
  ptsToU64 (spF + 0x5d0#64) .full remotePtr ∗ ptsToUninit (spF + 0x5d8#64) 4 ∗ ptsToU8 (spF + 0x5dc#64) .full 2#8 ∗
  ptsToUninit (spF + 0x5dd#64) 3 ∗ ptsToU64 (spF + 0x5e0#64) .full (spF + 0x5dc#64) ∗
  ptsToU64 (spF + 0x5e8#64) .full smPtr ∗ ptsToU64 (spF + 0x5f0#64) .full (spF + 0x5d0#64)

theorem reaches_pers_extract {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx Q R : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp} (hq : ctx ⊢ Q) (hk : Reaches onExit pc (ctx ∗ Q ∗ R) post) : Reaches onExit pc (ctx ∗ R) post :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx)))
    (Entails.trans (by sep_perm) (sepConj_mono_right ctx (sepConj_mono_left R hq)))) hk

theorem sepImp_mp_swap (P Q : SepProp) : P ∗ (P -∗ Q) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_comm P (P -∗ Q))) (sepImp_mp P Q)

theorem leBytes32_word32_exact {xs : List (BitVec 8)} (h : xs.length = 4) : leBytes32 (word32OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]; simp [h]

theorem split_ptsTo_word32 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 4 + n) (hbnd : 4 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsTo (p + 4#64) .full (bs.drop 4)) := by
  have htake : bs = bs.take 4 ++ bs.drop 4 := (List.take_append_drop 4 bs).symm
  have htlen : (bs.take 4).length = 4 := by simp [hlen]
  have hdlen : (bs.drop 4).length = n := by simp [hlen]
  conv_lhs => rw [htake]; rw [ptsTo_append (by rw [htlen, hdlen]; exact hbnd), htlen]
  have hw : word32OfBytesLE (bs.take 4) 0 = word32OfBytesLE bs 0 := by
    have h1 := leBytes32_word32_exact htlen
    have h2 : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
    simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) (h1.trans h2.symm)
  rw [show p + BitVec.ofNat 64 4 = p + 4#64 from rfl, ← leBytes32_word32_exact htlen, hw]; rfl

theorem ptsToU32_pair_u64 (p : BitVec 64) (w : BitVec 64) :
    (ptsToU32 p .full (w.truncate 32) ∗ ptsToU32 (p + 4#64) .full ((w >>> 32).truncate 32)) = ptsToU64 p .full w := by
  dsimp only [ptsToU32, ptsToU64]
  have hbytes : leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) = leBytes64 w := by
    unfold leBytes32 leBytes64; simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro i hi;
       simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
         hi, show i < 32 by omega, show 8 + i < 32 by omega, show 16 + i < 32 by omega,
         show 24 + i < 32 by omega, Nat.zero_add, decide_true, Bool.true_and];
       try (congr 1; omega))
  have h1 : (leBytes32 (w.truncate 32)).length = 4 := rfl
  have h2 : (leBytes32 ((w >>> 32).truncate 32)).length = 4 := rfl
  rw [← hbytes, ptsTo_append (addr := p) (by rw [h1, h2]; decide), h1]

theorem zext32_or_shift32_lo (a b : BitVec 32) : ((a.zeroExtend 64) ||| ((b.zeroExtend 64) <<< 32)).truncate 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    hi, show i < 64 by omega, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and]

theorem zext32_or_shift32_hi (a b : BitVec 32) : (((a.zeroExtend 64) ||| ((b.zeroExtend 64) <<< 32)) >>> 32).truncate 32 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have ha : a.getLsbD (32 + i) = false := BitVec.getLsbD_of_ge a (32 + i) (by omega)
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    hi, ha, show i < 64 by omega, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
    show 32 + i - 32 = i by omega, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or]

@[simp] theorem readSlice16_leBytes64_pair (x y : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 x ++ leBytes64 y) 0 16 = leBytes64 x ++ leBytes64 y := by unfold AtomSep.Pure.readSlice leBytes64; rfl

@[simp] theorem word64_leBytes64_pair_0 (x y : BitVec 64) : word64OfBytesLE (leBytes64 x ++ leBytes64 y) 0 = x := by
  have h : leBytes64 (word64OfBytesLE (leBytes64 x ++ leBytes64 y) 0) = leBytes64 x := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_zero, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using congrArg (fun bs => word64OfBytesLE bs 0) h

@[simp] theorem word64_leBytes64_pair_8 (x y : BitVec 64) : word64OfBytesLE (leBytes64 x ++ leBytes64 y) 8 = y := by
  have h : leBytes64 (word64OfBytesLE (leBytes64 x ++ leBytes64 y) 8) = leBytes64 y := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes64 y)).take 8 = leBytes64 y; rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using congrArg (fun bs => word64OfBytesLE bs 0) h

@[simp] theorem zext128_trunc64 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_setWidth, hi, show i < 128 by omega, decide_true, Bool.true_and]

theorem liftDecSymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec} (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit ((shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff) ∗ ctx) spec := by
  rw [shiftAtomPl_symAddr_apply]; exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem liftDecAtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec) (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit ((shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff) ∗ ctx) spec := by
  rw [shiftAtomPl_atomAddr_ne pl decryptSignalAtom.id subAtom.id calleeId startOff hne]; exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

class SepJoin (A B : SepProp) (C : outParam SepProp) where eq : A ∗ B = C
instance (priority := 100) sepJoin_emp_l {B : SepProp} : SepJoin emp B B := ⟨emp_sepConj B⟩
instance (priority := 90) sepJoin_emp_r {A : SepProp} : SepJoin A emp A := ⟨sepConj_emp A⟩
instance (priority := 10) sepJoin_def {A B : SepProp} : SepJoin A B (A ∗ B) := ⟨rfl⟩

class StripDecCtx (ctx P : SepProp) (Q : outParam SepProp) where entails : P ⊢ Q
instance (priority := 100) stripDecCtx_sep {ctx A B A' B' C : SepProp} [ha : StripDecCtx ctx A A'] [hb : StripDecCtx ctx B B'] [hj : SepJoin A' B' C] :
    StripDecCtx ctx (A ∗ B) C := ⟨Entails.trans (sepConj_mono ha.entails hb.entails) (Entails.of_eq hj.eq)⟩
instance (priority := 90) stripDecCtx_ctx {ctx : SepProp} : StripDecCtx ctx ctx emp := ⟨by sep_cancel⟩
instance (priority := 90) stripDecCtx_code {ctx : SepProp} {a : CodeAtom} {p : LinkPlacement} : StripDecCtx ctx (CodeAtomLoaded a p) emp := ⟨by sep_cancel⟩
instance (priority := 90) stripDecCtx_emp {ctx : SepProp} : StripDecCtx ctx emp emp := ⟨Entails.rfl⟩
instance (priority := 10) stripDecCtx_keep {ctx P : SepProp} : StripDecCtx ctx P P := ⟨Entails.rfl⟩

class DupCtxFrom (ctx : SepProp) [SepPersistent ctx] (P : SepProp) where dup : P ⊢ ctx ∗ P
instance (priority := 100) dupCtx_here (ctx : SepProp) [SepPersistent ctx] : DupCtxFrom ctx ctx := ⟨Entails.of_eq (pers_dup ctx)⟩
instance (priority := 90) dupCtx_left (ctx : SepProp) [SepPersistent ctx] {A B : SepProp} [h : DupCtxFrom ctx A] : DupCtxFrom ctx (A ∗ B) :=
  ⟨Entails.trans (sepConj_mono_left B h.dup) (Entails.of_eq (sepConj_assoc ctx A B))⟩
instance (priority := 80) dupCtx_right (ctx : SepProp) [SepPersistent ctx] {A B : SepProp} [h : DupCtxFrom ctx B] : DupCtxFrom ctx (A ∗ B) :=
  ⟨Entails.trans (sepConj_mono_right A h.dup) (by sep_perm)⟩

theorem reaches_with_decSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hok : checkSubCodeAtom decryptSignalAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    [hd : DupCtxFrom ctx P] [hs : StripDecCtx ctx P rest]
    (hk :
      ∀ [SepPersistent (CodeAtomLoaded subAtom (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff) ∗ ctx)],
        (CodeAtomLoaded subAtom (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff) ∗ ctx ⊢
          CodeAtomLoaded subAtom (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff)) →
        (∀ id off, (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff).veneerAt id off = none) →
        Reaches onExit ((shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff).atomAddr subAtom.id + BitVec.ofNat 64 localOff)
          ((CodeAtomLoaded subAtom (shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff) ∗ ctx) ∗ rest) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + offBv) P post := by
  subst hoff
  refine Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) ?_
  let plSub := shiftAtomPl pl decryptSignalAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub := Entails.trans (rd_ctx_decrypt_signal_code hctx) (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) := Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr decryptSignalAtom.id + BitVec.ofNat 64 (startOff + localOff) = plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hven : ∀ id off, plSub.veneerAt id off = none :=
    shiftAtomPl_no_veneers (parentId := decryptSignalAtom.id) (subId := subAtom.id) (startOff := startOff) hpl.no_veneers
  rw [hpc]; exact Reaches.mono_pre (sepConj_mono_left rest hdup) (@hk inferInstance (sepConj_elim_left _ _) hven)

theorem reaches_exit_decSub {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {P rest : SepProp} {post : BitVec 64 → SepProp}
    (ctx : SepProp) [SepPersistent ctx] {pcSub : BitVec 64} (targetOff : BitVec 64)
    [hd : DupCtxFrom ctx P] [hs : StripDecCtx ctx P rest]
    (hpc : pcSub = pl.atomAddr decryptSignalAtom.id + targetOff)
    (hk : Reaches onExit (pl.atomAddr decryptSignalAtom.id + targetOff) (ctx ∗ rest) post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) hk

syntax "exit_dec_sub " term:max term:max term:max : tactic
macro_rules
  | `(tactic| exit_dec_sub $pl $c $tgt) =>
    `(tactic| refine reaches_exit_decSub $pl $c $tgt (by (try rw [shiftAtomPl_atomAddr_self]); bv_omega) ?_)

/-! ## 2. Session-Wide Small-Allocation Pool Interface (`RatchetSmallPool`) -/

structure RatchetSmallPoolFor (PoolHeap : Nat → Nat → SepProp) (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  mono : ∀ {pa' pa0 sa' sa0}, pa' ≤ pa0 → sa' ≤ sa0 → PoolHeap pa0 sa0 ⊢ PoolHeap pa' sa'
  enter : ∀ pa sa, m.Heap (pa + SMALL_POOL_ENTRY_PHYS) (sa + SMALL_POOL_ENTRY_SLOTS) ⊢ PoolHeap pa sa
  exit : ∀ pa sa, PoolHeap pa sa ⊢ m.Heap pa sa
  alloc_std_ok : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec PoolHeap m.Block pa sa m.mallocStackNeed)
  chain_clone_ok : ∀ srcBlock sretPtr srcPtr dq ch pa sa,
    AbiCallOk onExit (pl.atomAddr chainCloneAtom.id) ctx (amortizedChainCloneSpec PoolHeap m.Block srcBlock sretPtr srcPtr dq ch pa sa m.mallocStackNeed)

@[expose] def RatchetSmallPool (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop :=
  ∃ PoolHeap : Nat → Nat → SepProp, RatchetSmallPoolFor PoolHeap onExit pl ctx m

theorem ratchetSmallPool_of_ratchetDecrypt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    RatchetSmallPool onExit pl ctx (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) :=
  ⟨SmallClonePoolHeap γ pl,
   { mono := smallClonePoolHeap_mono, enter := enter_smallClonePool γ pl, exit := exit_smallClonePool γ pl
     alloc_std_ok := fun pa sa => rust_alloc_std_small_pool_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hpl.runtime hrt hm pa sa
     chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa => chain_clone_small_pool_rd_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ srcBlock sretPtr srcPtr dq ch pa sa hpl hctx hrt hm }⟩

theorem ratchetSmallPool_of_mkMallocngIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    RatchetSmallPool onExit pl ctx (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) :=
  ratchetSmallPool_of_ratchetDecrypt hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hpl
    (cliHrmLoadedCtx_to_ratchetDecrypt hctx) hrt hm

theorem ratchetSmallPool_withFrame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hp : RatchetSmallPool onExit pl ctx m) (R : SepProp) :
    RatchetSmallPool onExit pl ctx (mallocngWithFrame m R) := by
  rcases hp with ⟨PoolHeap, hpFor⟩
  exact ⟨fun pa sa => PoolHeap pa sa ∗ R,
    { mono := fun hp' hs' => sepConj_mono_left R (hpFor.mono hp' hs')
      enter := fun pa sa => sepConj_mono_left R (hpFor.enter pa sa)
      exit := fun pa sa => sepConj_mono_left R (hpFor.exit pa sa)
      alloc_std_ok := fun pa sa =>
        abiCallOk_frame_conseq R (hpFor.alloc_std_ok pa sa) (Nat.le_refl _)
          (fun _ => Entails.of_eq (by dsimp only [rdlAllocSpec, mallocngWithFrame]; sep_perm))
          (fun _ _ => Entails.of_eq (by dsimp only [rdlAllocSpec, mallocngWithFrame]; sep_perm))
      chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa =>
        abiCallOk_frame_conseq R (hpFor.chain_clone_ok srcBlock sretPtr srcPtr dq ch pa sa) (Nat.le_refl _)
          (fun _ => Entails.of_eq (by dsimp only [amortizedChainCloneSpec, mallocngWithFrame]; sep_perm))
          (fun _ _ => Entails.of_eq (by dsimp only [amortizedChainCloneSpec, mallocngWithFrame]; sep_perm)) }⟩

/-! ## 3. Clone Sub-Atom Windows (`0x0200..0x06d4`, `0x1930..0x1968`) & Layout Peeks -/

@[expose] def decWin0200Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x0200 }, align := 4,
    bytes := [
      0xf940b7f9#32, 0xb942a3f8#32, 0xb4000719#32, 0xf940b3f3#32, 0x94000000#32, 0xaa1903e0#32, 0x52800021#32, 0x94000000#32, 0xb40120a0#32, 0xaa1303e1#32, 0xaa1903e2#32, 0xaa0003f4#32, 0x94000000#32, 0xf940c3f5#32, 0xb40005f5#32, 0xf940bff3#32,
      0x94000000#32, 0xaa1503e0#32, 0x52800021#32, 0x94000000#32, 0xb4011f80#32, 0xaa1303e1#32, 0xaa1503e2#32, 0xaa0003f6#32, 0x94000000#32, 0xf940cffa#32, 0xb40004da#32, 0xf940cbf3#32, 0x94000000#32, 0xaa1a03e0#32, 0x52800021#32, 0x94000000#32,
      0xb4011e60#32, 0xaa1303e1#32, 0xaa1a03e2#32, 0xf90027e0#32, 0x94000000#32, 0x1400001d#32, 0x911843e8#32, 0xaa1303e0#32, 0x94000000#32, 0x39406269#32, 0x90000008#32, 0x91000108#32, 0x528002ca#32, 0xf9031be8#32, 0xb9461bf5#32, 0xf9031fea#32,
      0xd360fd48#32, 0xf9430bf9#32, 0x3918a3e9#32, 0x53087eb4#32, 0x3cc1c2e0#32, 0x3cc0c2e1#32, 0xb905c3e8#32, 0x3d816fe0#32, 0x3d816be1#32, 0x14000818#32, 0x52800034#32, 0xf940c3f5#32, 0xb5fffa75#32, 0x52800036#32, 0xf940cffa#32, 0xb5fffb9a#32,
      0x52800028#32, 0xf90027e8#32, 0xf940f7e8#32, 0xb942a7e9#32, 0xf90043f6#32, 0xf90033fa#32, 0xb100051f#32, 0xb90057e9#32, 0x540010a0#32, 0x910303e8#32, 0x911843e0#32, 0x9104a101#32, 0x94000000#32, 0x3cc282e0#32, 0x3cc382e1#32, 0x3cc482e2#32,
      0xf9430be8#32, 0x3d82e3e0#32, 0x3cc582e0#32, 0x3d82e7e1#32, 0x3cc082e1#32, 0x3d82efe0#32, 0x3cc182e0#32, 0x3d82ebe2#32, 0xf90023e8#32, 0x3d82dbe1#32, 0x3d82dfe0#32, 0xf940dbfa#32, 0xa90ad3f5#32, 0xb4000e9a#32, 0x52800d08#32, 0xf940d7f6#32,
      0x9b087f53#32, 0x94000000#32, 0xaa1303e0#32, 0x52800101#32, 0x94000000#32, 0xb4011620#32, 0x52800d08#32, 0xaa0003fc#32, 0xaa1f03f3#32, 0x9b087f54#32, 0xaa1a03f5#32, 0xaa1603e1#32, 0xeb13029f#32, 0x540002a0#32, 0x911843e0#32, 0xd10006b5#32,
      0x9101a036#32, 0x8b130397#32, 0x94000000#32, 0x3dc193e0#32, 0x3dc197e1#32, 0x9101a273#32, 0x3dc19be2#32, 0x3dc18fe3#32, 0xaa1603e1#32, 0xad0186e0#32, 0x3dc187e0#32, 0x3dc18be1#32, 0xf9433be8#32, 0x3d8016e2#32, 0xad0006e0#32, 0xf90032e8#32,
      0x3d800ae3#32, 0xb5fffd75#32, 0xf9412be8#32, 0xb100051f#32, 0x54000a20#32, 0xf94133f5#32, 0xb9426be9#32, 0xb9426ff7#32, 0xb9427be8#32, 0x290527e8#32, 0xb400a855#32, 0xf9412ff3#32, 0x94000000#32, 0xaa1503e0#32, 0x52800021#32, 0x94000000#32,
      0xb4011000#32, 0xaa1303e1#32, 0xaa1503e2#32, 0xf90013e0#32, 0x94000000#32, 0xf9413bf3#32, 0xf94143e8#32, 0xf9001ff9#32, 0xb100051f#32, 0x54000820#32, 0xf9414bf6#32, 0xb9429be8#32, 0xb9001fe8#32, 0xb400a6f6#32, 0xf94147f4#32, 0x94000000#32,
      0xaa1603e0#32, 0x52800021#32, 0x94000000#32, 0xb4010f20#32, 0xaa1403e1#32, 0xaa1603e2#32, 0xf9000be0#32, 0x94000000#32, 0xf940e7f9#32, 0xfd4157e8#32, 0xb4000699#32, 0xf940e3f4#32, 0x94000000#32, 0xaa1903e0#32, 0x52800021#32, 0x94000000#32,
      0xb4010ba0#32, 0xaa1403e1#32, 0xaa1903e2#32, 0xaa0003fb#32, 0x94000000#32, 0xf940f3f4#32, 0xf9001bf6#32, 0xb4000574#32, 0xf90007f3#32, 0xaa1a03f3#32, 0xaa1503fa#32, 0x2a1703f5#32, 0x2a1803f7#32, 0xf940eff8#32, 0x94000000#32, 0xaa1403e0#32,
      0x52800021#32, 0x94000000#32, 0xb4010ae0#32, 0xaa1803e1#32, 0xaa1403e2#32, 0xaa0003f6#32, 0x94000000#32, 0x2a1703f8#32, 0x2a1503f7#32, 0xaa1a03f5#32, 0xaa1303fa#32, 0xf94007f3#32, 0x14000017#32, 0xf90023e8#32, 0xf940dbfa#32, 0xa90ad3f5#32,
      0xb5fff1da#32, 0x5280011c#32, 0xf9412be8#32, 0xb100051f#32, 0x54fff621#32, 0x92800015#32, 0xf94143e8#32, 0xf9001ff9#32, 0xb100051f#32, 0x54fff821#32, 0x92800016#32, 0xf940e7f9#32, 0xfd4157e8#32, 0xb5fff9d9#32, 0x5280003b#32, 0xf940f3f4#32,
      0xf9001bf6#32, 0xb5fffaf4#32, 0x52800036#32, 0x3dc2e3e0#32, 0x3dc2e7e1#32, 0x913303e8#32, 0xf9405be9#32, 0x7100031f#32, 0xf90687fa#32, 0x3c8b8100#32, 0x3dc2ebe0#32, 0x3c8c8101#32, 0x3dc2efe1#32, 0x3c8d8100#32, 0x3dc2dbe0#32, 0x3c8e8101#32,
      0x3dc2dfe1#32, 0x3c898100#32, 0x3c8a8101#32, 0xf9401fe8#32, 0xf90667e9#32, 0xf94043e9#32, 0xf90663e8#32, 0xf9066be8#32, 0xf94057e8#32, 0xf90673e9#32, 0xf94027e9#32, 0xf9066fe8#32, 0xf90677e8#32, 0xf94033e8#32, 0xf9067fe9#32, 0xf9067be8#32,
      0xf90683e8#32, 0xf94023e8#32, 0xf9068bfc#32, 0xf906abe8#32, 0xf94013e8#32, 0xf9068ffa#32, 0xf906e3e8#32, 0x294527e8#32, 0xf90693f9#32, 0xf90697fb#32, 0xb90dd3e9#32, 0xf9400be9#32, 0xb90de3e8#32, 0xf9401be8#32, 0xf906fbe9#32, 0xb94057e9#32,
      0xf906f7e8#32, 0xf906ffe8#32, 0xb9401fe8#32, 0xb90e0fe9#32, 0xb940a7e9#32, 0xb90e03e8#32, 0x52800048#32, 0x1a980108#32, 0xf9069bf9#32, 0x6b09011f#32, 0xf9069ff4#32, 0xf906a3f6#32, 0xf906a7f4#32, 0xf906dff5#32, 0xf906e7f5#32, 0xb90dd7f7#32,
      0xf906eff3#32, 0xb90e0bf8#32, 0xfd070be8#32, 0x54000aa1#32, 0xf942ebe2#32, 0x395773e5#32, 0x911343e0#32, 0xf9403fe3#32, 0xf9404fe4#32, 0x913303e1#32, 0x2a1f03e6#32, 0x94000000#32, 0xf9426be8#32, 0xb100091f#32, 0x540085e1#32, 0x90000008#32,
      0x910303fc#32, 0xf9400108#32, 0xf9402ffb#32, 0xf1000d1f#32, 0x54000763#32
    ].flatMap leBytes32,
    relocs := [
      { offset := 0x10, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x1c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x30, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x40, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x4c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x60, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x70, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x7c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x90, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0xa0, kind := .call26, target := .sym "_RNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5clone" false, addend := 0 },
      { offset := 0xa8, kind := .adrpHi21, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125AtomId 0, addend := 0 }, { offset := 0xac, kind := .addLo12, target := .atom lanon_0e93aae8a0e82aa84a1b3de7af9ca450_125AtomId 0, addend := 0 },
      { offset := 0x130, kind := .call26, target := .atom libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0, addend := 0 },
      { offset := 0x184, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x190, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x1c8, kind := .call26, target := .atom libsignal_cli_ratchet_rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId 0, addend := 0 },
      { offset := 0x230, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x23c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x250, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x27c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x288, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x29c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x2b0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 }, { offset := 0x2bc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
      { offset := 0x2d0, kind := .call26, target := .sym "memcpy" false, addend := 0 }, { offset := 0x2f8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
      { offset := 0x304, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }, { offset := 0x318, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x4ac, kind := .call26, target := .atom rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtomId 0, addend := 0 },
      { offset := 0x4bc, kind := .adrpHi21, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }, { offset := 0x4c4, kind := .ldst64Lo12, target := .sym "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER" false, addend := 0 }
    ] }
#derive_code_word_tree decWin0200Atom

set_option maxRecDepth 200000 in
theorem decWin0200Atom_ok : checkSubCodeAtom decryptSignalAtom decWin0200Atom 0x0200 = true := by decide

@[expose] def decWin1930Atom : CodeAtom :=
  { id := { unit := "__ratchet_dec_sub", idx := 0x1930 }, align := 4,
    bytes := [0x52800028#32, 0xf90013e8#32, 0xf9413bf3#32, 0xf94143e8#32, 0xf9001ff9#32, 0xb100051f#32, 0x54ff5901#32,
      0x17fffb07#32, 0x52800028#32, 0xf9000be8#32, 0xf940e7f9#32, 0xfd4157e8#32, 0xb5ff5a79#32, 0x17fffb05#32].flatMap leBytes32, relocs := [] }

set_option maxRecDepth 200000 in
theorem decWin1930Atom_ok : checkSubCodeAtom decryptSignalAtom decWin1930Atom 0x1930 = true := by decide

@[expose] def Words96At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 0x10#64) .full (word128OfBytesLE (bs.drop 0x10) 0) ∗
  ptsToU128 (p + 0x20#64) .full (word128OfBytesLE (bs.drop 0x20) 0) ∗ ptsToU128 (p + 0x30#64) .full (word128OfBytesLE (bs.drop 0x30) 0) ∗
  ptsToU128 (p + 0x40#64) .full (word128OfBytesLE (bs.drop 0x40) 0) ∗ ptsToU128 (p + 0x50#64) .full (word128OfBytesLE (bs.drop 0x50) 0)

theorem ptsTo_eq_words96 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 96) : ptsTo p .full bs = Words96At p bs := by
  dsimp only [Words96At]
  rw [split_ptsTo_word128 p (n := 80) hl, split_ptsTo_word128 (p + 16#64) (n := 64) (by simp [hl]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 48) (by simp [hl]),
      split_ptsTo_word128 (((p + 16#64) + 16#64) + 16#64) (n := 32) (by simp [hl]),
      split_ptsTo_word128 ((((p + 16#64) + 16#64) + 16#64) + 16#64) (n := 16) (by simp [hl]),
      split_ptsTo_word128 (((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 0) (by simp [hl]),
      show ((((((bs.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

@[expose] def Words104At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  Words96At p (bs.take 96) ∗ ptsToU64 (p + 0x60#64) .full (word64OfBytesLE (bs.drop 0x60) 0)

theorem ptsTo_eq_words104 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 104) : ptsTo p .full bs = Words104At p bs := by
  have hbs : bs = bs.take 96 ++ bs.drop 96 := (List.take_append_drop 96 bs).symm
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 96) (bs2 := bs.drop 96) (by simp [hl])
  rw [← hbs, show BitVec.ofNat 64 (bs.take 96).length = 0x60#64 by simp [hl]] at happ
  rw [happ, ptsTo_eq_words96 p (by simp [hl]), split_ptsTo_word64 (p + 0x60#64) (n := 0) (by simp [hl]),
      show (bs.drop 96).drop 8 = [] by simp [hl], AtomSep.ptsTo_nil, sepConj_emp]; rfl

theorem peek_rustVecU8_len (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) -∗ RustVecU8Own block p .full bs) := by
  unfold RustVecU8Own; refine sepExists_elim fun c => sepExists_elim fun b => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 16#64) .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ b); rw [pure_eq_emp hp, emp_sepConj]; sep_perm

theorem unpack_rustVecU8_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) (hne0 : bs.length ≠ 0) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ buf : BitVec 64, ⌜buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsToU64 (p + 8#64) .full buf ∗ ptsTo buf .full bs ∗
        ((ptsToU64 (p + 8#64) .full buf ∗ ptsTo buf .full bs) -∗ RustVecU8Own block p .full bs) := by
  conv_lhs => unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf => pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  have hcap_ne : cap ≠ 0 := by omega
  simp only [hcap_ne, ↓reduceIte]; refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp (show buf.toNat + bs.length ≤ 2 ^ 64 by omega), emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 8#64) .full buf ∗ _)
    (sepConj_mono_right _ (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo buf .full bs ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))))
  have hpack := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := buf) (dq := .full) (cap := cap) (bs := bs) ⟨hp24, hle, hc63, hne, hbnd⟩
  simp only [hcap_ne, ↓reduceIte] at hpack; refine Entails.trans ?_ hpack; sep_perm

theorem unpack_rustVecU8_full (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) (hne0 : bs.length ≠ 0) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ buf : BitVec 64, ⌜buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs ∗
        ((ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs) -∗
          RustVecU8Own block p .full bs) := by
  conv_lhs => unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf => pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  have hcap_ne : cap ≠ 0 := by omega
  simp only [hcap_ne, ↓reduceIte]; refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp (show buf.toNat + bs.length ≤ 2 ^ 64 by omega), emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 8#64) .full buf ∗ _)
    (sepConj_mono_right _ (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ _)
      (sepConj_mono_right _ (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo buf .full bs ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))))))
  have hpack := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := buf) (dq := .full) (cap := cap) (bs := bs) ⟨hp24, hle, hc63, hne, hbnd⟩
  simp only [hcap_ne, ↓reduceIte] at hpack; refine Entails.trans ?_ hpack; sep_perm

theorem peek_vecProtoChain_len (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (chs : List ProtoChainData) :
    VecProtoChainOwn block p .full chs ⊢
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗ (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) -∗ VecProtoChainOwn block p .full chs) := by
  unfold VecProtoChainOwn; refine sepExists_elim fun c => sepExists_elim fun b => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 (p + 16#64) .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ b); rw [pure_eq_emp hp, emp_sepConj]; sep_perm

theorem protoChain_peek_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (ch : ProtoChainData) :
    ProtoChainOwn block p .full ch ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ (ptsToU64 p .full (BitVec.ofNat 64 cap) -∗ ProtoChainOwn block p .full ch) := by
  dsimp only [ProtoChainOwn]; refine pure_sepConj_elim_left fun hp104 => ?_
  let Tail3 := RustVecU8Own block (p + 24#64) .full ch.senderRatchetKeyPrivate ∗
    Protocol.DefsLayout.VecProtoMessageKeyOwn block (p + 48#64) .full ch.messageKeys ∗ Protocol.DefsLayout.OptProtoChainKeyOwn block (p + 72#64) .full ch.chainKey
  change RustVecU8Own block p .full ch.senderRatchetKey ∗ Tail3 ⊢ _; dsimp only [RustVecU8Own]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_; rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun buf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp24 => Entails.trans ?_ (sepExists_intro _ cap); rw [pure_eq_emp hp24.2.2.1, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
  rw [pure_eq_emp hp104, emp_sepConj]; change _ ⊢ RustVecU8Own block p .full ch.senderRatchetKey ∗ Tail3; dsimp only [RustVecU8Own]
  rw [AtomSep.sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ cap); rw [AtomSep.sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [sepConj_assoc, pure_eq_emp hp24, emp_sepConj]; sep_perm

@[expose] def ppkIdTag (optId : Option (BitVec 32)) : BitVec 32 :=
  match optId with | none => 0#32 | some _ => 1#32

@[expose] def ppkIdVal (optId : Option (BitVec 32)) (padId : List (BitVec 8)) : BitVec 32 :=
  match optId with | none => word32OfBytesLE padId 0 | some id => id

theorem ppkIdField_pack (r : BitVec 64) (optId : Option (BitVec 32)) (padId : List (BitVec 8))
    (h4 : padId.length = 4) :
    (ptsToU32 r .full (ppkIdTag optId) ∗ ptsToU32 (r + 4#64) .full (ppkIdVal optId padId)) ⊢
    (match optId with
     | none => ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 r .full 0#32 ∗ ptsTo (r + 4#64) .full padId
     | some id => ptsToU32 r .full 1#32 ∗ ptsToU32 (r + 4#64) .full id) := by
  cases optId with
  | none =>
    refine Entails.trans ?_ (sepExists_intro _ padId); rw [pure_eq_emp h4, emp_sepConj]
    dsimp only [ppkIdTag, ppkIdVal, ptsToU32]; rw [leBytes32_word32_exact h4]; exact Entails.rfl
  | some id => exact Entails.rfl

/-! ## 4. `receiver_chains` Slice-Clone Loop & `SessionStructure::clone` Stage 1a (`0x0200..0x0308`) -/

theorem dec_clone_receiver_loop {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (rb0 : MachineRegs) (spF dstBase : BitVec 64) (rem : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem) (hsret_bnd : (spF + 0x610#64).toNat + 104 ≤ 2 ^ 64) :
    ∀ (chs : List ProtoChainData) (doneBytes totBytes pa sa : Nat) (srcCur : BitVec 64) (rb : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp),
      1 ≤ chs.length → doneBytes + 104 * chs.length = totBytes → totBytes < 2 ^ 63 →
      dstBase.toNat + totBytes ≤ 2 ^ 64 → (∀ ch ∈ chs, ProtoChainCloneBounded ch) →
      amortizedChainSliceClonePhys chs ≤ pa → amortizedChainSliceCloneSlots chs ≤ sa →
      rb.sp = spF → rb.x20 = BitVec.ofNat 64 totBytes → rb.x19 = BitVec.ofNat 64 doneBytes →
      rb.x21 = BitVec.ofNat 64 chs.length → rb.x28 = dstBase → rb.x1 = srcCur → SimdV10To15Eq rb0 rb →
      (∀ rb' : MachineRegs, rb'.sp = spF → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 → rb'.x28 = dstBase → SimdV10To15Eq rb0 rb' →
        Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x408#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x610#64) 104 ∗
            ProtoChainSliceOwn m.Block (dstBase + BitVec.ofNat 64 doneBytes) .full chs ∗ ProtoChainSliceOwn m.Block srcCur .full chs ∗
            PoolHeap (pa - amortizedChainSliceClonePhys chs) (sa - amortizedChainSliceCloneSlots chs) ∗ Frame) post) →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x3b0#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x610#64) 104 ∗
          ptsToUninit (dstBase + BitVec.ofNat 64 doneBytes) (104 * chs.length) ∗ ProtoChainSliceOwn m.Block srcCur .full chs ∗ PoolHeap pa sa ∗ Frame) post := by
  intro chs; induction chs with
  | nil => intro _ _ _ _ _ _ _ _ h1; simp at h1
  | cons ch rest ih =>
    intro doneBytes totBytes pa sa srcCur rb Frame post _ htot htot63 hdst_bnd hbnd_all hpa hsa hsp hx20 hx19 hx21 hx28 hx1 hsimd hk
    dsimp only [ProtoChainSliceOwn, amortizedChainSliceClonePhys, amortizedChainSliceCloneSlots] at hpa hsa ⊢
    have hch_bnd : ProtoChainCloneBounded ch := hbnd_all ch List.mem_cons_self
    have hrest_bnd : ∀ c ∈ rest, ProtoChainCloneBounded c := fun c hc => hbnd_all c (List.mem_cons_of_mem _ hc)
    have hne_tot : BitVec.ofNat 64 totBytes ≠ BitVec.ofNat 64 doneBytes := by
      intro heq; have := congrArg BitVec.toNat heq; rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at this; simp at htot; omega
    have hdst_split : ptsToUninit (dstBase + BitVec.ofNat 64 doneBytes) (104 * (ch :: rest).length) =
        (ptsToUninit (dstBase + BitVec.ofNat 64 doneBytes) 104 ∗ ptsToUninit (dstBase + BitVec.ofNat 64 (doneBytes + 104)) (104 * rest.length)) := by
      have hm : 104 * (ch :: rest).length = 104 + 104 * rest.length := by simp [Nat.mul_add]; omega
      rw [hm, AtomSep.ptsToUninit_add (by simp at htot; omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hdst_split]
    refine reaches_with_decSub decWin0200Atom 0x0200 0x1b0 hpl hctx decWin0200Atom_ok rfl fun hsub hven => ?_
    have _ := hsub; have _ := hven decWin0200Atom.id 0x1c8; have _ := hsp_al; have _ := hstk
    have hr : rb = { rb with sp := spF, x20 := BitVec.ofNat 64 totBytes, x19 := BitVec.ofNat 64 doneBytes, x21 := BitVec.ofNat 64 (ch :: rest).length, x28 := dstBase, x1 := srcCur } := by
      cases rb; dsimp only at hsp hx20 hx19 hx21 hx28 hx1 ⊢; rw [hsp, hx20, hx19, hx21, hx28, hx1]
    rw [hr]; sym_steps 1; sym_branch hbr_eq
    · exfalso; simp only [beq_iff_eq] at hbr_eq; exact hne_tot hbr_eq
    · sym_steps 4; sym_call (liftDecAtomOk decWin0200Atom 0x0200 (hpool.chain_clone_ok m.Block (spF + 0x610#64) srcCur .full ch pa sa))
      have hcs_call := ‹CalleeSavedPreserved _ _›; have hsimd1 := simdV10To15Eq_step hsimd hcs_call
      have hdst104 : (dstBase + BitVec.ofNat 64 doneBytes).toNat + 104 ≤ 2 ^ 64 := by
        simp at htot; rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      sep_rw [reloc_protoChain m.Block .full ch (spF + 0x610#64) (dstBase + BitVec.ofNat 64 doneBytes) hdst104]; sym_open_inv as ⟨raw104, hraw104⟩
      rw [ptsTo_eq_words104 (spF + 0x610#64) hraw104]; dsimp only [Words104At, Words96At]; simp only [List.drop_take]
      generalize houtE : dstBase + BitVec.ofNat 64 doneBytes = dstElem at hdst104 ⊢
      sym_steps 14; subst houtE
      repeat rw [← ptsToU128_pair_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hpack_dst : (Words104At (dstBase + BitVec.ofNat 64 doneBytes) raw104 ∗ (ptsTo (dstBase + BitVec.ofNat 64 doneBytes) .full raw104 -∗ ProtoChainOwn m.Block (dstBase + BitVec.ofNat 64 doneBytes) .full ch)) ⊢ ProtoChainOwn m.Block (dstBase + BitVec.ofNat 64 doneBytes) .full ch := by
        rw [← ptsTo_eq_words104 (dstBase + BitVec.ofNat 64 doneBytes) hraw104]; exact sepImp_mp_swap _ _
      have hforget_sret : Words104At (spF + 0x610#64) raw104 = ptsTo (spF + 0x610#64) .full raw104 :=
        (ptsTo_eq_words104 (spF + 0x610#64) hraw104).symm
      sym_branch hbr_more
      · exit_dec_sub pl ctx 0x3b0#64; cases rest with
        | nil => exfalso; simp only [List.length_nil] at hbr_more; nomatch hbr_more
        | cons ch' rest' =>
          have hrem_eq : BitVec.ofNat 64 ((ch' :: rest').length + 1) - 1#64 = BitVec.ofNat 64 (ch' :: rest').length :=
            RatchetDrop1.ofNat64_sub_one (by omega) (by simp only [List.length_cons] at htot ⊢; omega)
          have h19_eq : BitVec.ofNat 64 doneBytes + 104#64 = BitVec.ofNat 64 (doneBytes + 104) :=
            (BitVec.ofNat_add doneBytes 104).symm
          refine reaches_forget_ptsTo (spF + 0x610#64) 104
            (by dsimp only [Words104At, Words96At] at hforget_sret; simp only [List.drop_take] at hforget_sret; rw [← hforget_sret]; sep_frame; exact Entails.rfl)
            hraw104 (reaches_apply_sub hpack_dst (by dsimp only [Words104At, Words96At]; simp only [List.drop_take, BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_)
          sym_bind_regs rbNext
          refine Reaches.mono_pre (by sep_perm)
            (ih (doneBytes + 104) totBytes (pa - amortizedProtoChainClonePhys ch) (sa - amortizedProtoChainCloneSlots ch)
              (srcCur + 104#64) rbNext (ProtoChainOwn m.Block (dstBase + BitVec.ofNat 64 doneBytes) .full ch ∗ ProtoChainOwn m.Block srcCur .full ch ∗ Frame) post
              (by simp) (by simp only [List.length_cons] at htot ⊢; omega) htot63 hdst_bnd hrest_bnd (by omega) (by omega)
              rfl rfl h19_eq hrem_eq rfl rfl
              (simdV10To15Eq_upd hsimd1) (fun rbFin hspF hx24F hx25F hx26F hx28F hsimdF => ?_))
          have hd_eq : dstBase + BitVec.ofNat 64 (doneBytes + 104) = dstBase + BitVec.ofNat 64 doneBytes + 104#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have hp_sub := Nat.sub_sub pa (amortizedProtoChainClonePhys ch) (amortizedChainSliceClonePhys (ch' :: rest'))
          have hs_sub := Nat.sub_sub sa (amortizedProtoChainCloneSlots ch) (amortizedChainSliceCloneSlots (ch' :: rest'))
          refine Reaches.mono_pre ?_ (hk rbFin hspF hx24F hx25F hx26F hx28F hsimdF)
          dsimp only [ProtoChainSliceOwn, amortizedChainSliceClonePhys, amortizedChainSliceCloneSlots] at hp_sub hs_sub ⊢
          rw [hd_eq, hp_sub, hs_sub]; sep_perm
      · exit_dec_sub pl ctx 0x408#64; cases rest with
        | cons ch' rest' =>
          exfalso
          have hsub_ne : BitVec.ofNat 64 ((ch' :: rest').length + 1) - 1#64 ≠ 0#64 := by
            rw [RatchetDrop1.ofNat64_sub_one (by omega) (by simp only [List.length_cons] at htot ⊢; omega)]
            intro hz; have h := congrArg BitVec.toNat hz
            rw [ofNat64_toNat (by simp only [List.length_cons] at htot ⊢; omega)] at h
            simp only [List.length_cons, BitVec.toNat_ofNat, Nat.zero_mod] at h; omega
          exact hsub_ne (by simpa using hbr_more)
        | nil =>
          simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero, emp_sepConj]
          refine reaches_forget_ptsTo (spF + 0x610#64) 104
            (by dsimp only [Words104At, Words96At] at hforget_sret; simp only [List.drop_take] at hforget_sret; rw [← hforget_sret]; sep_frame; exact Entails.rfl)
            hraw104 (reaches_apply_sub hpack_dst (by dsimp only [Words104At, Words96At]; simp only [List.drop_take, BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_)
          sym_bind_regs rbFin
          exact Reaches.mono_pre (by dsimp only [ProtoChainSliceOwn, amortizedChainSliceClonePhys, amortizedChainSliceCloneSlots]; simp only [Nat.add_zero, sepConj_emp]; sep_perm)
            (hk rbFin rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd1))

@[expose] def stage1aPhys (sd : ProtoSessionData) : Nat :=
  vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic + vecU8ClonePhysCost sd.rootKey

@[expose] def stage1aSlots (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic + vecU8CloneSlotsCost sd.rootKey

@[expose] def stage1Phys (sd : ProtoSessionData) : Nat :=
  stage1aPhys sd + amortizedOptChainClonePhys sd.senderChain + amortizedVecChainClonePhys sd.receiverChains

@[expose] def stage1Slots (sd : ProtoSessionData) : Nat :=
  stage1aSlots sd + amortizedOptChainCloneSlots sd.senderChain + amortizedVecChainCloneSlots sd.receiverChains

set_option maxHeartbeats 400000 in
theorem dec_clone_stage1a {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF : BitVec 64) (rem pa sa : Nat) (sd : ProtoSessionData)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem) (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage1aPhys sd ≤ pa) (hsa : stage1aSlots sd ≤ sa)
    (hsp : rb.sp = spF) (hx23 : rb.x23 = spF + 0x610#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ (rb3 : MachineRegs) (o1 o2 o3 : BitVec 64),
      rb3.sp = spF → rb3.x23 = spF + 0x610#64 → rb3.x24 = sd.sessionVersion.zeroExtend 64 →
      rb3.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length → rb3.x20 = o1 →
      rb3.x21 = BitVec.ofNat 64 sd.remoteIdentityPublic.length → rb3.x22 = o2 →
      rb3.x26 = BitVec.ofNat 64 sd.rootKey.length → SimdV10To15Eq rb0 rb3 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x308#64)
        (ctx ∗ regsOwn rb3 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x48#64) .full o3 ∗
          ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
          ClonedVecParts m.Block o3 sd.rootKey ∗
          RustVecU8Own m.Block (spF + 0x158#64) .full sd.localIdentityPublic ∗
          RustVecU8Own m.Block (spF + 0x170#64) .full sd.remoteIdentityPublic ∗
          RustVecU8Own m.Block (spF + 0x188#64) .full sd.rootKey ∗
          ptsToU32 (spF + 0x2a0#64) .full sd.sessionVersion ∗
          PoolHeap (pa - stage1aPhys sd) (sa - stage1aSlots sd) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x200#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x48#64) 8 ∗
        RustVecU8Own m.Block (spF + 0x158#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (spF + 0x170#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (spF + 0x188#64) .full sd.rootKey ∗
        ptsToU32 (spF + 0x2a0#64) .full sd.sessionVersion ∗ PoolHeap pa sa ∗ Frame) post := by
  rcases hcl_bnd with ⟨hm1, hm2, hm3, _⟩; dsimp only [stage1aPhys, stage1aSlots] at hpa hsa
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa1 := pa - vecU8ClonePhysCost sd.localIdentityPublic; let sa1 := sa - vecU8CloneSlotsCost sd.localIdentityPublic
  let pa2 := pa1 - vecU8ClonePhysCost sd.remoteIdentityPublic; let sa2 := sa1 - vecU8CloneSlotsCost sd.remoteIdentityPublic
  have hstep3 : ∀ (rb2 : MachineRegs) (o1 o2 : BitVec 64),
      rb2.sp = spF → rb2.x23 = spF + 0x610#64 → rb2.x24 = sd.sessionVersion.zeroExtend 64 →
      rb2.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length → rb2.x20 = o1 →
      rb2.x21 = BitVec.ofNat 64 sd.remoteIdentityPublic.length → rb2.x22 = o2 →
      rb2.x26 = BitVec.ofNat 64 sd.rootKey.length → SimdV10To15Eq rb0 rb2 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + if sd.rootKey.length = 0 then 0x300#64 else 0x26c#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x48#64) 8 ∗
          ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
          RustVecU8Own m.Block (spF + 0x158#64) .full sd.localIdentityPublic ∗
          RustVecU8Own m.Block (spF + 0x170#64) .full sd.remoteIdentityPublic ∗
          RustVecU8Own m.Block (spF + 0x188#64) .full sd.rootKey ∗
          ptsToU32 (spF + 0x2a0#64) .full sd.sessionVersion ∗ PoolHeap pa2 sa2 ∗ Frame) post := by
    intro rb2 o1 o2 s_sp s_23 s_24 s_25 s_20 s_21 s_22 s_26 hs2
    have hr2 : rb2 = { rb2 with sp := spF, x23 := spF + 0x610#64, x24 := sd.sessionVersion.zeroExtend 64, x25 := BitVec.ofNat 64 sd.localIdentityPublic.length, x20 := o1, x21 := BitVec.ofNat 64 sd.remoteIdentityPublic.length, x22 := o2, x26 := BitVec.ofNat 64 sd.rootKey.length } := by
      cases rb2; dsimp only at s_sp s_23 s_24 s_25 s_20 s_21 s_22 s_26 ⊢; rw [s_sp, s_23, s_24, s_25, s_20, s_21, s_22, s_26]
    have hp_end : pa2 - vecU8ClonePhysCost sd.rootKey = pa - stage1aPhys sd := by dsimp only [pa2, pa1, stage1aPhys]; omega
    have hs_end : sa2 - vecU8CloneSlotsCost sd.rootKey = sa - stage1aSlots sd := by dsimp only [sa2, sa1, stage1aSlots]; omega
    by_cases h30 : sd.rootKey.length = 0
    · have hnil := List.eq_nil_of_length_eq_zero h30; rw [ite_true_of h30]
      refine reaches_with_decSub decWin0200Atom 0x0200 0x100 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
      have _ := hsub; rw [hr2]; sym_steps 2; exit_dec_sub pl ctx 0x308#64; sym_bind_regs rb3
      have hp3 : pa2 = pa - stage1aPhys sd := by rw [← hp_end]; simp [vecU8ClonePhysCost, h30]
      have hs3_eq : sa2 = sa - stage1aSlots sd := by rw [← hs_end]; simp [vecU8CloneSlotsCost, h30]
      have hc3 : emp ⊢ ClonedVecParts m.Block 1#64 sd.rootKey := hnil ▸ clonedVecParts_empty m.Block
      exact Reaches.mono_pre (by rw [hp3, hs3_eq, ← emp_sepConj (PoolHeap _ _)]; sep_rw [hc3]; sep_perm)
        (hk rb3 o1 o2 1#64 rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs2))
    · rw [ite_false_of h30]; sep_rw [unpack_rustVecU8_nonempty m.Block (spF + 0x188#64) sd.rootKey h30]
      sym_open_inv as ⟨b3, hbnd_3⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_decSub decWin0200Atom 0x0200 0x06c hpl hctx decWin0200Atom_ok rfl fun hsub hven => ?_
      have _ := hsub; have _ := hven decWin0200Atom.id 0x70; have _ := hven decWin0200Atom.id 0x7c; have _ := hven decWin0200Atom.id 0x90; have _ := hsp_al; have _ := hstk
      rw [hr2]; sym_steps 1; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
      have hs2a := simdV10To15Eq_step hs2 ‹CalleeSavedPreserved _ _›; sym_steps 2
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa2) (sa := sa2) (by omega) hm3
        (by dsimp only [pa2, pa1, vecU8ClonePhysCost] at hpa ⊢; simp only [h30, ↓reduceIte] at hpa ⊢; omega)
        (by dsimp only [sa2, sa1, vecU8CloneSlotsCost] at hsa ⊢; simp only [h30, ↓reduceIte] at hsa ⊢; omega)
      sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa2 sa2))
      have hcs_a := ‹CalleeSavedPreserved _ _›; have hs2b := simdV10To15Eq_step hs2a hcs_a; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let o3 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := o3) (n := sd.rootKey.length) (by sep_frame; exact Entails.rfl) fun ho3Ne _ ho3Bnd => ?_
        sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm3 ho3Bnd hbnd_3
        sym_call (liftDecSymOk decWin0200Atom 0x0200 (memcpy_in_rd .full sd.rootKey hpl hctx))
        have hs2c := simdV10To15Eq_step hs2b ‹CalleeSavedPreserved _ _›
        sym_steps 1; exit_dec_sub pl ctx 0x308#64; sym_bind_regs rb3
        have hp3 : pa2 - mallocPhysCost sd.rootKey.length = pa - stage1aPhys sd := by rw [← hp_end]; simp [vecU8ClonePhysCost, h30]
        have hs3_eq : sa2 - mallocSlotsCost sd.rootKey.length = sa - stage1aSlots sd := by rw [← hs_end]; simp [vecU8CloneSlotsCost, h30]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 400#64) .full b3 ∗ ptsTo b3 .full sd.rootKey) (RustVecU8Own m.Block (spF + 392#64) .full sd.rootKey)]
        sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := o3) h30 (by omega) ho3Ne ho3Bnd]
        exact Reaches.mono_pre (by rw [hp3, hs3_eq]; sep_cancel)
          (hk rb3 o1 o2 o3 rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs2c))
  have hstep2 : ∀ (rb1 : MachineRegs) (o1 : BitVec 64),
      rb1.sp = spF → rb1.x23 = spF + 0x610#64 → rb1.x24 = sd.sessionVersion.zeroExtend 64 →
      rb1.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length → rb1.x20 = o1 →
      rb1.x21 = BitVec.ofNat 64 sd.remoteIdentityPublic.length → SimdV10To15Eq rb0 rb1 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + if sd.remoteIdentityPublic.length = 0 then 0x2f4#64 else 0x23c#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x48#64) 8 ∗ ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
          RustVecU8Own m.Block (spF + 0x158#64) .full sd.localIdentityPublic ∗
          RustVecU8Own m.Block (spF + 0x170#64) .full sd.remoteIdentityPublic ∗
          RustVecU8Own m.Block (spF + 0x188#64) .full sd.rootKey ∗
          ptsToU32 (spF + 0x2a0#64) .full sd.sessionVersion ∗ PoolHeap pa1 sa1 ∗ Frame) post := by
    intro rb1 o1 s_sp s_23 s_24 s_25 s_20 s_21 hs1
    have hr1 : rb1 = { rb1 with sp := spF, x23 := spF + 0x610#64, x24 := sd.sessionVersion.zeroExtend 64, x25 := BitVec.ofNat 64 sd.localIdentityPublic.length, x20 := o1, x21 := BitVec.ofNat 64 sd.remoteIdentityPublic.length } := by
      cases rb1; dsimp only at s_sp s_23 s_24 s_25 s_20 s_21 ⊢; rw [s_sp, s_23, s_24, s_25, s_20, s_21]
    sep_rw [peek_rustVecU8_len m.Block (spF + 0x188#64) sd.rootKey]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    by_cases h20 : sd.remoteIdentityPublic.length = 0
    · have hnil := List.eq_nil_of_length_eq_zero h20; rw [ite_true_of h20]
      refine reaches_with_decSub decWin0200Atom 0x0200 0x0f4 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
      have _ := hsub; rw [hr1]; sym_steps 2
      have hp2 : pa2 = pa1 := by simp [pa2, vecU8ClonePhysCost, h20]
      have hs2_eq : sa2 = sa1 := by simp [sa2, vecU8CloneSlotsCost, h20]
      have hc2 : emp ⊢ ClonedVecParts m.Block 1#64 sd.remoteIdentityPublic := hnil ▸ clonedVecParts_empty m.Block
      sym_branch hbr3
      · exit_dec_sub pl ctx 0x26c#64; sym_bind_regs rb2
        have h3_nz : sd.rootKey.length ≠ 0 := by intro hz; simp [hz] at hbr3
        rw [show (0x26c#64 : BitVec 64) = if sd.rootKey.length = 0 then 0x300#64 else 0x26c#64 by simp [h3_nz]]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 408#64) .full (BitVec.ofNat 64 sd.rootKey.length)) (RustVecU8Own m.Block (spF + 392#64) .full sd.rootKey)]
        exact Reaches.mono_pre (by rw [← hp2, ← hs2_eq, ← emp_sepConj (PoolHeap pa2 sa2)]; sep_rw [hc2]; sep_cancel)
          (hstep3 rb2 o1 1#64 rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs1))
      · exit_dec_sub pl ctx 0x300#64; sym_bind_regs rb2
        have h3_z := (ofNat64_eq_zero_iff (n := sd.rootKey.length) (by omega)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hbr3))
        rw [show (0x300#64 : BitVec 64) = if sd.rootKey.length = 0 then 0x300#64 else 0x26c#64 by simp [h3_z]]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 408#64) .full (BitVec.ofNat 64 sd.rootKey.length)) (RustVecU8Own m.Block (spF + 392#64) .full sd.rootKey)]
        exact Reaches.mono_pre (by rw [← hp2, ← hs2_eq, ← emp_sepConj (PoolHeap pa2 sa2)]; sep_rw [hc2]; sep_cancel)
          (hstep3 rb2 o1 1#64 rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs1))
    · rw [ite_false_of h20]; sep_rw [unpack_rustVecU8_nonempty m.Block (spF + 0x170#64) sd.remoteIdentityPublic h20]
      sym_open_inv as ⟨b2, hbnd_2⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_decSub decWin0200Atom 0x0200 0x03c hpl hctx decWin0200Atom_ok rfl fun hsub hven => ?_
      have _ := hsub; have _ := hven decWin0200Atom.id 0x40; have _ := hven decWin0200Atom.id 0x4c; have _ := hven decWin0200Atom.id 0x60; have _ := hsp_al; have _ := hstk
      rw [hr1]; sym_steps 1; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
      have hs1a := simdV10To15Eq_step hs1 ‹CalleeSavedPreserved _ _›; sym_steps 2
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hm2
        (by dsimp only [pa1, vecU8ClonePhysCost] at hpa ⊢; simp only [h20, ↓reduceIte] at hpa ⊢; omega)
        (by dsimp only [sa1, vecU8CloneSlotsCost] at hsa ⊢; simp only [h20, ↓reduceIte] at hsa ⊢; omega)
      sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa1 sa1))
      have hs1b := simdV10To15Eq_step hs1a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let o2 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := o2) (n := sd.remoteIdentityPublic.length) (by sep_frame; exact Entails.rfl) fun ho2Ne _ ho2Bnd => ?_
        sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm2 ho2Bnd hbnd_2
        sym_call (liftDecSymOk decWin0200Atom 0x0200 (memcpy_in_rd .full sd.remoteIdentityPublic hpl hctx))
        have hs1c := simdV10To15Eq_step hs1b ‹CalleeSavedPreserved _ _›; sym_steps 1
        have hp2 : pa2 = pa1 - mallocPhysCost sd.remoteIdentityPublic.length := by simp [pa2, vecU8ClonePhysCost, h20]
        have hs2_eq : sa2 = sa1 - mallocSlotsCost sd.remoteIdentityPublic.length := by simp [sa2, vecU8CloneSlotsCost, h20]
        have hc2 := clonedVecParts_nonempty (block := m.Block) (outBuf := o2) h20 (by omega) ho2Ne ho2Bnd
        sym_branch hbr3
        · exit_dec_sub pl ctx 0x300#64; sym_bind_regs rb2
          have h3_z := (ofNat64_eq_zero_iff (n := sd.rootKey.length) (by omega)).mp hbr3
          rw [show (0x300#64 : BitVec 64) = if sd.rootKey.length = 0 then 0x300#64 else 0x26c#64 by simp [h3_z]]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 408#64) .full (BitVec.ofNat 64 sd.rootKey.length)) (RustVecU8Own m.Block (spF + 392#64) .full sd.rootKey)]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 376#64) .full b2 ∗ ptsTo b2 .full sd.remoteIdentityPublic) (RustVecU8Own m.Block (spF + 368#64) .full sd.remoteIdentityPublic)]
          sep_rw [hc2]; exact Reaches.mono_pre (by rw [hp2, hs2_eq]; sep_cancel)
            (hstep3 rb2 o1 o2 rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs1c))
        · exit_dec_sub pl ctx 0x26c#64; sym_bind_regs rb2
          have h3_nz : sd.rootKey.length ≠ 0 := by intro hz; simp [hz] at hbr3
          rw [show (0x26c#64 : BitVec 64) = if sd.rootKey.length = 0 then 0x300#64 else 0x26c#64 by simp [h3_nz]]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 408#64) .full (BitVec.ofNat 64 sd.rootKey.length)) (RustVecU8Own m.Block (spF + 392#64) .full sd.rootKey)]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 376#64) .full b2 ∗ ptsTo b2 .full sd.remoteIdentityPublic) (RustVecU8Own m.Block (spF + 368#64) .full sd.remoteIdentityPublic)]
          sep_rw [hc2]; exact Reaches.mono_pre (by rw [hp2, hs2_eq]; sep_cancel)
            (hstep3 rb2 o1 o2 rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs1c))
  sep_rw [peek_rustVecU8_len m.Block (spF + 0x170#64) sd.remoteIdentityPublic]
  have hr0 : rb = { rb with sp := spF, x23 := spF + 0x610#64 } := by cases rb; dsimp only at hsp hx23 ⊢; rw [hsp, hx23]
  by_cases h10 : sd.localIdentityPublic.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero h10
    sep_rw [peek_rustVecU8_len m.Block (spF + 0x158#64) sd.localIdentityPublic]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_decSub decWin0200Atom 0x0200 0x000 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr0]; sym_steps 2; sym_branch hbr1
    · sym_steps 2
      have hp1 : pa1 = pa := by simp [pa1, vecU8ClonePhysCost, h10]
      have hs1_eq : sa1 = sa := by simp [sa1, vecU8CloneSlotsCost, h10]
      have hc1 : emp ⊢ ClonedVecParts m.Block 1#64 sd.localIdentityPublic := hnil ▸ clonedVecParts_empty m.Block
      sym_branch hbr2
      · exit_dec_sub pl ctx 0x23c#64; sym_bind_regs rb1
        have h2_nz : sd.remoteIdentityPublic.length ≠ 0 := by intro hz; simp [hz] at hbr2
        rw [show (0x23c#64 : BitVec 64) = if sd.remoteIdentityPublic.length = 0 then 0x2f4#64 else 0x23c#64 by simp [h2_nz]]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 360#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length)) (RustVecU8Own m.Block (spF + 344#64) .full sd.localIdentityPublic)]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 384#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) (RustVecU8Own m.Block (spF + 368#64) .full sd.remoteIdentityPublic)]
        exact Reaches.mono_pre (by rw [← hp1, ← hs1_eq, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hc1]; sep_cancel)
          (hstep2 rb1 1#64 rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
      · exit_dec_sub pl ctx 0x2f4#64; sym_bind_regs rb1
        have h2_z := (ofNat64_eq_zero_iff (n := sd.remoteIdentityPublic.length) (by omega)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hbr2))
        rw [show (0x2f4#64 : BitVec 64) = if sd.remoteIdentityPublic.length = 0 then 0x2f4#64 else 0x23c#64 by simp [h2_z]]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 360#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length)) (RustVecU8Own m.Block (spF + 344#64) .full sd.localIdentityPublic)]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 384#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) (RustVecU8Own m.Block (spF + 368#64) .full sd.remoteIdentityPublic)]
        exact Reaches.mono_pre (by rw [← hp1, ← hs1_eq, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hc1]; sep_cancel)
          (hstep2 rb1 1#64 rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
    · exfalso; simp [h10] at hbr1
  · sep_rw [unpack_rustVecU8_full m.Block (spF + 0x158#64) sd.localIdentityPublic h10]
    sym_open_inv as ⟨b1, hbnd_1⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_decSub decWin0200Atom 0x0200 0x000 hpl hctx decWin0200Atom_ok rfl fun hsub hven => ?_
    have _ := hsub; have _ := hven decWin0200Atom.id 0x10; have _ := hven decWin0200Atom.id 0x1c; have _ := hven decWin0200Atom.id 0x30; have _ := hsp_al; have _ := hstk
    rw [hr0]; sym_steps 2; sym_branch hbr1
    · exfalso; exact h10 ((ofNat64_eq_zero_iff (n := sd.localIdentityPublic.length) (by omega)).mp hbr1)
    · sym_steps 1; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
      have hs0a := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›; sym_steps 2
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) hm1
        (by dsimp only [vecU8ClonePhysCost] at hpa; simp only [h10, ↓reduceIte] at hpa; omega)
        (by dsimp only [vecU8CloneSlotsCost] at hsa; simp only [h10, ↓reduceIte] at hsa; omega)
      sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa sa))
      have hs0b := simdV10To15Eq_step hs0a ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let o1 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := o1) (n := sd.localIdentityPublic.length) (by sep_frame; exact Entails.rfl) fun ho1Ne _ ho1Bnd => ?_
        sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm1 ho1Bnd hbnd_1
        sym_call (liftDecSymOk decWin0200Atom 0x0200 (memcpy_in_rd .full sd.localIdentityPublic hpl hctx))
        have hs0c := simdV10To15Eq_step hs0b ‹CalleeSavedPreserved _ _›; sym_steps 1
        have hp1 : pa1 = pa - mallocPhysCost sd.localIdentityPublic.length := by simp [pa1, vecU8ClonePhysCost, h10]
        have hs1_eq : sa1 = sa - mallocSlotsCost sd.localIdentityPublic.length := by simp [sa1, vecU8CloneSlotsCost, h10]
        have hc1 := clonedVecParts_nonempty (block := m.Block) (outBuf := o1) h10 (by omega) ho1Ne ho1Bnd
        sym_branch hbr2
        · exit_dec_sub pl ctx 0x2f4#64; sym_bind_regs rb1
          have h2_z := (ofNat64_eq_zero_iff (n := sd.remoteIdentityPublic.length) (by omega)).mp hbr2
          rw [show (0x2f4#64 : BitVec 64) = if sd.remoteIdentityPublic.length = 0 then 0x2f4#64 else 0x23c#64 by simp [h2_z]]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 384#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) (RustVecU8Own m.Block (spF + 368#64) .full sd.remoteIdentityPublic)]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 352#64) .full b1 ∗ ptsToU64 (spF + 360#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗ ptsTo b1 .full sd.localIdentityPublic) (RustVecU8Own m.Block (spF + 344#64) .full sd.localIdentityPublic)]
          sep_rw [hc1]; exact Reaches.mono_pre (by rw [hp1, hs1_eq]; sep_cancel)
            (hstep2 rb1 o1 rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs0c))
        · exit_dec_sub pl ctx 0x23c#64; sym_bind_regs rb1
          have h2_nz : sd.remoteIdentityPublic.length ≠ 0 := by intro hz; simp [hz] at hbr2
          rw [show (0x23c#64 : BitVec 64) = if sd.remoteIdentityPublic.length = 0 then 0x2f4#64 else 0x23c#64 by simp [h2_nz]]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 384#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) (RustVecU8Own m.Block (spF + 368#64) .full sd.remoteIdentityPublic)]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 352#64) .full b1 ∗ ptsToU64 (spF + 360#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗ ptsTo b1 .full sd.localIdentityPublic) (RustVecU8Own m.Block (spF + 344#64) .full sd.localIdentityPublic)]
          sep_rw [hc1]; exact Reaches.mono_pre (by rw [hp1, hs1_eq]; sep_cancel)
            (hstep2 rb1 o1 rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs0c))

end LibsignalBinary.Proofs.Cli.RatchetDecrypt1
