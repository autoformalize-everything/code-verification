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
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresSpecs
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import LibsignalBinary.Proofs.Cli.StoresIdentity1
import LibsignalBinary.Proofs.Cli.StoresIdentity3
import GeneratedLean.CliAtoms

/-!
# `IdentityFiles::save_identity::{closure#0}` (`Cli.StoresIdentity4`)

Proves the `0-sorry` `{closure#0}` poll contract `poll_save_identity_ok` (`135i`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresIdentity4

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved SepProp SepPersistent Entails Reaches ReachesAt
  regsOwn StackBelow emp_sepConj fdCredit fsEntries ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_append
  ptsToUninit_zero sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.Pure (readSlice writeSlice readSlice_length writeSlice_length readSlice_append_left readSlice_append_right)
open CryptoGames.LibsignalSession (IdentityKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word SignalProtocolErrorAnyOwn ResultNeg2Own
  ResultNeg2AnyErrOwn RustVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS mallocPhysCost_le_io_step mallocSlotsCost_le_io_step)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo reaches_forget_vec_data ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (saveIdentityPollAtom evalPeerIdentity PollReadyBoolResultOwn BoxedFuture32Ptr3Own)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS identitiesDirBytes
  decodeIdentityKey DirValidRead dirGetOpt dirUpsert BoxSliceRegsOwn dirGetSpec_frameX16 dirGetSpec_frameX30 dirPutStrSpec_frameX16 dirPutStrSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (identityKeyDecodeSpec_frameX16 identityKeyDecodeSpec_frameX30
  publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30 publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (dirGetOpt_length_le_file_cap reaches_materialize_uninit
  leBytes64_word64_exact leBytes128_word128_exact ptsToU64_pair_eq headRelocatable_speAnyOwn)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (speOwn_to_any cmn_neg2_ne)
open LibsignalBinary.Proofs.Cli.StoresIdentity1 (identitiesDirAtom rodata_identities_dir_ptsTo dirUpsert_eq dirValidRead_iff)
open LibsignalBinary.Proofs.Cli.StoresIdentity3 (reaches_sep_apply ws_len step_ws cliAddressRef_open dirOwn_eq
  evalPeerIdentity_eq identityKey_beq_eq truncate32_zeroExtend64 truncate8_zeroExtend64 truncate8_mov32 orr_u16_b6_32 uninit_split
  bfm_if_false split_len4 take_drop_step readSlice16_0 readSlice16_8 writeSlice_zero_prefix writeSlice_at_off
  writeSlice_mid_exact writeSlice_end_exact reconstruct_pk32 ok_prefix9_step pack_bool_ok_of_prefix9 u48_copy_tail9 spill7_roundtrip)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30
  dirPutStrSpec_frameX16 dirPutStrSpec_frameX30 identityKeyDecodeSpec_frameX16 identityKeyDecodeSpec_frameX30
  publicKeyEqSpec_frameX16 publicKeyEqSpec_frameX30 publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30

private theorem pull_pure_3 {A B : SepProp} {φ : Prop} {R Q : SepProp} (h : φ → A ∗ B ∗ R ⊢ Q) :
    A ∗ B ∗ ⌜φ⌝ ∗ R ⊢ Q := Entails.trans (by sep_perm : (A ∗ B ∗ ⌜φ⌝ ∗ R) ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ R)) (pure_sepConj_elim_left h)

private def CsSimd (rb0 r : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22, x23 := r.x23,
               x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27, x28 := r.x28, x29 := r.x29, sp := r.sp } r

private theorem csSimd_refl (r : MachineRegs) : CsSimd r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem csSimd_call {rb0 rS r2 r3 : MachineRegs} (hc : CalleeSavedPreserved r2 r3) (hs : CsSimd rb0 rS)
    (hd8 : BitVec.truncate 64 r2.simd.v8 = BitVec.truncate 64 rS.simd.v8 := by rfl) (hd9 : BitVec.truncate 64 r2.simd.v9 = BitVec.truncate 64 rS.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 r2.simd.v10 = BitVec.truncate 64 rS.simd.v10 := by rfl) (hd11 : BitVec.truncate 64 r2.simd.v11 = BitVec.truncate 64 rS.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 r2.simd.v12 = BitVec.truncate 64 rS.simd.v12 := by rfl) (hd13 : BitVec.truncate 64 r2.simd.v13 = BitVec.truncate 64 rS.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 r2.simd.v14 = BitVec.truncate 64 rS.simd.v14 := by rfl) (hd15 : BitVec.truncate 64 r2.simd.v15 = BitVec.truncate 64 rS.simd.v15 := by rfl) : CsSimd rb0 r3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc.13.trans (hd8.trans hs.13), hc.14.trans (hd9.trans hs.14),
   hc.15.trans (hd10.trans hs.15), hc.16.trans (hd11.trans hs.16), hc.17.trans (hd12.trans hs.17), hc.18.trans (hd13.trans hs.18), hc.19.trans (hd14.trans hs.19), hc.20.trans (hd15.trans hs.20)⟩

private theorem csSimd_regs {rb0 rS : MachineRegs} (r2 : MachineRegs) (hs : CsSimd rb0 rS)
    (hd8 : BitVec.truncate 64 r2.simd.v8 = BitVec.truncate 64 rS.simd.v8 := by rfl) (hd9 : BitVec.truncate 64 r2.simd.v9 = BitVec.truncate 64 rS.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 r2.simd.v10 = BitVec.truncate 64 rS.simd.v10 := by rfl) (hd11 : BitVec.truncate 64 r2.simd.v11 = BitVec.truncate 64 rS.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 r2.simd.v12 = BitVec.truncate 64 rS.simd.v12 := by rfl) (hd13 : BitVec.truncate 64 r2.simd.v13 = BitVec.truncate 64 rS.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 r2.simd.v14 = BitVec.truncate 64 rS.simd.v14 := by rfl) (hd15 : BitVec.truncate 64 r2.simd.v15 = BitVec.truncate 64 rS.simd.v15 := by rfl) : CsSimd rb0 r2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd8.trans hs.13, hd9.trans hs.14, hd10.trans hs.15, hd11.trans hs.16, hd12.trans hs.17, hd13.trans hs.18, hd14.trans hs.19, hd15.trans hs.20⟩

private theorem identityKey_bne_eq (a b : IdentityKey) : (a != b) = !(a.publicKey == b.publicKey) := by simp [bne, identityKey_beq_eq]

private theorem atomsep_bfi32_8_24_eq (dst src : BitVec 64) {mClr mLow : BitVec 64}
    (hc : mClr = ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1) <<< 8) := by decide) (hl : mLow = BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1) := by decide) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 ((BitVec.zeroExtend 64 (BitVec.truncate 32 dst) &&& mClr) ||| ((BitVec.zeroExtend 64 (BitVec.truncate 32 src) &&& mLow) <<< 8))) =
    evalBitfield .W32 .BFM dst src 24 23 := by rw [hc, hl]; rfl

private theorem bfi32_lsr24_reconstruct (dst w : BitVec 64) (h0 : BitVec.truncate 8 dst = BitVec.truncate 8 w) :
    leBytes32 (BitVec.truncate 32 (evalBitfield .W32 .BFM dst (w >>> 8) 24 23)) ++ leBytes32 (BitVec.truncate 32 ((w >>> 8) >>> 24)) = leBytes64 w := by
  have hlow : BitVec.truncate 32 (evalBitfield .W32 .BFM dst (w >>> 8) 24 23) = BitVec.truncate 32 w := by
    have hb0 : ∀ i, i < 8 → dst.getLsbD i = w.getLsbD i := fun i hi => by simpa [BitVec.truncate, BitVec.getLsbD_setWidth, hi] using congrArg (fun v => v.getLsbD i) h0
    unfold evalBitfield; dsimp only [BitVec.truncate, BitVec.zeroExtend]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [bfm_if_false]; exact hb0 _ (by decide))
    · have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [bfm_if_false]
  have hsh : (w >>> 8) >>> 24 = w >>> 32 := by apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_ushiftRight]; congr 1; omega
  rw [hlow, hsh]; unfold leBytes64 leBytes32; dsimp only [BitVec.truncate, List.cons_append, List.nil_append]; simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

private theorem pack_save_bool_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (b : Bool)
    {uSret : List (BitVec 8)} {b40 : BitVec 8} {w26 w8 w41 w44 : BitVec 32} {x32 x21 x22 : BitVec 64}
    (hp : p.toNat + 48 ≤ 2 ^ 64) (hu : uSret.length = 48) (hw26 : BitVec.truncate 8 w26 = (if b then 1#8 else 0#8)) :
    ptsTo p .full (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice (writeSlice uSret 8 (leBytes32 w26 ++ leBytes32 w8))
      0 (leBytes64 resultOkNeg2Word)) 32 (leBytes64 x32)) 40 [b40]) 41 (leBytes32 w41)) 16 (leBytes64 x21 ++ leBytes64 x22)) 44 (leBytes32 w44)) ⊢
      PollReadyBoolResultOwn block p (some b) := by
  have hinit : (writeSlice (writeSlice uSret 8 (leBytes32 w26 ++ leBytes32 w8)) 0 (leBytes64 resultOkNeg2Word)).length = 48 ∧
      (writeSlice (writeSlice uSret 8 (leBytes32 w26 ++ leBytes32 w8)) 0 (leBytes64 resultOkNeg2Word)).take 9 = leBytes64 resultOkNeg2Word ++ [if b then 1#8 else 0#8] := by
    have hl1 : (writeSlice uSret 8 (leBytes32 w26 ++ leBytes32 w8)).length = 48 := (writeSlice_length (by simp [hu])).trans hu
    refine ⟨(writeSlice_length (by simp [hl1])).trans hl1, ?_⟩; rw [writeSlice_zero_prefix, show (leBytes64 resultOkNeg2Word).length = 8 from rfl]
    have hd8 : (writeSlice uSret 8 (leBytes32 w26 ++ leBytes32 w8)).drop 8 = (leBytes32 w26 ++ leBytes32 w8) ++ uSret.drop 16 := by
      unfold writeSlice; rw [List.drop_append_of_le_length (by simp [hu])]; simp [hu]
    have hb0 : (leBytes32 w26).take 1 = [if b then 1#8 else 0#8] := by
      rw [← hw26]; unfold leBytes32 BitVec.truncate; simp only [List.take, List.cons.injEq, and_true]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [hd8, List.take_append (l₁ := leBytes64 resultOkNeg2Word), show (leBytes64 resultOkNeg2Word).length = 8 from rfl]
    simp only [List.take_of_length_le (by decide : (leBytes64 resultOkNeg2Word).length ≤ 9), show 9 - 8 = 1 from rfl, List.append_assoc, List.take_append_of_le_length (by simp : 1 ≤ (leBytes32 w26).length), hb0]
  have h := ok_prefix9_step (ok_prefix9_step (ok_prefix9_step hinit (off := 32) (patch := leBytes64 x32) (by decide) (by simp)) (off := 40) (patch := [b40]) (by decide) (by simp)) (off := 41) (patch := leBytes32 w41) (by decide) (by simp)
  replace h := ok_prefix9_step (ok_prefix9_step h (off := 16) (patch := leBytes64 x21 ++ leBytes64 x22) (by decide) (by simp)) (off := 44) (patch := leBytes32 w44) (by decide) (by simp)
  exact pack_bool_ok_of_prefix9 block p b hp h

private theorem pack_save_spe40 {uSret u48 uSpill bsTail : List (BitVec 8)} {w0 : BitVec 64} {w26 w8 : BitVec 32}
    (hsret : uSret.length = 48) (hu48 : u48.length = 48) (hsp : uSpill.length = 8) (ht : bsTail.length = 40)
    (hw08 : leBytes32 w26 ++ leBytes32 w8 = readSlice bsTail 0 8) :
    let x21 := word64OfBytesLE (readSlice bsTail 8 8) 0; let x22 := word64OfBytesLE (readSlice bsTail 16 8) 0
    let u48_q := writeSlice u48 32 (leBytes128 (word128OfBytesLE (readSlice bsTail 24 16) 0))
    let x9_24 := word64OfBytesLE (readSlice u48_q 32 8) 0; let b32 := (readSlice u48_q 40 1).getD 0 0#8
    let sp1 := writeSlice (writeSlice uSpill 0 (leBytes32 (word32OfBytesLE (readSlice u48_q 41 4) 0))) 3
      (leBytes32 (word32OfBytesLE (readSlice u48_q 44 4) 0))
    let u48_f := writeSlice (writeSlice (writeSlice (writeSlice u48_q 16 (leBytes64 x9_24)) 24 [b32]) 0 (leBytes64 x9_24)) 8 [b32]
    let s1 := writeSlice uSret 8 (leBytes32 w26 ++ leBytes32 w8); let s2 := writeSlice s1 0 (leBytes64 w0)
    let s3 := writeSlice s2 32 (leBytes64 (word64OfBytesLE (readSlice u48_f 0 8) 0))
    let s4 := writeSlice s3 40 [(readSlice u48_f 8 1).getD 0 0#8]
    let s5 := writeSlice s4 41 (leBytes32 (word32OfBytesLE (readSlice sp1 0 4) 0))
    let s6 := writeSlice s5 16 (leBytes64 x21 ++ leBytes64 x22)
    writeSlice s6 44 (leBytes32 (word32OfBytesLE (readSlice sp1 3 4) 0)) = leBytes64 w0 ++ bsTail := by
  intro x21 x22 u48_q x9_24 b32 sp1 u48_f s1 s2 s3 s4 s5 s6
  let q16 := readSlice bsTail 24 16; have hql : q16.length = 16 := readSlice_length (by omega)
  have hu48_q : u48_q = u48.take 32 ++ q16 := by
    dsimp only [u48_q]; rw [leBytes128_word128_exact hql]; unfold writeSlice
    rw [List.drop_eq_nil_of_le (by omega : u48.length ≤ 32 + q16.length), List.append_nil]
  have hq_sl : ∀ k n, readSlice u48_q (32 + k) n = readSlice q16 k n := fun k n => by
    rw [hu48_q, readSlice_append_right (by simp [hu48]), show 32 + k - (u48.take 32).length = k by simp [hu48]]
  have hsp_rt : readSlice (leBytes32 (word32OfBytesLE (readSlice sp1 0 4) 0)) 0 3 = readSlice q16 9 3 ∧
      leBytes32 (word32OfBytesLE (readSlice sp1 3 4) 0) = readSlice q16 12 4 := by
    dsimp only [sp1]; rw [hq_sl 9 4, hq_sl 12 4]; exact spill7_roundtrip 0 (by omega) hql
  have lq08 : (readSlice q16 0 8).length = 8 := readSlice_length (by omega); have lq81 : (readSlice q16 8 1).length = 1 := readSlice_length (by omega)
  have lq93 : (readSlice q16 9 3).length = 3 := readSlice_length (by omega); have lq12 : (readSlice q16 12 4).length = 4 := readSlice_length (by omega)
  have lb08 : (readSlice bsTail 0 8).length = 8 := readSlice_length (by omega); have lb88 : (readSlice bsTail 8 8).length = 8 := readSlice_length (by omega)
  have lb16 : (readSlice bsTail 16 8).length = 8 := readSlice_length (by omega)
  have hu48_f : leBytes64 (word64OfBytesLE (readSlice u48_f 0 8) 0) = readSlice q16 0 8 ∧
      [(readSlice u48_f 8 1).getD 0 0#8] = readSlice q16 8 1 := by
    set m := writeSlice (writeSlice u48_q 16 (leBytes64 x9_24)) 24 [b32]
    have hm_f : u48_f = (leBytes64 x9_24 ++ [b32]) ++ m.drop 9 := by
      dsimp only [u48_f]; rw [writeSlice_zero_prefix, show (leBytes64 x9_24).length = 8 from rfl, writeSlice_at_off 9 (by rfl) (by rfl)]
    have hx9 : leBytes64 x9_24 = readSlice q16 0 8 := by dsimp only [x9_24]; rw [hq_sl 0 8]; exact leBytes64_word64_exact lq08
    have hb : [b32] = readSlice q16 8 1 := by
      dsimp only [b32]; rw [hq_sl 8 1]; rcases hr : readSlice q16 8 1 with _ | ⟨_, _ | _⟩ <;> simp_all
    refine ⟨by rw [hm_f, List.append_assoc, readSlice_append_left (by simp), AtomSep.Pure.readSlice_zero_exact (by rfl), AtomSep.Pure.word64OfBytesLE_leBytes64, hx9],
      by rw [hm_f, List.append_assoc, readSlice_append_right (a := leBytes64 x9_24) (by simp), show 8 - (leBytes64 x9_24).length = 0 from rfl, readSlice_append_left (a := [b32]) (by simp)]; exact hb⟩
  have hs2 : s2 = (leBytes64 w0 ++ readSlice bsTail 0 8) ++ ((uSret.drop 16).take 16 ++ uSret.drop 32) := by
    dsimp only [s2, s1]; rw [hw08, writeSlice_zero_prefix, show (leBytes64 w0).length = 8 from rfl]
    have hd8 : (writeSlice uSret 8 (readSlice bsTail 0 8)).drop 8 = readSlice bsTail 0 8 ++ uSret.drop 16 := by
      unfold writeSlice; rw [List.drop_append_of_le_length (by simp [hsret])]; simp [hsret, lb08]
    have hsp16 : uSret.drop 16 = (uSret.drop 16).take 16 ++ uSret.drop 32 := by
      simpa [List.drop_drop] using (List.take_append_drop 16 (uSret.drop 16)).symm
    exact (congrArg (leBytes64 w0 ++ ·) (hd8.trans (congrArg (readSlice bsTail 0 8 ++ ·) hsp16))).trans
      (List.append_assoc _ _ _).symm
  have hs5 : s5 = (leBytes64 w0 ++ readSlice bsTail 0 8) ++ ((uSret.drop 16).take 16 ++
      (readSlice q16 0 8 ++ readSlice q16 8 1 ++ leBytes32 (word32OfBytesLE (readSlice sp1 0 4) 0) ++ uSret.drop 45)) := by
    have hs2' : s2 = ((leBytes64 w0 ++ readSlice bsTail 0 8) ++ (uSret.drop 16).take 16) ++ uSret.drop 32 := by
      simp only [hs2, List.append_assoc]
    dsimp only [s5, s4, s3]; rw [hs2', hu48_f.1, writeSlice_at_off 40 (by simp [lb08, hsret]) (by simp [lq08]),
      hu48_f.2, writeSlice_at_off 41 (by simp [lb08, hsret, lq08]) (by simp [lq81]),
      writeSlice_at_off 45 (by simp [lb08, hsret, lq08, lq81]) (by rfl)]; simp only [List.append_assoc]
  rcases (⟨_, (split_len4 (AtomSep.Pure.leBytes32_length _)).trans (congrArg (· ++ _) hsp_rt.1)⟩ :
      ∃ b44, leBytes32 (word32OfBytesLE (readSlice sp1 0 4) 0) = readSlice q16 9 3 ++ [b44]) with ⟨b44, hv4⟩
  have hs6 : s6 = (leBytes64 w0 ++ readSlice bsTail 0 8 ++ readSlice bsTail 8 8 ++ readSlice bsTail 16 8 ++
      readSlice q16 0 8 ++ readSlice q16 8 1 ++ readSlice q16 9 3) ++ ([b44] ++ uSret.drop 45) := by
    dsimp only [s6, x21, x22]; rw [leBytes64_word64_exact lb88, leBytes64_word64_exact lb16, hs5,
      writeSlice_mid_exact (by simp [lb08]) (by simp [hsret, lb88, lb16]), hv4]; simp only [List.append_assoc]
  rw [hs6, hsp_rt.2, writeSlice_end_exact (by simp [lb08, lb88, lb16, lq08, lq81, lq93]) (by simp [hsret, lq12])]
  have hq_cat : readSlice q16 0 8 ++ readSlice q16 8 1 ++ readSlice q16 9 3 ++ readSlice q16 12 4 = q16 := by
    change _ = q16.drop 0; conv_rhs => rw [take_drop_step 0 8, take_drop_step 8 1, take_drop_step 9 3, take_drop_step 12 4, List.drop_eq_nil_of_le (by omega : q16.length ≤ 16)]
    simp only [List.append_nil, List.append_assoc]
  have hbs_cat : readSlice bsTail 0 8 ++ (readSlice bsTail 8 8 ++ (readSlice bsTail 16 8 ++ q16)) = bsTail := by
    dsimp only [q16]; change _ = bsTail.drop 0; conv_rhs => rw [take_drop_step 0 8, take_drop_step 8 8, take_drop_step 16 8, take_drop_step 24 16, List.drop_eq_nil_of_le (by omega : bsTail.length ≤ 40)]
    simp only [List.append_nil]
  simp only [List.append_assoc] at hq_cat hbs_cat ⊢; rw [hq_cat, hbs_cat]

private theorem boxSliceRegs_to_rustVec (block : BitVec 64 → Nat → SepProp) (hdrPtr ptr lenReg : BitVec 64)
    (bs : List (BitVec 8)) (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 lenReg ++ leBytes64 ptr) ∗ ptsTo (hdrPtr + 16#64) .full (leBytes64 lenReg) ∗
      BoxSliceRegsOwn block ptr lenReg bs) ⊢ RustVecU8Own block hdrPtr .full bs := by
  unfold BoxSliceRegsOwn RustVecU8Own
  apply pull_pure_3; rintro ⟨hlt, hne, hbnd, rfl⟩
  rw [← ptsToU64_pair_eq hdrPtr (BitVec.ofNat 64 bs.length) ptr,
      show ptsTo (hdrPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) = ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) from rfl]
  refine Entails.trans ?_ (sepExists_intro _ bs.length); refine Entails.trans ?_ (sepExists_intro _ ptr)
  refine pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, hlt, hne, hbnd⟩ ?_
  by_cases h0 : bs.length = 0
  · simp [h0]; sep_cancel
  · simp only [h0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_cancel

local macro "sync_ws " a:term "," n:term : tactic => `(tactic| refine step_ws $a $n (by sep_frame; exact Entails.rfl) (ws_len ‹_›) fun _ => ?_)

set_option maxHeartbeats 400000 in
private theorem save_id_step_1bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded saveIdentityPollAtom pl) (rbInit : MachineRegs) {r : MachineRegs} (sretPtr futPtr spF : BitVec 64) (stCap : Nat)
    {uSret u48 uSp : List (BitVec 8)} (hsp16 : spF.toNat % 16 = 0) (hspBnd : spF.toNat + 208 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hfut : futPtr.toNat + 32 ≤ 2 ^ 64) (huSret : uSret.length = 48) (hu48 : u48.length = 48) (huSp : uSp.length = 8) (hcs : CsSimd rbInit r)
    (hperm : P ⊢ ctx ∗ regsOwn r ∗ StackBelow spF stCap ∗ ptsTo sretPtr .full uSret ∗ ptsTo (futPtr + 24#64) .full [0#8] ∗ ptsTo (spF + 16#64) .full u48 ∗ ptsTo (spF + 8#64) .full uSp ∗ R) {post : BitVec 64 → SepProp}
    (hk : ∀ rbJ : MachineRegs, rbJ.sp = spF → CsSimd rbInit rbJ →
      let s1 := writeSlice uSret 8 (leBytes32 (BitVec.truncate 32 r.x26) ++ leBytes32 (BitVec.truncate 32 r.x8)); let s2 := writeSlice s1 0 (leBytes64 r.x25)
      let s3 := writeSlice s2 32 (leBytes64 (word64OfBytesLE (readSlice u48 0 8) 0)); let s4 := writeSlice s3 40 [(readSlice u48 8 1).getD 0 0#8]
      let s5 := writeSlice s4 41 (leBytes32 (word32OfBytesLE (readSlice uSp 0 4) 0)); let s6 := writeSlice s5 16 (leBytes64 r.x21 ++ leBytes64 r.x22)
      let sOut := writeSlice s6 44 (leBytes32 (word32OfBytesLE (readSlice uSp 3 4) 0))
      Reaches onExit (pl.atomAddr saveIdentityPollAtom.id + 0x1f0#64) (ctx ∗ regsOwn rbJ ∗ StackBelow spF stCap ∗ ptsTo sretPtr .full sOut ∗ ptsToU8 (futPtr + 24#64) .full 1#8 ∗ ptsTo (spF + 16#64) .full u48 ∗ ptsTo (spF + 8#64) .full uSp ∗ R) post)
    (hsp : r.sp = spF := by rfl) (hx29 : r.x29 = spF + 112#64 := by rfl) (hx20 : r.x20 = sretPtr := by rfl) (hx19 : r.x19 = futPtr := by rfl) :
    Reaches onExit (pl.atomAddr saveIdentityPollAtom.id + 0x1bc#64) P post := by
  have _ := hcode; have _ := hsp16; have _ := hspBnd; have _ := hsret; have _ := hfut; have _ := huSret; have _ := hu48; have _ := huSp; refine Reaches.mono_pre hperm ?_
  have hr : r = { r with sp := spF, x29 := spF + 112#64, x20 := sretPtr, x19 := futPtr } := by cases r; dsimp only at hsp hx29 hx20 hx19; subst hsp hx29 hx20 hx19; rfl
  conv in regsOwn r => rw [hr]
  sym_steps to 0x1c8; sync_ws sretPtr, 48; sym_steps to 0x1cc; sync_ws sretPtr, 48; sym_steps to 0x1d4; sync_ws sretPtr, 48
  sym_steps to 0x1dc; sync_ws sretPtr, 48; sym_steps to 0x1e4; sync_ws sretPtr, 48; sym_steps to 0x1e8; sync_ws sretPtr, 48; sym_steps to 0x1f0
  rw [show ptsTo (futPtr + 24#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))] = ptsToU8 (futPtr + 24#64) .full 1#8 from rfl]
  simp only [truncate8_zeroExtend64]; sym_bind_regs rbJ; exact Reaches.mono_pre (by sep_cancel) (hk rbJ rfl (csSimd_regs rbJ hcs))

private theorem save_id_finish_bool_1bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded saveIdentityPollAtom pl) (block : BitVec 64 → Nat → SepProp) (b : Bool) (rbInit : MachineRegs) {r : MachineRegs}
    (sretPtr futPtr spF : BitVec 64) (stCap : Nat) {uSret u48 uSp : List (BitVec 8)} (hsp16 : spF.toNat % 16 = 0) (hspBnd : spF.toNat + 208 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64) (hfut : futPtr.toNat + 32 ≤ 2 ^ 64) (huSret : uSret.length = 48) (hu48 : u48.length = 48) (huSp : uSp.length = 8)
    (hcs : CsSimd rbInit r) (hperm : P ⊢ ctx ∗ regsOwn r ∗ StackBelow spF stCap ∗ ptsTo sretPtr .full uSret ∗ ptsTo (futPtr + 24#64) .full [0#8] ∗ ptsTo (spF + 16#64) .full u48 ∗ ptsTo (spF + 8#64) .full uSp ∗ R) {post : BitVec 64 → SepProp}
    (hk : ∀ rbJ : MachineRegs, rbJ.sp = spF → CsSimd rbInit rbJ → Reaches onExit (pl.atomAddr saveIdentityPollAtom.id + 0x1f0#64)
      (ctx ∗ regsOwn rbJ ∗ StackBelow spF stCap ∗ PollReadyBoolResultOwn block sretPtr (some b) ∗ ptsToU8 (futPtr + 24#64) .full 1#8 ∗ ptsToUninit (spF + 16#64) 48 ∗ ptsToUninit (spF + 8#64) 8 ∗ R) post)
    (hsp : r.sp = spF := by rfl) (hx29 : r.x29 = spF + 112#64 := by rfl) (hx20 : r.x20 = sretPtr := by rfl) (hx19 : r.x19 = futPtr := by rfl)
    (hx25 : r.x25 = resultOkNeg2Word := by rfl) (hw26 : BitVec.truncate 8 (BitVec.truncate 32 r.x26) = (if b then 1#8 else 0#8) := by rfl) :
    Reaches onExit (pl.atomAddr saveIdentityPollAtom.id + 0x1bc#64) P post := by
  refine save_id_step_1bc hcode rbInit sretPtr futPtr spF stCap hsp16 hspBnd hsret hfut huSret hu48 huSp hcs hperm (fun rbJ hspJ hcsJ => ?_) hsp hx29 hx20 hx19
  dsimp only; rw [hx25]; exact reaches_sep_apply (pack_save_bool_ok block sretPtr b hsret huSret hw26) (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo (spF + 16#64) 48 (by sep_frame; exact Entails.rfl) hu48 (reaches_forget_ptsTo (spF + 8#64) 8 (by sep_frame; exact Entails.rfl) huSp (Reaches.mono_pre (by sep_cancel) (hk rbJ hspJ hcsJ))))

set_option maxHeartbeats 400000 in
private theorem save_id_step_err_13c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P R : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded saveIdentityPollAtom pl) (block : BitVec 64 → Nat → SepProp) (rbInit : MachineRegs) {r : MachineRegs}
    (sretPtr futPtr spF : BitVec 64) (stCap : Nat) {uSret u48 uSp bsTail : List (BitVec 8)} {w0 : BitVec 64} {Hspe : SepProp}
    (hsp16 : spF.toNat % 16 = 0) (hspBnd : spF.toNat + 208 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64) (hfut : futPtr.toNat + 32 ≤ 2 ^ 64)
    (huSret : uSret.length = 48) (hu48 : u48.length = 48) (huSp : uSp.length = 8) (htail : bsTail.length = 40)
    (hrec_spe : ∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 → ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe ⊢ SignalProtocolErrorAnyOwn block dst .full)
    (hcs : CsSimd rbInit r) (hperm : P ⊢ ctx ∗ regsOwn r ∗ StackBelow spF stCap ∗ ptsTo sretPtr .full uSret ∗ ptsTo (futPtr + 24#64) .full [0#8] ∗
      ptsTo (spF + 16#64) .full (writeSlice u48 32 (leBytes128 (word128OfBytesLE (readSlice bsTail 24 16) 0))) ∗ ptsTo (spF + 8#64) .full uSp ∗ Hspe ∗ R) {post : BitVec 64 → SepProp}
    (hk : ∀ rbJ : MachineRegs, rbJ.sp = spF → CsSimd rbInit rbJ → Reaches onExit (pl.atomAddr saveIdentityPollAtom.id + 0x1f0#64)
      (ctx ∗ regsOwn rbJ ∗ StackBelow spF stCap ∗ PollReadyBoolResultOwn block sretPtr none ∗ ptsToU8 (futPtr + 24#64) .full 1#8 ∗ ptsToUninit (spF + 16#64) 48 ∗ ptsToUninit (spF + 8#64) 8 ∗ R) post)
    (hsp : r.sp = spF := by rfl) (hx29 : r.x29 = spF + 112#64 := by rfl) (hx20 : r.x20 = sretPtr := by rfl) (hx19 : r.x19 = futPtr := by rfl)
    (hx25 : r.x25 = w0 := by rfl) (hx27 : r.x27 = word64OfBytesLE (readSlice bsTail 0 8) 0 >>> 8 := by rfl)
    (hx21 : r.x21 = word64OfBytesLE (readSlice bsTail 8 8) 0 := by rfl) (hx22 : r.x22 = word64OfBytesLE (readSlice bsTail 16 8) 0 := by rfl)
    (hw26 : BitVec.truncate 8 r.x26 = BitVec.truncate 8 (word64OfBytesLE (readSlice bsTail 0 8) 0) := by rfl) :
    Reaches onExit (pl.atomAddr saveIdentityPollAtom.id + 0x13c#64) P post := by
  have _ := hsp16; have _ := hspBnd; refine Reaches.mono_pre hperm ?_
  have hr : r = { r with sp := spF, x29 := spF + 112#64, x20 := sretPtr, x19 := futPtr } := by cases r; dsimp only at hsp hx29 hx20 hx19; subst hsp hx29 hx20 hx19; rfl
  conv in regsOwn r => rw [hr]
  sync_ws (spF + 16#64), 48; sym_steps to 0x154; sync_ws (spF + 16#64), 48; sym_steps to 0x15c; sync_ws (spF + 16#64), 48; sync_ws (spF + 8#64), 8
  sym_steps to 0x168; sync_ws (spF + 8#64), 8; sync_ws (spF + 16#64), 48; sym_steps to 0x1bc; sync_ws (spF + 16#64), 48; sym_bind_regs r1bc
  refine save_id_step_1bc hcode rbInit sretPtr futPtr spF stCap hsp16 hspBnd hsret hfut huSret ‹_› ‹_›
    (csSimd_regs r1bc hcs) (by sep_frame; exact Entails.rfl) fun rbJ hspJ hcsJ => ?_
  dsimp only [r1bc]; simp only [bfm_if_false, truncate32_zeroExtend64, truncate8_zeroExtend64]
  have hw08 : leBytes32 (BitVec.truncate 32
        ((BitVec.zeroExtend 64 (BitVec.truncate 32 r.x26) &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1) <<< 8)) |||
         ((BitVec.zeroExtend 64 (BitVec.truncate 32 r.x27) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1)) <<< 8))) ++
      leBytes32 (BitVec.truncate 32 (r.x27 >>> 24)) = readSlice bsTail 0 8 := by
    rw [← truncate32_zeroExtend64 (BitVec.truncate 32 (_ ||| _)), atomsep_bfi32_8_24_eq, hx27,
        bfi32_lsr24_reconstruct _ _ hw26, leBytes64_word64_exact (readSlice_length (by omega))]
  have hspe_eq := pack_save_spe40 (w0 := w0) huSret hu48 huSp htail hw08; dsimp only at hspe_eq
  rw [hx25, hx21, hx22, hspe_eq, ptsTo_append (addr := sretPtr) (bs1 := leBytes64 w0) (bs2 := bsTail) (by simp [htail]),
      show (leBytes64 w0).length = 8 from rfl, show ptsTo sretPtr .full (leBytes64 w0) = ptsToU64 sretPtr .full w0 from rfl]
  exact reaches_sep_apply (hrec_spe sretPtr hsret) (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo (spF + 16#64) 48 (by sep_frame; exact Entails.rfl) (ws_len (ws_len (ws_len (ws_len (ws_len hu48)))))
      (reaches_forget_ptsTo (spF + 8#64) 8 (by sep_frame; exact Entails.rfl) (ws_len (ws_len huSp))
        (Reaches.mono_pre (by unfold PollReadyBoolResultOwn; dsimp only; sep_cancel) (hk rbJ hspJ hcsJ))))

set_option maxHeartbeats 400000 in
private theorem save_id_do_put {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P R : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded saveIdentityPollAtom pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (b : Bool) (rbInit : MachineRegs) {r : MachineRegs} (sretPtr futPtr selfPtr addrPtr namePtr keyPtr spF : BitVec 64)
    (dqAddr dqKey : Dfrac) (chPeers : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (ik : IdentityKey)
    (p1 s1 pEnd sEnd maxSt : Nat) {uSret u48 uSp : List (BitVec 8)}
    (hmaxSt : Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) = maxSt)
    (hsp16 : spF.toNat % 16 = 0) (hspBnd : spF.toNat + 208 ≤ 2 ^ 64) (hsp64_24 : (spF + 64#64).toNat + 24 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64) (hfut : futPtr.toNat + 32 ≤ 2 ^ 64) (hself : selfPtr.toNat + 80 ≤ 2 ^ 64)
    (haddr : addrPtr.toNat + 32 ≤ 2 ^ 64) (hnm_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64) (hnm_le : nameBytes.length ≤ 8180)
    (hgrow : 48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ)
    (hp_put : mallocPhysCost 33 + optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1)
    (hs_put : mallocSlotsCost 33 + optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1)
    (hpEnd : pEnd ≤ p1 - (mallocPhysCost 33 + optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
    (hsEnd : sEnd ≤ s1 - (mallocSlotsCost 33 + optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length))))
    (huSret : uSret.length = 48) (hu48 : u48.length = 48) (huSp : uSp.length = 8) (hcs_in : CsSimd rbInit r)
    (hperm : P ⊢ ctx ∗ regsOwn r ∗ StackBelow spF (8608 + maxSt) ∗ ptsTo sretPtr .full uSret ∗
      ptsTo futPtr .full (leBytes64 selfPtr ++ leBytes64 addrPtr) ∗ ptsToU64 (futPtr + 16#64) .full keyPtr ∗ ptsTo (futPtr + 24#64) .full [0#8] ∗
      DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
      ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
      ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
      ptsTo (spF + 16#64) .full u48 ∗ ptsTo (spF + 8#64) .full uSp ∗ ptsToUninit (spF + 64#64) 48 ∗ m.Heap p1 s1 ∗ R) {post : BitVec 64 → SepProp}
    (hk : ∀ rbJ : MachineRegs, rbJ.sp = spF → CsSimd rbInit rbJ → Reaches onExit (pl.atomAddr saveIdentityPollAtom.id + 0x1f0#64)
      (ctx ∗ regsOwn rbJ ∗ StackBelow spF (8608 + maxSt) ∗ PollReadyBoolResultOwn m.Block sretPtr (some b) ∗
        ptsTo futPtr .full (leBytes64 selfPtr ++ leBytes64 addrPtr) ∗ ptsToU64 (futPtr + 16#64) .full keyPtr ∗ ptsToU8 (futPtr + 24#64) .full 1#8 ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full (dirUpsert chPeers nameBytes ik.publicKey.serialize) ∗
        ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
        ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
        ptsToUninit (spF + 16#64) 48 ∗ ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 64#64) 48 ∗ m.Heap pEnd sEnd ∗ R) post)
    (hsp : r.sp = spF := by rfl) (hx29 : r.x29 = spF + 112#64 := by rfl) (hx20 : r.x20 = sretPtr := by rfl)
    (hx19 : r.x19 = futPtr := by rfl) (hx24 : r.x24 = selfPtr := by rfl)
    (hw26 : BitVec.truncate 8 (BitVec.truncate 32 r.x26) = (if b then 1#8 else 0#8) := by rfl) :
    Reaches onExit (pl.atomAddr saveIdentityPollAtom.id + 0x190#64) P post := by
  have hv198 := hpl.no_veneers saveIdentityPollAtom.id 0x198; have hv1b4 := hpl.no_veneers saveIdentityPollAtom.id 0x1b4
  have _ := hself; have _ := haddr; subst hmaxSt
  have hm_le : m.mallocStackNeed ≤ Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 _)
  have _ : 32 + m.mallocStackNeed ≤ 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) := by omega
  have _ : 224 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤
      8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) := by omega
  refine Reaches.mono_pre hperm ?_
  have hr : r = { r with sp := spF, x29 := spF + 112#64, x20 := sretPtr, x19 := futPtr, x24 := selfPtr } := by
    cases r; dsimp only at hsp hx29 hx20 hx19 hx24; subst hsp hx29 hx20 hx19 hx24; rfl
  conv in regsOwn r => rw [hr]
  have hfut_re : (ptsTo futPtr .full (leBytes64 selfPtr ++ leBytes64 addrPtr) ∗ ptsToU64 (futPtr + 16#64) .full keyPtr) =
      (ptsToU64 futPtr .full selfPtr ∗ ptsTo (futPtr + 8#64) .full (leBytes64 addrPtr ++ leBytes64 keyPtr)) := by
    rw [← ptsToU64_pair_eq futPtr selfPtr addrPtr, sepConj_assoc, show futPtr + 16#64 = (futPtr + 8#64) + 8#64 by bv_omega,
        ptsToU64_pair_eq (futPtr + 8#64) addrPtr keyPtr]
  sep_rw [Entails.of_eq hfut_re]; unfold IdentityKeyAt
  rw [uninit_split (spF + 64#64) 24 24 48 (spF + 88#64), uninit_split (spF + 64#64) 16 8 24 (spF + 80#64)]
  sym_steps to 0x198
  have _ : mallocPhysCost 33 ≤ p1 ∧ mallocSlotsCost 33 ≤ s1 := ⟨by omega, by omega⟩
  sym_call (hext.public_key_serialize_ok keyPtr dqKey ik.publicKey p1 s1)
  have hcs1 := csSimd_call ‹_› hcs_in
  sym_steps to 0x1b4; rw [show spF + 112#64 - 48#64 = spF + 64#64 by bv_omega]
  refine reaches_sep_apply (boxSliceRegs_to_rustVec m.Block (spF + 64#64) rb_ret.x0 rb_ret.x1 ik.publicKey.serialize hsp64_24)
    (by sep_frame; exact Entails.rfl) ?_
  have _ : nameBytes.length ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
  have _ : optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1 - mallocPhysCost 33 := by omega
  have _ : optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1 - mallocSlotsCost 33 := by omega
  sym_call (hintra.dir_put_str_ok trivial (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) namePtr (spF + 64#64) 10
    dqAddr chPeers nameBytes ik.publicKey.serialize (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33))
  have hcs2 := csSimd_call ‹_› hcs1; sym_steps to 0x1bc; sym_bind_regs r1bc
  sep_rw [Entails.of_eq hfut_re.symm]
  have hun48 : (ptsToUninit (spF + 64#64) 24 ∗ ptsToUninit (spF + 88#64) 24) = ptsToUninit (spF + 64#64) 48 :=
    (uninit_split (spF + 64#64) 24 24 48 (spF + 88#64)).symm
  refine reaches_sep_apply (Entails.of_eq hun48) (by sep_frame; exact Entails.rfl)
    (reaches_sep_apply (m.Heap_mono
      (by omega : pEnd ≤ p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
      (by omega : sEnd ≤ s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)))))
      (by sep_frame; exact Entails.rfl) ?_)
  exact save_id_finish_bool_1bc hcode m.Block b rbInit sretPtr futPtr spF _
    hsp16 hspBnd hsret hfut huSret hu48 huSp (csSimd_regs r1bc hcs2) (by sep_frame; exact Entails.rfl)
    (fun rbJ hspJ hcsJ => Reaches.mono_pre (by unfold IdentityKeyAt; sep_cancel) (hk rbJ hspJ hcsJ))
    (hw26 := hw26)

private def saveIdentityPollAtomSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr futPtr selfPtr addrPtr namePtr keyPtr : BitVec 64)
    (dqAddr dqKey dqIdDir dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (chPeers : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (ik : IdentityKey) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8816 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let pNeed := DIR_GET_PHYS + mallocPhysCost 33 + IO_STEP_PHYS + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))
    let sNeed := DIR_GET_SLOTS + mallocSlotsCost 33 + IO_STEP_SLOTS + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length))
    ⌜rb.x8 = sretPtr ∧ rb.x0 = futPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
      addrPtr.toNat + 32 ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      48 * Nat.max (2 * chPeers.length) 4 ≤ MAX_MALLOC_REQ ∧
      (pl.atomAddr identitiesDirAtom.id).toNat + identitiesDirBytes.length ≤ 2 ^ 64 ∧
      DirValidRead entries identitiesDirBytes chPeers nameBytes ∧ pNeed ≤ physAvail ∧ sNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ BoxedFuture32Ptr3Own m.Block futPtr selfPtr addrPtr keyPtr 0#8 ∗
    DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
    ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
    ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
    ptsTo (pl.atomAddr identitiesDirAtom.id) dqIdDir identitiesDirBytes ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let pEnd := physAvail - (DIR_GET_PHYS + mallocPhysCost 33 + IO_STEP_PHYS + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)))
    let sEnd := slotsAvail - (DIR_GET_SLOTS + mallocSlotsCost 33 + IO_STEP_SLOTS + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)))
    (match evalPeerIdentity entries chPeers nameBytes with
     | some peerOpt =>
       let replaced := match peerOpt with | some known => known != ik | none => false
       PollReadyBoolResultOwn m.Block sretPtr (some replaced) ∗
       DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full (dirUpsert chPeers nameBytes ik.publicKey.serialize)
     | none =>
       PollReadyBoolResultOwn m.Block sretPtr none ∗
       DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers) ∗
    BoxedFuture32Ptr3Own m.Block futPtr selfPtr addrPtr keyPtr 1#8 ∗
    ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
    ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
    ptsTo (pl.atomAddr identitiesDirAtom.id) dqIdDir identitiesDirBytes ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pEnd sEnd

private def saveOutBody (block : BitVec 64 → Nat → SepProp) (sretPtr selfPtr idDirPtr : BitVec 64)
    (chPeers : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (ik : IdentityKey) (opt : Option (Option IdentityKey)) : SepProp :=
  match opt with
  | some peerOpt =>
    let replaced := match peerOpt with | some known => known != ik | none => false
    PollReadyBoolResultOwn block sretPtr (some replaced) ∗
    DirOwn block (selfPtr + 40#64) idDirPtr 10 .full (dirUpsert chPeers nameBytes ik.publicKey.serialize)
  | none =>
    PollReadyBoolResultOwn block sretPtr none ∗
    DirOwn block (selfPtr + 40#64) idDirPtr 10 .full chPeers

private def SaveJPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (rb : MachineRegs) (selfPtr addrPtr namePtr keyPtr : BitVec 64) (dqAddr dqKey : Dfrac)
    (chPeers : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (ik : IdentityKey)
    (maxSt pEnd sEnd : Nat) (opt : Option (Option IdentityKey)) : SepProp :=
  ∃ₛ rbJ : MachineRegs, ⌜rbJ.sp = rb.sp - 208#64 ∧ CsSimd rb rbJ⌝ ∗ regsOwn rbJ ∗ StackBelow (rb.sp - 208#64) (8608 + maxSt) ∗
    saveOutBody m.Block rb.x8 selfPtr (pl.atomAddr identitiesDirAtom.id) chPeers nameBytes ik opt ∗
    ptsTo rb.x0 .full (leBytes64 selfPtr ++ leBytes64 addrPtr) ∗ ptsToU64 (rb.x0 + 16#64) .full keyPtr ∗
    ptsToU8 (rb.x0 + 24#64) .full 1#8 ∗ ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
    ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
    ptsToUninit ((rb.sp - 208#64) + 16#64) 48 ∗ ptsToUninit ((rb.sp - 208#64) + 8#64) 8 ∗ ptsToUninit ((rb.sp - 208#64) + 64#64) 48 ∗ m.Heap pEnd sEnd

private theorem save_close_j {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {m : MallocngIface onExit pl}
    {rb : MachineRegs} {selfPtr addrPtr namePtr keyPtr : BitVec 64} {dqAddr dqKey : Dfrac}
    {chPeers : List (List (BitVec 8) × List (BitVec 8))} {nameBytes : List (BitVec 8)} {ik : IdentityKey}
    {maxSt pEnd sEnd : Nat} (opt : Option (Option IdentityKey)) {S : SepProp}
    (rbJ : MachineRegs) (hspJ : rbJ.sp = rb.sp - 208#64) (hcs : CsSimd rb rbJ)
    (hS : S ⊢ regsOwn rbJ ∗ StackBelow (rb.sp - 208#64) (8608 + maxSt) ∗
      saveOutBody m.Block rb.x8 selfPtr (pl.atomAddr identitiesDirAtom.id) chPeers nameBytes ik opt ∗
      ptsTo rb.x0 .full (leBytes64 selfPtr ++ leBytes64 addrPtr) ∗ ptsToU64 (rb.x0 + 16#64) .full keyPtr ∗
      ptsToU8 (rb.x0 + 24#64) .full 1#8 ∗ ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
      ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
      ptsToUninit ((rb.sp - 208#64) + 16#64) 48 ∗ ptsToUninit ((rb.sp - 208#64) + 8#64) 8 ∗ ptsToUninit ((rb.sp - 208#64) + 64#64) 48 ∗ m.Heap pEnd sEnd) :
    Reaches onExit (pl.atomAddr saveIdentityPollAtom.id + 0x1f0#64) S
      (fun pc' => ⌜pc' = pl.atomAddr saveIdentityPollAtom.id + 0x1f0#64⌝ ∗
        SaveJPost m rb selfPtr addrPtr namePtr keyPtr dqAddr dqKey chPeers nameBytes ik maxSt pEnd sEnd opt) :=
  Reaches.mono_post (fun _ => sepConj_mono_right _ (by unfold SaveJPost; refine Entails.trans ?_ (sepExists_intro _ rbJ); exact pure_sepConj_intro_left ⟨hspJ, hcs⟩ hS))
    (ReachesAt.refl onExit _ _)

set_option maxHeartbeats 400000 in
private theorem save_id_known_branch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded saveIdentityPollAtom pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (selfPtr addrPtr namePtr keyPtr bufB : BitVec 64) (capB : Nat) (dqAddr dqKey : Dfrac)
    (chPeers : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (ik known : IdentityKey) (p1 s1 pEnd sEnd maxSt : Nat)
    {uSret u48 uSp : List (BitVec 8)} (hmaxSt : Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) = maxSt)
    (hsp16 : (rb.sp - 208#64).toNat % 16 = 0) (hspBnd : (rb.sp - 208#64).toNat + 208 ≤ 2 ^ 64)
    (hsp64_32 : ((rb.sp - 208#64) + 64#64).toNat + 32 ≤ 2 ^ 64) (hsp64_24 : ((rb.sp - 208#64) + 64#64).toNat + 24 ≤ 2 ^ 64)
    (hsret : rb.x8.toNat + 48 ≤ 2 ^ 64) (hfut : rb.x0.toNat + 32 ≤ 2 ^ 64) (hself : selfPtr.toNat + 80 ≤ 2 ^ 64)
    (haddr : addrPtr.toNat + 32 ≤ 2 ^ 64) (hnm_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64) (hnm_le : nameBytes.length ≤ 8180)
    (hgrow : 48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ) (hc_ne0 : capB ≠ 0) (h63B : capB < 2 ^ 63)
    (hneB : bufB ≠ 0#64) (hbndB : bufB.toNat + capB ≤ 2 ^ 64)
    (hp_put : mallocPhysCost 33 + optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1)
    (hs_put : mallocSlotsCost 33 + optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1)
    (hpEnd : pEnd ≤ p1 - (mallocPhysCost 33 + optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
    (hsEnd : sEnd ≤ s1 - (mallocSlotsCost 33 + optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length))))
    (huSret : uSret.length = 48) (hu48 : u48.length = 48) (huSp : uSp.length = 8) (hcs1 : CsSimd rb r)
    (hperm : P ⊢ ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 208#64) (8608 + maxSt) ∗ ptsTo rb.x8 .full uSret ∗
      ptsTo rb.x0 .full (leBytes64 selfPtr ++ leBytes64 addrPtr) ∗ ptsToU64 (rb.x0 + 16#64) .full keyPtr ∗ ptsTo (rb.x0 + 24#64) .full [0#8] ∗
      DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
      ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
      ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗ ptsTo ((rb.sp - 208#64) + 16#64) .full u48 ∗
      ptsTo ((rb.sp - 208#64) + 8#64) .full uSp ∗ ResultNeg2Own m.Block 32 IdentityKeyAt ((rb.sp - 208#64) + 64#64) .full (.ok known) ∗
      ptsToUninit bufB capB ∗ m.Block bufB capB ∗ m.Heap p1 s1)
    (hsp : r.sp = rb.sp - 208#64 := by rfl) (hx29 : r.x29 = (rb.sp - 208#64) + 112#64 := by rfl) (hx20 : r.x20 = rb.x8 := by rfl)
    (hx19 : r.x19 = rb.x0 := by rfl) (hx24 : r.x24 = selfPtr := by rfl) (hx23 : r.x23 = BitVec.ofNat 64 capB := by rfl) (hx21 : r.x21 = bufB := by rfl) :
    Reaches onExit (pl.atomAddr saveIdentityPollAtom.id + 0x68#64) P
      (fun pc' => ⌜pc' = pl.atomAddr saveIdentityPollAtom.id + 0x1f0#64⌝ ∗
        SaveJPost m rb selfPtr addrPtr namePtr keyPtr dqAddr dqKey chPeers nameBytes ik maxSt pEnd sEnd (some (some known))) := by
  have hvd8 := hpl.no_veneers saveIdentityPollAtom.id 0xd8; have hv12c := hpl.no_veneers saveIdentityPollAtom.id 0x12c
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }; subst hmaxSt
  have hf_le : m.freeStackNeed ≤ Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _))
  have _ : m.freeStackNeed ≤ 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans hf_le (Nat.le_add_left _ 8608)
  have _ : 80 ≤ 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (by decide : 80 ≤ 8608) (Nat.le_add_right 8608 _)
  refine Reaches.mono_pre hperm ?_
  have hr : r = { r with sp := rb.sp - 208#64, x29 := (rb.sp - 208#64) + 112#64, x20 := rb.x8, x19 := rb.x0, x24 := selfPtr, x23 := BitVec.ofNat 64 capB, x21 := bufB } := by
    cases r; dsimp only at hsp hx29 hx20 hx19 hx24 hx23 hx21; subst hsp hx29 hx20 hx19 hx24 hx23 hx21; rfl
  conv in regsOwn r => rw [hr]
  dsimp only [ResultNeg2Own]; unfold IdentityKeyAt PublicKeyAt; sym_open_inv as ⟨pad8, hkey_bnd, _, _, hpad8, _⟩
  have hpk_len : known.publicKey.bytes.toList.length = 32 := known.publicKey.bytes.2
  rw [show ptsToU64 ((rb.sp - 208#64) + 64#64) .full resultOkNeg2Word = ptsTo ((rb.sp - 208#64) + 64#64) .full (leBytes64 resultOkNeg2Word) from rfl,
      show ((rb.sp - 208#64) + 64#64) + 8#64 = (rb.sp - 208#64) + 72#64 by bv_omega, show ((rb.sp - 208#64) + 64#64) + BitVec.ofNat 64 (8 + 32) = (rb.sp - 208#64) + 104#64 by bv_omega]
  sym_steps to 0x9c; sync_ws ((rb.sp - 208#64) + 16#64), 48; sym_steps to 0xa4; sync_ws ((rb.sp - 208#64) + 16#64), 48
  have hun32_16 : (ptsToUninit ((rb.sp - 208#64) + 64#64) 8 ∗ ptsToUninit ((rb.sp - 208#64) + 72#64) 32 ∗ ptsToUninit ((rb.sp - 208#64) + 104#64) 8) =
      (ptsToUninit ((rb.sp - 208#64) + 64#64) 32 ∗ ptsToUninit ((rb.sp - 208#64) + 96#64) 16) := by
    rw [← uninit_split ((rb.sp - 208#64) + 72#64) 32 8 40 ((rb.sp - 208#64) + 104#64), ← uninit_split ((rb.sp - 208#64) + 64#64) 8 40 48 ((rb.sp - 208#64) + 72#64),
        uninit_split ((rb.sp - 208#64) + 64#64) 32 16 48 ((rb.sp - 208#64) + 96#64)]
  refine reaches_forget_ptsTo ((rb.sp - 208#64) + 64#64) 8 (by sep_frame; exact Entails.rfl) rfl
    (reaches_forget_ptsTo ((rb.sp - 208#64) + 72#64) 32 (by sep_frame; exact Entails.rfl) hpk_len
      (reaches_forget_ptsTo ((rb.sp - 208#64) + 104#64) 8 (by sep_frame; exact Entails.rfl) hpad8 (reaches_sep_apply (Entails.of_eq hun32_16) (by sep_frame; exact Entails.rfl) ?_))); sym_branch hcbnz_cap
  · have _ : 1 ≤ capB ∧ capB < 2 ^ 63 ∧ bufB ≠ 0#64 ∧ bufB.toNat + capB ≤ 2 ^ 64 := ⟨by omega, h63B, hneB, hbndB⟩
    sym_steps to 0xd8; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p1 s1 hdropPl hext.runtimeCtx hext.mallocCtx)
    have hcs2 := csSimd_call ‹_› hcs1; refine reaches_materialize_uninit ((rb.sp - 208#64) + 64#64) 32 (by sep_frame; exact Entails.rfl) fun uPk huPk => ?_
    sym_steps to 0xf0; sync_ws ((rb.sp - 208#64) + 16#64), 48; sym_steps to 0x10c; sync_ws ((rb.sp - 208#64) + 16#64), 48; sync_ws ((rb.sp - 208#64) + 64#64), 32
    sym_steps to 0x110; sync_ws ((rb.sp - 208#64) + 64#64), 32; sym_steps to 0x118; sync_ws ((rb.sp - 208#64) + 64#64), 32
    sym_steps to 0x120; sync_ws ((rb.sp - 208#64) + 64#64), 32; sym_steps to 0x124; sync_ws ((rb.sp - 208#64) + 64#64), 32
    sym_steps to 0x128; sync_ws ((rb.sp - 208#64) + 64#64), 32; sym_steps to 0x12c; simp only [truncate8_zeroExtend64]
    rw [show (rb.sp - 208#64) + 112#64 - 48#64 = (rb.sp - 208#64) + 64#64 by bv_omega]
    have hpk_eq := reconstruct_pk32 huPk hpk_len; dsimp only at hpk_eq
    rcases u48_copy_tail9 (w8 := word64OfBytesLE (readSlice known.publicKey.bytes.toList 23 8) 0)
      (b := (readSlice known.publicKey.bytes.toList 31 1).getD 0 0#8) 32 16 (by decide) (by decide) hu48 with ⟨hu48_w, hu48_b⟩
    rw [orr_u16_b6_32, hu48_w, hu48_b, hpk_eq]
    refine reaches_sep_apply (show ptsTo ((rb.sp - 208#64) + 64#64) .full known.publicKey.bytes.toList ⊢ PublicKeyAt ((rb.sp - 208#64) + 64#64) .full known.publicKey from pure_sepConj_intro_left hsp64_32 Entails.rfl)
      (by sep_frame; exact Entails.rfl) (reaches_sep_apply (show ptsTo keyPtr dqKey ik.publicKey.bytes.toList ⊢ PublicKeyAt keyPtr dqKey ik.publicKey from pure_sepConj_intro_left hkey_bnd Entails.rfl)
        (by sep_frame; exact Entails.rfl) ?_)
    sym_call (hext.public_key_eq_ok ((rb.sp - 208#64) + 64#64) keyPtr .full dqKey known.publicKey ik.publicKey)
    sym_open_inv as ⟨heq_ret⟩; have hcs3 := csSimd_call ‹_› hcs2; (conv in PublicKeyAt ((rb.sp - 208#64) + 64#64) _ _ => unfold PublicKeyAt); sym_open_inv as ⟨_⟩
    refine reaches_forget_ptsTo ((rb.sp - 208#64) + 64#64) 32 (by sep_frame; exact Entails.rfl) hpk_len ?_; sym_steps to 0x190; sym_bind_regs rCur
    have hun48_64 := (uninit_split ((rb.sp - 208#64) + 64#64) 32 16 48 ((rb.sp - 208#64) + 96#64)).symm
    refine reaches_sep_apply (Entails.of_eq hun48_64) (by sep_frame; exact Entails.rfl) ?_
    refine save_id_do_put hpl hcode hext hintra (!(known.publicKey == ik.publicKey)) rb rb.x8 rb.x0 selfPtr addrPtr namePtr keyPtr
      (rb.sp - 208#64) dqAddr dqKey chPeers nameBytes ik p1 s1 pEnd sEnd _ rfl hsp16 hspBnd hsp64_24 hsret hfut hself haddr hnm_bnd
      hnm_le hgrow hp_put hs_put hpEnd hsEnd huSret ?_ huSp (csSimd_regs rCur hcs3) (by unfold IdentityKeyAt; sep_frame; exact Entails.rfl)
      (fun rbJ hspJ hcsJ => save_close_j (some (some known)) rbJ hspJ hcsJ (by dsimp only [saveOutBody]; rw [identityKey_bne_eq]; sep_cancel))
      (hw26 := by dsimp only [rCur]; rw [heq_ret]; cases known.publicKey == ik.publicKey <;> rfl)
    exact ws_len (ws_len (ws_len (ws_len hu48)))
  · exfalso; exact hc_ne0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp (by simpa using hcbnz_cap))

set_option maxHeartbeats 400000 in
private theorem save_id_cons_branch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded saveIdentityPollAtom pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (selfPtr addrPtr namePtr keyPtr bufB : BitVec 64) (capB : Nat) (dqAddr dqKey : Dfrac)
    (chPeers : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (ik : IdentityKey)
    (b0 : BitVec 8) (rest : List (BitVec 8)) (p1 s1 pEnd sEnd maxSt : Nat) {uSret u48 uSp : List (BitVec 8)}
    (hmaxSt : Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) = maxSt)
    (hsp16 : (rb.sp - 208#64).toNat % 16 = 0) (hspBnd : (rb.sp - 208#64).toNat + 208 ≤ 2 ^ 64)
    (hsp64_48 : ((rb.sp - 208#64) + 64#64).toNat + 48 ≤ 2 ^ 64) (hsp64_32 : ((rb.sp - 208#64) + 64#64).toNat + 32 ≤ 2 ^ 64)
    (hsp64_24 : ((rb.sp - 208#64) + 64#64).toNat + 24 ≤ 2 ^ 64)
    (hsret : rb.x8.toNat + 48 ≤ 2 ^ 64) (hfut : rb.x0.toNat + 32 ≤ 2 ^ 64) (hself : selfPtr.toNat + 80 ≤ 2 ^ 64)
    (haddr : addrPtr.toNat + 32 ≤ 2 ^ 64) (hnm_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64) (hnm_le : nameBytes.length ≤ 8180)
    (hgrow : 48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ)
    (hleB : (b0 :: rest).length ≤ capB) (hlen_fc : (b0 :: rest).length ≤ FILE_CAP) (hc_ne0 : capB ≠ 0) (h63B : capB < 2 ^ 63)
    (hneB : bufB ≠ 0#64) (hbndB : bufB.toNat + capB ≤ 2 ^ 64)
    (hp_put : mallocPhysCost 33 + optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1)
    (hs_put : mallocSlotsCost 33 + optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1)
    (hpEnd : pEnd ≤ p1 - (mallocPhysCost 33 + optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
    (hsEnd : sEnd ≤ s1 - (mallocSlotsCost 33 + optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length))))
    (huSret : uSret.length = 48) (hu48 : u48.length = 48) (huSp : uSp.length = 8) (hcs0 : CsSimd rb r)
    (hperm : P ⊢ ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 208#64) (8608 + maxSt) ∗ ptsTo rb.x8 .full uSret ∗
      ptsTo rb.x0 .full (leBytes64 selfPtr ++ leBytes64 addrPtr) ∗ ptsToU64 (rb.x0 + 16#64) .full keyPtr ∗ ptsTo (rb.x0 + 24#64) .full [0#8] ∗
      DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
      ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
      ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗ ptsTo ((rb.sp - 208#64) + 16#64) .full u48 ∗
      ptsTo ((rb.sp - 208#64) + 8#64) .full uSp ∗ ptsToUninit ((rb.sp - 208#64) + 64#64) 48 ∗
      ptsTo bufB .full (b0 :: rest) ∗ ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: rest).length) (capB - (b0 :: rest).length) ∗
      m.Block bufB capB ∗ m.Heap p1 s1)
    (hsp : r.sp = rb.sp - 208#64 := by rfl) (hx29 : r.x29 = (rb.sp - 208#64) + 112#64 := by rfl) (hx20 : r.x20 = rb.x8 := by rfl)
    (hx19 : r.x19 = rb.x0 := by rfl) (hx24 : r.x24 = selfPtr := by rfl) (hx23 : r.x23 = BitVec.ofNat 64 capB := by rfl)
    (hx21 : r.x21 = bufB := by rfl) (hx22 : r.x22 = BitVec.ofNat 64 (b0 :: rest).length := by rfl) :
    Reaches onExit (pl.atomAddr saveIdentityPollAtom.id + 0x54#64) P
      (fun pc' => ⌜pc' = pl.atomAddr saveIdentityPollAtom.id + 0x1f0#64⌝ ∗
        SaveJPost m rb selfPtr addrPtr namePtr keyPtr dqAddr dqKey chPeers nameBytes ik maxSt pEnd sEnd
          ((decodeIdentityKey (b0 :: rest)).toOption.map some)) := by
  have hv64 := hpl.no_veneers saveIdentityPollAtom.id 0x64; have hvd8 := hpl.no_veneers saveIdentityPollAtom.id 0xd8
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }; subst hmaxSt
  have hf_le : m.freeStackNeed ≤ Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _))
  have _ : m.freeStackNeed ≤ 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans hf_le (Nat.le_add_left _ 8608)
  have _ : 96 ≤ 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (by decide : 96 ≤ 8608) (Nat.le_add_right 8608 _)
  refine Reaches.mono_pre hperm ?_
  have hr : r = { r with sp := rb.sp - 208#64, x29 := (rb.sp - 208#64) + 112#64, x20 := rb.x8, x19 := rb.x0, x24 := selfPtr, x23 := BitVec.ofNat 64 capB, x21 := bufB, x22 := BitVec.ofNat 64 (b0 :: rest).length } := by
    cases r; dsimp only at hsp hx29 hx20 hx19 hx24 hx23 hx21 hx22; subst hsp hx29 hx20 hx19 hx24 hx23 hx21 hx22; rfl
  conv in regsOwn r => rw [hr]
  sym_branch hcbz_len
  · exfalso; have := (ofNat64_eq_zero_iff (n := (b0 :: rest).length) (by unfold FILE_CAP at hlen_fc; dsimp at hlen_fc ⊢; omega)).mp (by simpa using hcbz_len); simp at this
  · sym_steps to 0x64; rw [show (rb.sp - 208#64) + 112#64 - 48#64 = (rb.sp - 208#64) + 64#64 by bv_omega]
    have _ : rest.length + 1 < 2 ^ 63 := by unfold FILE_CAP at hlen_fc; dsimp at hlen_fc; omega
    have _ : bufB.toNat + (rest.length + 1) ≤ 2 ^ 64 := by dsimp at hleB; omega
    sym_call (hext.identity_key_decode_ok ((rb.sp - 208#64) + 64#64) bufB .full (b0 :: rest)); have hcs1 := csSimd_call ‹_› hcs0
    refine reaches_forget_vec_data bufB capB (b0 :: rest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
    cases hdec : decodeIdentityKey (b0 :: rest) with
    | error err =>
      dsimp only [ResultNeg2Own, Except.toOption, Option.map]
      refine Reaches.mono_pre (by sep_rw [(speOwn_to_any (block := m.Block) (err := err)).trans (headRelocatable_speAnyOwn m.Block ((rb.sp - 208#64) + 64#64) hsp64_48)]; exact Entails.rfl) ?_
      sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
      rw [show ptsToU64 ((rb.sp - 208#64) + 64#64) .full w0 = ptsTo ((rb.sp - 208#64) + 64#64) .full (leBytes64 w0) from rfl,
          show ((rb.sp - 208#64) + 64#64) + 8#64 = (rb.sp - 208#64) + 72#64 by bv_omega]; sym_steps to 0x70; sym_branch hbr_cmn2
      · sym_steps to 0x184
        refine reaches_forget_ptsTo ((rb.sp - 208#64) + 64#64) 8 (by sep_frame; exact Entails.rfl) rfl
          (reaches_forget_ptsTo ((rb.sp - 208#64) + 72#64) 40 (by sep_frame; exact Entails.rfl) htail_len ?_); sym_branch hcbnz_cap
        · have _ : 1 ≤ capB ∧ capB < 2 ^ 63 ∧ bufB ≠ 0#64 ∧ bufB.toNat + capB ≤ 2 ^ 64 := ⟨by omega, h63B, hneB, hbndB⟩
          sym_steps to 0xd8; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p1 s1 hdropPl hext.runtimeCtx hext.mallocCtx)
          have hcs2 := csSimd_call ‹_› hcs1; sym_steps to 0x13c; rw [readSlice16_0 bsTail 0, readSlice16_8 bsTail 0]; sym_bind_regs rCur
          exact save_id_step_err_13c hcode m.Block rb rb.x8 rb.x0 (rb.sp - 208#64) _ hsp16 hspBnd hsret hfut huSret hu48 huSp
            htail_len hrec_spe (csSimd_regs rCur hcs2) (by sep_frame; exact Entails.rfl) fun rbJ hspJ hcsJ =>
            reaches_sep_apply (Entails.of_eq (uninit_split ((rb.sp - 208#64) + 64#64) 8 40 48 ((rb.sp - 208#64) + 72#64)).symm)
              (by sep_frame; exact Entails.rfl)
              (reaches_sep_apply (m.Heap_mono (by omega : pEnd ≤ p1) (by omega : sEnd ≤ s1))
                (by sep_frame; exact Entails.rfl) (save_close_j none rbJ hspJ hcsJ (by dsimp only [saveOutBody]; sep_cancel)))
        · exfalso; exact hc_ne0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp (by simpa using hcbnz_cap))
      · exfalso; simp at hbr_cmn2; exact cmn_neg2_ne hw0_ne hbr_cmn2
    | ok known =>
      dsimp only [Except.toOption, Option.map]; sym_bind_regs r68
      exact save_id_known_branch hpl hcode hext hintra rb selfPtr addrPtr namePtr keyPtr bufB capB dqAddr dqKey chPeers nameBytes ik known
        p1 s1 pEnd sEnd _ rfl hsp16 hspBnd hsp64_32 hsp64_24 hsret hfut hself haddr hnm_bnd hnm_le hgrow hc_ne0 h63B
        hneB hbndB hp_put hs_put hpEnd hsEnd huSret hu48 huSp (csSimd_regs r68 hcs1) (by sep_cancel)

set_option maxHeartbeats 400000 in
private theorem identity_files_save_identity_poll_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr addrPtr namePtr keyPtr : BitVec 64) (dqAddr dqKey dqIdDir dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (ik : IdentityKey) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr saveIdentityPollAtom.id) ctx
      (saveIdentityPollAtomSpec m sretPtr futPtr selfPtr addrPtr namePtr keyPtr dqAddr dqKey dqIdDir dqFs entries chPeers nameBytes ik physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded saveIdentityPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv40 := hpl.no_veneers saveIdentityPollAtom.id 0x40; have hvd8 := hpl.no_veneers saveIdentityPollAtom.id 0xd8
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  have hf_le : m.freeStackNeed ≤ maxSt := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _))
  have hget_st : 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ 8608 + maxSt := Nat.le_refl _
  have _ : m.freeStackNeed ≤ 8608 + maxSt := Nat.le_trans hf_le (Nat.le_add_left _ 8608)
  apply AbiCallOk.of_exact_stack; intro rb hsp_al; dsimp only [saveIdentityPollAtomSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hself, haddr, hnm_bnd, hnm_le, hgrow_in, hiddir_bnd, hvread, hphys, hslots⟩; subst hx8 hx0
  have hgrow : 48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ := by unfold rawVecGrowOneCap; exact hgrow_in
  have hkey_phys : optAllocPhysCost nameBytes.length ≤ IO_STEP_PHYS := by
    unfold optAllocPhysCost; split <;> [omega; exact mallocPhysCost_le_io_step (by unfold FILE_CAP; omega)]
  have hkey_slots : optAllocSlotsCost nameBytes.length ≤ IO_STEP_SLOTS := by
    unfold optAllocSlotsCost; split <;> [omega; exact mallocSlotsCost_le_io_step _]
  unfold BoxedFuture32Ptr3Own; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩; sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 selfPtr addrPtr)]
  rw [show 8816 + maxSt = 208 + (8608 + maxSt) by omega]; sym_stack_alloc 208; rw [show 208 + (8608 + maxSt) - 208 = 8608 + maxSt by omega]
  have hspF : (rb.sp - 208#64).toNat + 208 ≤ 2 ^ 64 := by rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 208 + 208 ≤ _; omega
  have hspF16 : (rb.sp - 208#64).toNat % 16 = 0 := by rw [BitVec.toNat_sub_of_le (by bv_omega)]; change (_ - 208) % 16 = 0; omega
  have hsp64_48 : ((rb.sp - 208#64) + 64#64).toNat + 48 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsp64_32 : ((rb.sp - 208#64) + 64#64).toNat + 32 ≤ 2 ^ 64 := by omega
  have hsp64_24 : ((rb.sp - 208#64) + 64#64).toNat + 24 ≤ 2 ^ 64 := by omega
  sym_steps to 0x40; rw [show (rb.sp - 208#64) + 112#64 - 48#64 = (rb.sp - 208#64) + 64#64 by bv_omega]
  have hsp112_split : ptsToUninit (rb.sp - 208#64) 112 =
      (ptsToUninit (rb.sp - 208#64) 8 ∗ ptsToUninit ((rb.sp - 208#64) + 8#64) 8 ∗ ptsToUninit ((rb.sp - 208#64) + 16#64) 48 ∗ ptsToUninit ((rb.sp - 208#64) + 64#64) 48) := by
    rw [uninit_split (rb.sp - 208#64) 8 104 112 ((rb.sp - 208#64) + 8#64), uninit_split ((rb.sp - 208#64) + 8#64) 8 96 104 ((rb.sp - 208#64) + 16#64),
        uninit_split ((rb.sp - 208#64) + 16#64) 48 48 96 ((rb.sp - 208#64) + 64#64)]
  rw [hsp112_split]
  refine reaches_materialize_uninit rb.x8 48 (by sep_frame; exact Entails.rfl) fun uSret huSret =>
    reaches_materialize_uninit ((rb.sp - 208#64) + 16#64) 48 (by sep_frame; exact Entails.rfl) fun u48 hu48 =>
      reaches_materialize_uninit ((rb.sp - 208#64) + 8#64) 8 (by sep_frame; exact Entails.rfl) fun uSp huSp => ?_
  have hget_pre : ((rb.sp - 208#64) + 64#64).toNat + 48 ≤ 2 ^ 64 ∧ (pl.atomAddr identitiesDirAtom.id).toNat + identitiesDirBytes.length ≤ 2 ^ 64 ∧
      namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧ DirValidRead entries identitiesDirBytes chPeers nameBytes ∧ DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail :=
    ⟨hsp64_48, hiddir_bnd, hnm_bnd, hvread, by omega, by omega⟩
  sym_call (hintra.dir_get_ok ((rb.sp - 208#64) + 64#64) (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) namePtr .full dqIdDir dqAddr dqFs entries identitiesDirBytes chPeers nameBytes physAvail slotsAvail)
  have hcs0 : CsSimd rb rb_ret := csSimd_call ‹_› (csSimd_refl rb); sym_bind_regs rbAfterGet
  let p1 := physAvail - DIR_GET_PHYS; let s1 := slotsAvail - DIR_GET_SLOTS
  let pEnd := physAvail - (DIR_GET_PHYS + mallocPhysCost 33 + IO_STEP_PHYS + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)))
  let sEnd := slotsAvail - (DIR_GET_SLOTS + mallocSlotsCost 33 + IO_STEP_SLOTS + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)))
  have hp_put : mallocPhysCost 33 + optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1 := by dsimp +zetaDelta only [p1]; omega
  have hs_put : mallocSlotsCost 33 + optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1 := by dsimp +zetaDelta only [s1]; omega
  have hpEnd_le : pEnd ≤ p1 - (mallocPhysCost 33 + optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))) := by dsimp +zetaDelta only [p1, pEnd]; omega
  have hsEnd_le : sEnd ≤ s1 - (mallocSlotsCost 33 + optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length))) := by dsimp +zetaDelta only [s1, sEnd]; omega
  have hjoin : ReachesAt onExit (pl.atomAddr saveIdentityPollAtom.id + 0x44#64) (pl.atomAddr saveIdentityPollAtom.id + 0x1f0#64)
      (ctx ∗ regsOwn rbAfterGet ∗ StackBelow (rb.sp - 208#64) (8608 + maxSt) ∗ ptsTo rb.x8 .full uSret ∗
        ptsTo rb.x0 .full (leBytes64 selfPtr ++ leBytes64 addrPtr) ∗ ptsToU64 (rb.x0 + 16#64) .full keyPtr ∗ ptsTo (rb.x0 + 24#64) .full [0#8] ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
        ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗ ptsTo namePtr dqAddr nameBytes ∗
        IdentityKeyAt keyPtr dqKey ik ∗ ptsTo ((rb.sp - 208#64) + 16#64) .full u48 ∗ ptsTo ((rb.sp - 208#64) + 8#64) .full uSp ∗
        ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) ((rb.sp - 208#64) + 64#64) .full (dirGetOpt entries identitiesDirBytes chPeers nameBytes) ∗ m.Heap p1 s1)
      (SaveJPost m rb selfPtr addrPtr namePtr keyPtr dqAddr dqKey chPeers nameBytes ik maxSt pEnd sEnd (evalPeerIdentity entries chPeers nameBytes)) := by
    rw [evalPeerIdentity_eq]; cases hget : dirGetOpt entries identitiesDirBytes chPeers nameBytes with
    | none =>
      dsimp only [ResultNeg2AnyErrOwn]; unfold ReachesAt; dsimp +zetaDelta only [rbAfterGet]
      refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block ((rb.sp - 208#64) + 64#64) hsp64_48]; exact Entails.rfl) ?_
      sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
      rw [show ptsToU64 ((rb.sp - 208#64) + 64#64) .full w0 = ptsTo ((rb.sp - 208#64) + 64#64) .full (leBytes64 w0) from rfl,
          show ((rb.sp - 208#64) + 64#64) + 8#64 = (rb.sp - 208#64) + 72#64 by bv_omega]; sym_steps to 0x50; sym_branch hbr_cmn
      · sym_steps to 0x13c; rw [readSlice16_0 bsTail 8, readSlice16_8 bsTail 8]; sym_bind_regs rCur
        refine save_id_step_err_13c hcode m.Block rb rb.x8 rb.x0 (rb.sp - 208#64) (8608 + maxSt) hspF16 hspF hsret hfut_bnd huSret hu48 huSp htail_len
          hrec_spe (csSimd_regs rCur hcs0) (by sep_frame; exact Entails.rfl) (fun rbJ hspJ hcsJ => ?_)
          (hw26 := by dsimp only [rCur]; generalize word64OfBytesLE (readSlice bsTail 0 8) 0 = z; rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or, truncate8_mov32, truncate8_mov32])
        exact reaches_forget_ptsTo ((rb.sp - 208#64) + 64#64) 8 (by sep_frame; exact Entails.rfl) rfl
          (reaches_forget_ptsTo ((rb.sp - 208#64) + 72#64) 40 (by sep_frame; exact Entails.rfl) htail_len
            (reaches_sep_apply (Entails.of_eq (uninit_split ((rb.sp - 208#64) + 64#64) 8 40 48 ((rb.sp - 208#64) + 72#64)).symm) (by sep_frame; exact Entails.rfl)
              (reaches_sep_apply (m.Heap_mono (by omega : pEnd ≤ p1) (by omega : sEnd ≤ s1)) (by sep_frame; exact Entails.rfl) (save_close_j none rbJ hspJ hcsJ (by dsimp only [saveOutBody]; sep_cancel)))))
      · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn
    | some bs =>
      dsimp only [ResultNeg2AnyErrOwn]; unfold ReachesAt; dsimp +zetaDelta only [rbAfterGet]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
      rw [show ((rb.sp - 208#64) + 64#64) + BitVec.ofNat 64 (8 + 24) = (rb.sp - 208#64) + 96#64 by bv_omega]
      unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
      have hlen_fc : bs.length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
      rw [show ((rb.sp - 208#64) + 64#64) + 8#64 = (rb.sp - 208#64) + 72#64 by bv_omega, show ((rb.sp - 208#64) + 72#64) + 8#64 = (rb.sp - 208#64) + 80#64 by bv_omega]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 208#64) + 64#64) resultOkNeg2Word (BitVec.ofNat 64 capB)),
              Entails.of_eq (ptsToU64_pair_eq ((rb.sp - 208#64) + 80#64) bufB (BitVec.ofNat 64 bs.length))]; sym_steps to 0x54
      have hun48 : (ptsToUninit ((rb.sp - 208#64) + 64#64) 16 ∗ ptsToUninit ((rb.sp - 208#64) + 80#64) 16 ∗ ptsToUninit ((rb.sp - 208#64) + 96#64) 16) = ptsToUninit ((rb.sp - 208#64) + 64#64) 48 := by
        rw [← uninit_split ((rb.sp - 208#64) + 80#64) 16 16 32 ((rb.sp - 208#64) + 96#64), ← uninit_split ((rb.sp - 208#64) + 64#64) 16 32 48 ((rb.sp - 208#64) + 80#64)]
      refine reaches_forget_ptsTo ((rb.sp - 208#64) + 64#64) 16 (by sep_frame; exact Entails.rfl) rfl
        (reaches_forget_ptsTo ((rb.sp - 208#64) + 80#64) 16 (by sep_frame; exact Entails.rfl) rfl
          (reaches_forget_ptsTo ((rb.sp - 208#64) + 96#64) 16 (by sep_frame; exact Entails.rfl) hpad16
            (reaches_sep_apply (Entails.of_eq hun48) (by sep_frame; exact Entails.rfl) ?_)))
      cases bs with
      | nil =>
        dsimp only; sym_branch hcbz_len
        by_cases hc0 : capB = 0
        · subst hc0; simp only [↓reduceIte]; sym_steps to 0xf0; sync_ws ((rb.sp - 208#64) + 16#64), 48; sym_steps to 0x190; sync_ws ((rb.sp - 208#64) + 16#64), 48; sym_bind_regs rCur
          exact save_id_do_put hpl hcode hext hintra false rb rb.x8 rb.x0 selfPtr addrPtr namePtr keyPtr (rb.sp - 208#64) dqAddr dqKey chPeers nameBytes ik
            p1 s1 pEnd sEnd maxSt rfl hspF16 hspF hsp64_24 hsret hfut_bnd hself haddr hnm_bnd hnm_le hgrow hp_put hs_put hpEnd_le hsEnd_le
            huSret ‹_› huSp (csSimd_regs rCur hcs0) (by sep_frame; exact Entails.rfl) fun rbJ hspJ hcsJ => save_close_j (some none) rbJ hspJ hcsJ (by dsimp only [saveOutBody]; sep_cancel)
        · simp only [hc0, ↓reduceIte]; sym_steps to 0xc8; sym_branch hcbz_cap
          · exfalso; exact hc0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp (by simpa using hcbz_cap))
          · refine reaches_forget_vec_data bufB capB [] hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
            sym_steps to 0xd8; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p1 s1 hdropPl hext.runtimeCtx hext.mallocCtx)
            have hcs1 := csSimd_call ‹_› hcs0; sym_steps to 0xf0; sync_ws ((rb.sp - 208#64) + 16#64), 48; sym_steps to 0x190; sync_ws ((rb.sp - 208#64) + 16#64), 48; sym_bind_regs rCur
            exact save_id_do_put hpl hcode hext hintra false rb rb.x8 rb.x0 selfPtr addrPtr namePtr keyPtr (rb.sp - 208#64) dqAddr dqKey chPeers nameBytes ik
              p1 s1 pEnd sEnd maxSt rfl hspF16 hspF hsp64_24 hsret hfut_bnd hself haddr hnm_bnd hnm_le hgrow hp_put hs_put hpEnd_le hsEnd_le
              huSret ‹_› huSp (csSimd_regs rCur hcs1) (by sep_frame; exact Entails.rfl) fun rbJ hspJ hcsJ => save_close_j (some none) rbJ hspJ hcsJ (by dsimp only [saveOutBody]; sep_cancel)
      | cons b0 rest =>
        have hc_ne0 : capB ≠ 0 := by dsimp at hleB; omega
        simp only [hc_ne0, ↓reduceIte]; sym_bind_regs r54
        exact save_id_cons_branch hpl hcode hext hintra rb selfPtr addrPtr namePtr keyPtr bufB capB dqAddr dqKey chPeers nameBytes ik b0 rest
          p1 s1 pEnd sEnd maxSt rfl hspF16 hspF hsp64_48 hsp64_32 hsp64_24 hsret hfut_bnd hself haddr hnm_bnd hnm_le hgrow
          hleB hlen_fc hc_ne0 h63B hneB hbufB hp_put hs_put hpEnd_le hsEnd_le huSret hu48 huSp (csSimd_regs r54 hcs0) (by sep_cancel)
  refine reaches_bind_framed (by unfold ptsToU8; sep_frame; exact Entails.rfl) hjoin ?_
  unfold SaveJPost saveOutBody; sym_open_inv as ⟨rbJ, hspJ, hcsJ⟩
  have hrJ : rbJ = { rbJ with sp := rb.sp - 208#64 } := by cases rbJ; subst hspJ; rfl
  rw [hrJ]; sym_steps; sep_rw [Entails.of_eq hsp112_split.symm]; sym_stack_free; rw [show 8608 + maxSt + 208 = 8816 + maxSt by omega]
  dsimp only [CsSimd] at hcsJ; rcases hcsJ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 selfPtr addrPtr).symm]; sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

theorem poll_save_identity_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr addrPtr keyPtr : BitVec 64) (dqAddr dqKey dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (ik : IdentityKey) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 8816 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : DIR_GET_PHYS + mallocPhysCost 33 + IO_STEP_PHYS + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ physNeed)
    (hslots : DIR_GET_SLOTS + mallocSlotsCost 33 + IO_STEP_SLOTS + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr saveIdentityPollAtom.id) ctx
      (ExtDepsStoresSpecs.saveIdentityPollSpec m sretPtr futPtr selfPtr addrPtr keyPtr dqAddr dqKey dqFs entries chPeers nameBytes devId ik physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro rb cap hsp hcap; dsimp only [ExtDepsStoresSpecs.saveIdentityPollSpec]; rw [dirOwn_eq, dirValidRead_iff]
  sym_open_inv as ⟨hx8, hx0, _, hsret, hself, hnm_le, hch64, hvread, hp, hs⟩
  have hgrow : 48 * Nat.max (2 * chPeers.length) 4 ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; simp only [Nat.max_def]; split_ifs <;> omega
  refine Reaches.mono_pre (by sep_rw [cliAddressRef_open m.Block addrPtr dqAddr nameBytes devId]; exact Entails.rfl) ?_
  sym_open_inv as ⟨namePtr, Hrest, haddr, hnm_bnd, hclose⟩; have hro := hctx.trans (rodata_identities_dir_ptsTo pl)
  refine Reaches.mono_pre (by sep_rw [StoresSessionPreKey1.pers_pair Entails.rfl hro]; exact Entails.rfl) ?_; sym_open_inv as ⟨hiddir_bnd⟩
  have hcall := identity_files_save_identity_poll_atom_ok hpl hctx hext hintra sretPtr futPtr selfPtr addrPtr namePtr keyPtr
    dqAddr dqKey .discarded dqFs entries chPeers nameBytes ik physAvail slotsAvail rb cap hsp (Nat.le_trans hstack hcap)
  dsimp only [saveIdentityPollAtomSpec] at hcall; refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (Reaches.frame Hrest hcall))
  · refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx8, hx0, hsret, hself, haddr, hnm_bnd, hnm_le, hgrow, hiddir_bnd, hvread, by omega, by omega⟩ Entails.rfl)))))
    dsimp only [identitiesDirAtom]; sep_cancel
  · intro pc'; rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hpc; rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro rb'
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hcs
    refine pure_sepConj_intro_left hpc (Entails.trans ?_ (sepExists_intro _ rb'))
    refine pure_sepConj_intro_left hcs ?_
    set pa' := physAvail - (DIR_GET_PHYS + mallocPhysCost 33 + IO_STEP_PHYS + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)))
    set sa' := slotsAvail - (DIR_GET_SLOTS + mallocSlotsCost 33 + IO_STEP_SLOTS + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ pa')))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ sa')))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨by omega, by omega⟩
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hclose))))))
    cases evalPeerIdentity entries chPeers nameBytes
    · dsimp only [identitiesDirAtom]; sep_cancel
    · dsimp only [identitiesDirAtom]; rw [dirOwn_eq, dirUpsert_eq]; sep_cancel

end LibsignalBinary.Proofs.Cli.StoresIdentity4
